'use strict';
/* ============ UTILIDADES ============ */
const $=(s,r=document)=>r.querySelector(s);
const $$=(s,r=document)=>[...r.querySelectorAll(s)];
const clamp=(v,a,b)=>v<a?a:v>b?b:v;
const lerp=(a,b,t)=>a+(b-a)*t;
const rnd=(a=1,b)=>b===undefined?Math.random()*a:a+Math.random()*(b-a);
const rint=(a,b)=>Math.floor(rnd(a,b+1));
const pick=a=>a[Math.floor(Math.random()*a.length)];
const TAU=Math.PI*2;
const dist=(ax,ay,bx,by)=>Math.hypot(ax-bx,ay-by);
function mulberry(seed){return function(){seed|=0;seed=seed+0x6D2B79F5|0;let t=Math.imul(seed^seed>>>15,1|seed);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
function makeNoise(seed){const r=mulberry(seed),p=new Float32Array(65536);for(let i=0;i<65536;i++)p[i]=r();
  const g=(a,b)=>p[((a&255)<<8)|(b&255)];
  return (x,y)=>{const xi=Math.floor(x),yi=Math.floor(y),xf=x-xi,yf=y-yi,u=xf*xf*(3-2*xf),v=yf*yf*(3-2*yf);
    return lerp(lerp(g(xi,yi),g(xi+1,yi),u),lerp(g(xi,yi+1),g(xi+1,yi+1),u),v)}}
function fbm(n,x,y){return n(x,y)*.6+n(x*2.1,y*2.1)*.3+n(x*4.3,y*4.3)*.1}
const ease=t=>t<.5?2*t*t:1-Math.pow(-2*t+2,2)/2;
function fmt(n){return Math.floor(n).toLocaleString('pt-BR')}

/* ============ ÁUDIO (síntese WebAudio) — motor v2 ============
   Música composta (tema de Aetheria em graus de escala → cada área é uma variação), ambiente por área,
   efeitos em camadas, limitador final, ducking e limite de vozes. Áreas ainda não aprovadas usam o gerador antigo. */
const Snd={
  ctx:null,out:null,mus:null,sfx:null,amb:null,musDuck:null,wet:null,conv:null,fin:null,legBus:null,
  nbuf:{},vol:{master:.8,music:.55,sfx:.8,amb:.6},mood:'title',tension:0,tgtTension:0,labT:null,
  live:[],cur:null,ambs:[],ambCur:null,timer:null,nv:{m:0,s:0,a:0},cap:{m:60,s:36,a:14},
  lastP:{},foot:0,px:{fire:.1,forge:.1,fx:0,gx:0},log:null,_dk:0,_pm:null,_br:[],
  /* estado do gerador antigo (áreas ainda não aprovadas) */
  step:0,nextT:0,windG:null,windF:null,delIn:null,rev:null,noiseBuf:null,lastBlip:0,legOn:false,legOff:0,

  fq(m){return 440*Math.pow(2,(m-69)/12)},
  R(a,b){return a+Math.random()*(b-a)},

  init(oc){
    if(this.ctx){if(this.ctx.state==='suspended')this.ctx.resume();return}
    try{
      const AC=window.AudioContext||window.webkitAudioContext;if(!AC&&!oc)return;
      const c=this.ctx=oc||new AC(),sr=c.sampleRate,GN=v=>{const g=c.createGain();g.gain.value=v;return g};
      /* cadeia master: cola (compressor suave) → limitador → soft-clip: nada passa de ~0,92 */
      const glue=c.createDynamicsCompressor();glue.threshold.value=-20;glue.knee.value=16;glue.ratio.value=2.5;glue.attack.value=.012;glue.release.value=.25;
      const lim=c.createDynamicsCompressor();lim.threshold.value=-5;lim.knee.value=0;lim.ratio.value=20;lim.attack.value=.002;lim.release.value=.12;
      const ws=c.createWaveShaper(),NN=1025,cv=new Float32Array(NN);
      for(let i=0;i<NN;i++){const x=i/(NN-1)*2-1,a=Math.abs(x);cv[i]=Math.sign(x)*(a<.75?a:.75+.2*Math.tanh((a-.75)/.2))}
      ws.curve=cv;this.fin=ws;
      const V=this.vol;
      this.out=GN(V.master);this.out.connect(glue);glue.connect(lim);lim.connect(ws);ws.connect(c.destination);
      this.mus=GN(V.music);this.musDuck=GN(1);this.sfx=GN(V.sfx);this.amb=GN(V.amb);
      this.mus.connect(this.musDuck);this.musDuck.connect(this.out);this.sfx.connect(this.out);this.amb.connect(this.out);
      /* reverb: resposta estéreo escurecendo ao longo da cauda */
      const len=Math.floor(sr*2.4),ib=c.createBuffer(2,len,sr);
      for(let ch=0;ch<2;ch++){const d=ib.getChannelData(ch);let y=0;for(let i=0;i<len;i++){const u=i/len;y+=((Math.random()*2-1)-y)*(.7*(1-u)+.1);d[i]=i<sr*.015?0:y*Math.pow(1-u,2.3)}}
      this.conv=c.createConvolver();this.conv.buffer=ib;const rr=GN(.62);this.conv.connect(rr);rr.connect(this.out);
      this.wet={m:GN(V.music),s:GN(V.sfx),a:GN(V.amb)};for(const k in this.wet)this.wet[k].connect(this.conv);
      /* ruídos (loop sem emenda audível) */
      const mk=(kind,secs)=>{const L=Math.floor(sr*secs),X=Math.floor(sr*.12),w=new Float32Array(L+X);let b0=0,b1=0,b2=0,br=0;
        for(let i=0;i<L+X;i++){const x=Math.random()*2-1;
          if(kind==='pink'){b0=.99765*b0+x*.099046;b1=.963*b1+x*.2965164;b2=.57*b2+x*1.0526913;w[i]=(b0+b1+b2+x*.1848)*.22}
          else if(kind==='brown'){br=(br+.02*x)/1.02;w[i]=br*3.5}else w[i]=x}
        const buf=c.createBuffer(1,L,sr),d=buf.getChannelData(0);
        for(let i=0;i<L;i++)d[i]=i<X?w[i]*Math.sin(i/X*Math.PI/2)+w[L+i]*Math.cos(i/X*Math.PI/2):w[i];return buf};
      this.nbuf={white:mk('white',2),pink:mk('pink',4),brown:mk('brown',4)};this.noiseBuf=this.nbuf.white;
      /* gerador antigo: vive num barramento próprio para poder fazer crossfade */
      this.legBus=GN(0);this.legBus.connect(this.mus);this.rev=this.wet.m;
      const del=c.createDelay(1);del.delayTime.value=.42;const fb=GN(.4),dl=c.createBiquadFilter();dl.type='lowpass';dl.frequency.value=2400;
      this.delIn=GN(1);this.delIn.connect(del);del.connect(dl);dl.connect(fb);fb.connect(del);dl.connect(this.legBus);dl.connect(this.rev);
      const ws2=c.createBufferSource();ws2.buffer=this.noiseBuf;ws2.loop=true;this.windF=c.createBiquadFilter();this.windF.type='bandpass';this.windF.frequency.value=420;this.windF.Q.value=.6;
      this.windG=GN(.05);ws2.connect(this.windF);this.windF.connect(this.windG);this.windG.connect(this.legBus);ws2.start();
      const lfo=c.createOscillator(),lg=GN(.03);lfo.frequency.value=.07;lfo.connect(lg);lg.connect(this.windG.gain);lfo.start();
      if(!oc)document.addEventListener('visibilitychange',()=>{try{document.hidden?this.ctx.suspend():this.ctx.resume()}catch(e){}});
      this.timer=setInterval(()=>this.tick(),90);
      this.go(this.mood);
    }catch(e){console.warn('áudio indisponível',e);this.ctx=null}
  },
  applyVol(){if(!this.ctx)return;const t=this.ctx.currentTime,V=this.vol,s=(g,v)=>g.gain.setTargetAtTime(v,t,.05);
    s(this.out,V.master);s(this.mus,V.music);s(this.sfx,V.sfx);s(this.amb,V.amb);s(this.wet.m,V.music);s(this.wet.s,V.sfx);s(this.wet.a,V.amb)},
  setMood(m){this.mood=m;if(this.ctx)this.go(m)},

  /* ---------- primitivas ---------- */
  v(o){ // voz de oscilador: envelope, filtro, vibrato, pan e envio de reverb; libera os nós ao terminar
    const c=this.ctx,k=o.k||'s';if(!c||this.nv[k]>=this.cap[k])return null;
    const t=o.t,d=Math.max(.04,o.d),a=Math.min(o.a==null?.008:o.a,d*.7);let r=Math.min(o.r||0,d-a-.005);if(o.sus)r=Math.max(r,.03);
    const os=c.createOscillator(),en=c.createGain(),nodes=[en];os.type=o.type||'sine';
    os.frequency.setValueAtTime(o.f,t);if(o.f2)os.frequency.exponentialRampToValueAtTime(Math.max(20,o.f2),t+Math.min(o.fd||d,d));
    if(o.det)os.detune.value=o.det;
    let n=os;
    if(o.lp){const f=c.createBiquadFilter();f.type='lowpass';f.frequency.setValueAtTime(o.lp,t);if(o.lp2)f.frequency.exponentialRampToValueAtTime(Math.max(60,o.lp2),t+d);f.Q.value=o.lq||.7;n.connect(f);n=f;nodes.push(f)}
    const e=en.gain,g=Math.max(.0002,o.g);e.setValueAtTime(.0001,t);e.linearRampToValueAtTime(g,t+a);
    if(o.sus){e.setValueAtTime(g,t+d-r);e.exponentialRampToValueAtTime(.0001,t+d)}else e.exponentialRampToValueAtTime(.0001,t+d);
    if(o.vib){const lg=c.createGain(),lf=c.createOscillator();lf.frequency.value=o.vib[0];lg.gain.setValueAtTime(0,t);lg.gain.setValueAtTime(0,t+o.vib[2]);lg.gain.linearRampToValueAtTime(o.vib[1],t+o.vib[2]+.35);lf.connect(lg);lg.connect(os.detune);lf.start(t);lf.stop(t+d+.05);nodes.push(lg,lf)}
    n.connect(en);let out=en;
    if(o.pan&&c.createStereoPanner){const p=c.createStereoPanner();p.pan.value=Math.max(-1,Math.min(1,o.pan));en.connect(p);out=p;nodes.push(p)}
    out.connect(o.dest||this.sfx);
    if(o.send){const sg=c.createGain();sg.gain.value=o.send;out.connect(sg);sg.connect(this.wet[k]);nodes.push(sg)}
    os.start(t);os.stop(t+d+.05);this.nv[k]++;if(this.log)this.log.push([k,t,t+d]);
    os.onended=()=>{this.nv[k]--;try{os.disconnect();nodes.forEach(x=>x.disconnect())}catch(_){}};
    return os},
  nz(o){ // rajada de ruído filtrado
    const c=this.ctx,k=o.k||'s';if(!c||this.nv[k]>=this.cap[k])return null;
    const t=o.t,d=Math.max(.02,o.d),a=Math.min(o.a==null?.004:o.a,d*.95),nodes=[];
    const s=c.createBufferSource();s.buffer=this.nbuf[o.b||'white'];s.loop=true;
    const fl=c.createBiquadFilter();fl.type=o.type||'bandpass';fl.frequency.setValueAtTime(o.f||1000,t);if(o.f2)fl.frequency.exponentialRampToValueAtTime(Math.max(40,o.f2),t+d);fl.Q.value=o.q||.7;
    const en=c.createGain(),g=Math.max(.0002,o.g==null?.1:o.g);en.gain.setValueAtTime(.0001,t);en.gain.linearRampToValueAtTime(g,t+a);en.gain.exponentialRampToValueAtTime(.0001,t+d);
    s.connect(fl);fl.connect(en);nodes.push(fl,en);let out=en;
    if(o.pan&&c.createStereoPanner){const p=c.createStereoPanner();p.pan.value=Math.max(-1,Math.min(1,o.pan));en.connect(p);out=p;nodes.push(p)}
    out.connect(o.dest||this.sfx);
    if(o.send){const sg=c.createGain();sg.gain.value=o.send;out.connect(sg);sg.connect(this.wet[k]);nodes.push(sg)}
    s.start(t,Math.random()*1.5);s.stop(t+d+.05);this.nv[k]++;if(this.log)this.log.push([k,t,t+d]);
    s.onended=()=>{this.nv[k]--;try{s.disconnect();nodes.forEach(x=>x.disconnect())}catch(_){}};
    return s},
  duck(d,h,r){const g=this.musDuck.gain,t=this.ctx.currentTime;if(this._dk>t&&g.value<1-d)return;const v=g.value;g.cancelScheduledValues(t);g.setValueAtTime(v,t);g.setTargetAtTime(1-d,t,.02);g.setTargetAtTime(1,t+h,r/3);this._dk=t+h},
  pl(f,t,d,g,pn,s){this.v({t,d,type:'triangle',f,g,a:.003,lp:4200,lp2:1200,pan:pn,send:s==null?.3:s});this.v({t,d:d*.5,type:'sine',f:f*2,g:g*.3,a:.002,pan:pn})},
  ping(f,t,d,g,pn,s){[[1,1,1],[2.76,.45,.55],[5.4,.22,.3]].forEach(([r,k,l])=>this.v({t,d:d*l,type:'sine',f:f*r,g:g*k,a:.002,pan:pn,send:s==null?.35:s}))},

  /* ---------- música: composição ---------- */
  MODES:{dorian:[0,2,3,5,7,9,10],aeolian:[0,2,3,5,7,8,10],major:[0,2,4,5,7,9,11],mixo:[0,2,4,5,7,9,10],lydian:[0,2,4,6,7,9,11],phryg:[0,1,3,5,7,8,10],harm:[0,2,3,5,7,8,11],locr:[0,1,3,5,6,8,10]},
  /* "grau:duração em tempos"; | separa compassos (4 tempos). Graus contam a partir da tônica; 7 = oitava acima. */
  THEME:'2:1.5 4:.5 6:1 5:1|4:2 2:.5 3:.5 1:1|2:1.5 4:.5 7:1 6:1|5:1.5 4:.5 3:1 1:1|4:1.5 6:.5 7:1 6:1|5:2 4:.5 5:.5 3:1|2:1.5 3:.5 4:1 3:1|4:3 3:1',
  BRIDGE:'5:3 4:1|6:2 4:2|7:3 6:1|8:4|9:1 8:1 7:2|6:1.5 7:.5 6:2|8:2 6:1 4:1|4:4',
  PAT:{ // [passo de 1/16, índice do acorde (0-2 grave, 3-5 agudo), velocidade]
    slow:[[0,0,1],[4,2,.7],[8,3,.8],[12,4,.65]],
    up8:[[0,0,1],[2,1,.65],[4,2,.72],[6,3,.8],[8,2,.7],[10,1,.62],[12,2,.7],[14,4,.72]],
    f16:[[0,0,1],[1,1,.5],[2,2,.6],[3,3,.65],[4,4,.8],[5,3,.55],[6,2,.6],[7,1,.55],[8,0,.9],[9,2,.5],[10,4,.65],[11,5,.7],[12,4,.75],[13,2,.55],[14,3,.6],[15,1,.5]],
    folk:[[0,0,1],[3,2,.6],[4,1,.75],[7,2,.6],[8,0,.9],[11,2,.6],[12,1,.75],[14,3,.65]]},
  BPAT:{sub:[[0,0,3,1],[8,0,1.9,.8]],pluck:[[0,0,1,1],[6,2,.5,.7],[8,0,1,.9],[14,2,.5,.7]]},
  BUS:{harp:{s:.30,d:.2},pluck:{s:.18,d:.12},flute:{s:.4,d:.15,lp:7500},str:{s:.4,lp:3200},strl:{s:.4,lp:3600,d:.1},stac:{s:.18,lp:3600},
    choir:{s:.65,fm:3},bell:{s:.5,d:.28},bass:{s:.04,lp:1200},drone:{s:.25},kick:{s:.06},taiko:{s:.45},frame:{s:.22},rim:{s:.18},shaker:{s:.08},snare:{s:.25},swell:{s:.35}},
  SONGS:{
    /* TÍTULO — o tema em Ré dórico: intro (motivo nos sinos) → tema (flauta) → variação (cordas em terças + coro) → ponte (coro, Sol dórico, crescendo) → retorno */
    title:{bpm:76,root:50,mode:'dorian',gain:.9,lay:.8,mix:{},sec:[
      {n:'intro',bars:4,prog:[0,0,0,2],drone:1,air:1,pad:[{i:'str',v:.4,from:1}],arp:{i:'harp',p:'slow',v:.5,from:2},mel:[{i:'bell',src:'th',from:0,n:2,at:2,sh:14,v:.7}]},
      {n:'A',bars:8,prog:[0,2,0,3,4,3,2,4],mel:[{i:'flute',src:'th',sh:7,v:.85}],pad:[{i:'str',v:.5}],arp:{i:'harp',p:'up8',v:.55},bass:{p:'sub',v:.8,from:2},perc:{frame:[0],v:.3,from:4}},
      {n:'B',bars:8,prog:[0,2,0,3,4,3,2,4],mel:[{i:'flute',src:'th',sh:7,v:.8},{i:'strl',src:'th',sh:7,h:-2,v:.55}],pad:[{i:'str',v:.45},{i:'choir',v:.4}],arp:{i:'harp',p:'f16',v:.5},bass:{p:'sub',v:.85},perc:{taiko:[0],frame:[8],v:.4},bell:{m:'phrase',v:.6}},
      {n:'C',bars:8,root:55,mode:'dorian',prog:[3,2,0,4,3,2,4,4],mel:[{i:'choir',src:'br',sh:0,v:.75},{i:'flute',src:'br',sh:7,v:.35}],pad:[{i:'str',v:.5}],arp:{i:'harp',p:'slow',v:.5},bass:{p:'sub',v:.7},bell:{m:'phrase',v:.6},roll:2,swell:2},
      {n:'D',bars:8,prog:[0,2,0,3,4,3,2,4],mel:[{i:'flute',src:'th',sh:7,v:.9},{i:'strl',src:'th',sh:7,h:-2,v:.6}],pad:[{i:'str',v:.5},{i:'choir',v:.45}],arp:{i:'harp',p:'up8',v:.65},bass:{p:'sub',v:.9},perc:{taiko:[0,8],frame:[4,12],v:.45},bell:{m:'phrase',v:.7},fade:2}]},
    /* VILA — o mesmo tema em Sol maior, ritmo de dança folk: harpa dedilhada sincopada, flauta, tambor de moldura e chocalho */
    hub:{bpm:96,root:55,mode:'major',gain:.9,lay:.6,mix:{},sec:[
      {n:'intro',bars:4,prog:[0,0,0,2],pad:[{i:'str',v:.3}],arp:{i:'pluck',p:'folk',v:.5,from:1},mel:[{i:'flute',src:'th',from:0,n:2,at:2,sh:7,v:.6}],perc:{frame:[0],v:.3,from:2}},
      {n:'A',bars:8,prog:[0,2,0,3,4,3,2,4],mel:[{i:'flute',src:'th',sh:7,v:.85}],pad:[{i:'str',v:.35}],arp:{i:'pluck',p:'folk',v:.55},bass:{p:'pluck',k:'pluck',v:.8},perc:{frame:[0,6,10],rim:[4,12],shaker:[2,6,10,14],v:.5}},
      {n:'B',bars:8,prog:[0,2,0,3,4,3,2,4],mel:[{i:'harp',src:'th',sh:7,h:2,hi:'flute',v:.8}],pad:[{i:'str',v:.35}],arp:{i:'pluck',p:'folk',v:.4},bass:{p:'pluck',k:'pluck',v:.85},perc:{kick:[0,8],frame:[6,10],rim:[4,12],shaker:[2,6,10,14],v:.5},bell:{m:'spark',v:.5}},
      {n:'C',bars:8,root:52,mode:'aeolian',prog:[3,2,0,4,3,2,4,4],mel:[{i:'flute',src:'br',sh:7,v:.7},{i:'strl',src:'br',sh:0,v:.4}],pad:[{i:'str',v:.45}],arp:{i:'harp',p:'slow',v:.55},bass:{p:'sub',v:.6},perc:{frame:[0],shaker:[2,10],v:.3},bell:{m:'phrase',v:.6}},
      {n:'D',bars:8,prog:[0,2,0,3,4,3,2,4],mel:[{i:'flute',src:'th',sh:7,v:.9},{i:'strl',src:'th',sh:7,h:-2,v:.55}],pad:[{i:'str',v:.4}],arp:{i:'pluck',p:'folk',v:.6},bass:{p:'pluck',k:'pluck',v:.9},perc:{kick:[0,8],frame:[6,10],rim:[4,12],shaker:[2,6,10,14],v:.5},bell:{m:'phrase',v:.6},fade:2}]}
  },
  parse(s){const o=[];let b=0;s.split('|').forEach(bar=>bar.trim().split(/\s+/).forEach(tk=>{const q=tk.split(':'),l=parseFloat(q[1]);if(q[0]!=='r')o.push({b,d:parseInt(q[0]),l});b+=l}));return o},
  comp(cfg){
    const TH=this.parse(this.THEME),BR=this.parse(this.BRIDGE),src={th:TH,br:BR};
    const tot=cfg.sec.reduce((a,s)=>a+s.bars,0)*16,ev=Array.from({length:tot},()=>[]);let b0=0;
    const add=(bar,st,i,m,l,v,p,L,x)=>{const s=(b0+bar)*16+st;if(s<0||s>=tot||!isFinite(m))return;ev[s].push({i,m,l,v,p:p||0,L:L||0,x:x||null})};
    for(const sec of cfg.sec){
      const root=sec.root!=null?sec.root:cfg.root,md=this.MODES[sec.mode||cfg.mode],B=sec.bars;
      const D=d=>root+md[((d%7)+7)%7]+12*Math.floor(d/7);
      const base=r=>{let x=D(r);while(x>=57)x-=12;while(x<45)x+=12;return x};
      const fv=bar=>sec.fade&&bar>=B-sec.fade?1-.6*((bar-(B-sec.fade)+1)/sec.fade):1;
      for(let bar=0;bar<B;bar++){
        const r=sec.prog[bar%sec.prog.length],bs=base(r),rl=[0,D(r+2)-D(r),D(r+4)-D(r)],T=[bs+12,bs+12+rl[1],bs+12+rl[2],bs+24,bs+24+rl[1],bs+24+rl[2]],f=fv(bar);
        for(const pd of sec.pad||[])if(bar>=(pd.from||0))for(let k=0;k<3;k++)add(bar,0,pd.i,T[k],4.1,pd.v*f,(k-1)*.35);
        if(sec.drone&&bar===0){add(0,0,'drone',bs-12,B*4,.8);}
        const ar=sec.arp;if(ar&&bar>=(ar.from||0)&&bar<(ar.to==null?B:ar.to))for(const q of this.PAT[ar.p])add(bar,q[0],ar.i,T[q[1]],1.5,ar.v*q[2]*f,-.5+q[1]*.2);
        const bx=sec.bass;if(bx&&bar>=(bx.from||0))for(const q of this.BPAT[bx.p])add(bar,q[0],'bass',bs-12+(q[1]?rl[2]:0),q[2],bx.v*q[3]*f,0,0,{k:bx.k});
        const pc=sec.perc;if(pc&&bar>=(pc.from||0))for(const k of['kick','frame','rim','shaker','taiko','snare'])if(pc[k])pc[k].forEach((st,j)=>add(bar,st,k,0,0,(pc.v||1)*f*(k==='shaker'&&j%2?.6:1),k==='shaker'?(j%2?.3:-.3):0));
        const bl=sec.bell;if(bl){if(bl.m==='phrase'&&bar%2===0)add(bar,0,'bell',T[2]+12,4,bl.v*f,.3);if(bl.m==='spark'){add(bar,6,'bell',T[4],2,bl.v*f,-.3);add(bar,14,'bell',T[5],2,bl.v*.6*f,.3)}}
        if(sec.roll&&bar>=B-sec.roll){for(let s=0;s<16;s++)add(bar,s,'frame',0,0,.2+.6*(((bar-(B-sec.roll))*16+s)/(sec.roll*16)),0);[0,8].forEach(s=>add(bar,s,'taiko',0,0,.35+.4*((bar-(B-sec.roll))/sec.roll)))}
        if(sec.swell&&bar===B-sec.swell)add(bar,0,'swell',0,sec.swell*4,.9);
        if(sec.air&&bar===0)add(0,0,'swell',0,B*4,.35,0,0,{lo:1});
        if(cfg.lay!=null&&sec.n!=='intro'){const lv=cfg.lay; /* camadas de combate: entram uma a uma conforme a tensão sobe */
          [0,6,10].forEach(s=>add(bar,s,'frame',0,0,.55*lv,0,1));[2,6,10,14].forEach((s,j)=>add(bar,s,'shaker',0,0,.4*lv,j%2?.3:-.3,1));
          for(let s=0;s<16;s+=2)add(bar,s,'bass',bs-12+(s%8===6?rl[2]:0),.5,.75*lv,0,2,{k:'pluck'});
          [0,8].forEach(s=>add(bar,s,'kick',0,0,.7*lv,0,2));[4,12].forEach(s=>add(bar,s,'rim',0,0,.8*lv,0,2));
          [0,8].forEach(s=>add(bar,s,'taiko',0,0,.7*lv,0,3));for(let s=0;s<16;s+=2)add(bar,s,'stac',T[(s>>1)%3],.4,.6*lv,((s>>1)%3-1)*.4,3);
          add(bar,0,'choir',T[0],4,.8*lv,-.2,4);add(bar,0,'choir',T[2],4,.8*lv,.2,4);add(bar,0,'bell',T[2]+12,4,.7*lv,0,4)}
      }
      for(const ml of sec.mel||[]){const S=src[ml.src||'th'],from=ml.from||0,n=ml.n||8,at=ml.at||0;
        for(const e of S){const sb=Math.floor(e.b/4);if(sb<from||sb>=from+n)continue;const bar=at+sb-from;if(bar>=B)continue;const st=Math.round((e.b-sb*4)*4),d=e.d+(ml.sh||0),f=fv(bar);
          add(bar,st,ml.i,D(d),e.l,ml.v*f,ml.p||0);if(ml.h!=null)add(bar,st,ml.hi||ml.i,D(d+ml.h),e.l,ml.v*.7*f,.2)}}
      b0+=B;
    }
    return{ev,tot}},
  newSong(name){
    const c=this.ctx,cfg=this.SONGS[name],q=this.comp(cfg),beat=60/cfg.bpm;
    const S={name,cfg,ev:q.ev,tot:q.tot,pos:0,beat,sd:beat/4,nextT:c.currentTime+.12,b:{},nodes:[],lv:[0,0,0,0,0],dead:false,kill:0,mix:cfg.mix||{}};
    S.bus=c.createGain();S.bus.gain.value=0;S.wb=c.createGain();S.wb.gain.value=0;S.bus.connect(this.mus);S.wb.connect(this.wet.m);
    S.Lg=[null,1,2,3,4].map(i=>{if(!i)return null;const g=c.createGain();g.gain.value=0;g.connect(S.bus);S.nodes.push(g);return g});
    const dIn=c.createGain(),dl=c.createDelay(2),dr=c.createDelay(2),fl=c.createGain(),fr=c.createGain(),lp=c.createBiquadFilter();
    dl.delayTime.value=dr.delayTime.value=beat*.75;fl.gain.value=fr.gain.value=.34;lp.type='lowpass';lp.frequency.value=2800;
    dIn.connect(lp);lp.connect(dl);dl.connect(fl);fl.connect(dr);dr.connect(fr);fr.connect(dl);
    if(c.createStereoPanner){const pL=c.createStereoPanner(),pR=c.createStereoPanner();pL.pan.value=-.7;pR.pan.value=.7;dl.connect(pL);pL.connect(S.bus);dr.connect(pR);pR.connect(S.bus);S.nodes.push(pL,pR)}else{dl.connect(S.bus);dr.connect(S.bus)}
    S.dl=dIn;S.nodes.push(dIn,dl,dr,fl,fr,lp,S.bus,S.wb);
    if(this.live.length>3){const o=this.live[0];o.dead=true;o.kill=0}
    this.live.push(S);return S},
  bu(S,n,L){const k=n+(L||0);if(S.b[k])return S.b[k];const c=this.ctx,cf=this.BUS[n]||{},g=c.createGain();g.gain.value=(S.mix[n]==null?1:S.mix[n]);let last=g;S.nodes.push(g);
    if(cf.lp){const f=c.createBiquadFilter();f.type='lowpass';f.frequency.value=cf.lp;f.Q.value=.5;g.connect(f);last=f;S.nodes.push(f)}
    if(cf.fm){const mix=c.createGain();mix.gain.value=cf.fm;[[780,1,8],[1180,.55,9],[2850,.22,10]].forEach(([fq,gg,q])=>{const b=c.createBiquadFilter();b.type='bandpass';b.frequency.value=fq;b.Q.value=q;const x=c.createGain();x.gain.value=gg;last.connect(b);b.connect(x);x.connect(mix);S.nodes.push(b,x)});S.nodes.push(mix);last=mix}
    last.connect(L?S.Lg[L]:S.bus);
    if(cf.s){const sg=c.createGain();sg.gain.value=cf.s;last.connect(sg);sg.connect(S.wb);S.nodes.push(sg)}
    if(cf.d){const dg=c.createGain();dg.gain.value=cf.d;last.connect(dg);dg.connect(S.dl);S.nodes.push(dg)}
    return S.b[k]=g},
  fade(S,to,X){const t=this.ctx.currentTime,g=to?(S.cfg.gain||1):0;for(const p of[S.bus.gain,S.wb.gain]){p.cancelScheduledValues(t);p.setValueAtTime(p.value,t);p.setTargetAtTime(g,t,Math.max(.0001,X/3))}if(!to){S.dead=true;S.kill=t+X+4.5}},
  free(S){S.nodes.forEach(n=>{try{n.disconnect()}catch(e){}})},
  run(S,upto,now){
    if(S.nextT<now-.12){const k=Math.ceil((now-S.nextT)/S.sd);S.pos=(S.pos+k)%S.tot;S.nextT+=k*S.sd} /* voltou de aba em segundo plano: ressincroniza sem rajada */
    let n=0;while(S.nextT<upto&&n++<4000){const l=S.ev[S.pos];for(let i=0;i<l.length;i++)this.ply(S,l[i],S.nextT);S.nextT+=S.sd;S.pos=(S.pos+1)%S.tot}},
  lvUp(S,now){const T=this.tension,TH=[0,.12,.35,.6,.85];for(let i=1;i<5;i++){const on=S.lv[i]>.5,tg=T>TH[i]-(on?.06:0)?1:0;S.lv[i]+=(tg-S.lv[i])*.3;if(S.lv[i]<.003&&!tg)S.lv[i]=0;S.Lg[i].gain.setTargetAtTime(S.lv[i]*(S.cfg.layG||1),now,.25)}},
  ply(S,e,t){if(e.L&&S.lv[e.L]<.05)return;const f=this.INS[e.i];if(!f)return;const j=(e.i==='harp'||e.i==='pluck'||e.i==='flute'||e.i==='strl'||e.i==='bell')?(Math.random()-.5)*.012:0;
    f.call(this,S,t+j,e.m,e.l*S.beat,e.v*this.R(.94,1.06),e.p,e.x||{},e.L)},
  INS:{
    harp(S,t,m,d,v,p,x,L){const f=this.fq(m),b=this.bu(S,'harp',L),o={k:'m',dest:b,pan:p};this.v({...o,t,d:1.5,type:'triangle',f,g:.3*v,a:.003,lp:1800+v*3200,lp2:700});this.v({...o,t,d:.8,type:'sine',f:f*2,g:.1*v,a:.002});this.nz({k:'m',dest:b,pan:p,t,d:.025,g:.05*v,f:3500,type:'highpass'})},
    pluck(S,t,m,d,v,p,x,L){const f=this.fq(m),b=this.bu(S,'pluck',L),o={k:'m',dest:b,pan:p};this.v({...o,t,d:.6,type:'sawtooth',f,g:.1*v,a:.002,lp:3400,lp2:450});this.v({...o,t,d:.5,type:'triangle',f,g:.2*v,a:.002});this.nz({k:'m',dest:b,pan:p,t,d:.02,g:.04*v,f:3000,type:'highpass'})},
    flute(S,t,m,d,v,p,x,L){const f=this.fq(m),b=this.bu(S,'flute',L),o={k:'m',dest:b,pan:p},dd=d+.12;this.v({...o,t,d:dd,type:'sine',f,g:.26*v,a:.06,r:.14,sus:1,vib:[5.1,10,.22]});this.v({...o,t,d:dd,type:'triangle',f:f*2,g:.05*v,a:.08,r:.12,sus:1});
      this.nz({k:'m',dest:b,pan:p,t,d:dd,g:.03*v,a:.05,f:f*2.2,q:2.5,b:'pink'});this.nz({k:'m',dest:b,pan:p,t,d:.07,g:.05*v,f:f*3,q:3})},
    str(S,t,m,d,v,p,x,L){const f=this.fq(m),b=this.bu(S,'str',L);for(const dt of[-7,7])this.v({k:'m',dest:b,pan:p,t,d:d+.5,type:'sawtooth',f,det:dt,g:.045*v,a:.45,r:.6,sus:1})},
    strl(S,t,m,d,v,p,x,L){const f=this.fq(m),b=this.bu(S,'strl',L);this.v({k:'m',dest:b,pan:p,t,d:d+.2,type:'sawtooth',f,det:-6,g:.05*v,a:.1,r:.25,sus:1,vib:[5.4,12,.3]});this.v({k:'m',dest:b,pan:p,t,d:d+.2,type:'sawtooth',f,det:6,g:.05*v,a:.1,r:.25,sus:1})},
    stac(S,t,m,d,v,p,x,L){const f=this.fq(m);this.v({k:'m',dest:this.bu(S,'stac',L),pan:p,t,d:.2,type:'sawtooth',f,g:.07*v,a:.005,lp:1800})},
    choir(S,t,m,d,v,p,x,L){const f=this.fq(m),b=this.bu(S,'choir',L),a=Math.min(.55,d*.45);this.v({k:'m',dest:b,pan:p,t,d:d+.7,type:'sawtooth',f,det:-6,g:.09*v,a,r:.8,sus:1,vib:[5,14,.5]});this.v({k:'m',dest:b,pan:p,t,d:d+.7,type:'sawtooth',f,det:6,g:.09*v,a,r:.8,sus:1})},
    bell(S,t,m,d,v,p,x,L){const f=this.fq(m),b=this.bu(S,'bell',L),dd=Math.max(d,2.4);[[1,.2,1],[2.76,.09,.55],[5.4,.045,.3]].forEach(([r,g,k])=>this.v({k:'m',dest:b,pan:p,t,d:dd*k,type:'sine',f:f*r,g:g*v,a:.002}))},
    bass(S,t,m,d,v,p,x,L){const f=this.fq(m),b=this.bu(S,'bass',L),o={k:'m',dest:b};
      if(x.k==='pluck'){this.v({...o,t,d:Math.min(d,.6)+.15,type:'triangle',f,g:.28*v,a:.004,lp:900,lp2:250});this.v({...o,t,d:.4,type:'sine',f,g:.2*v,a:.004})}
      else{this.v({...o,t,d:d+.1,type:'sine',f,g:.34*v,a:.02});this.v({...o,t,d:d+.1,type:'triangle',f,g:.1*v,a:.02,lp:500})}
      this.v({...o,t,d:.3,type:'sine',f:f*2,g:.07*v,a:.005})},
    drone(S,t,m,d,v,p,x,L){const f=this.fq(m),b=this.bu(S,'drone',L);this.v({k:'m',dest:b,t,d,type:'sine',f,g:.22*v,a:1.5,r:1.5,sus:1});this.v({k:'m',dest:b,t,d,type:'sine',f:f*1.5,g:.06*v,a:2,r:1.5,sus:1})},
    kick(S,t,m,d,v,p,x,L){const b=this.bu(S,'kick',L);this.v({k:'m',dest:b,t,d:.3,type:'sine',f:125,f2:42,fd:.12,g:.55*v,a:.002});this.nz({k:'m',dest:b,t,d:.012,g:.1*v,f:2500,type:'highpass'})},
    taiko(S,t,m,d,v,p,x,L){const b=this.bu(S,'taiko',L),o={k:'m',dest:b};this.v({...o,t,d:.7,type:'sine',f:100,f2:52,fd:.18,g:.6*v,a:.003});this.v({...o,t,d:1.1,type:'sine',f:46,g:.3*v,a:.01});this.nz({...o,t,d:.18,g:.3*v,f:220,q:.6})},
    frame(S,t,m,d,v,p,x,L){const b=this.bu(S,'frame',L),o={k:'m',dest:b,pan:p};this.v({...o,t,d:.24,type:'sine',f:170,f2:105,fd:.09,g:.38*v,a:.002});this.nz({...o,t,d:.09,g:.14*v,f:450,q:.7})},
    rim(S,t,m,d,v,p,x,L){const b=this.bu(S,'rim',L),o={k:'m',dest:b,pan:p};this.v({...o,t,d:.04,type:'triangle',f:1750,g:.09*v,a:.001});this.nz({...o,t,d:.05,g:.07*v,f:3200,q:2})},
    shaker(S,t,m,d,v,p,x,L){this.nz({k:'m',dest:this.bu(S,'shaker',L),pan:p,t,d:.07,g:.05*v,a:.02,f:6500,type:'highpass'})},
    snare(S,t,m,d,v,p,x,L){const b=this.bu(S,'snare',L),o={k:'m',dest:b};this.nz({...o,t,d:.2,g:.2*v,f:1900,q:.7});this.v({...o,t,d:.1,type:'sine',f:200,f2:140,g:.15*v})},
    swell(S,t,m,d,v,p,x,L){this.nz({k:'m',dest:this.bu(S,'swell',L),t,d,type:'bandpass',f:x.lo?500:700,f2:x.lo?1400:6500,q:.7,g:.16*v,a:d*.94,b:'pink'})}
  },

  /* ---------- transição entre áreas ---------- */
  go(m){
    const c=this.ctx;if(!c)return;const X=2.8,t=c.currentTime;
    if(this.SONGS[m]){
      if(!(this.cur&&!this.cur.dead&&this.cur.name===m)){if(this.cur)this.fade(this.cur,0,X);this.cur=this.newSong(m);this.fade(this.cur,1,X)}
      if(this.legOn){this.legOn=false;this.legOff=t+X+1;this.legBus.gain.setTargetAtTime(0,t,X/3)}
    }else{
      if(this.cur){this.fade(this.cur,0,X);this.cur=null}
      if(!this.legOn){this.legOn=true;this.step=0;this.nextT=t+.15}
      this.legBus.gain.setTargetAtTime(1,t,X/3);const cfg=this.moods[m]||this.moods.hub;if(this.windF)this.windF.frequency.setTargetAtTime(cfg.wind,t,1.5)
    }
    this.setAmb(this['A_'+m]?m:null)},
  setAmb(name){
    if((this.ambCur&&this.ambCur.name)===name)return;const X=2.8;
    if(this.ambCur)this.fadeA(this.ambCur,0,X);this.ambCur=null;
    if(name){this.ambCur=this.newAmb(name);this.fadeA(this.ambCur,1,X)}},

  /* ---------- ambiente ---------- */
  newAmb(name){const c=this.ctx,A={name,bus:c.createGain(),nodes:[],nx:{},dead:false,kill:0,lu:-9};A.bus.gain.value=0;A.bus.connect(this.amb);A.tick=this['A_'+name].call(this,A).tick;this.ambs.push(A);return A},
  fadeA(A,to,X){const t=this.ctx.currentTime,g=A.bus.gain;g.cancelScheduledValues(t);g.setValueAtTime(g.value,t);g.setTargetAtTime(to,t,Math.max(.0001,X/3));if(!to){A.dead=true;A.kill=t+X+3}},
  freeA(A){A.nodes.forEach(n=>{try{n.stop&&n.stop()}catch(e){}try{n.disconnect()}catch(e){}});try{A.bus.disconnect()}catch(e){}},
  loopN(A,kind,o){const c=this.ctx,s=c.createBufferSource();s.buffer=this.nbuf[kind];s.loop=true;
    const f=c.createBiquadFilter();f.type=o.type||'bandpass';f.frequency.value=o.f;f.Q.value=o.q||.6;const g=c.createGain();g.gain.value=o.g;s.connect(f);f.connect(g);g.connect(A.bus);A.nodes.push(s,f,g);
    if(o.lfo){const l=c.createOscillator(),lg=c.createGain(),l2=c.createGain();l.frequency.value=o.lfo[0];lg.gain.value=o.lfo[1];l2.gain.value=o.lfo[2];l.connect(lg);lg.connect(g.gain);l.connect(l2);l2.connect(f.frequency);l.start();A.nodes.push(l,lg,l2)}
    s.start(0,Math.random()*2);return g},
  A_title(A){const c=this.ctx;
    this.loopN(A,'pink',{f:360,q:.5,g:.06,lfo:[.05,.035,130]});this.loopN(A,'pink',{f:2600,q:.7,g:.006,lfo:[.09,.005,0]});
    [73.4,110].forEach((f,i)=>{const o=c.createOscillator(),g=c.createGain(),l=c.createOscillator(),lg=c.createGain();o.frequency.value=f;g.gain.value=.012;l.frequency.value=.04+i*.017;lg.gain.value=.01;l.connect(lg);lg.connect(g.gain);o.connect(g);g.connect(A.bus);o.start();l.start();A.nodes.push(o,g,l,lg)});
    return{tick:(now,up)=>{if(!A.nx.p)A.nx.p=now+this.R(1,3);while(A.nx.p<up){const f=pick([587.3,698.5,880,1046.5,1174.7,1396.9]);this.v({k:'a',dest:A.bus,t:A.nx.p,d:3.2,type:'sine',f,g:.016,a:.4,send:.8,pan:this.R(-.7,.7)});A.nx.p+=this.R(3,7)}}}},
  A_hub(A){
    this.loopN(A,'pink',{f:430,q:.5,g:.045,lfo:[.07,.03,150]});this.loopN(A,'pink',{f:4200,type:'highpass',q:.5,g:.008,lfo:[.11,.006,0]});
    A.fire=this.loopN(A,'brown',{f:260,type:'lowpass',q:.5,g:.02,lfo:[.8,.006,0]});A.fgN=0;
    const strike=(t,lv,pn)=>{if(lv<.03)return;const f0=pick([1040,1230,1410]),o={k:'a',dest:A.bus,pan:pn};
      this.nz({...o,t,d:.012,g:.26*lv,f:2600,type:'highpass'});this.v({...o,t,d:.12,type:'sine',f:160,f2:88,g:.2*lv,a:.002});
      [[1,.14,.55],[2.32,.09,.34],[4.25,.045,.2]].forEach(([r,g,d])=>this.v({...o,t,d,type:'sine',f:f0*r,g:g*lv,a:.001,send:.3}))};
    return{tick:(now,up)=>{const px=this.px;
      if(now-A.lu>.4){A.lu=now;A.fire.gain.setTargetAtTime(.012+.1*px.fire,now,.4)}
      if(!A.nx.fc)A.nx.fc=now+.2;if(!A.nx.fg)A.nx.fg=now+this.R(1.5,3);
      while(A.nx.fc<up){const t=Math.max(A.nx.fc,now);if(px.fire>.05)this.nz({k:'a',dest:A.bus,t,d:this.R(.01,.035),g:this.R(.02,.08)*(.2+px.fire),f:this.R(1500,4200),q:1.4,pan:px.fx*.8+this.R(-.15,.15)});A.nx.fc+=this.R(.05,.3)}
      while(A.nx.fg<up){const t=Math.max(A.nx.fg,now);if(A.fgN<=0)A.fgN=3+Math.floor(Math.random()*4);
        strike(t,.15+.85*px.forge,px.gx*.8);A.fgN--;
        if(A.fgN>0)A.nx.fg+=this.R(.5,.68);else{if(Math.random()<.6)this.nz({k:'a',dest:A.bus,t:t+.5,d:.7,g:.04*(.2+px.forge),f:5200,type:'highpass',a:.05,pan:px.gx*.8});A.nx.fg+=this.R(4,9)}}}}},
  _world(){ /* proximidade de fogo e forja na vila → volume e pan do ambiente */
    const px=this.px;let tf=.12,tg=.12;
    try{const m=G.map,p=G.player;
      if(G.state==='play'&&m&&p&&m.id==='hub'){
        if(this._pm!==m){this._pm=m;this._br=m.props.filter(q=>q.dyn==='brazier')}
        let bd=99,bx=0;for(const q of this._br){const d=Math.hypot(q.x+.5-p.x,q.y+.5-p.y);if(d<bd){bd=d;bx=q.x+.5}}
        tf=bd>=99?.12:.1+.9*Math.pow(clamp(1-bd/15,0,1),1.4);px.fx=clamp((bx-p.x)*.08,-.8,.8);
        const br=m.npcs.find(n=>n.id==='bram');if(br){const d=Math.hypot(br.x-p.x,br.y-p.y);tg=.1+.9*Math.pow(clamp(1-d/18,0,1),1.4);px.gx=clamp((br.x-p.x)*.08,-.8,.8)}
      }}catch(e){}
    px.fire+=(tf-px.fire)*.15;px.forge+=(tg-px.forge)*.15},

  tick(until){
    const c=this.ctx;if(!c)return;const now=c.currentTime,ahead=until||now+.5;
    this.tension+=((this.labT!=null?this.labT:this.tgtTension)-this.tension)*.08;this._world();
    for(let i=this.live.length-1;i>=0;i--){const S=this.live[i];if(S.dead){if(now>S.kill){this.free(S);this.live.splice(i,1)}continue}this.lvUp(S,now);this.run(S,ahead,now)}
    for(let i=this.ambs.length-1;i>=0;i--){const A=this.ambs[i];if(A.dead){if(now>A.kill){this.freeA(A);this.ambs.splice(i,1)}continue}A.tick(now,ahead)}
    if(this.legOn||now<this.legOff)this.legSched(now)},

  /* ---------- efeitos sonoros ---------- */
  GAP:{step:.12,hover:.03,click:.02,blip:.03,swing:.06,hit:.035,magic:.05,coin:.04,pickup:.05,dash:.1},
  PRI:{step:0,hover:0,click:0,blip:0,swing:1,dash:1,hit:1,magic:1,pickup:1,coin:1,heal:2,harvest:2,shield:2,chain:2,tele:2,nova:2,explode:2,error:2,crit:3,hurt:3,die:3,level:3,quest:3,open:3,portal:3,boss:3},
  p(name,x){ // efeitos sonoros: cada um tem ataque, corpo e cauda; tom e volume variam a cada chamada
    const c=this.ctx;if(!c||c.state!=='running')return;
    const now=c.currentTime,pr=this.PRI[name]||0,gp=this.GAP[name]||0;
    if(now-(this.lastP[name]||-9)<gp)return;this.lastP[name]=now;
    if(pr<2&&this.nv.s>this.cap.s*.6)return;
    const f=this.FX[name];if(!f)return;
    f.call(this,now+.006,Math.pow(2,this.R(-.5,.5)*.12),this.R(.88,1.08),x)},
  _surf(){try{const m=G.map,p=G.player;if(!m||!p)return'stone';const th=m.cfg&&m.cfg.theme,tl=m.tile[(p.y|0)*m.w+(p.x|0)];
    if(tl===3)return'water';if(th==='snow')return tl===0||tl===2?'ice':'snow';if(th==='lava')return tl===5?'rune':'ash';if(th==='abyss')return'ether';
    if(tl===5)return'rune';if(th==='cave'||th==='sanctum')return tl===1?'grass':'hollow';
    if(tl===1)return'grass';if(tl===2)return th==='ruins'?'stone':'dirt';if(tl===4)return'dirt';return'stone'}catch(e){return'stone'}},
  FX:{
    swing(t,F,g){const pn=this.R(-.35,.35);this.nz({t,d:.2,g:.2*g,f:650*F,f2:2600*F,q:.9,a:.05,pan:pn});this.nz({t:t+.03,d:.14,g:.07*g,f:5200,type:'highpass',a:.05,pan:pn});this.v({t,d:.17,type:'triangle',f:210*F,f2:430*F,g:.04*g,a:.06,pan:pn})},
    hit(t,F,g){const pn=this.R(-.25,.25),h=Math.random()<.35;
      this.nz({t,d:.02,g:.34*g,f:2600,type:'highpass',pan:pn});this.v({t,d:.16,type:'sine',f:(h?150:200)*F,f2:62,g:.5*g,a:.002,pan:pn});
      this.nz({t,d:.11,g:.25*g,f:(h?600:950)*F,q:.9,pan:pn});this.v({t,d:.2,type:'square',f:330*F,f2:140,g:.05*g,lp:1500,pan:pn});this.v({t:t+.005,d:.06,type:'triangle',f:1700*F,g:.04*g,pan:pn})},
    crit(t,F,g){this.duck(.3,.25,.4);
      this.nz({t,d:.025,g:.4*g,f:3000,type:'highpass'});this.v({t,d:.32,type:'sine',f:150*F,f2:42,g:.65*g,a:.002});
      this.v({t,d:.22,type:'sawtooth',f:280*F,f2:90,g:.14*g,lp:1900,lp2:400});this.nz({t,d:.18,g:.28*g,f:1300*F,q:.6});
      [[2400,.1,.5],[3560,.07,.38],[5100,.045,.28]].forEach(([f,a,d])=>this.v({t:t+.012,d,type:'sine',f:f*F,g:a*g,send:.4}));
      this.v({t:t+.03,d:.3,type:'triangle',f:1100*F,f2:2600*F,g:.07*g,a:.02,send:.3})},
    hurt(t,F,g){this.duck(.4,.3,.5);
      this.v({t,d:.4,type:'sawtooth',f:210*F,f2:68,g:.26*g,lp:800,lp2:260});this.v({t,d:.45,type:'sine',f:95*F,f2:38,g:.5*g,a:.003});
      this.v({t,d:.28,type:'triangle',f:311*F,g:.07*g,a:.01});this.v({t,d:.28,type:'triangle',f:330*F,g:.07*g,a:.01});
      this.nz({t,d:.2,g:.22*g,f:420,q:.7,type:'lowpass'});this.nz({t,d:.03,g:.2*g,f:1800})},
    magic(t,F,g){const pn=this.R(-.3,.3);
      this.v({t,d:.4,type:'sine',f:380*F,f2:1250*F,g:.2*g,a:.03,pan:pn,vib:[8,25,0],send:.25});this.v({t,d:.42,type:'triangle',f:760*F,f2:2500*F,g:.06*g,a:.05,pan:pn});
      [1318.5,1760,2093].forEach((f,i)=>this.pl(f*F,t+.04+i*.055,.35,.08*g,pn));this.nz({t,d:.3,g:.05*g,f:3800,type:'highpass',a:.07,pan:pn})},
    nova(t,F,g){this.duck(.45,.5,.6);
      this.v({t,d:.95,type:'sine',f:112*F,f2:30,g:.62*g,a:.004});this.v({t,d:.6,type:'sawtooth',f:230*F,f2:1250*F,g:.1*g,lp:2200,a:.05});
      this.nz({t,d:.75,g:.24*g,f:480,f2:4600,q:.5,a:.1,send:.2});this.nz({t,d:.5,g:.26*g,f:240,type:'lowpass'});
      [659.3,987.8,1318.5].forEach((f,i)=>this.ping(f*F,t+.22+i*.05,1.2,.07*g,0,.55))},
    shield(t,F,g){[523.3,659.3,784,1046.5].forEach((f,i)=>this.ping(f*F,t+i*.055,.9,.075*g,(i-1.5)*.25,.5));
      this.v({t,d:.8,type:'triangle',f:261.6*F,g:.11*g,a:.25,send:.4});this.v({t,d:.8,type:'sine',f:392*F,g:.08*g,a:.25});this.nz({t,d:.55,g:.04*g,f:6500,type:'highpass',a:.2})},
    chain(t,F,g){this.v({t,d:.22,type:'sine',f:125*F,f2:55,g:.3*g,a:.003});
      for(let i=0;i<5;i++){const tt=t+i*.045,pn=-.6+i*.3;this.nz({t:tt,d:.09,g:.2*g,f:(1800+i*550)*F,f2:900+i*200,q:3,pan:pn});this.v({t:tt,d:.08,type:'sawtooth',f:(170+this.R(0,90))*F,f2:800+this.R(0,400),g:.05*g,lp:2600,pan:pn})}
      this.nz({t:t+.1,d:.4,g:.06*g,f:4800,type:'highpass',a:.05,send:.2})},
    dash(t,F,g){const pn=this.R(-.3,.3);this.nz({t,d:.24,g:.17*g,f:450*F,f2:3300*F,q:.6,a:.05,pan:pn});this.nz({t:t+.06,d:.16,g:.07*g,f:3600,f2:800,q:.7,pan:pn});this.v({t,d:.2,type:'sine',f:170*F,f2:80,g:.1*g,a:.03})},
    pickup(t,F,g){[659.3,880,1318.5].forEach((f,i)=>this.pl(f*F,t+i*.045,.24,.1*g,0,.2))},
    coin(t,F,g){this.nz({t,d:.012,g:.08*g,f:5000,type:'highpass'});this.ping(1568*F,t,.38,.15*g,0,.3);this.ping(2349*F,t+.065,.6,.14*g,0,.35)},
    level(t,F,g){this.duck(.45,1.2,.8);
      [293.7,370,440,587.3,740,880].forEach((f,i)=>this.pl(f*F,t+i*.075,.9,.12*g,-.4+i*.15,.4));
      [293.7,370,440].forEach(f=>this.v({t:t+.1,d:1.9,type:'sawtooth',f:f*F,g:.05*g,lp:1900,a:.35,r:.6,sus:1}));
      this.ping(1174.7*F,t+.55,1.9,.12*g,0,.6);this.ping(1568*F,t+.62,1.7,.09*g,.3,.6);
      this.v({t,d:.9,type:'sine',f:73.4*F,g:.3*g,a:.01});this.nz({t:t+.1,d:1.4,g:.04*g,f:7200,type:'highpass',a:.5,send:.3})},
    click(t,F,g){this.v({t,d:.05,type:'triangle',f:900*F,f2:620*F,g:.06*g});this.nz({t,d:.012,g:.03*g,f:3000,type:'highpass'})},
    hover(t,F,g){this.v({t,d:.035,type:'sine',f:1500*F,g:.02*g})},
    portal(t,F,g){this.duck(.4,1,.8);
      this.v({t,d:1.5,type:'sine',f:90*F,f2:380,g:.4*g,a:.8});this.v({t,d:1.5,type:'triangle',f:450*F,f2:1900,g:.07*g,a:.8,send:.3});this.nz({t,d:1.45,g:.13*g,f:300,f2:5200,q:.5,a:1.1,send:.25});
      [880,1318.5,1760,2637].forEach((f,i)=>this.ping(f*F,t+.5+i*.14,1,.045*g,this.R(-.6,.6),.6));
      this.v({t:t+1.3,d:.55,type:'sine',f:84*F,f2:38,g:.45*g,a:.005});this.nz({t:t+1.3,d:.25,g:.16*g,f:700,f2:100,q:.6})},
    boss(t,F,g){this.duck(.55,1.4,1);
      this.v({t,d:1.8,type:'sawtooth',f:112*F,f2:34,g:.3*g,lp:750,lp2:200,a:.05});this.v({t,d:1.9,type:'sawtooth',f:117*F,f2:36,g:.18*g,lp:520,lp2:160,a:.08});
      this.v({t,d:2,type:'sine',f:56*F,f2:27,g:.5*g,a:.02});this.nz({t,d:1.5,g:.22*g,f:340,f2:90,q:.6,a:.08,send:.25});this.nz({t,d:.12,g:.3*g,f:1500,f2:300,q:.6});
      this.nz({t:t+.1,d:1.2,g:.12*g,b:'brown',f:600,type:'lowpass',a:.1});this.v({t:t+.2,d:1.3,type:'sawtooth',f:233*F,g:.04*g,lp:900,a:.3});this.v({t:t+.2,d:1.3,type:'sawtooth',f:220*F,g:.04*g,lp:900,a:.3})},
    die(t,F,g){this.duck(.25,.2,.4);this.v({t,d:.42,type:'sawtooth',f:300*F,f2:55,g:.13*g,lp:900,lp2:250});this.v({t,d:.38,type:'sine',f:130*F,f2:38,g:.32*g,a:.003});
      this.nz({t,d:.3,g:.14*g,f:900,f2:180,q:.6});this.nz({t:t+.03,d:.16,g:.12*g,f:600,type:'lowpass'})},
    heal(t,F,g){[523.3,659.3,784,1046.5].forEach((f,i)=>this.pl(f*F,t+i*.06,.55,.09*g,-.3+i*.2,.5));this.v({t,d:.6,type:'sine',f:700*F,f2:1400,g:.06*g,a:.2,send:.4});this.nz({t,d:.45,g:.03*g,f:6500,type:'highpass',a:.18})},
    blip(t,F,g){this.v({t,d:.045,type:'square',f:this.R(480,760),g:.018*g,lp:2200,a:.004})},
    open(t,F,g){this.duck(.3,.6,.6);
      this.v({t,d:.4,type:'sawtooth',f:130*F,f2:250,g:.09*g,lp:650,a:.05,vib:[18,30,0]});this.nz({t:t+.38,d:.025,g:.22*g,f:2800,q:2});this.v({t:t+.38,d:.06,type:'square',f:700*F,f2:420,g:.05*g,lp:1800});
      [784,987.8,1318.5,1568].forEach((f,i)=>this.ping(f*F,t+.46+i*.065,.85,.085*g,-.4+i*.27,.5));this.v({t:t+.45,d:.9,type:'triangle',f:392*F,g:.08*g,a:.2,send:.4});this.nz({t:t+.5,d:.6,g:.03*g,f:7000,type:'highpass'})},
    harvest(t,F,g){this.nz({t,d:.09,g:.16*g,f:2300,q:1});this.nz({t,d:.12,g:.1*g,f:600,type:'lowpass'});this.ping(1046.5*F,t+.04,.7,.1*g,-.2,.4);this.ping(1568*F,t+.1,.6,.08*g,.2,.4);this.nz({t:t+.05,d:.3,g:.03*g,f:6800,type:'highpass'})},
    quest(t,F,g){this.duck(.3,.8,.6);[[587.3,0],[698.5,.12],[880,.24],[1174.7,.42]].forEach(([f,o],i)=>this.ping(f*F,t+o,i===3?1.6:.7,.11*g,-.3+i*.2,.5));
      this.pl(293.7*F,t,.9,.1*g,0,.4);this.v({t,d:1.2,type:'triangle',f:293.7*F,g:.07*g,a:.15,send:.4})},
    tele(t,F,g){[0,.17].forEach(o=>{this.v({t:t+o,d:.3,type:'square',f:230*F,f2:340,g:.05*g,lp:1000,a:.01});this.v({t:t+o,d:.34,type:'sine',f:165*F,f2:250,g:.1*g,a:.01});this.nz({t:t+o,d:.1,g:.05*g,f:1400,q:2})})},
    explode(t,F,g){this.duck(.35,.4,.6);this.nz({t,d:.65,g:.34*g,f:1300,f2:75,q:.5,send:.25});this.v({t,d:.65,type:'sine',f:125*F,f2:27,g:.7*g,a:.003});this.v({t,d:.5,type:'sawtooth',f:95*F,f2:38,g:.14*g,lp:420});
      for(let i=0;i<6;i++)this.nz({t:t+.05+i*.05+this.R(0,.03),d:.035,g:.06*g,f:2600+this.R(0,1500),type:'highpass',pan:this.R(-.6,.6)});this.nz({t:t+.1,d:.9,g:.14*g,b:'brown',f:200,type:'lowpass',a:.1,send:.2})},
    error(t,F,g){this.v({t,d:.13,type:'square',f:210*F,f2:160,g:.07*g,lp:750,a:.005});this.v({t:t+.11,d:.2,type:'square',f:155*F,f2:105,g:.07*g,lp:600,a:.005})},
    step(t,F,g,x){const s=typeof x==='string'?x:this._surf(),pn=(this.foot^=1)?.12:-.12,w=this.R(.85,1.15);
      switch(s){
        case'grass':this.nz({t,d:.09,g:.05*g*w,f:3200*F,q:.5,pan:pn,a:.012});this.nz({t,d:.05,g:.035*g*w,f:380,type:'lowpass',pan:pn});this.nz({t:t+.02,d:.07,g:.02*g,f:6500,type:'highpass',pan:pn,a:.02});break;
        case'dirt':this.nz({t,d:.07,g:.06*g*w,f:1300*F,q:.8,pan:pn});this.nz({t,d:.07,g:.05*g*w,f:320,type:'lowpass',pan:pn});break;
        case'hollow':case'stone':this.nz({t,d:.035,g:.06*g*w,f:2300*F,q:2,pan:pn});this.v({t,d:.07,type:'sine',f:190*F,f2:120,g:.06*g*w,pan:pn,send:s==='hollow'?.5:.2});break;
        case'rune':this.nz({t,d:.035,g:.05*g*w,f:2300*F,q:2,pan:pn});this.v({t,d:.07,type:'sine',f:190*F,f2:120,g:.05*g*w,pan:pn});this.v({t:t+.01,d:.3,type:'sine',f:1480*F,g:.018*g,send:.5,pan:pn});break;
        case'snow':this.nz({t,d:.1,g:.05*g*w,f:2600*F,q:.7,pan:pn});this.nz({t:t+.03,d:.08,g:.04*g*w,f:3400*F,q:.7,pan:pn});this.nz({t,d:.08,g:.03*g,f:500,type:'lowpass',pan:pn});break;
        case'ice':this.nz({t,d:.03,g:.05*g*w,f:3500,q:2,pan:pn});this.v({t,d:.1,type:'sine',f:3300*F,g:.02*g,send:.3,pan:pn});break;
        case'water':this.nz({t,d:.16,g:.07*g*w,f:900,f2:2200,q:.7,pan:pn});this.v({t,d:.06,type:'sine',f:700*F,f2:1500,g:.03*g,pan:pn});break;
        case'ash':this.nz({t,d:.1,g:.06*g*w,f:700,type:'lowpass',pan:pn});this.nz({t,d:.04,g:.03*g,f:1800,pan:pn});break;
        case'ether':this.nz({t,d:.18,g:.035*g*w,f:700,a:.07,pan:pn});this.v({t,d:.35,type:'sine',f:330*F,g:.015*g,send:.6,a:.08,pan:pn});break;
        default:this.nz({t,d:.05,g:.03*g,f:260,q:1,pan:pn})}}
  },
  /* lvl = intensidade da trilha (0 calma … 5 chefe): cada camada nova entra conforme a dificuldade sobe */
  moods:{
    title:{lvl:0,bpm:62,arp:.5,ch:[[0,3,7],[-4,0,3],[3,7,10],[-2,2,5]],wind:380,pad:.9,tri:1},
    hub:{lvl:0,bpm:70,arp:.5,ch:[[0,3,7],[-4,0,3],[3,7,10],[-2,2,5]],wind:420,pad:.8,tri:1},
    forest:{lead:{type:'sine',g:.13,lp:0,oct:12},lvl:1,bpm:80,arp:.65,ch:[[0,3,7],[-2,2,5],[-4,0,3],[3,7,10]],wind:520,pad:.7,tri:1},
    cave:{lead:{type:'triangle',g:.1,lp:520,oct:-12},lvl:2,bpm:70,arp:.4,ch:[[0,3,7],[1,5,8],[-2,1,5],[0,3,7]],wind:220,pad:1,tri:0},
    bosque:{lead:{type:'sawtooth',g:.06,lp:700,oct:-5},lvl:3,bpm:88,arp:.5,ch:[[0,3,7],[-2,1,5],[-4,0,3],[-5,-1,2]],wind:200,pad:1.1,tri:0},
    sanctum:{lead:{type:'sine',g:.12,lp:0,oct:0},lvl:3,bpm:92,arp:.55,ch:[[0,4,7],[2,6,9],[-3,0,4],[5,8,12]],wind:300,pad:1,tri:0},
    torre:{lead:{type:'square',g:.035,lp:1500,oct:7},lvl:4,bpm:108,arp:.7,ch:[[0,1,7],[-1,2,6],[-3,0,4],[-6,-2,3]],wind:260,pad:1.1,tri:0},
    boss:{lvl:5,bpm:104,arp:.7,ch:[[0,3,7],[-4,0,3],[5,8,12],[7,11,14]],wind:260,pad:1,tri:0,drums:1},
    antiga:{lead:{type:'sine',g:.10,lp:900,oct:12},lvl:3,bpm:86,arp:.55,ch:[[0,3,7],[-2,2,5],[-5,-1,2],[-3,0,4]],wind:180,pad:1,tri:0},
    vulcao:{lead:{type:'sawtooth',g:.05,lp:900,oct:-12},lvl:4,bpm:112,arp:.6,ch:[[0,1,7],[-1,2,6],[-3,0,4],[-5,-2,2]],wind:160,pad:1.2,tri:0},
    gelo:{lead:{type:'triangle',g:.12,lp:2200,oct:12},lvl:3,bpm:76,arp:.5,ch:[[0,4,7],[2,6,9],[-3,0,4],[0,4,7]],wind:360,pad:1.1,tri:1},
    abismo:{lead:{type:'square',g:.03,lp:700,oct:-7},lvl:5,bpm:98,arp:.45,ch:[[0,1,6],[-2,1,5],[-4,-1,2],[-6,-2,3]],wind:120,pad:1.3,tri:0},
    ending:{lvl:0,bpm:60,arp:.6,ch:[[-4,0,3],[3,7,10],[-2,2,5],[0,3,7]],wind:500,pad:.9,tri:1}
  },
  legDur(){const cfg=this.moods[this.mood]||this.moods.hub;return 30/(cfg.bpm*(1+this.tension*.12))},
  legSched(now){let n=0;while(this.nextT<now+.45&&n++<8){this.legPlay(this.step,this.nextT);this.nextT+=this.legDur();this.step++}},
  legPlay(s,t){
    const cfg=this.moods[this.mood]||this.moods.hub,c=this.ctx,sd=this.legDur();
    const bar=Math.floor(s/8),ch=cfg.ch[bar%cfg.ch.length],base=110;
    const F=semi=>base*Math.pow(2,semi/12);
    if(s%8===0){
      const dur=sd*8*1.05;
      ch.forEach((sm,i)=>{
        this.tone(F(sm+12),t,dur,{type:cfg.tri?'triangle':'sawtooth',g:.05*cfg.pad,a:1.4,lp:cfg.tri?1400:700,det:(i-1)*6,dest:this.legBus});
        this.tone(F(sm+12),t,dur,{type:'sine',g:.04,a:1.2,det:6,dest:this.legBus})});
      this.tone(F(ch[0]-12),t,dur,{type:'sine',g:.16,a:.4,dest:this.legBus});
      if(this.mood==='boss'||this.tension>.6)this.tone(F(ch[0]-24),t,dur,{type:'sawtooth',g:.05,a:.2,lp:200,dest:this.legBus});
    }
    const pa=cfg.arp+this.tension*.25;
    if(Math.random()<pa){
      const LD=cfg.lead||{type:'triangle',g:.11,lp:0,oct:0};
      const pool=[...ch.map(x=>x+12+LD.oct),...ch.map(x=>x+24+LD.oct),ch[0]+19+LD.oct,ch[0]+26+LD.oct];
      const nt=pick(pool),f=F(nt);
      this.tone(f,t,sd*5,{type:LD.type,g:LD.g,a:.008,lp:LD.lp,dest:this.delIn});
      this.tone(f*2,t,sd*2.5,{type:'sine',g:.03,a:.005,dest:this.delIn});
    }
    /* camadas por intensidade: chuva de chiado, bumbo, caixa, baixo e acentos de melodia */
    const L=(cfg.lvl||0)+(this.tension>.6?1:0);
    if(L>=1&&s%2===1)this.noise(t,.05,{g:.03+.01*L,f:7000,q:1,type:'highpass',dest:this.legBus});
    if(L>=2&&(s%8===0||s%8===5||(L>=4&&s%8===2)))this.tone(F(ch[0]-24),t,.2,{type:'sine',g:.3,f2:40,a:.002,dest:this.legBus});
    if(L>=2&&s%8===4)this.noise(t,.16,{g:.1+.02*L,f:1800,q:.8,dest:this.legBus});
    if(L>=3&&s%2===0)this.tone(F(ch[(s>>1)%ch.length]-24),t,sd*1.8,{type:'sawtooth',g:.035+.01*(L-3),a:.01,lp:260+80*L,dest:this.legBus});
    if(L>=4&&s%4===2)this.tone(F(ch[0]+24),t,sd*.9,{type:'square',g:.02,a:.005,lp:2200,det:-8,dest:this.delIn});
    if(L>=5&&s%2===0)this.noise(t,.05,{g:.05,f:5200,q:1.2,type:'highpass',dest:this.legBus});
    if(L<2&&(cfg.drums||this.tension>.45)){
      const k=s%8===0||s%8===5;
      if(k)this.tone(120,t,.22,{type:'sine',g:.4,f2:38,a:.002,dest:this.legBus});
      if(s%8===4)this.noise(t,.16,{g:.12,f:1800,q:.8,dest:this.legBus});
      if(s%2===1&&(this.mood==='boss'||this.tension>.7))this.noise(t,.04,{g:.045,f:7000,q:1,type:'highpass',dest:this.legBus});
    }
  },
  tone(f,t,d,o={}){
    const c=this.ctx;if(!c)return;const {type='sine',g=.2,a=.01,f2=0,det=0,lp=0,dest=null}=o;
    const os=c.createOscillator(),gn=c.createGain();os.type=type;os.frequency.setValueAtTime(f,t);
    if(f2)os.frequency.exponentialRampToValueAtTime(Math.max(20,f2),t+d);os.detune.value=det;
    gn.gain.setValueAtTime(.0001,t);gn.gain.linearRampToValueAtTime(g,t+Math.min(a,d*.6));gn.gain.exponentialRampToValueAtTime(.0001,t+d);
    let n=os;if(lp){const fl=c.createBiquadFilter();fl.type='lowpass';fl.frequency.value=lp;os.connect(fl);n=fl}
    n.connect(gn);gn.connect(dest||this.sfx);if(dest===this.delIn)gn.connect(this.rev);os.start(t);os.stop(t+d+.05);
  },
  noise(t,d,o={}){
    const c=this.ctx;if(!c)return;const {g=.2,f=1000,q=1,type='bandpass',f2=0,dest=null}=o;
    const s=c.createBufferSource();s.buffer=this.noiseBuf;s.loop=true;const fl=c.createBiquadFilter();fl.type=type;fl.frequency.setValueAtTime(f,t);if(f2)fl.frequency.exponentialRampToValueAtTime(Math.max(30,f2),t+d);fl.Q.value=q;
    const gn=c.createGain();gn.gain.setValueAtTime(.0001,t);gn.gain.linearRampToValueAtTime(g,t+.01);gn.gain.exponentialRampToValueAtTime(.0001,t+d);
    s.connect(fl);fl.connect(gn);gn.connect(dest||this.sfx);s.start(t,Math.random());s.stop(t+d+.05)}
};
/* ---------- Laboratório de som: ouvir cada música, ambiente e efeito (Opções → Laboratório de som) ---------- */
Snd.lab=function(){
  let el=document.getElementById('sndlab');
  if(el){el.classList.remove('hidden');this.labOpen(el);return}
  const MUS=['title','hub','forest','cave','bosque','sanctum','torre','boss','antiga','vulcao','gelo','abismo','ending'];
  const GR={'Combate':['swing','hit','crit','hurt','die','dash','tele','explode','boss'],'Magias':['magic','nova','shield','chain','heal'],'Itens':['coin','pickup','open','harvest'],'Progresso':['level','quest','portal'],'Interface':['click','hover','blip','error']};
  const SUR=['grass','dirt','stone','hollow','rune','snow','ice','water','ash','ether'];
  const NM={swing:'Golpe (ar)',hit:'Acerto',crit:'Crítico',hurt:'Dano no herói',die:'Morte',dash:'Esquiva',tele:'Alerta de ataque',explode:'Explosão',boss:'Rugido de chefe',magic:'Magia',nova:'Nova',shield:'Égide',chain:'Corrente',heal:'Cura',coin:'Moeda',pickup:'Coletar',open:'Baú',harvest:'Cristal',level:'Subir de nível',quest:'Missão',portal:'Portal',click:'Clique',hover:'Foco',blip:'Fala',error:'Erro'};
  const css=document.createElement('style');
  css.textContent='#sndlab .card{width:min(94vw,780px)}#sndlab h3{margin:16px 0 6px;font:700 12px var(--sans);letter-spacing:.14em;text-transform:uppercase;color:var(--ether)}#sndlab .row{display:flex;flex-wrap:wrap;gap:6px}#sndlab .btn{padding:6px 11px;font-size:12px}#sndlab .btn.on{background:rgba(95,227,255,.4);box-shadow:0 0 10px rgba(95,227,255,.5)}#sndlab .meter{height:8px;border-radius:5px;background:#0a2230;overflow:hidden;margin-top:6px}#sndlab .meter i{display:block;height:100%;width:0;background:linear-gradient(90deg,#3fd,#fd5 80%,#f45)}#sndlab small{opacity:.75}#sndlab .st{font:12px var(--sans);opacity:.9;margin-top:4px;white-space:pre-line}';
  document.head.appendChild(css);
  el=document.createElement('div');el.id='sndlab';el.className='layer modal';el.style.zIndex=120;el.tabIndex=-1;
  const btn=(a,v,t,x)=>`<button class="btn ghost" data-${a}="${v}">${t}${x||''}</button>`;
  el.innerHTML=`<div class="card"><button class="close-x" data-x="1">✕</button><h2>Laboratório de som</h2>
   <small>Toque para ouvir. ● = composição nova · ○ = versão antiga (aguardando aprovação).</small>
   <h3>Músicas</h3><div class="row">${MUS.map(m=>btn('m',m,(this.SONGS[m]?'● ':'○ ')+m)).join('')}</div>
   <h3>Intensidade de combate (camadas)</h3><div class="row"><input type="range" min="0" max="100" value="0" id="sl-ten" style="flex:1;accent-color:var(--ether)"><b id="sl-tv" style="width:44px">0%</b>${btn('ten','auto','Auto (jogo)')}</div>
   <h3>Ambiente</h3><div class="row">${['title','hub'].map(m=>btn('a',m,m)).join('')}${btn('a','none','nenhum')}</div>
   <h3>Efeitos <label style="font-weight:400;text-transform:none;letter-spacing:0;margin-left:10px"><input type="checkbox" id="sl-rep"> repetir 5× (ouvir a variação)</label></h3>
   ${Object.keys(GR).map(g=>`<small>${g}</small><div class="row" style="margin-bottom:6px">${GR[g].map(f=>btn('fx',f,NM[f])).join('')}</div>`).join('')}
   <h3>Passos por piso</h3><div class="row">${SUR.map(s=>btn('su',s,s)).join('')}</div>
   <h3>Medidor</h3><div class="meter"><i id="sl-m"></i></div><div class="st" id="sl-st"></div></div>`;
  document.body.appendChild(el);
  const out=(f)=>{this.init();const rep=el.querySelector('#sl-rep').checked;for(let i=0;i<(rep?5:1);i++)setTimeout(f,i*(rep?260:0))};
  el.addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;const d=b.dataset;
    if(d.x){this.labClose(el);return}
    if(d.m){this.init();this.setMood(d.m);this.labMark(el)}
    else if(d.a){this.init();this.setAmb(d.a==='none'?null:d.a);this.labMark(el)}
    else if(d.fx)out(()=>this.p(d.fx));
    else if(d.su)out(()=>this.p('step',d.su));
    else if(d.ten){this.labT=null;el.querySelector('#sl-ten').value=0;el.querySelector('#sl-tv').textContent='auto'}});
  el.querySelector('#sl-ten').addEventListener('input',e=>{this.init();this.labT=e.target.value/100;el.querySelector('#sl-tv').textContent=e.target.value+'%'});
  el.addEventListener('keydown',e=>{e.stopPropagation();if(e.code==='Escape')this.labClose(el)});el.addEventListener('keyup',e=>e.stopPropagation());
  this.labOpen(el);
};
Snd.labOpen=function(el){
  this._labPrev=this.mood;this.init();
  if(this.ctx&&!this._an){this._an=this.ctx.createAnalyser();this._an.fftSize=1024;this.fin.connect(this._an)}
  const buf=this._an?new Float32Array(this._an.fftSize):null,bar=el.querySelector('#sl-m'),st=el.querySelector('#sl-st');let pk=-99;
  clearInterval(this._labTm);
  this._labTm=setInterval(()=>{if(!buf)return;this._an.getFloatTimeDomainData(buf);let m=0;for(let i=0;i<buf.length;i++){const a=Math.abs(buf[i]);if(a>m)m=a}
    const db=m>0?20*Math.log10(m):-99;pk=Math.max(db,pk-.6);bar.style.width=Math.max(0,Math.min(100,(pk+60)/60*100))+'%';
    st.textContent=`pico ${pk>-98?pk.toFixed(1):'−∞'} dBFS${pk>-1?'  ⚠ no limite':''}   ·   vozes: música ${this.nv.m} · efeitos ${this.nv.s} · ambiente ${this.nv.a}   ·   combate ${(this.tension*100|0)}%\ntocando: ${this.mood}${this.SONGS[this.mood]?'':' (versão antiga)'}`},100);
  this.labMark(el);el.focus();
};
Snd.labMark=function(el){el.querySelectorAll('[data-m]').forEach(b=>b.classList.toggle('on',b.dataset.m===this.mood));el.querySelectorAll('[data-a]').forEach(b=>b.classList.toggle('on',b.dataset.a===(this.ambCur?this.ambCur.name:'none')))};
Snd.labClose=function(el){el.classList.add('hidden');clearInterval(this._labTm);this.labT=null;try{if(this._an){this.fin.disconnect(this._an);this._an=null}}catch(e){}
  const m=(window.G&&G.state==='play'&&G.map&&G.map.cfg)?G.map.cfg.mood:this._labPrev;this.setMood(m||'title')};

/* ============ ENTRADA ============ */
const ACT={attack:['Space','KeyJ'],dash:['ShiftLeft','ShiftRight','KeyL'],s1:['KeyQ'],s2:['KeyE'],s3:['KeyR'],s4:['KeyT'],
  use:['KeyF'],pot:['KeyZ'],potE:['KeyX','KeyV'],inv:['KeyI'],chr:['KeyC'],qst:['KeyM'],pause:['Escape','KeyP'],tab:['Tab'],
  up:['KeyW','ArrowUp'],down:['KeyS','ArrowDown'],left:['KeyA','ArrowLeft'],right:['KeyD','ArrowRight']};
const DEF_ACT=JSON.parse(JSON.stringify(ACT));
const Input={keys:{},hits:{},vhold:{},vhit:{},stick:{x:0,y:0},mouse:{x:0,y:0,down:false,hit:false,used:false},touch:false,wheel:0,anyKey:false,
  is(a){return ACT[a].some(k=>this.keys[k])||!!this.vhold[a]},
  hit(a){return ACT[a].some(k=>this.hits[k])||!!this.vhit[a]},
  clear(){this.hits={};this.vhit={};this.mouse.hit=false;this.wheel=0;this.anyKey=false},
  axis(){let x=0,y=0;if(this.is('left'))x--;if(this.is('right'))x++;if(this.is('up'))y--;if(this.is('down'))y++;
    x+=this.stick.x;y+=this.stick.y;const l=Math.hypot(x,y);if(l>1){x/=l;y/=l}return{x,y}}};
addEventListener('keydown',e=>{
  if(window.G&&G.rebind)return;/* redefinindo tecla: o menu de controles captura */
  if(['Space','ArrowUp','ArrowDown','ArrowLeft','ArrowRight','Tab'].includes(e.code))e.preventDefault();
  if(!e.repeat){Input.hits[e.code]=true;Input.anyKey=true}Input.keys[e.code]=true;Input.mouse.used=false});
addEventListener('keyup',e=>{Input.keys[e.code]=false});
addEventListener('blur',()=>{Input.keys={};Input.vhold={};Input.stick.x=Input.stick.y=0});
addEventListener('wheel',e=>{Input.wheel+=Math.sign(e.deltaY)},{passive:true});

/* ============ ARTE PROCEDURAL ============ */
function mk(w,h){const c=document.createElement('canvas');c.width=w;c.height=h;return c}
function rgba(hex,a){const n=parseInt(hex.slice(1),16);return `rgba(${n>>16},${n>>8&255},${n&255},${a})`}
function glowDot(ctx,x,y,r,col,a){const g=ctx.createRadialGradient(x,y,0,x,y,r);g.addColorStop(0,rgba(col,a));g.addColorStop(1,rgba(col,0));ctx.fillStyle=g;ctx.fillRect(x-r,y-r,r*2,r*2)}

/* ---------- Cenário cinematográfico (intro + título) ---------- */
const Scene={
  ready:false,
  init(){
    if(this.ready)return;this.ready=true;const r=mulberry(4242);
    this.stars=Array.from({length:260},()=>({x:r(),y:r()*.6,s:r()*1.4+.3,p:r()*TAU}));
    this.towers=Array.from({length:11},(_,i)=>({x:.12+i*.076+r()*.03,w:.035+r()*.05,h:.45+r()*.4,j:Array.from({length:6},()=>r()),moss:r()}));
    this.trunks=Array.from({length:7},(_,i)=>({x:i<4?r()*.22:.78+r()*.22,w:.03+r()*.04,lean:(r()-.5)*.05}));
    this.leaves=Array.from({length:70},()=>({x:r(),y:r()*.16,s:30+r()*70,a:r()*TAU,c:r()}));
    this.vines=Array.from({length:18},()=>({x:r(),l:.08+r()*.3,ph:r()*TAU}));
    this.motes=Array.from({length:110},()=>({x:r(),y:r(),z:.3+r()*.9,ph:r()*TAU,w:r()<.25}));
    this.ferns=Array.from({length:14},()=>({x:r()<.5?r()*.3:.7+r()*.3,s:50+r()*90,a:(r()-.5)*1.4}));
  },
  pillar(ctx,x,top,bot,w,tone,warm){
    const g=ctx.createLinearGradient(x-w/2,0,x+w/2,0);
    g.addColorStop(0,'#0c1f28');g.addColorStop(.35,tone);g.addColorStop(.6,'#2c4d58');g.addColorStop(1,'#08151c');
    ctx.fillStyle=g;ctx.fillRect(x-w/2,top,w,bot-top);
    ctx.fillStyle='rgba(0,0,0,.35)';for(let i=1;i<5;i++)ctx.fillRect(x-w/2+w*i/5,top,1.5,bot-top);
    ctx.fillStyle='#1e3a44';ctx.fillRect(x-w*.68,top-w*.28,w*1.36,w*.3);
    ctx.fillStyle='#142a33';ctx.fillRect(x-w*.62,bot-w*.2,w*1.24,w*.24);
    const mg=ctx.createLinearGradient(0,bot-(bot-top)*.5,0,bot);mg.addColorStop(0,'rgba(40,120,70,0)');mg.addColorStop(1,'rgba(40,130,80,.6)');
    ctx.fillStyle=mg;ctx.fillRect(x-w/2,bot-(bot-top)*.5,w,(bot-top)*.5);
    if(warm){ctx.fillStyle=`rgba(255,170,70,${.12+warm*.1})`;ctx.fillRect(x-w/2,top,w*.25,bot-top)}
  },
  torch(ctx,x,y,t,s){
    const fl=.85+Math.sin(t*9+x)*.1+Math.sin(t*23+x*2)*.05;ctx.save();ctx.globalCompositeOperation='lighter';
    glowDot(ctx,x,y-s*2,s*14*fl,'#ff9a3c',.5);glowDot(ctx,x,y-s*2,s*5*fl,'#ffe2a0',.7);ctx.restore();
    ctx.fillStyle='#1b2a30';ctx.fillRect(x-s*3,y,s*6,s*3);
    ctx.fillStyle='#ffb347';ctx.beginPath();ctx.moveTo(x-s*1.6,y);ctx.quadraticCurveTo(x-s*1.4,y-s*3.4*fl,x,y-s*5.2*fl);ctx.quadraticCurveTo(x+s*1.4,y-s*3.4*fl,x+s*1.6,y);ctx.fill();
    ctx.fillStyle='#fff1b8';ctx.beginPath();ctx.moveTo(x-s*.8,y);ctx.quadraticCurveTo(x,y-s*3.6*fl,x+s*.8,y);ctx.fill();
  },
  crystal(ctx,x,y,w,h,t,hue){
    const pulse=.8+Math.sin(t*1.6+x)*.2;ctx.save();ctx.globalCompositeOperation='lighter';glowDot(ctx,x,y-h*.4,h*1.1*pulse,'#27d8ff',.35);ctx.restore();
    const gl=ctx.createLinearGradient(x-w,y-h,x+w,y);gl.addColorStop(0,'#e8ffff');gl.addColorStop(.45,'#4fe3ff');gl.addColorStop(1,'#0a7a96');
    ctx.fillStyle=gl;ctx.beginPath();ctx.moveTo(x-w,y);ctx.lineTo(x-w*.8,y-h*.72);ctx.lineTo(x,y-h);ctx.lineTo(x+w*.8,y-h*.72);ctx.lineTo(x+w,y);ctx.closePath();ctx.fill();
    ctx.fillStyle='rgba(0,40,60,.35)';ctx.beginPath();ctx.moveTo(x,y-h);ctx.lineTo(x+w*.8,y-h*.72);ctx.lineTo(x+w,y);ctx.lineTo(x+w*.1,y);ctx.closePath();ctx.fill();
    ctx.strokeStyle='rgba(255,255,255,.6)';ctx.lineWidth=1.2;ctx.beginPath();ctx.moveTo(x-w*.8,y-h*.7);ctx.lineTo(x,y-h);ctx.stroke();
  },
  paint(ctx,W,H,t,o={}){
    this.init();const mx=o.mx||0,my=o.my||0,dolly=o.dolly||0,night=o.night===undefined?0:o.night,reveal=o.reveal===undefined?1:o.reveal;
    ctx.save();ctx.clearRect(0,0,W,H);
    const sky=ctx.createLinearGradient(0,0,0,H);sky.addColorStop(0,'#02060b');sky.addColorStop(.3,'#07202c');sky.addColorStop(.58,'#0e5666');sky.addColorStop(1,'#06232d');
    ctx.fillStyle=sky;ctx.fillRect(0,0,W,H);
    // estrelas
    if(night>0){this.stars.forEach(s=>{ctx.globalAlpha=night*(.35+.65*Math.abs(Math.sin(t*.8+s.p)));ctx.fillStyle='#cfefff';ctx.fillRect(s.x*W,s.y*H,s.s,s.s)});ctx.globalAlpha=1;
      ctx.save();ctx.globalCompositeOperation='lighter';for(let i=0;i<3;i++){const gg=ctx.createLinearGradient(0,H*.1,0,H*.5);gg.addColorStop(0,'rgba(40,255,200,0)');gg.addColorStop(.5,`rgba(40,${200+i*20},255,${.06*night})`);gg.addColorStop(1,'rgba(40,120,255,0)');
        ctx.fillStyle=gg;ctx.beginPath();ctx.moveTo(0,H*(.18+i*.05));for(let x=0;x<=W;x+=40)ctx.lineTo(x,H*(.22+i*.05)+Math.sin(x*.004+t*.4+i)*H*.05);ctx.lineTo(W,H*.55);ctx.lineTo(0,H*.55);ctx.fill()}ctx.restore()}
    const L=(k,fn)=>{ctx.save();const sc=1+dolly*k*.55;ctx.translate(W/2+mx*k*W*.035,H*.62+my*k*H*.02);ctx.scale(sc,sc);ctx.translate(-W/2,-H*.62);fn();ctx.restore()};
    // luz distante
    ctx.save();ctx.globalCompositeOperation='lighter';const lg=ctx.createRadialGradient(W*.5,H*.44,0,W*.5,H*.44,H*.6);lg.addColorStop(0,`rgba(170,250,255,${.6*reveal})`);lg.addColorStop(.3,`rgba(60,200,230,${.3*reveal})`);lg.addColorStop(1,'rgba(20,100,140,0)');ctx.fillStyle=lg;ctx.fillRect(0,0,W,H);ctx.restore();
    // raios
    ctx.save();ctx.globalCompositeOperation='lighter';for(let i=0;i<7;i++){const a=(i-3)*.09+Math.sin(t*.2+i)*.02,x0=W*.5+(i-3)*W*.02;const g=ctx.createLinearGradient(0,0,0,H*.9);g.addColorStop(0,`rgba(170,250,255,${.14*reveal})`);g.addColorStop(1,'rgba(170,250,255,0)');
      ctx.fillStyle=g;ctx.beginPath();ctx.moveTo(x0-14,0);ctx.lineTo(x0+14,0);ctx.lineTo(x0+Math.tan(a)*H*.9+90,H*.9);ctx.lineTo(x0+Math.tan(a)*H*.9-90,H*.9);ctx.fill()}ctx.restore();
    // torres distantes
    L(.15,()=>{this.towers.forEach(tw=>{const x=tw.x*W,w=tw.w*W,h=tw.h*H,y=H*.78;const g=ctx.createLinearGradient(0,y-h,0,y);g.addColorStop(0,'#0d3340');g.addColorStop(1,'#0a2631');ctx.fillStyle=g;
      ctx.beginPath();ctx.moveTo(x-w/2,y);ctx.lineTo(x-w/2,y-h+tw.j[0]*30);ctx.lineTo(x-w*.2,y-h-tw.j[1]*20);ctx.lineTo(x+w*.1,y-h+tw.j[2]*25);ctx.lineTo(x+w/2,y-h-tw.j[3]*18);ctx.lineTo(x+w/2,y);ctx.fill();
      ctx.fillStyle=`rgba(40,140,110,${.25+tw.moss*.25})`;ctx.fillRect(x-w/2,y-h*.5,w,h*.5)});
      const m=ctx.createLinearGradient(0,H*.45,0,H*.82);m.addColorStop(0,'rgba(90,200,220,0)');m.addColorStop(1,'rgba(110,220,235,.35)');ctx.fillStyle=m;ctx.fillRect(-W*.2,H*.45,W*1.4,H*.4)});
    // troncos
    L(.35,()=>{this.trunks.forEach(tr=>{const x=tr.x*W,w=tr.w*W;const g=ctx.createLinearGradient(x-w,0,x+w,0);g.addColorStop(0,'#03090c');g.addColorStop(.5,'#0b2a26');g.addColorStop(1,'#020709');ctx.fillStyle=g;
      ctx.beginPath();ctx.moveTo(x-w,H*1.1);ctx.quadraticCurveTo(x-w*.6+tr.lean*W,H*.5,x-w*.5+tr.lean*W*2,-10);ctx.lineTo(x+w*.5+tr.lean*W*2,-10);ctx.quadraticCurveTo(x+w*.6+tr.lean*W,H*.5,x+w,H*1.1);ctx.fill()})});
    // pilares esquerda/direita
    [[-1,0],[1,0]].forEach(([sd])=>{for(let i=3;i>=0;i--){const k=.5+i*.12;L(k,()=>{const x=sd<0?W*(.1+i*.08):W*(.9-i*.08),w=W*(.05-i*.006),top=H*(.14+i*.07),bot=H*(.84-i*.05);this.pillar(ctx,x,top,bot,w,'#1f4350',sd<0?1:.4);
      this.torch(ctx,x+(sd<0?w*.8:-w*.8),bot-H*.03,t,1.5+(3-i)*.35)})}});
    // escadaria
    L(.7,()=>{const cx=W*.5,y0=H*.64,steps=9;for(let i=0;i<steps;i++){const f=i/steps,w=W*(.2-f*.1),y=y0+(steps-i)*H*.033;const g=ctx.createLinearGradient(0,y-H*.03,0,y);g.addColorStop(0,'#35606b');g.addColorStop(1,'#12303a');ctx.fillStyle=g;ctx.fillRect(cx-w,y-H*.033,w*2,H*.033);
      ctx.fillStyle='rgba(120,230,255,.12)';ctx.fillRect(cx-w,y-H*.033,w*2,2);ctx.fillStyle='rgba(30,120,90,.4)';ctx.fillRect(cx-w,y-H*.01,w*.35,H*.01)}});
    // dossel
    L(.9,()=>{ctx.fillStyle='#020a0a';ctx.fillRect(0,-30,W,H*.06);this.leaves.forEach(l=>{const g=ctx.createRadialGradient(l.x*W,l.y*H,0,l.x*W,l.y*H,l.s);g.addColorStop(0,l.c>.7?'#14614f':'#06201c');g.addColorStop(1,'rgba(2,10,10,0)');ctx.fillStyle=g;ctx.beginPath();ctx.ellipse(l.x*W,l.y*H,l.s*1.5,l.s*.7,l.a*.3,0,TAU);ctx.fill()});
      ctx.strokeStyle='rgba(8,50,40,.9)';ctx.lineWidth=2;this.vines.forEach(v=>{ctx.beginPath();ctx.moveTo(v.x*W,0);ctx.bezierCurveTo(v.x*W+Math.sin(t*.5+v.ph)*8,H*v.l*.4,v.x*W-Math.sin(t*.4+v.ph)*10,H*v.l*.7,v.x*W+Math.sin(t*.6+v.ph)*6,H*v.l);ctx.stroke()})});
    // névoa
    ctx.save();for(let i=0;i<3;i++){const y=H*(.55+i*.12),off=(t*8*(i+1))%W;const g=ctx.createLinearGradient(0,y-60,0,y+60);g.addColorStop(0,'rgba(120,220,235,0)');g.addColorStop(.5,`rgba(120,220,235,${.07+i*.02})`);g.addColorStop(1,'rgba(120,220,235,0)');ctx.fillStyle=g;ctx.fillRect(0,y-60,W,120)}ctx.restore();
    // primeiro plano
    L(1.2,()=>{const g=ctx.createLinearGradient(0,H*.88,0,H);g.addColorStop(0,'rgba(3,12,16,0)');g.addColorStop(1,'rgba(2,7,10,.95)');ctx.fillStyle=g;ctx.fillRect(0,H*.82,W,H*.3);
      this.crystal(ctx,W*.1,H*.97,W*.018,H*.16,t);this.crystal(ctx,W*.135,H*.99,W*.013,H*.2,t+1);this.crystal(ctx,W*.075,H*1,W*.012,H*.1,t+2);this.crystal(ctx,W*.9,H*1.0,W*.015,H*.14,t+3);this.crystal(ctx,W*.935,H*1.01,W*.011,H*.09,t+4);this.crystal(ctx,W*.26,H*1.02,W*.008,H*.06,t+5);
      ctx.fillStyle='#030d0d';this.ferns.forEach(f=>{ctx.save();ctx.translate(f.x*W,H*1.02);ctx.rotate(f.a);ctx.beginPath();ctx.moveTo(0,0);ctx.quadraticCurveTo(f.s*.3,-f.s*.8,f.s*.1,-f.s);ctx.quadraticCurveTo(-f.s*.2,-f.s*.5,0,0);ctx.fill();ctx.restore()})});
    // partículas
    ctx.save();ctx.globalCompositeOperation='lighter';this.motes.forEach(m=>{const x=((m.x+Math.sin(t*.3*m.z+m.ph)*.03+mx*.01*m.z)%1+1)%1*W,y=(((m.y-t*.012*m.z)%1)+1)%1*H;const a=(.3+.7*Math.abs(Math.sin(t*1.3+m.ph)))*(.5+m.z*.5);
      glowDot(ctx,x,y,(m.w?7:5)*m.z+2,m.w?'#ffbf6a':'#7ff3ff',a*.8)});ctx.restore();
    ctx.restore();
  }
};

/* ---------- Tiles do mundo ---------- */
const TT={STONE:0,GRASS:1,PATH:2,WATER:3,DIRT:4,RUNE:5,DARK:6};
const THEMES={
  ruins:{n:'ruins',amb:.42,amc:'22,14,6',base:{0:['#31464f','#2c414a','#36505a','#2e444d'],1:['#285040','#2c5845','#244a3a','#2a523f'],2:['#566d76','#4e656e','#5c747e','#52696f'],4:['#3d4a3c','#44503f','#394536','#414d3a'],5:['#2a3f4a','#2d4452','#283c47','#2b414c'],6:['#1e2d36','#223340','#1b2a33','#202f39']},water:'#0e5a74',mote:'#7ff3ff'},
  forest:{n:'forest',amb:.52,amc:'16,14,4',base:{0:['#2e444a','#2a3f45','#32484f','#2c4147'],1:['#1f5240','#22593f','#1b4a38','#235c45'],2:['#4a5a52','#44544c','#506058','#485850'],4:['#3a4636','#404c3a','#364232','#3d4937'],5:['#27414a','#2a4650','#243c45','#28434c'],6:['#18303a','#1c3540','#152b33','#1a323c']},water:'#0c6a78',mote:'#9bffd0'},
  cave:{n:'cave',amb:.68,amc:'16,9,12',base:{0:['#2b2f4a','#272b45','#2f3350','#2a2e48'],1:['#27353f','#2a3a45','#233138','#283640'],2:['#3b4066','#363b5f','#41466e','#383d62'],4:['#34304a','#38344f','#302c44','#36324c'],5:['#262c52','#2a3158','#232849','#282e54'],6:['#181a30','#1b1d36','#15172a','#191b32']},water:'#14407a',mote:'#9aa8ff'},
  sanctum:{n:'sanctum',amb:.66,amc:'14,8,16',base:{0:['#1f2848','#222c4e','#1c2441','#202a4a'],1:['#1f2848','#222c4e','#1c2441','#202a4a'],2:['#2e3a68','#323f72','#2a3560','#303c6c'],4:['#1f2848','#222c4e','#1c2441','#202a4a'],5:['#243060','#283568','#202b58','#263262'],6:['#12182e','#151b34','#10152a','#131a30']},water:'#1a3c88',mote:'#7fdcff'},
  lava:{n:'lava',amb:.6,amc:'30,8,4',base:{0:['#3a2420','#41291f','#36221b','#3f2720'],1:['#4a2a1c','#52301e','#462818','#4e2c1c'],2:['#5e3a2a','#654030','#58362a','#603c2c'],4:['#3a2a22','#40302a','#36261e','#3e2c24'],5:['#5a2a20','#622e22','#552818','#5e2b20'],6:['#24140f','#2a1812','#20120d','#26160f']},water:'#c2400a',mote:'#ffb36a'},
  snow:{n:'snow',amb:.5,amc:'10,18,30',base:{0:['#9fb8c8','#94aebf','#a8c2d2','#9ab3c4'],1:['#c8dfe8','#bcd6e2','#d0e6ef','#c2dbe6'],2:['#dbeef6','#d0e6f0','#e2f2f8','#d6ebf4'],4:['#8aa6b8','#7e9bae','#93afc1','#86a2b5'],5:['#7aa6c6','#7098bc','#84aed0','#789fc0'],6:['#4c6a84','#456078','#52708a','#4a6680']},water:'#7fd8ff',mote:'#e8fbff'},
  abyss:{n:'abyss',amb:.7,amc:'12,4,20',base:{0:['#2a1a40','#2e1e46','#261638','#2c1b42'],1:['#2a2050','#2e2458','#26194a','#2c2254'],2:['#3e2a62','#43306a','#3a275c','#40295f'],4:['#2a1c3a','#2e2040','#281a36','#2c1e3c'],5:['#4a2a72','#50307a','#442868','#4c2c74'],6:['#160c26','#1a0f2c','#130a22','#170d28']},water:'#5a1a8a',mote:'#d28cff'}
};

/* ============ PIXEL ART PROCEDURAL (estilo HD-2D) ============ */
/* 1 px de arte = 2 px de mundo. Tile = 24x20 px de arte. */
const AP=2,TW=24,TH=17;
const hex3=s=>[parseInt(s.slice(1,3),16),parseInt(s.slice(3,5),16),parseInt(s.slice(5,7),16)];
function hash2(a,b){let h=(Math.imul(a|0,374761393)+Math.imul(b|0,668265263))|0;h=Math.imul(h^(h>>>13),1274126177);return((h^(h>>>16))>>>0)/4294967296}

/* Quantiza: bordas duras (alfa) e paleta reduzida => aparência de pixel art */
function pixelize(c,step=20,keepShadow=true){
  const x=c.getContext('2d'),w=c.width,h=c.height,id=x.getImageData(0,0,w,h),d=id.data;
  for(let i=0;i<d.length;i+=4){
    const a=d[i+3];
    if(a>=118){d[i+3]=255;d[i]=Math.min(255,Math.round(d[i]/step)*step);d[i+1]=Math.min(255,Math.round(d[i+1]/step)*step);d[i+2]=Math.min(255,Math.round(d[i+2]/step)*step)}
    else if(keepShadow&&a>26&&d[i]<34&&d[i+1]<34&&d[i+2]<44){d[i+3]=a>80?110:60}
    else d[i+3]=0;
  }
  x.putImageData(id,0,0);return c;
}

/* Paletas por tema (arte do chão) */
const PAL={
  ruins:{stone:['#4d5d7c','#586a8c','#425170','#65789a','#4a5878'],mortar:'#232b42',hi:'#8197bb',
    path:['#6d6b7e','#78768b','#5e5d70','#827f93'],pmort:'#2c2a3c',
    grass:['#2c5a4a','#366a52','#264a3c','#3d7a5a'],grassHi:'#7fc486',dirt:['#5c4636','#6c5441','#4c392c','#745a44'],
    leaf:['#c9622b','#a8431f','#e8963c','#7e321a','#d9a03a'],rune:'#5fe3ff',dark:['#252f46','#2a3550','#202a40'],water:'#17496a',waterHi:'#4aa6c8'},
  forest:{stone:['#3b5660','#466470','#324a54','#527682'],mortar:'#16262c',hi:'#7fb2b8',
    path:['#5b6a5c','#66786a','#4e5d50','#728476'],pmort:'#202c24',
    grass:['#1f5a40','#27704c','#194a34','#2f8458'],grassHi:'#9bffd0',dirt:['#4a4a34','#585a3e','#3c3c2a','#62664a'],
    leaf:['#3fa07a','#2c7a5c','#7ed6a4','#1f5a48','#b8f0b0'],rune:'#5fe3ff',dark:['#16303a','#1b3a46','#122a33'],water:'#115e6a',waterHi:'#52d0c0'},
  cave:{stone:['#3c3f64','#464a74','#33365a','#51558a'],mortar:'#161830',hi:'#8d93e0',
    path:['#4a4e78','#555a88','#404468','#60659a'],pmort:'#1c1e38',
    grass:['#27424a','#2c4e56','#20363c','#355c64'],grassHi:'#8ae6d4',dirt:['#3c3652','#46405e','#322e46','#504a6c'],
    leaf:['#7a6ad0','#5a4cae','#a99cff','#40348a','#c8c0ff'],rune:'#7fd0ff',dark:['#181a34','#1c1f3c','#141630'],water:'#17408a',waterHi:'#5a8cff'},
  sanctum:{stone:['#2b3562','#323e72','#262e56','#3b4882'],mortar:'#111633',hi:'#7a8fe0',
    path:['#3a4682','#42508f','#323c70','#4c5aa0'],pmort:'#151a3a',
    grass:['#262f5c','#2c3768','#202850','#34417a'],grassHi:'#8ab0ff',dirt:['#2c3262','#343b6e','#262b54','#3c4580'],
    leaf:['#7fb0ff','#5a88e0','#b8d4ff','#3c5cb0','#e0ecff'],rune:'#7fdcff',dark:['#10153a','#141a44','#0e1232'],water:'#1a3c88',waterHi:'#6a9cff'},
  lava:{stone:['#4a2a22','#573127','#3e231b','#643a2c'],mortar:'#1e0f0b',hi:'#e0744a',
    path:['#5e3a2a','#6a4432','#523224','#734c38'],pmort:'#24130d',
    grass:['#4a2418','#55291c','#3e1e14','#632f20'],grassHi:'#ff9a4a',dirt:['#3a2a22','#44322a','#32241d','#4a3a30'],
    leaf:['#ff7a2a','#e0501a','#ffb04a','#a83010','#ffd070'],rune:'#ff9a4a',dark:['#24130d','#2a170f','#1e100b'],water:'#c2400a',waterHi:'#ffb03a'},
  snow:{stone:['#8aa6b8','#98b2c2','#7c98aa','#a6c0ce'],mortar:'#4a6478',hi:'#e8fbff',
    path:['#b8d0dc','#c4dae4','#aac4d2','#cce2ec'],pmort:'#6a8498',
    grass:['#c8e2ec','#d4eaf2','#bcd8e4','#dff2f8'],grassHi:'#ffffff',dirt:['#7a98aa','#86a4b6','#6e8c9e','#92b0c2'],
    leaf:['#9fdcf0','#7cc8e6','#e8fbff','#5aa8d0','#c0ecff'],rune:'#9fefff',dark:['#4c6a84','#557690','#45627a'],water:'#7fd8ff',waterHi:'#e8fbff'},
  abyss:{stone:['#2e2048','#36264f','#281a40','#3e2c5c'],mortar:'#120a22',hi:'#a070e0',
    path:['#3a2a58','#43306a','#342452','#4c3878'],pmort:'#150e28',
    grass:['#2a2060','#302868','#261c56','#382c76'],grassHi:'#d28cff',dirt:['#2a1c3a','#32223f','#261a34','#3a2a4c'],
    leaf:['#c060ff','#9a40d8','#e0a0ff','#6a2aa8','#f0c8ff'],rune:'#d28cff',dark:['#160c26','#1a0f2c','#130a22'],water:'#5a1a8a',waterHi:'#c060ff'}
};
const PALRGB={};
function palRGB(th){if(PALRGB[th])return PALRGB[th];const P=PAL[th],o={};for(const k in P){o[k]=Array.isArray(P[k])?P[k].map(hex3):hex3(P[k])}return PALRGB[th]=o}

/* ---- Chão pré-renderizado (1 canvas por mapa) ---- */
function bakeGround(m){
  const W=m.w,H=m.h,gw=W*TW,gh=H*TH,P=palRGB(m.theme),seed=m.cfg.seed;
  const c=mk(gw,gh),x=c.getContext('2d'),img=x.createImageData(gw,gh),d=img.data;
  const nA=makeNoise(seed+11),nB=makeNoise(seed+23),nC=makeNoise(seed+37);
  const sa=mk(gw,gh),sb=mk(gw,gh),xa=sa.getContext('2d'),xb=sb.getContext('2d'),ia=xa.createImageData(gw,gh),ib=xb.createImageData(gw,gh);
  const tileAt=(px,py)=>{let tx=((px+(nA(px*.07,py*.07)-.5)*11)/TW)|0,ty=((py+(nA(px*.07+31,py*.07+17)-.5)*9)/TH)|0;if(tx<0)tx=0;else if(tx>=W)tx=W-1;if(ty<0)ty=0;else if(ty>=H)ty=H-1;return m.tile[ty*W+tx]};
  const out=[0,0,0];
  const cobble=(px,py,stones,mort,hi)=>{
    const wx=(nC(px*.13,py*.13)-.5)*2.4,wy=(nC(px*.13+9,py*.13+3)-.5)*2.4,yy=py+wy,row=Math.floor(yy/7),v=Math.floor(yy-row*7);
    const hr=hash2(row,1),cw=7+((hr*3)|0),xx=px+wx+Math.floor(hr*cw*2)+((row&1)*3),col=Math.floor(xx/cw),u=Math.floor(xx-col*cw);
    const hs=hash2(row*131+col,7),base=stones[(hs*stones.length)|0],br=(hash2(col,row+99)-.5)*16+(nB(px*.03,py*.03)-.5)*14;
    let r,g,b;
    if(u===0||v===0||(u===cw-1&&v===6)||(u===1&&v===1&&hs>.5)){r=mort[0];g=mort[1];b=mort[2]}
    else if(u===1||v===1){r=base[0]*.9+hi[0]*.1+14;g=base[1]*.9+hi[1]*.1+14;b=base[2]*.9+hi[2]*.1+16}
    else if(u===cw-1||v===6){r=base[0]-20;g=base[1]-18;b=base[2]-14}
    else{const sp=hash2(px,py);r=base[0]+br;g=base[1]+br;b=base[2]+br;if(sp<.06){r-=12;g-=12;b-=10}else if(sp>.95){r+=12;g+=12;b+=14}}
    out[0]=r;out[1]=g;out[2]=b;
  };
  for(let py=0;py<gh;py++){
    for(let px=0;px<gw;px++){
      const tt=tileAt(px,py),i=(py*gw+px)*4;let r=0,g=0,b=0;
      if(tt===TT.WATER){
        const n=nA(px*.05+py*.02,py*.09),k=(n-.5)*30;
        const e1=tileAt(px+3,py+3),e2=tileAt(px-3,py-3);
        if(e1!==TT.WATER||e2!==TT.WATER){const f=hash2(px,py)<.5?1:.7;r=P.waterHi[0]*f*.7;g=P.waterHi[1]*f*.7;b=P.waterHi[2]*f*.7}
        else{r=P.water[0]+k;g=P.water[1]+k*1.2;b=P.water[2]+k*1.2;if(((py+Math.floor(n*8))&7)===0){r+=14;g+=22;b+=28}}
        const hh=hash2(px*3,py*5);if(hh<.018){const o=(py*gw+px)*4;ia.data[o]=200;ia.data[o+1]=245;ia.data[o+2]=255;ia.data[o+3]=255}else if(hh>.985){const o=(py*gw+px)*4;ib.data[o]=190;ib.data[o+1]=240;ib.data[o+2]=255;ib.data[o+3]=255}
      }else if(tt===TT.STONE||tt===TT.PATH||tt===TT.DARK){
        if(tt===TT.PATH)cobble(px,py,P.path,P.pmort,P.hi);else if(tt===TT.DARK)cobble(px,py,P.dark,[8,10,20],P.dark[1]);else cobble(px,py,P.stone,P.mortar,P.hi);
        r=out[0];g=out[1];b=out[2];
      }else if(tt===TT.RUNE){
        cobble(px,py,P.dark,[10,14,26],P.dark[1]);r=out[0];g=out[1];b=out[2];
        const tx=(px/TW)|0,ty=(py/TH)|0,u=px-tx*TW,v=py-ty*TH,rn=(a,bb)=>m.tile[Math.max(0,Math.min(H-1,bb))*W+Math.max(0,Math.min(W-1,a))]===TT.RUNE;
        let line=false,soft=false;
        const L=!rn(tx-1,ty),R_=!rn(tx+1,ty),T=!rn(tx,ty-1),B=!rn(tx,ty+1);
        if(L&&u===2||R_&&u===TW-3||T&&v===2||B&&v===TH-3)line=true;
        if(L&&(u===1||u===3)||R_&&(u===TW-2||u===TW-4)||T&&(v===1||v===3)||B&&(v===TH-2||v===TH-4))soft=true;
        const cu=u-12,cv=v-10;if(((tx+ty)&1)===0){if((Math.abs(cu)<=3&&cv===0)||(Math.abs(cv)<=3&&cu===0))line=true;else if(Math.abs(cu)<=4&&Math.abs(cv)<=4&&(Math.abs(cu)===4||Math.abs(cv)===4)&&(Math.abs(cu)+Math.abs(cv)<7))soft=true}else{if(Math.abs(cu)<=1&&Math.abs(cv)<=1)line=true;else if(Math.abs(cu)<=2&&Math.abs(cv)<=2)soft=true}
        if(line){r=P.rune[0];g=P.rune[1];b=P.rune[2]}else if(soft){r=r*.5+P.rune[0]*.3;g=g*.5+P.rune[1]*.3;b=b*.5+P.rune[2]*.3}
      }else if(tt===TT.GRASS){
        const n=nB(px*.06,py*.06),sp=hash2(px,py);const G0=P.grass;let col=G0[n<.35?0:n<.55?1:n<.75?2:3];
        r=col[0];g=col[1];b=col[2];
        if(sp<.07){r*=.78;g*=.78;b*=.78}else if(sp>.93){r=P.grassHi[0]*.55+r*.45;g=P.grassHi[1]*.55+g*.45;b=P.grassHi[2]*.55+b*.45}
        else if(sp>.89&&hash2(px>>2,py>>2)<.5){r=r*1.25;g=g*1.25;b=b*1.15}
      }else{ // DIRT
        const n=nB(px*.07,py*.07),sp=hash2(px,py),D=P.dirt,col=D[n<.3?0:n<.55?1:n<.8?2:3];r=col[0];g=col[1];b=col[2];
        if(sp<.08){r*=.8;g*=.8;b*=.8}else if(sp>.94){r*=1.18;g*=1.18;b*=1.12}
      }
      // folhas de outono espalhadas (qualquer chão)
      if(tt!==TT.WATER&&tt!==TT.RUNE&&tt!==TT.DARK){
        const lh=hash2(px>>1,py>>1),dens=(tt===TT.DIRT?.06:tt===TT.GRASS?.02:.028)*(nB(px*.04+50,py*.04)>.45?1.6:.5);
        if(lh<dens){const lc=P.leaf[(hash2(px>>1,(py>>1)+7)*P.leaf.length)|0];const sh=(px&1)?.86:1;r=lc[0]*sh;g=lc[1]*sh;b=lc[2]*sh}
      }
      // variação grande de luminosidade (sujeira, umidade)
      const big=(nB(px*.018+7,py*.018+7)-.5)*18;r+=big;g+=big;b+=big;
      d[i]=r<0?0:r>255?255:r;d[i+1]=g<0?0:g>255?255:g;d[i+2]=b<0?0:b>255?255:b;d[i+3]=255;
    }
  }
  x.putImageData(img,0,0);xa.putImageData(ia,0,0);xb.putImageData(ib,0,0);
  m.ground=c;m.wsp=m.water.length?[sa,sb]:null;
}

/* ---- Utilitários de desenho em pixel ---- */
function actx(w,h){const c=mk(w,h),x=c.getContext('2d');x.imageSmoothingEnabled=false;return[c,x]}
const RR=(x,X,Y,W,H,col)=>{x.fillStyle=col;x.fillRect(Math.round(X),Math.round(Y),Math.round(W),Math.round(H))};
function blob(x,cx,cy,rx,ry,cols){ // elipse sombreada (escuro, médio, claro)
  const el=(ox,oy,a,b,col)=>{x.fillStyle=col;for(let j=-b;j<=b;j++){const w=Math.round(a*Math.sqrt(Math.max(0,1-(j*j)/(b*b+.01))));x.fillRect(Math.round(cx+ox-w),Math.round(cy+oy+j),w*2+1,1)}};
  el(0,1,rx,ry,cols[0]);el(-rx*.08,-ry*.08,rx*.9,ry*.9,cols[1]);if(cols[2])el(-rx*.28,-ry*.35,rx*.5,ry*.45,cols[2]);if(cols[3])el(-rx*.4,-ry*.5,rx*.2,ry*.2,cols[3]);
}
function brickRect(x,X,Y,W,H,cols,mort,seed,rowH=6,bw=9){
  for(let j=0;j*rowH<H;j++){const y0=Y+j*rowH,hh=Math.min(rowH,H-j*rowH),off=(j&1)*Math.floor(bw/2);
    for(let i=-1;i*bw<W+bw;i++){const x0=X+i*bw-off,x1=x0+bw;const cx0=Math.max(X,x0),cx1=Math.min(X+W,x1);if(cx1<=cx0)continue;const c=cols[(hash2(i+seed,j*7)*cols.length)|0],hs=hash2(i,j+seed);
      RR(x,cx0,y0,cx1-cx0,hh,mort);RR(x,cx0+1,y0+1,cx1-cx0-1,hh-1,c);RR(x,cx0+1,y0+1,cx1-cx0-1,1,'rgba(255,255,255,.14)');RR(x,cx0+1,y0+hh-1,cx1-cx0-1,1,'rgba(0,0,0,.22)');if(hs>.7)RR(x,cx0+2+((hs*3)|0),y0+2,2,1,'rgba(255,255,255,.1)')}}
}
const mossPx=(x,X,Y,w,h,seed)=>{for(let j=0;j<h;j++)for(let i=0;i<w;i++){const q=hash2(X+i+seed,Y+j);if(q<.5*(1-j/h)+.1)RR(x,X+i,Y+j,1,1,q<.2?'#3d8a54':'#2c6a40')}};

/* ---- Sprites de objetos ---- */
const PropCache={};
function propSprite(type,v,theme){
  const key=type+v+theme;if(PropCache[key])return PropCache[key];
  const cave=theme==='cave'||theme==='sanctum',P=PAL[theme]||PAL.ruins,r=mulberry(v*977+type.length*31+theme.length);
  let W=64,H=64,ax=32,ay=60;const dims={tree:[76,92,38,88],pillar:[30,76,15,72],pillar_b:[40,76,15,72],wall:[28,48,14,46],crystal:[48,60,24,56],rock:[40,28,20,25],stalag:[30,60,15,56],statue:[38,76,19,72],chest:[30,26,15,24],brazier:[26,34,13,31],lamp:[18,56,9,54],mush:[30,20,15,18],bones:[34,16,17,12],flower:[34,22,17,16],rubble:[34,16,17,12],node:[44,52,22,48],barrel:[22,26,11,24],crate:[26,34,13,30],well:[44,60,22,56],fence:[28,22,14,20],house:[116,120,58,116]};
  if(dims[type])[W,H,ax,ay]=dims[type];
  const[c,x]=actx(W,H);
  const shadow=(w,h,a=.35)=>{x.fillStyle=`rgba(0,0,0,${a})`;x.beginPath();x.ellipse(ax,ay,w,h,0,0,TAU);x.fill()};
  switch(type){
    case'tree':{
      const aut=theme==='ruins'&&(v&3)!==1;
      const col=theme==='forest'?['#0c3b3a','#1b7a68','#35c49a','#9ffff0']:aut?['#6a2418','#b6492a','#e2843a','#f4c25a']:['#1d3d30','#2f6e48','#5aa458','#b4de78'];
      shadow(16,5);
      RR(x,ax-3,ay-34,7,34,'#2c1d14');RR(x,ax-3,ay-34,3,34,'#4a3222');RR(x,ax+2,ay-34,2,34,'#1a110c');RR(x,ax-6,ay-4,13,4,'#2c1d14');RR(x,ax-6,ay-4,4,4,'#4a3222');
      RR(x,ax-9,ay-30,6,2,'#2c1d14');RR(x,ax+4,ay-36,7,2,'#2c1d14');
      const bl=[[0,-52,17,15],[-14,-44,13,11],[14,-44,13,11],[-8,-62,13,11],[9,-60,12,10],[0,-40,15,10],[-18,-52,9,8],[18,-53,9,8]];
      bl.forEach(([ox,oy,rx,ry])=>blob(x,ax+ox,ay+oy,rx,ry,[col[0],col[0],null]));
      bl.forEach(([ox,oy,rx,ry])=>blob(x,ax+ox-1,ay+oy-2,rx*.86,ry*.82,[col[1],col[1],null]));
      bl.forEach(([ox,oy,rx,ry],i)=>{if(i%2===0||i===3)blob(x,ax+ox-3,ay+oy-5,rx*.55,ry*.5,[col[2],col[2],null])});
      for(let i=0;i<46;i++){const px=ax+Math.round((r()-.5)*44),py=ay-36-Math.round(r()*42);RR(x,px,py,2,1,r()<.5?col[3]:col[0])}
      if(theme==='forest'){for(let i=0;i<10;i++)RR(x,ax+Math.round((r()-.5)*40),ay-36-Math.round(r()*42),1,1,'#e8fff8')}
      break}
    case'pillar':case'pillar_b':{
      const br=type==='pillar_b',top=br?ay-34-Math.round(r()*10):ay-66;shadow(10,3);
      RR(x,ax-6,top,13,ay-top-4,'#586c80');RR(x,ax-6,top,4,ay-top-4,'#7f96ac');RR(x,ax+3,top,4,ay-top-4,'#3c4c5e');
      for(let j=top+2;j<ay-6;j+=2){RR(x,ax-3,j,1,1,'#3a4a5c');RR(x,ax,j+1,1,1,'#3a4a5c')}
      if(br){for(let i=-6;i<=6;i++){const hh=Math.round(hash2(i,v)*5);RR(x,ax+i,top-hh,1,hh,'#586c80')}RR(x,ax-6,top-1,13,1,'#7f96ac')}
      else{RR(x,ax-9,top-5,19,5,'#6b8498');RR(x,ax-9,top-5,19,1,'#9bb2c6');RR(x,ax-7,top-8,15,3,'#586c80');RR(x,ax-7,top-8,15,1,'#8aa2b6')}
      RR(x,ax-9,ay-8,19,4,'#4a5c70');RR(x,ax-10,ay-4,21,4,'#3a4a5c');RR(x,ax-10,ay-4,21,1,'#6a8094');
      mossPx(x,ax-8,ay-18,16,14,v);if(!br){mossPx(x,ax-6,top+2,13,8,v+5);RR(x,ax,ay-46,2,8,'#7ff3ff');RR(x,ax,ay-46,2,1,'#e0ffff')}
      break}
    case'wall':{
      const cols=cave?['#3e4270','#484e80','#363a64']:['#5a6a82','#667690','#4e5c74'],mt=cave?'#161830':'#1c2433';
      RR(x,ax-13,ay-44,26,8,cave?'#6a70b0':'#8aa0bc');RR(x,ax-13,ay-44,26,1,'#c0d4ea');RR(x,ax-13,ay-37,26,1,'rgba(0,0,0,.4)');
      brickRect(x,ax-13,ay-36,26,34,cols,mt,v+3);RR(x,ax-13,ay-2,26,2,'rgba(0,0,0,.35)');mossPx(x,ax-12,ay-44,24,10,v);mossPx(x,ax-13,ay-16,10,14,v+9);break}
    case'crystal':{
      shadow(14,4);const n=3+(v%3);
      for(let i=0;i<n;i++){const bx=ax+Math.round((i-(n-1)/2)*8+(r()-.5)*4),h=24+Math.round(r()*26),w=4+Math.round(r()*3);
        const base=ay-1-Math.round(r()*2);
        x.fillStyle='#0b6e8c';x.beginPath();x.moveTo(bx-w,base);x.lineTo(bx-w+1,base-h*.7);x.lineTo(bx,base-h);x.lineTo(bx+w-1,base-h*.7);x.lineTo(bx+w,base);x.fill();
        x.fillStyle='#4fe3ff';x.beginPath();x.moveTo(bx-w,base);x.lineTo(bx-w+1,base-h*.7);x.lineTo(bx,base-h);x.lineTo(bx-1,base-h*.4);x.lineTo(bx-1,base);x.fill();
        x.fillStyle='#c8ffff';x.beginPath();x.moveTo(bx-w+1,base-h*.6);x.lineTo(bx,base-h);x.lineTo(bx-1,base-h*.55);x.fill();RR(x,bx-1,base-h+2,1,2,'#ffffff')}
      break}
    case'rock':{
      shadow(15,4);const h=14+Math.round(r()*8);
      x.fillStyle=cave?'#2c3052':'#3c4a5c';x.beginPath();x.moveTo(ax-15,ay);x.lineTo(ax-13,ay-h*.6);x.lineTo(ax-5,ay-h);x.lineTo(ax+6,ay-h*.92);x.lineTo(ax+14,ay-h*.5);x.lineTo(ax+16,ay);x.fill();
      x.fillStyle=cave?'#4a4f80':'#667a8e';x.beginPath();x.moveTo(ax-15,ay);x.lineTo(ax-13,ay-h*.6);x.lineTo(ax-5,ay-h);x.lineTo(ax-2,ay-h*.5);x.lineTo(ax-5,ay);x.fill();
      x.fillStyle='rgba(0,0,0,.3)';x.beginPath();x.moveTo(ax+6,ay-h*.92);x.lineTo(ax+14,ay-h*.5);x.lineTo(ax+16,ay);x.lineTo(ax+5,ay);x.fill();if(!cave)mossPx(x,ax-8,ay-h,16,6,v);break}
    case'stalag':{
      shadow(10,3);const h=34+Math.round(r()*14);x.fillStyle='#262a50';x.beginPath();x.moveTo(ax-9,ay);x.lineTo(ax-4,ay-h*.6);x.lineTo(ax,ay-h);x.lineTo(ax+4,ay-h*.55);x.lineTo(ax+9,ay);x.fill();
      x.fillStyle='#4c5290';x.beginPath();x.moveTo(ax-9,ay);x.lineTo(ax-4,ay-h*.6);x.lineTo(ax,ay-h);x.lineTo(ax-2,ay-h*.5);x.lineTo(ax-3,ay);x.fill();break}
    case'statue':{
      shadow(15,4);RR(x,ax-12,ay-8,24,8,'#3c4c5e');RR(x,ax-12,ay-8,24,2,'#6a8094');RR(x,ax-10,ay-14,20,6,'#4a5c70');RR(x,ax-10,ay-14,20,1,'#7f96ac');
      x.fillStyle='#586c80';x.beginPath();x.moveTo(ax-8,ay-14);x.quadraticCurveTo(ax-8,ay-38,ax-5,ay-46);x.lineTo(ax+5,ay-46);x.quadraticCurveTo(ax+8,ay-38,ax+8,ay-14);x.fill();
      x.fillStyle='#7f96ac';x.fillRect(ax-8,ay-40,3,26);x.fillStyle='#3c4c5e';x.fillRect(ax+4,ay-40,4,26);
      blob(x,ax,ay-52,6,6,['#3c4c5e','#586c80','#7f96ac']);RR(x,ax-3,ay-52,6,4,'#10181e');RR(x,ax-3,ay-51,2,1,'#7ff3ff');RR(x,ax+1,ay-51,2,1,'#7ff3ff');
      RR(x,ax-1,ay-40,2,22,'#9bb2c6');RR(x,ax-4,ay-42,8,2,'#b8d0e0');mossPx(x,ax-9,ay-14,18,8,v);break}
    case'chest':{
      shadow(12,3);const open=v===1;RR(x,ax-12,ay-12,24,12,'#5a3a22');RR(x,ax-12,ay-12,24,2,'#7a5232');RR(x,ax+8,ay-12,4,12,'#3c2616');
      if(open){RR(x,ax-12,ay-26,24,6,'#4a2f1b');RR(x,ax-12,ay-26,24,1,'#6a4528');RR(x,ax-11,ay-14,22,3,'#bff9ff');RR(x,ax-11,ay-14,22,1,'#ffffff')}
      else{RR(x,ax-12,ay-20,24,8,'#6a4528');RR(x,ax-12,ay-20,24,2,'#8a5c34');RR(x,ax+8,ay-20,4,8,'#4a2f1b')}
      RR(x,ax-12,ay-8,24,2,'#c8a24a');RR(x,ax-12,ay-8,24,1,'#f0d070');RR(x,ax-2,ay-open?-14:-16,4,6,'#c8a24a');RR(x,ax-8,ay-10,1,2,'#8ff0ff');RR(x,ax+7,ay-10,1,2,'#8ff0ff');break}
    case'brazier':{
      shadow(10,3);RR(x,ax-3,ay-14,7,14,'#2a363e');RR(x,ax-3,ay-14,2,14,'#46606c');RR(x,ax-7,ay-4,15,4,'#34464e');RR(x,ax-7,ay-4,15,1,'#5a7480');
      RR(x,ax-9,ay-20,19,6,'#3c505a');RR(x,ax-9,ay-20,19,1,'#7f98a4');RR(x,ax-8,ay-15,17,2,'#202c33');RR(x,ax-7,ay-22,15,3,'#c0561c');RR(x,ax-5,ay-23,11,2,'#ff8a2a');break}
    case'lamp':{
      shadow(5,2);RR(x,ax-1,ay-40,3,40,'#242c36');RR(x,ax-1,ay-40,1,40,'#46525e');RR(x,ax-4,ay-3,9,3,'#2e3844');
      RR(x,ax-5,ay-52,11,12,'#1c222a');RR(x,ax-4,ay-51,9,10,'#ffcf6a');RR(x,ax-4,ay-51,9,3,'#fff0a8');RR(x,ax,ay-51,1,10,'#7a5a22');RR(x,ax-6,ay-54,13,3,'#2e3844');RR(x,ax-2,ay-56,5,2,'#46525e');break}
    case'mush':{
      shadow(10,3,.25);for(let i=0;i<3;i++){const bx=ax+(i-1)*7+Math.round(r()*2),h=4+Math.round(r()*6);RR(x,bx,ay-h,2,h,'#1a2a2f');
        const cc=cave?(i%2?['#7a4fd0','#b07fff']:['#4f5fd0','#7f8fff']):(i%2?['#1fa88a','#6fffe0']:['#188a70','#4fd8a8']);blob(x,bx+1,ay-h-1,4,3,[cc[0],cc[0],cc[1]])}break}
    case'bones':{
      for(let i=0;i<4;i++){const bx=ax-10+Math.round(r()*18),by=ay-6+Math.round(r()*4);RR(x,bx,by,6+Math.round(r()*3),1,'#c4d0d0');RR(x,bx,by+1,6,1,'#6a7878')}
      blob(x,ax+5,ay-5,4,3,['#9aa8a8','#cdd8d6','#eef6f4']);RR(x,ax+3,ay-6,1,2,'#10181c');RR(x,ax+6,ay-6,1,2,'#10181c');break}
    case'flower':{
      for(let i=0;i<5;i++){const bx=ax-12+Math.round(r()*24),by=ay-2-Math.round(r()*5),h=4+Math.round(r()*4);RR(x,bx,by-h,1,h,'#1c5a3a');const fc=['#ffd9a0','#bff9ff','#ff9ab0','#ffffff'][i%4];RR(x,bx-1,by-h-1,3,1,fc);RR(x,bx,by-h-2,1,3,fc);RR(x,bx,by-h-1,1,1,'#ffcf4a')}break}
    case'rubble':{
      for(let i=0;i<6;i++){const bx=ax-12+Math.round(r()*22),by=ay-2-Math.round(r()*4),s=2+Math.round(r()*3);RR(x,bx,by-s,s+2,s,'#4a5c70');RR(x,bx,by-s,s+2,1,'#7f96ac');RR(x,bx+s,by-s,2,s,'#34445a')}break}
    case'node':{
      shadow(12,3);for(let i=0;i<3;i++){const bx=ax+(i-1)*8,h=18+((i+1)%2)*10;x.fillStyle='#7a5cff';x.beginPath();x.moveTo(bx-4,ay);x.lineTo(bx-3,ay-h*.7);x.lineTo(bx,ay-h);x.lineTo(bx+3,ay-h*.7);x.lineTo(bx+4,ay);x.fill();x.fillStyle='#c8b8ff';x.beginPath();x.moveTo(bx-4,ay);x.lineTo(bx-3,ay-h*.7);x.lineTo(bx,ay-h);x.lineTo(bx-1,ay-h*.4);x.lineTo(bx-1,ay);x.fill();RR(x,bx-1,ay-h+2,1,2,'#fff')}break}
    case'barrel':{
      shadow(9,3);RR(x,ax-8,ay-20,17,20,'#6a4528');RR(x,ax-9,ay-14,19,8,'#6a4528');RR(x,ax-8,ay-20,4,20,'#8a5c34');RR(x,ax+4,ay-20,5,20,'#4a2f1b');
      for(let i=-5;i<=5;i+=3)RR(x,ax+i,ay-20,1,20,'#3c2616');RR(x,ax-9,ay-17,19,2,'#3a4048');RR(x,ax-9,ay-6,19,2,'#3a4048');RR(x,ax-9,ay-17,19,1,'#6a7480');
      blob(x,ax,ay-20,8,3,['#3c2616','#7a5232','#9a6c42']);break}
    case'crate':{
      shadow(11,3);const stack=v%2===1;const box=(bx,by,w,h)=>{RR(x,bx,by,w,h,'#7a5a34');RR(x,bx,by,w,2,'#a07a48');RR(x,bx,by,2,h,'#9a7444');RR(x,bx+w-2,by,2,h,'#4a3420');RR(x,bx,by+h-2,w,2,'#4a3420');RR(x,bx+2,by+h/2-1,w-4,2,'#5a4226');for(let i=0;i<w-4;i+=2){RR(x,bx+2+i,by+2+((i/2)|0)%2,1,h-5,'rgba(0,0,0,.18)')}
        RR(x,bx+2,by+2,1,1,'#2a1c10');RR(x,bx+w-3,by+2,1,1,'#2a1c10')};
      box(ax-10,ay-16,20,16);if(stack)box(ax-8,ay-31,16,15);else{RR(x,ax-12,ay-5,0,0,'#000')}break}
    case'well':{
      shadow(15,4);blob(x,ax,ay-6,13,6,['#2c3644','#566680','#7f92ae']);RR(x,ax-12,ay-10,25,8,'#4c5a72');brickRect(x,ax-12,ay-12,25,10,['#586882','#66789a','#4a5870'],'#1c2433',v+5,5,7);
      blob(x,ax,ay-12,11,4,['#1c2433','#0e2a3c','#1e5a78']);RR(x,ax-12,ay-12,3,6,'#7f92ae');
      RR(x,ax-12,ay-40,3,30,'#5a3a22');RR(x,ax+10,ay-40,3,30,'#5a3a22');RR(x,ax-12,ay-40,1,30,'#8a5c34');RR(x,ax+10,ay-40,1,30,'#8a5c34');
      x.fillStyle='#5a2c26';x.beginPath();x.moveTo(ax-18,ay-38);x.lineTo(ax,ay-54);x.lineTo(ax+18,ay-38);x.lineTo(ax+14,ay-36);x.lineTo(ax-14,ay-36);x.fill();
      x.fillStyle='#8a4234';x.beginPath();x.moveTo(ax-18,ay-38);x.lineTo(ax,ay-54);x.lineTo(ax-2,ay-37);x.lineTo(ax-14,ay-36);x.fill();
      for(let j=0;j<3;j++)RR(x,ax-14+j*2,ay-42-j*4,28-j*4,1,'rgba(0,0,0,.25)');RR(x,ax-1,ay-47,2,3,'#c8a24a');
      RR(x,ax,ay-36,1,14,'#c8b48a');RR(x,ax-2,ay-22,5,4,'#6a4528');RR(x,ax-2,ay-22,5,1,'#8a5c34');break}
    case'fence':{
      shadow(12,2,.25);const post=(px)=>{RR(x,px,ay-14,3,14,'#5a3a22');RR(x,px,ay-14,1,14,'#8a5c34');RR(x,px-1,ay-15,5,2,'#6a4528')};
      RR(x,ax-12,ay-11,25,2,'#6a4528');RR(x,ax-12,ay-11,25,1,'#8a5c34');RR(x,ax-12,ay-6,25,2,'#6a4528');RR(x,ax-12,ay-6,25,1,'#8a5c34');post(ax-13);post(ax+10);post(ax-1);break}
    case'house':{
      const WALL=[['#cfc8b4','#a9a2a0'],['#c4cdb8','#a0aa9c'],['#d2c0a8','#ab9a8c'],['#bcc4d2','#98a0b4']][v&3];
      const ROOF=[['#5a3b4a','#7a5262','#3c2632'],['#3d5560','#587684','#283a44'],['#6a3a2a','#8c5238','#46261c'],['#4a4a66','#666688','#303048']][v&3];
      const BEAM='#4a3224',BEAMH='#6a4a34',GL='#ffd37a',GLH='#fff0b0';
      const X0=6,X1=110; // paredes
      // sombra
      RR(x,4,ay-3,108,6,'rgba(0,0,0,.35)');
      // fundação (pedra)
      brickRect(x,X0,ay-12,X1-X0,12,['#5e6478','#6c7388','#50566a'],'#1e2230',v,6,8);
      // térreo
      const gy=ay-38;RR(x,X0,gy,X1-X0,26,WALL[0]);RR(x,X0,gy,X1-X0,26,'rgba(20,30,70,.1)');
      // andar superior (balanço)
      const uy=ay-70;RR(x,X0-3,uy,X1-X0+6,32,WALL[0]);RR(x,X0-3,uy+30,X1-X0+6,3,BEAM);
      // vigas verticais e diagonais
      const panels=[X0,X0+26,X0+52,X0+78,X1-4];
      const beamV=(bx,by,h)=>{RR(x,bx,by,4,h,BEAM);RR(x,bx,by,1,h,BEAMH)};
      panels.forEach(px=>{beamV(px,gy,26);beamV(px-(px===X0?3:0),uy,30)});
      RR(x,X0,gy-1,X1-X0,3,BEAM);RR(x,X0,gy-1,X1-X0,1,BEAMH);RR(x,X0,gy+24,X1-X0,2,BEAM);RR(x,X0-3,uy-1,X1-X0+6,3,BEAM);RR(x,X0-3,uy-1,X1-X0+6,1,BEAMH);
      const diag=(x0,y0,x1,y1)=>{const n=Math.max(Math.abs(x1-x0),Math.abs(y1-y0));for(let i=0;i<=n;i++){const px=x0+(x1-x0)*i/n,py=y0+(y1-y0)*i/n;RR(x,px,py,3,2,BEAM)}};
      diag(X0+4,uy+2,X0+24,uy+28);diag(X0+56,uy+28,X0+76,uy+2);diag(X0+82,uy+2,X1-6,uy+28);diag(X0+30,uy+28,X0+50,uy+2);
      diag(X0+56,gy+22,X0+76,gy+2);
      // sombras sob o balanço
      RR(x,X0,gy,X1-X0,3,'rgba(10,10,30,.28)');
      // janelas
      const win=(wx,wy,w,h,lit=true)=>{RR(x,wx-2,wy-2,w+4,h+4,BEAM);RR(x,wx,wy,w,h,lit?GL:'#2a3a52');if(lit){RR(x,wx,wy,w,3,GLH);RR(x,wx+w/2-1,wy,1,h,BEAM);RR(x,wx,wy+Math.floor(h/2),w,1,BEAM);RR(x,wx+1,wy+h-3,w-2,2,'#e09a3c')}RR(x,wx-3,wy-2,3,h+4,'#3a5a4a');RR(x,wx+w,wy-2,3,h+4,'#3a5a4a');RR(x,wx-3,wy-2,1,h+4,'#5a8a6a');RR(x,wx-3,wy+h+2,w+6,2,BEAM)};
      win(X0+10,uy+8,10,12);win(X0+36,uy+8,10,12,v!==2);win(X0+62,uy+8,10,12);win(X0+88,uy+8,10,12,v!==1);
      win(X0+8,gy+6,12,12);win(X0+86,gy+6,12,12,v!==3);
      // vasos de flores
      for(let i=0;i<4;i++){RR(x,X0+10+i*26,uy+22,10,3,'#5a3a22');const fc=['#ff7a8a','#ffd34a','#ff9ab0','#c0a0ff'][i];for(let k=0;k<5;k++)RR(x,X0+11+k*2,uy+20+(k&1),1,2,k%2?fc:'#2f7a4a')}
      // porta
      const dx=X0+37,dy=gy+3;RR(x,dx-2,dy-2,20,25,BEAM);RR(x,dx,dy,16,23,'#5a3a22');RR(x,dx+1,dy+1,6,22,'#7a5232');for(let i=0;i<16;i+=4)RR(x,dx+i,dy,1,23,'#3c2616');RR(x,dx+2,dy,12,1,'#8a6a42');RR(x,dx+12,dy+12,2,2,'#c8a24a');RR(x,dx-3,ay-14,22,3,'#7a8094');
      RR(x,dx+3,dy-6,10,4,'#f0d070');RR(x,dx+4,dy-5,8,2,'#ffe8a0');
      // telhado
      const ry=ay-70;
      const rl=(y0,y1,xl0,xl1)=>{ // faixa de telhado trapezoidal
        return};
      x.fillStyle=ROOF[2];x.beginPath();x.moveTo(X0-9,ry+1);x.lineTo(X0+14,ry-44);x.lineTo(X1-14,ry-44);x.lineTo(X1+9,ry+1);x.fill();
      x.fillStyle=ROOF[0];x.beginPath();x.moveTo(X0-9,ry);x.lineTo(X0+14,ry-44);x.lineTo(X1-14,ry-44);x.lineTo(X1+9,ry);x.fill();
      // telhas
      for(let j=0;j<11;j++){const yy=ry-j*4;const t=(ry-yy)/44,xl=Math.round((X0-9)+(23)*t)+1,xr=Math.round((X1+9)-(23)*t)-1;for(let i=xl-((j&1)*3);i<xr;i+=6){const cx0=Math.max(xl,i),cx1=Math.min(xr,i+5);if(cx1<=cx0)continue;RR(x,cx0,yy-3,cx1-cx0,3,((i/6|0)+j)%3===0?ROOF[1]:ROOF[0]);RR(x,cx0,yy-1,cx1-cx0,1,ROOF[2]);RR(x,cx0,yy-3,cx1-cx0,1,'rgba(255,255,255,.12)')}}
      x.strokeStyle=ROOF[1];x.lineWidth=2;x.beginPath();x.moveTo(X0-9,ry);x.lineTo(X0+14,ry-44);x.stroke();x.beginPath();x.moveTo(X1+9,ry);x.lineTo(X1-14,ry-44);x.stroke();
      RR(x,X0+14,ry-46,X1-X0-28,3,ROOF[1]);RR(x,X0-10,ry,X1-X0+20,3,ROOF[2]);RR(x,X0-10,ry,X1-X0+20,1,ROOF[1]);
      // trapeira
      const mx=X0+40;RR(x,mx,ry-34,24,22,WALL[0]);RR(x,mx,ry-34,24,2,BEAM);RR(x,mx,ry-34,3,22,BEAM);RR(x,mx+21,ry-34,3,22,BEAM);win(mx+7,ry-29,10,11,v%2===0);
      x.fillStyle=ROOF[2];x.beginPath();x.moveTo(mx-5,ry-33);x.lineTo(mx+12,ry-50);x.lineTo(mx+29,ry-33);x.fill();x.fillStyle=ROOF[0];x.beginPath();x.moveTo(mx-5,ry-34);x.lineTo(mx+12,ry-50);x.lineTo(mx+12,ry-34);x.fill();x.fillStyle=ROOF[1];x.beginPath();x.moveTo(mx-5,ry-34);x.lineTo(mx+12,ry-50);x.lineTo(mx+10,ry-48);x.lineTo(mx-3,ry-35);x.fill();
      // chaminé
      RR(x,X1-30,ry-62,9,24,'#5e6478');RR(x,X1-30,ry-62,3,24,'#7e869c');brickRect(x,X1-30,ry-62,9,24,['#5e6478','#6c7388'],'#1e2230',v+2,4,5);RR(x,X1-32,ry-64,13,3,'#3e4458');RR(x,X1-32,ry-64,13,1,'#8890a6');
      // placa pendurada (escudo verde)
      if(v%2===0){RR(x,X1-12,gy+4,10,2,'#2a303a');RR(x,X1-6,gy+4,2,5,'#2a303a');x.fillStyle='#1f6a4a';x.beginPath();x.moveTo(X1-10,gy+8);x.lineTo(X1,gy+8);x.lineTo(X1,gy+16);x.lineTo(X1-5,gy+21);x.lineTo(X1-10,gy+16);x.fill();RR(x,X1-9,gy+9,8,1,'#a8e0c0');RR(x,X1-7,gy+11,4,5,'#e8f0e0')}
      break}
  }
  pixelize(c);
  return PropCache[key]={c,ax,ay,w:W,h:H};
}

/* ============ SPRITES DE PERSONAGENS (pixel art, baseados na prancha de design) ============ */
const SPR={cache:new Map()};
const _shc={};
function sh(hex,f){const k=hex+f;if(_shc[k])return _shc[k];let[r,g,b]=hex3(hex);if(f<1){r*=f;g*=f;b*=f}else{const t=f-1;r+=(255-r)*t;g+=(255-g)*t;b+=(255-b)*t}
  return _shc[k]='#'+[r,g,b].map(v=>Math.max(0,Math.min(255,Math.round(v))).toString(16).padStart(2,'0')).join('')}
const spC=(w,h)=>{const c=mk(w,h);return[c,c.getContext('2d')]};
function spLine(x,x0,y0,x1,y1,col,th=1){x0=Math.round(x0);y0=Math.round(y0);x1=Math.round(x1);y1=Math.round(y1);const dx=Math.abs(x1-x0),dy=Math.abs(y1-y0),sx=x0<x1?1:-1,sy=y0<y1?1:-1;let e=dx-dy,n=0;x.fillStyle=col;
  for(;;){x.fillRect(x0,y0,th,th);if((x0===x1&&y0===y1)||n++>200)break;const e2=2*e;if(e2>-dy){e-=dy;x0+=sx}if(e2<dx){e+=dx;y0+=sy}}}
/* contorno seletivo (cor escura derivada do vizinho) */
function spOutline(c){const w=c.width,h=c.height,x=c.getContext('2d'),id=x.getImageData(0,0,w,h),d=id.data,o=new Uint8ClampedArray(d.length);
  for(let j=0;j<h;j++)for(let i=0;i<w;i++){const k=(j*w+i)*4;if(d[k+3]>30)continue;let n=-1;
    if(i>0&&d[k-1]>200)n=k-4;else if(i<w-1&&d[k+7]>200)n=k+4;else if(j>0&&d[k-w*4+3]>200)n=k-w*4;else if(j<h-1&&d[k+w*4+3]>200)n=k+w*4;
    if(n>=0){o[k]=d[n]*.2+5;o[k+1]=d[n+1]*.22+7;o[k+2]=d[n+2]*.28+16;o[k+3]=255}}
  for(let k=0;k<d.length;k+=4)if(o[k+3]){d[k]=o[k];d[k+1]=o[k+1];d[k+2]=o[k+2];d[k+3]=255}
  x.putImageData(id,0,0);return c}
function sprGet(key,make,flash,flip){
  let e=SPR.cache.get(key);if(!e){const m=make();e={c:m.c,ax:m.ax,ay:m.ay,fx:m.fx};SPR.cache.set(key,e)}let r=e;
  if(flash){if(!e.f){const c=mk(e.c.width,e.c.height),x=c.getContext('2d');x.drawImage(e.c,0,0);x.globalCompositeOperation='source-atop';x.fillStyle='rgba(255,255,255,.9)';x.fillRect(0,0,c.width,c.height);e.f={c,ax:e.ax,ay:e.ay,fx:e.fx}}r=e.f}
  if(flip){if(!r.fl){const c=mk(r.c.width,r.c.height),x=c.getContext('2d');x.translate(c.width,0);x.scale(-1,1);x.drawImage(r.c,0,0);const m=a=>a.map(([i,j])=>[c.width-1-i,j]),F=r.fx;r.fl={c,ax:c.width-r.ax,ay:r.ay,fx:F&&{tr:m(F.tr),bl:m(F.bl),ob:m(F.ob),me:m(F.me)}}}r=r.fl}
  return r}

/* ---------- Especificações dos humanoides ---------- */
const HSPEC={
  oren:{skin:'#d8a882',hair:'#6a4a2a',hairHi:'#9a7040',style:'short',eye:'#2a2a20',a1:'#3a5a3a',a2:'#6a8a5a',a3:'#24361f',trim:'#c8a040',pants:'#2a2a1e',boots:'#3b2a1a',beard:'#5a3a22',weapon:'sword',blade:'#c8d8e0',wide:0},
  thea:{skin:'#f0c8a0',hair:'#c0401f',hairHi:'#ff7a3a',style:'pony',eye:'#402018',a1:'#8a2a18',a2:'#c4502a',a3:'#4a1408',trim:'#ffb040',robe:true,robeC:'#8a2a18',weapon:'staff',orb:'#ff8a3a'},
  idris:{skin:'#e0bb98',hair:'#dcdcdc',hairHi:'#ffffff',style:'old',eye:'#304070',a1:'#2e4a6a',a2:'#5a7aa0',a3:'#1a2a40',trim:'#d8c070',robe:true,robeC:'#2e4a6a',weapon:'lantern',beard:'#dcdcdc'},
  hero:{skin:'#f1caa0',hair:'#5b3322',hairHi:'#8c5636',style:'short',eye:'#1a2a58',a1:'#4d576c',a2:'#8d9ab2',a3:'#262c3c',trim:'#e0b85c',pants:'#232838',boots:'#3b2d25',cape:'#2b5fd6',capeD:'#173a92',capeLen:22,weapon:'sword',blade:'#6fe2ff',scarf:'#2b5fd6'},
  lyra:{skin:'#f4d4b6',hair:'#6b3b2d',hairHi:'#a65e46',style:'pony',eye:'#2c2456',a1:'#f3eef2',a2:'#ffffff',a3:'#c7bccf',trim:'#c93d46',robe:true,robeC:'#f3eef2',cape:'#b83e48',capeD:'#802532',capeLen:16,weapon:'staff',orb:'#ff9c3c'},
  kael:{skin:'#e9cbb0',hair:'#ecebf4',hairHi:'#ffffff',style:'old',eye:'#2a3a84',a1:'#5c3aa4',a2:'#8d69dc',a3:'#38236e',trim:'#e2c264',robe:true,robeC:'#5c3aa4',weapon:'staff',orb:'#4fa9ff',beard:'#eeedf6'},
  torin:{skin:'#c99468',hair:'#3a2a1c',hairHi:'#5a4230',style:'hood',hood:'#bc942e',eye:'#fff2c0',a1:'#2f3f7a',a2:'#5d74bc',a3:'#1c2652',trim:'#e2b442',pants:'#2a2a42',boots:'#5b3b1e',pack:'#7c5232',weapon:'lantern',beard:'#2c2118',wide:1},
  bram:{skin:'#d9a077',hair:'#2a2420',hairHi:'#4a3f36',style:'short',eye:'#2a1a10',a1:'#6b4a3a',a2:'#9a6e52',a3:'#3a2a20',trim:'#ff9a4a',pants:'#3b2e2a',boots:'#2a1d16',beard:'#2a2420',weapon:'sword',blade:'#ffb36a',wide:1},
  vael:{skin:'#e6bd96',hair:'#7a5a2e',hairHi:'#a8844a',style:'hood',hood:'#3f6b3a',eye:'#e8f7c0',a1:'#3f6b3a',a2:'#6fa468',a3:'#24402a',trim:'#c8e07a',pants:'#3a3a2a',boots:'#4a3520',cape:'#3f6b3a',capeD:'#24402a',capeLen:14,weapon:'lantern',pack:'#8a6a3a'},
  knight:{skin:'#c99c7e',hair:'#2a2a33',hairHi:'#4a4a58',style:'short',eye:'#ff9a9a',a1:'#8a1f2a',a2:'#c4424f',a3:'#4a0f16',trim:'#d8d8e0',pants:'#3a1418',boots:'#2a1010',cape:'#5a0e18',capeD:'#2a0508',capeLen:20,weapon:'sword',blade:'#ffb0b0',scarf:'#8a1f2a'}
};

/* ---------- Detalhes e efeitos dos humanos (silhueta e olhos originais) ---------- */
function huId(S){for(const k in FXH)if(HSPEC[k]===S)return k;return null}
function huDetails(x,S,o,cx,gy){
  const id=huId(S);if(!id)return;
  const d=x.getImageData(0,0,x.canvas.width,x.canvas.height).data,W=x.canvas.width,face=o.face,fr=o.fr|0,walk=!!o.walk,
    bob=walk?((fr&1)?-1:0):(o.idle?-1:0),lf=walk?[0,2,0,0][fr]:0,lr=walk?[0,0,0,2][fr]:0,st=walk?[0,3,0,-3][fr]:0;
  const D=(dx,dy,col,w=1,h=1,fix)=>{for(let j=0;j<h;j++)for(let i=0;i<w;i++){const X=cx+dx+i,Y=gy+dy+j+(fix?0:bob);if(d[(Y*W+X)*4+3]>128)RR(x,X,Y,1,1,col)}};
  const gem=(dx,dy,col)=>{D(dx,dy-1,sh(col,1.5),1,1);D(dx-1,dy,col,3,1);D(dx,dy,'#fff');D(dx,dy+1,sh(col,.6))};
  const belt=(c1,c2)=>{D(-6,-13,c1,12,2);D(-1,-13,c2,3,2);D(0,-12,sh(c2,.55));D(-5,-11,'#6a4424',3,3);D(-5,-11,'#9a6a3a',3,1);D(-4,-10,c2)};
  const strap=(col,hi)=>{for(let i=0;i<8;i++){D(-5+i,-21+i,col,2,1);if(i%3===1)D(-5+i,-21+i,hi)}};
  const boots=col=>{if(S.robe)return;[[-5,lf],[2,lr]].forEach(([b,l])=>{D(b,-3-l,col,3,1,true);D(b+1,-3-l,'#ffe9a0',1,1,true)})};
  const hem=(c1,c2)=>{for(let i=-8;i<=8;i+=4){D(i,-4,c1,1,1,true);D(i-1,-3,c1,3,1,true);D(i,-3,c2,1,1,true)}};
  const cuffs=col=>{D(-9,-14,col,3,1);D(6,-14,col,3,1)};
  const T=S.trim;
  if(face==='s'){
    if(id==='hero'){
      D(-3,-19,'#e0b85c',1,5);D(-2,-18,'#fff0b0',1,2);D(-4,-21,'#8d9ab2',2,1);gem(1,-17,'#6fe2ff');D(-1,-23,'#e0b85c',2,1);D(-4,-11,'#7a5230',3,3);D(-3,-10,'#e0b85c');D(0,-6,'#e0b85c',4,1,true);
    for(let r=4;r<20;r+=4)D(-12,-22+r,'#e0b85c',1,2);D(2,-36,'#b87a50',2,1)
      return}
    // perfil: joia, cinto com bolsa, punho, botas e barra
    gem(0,-18,S.orb||S.blade||T);D(-2,-21,T,5,1);
    D(-4,-13,sh(T,.55),8,1);D(1,-13,T,3,2);D(-4,-11,'#6a4424',3,3);D(-4,-11,'#9a6a3a',3,1);D(-3,-10,T);
    D(-3,-35,sh(S.hood||S.hair,1.5),3,1);
    if(S.robe){for(let i=-7;i<=7;i+=4){D(i,-4,T,1,1,true);D(i-1,-3,T,3,1,true);D(i,-3,'#fff0b0',1,1,true)}}
    else{D(-1+(st>>1),-3,T,3,1,true);D(st>>1,-3,'#ffe9a0',1,1,true);D(-3+(-st>>1),-3,sh(T,.7),2,1,true)}
    if(S.cape)for(let r=4;r<S.capeLen-4;r+=4)D(-11,-22+r,T,1,2);
    return}
  if(face==='b'){
    const hi=S.cape?sh(S.cape,1.5):sh(S.a2,1.2);
    if(S.cape){D(-6,-22,T,12,1);gem(0,-17,S.blade||S.orb||T);D(0,-20,T,1,2);D(0,-15,T,1,3);D(-3,-17,hi,2,1);D(2,-17,hi,2,1);for(let i=-7;i<=7;i+=3)D(i,-4,T,2,1)}
    boots(T);if(S.robe)hem(T,'#fff0b0');D(-3,-35,sh(S.hood||S.hair,1.5),4,1);
    return}
  if(id==='hero'){gem(0,-17,'#6fe2ff');D(-5,-13,'#e0b85c',3,1);D(3,-13,'#e0b85c',3,1);D(-5,-11,'#7a5230',3,3);D(-4,-10,'#e0b85c');boots('#e0b85c');cuffs('#e0b85c');D(-3,-35,'#b87a50',2,1);return}
  if(id==='oren'){strap('#5a3a22','#e8c060');belt('#4a3018','#c8a040');boots('#c8a040');cuffs('#8a6030');gem(2,-19,'#7ad070');D(-4,-35,'#b89060',2,1);}
  if(id==='thea'){gem(0,-19,'#ff5a2a');D(-3,-22,'#ffd060');D(-2,-21,'#ffd060');D(2,-22,'#ffd060');D(1,-21,'#ffd060');hem('#ffb040','#fff0b0');cuffs('#ffb040');D(-5,-17,'#ffb040',2,1);D(4,-17,'#ffb040',2,1);D(5,-32,'#ffd060',2,2);D(-4,-26,'#f09080');D(3,-26,'#f09080')}
  if(id==='idris'){gem(0,-14,'#6ab8ff');hem('#d8c070','#fff');cuffs('#d8c070');[[-4,-19],[3,-17],[-4,-8],[3,-7]].forEach(([a,b])=>{D(a-1,b,'#d8c070',3,1);D(a,b-1,'#d8c070',1,3);D(a,b,'#fff')});D(-1,-35,'#d8c070',2,1)}
  if(id==='lyra'){gem(0,-19,'#e8404a');hem('#c93d46','#ffd070');cuffs('#c93d46');D(-5,-21,'#c93d46',1,8);D(4,-21,'#c93d46',1,8);D(-3,-8,'#e2b442');D(2,-8,'#e2b442');D(-5,-35,'#ffd070',3,1);D(-4,-36,'#fff');D(-4,-26,'#f0a098');D(3,-26,'#f0a098')}
  if(id==='kael'){gem(0,-13,'#4fa9ff');hem('#e2c264','#9ad8ff');cuffs('#e2c264');D(-4,-19,'#ffe890',1,3);D(-3,-20,'#ffe890',2,1);D(-3,-16,'#ffe890',2,1);D(3,-18,'#fff');D(3,-8,'#ffe890',2,2);D(-4,-7,'#ffe890');D(-1,-36,'#4fa9ff',2,1)}
  if(id==='torin'){strap('#5b3b1e','#e2b442');belt('#4a3018','#e2b442');boots('#e2b442');cuffs('#8a6030');gem(0,-35,'#6ad0ff');D(3,-11,'#7c5232',3,3);D(3,-11,'#b08050',3,1);D(4,-10,'#ffd34a');D(-6,-36,'#fff0b0',3,1)}
  if(id==='bram'){D(-4,-18,'#4a2a18',8,6);D(-4,-18,'#b07a50',8,1);[[-4,-17],[3,-17],[-4,-13],[3,-13]].forEach(([a,b])=>D(a,b,'#ffd0a0'));D(-2,-15,'#9aa0aa',1,4);D(-3,-16,'#d8dce4',3,2);belt('#2a1a10','#ff9a4a');boots('#ff9a4a');cuffs('#8a5030');}
  if(id==='vael'){strap('#4a3520','#c8e07a');belt('#3a2a18','#c8e07a');boots('#c8e07a');cuffs('#c8e07a');D(-3,-21,'#8ad060',3,2);D(-2,-22,'#c8f090',2,1);D(-2,-20,'#3f6b3a');D(-5,-36,'#8ad060',2,1);D(3,-35,'#8ad060',2,1);D(5,-32,'#6fa468',1,6)}
  if(id==='knight'){D(-3,-20,'#d8d8e0',6,5);D(-2,-15,'#d8d8e0',4,1);D(-1,-14,'#a0a0ae',2,1);D(-2,-19,'#8a1f2a',4,3);D(-1,-16,'#8a1f2a',2,1);gem(0,-18,'#ff4050');belt('#2a1010','#d8d8e0');boots('#d8d8e0');cuffs('#d8d8e0');
    [-9,8].forEach(a=>{D(a,-23,'#fff');D(a,-21,'#d8d8e0')});}
}
/* luz de contorno nas bordas e mapa dos pontos que brilham (os olhos ficam intactos) */
function huFinish(x,S,o,cx,gy){
  if(!huId(S))return null;
  const W=x.canvas.width,H=x.canvas.height,img=x.getImageData(0,0,W,H),d=img.data,src=new Uint8ClampedArray(d),
    bob=o.walk?(((o.fr|0)&1)?-1:0):(o.idle?-1:0),side=o.face==='s',ex0=cx+(side?0:-4),ex1=cx+(side?4:4),ey=gy-29+bob,
    L=k=>src[k]*.3+src[k+1]*.6+src[k+2]*.1,dark=(i,j)=>i>=0&&j>=0&&src[(j*W+i)*4+3]>128&&L((j*W+i)*4)<45,
    rgb=h=>h&&hex3(h),near=(k,q)=>q&&Math.abs(src[k]-q[0])+Math.abs(src[k+1]-q[1])+Math.abs(src[k+2]-q[2])<8,
    C={tr:rgb(S.trim),bl:rgb(S.blade),ob:rgb(S.orb)},fx={tr:[],bl:[],ob:[],me:[]};
  for(let j=0;j<H;j++)for(let i=0;i<W;i++){const k=(j*W+i)*4;if(src[k+3]<=128)continue;
    if(o.face!=='b'&&i>=ex0&&i<ex1&&j>=ey&&j<ey+3)continue;
    const l=L(k);for(const q in C)if(near(k,C[q]))fx[q].push([i,j]);
    if(l>70&&j>gy-24)fx.me.push([i,j]);
    if(l>=45&&(dark(i-1,j)||dark(i,j-1)))for(let n=0;n<3;n++)d[k+n]=Math.min(255,src[k+n]*1.25)}
  x.putImageData(img,0,0);return fx}
/* efeitos animados, desenhados a cada quadro: back = chão e aura; front = brilhos e partículas */
const FXH={hero:['#6fe2ff','mote'],oren:['#8ad060','leaf'],thea:['#ff8a3a','ember'],idris:['#ffe08a','fly'],lyra:['#ff9ab0','leaf'],kael:['#4fa9ff','rune'],torin:['#ffd34a','coin'],bram:['#ff9a4a','ember'],vael:['#c8f07a','fly'],knight:['#ff3a4a','mist']};
function huBack(x,id,ax,ay,t,al=1){if(!FXH[id])return;const[col,k]=FXH[id],pu=.5+.5*Math.sin(t*3);
  x.save();x.globalAlpha=al;x.globalCompositeOperation='lighter';glowDot(x,ax,ay,22,col,.16+.08*pu);glowDot(x,ax,ay-20,28,col,.08);x.globalCompositeOperation='source-over';
  for(let i=0;i<22;i++){const a=i/22*TAU+t*.7;if(i%(k==='rune'?2:3)!==0)RR(x,ax+Math.cos(a)*14,ay+1+Math.sin(a)*4,1,1,rgba(col,.7))}x.restore()}
function huFront(x,id,s,ax,ay,t,o={}){if(!FXH[id])return;const[col,k]=FXH[id],S=HSPEC[id],F=s.fx,al0=o.al===undefined?1:o.al;
  x.save();x.globalAlpha=al0;const ox=ax-s.ax,oy=ay-s.ay,tw=(X,Y,c)=>{RR(x,X,Y,1,1,'#fff');RR(x,X-1,Y,3,1,c);RR(x,X,Y-1,1,3,c)};
  if(F){const sweep=((t*24)%130)-20;
    for(const[i,j]of F.me)if(Math.abs(i+j*.7-sweep-20)<1.6)RR(x,ox+i,oy+j,1,1,'rgba(255,255,255,.35)');
    for(const[i,j]of F.tr)if((i*7+j*13+((t*6)|0))%97===0)tw(ox+i,oy+j,rgba(S.trim,.8));
    for(const[q,hex]of[['bl',S.blade],['ob',S.orb]]){const a=F[q];if(a.length<4)continue;
      const mx=ox+a.reduce((n,p)=>n+p[0],0)/a.length,my=oy+a.reduce((n,p)=>n+p[1],0)/a.length;
      x.save();x.globalCompositeOperation='lighter';glowDot(x,mx,my,11,hex,.25+.15*Math.sin(t*4));x.restore();
      for(let i=0;i<3;i++){const g=t*(.9+i*.3)+i*2.4;RR(x,mx+Math.cos(g)*10,my+Math.sin(g*1.3)*10,1,1,i&1?hex:'#fff')}}}
  const n=o.n||5;
  if(k==='mote'){if(o.moving)for(let i=0;i<5;i++){const p=(t*1.4+i*.2)%1,dx=o.mx||0,dy=o.my||0;
    RR(x,ax-dx*(4+p*14)+(i%3-1)*3,ay-dy*(2+p*8)-p*4-(i%2),p<.5?2:1,1,rgba('#c8b890',.9*(1-p)))}
    for(let i=0;i<3;i++){const p=(t*.35+i/3)%1;RR(x,ax+(i-1)*13+Math.sin(t*2+i)*2,ay-6-p*32,1,1,rgba(col,Math.sin(p*Math.PI)))}x.restore();return}
  for(let i=0;i<n;i++){const p=(t*(k==='ember'?.6:.3)+i/n)%1,al=Math.sin(p*Math.PI),sx=(i%2?1:-1)*(10+(i*5)%9);
    let X=ax+sx+Math.sin(t*2+i*2)*3,Y=ay-4-p*38;
    if(k==='leaf'){Y=ay-42+p*40;const w=Math.sin(t*5+i)>0;RR(x,X,Y,w?3:2,1,rgba(col,al));RR(x,X+1,Y+(w?1:-1),1,1,rgba(sh(col,.65),al))}
    else if(k==='ember'){RR(x,X,Y,1,2,rgba(col,al));RR(x,X,Y,1,1,rgba('#fff2a0',al))}
    else if(k==='fly'){Y=ay-10-(i*7)%30+Math.cos(t*1.7+i)*3;const b=.35+.65*Math.abs(Math.sin(t*2.2+i*1.9));x.save();x.globalCompositeOperation='lighter';glowDot(x,X,Y,4,col,.55*b);x.restore();RR(x,X,Y,1,1,rgba('#ffffff',b))}
    else if(k==='rune'){const a=t*.9+i/n*TAU;X=ax+Math.cos(a)*18;Y=ay-12+Math.sin(a)*5;const c=rgba(col,.9);if(i%2){RR(x,X-1,Y,3,1,c);RR(x,X,Y-2,1,5,c)}else{RR(x,X,Y-1,1,3,c);RR(x,X-1,Y-1,3,1,c);RR(x,X+1,Y+1,1,1,c)}}
    else if(k==='coin'){const w=Math.abs(Math.sin(t*4+i))>.5?3:1;RR(x,X-w/2,Y,w,3,rgba(col,al));RR(x,X,Y,1,1,rgba('#ffffff',al))}
    else{x.save();x.globalCompositeOperation='lighter';glowDot(x,X,ay-p*18,6,col,.28*al);x.restore();RR(x,X,Y,1,1,rgba(col,al))}}
  x.restore()}

/* ---------- Humanoide: vistas f (frente), b (costas), s (lado, olhando p/ a direita) ---------- */
function drawHuman(S,o){
  const GL=[],[c,x]=spC(64,72),cx=32,gy=66,P=(dx,dy,w,h,col)=>RR(x,cx+dx,gy+dy,w,h,col);
  const f=o.face,fr=o.fr|0,walk=!!o.walk,bob=walk?((fr&1)?-1:0):(o.idle?-1:0),wd=S.wide?1:0;
  const lf=walk?[0,2,0,0][fr]:0,lr=walk?[0,0,0,2][fr]:0,st=walk?[0,3,0,-3][fr]:0;
  const sk=S.skin,skD=sh(sk,.82),hr=S.hair,hh=S.hairHi||sh(hr,1.4);
  const capeTop=-22+bob,sway=Math.round(Math.sin((o.t||0)*3)*1+(walk?(fr&1?1:-1):0));
  const cape=(w0,w1,len,xs=0)=>{if(!S.cape)return;for(let r=0;r<len;r++){const hw=w0+Math.floor((w1-w0)*r/len),xo=xs+(r>len*.55?sway:0);P(-hw+xo,capeTop+r,hw*2,1,((r*3+xo)%7<2)?S.capeD:S.cape);P(hw-3+xo,capeTop+r,3,1,S.capeD)}};
  const eyes=(ex)=>{ex.forEach(e=>{P(e,-28+bob,2,2,S.eye);P(e,-28+bob,1,1,'#ffffff')})};
  /* ---- FRENTE / COSTAS ---- */
  if(f!=='s'){
    const back=f==='b';
    if(!back)cape(8,10,S.capeLen||0);
    if(S.pack&&back){P(-8,-25+bob,16,15,S.pack);P(-8,-25+bob,16,2,sh(S.pack,1.35));P(-8,-12+bob,16,2,sh(S.pack,.6));P(-6,-22+bob,12,2,sh(S.pack,.7));P(-5,-19+bob,10,6,sh(S.pack,.85));P(-1,-21+bob,2,4,S.trim)}
    // pernas / túnica
    if(!S.robe){const w=4+wd;P(-5-wd,-11,w,11-lf,S.pants);P(-5-wd,-11,1,11-lf,sh(S.pants,1.3));P(-6-wd,-3-lf,w+1,3,S.boots);P(-6-wd,-3-lf,w+1,1,sh(S.boots,1.5));
      P(1,-11,w,11-lr,S.pants);P(4+wd,-11,1,11-lr,sh(S.pants,.7));P(1,-3-lr,w+1,3,S.boots);P(1,-3-lr,w+1,1,sh(S.boots,1.5))}
    else{for(let r=0;r<12;r++){const hw=6+Math.floor(r/3)+wd,xo=r>8?Math.round(Math.sin((o.t||0)*3+r)*.6+(walk?(fr&1?1:-1)*.8:0)):0;P(-hw+xo,-12+r,hw*2,1,((r+3)%5===0)?sh(S.robeC,.82):S.robeC);P(hw-3+xo,-12+r,3,1,sh(S.robeC,.74));P(-hw+xo,-12+r,1,1,sh(S.robeC,1.25))}
      P(-10-wd,-2,20+wd*2,2,S.trim);P(-10-wd,-2,20+wd*2,1,sh(S.trim,1.3));P(-5,0,3,1,sh(S.a3,.8));P(2,0,3,1,sh(S.a3,.8))}
    // tronco
    const tw=12+wd*2,tx=-6-wd;
    if(S.robe){P(tx,-21+bob,tw,10,S.a1);P(tx,-21+bob,3,9,S.a2);P(tx+tw-3,-21+bob,3,10,S.a3);P(tx+2,-12+bob,tw-4,2,S.trim);P(-1,-21+bob,2,9,S.trim);
      if(S.hood===undefined&&S.style==='old'){P(-5,-23+bob,10,2,sh(S.a2,1.15))}}
    else{P(tx,-21+bob,tw,9,S.a1);P(tx,-21+bob,3,7,S.a2);P(tx+tw-3,-21+bob,3,9,S.a3);P(tx,-21+bob,tw,1,S.a2);
      if(S.pauld)P(-1,-21+bob,2,8,S.trim);P(tx,-13+bob,tw,2,'#5a3d22');P(-1,-13+bob,3,2,S.trim);P(tx+1,-12+bob,tw-2,1,'#3a2614')}
    if(S.scarf){P(-5,-23+bob,10,3,S.scarf);P(-5,-23+bob,10,1,sh(S.scarf,1.3));if(!back){P(2,-21+bob,3,6,S.scarf);P(2,-16+bob,2,2,sh(S.scarf,.7))}}
    // ombreiras
    if(S.weapon==='sword'||S.style==='hood'){P(-10-wd,-24+bob,5,4,S.a2);P(-10-wd,-21+bob,5,1,S.a3);P(5+wd,-24+bob,5,4,S.a2);P(5+wd,-21+bob,5,1,S.a3);P(-9-wd,-24+bob,3,1,sh(S.a2,1.3));P(6+wd,-24+bob,3,1,sh(S.a2,1.3))}
    // braços
    const asw=walk?[0,1,0,-1][fr]:0,ax0=-9-wd,ax1=6+wd;
    P(ax0,-20+bob+asw,3,8,S.robe?S.a3:S.a1);P(ax0,-20+bob+asw,1,8,S.a2);P(ax1,-20+bob-asw,3,8,S.robe?S.a3:S.a3);
    if(!o.cast)P(ax0,-12+bob+asw,3,3,sk);
    if(back&&S.cape){cape(7,9,(S.capeLen||0)-1,0);P(-6,capeTop,12,2,S.capeD);P(-5,capeTop,10,1,sh(S.cape,1.25))}
    // cabeça
    if(back){P(-5,-33+bob,10,10,sk);P(-6,-36+bob,12,13,S.style==='hood'?S.hood:hr);if(S.style!=='hood')P(-3,-36+bob,6,1,hh);
      if(S.style==='pony'){P(-1,-26+bob,3,10,hr);P(-1,-26+bob,1,10,hh)}if(S.style==='old'){P(-6,-24+bob,12,8,S.hair);}}
    else{
      P(-5,-33+bob,10,10,sk);P(3,-33+bob,2,10,skD);P(-4,-23+bob,8,1,skD);
      if(S.style==='hood'){P(-7,-37+bob,14,5,S.hood);P(-7,-33+bob,3,11,S.hood);P(4,-33+bob,3,11,S.hood);P(-7,-37+bob,14,1,sh(S.hood,1.35));P(-6,-33+bob,12,2,sh(S.hood,.55));
        P(-4,-31+bob,8,8,'#7a5436');P(-4,-31+bob,8,2,'#3a2a20');P(-3,-28+bob,2,1,S.eye);P(1,-28+bob,2,1,S.eye);P(-3,-25+bob,6,3,S.beard);P(-2,-22+bob,4,2,S.beard)}
      else{
        eyes([-3,1]);P(-1,-25+bob,2,1,sh(sk,.7));
        if(S.style==='short'){P(-6,-36+bob,12,3,hr);P(-6,-33+bob,3,2,hr);P(-2,-33+bob,2,1,hr);P(1,-33+bob,2,2,hr);P(3,-33+bob,3,1,hr);P(-6,-33+bob,1,7,hr);P(5,-33+bob,1,7,hr);P(-3,-36+bob,5,1,hh);P(-4,-37+bob,2,1,hr);P(0,-37+bob,3,1,hr);P(3,-37+bob,2,1,hr)}
        else if(S.style==='pony'){P(-6,-36+bob,12,3,hr);P(-6,-33+bob,4,2,hr);P(-1,-33+bob,2,1,hr);P(2,-33+bob,4,2,hr);P(-6,-33+bob,1,9,hr);P(5,-33+bob,1,9,hr);P(-3,-36+bob,6,1,hh);P(6,-33+bob,2,10,hr);P(6,-33+bob,1,8,hh);P(-4,-37+bob,8,1,hr);P(-1,-38+bob,3,1,hr)}
        else if(S.style==='old'){P(-6,-36+bob,12,3,S.hair);P(-6,-33+bob,2,10,S.hair);P(4,-33+bob,2,10,S.hair);P(-3,-36+bob,6,1,hh);P(-4,-30+bob,3,1,S.hair);P(1,-30+bob,3,1,S.hair);
          P(-4,-25+bob,8,6,S.beard);P(-3,-19+bob,6,4,S.beard);P(-2,-15+bob,4,2,sh(S.beard,.8));P(-4,-25+bob,2,5,sh(S.beard,1.1));P(2,-22+bob,2,5,sh(S.beard,.78))}}
    }
    if(S.pack&&!back){P(-10-wd,-22+bob,2,10,S.pack);P(8+wd,-22+bob,2,10,S.pack);P(-10-wd,-22+bob,2,1,S.trim)}
    huDetails(x,S,o,cx,gy);
    // arma / acessórios
    const hx=ax1+1;
    if(S.weapon==='sword'){const tipx=o.atk===1?hx+6:o.atk===2?-12:hx+1,tipy=o.atk===1?-48:o.atk===2?-18:-38;
      const hy=-12+bob;x.save();
      GL.push([cx+tipx,gy+tipy,9,S.blade,.6],[cx+(hx+tipx)/2,gy+(hy+tipy)/2,9,S.blade,.4]);spLine(x,cx+hx,gy+hy-2,cx+tipx,gy+tipy,sh(S.blade,.55),3);spLine(x,cx+hx+1,gy+hy-3,cx+tipx+1,gy+tipy+1,sh(S.blade,1.15),1);spLine(x,cx+hx,gy+hy-2,cx+tipx,gy+tipy,'#f0ffff',1);x.restore();
      P(hx-2,-13+bob,5,2,S.trim);P(hx-1,-10+bob,3,2,S.trim);P(hx-1,-12+bob,3,3,sk)}
    else if(S.weapon==='staff'){const sx=hx+2;spLine(x,cx+sx,gy+1,cx+sx,gy-44+bob,'#7a5230',2);P(sx,-12+bob,2,3,sk);P(sx-1,-12+bob,1,1,sk);const ox=cx+sx+1,oy=gy-47+bob;
      x.fillStyle=sh(S.orb,.6);x.fillRect(ox-3,oy-3,6,6);x.fillStyle=S.orb;x.fillRect(ox-2,oy-3,4,6);x.fillRect(ox-3,oy-2,6,4);x.fillStyle=sh(S.orb,1.7);x.fillRect(ox-1,oy-2,2,2);x.fillStyle='#fff';x.fillRect(ox-1,oy-2,1,1);
      P(sx-2,-42+bob,6,1,'#c9a050');GL.push([ox,oy,11,S.orb,.55]);}
    else if(S.weapon==='lantern'){P(hx+1,-16+bob,1,4,'#4a3a22');P(hx-1,-12+bob,5,6,'#2a2218');P(hx,-11+bob,3,4,'#ffc84a');P(hx,-11+bob,3,1,'#fff0a0');P(hx-1,-13+bob,5,1,'#4a3a22');P(hx,-12+bob,3,3,sk);GL.push([cx+hx+1,gy-9+bob,13,'#ffb43a',.6]);}
    if(o.cast){const ox=cx-9-wd,oy=gy-26+bob;GL.push([ox,oy,10,'#7fe8ff',.7]);P(-9-wd,-20+bob,3,6,S.a1);P(-10-wd,-22+bob,3,3,sk);x.fillStyle='#7fe8ff';x.fillRect(ox-3,oy-3,5,5);x.fillStyle='#fff';x.fillRect(ox-1,oy-1,2,2)}
  }
  /* ---- LADO (direita) ---- */
  else{
    cape(2,4,(S.capeLen||0)-2,-8);
    if(S.pack){P(-9,-24+bob,7,14,S.pack);P(-9,-24+bob,7,2,sh(S.pack,1.35));P(-9,-12+bob,7,2,sh(S.pack,.6));P(-8,-20+bob,5,6,sh(S.pack,.8))}
    if(S.style==='pony'){const pw=Math.round(Math.sin((o.t||0)*4)*1)+(walk?(fr&1?1:0):0);P(-8-pw,-34+bob,3,10,hr);P(-9-pw,-26+bob,2,5,hr);P(-8-pw,-34+bob,1,8,hh)}
    // pernas
    if(!S.robe){const w=4+wd;
      P(-3+(-st>>1),-11,w,11,sh(S.pants,.8));P(-3+(-st>>1),-3,w+1,3,sh(S.boots,.8));
      P(-1+(st>>1),-11,w,11-(walk&&fr===1?1:0),S.pants);P(-1+(st>>1),-11,1,11,sh(S.pants,1.3));P(-1+(st>>1),-3,w+2,3,S.boots);P(-1+(st>>1),-3,w+2,1,sh(S.boots,1.5))}
    else{for(let r=0;r<12;r++){const hw=5+Math.floor(r/3)+wd,xo=r>7?Math.round((walk?(fr&1?-1:1):0)*1.2+Math.sin((o.t||0)*3+r)*.5):0;P(-hw+xo-1,-12+r,hw*2+1,1,((r+3)%5===0)?sh(S.robeC,.82):S.robeC);P(hw-3+xo,-12+r,3,1,sh(S.robeC,.74))}
      P(-9-wd,-2,18+wd*2,2,S.trim);P(-9-wd,-2,18+wd*2,1,sh(S.trim,1.3));P(-3,0,3,1,sh(S.a3,.8));P(1,0,3,1,sh(S.a3,.8))}
    // tronco
    const tw=8+wd*2,tx=-4-wd;
    if(S.robe){P(tx,-21+bob,tw,10,S.a1);P(tx,-21+bob,2,9,S.a2);P(tx+tw-2,-21+bob,2,10,S.a3);P(tx,-12+bob,tw,2,S.trim);P(tx+tw-3,-21+bob,1,9,S.trim)}
    else{P(tx,-21+bob,tw,9,S.a1);P(tx,-21+bob,2,7,S.a2);P(tx+tw-2,-21+bob,2,9,S.a3);P(tx,-21+bob,tw,1,S.a2);P(tx,-13+bob,tw,2,'#5a3d22');P(tx+tw-3,-13+bob,3,2,S.trim)}
    if(S.scarf){P(-4,-23+bob,9,3,S.scarf);P(-4,-23+bob,9,1,sh(S.scarf,1.3));P(-7,-22+bob+(sway>0?1:0),4,5,S.scarf)}
    if(S.weapon==='sword'||S.style==='hood'){P(-4-wd,-24+bob,6,4,S.a2);P(-4-wd,-21+bob,6,1,S.a3)}
    // cabeça
    P(-4,-33+bob,8,10,sk);P(3,-33+bob,1,10,skD);P(-3,-23+bob,6,1,skD);P(4,-28+bob,1,2,sk);P(5,-27+bob,1,1,skD);
    if(S.style==='hood'){P(-6,-37+bob,12,5,S.hood);P(-6,-33+bob,4,11,S.hood);P(-6,-37+bob,12,1,sh(S.hood,1.35));P(2,-33+bob,3,2,sh(S.hood,.55));P(2,-28+bob,2,1,S.eye);P(-1,-26+bob,6,4,S.beard)}
    else{P(1,-28+bob,2,2,S.eye);P(1,-28+bob,1,1,'#fff');
      if(S.style==='short'){P(-6,-36+bob,11,3,hr);P(-6,-33+bob,4,9,hr);P(1,-33+bob,4,2,hr);P(-3,-36+bob,5,1,hh);P(-3,-37+bob,3,1,hr);P(1,-37+bob,3,1,hr)}
      else if(S.style==='pony'){P(-6,-36+bob,11,3,hr);P(-6,-33+bob,4,9,hr);P(1,-33+bob,4,2,hr);P(-3,-36+bob,6,1,hh);P(-4,-37+bob,8,1,hr)}
      else if(S.style==='old'){P(-6,-36+bob,11,3,S.hair);P(-6,-33+bob,4,11,S.hair);P(-3,-36+bob,6,1,hh);P(0,-30+bob,4,1,S.hair);P(0,-25+bob,5,6,S.beard);P(1,-19+bob,4,4,S.beard);P(2,-15+bob,2,2,sh(S.beard,.8))}}
    huDetails(x,S,o,cx,gy);
    // braço + arma
    const hx=4,hy=-16+bob+(walk?[0,1,0,-1][fr]:0);
    P(0,-20+bob,3,6,S.robe?S.a3:S.a1);P(0,-20+bob,1,6,S.a2);
    if(S.weapon==='sword'){const tipx=o.atk===1?-2:o.atk===2?26:16,tipy=o.atk===1?-48:o.atk===2?-20:-34;
      GL.push([cx+tipx,gy+tipy,9,S.blade,.6],[cx+(hx+tipx)/2,gy+(hy+tipy)/2,9,S.blade,.4]);spLine(x,cx+hx,gy+hy,cx+tipx,gy+tipy,sh(S.blade,.55),3);spLine(x,cx+hx+1,gy+hy-1,cx+tipx+1,gy+tipy,sh(S.blade,1.15),1);spLine(x,cx+hx,gy+hy,cx+tipx,gy+tipy,'#f0ffff',1);
      P(hx-1,hy-3,2,6,S.trim);P(hx-1,hy-1,3,3,sk)}
    else if(S.weapon==='staff'){P(hx-1,hy-1,3,3,sk);spLine(x,cx+hx+1,gy+1,cx+hx+1,gy-44+bob,'#7a5230',2);const ox=cx+hx+2,oy=gy-47+bob;
      x.fillStyle=sh(S.orb,.6);x.fillRect(ox-3,oy-3,6,6);x.fillStyle=S.orb;x.fillRect(ox-2,oy-3,4,6);x.fillRect(ox-3,oy-2,6,4);x.fillStyle=sh(S.orb,1.7);x.fillRect(ox-1,oy-2,2,2);x.fillStyle='#fff';x.fillRect(ox-1,oy-2,1,1);P(hx-1,-42+bob,6,1,'#c9a050');GL.push([ox,oy,11,S.orb,.55])}
    else if(S.weapon==='lantern'){P(hx,hy-3,1,4,'#4a3a22');P(hx-1,hy+1,5,6,'#2a2218');P(hx,hy+2,3,4,'#ffc84a');P(hx,hy+2,3,1,'#fff0a0');P(hx-1,hy-1,3,3,sk);GL.push([cx+hx+1,gy+hy+4,13,'#ffb43a',.6])}
    if(o.cast){const ox=cx+9,oy=gy-22+bob;P(hx-1,hy-4,3,3,sk);P(4,-19+bob,4,3,S.a1);x.fillStyle='#7fe8ff';x.fillRect(ox-2,oy-2,5,5);x.fillStyle='#fff';x.fillRect(ox,oy,2,2);GL.push([ox,oy,10,'#7fe8ff',.7])}
  }
  spOutline(c);
  const fx=huFinish(x,S,o,cx,gy);
  x.save();x.globalCompositeOperation='lighter';GL.forEach(([gx,gy2,r,col,al])=>glowDot(x,gx,gy2,r,col,al));x.restore();
  return{c,ax:cx,ay:gy,fx};
}

/* ---------- Esqueleto com tocha ---------- */
function drawSkel(o){
  const [c,x]=spC(48,56),cx=24,gy=52,P=(dx,dy,w,h,col)=>RR(x,cx+dx,gy+dy,w,h,col),fr=o.fr|0,walk=o.walk,bob=walk?((fr&1)?-1:0):(o.idle?-1:0);
  const B='#e6e2cc',BD='#a8a48c',BH='#fffbe8',lf=walk?[0,2,0,0][fr]:0,lr=walk?[0,0,0,2][fr]:0;
  P(-4,-11,2,11-lf,B);P(-5,-2-lf,4,2,BD);P(2,-11,2,11-lr,B);P(2,-2-lr,4,2,BD);P(-4,-11,1,11-lf,BH);
  P(-3,-13+bob,7,3,BD);P(-2,-13+bob,5,1,B);P(0,-23+bob,1,10,BD);
  for(let i=0;i<4;i++){P(-5,-22+bob+i*2,11,1,B);P(-5,-21+bob+i*2,11,1,'#3a3a40');}
  P(-5,-23+bob,11,1,BH);
  P(-8,-23+bob,3,3,B);P(-8,-21+bob,2,8,B);P(-9,-14+bob,3,2,BD);
  P(6,-23+bob,3,3,B);P(7,-21+bob,2,6,B);
  // crânio
  P(-5,-33+bob,10,9,B);P(-5,-33+bob,10,1,BH);P(3,-33+bob,2,9,BD);P(-4,-25+bob,8,2,BD);P(-3,-24+bob,1,2,'#2a2a30');P(0,-24+bob,1,2,'#2a2a30');P(2,-24+bob,1,2,'#2a2a30');
  P(-4,-30+bob,3,3,'#1a1620');P(1,-30+bob,3,3,'#1a1620');P(-3,-29+bob,1,1,'#ff5a3a');P(2,-29+bob,1,1,'#ff5a3a');P(-1,-27+bob,2,1,'#2a2a30');
  // elmo enferrujado
  P(-6,-35+bob,12,4,'#6a5a48');P(-6,-35+bob,12,1,'#9a8668');P(-6,-32+bob,2,3,'#4a3c30');
  // tocha / porrete
  const up=o.wind?-18:-10;spLine(x,cx+9,gy-12+bob,cx+(o.wind?12:11),gy+up-20+bob,'#6a4426',2);
  P(8,-14+bob,3,3,BD);
  const fl=(o.t||0)*12;for(let r=0;r<7;r++){const w=Math.max(1,Math.round((7-r)*.6));x.fillStyle=r<2?'#fff3b0':r<4?'#ffb23a':'#e8561c';x.fillRect(cx+(o.wind?12:11)-(w>>1)+Math.round(Math.sin(fl+r)*.6),gy+up-27+bob-r+(o.wind?0:0),w+1,1)}
  spOutline(c);x.save();x.globalCompositeOperation='lighter';glowDot(x,cx+(o.wind?12:11),gy+up-27+bob,12,'#ff9a3c',.55);x.restore();
  return{c,ax:cx,ay:gy};
}

/* ---------- Fantasma de Éter ---------- */
function drawWisp(o){
  const [c,x]=spC(44,56),cx=22,gy=52,fr=o.fr|0;
  const col=o.wind?['#ff5a5a','#ff9a8a','#ffe0d8']:['#1c52e0','#3d8dff','#b4e8ff'];
  for(let r=0;r<40;r++){const y=gy-44+r;let hw=r<10?3+r*1.1:r<22?14-(r-10)*.05:Math.max(1,14-(r-22)*.75);const wv=Math.sin(fr*.8+r*.32)*(r/40)*5;
    [[1,.5],[.78,.82],[.5,.96]].forEach(([k,a],i)=>{x.fillStyle=rgba(col[i],a);const w=Math.max(1,Math.round(hw*2*k));x.fillRect(Math.round(cx+wv-w/2),y,w,1)})}
  x.fillStyle='#fff';x.fillRect(cx-6,gy-31,3,5);x.fillRect(cx+3,gy-31,3,5);x.fillStyle='#10184a';x.fillRect(cx-5,gy-30,2,3);x.fillRect(cx+4,gy-30,2,3);x.fillStyle='#10184a';x.fillRect(cx-2,gy-24,4,2);
  // chamas na cabeça
  x.fillStyle=rgba(col[1],.8);x.fillRect(cx-1,gy-48,2,4);x.fillRect(cx-5,gy-46,2,3);x.fillRect(cx+3,gy-47,2,3);
  x.save();x.globalCompositeOperation='lighter';glowDot(x,cx,gy-28,22,col[1],.5);x.restore();
  return{c,ax:cx,ay:gy};
}

/* ---------- Slime cristalino ---------- */
function drawSlime(o){
  const [c,x]=spC(44,36),cx=22,gy=32,sq=o.sq||1,rx=Math.round(14*sq),ry=Math.round(10/sq);
  blob(x,cx,gy-ry-1,rx,ry,['#0f6e78','#2cc3bd','#78f0e0','#d8fff8']);
  RR(x,cx-4,gy-ry-3,2,5,'#9ff8ff');RR(x,cx+3,gy-ry,2,4,'#7fe8ff');RR(x,cx-4,gy-ry-3,1,2,'#fff');
  RR(x,cx-6,gy-ry,3,3,'#0a2a30');RR(x,cx+2,gy-ry-1,3,3,'#0a2a30');RR(x,cx-6,gy-ry,1,1,'#fff');RR(x,cx+2,gy-ry-1,1,1,'#fff');
  spOutline(c);return{c,ax:cx,ay:gy};
}

/* ---------- Golem de pedra com rachaduras luminosas (inimigo e chefe) ---------- */
function drawGolem(o){
  const s=o.s||1,W=Math.round(64*s),H=Math.round(76*s),cx=W>>1,gy=H-4,[c,x]=spC(W,H);
  const Q=(dx,dy,w,h,col)=>RR(x,cx+dx*s,gy+dy*s,Math.max(1,w*s),Math.max(1,h*s),col),fr=o.fr|0,walk=o.walk,bob=(walk?((fr&1)?-1:0):(o.idle?-1:0));
  const g=o.glow||'#5fe3ff',gl=sh(g,1.6),M='#707b8e',L='#97a3b8',D='#4a5366',DD='#2c3343';
  const lf=walk?[0,2,0,0][fr]:0,lr=walk?[0,0,0,2][fr]:0,up=o.wind?-12:0;
  Q(-9,-14,8,14-lf,D);Q(-9,-14,2,14-lf,M);Q(-10,-4-lf,10,4,DD);Q(-10,-4-lf,10,1,M);Q(1,-14,8,14-lr,D);Q(1,-14,2,14-lr,M);Q(1,-4-lr,10,4,DD);Q(1,-4-lr,10,1,M);
  // braços
  Q(-21,-32+bob+up,7,20-up*.4,D);Q(-21,-32+bob+up,2,20,M);Q(-22,-13+bob+up*.4,9,9,M);Q(-22,-13+bob+up*.4,9,2,L);Q(-22,-6+bob+up*.4,9,2,D);
  Q(14,-32+bob+up,7,20-up*.4,D);Q(14,-32+bob+up,2,20,M);Q(13,-13+bob+up*.4,9,9,M);Q(13,-13+bob+up*.4,9,2,L);Q(13,-6+bob+up*.4,9,2,D);
  // tronco
  Q(-14,-38+bob,28,25,M);Q(-14,-38+bob,28,2,L);Q(-14,-38+bob,3,25,L);Q(9,-38+bob,5,25,D);Q(-14,-16+bob,28,3,D);
  [[-9,-7,-4,-5],[7,5,8,6]].forEach(()=>0);
  x.fillStyle=g;const k=(ax,ay,bx,by)=>spLine(x,cx+ax*s,gy+(ay+bob)*s,cx+bx*s,gy+(by+bob)*s,g,Math.max(1,Math.round(s)));
  k(-9,-36,-5,-30);k(-5,-30,-8,-24);k(-8,-24,-4,-18);k(7,-36,10,-29);k(10,-29,6,-22);k(-12,-20,-9,-15);
  Q(-3,-31+bob,7,7,gl);Q(-2,-30+bob,5,5,'#fff');
  // ombros
  Q(-21,-41+bob,11,9,M);Q(-21,-41+bob,11,2,L);Q(-21,-34+bob,11,2,D);Q(10,-41+bob,11,9,M);Q(10,-41+bob,11,2,L);Q(10,-34+bob,11,2,D);
  [[-19,-41,-21,-52],[-14,-41,-14,-50],[17,-41,19,-52],[13,-41,12,-49]].forEach(([a,b,d,e])=>spLine(x,cx+a*s,gy+(b+bob)*s,cx+d*s,gy+(e+bob)*s,g,Math.max(2,Math.round(s*1.5))));
  // cabeça
  Q(-6,-49+bob,12,10,M);Q(-6,-49+bob,12,2,L);Q(3,-49+bob,3,10,D);Q(-5,-43+bob,4,2,gl);Q(1,-43+bob,4,2,gl);Q(-4,-43+bob,2,1,'#fff');Q(2,-43+bob,2,1,'#fff');Q(-3,-40+bob,6,1,DD);
  if(o.boss){spLine(x,cx-5*s,gy+(-49+bob)*s,cx-11*s,gy+(-62+bob)*s,g,3);spLine(x,cx+5*s,gy+(-49+bob)*s,cx+11*s,gy+(-62+bob)*s,g,3);spLine(x,cx-3*s,gy+(-50+bob)*s,cx-4*s,gy+(-66+bob)*s,gl,2);spLine(x,cx+3*s,gy+(-50+bob)*s,cx+4*s,gy+(-66+bob)*s,gl,2);
    for(let i=0;i<30;i++){const px=cx+Math.round((Math.random()<.5?-1:1)*(8+hash2(i,3)*18)*s),py=gy+Math.round((-38-hash2(i,9)*20)*s);RR(x,px,py,1,1,hash2(i,1)<.5?D:L)}}
  spOutline(c);
  x.save();x.globalCompositeOperation='lighter';glowDot(x,cx,gy+(-27+bob)*s,16*s,g,.5);x.restore();
  return{c,ax:cx,ay:gy};
}

/* ---------- Seleção de sprites por entidade ---------- */
function humFace(f){const ax=Math.abs(f.x),ay=Math.abs(f.y);if(ay>ax*1.15)return f.y>0?'f':'b';return's'}
function sprHero(p,t){
  const face=humFace(p.face),flip=face==='s'&&p.face.x<0,mv=p.moving&&p.dashT<=0;
  let atk=0;if(p.swing){const u=p.swing.t/p.swing.dur;atk=u<.3?1:u<1.15?2:0}
  const cast=p.castT>0,fr=mv?(((p.anim*11/1.45)|0)&3):((t*1.7|0)&1);
  const k=`hero|${face}|${mv?'w':'i'}${fr}|${atk}|${cast?1:0}`;
  return sprGet(k,()=>drawHuman(HSPEC.hero,{face,walk:mv,idle:!mv&&fr===1,fr:mv?fr:0,atk,cast,t:0}),p.flash>0,flip);
}
function sprNpc(n,t){
  const S=HSPEC[n.id]||HSPEC.lyra,P=G.player,dx=P.x-n.x,dy=P.y-n.y;
  const face=Math.abs(dx)>Math.abs(dy)*1.6&&Math.hypot(dx,dy)<6?'s':'f',flip=face==='s'&&dx<0,fr=(t*1.4+n.ph)%2|0;
  return sprGet(`npc|${n.id}|${face}|${fr}`,()=>drawHuman(S,{face,idle:fr===1,t:0}),false,flip);
}
/* Cavaleiro Escarlate: armadura vermelha e capa dourada, em escala 2x (diferente do Guardião de golem) */
HSPEC.escarlate={...HSPEC.knight,cape:'#9a0c1c',capeD:'#3a0508',a1:'#6a1420',a2:'#ff4d5e',a3:'#2a0609',trim:'#ffd34a',blade:'#ffffff',scarf:'#ffd34a',capeLen:26};
function escSprite(e,fl,flip){
  const fr=(e.t*1.1|0)&1,wind=!!(e.pat&&e.pst<1);
  return sprGet(`esc|${fr}|${wind?1:0}`,()=>{const b=drawHuman(HSPEC.escarlate,{face:'f',walk:false,idle:fr===1,fr:0,atk:wind?1:0,cast:false,t:0});
    const[c,x]=spC(b.c.width*2,b.c.height*2);x.imageSmoothingEnabled=false;x.drawImage(b.c,0,0,c.width,c.height);return{c,ax:b.ax*2,ay:b.ay*2}},fl,flip)}
function sprEnemy(e,t){
  const fl=e.flash>0,flip=e.face&&e.face.x<0,moving=e.state==='chase'||e.state==='atk',wind=e.state==='wind';
  if(NSPR[e.type])return nSprite(e,t,fl,flip);
  switch(e.type){
    case'skel':{const fr=moving?(((e.t*8)|0)&3):((e.t*1.6|0)&1);return sprGet(`skel|${moving?'w':'i'}${fr}|${wind?1:0}`,()=>drawSkel({walk:moving,idle:!moving&&fr===1,fr:moving?fr:0,wind,t:0}),fl,flip)}
    case'wisp':{const fr=(e.t*9|0)&7;return sprGet(`wisp|${fr}|${wind?1:0}`,()=>drawWisp({fr,wind}),fl,false)}
    case'slime':{const hop=Math.max(0,Math.sin(e.t*5.5)),sq=e.state==='chase'?1+.14*hop:1+Math.sin(e.t*3)*.04,q=Math.round(sq*20)/20,w2=wind?1.18:q;return sprGet(`slime|${w2}`,()=>drawSlime({sq:w2}),fl,flip)}
    case'golem':{const fr=moving?(((e.t*4)|0)&3):((e.t*1.2|0)&1);return sprGet(`golem|${moving?'w':'i'}${fr}|${wind?1:0}`,()=>drawGolem({walk:moving,idle:!moving&&fr===1,fr:moving?fr:0,wind,s:1}),fl,flip)}
    case'knight':{const fr=moving?(((e.t*7)|0)&3):((e.t*1.6|0)&1);return sprGet(`knight|${moving?'w':'i'}${fr}|${wind?1:0}`,()=>drawHuman(HSPEC.knight,{face:'s',walk:moving,idle:!moving&&fr===1,fr:moving?fr:0,t:0}),fl,flip)}
    case'escarlate':return escSprite(e,fl,flip);
    case'boss':case'arquiteto':{const ph=e.phase||1,glow=e.type==='boss'?(ph===1?'#5fe3ff':ph===2?'#ffb36a':'#ff5d6c'):ENEMIES[e.type].col,wd=e.pat&&e.pst<1,fr=(e.t*1.1|0)&1;return sprGet(`boss|${e.type}|${ph}|${wd?1:0}|${fr}`,()=>drawGolem({idle:fr===1,wind:wd,s:2,glow,boss:true}),fl,flip)}
  }
  return null;
}

/* ============ INTRO E FUNDO DO TÍTULO EM PIXEL ART ============ */
/* Uma única projeção em perspectiva para piso, colunas e personagens.
   Cinco cenas: éter em repouso → ruínas vivas → Guardião → corrupção → herói avança ao portal. */
const PixIntro={
  SC:3,buf:null,bx:null,lw:0,lh:0,sky:null,motes:null,t:0,K:44,
  BEATS:[[0,5.6],[5.6,11.8],[11.8,18],[18,23.4],[23.4,34]],
  hz(){return Math.round(this.lh*.46)},
  // profundidade → escala em px (f) e linha do chão (y = hz + .6·f)
  fOf(d){return this.K/d},
  ensure(W,H){
    const lw=Math.ceil(W/this.SC),lh=Math.ceil(H/this.SC);
    if(this.buf&&this.lw===lw&&this.lh===lh)return;
    this.buf=mk(lw,lh);this.bx=this.buf.getContext('2d');this.bx.imageSmoothingEnabled=false;this.lw=lw;this.lh=lh;
    const hz=this.hz(),sc=mk(lw,hz+1),sx=sc.getContext('2d');
    // céu de entardecer: azul profundo no topo, calor âmbar no horizonte
    const A=[6,14,26],B=[34,44,62],C=[150,104,70];
    for(let y=0;y<=hz;y++){const k=y/hz;let c;
      if(k<.6){const u=k/.6;c=[0,1,2].map(i=>Math.round(A[i]+(B[i]-A[i])*u))}
      else{const u=(k-.6)/.4;c=[0,1,2].map(i=>Math.round(B[i]+(C[i]-B[i])*u*u))}
      sx.fillStyle=`rgb(${c[0]},${c[1]},${c[2]})`;sx.fillRect(0,y,lw,1)}
    this.sky=sc;
    this.buildHall(lw,lh);
    this.motes=Array.from({length:60},()=>({x:Math.random(),y:Math.random(),p:Math.random()*6.28,s:.4+Math.random()*.8}));
  },
  // coluna ou cristal: base no chão da profundidade d
  column(x,d,crys,torch,glow){
    const hz=this.hz(),f=this.fOf(d),base=hz+.6*f,hgt=3.2*f,top=base-hgt,w=Math.max(1,Math.round(f*.6)),g=this.bx;
    if(crys){
      glowDot(g,x,top+hgt*.4,Math.max(4,f*1.4),'#5fe3ff',.35*glow);
      g.fillStyle='#5fe3ff';g.fillRect(Math.round(x-w*.4),Math.round(top),Math.max(1,Math.round(w*.8)),Math.round(hgt));
      g.fillStyle='#d6fbff';g.fillRect(Math.round(x-w*.15),Math.round(top),Math.max(1,Math.round(w*.3)),Math.round(hgt*.5));
      return}
    const xl=Math.round(x-w/2);
    g.fillStyle='#2a3a40';g.fillRect(xl,Math.round(top),w,Math.round(hgt));
    g.fillStyle='#46606a';g.fillRect(xl+1,Math.round(top),Math.max(1,w-3),Math.round(hgt));
    g.fillStyle='rgba(0,0,0,.3)';for(let k=0;k<hgt;k+=Math.max(3,Math.round(f*.4)))g.fillRect(xl,Math.round(top+k),w,1);
    g.fillStyle='#5a6e76';g.fillRect(xl-Math.round(w*.25),Math.round(top-f*.18),Math.round(w*1.5),Math.max(1,Math.round(f*.18)));
    g.fillStyle='#22303a';g.fillRect(xl-Math.round(w*.2),Math.round(base-f*.1),Math.round(w*1.4),Math.max(1,Math.round(f*.12)));
    if(torch){const fl=.75+Math.sin(this.t*11+x)*.15;glowDot(g,x,top+f*.35,Math.max(5,f*1.8),'#ffb050',.6*fl);g.fillStyle='#ffb050';g.fillRect(Math.round(x-1),Math.round(top+f*.2),2,2)}
  },
  // salão estático (paredes entalhadas, teto de caixotões, entrada) pré-renderizado em pixels
  buildHall(w,h){
    const hz=Math.round(h*.46),K=this.K,L=2.6,Hc=4.2,Dend=5,cx=Math.round(w/2);
    const wallCols=[];
    const c=mk(w,h),x2=c.getContext('2d'),img=x2.createImageData(w,h),d=img.data;
    const RGB=hx=>[parseInt(hx.slice(1,3),16),parseInt(hx.slice(3,5),16),parseInt(hx.slice(5,7),16)];
    const CB=RGB('#1a262c'),CP=RGB('#3a4c56'),CP2=RGB('#33444d'),ROSE=RGB('#e0b060'),GOLD=RGB('#b8904a'),GOLDD=RGB('#5a4426');
    const WALL=RGB('#44565f'),WIN=RGB('#35474f'),FR=RGB('#56707a'),PIL=RGB('#4b5f68'),COR=RGB('#6d8790'),DENT=RGB('#9ab3bc'),PLI=RGB('#2a3a42');
    const put=(x,y,col,fog)=>{if(y<0||y>=h||x<0||x>=w)return;const k=(y*w+x)*4;d[k]=col[0]*fog;d[k+1]=col[1]*fog;d[k+2]=col[2]*fog;d[k+3]=255};
    const frac=v=>v-Math.floor(v);
    // teto: caixotões com vigas (escuras), rosáceas douradas no centro de cada painel
    const ceilPix=(x,y)=>{
      const dc=(Hc-.6)*K/(hz-y),X=(x+.5-cx)*dc/K,fog=Math.max(.4,1-dc/12);
      const u=X/1.3,v=dc/1.3,fu=frac(u),fv=frac(v),au=Math.min(fu,1-fu),av=Math.min(fv,1-fv);
      if(au<.06||av<.06)return[CB,fog];
      if(Math.abs(fu-.5)<.05&&Math.abs(fv-.5)<.05)return[ROSE,fog];
      return[(Math.floor(v)%2)?CP2:CP,fog]};
    // parede: pilastras com estrias, painéis em relevo com losango dourado, cornija com dentículos, rodapé
    const wallPix=(dw,y,sh=0)=>{
      const hh=.6-(y-hz)*dw/K,s=dw+sh,fog=Math.max(.35,1-dw/11);
      if(hh<.42)return[PLI,fog];
      if(hh>Hc-.42){if(hh<Hc-.2&&frac(s/.22)<.5)return[DENT,fog];return[COR,fog]}
      const fs=frac(s/1.8);
      if(fs<.09||fs>.91)return[frac(s/.09)<.5?PIL:WALL,fog];
      if(hh>.8&&hh<3.1&&fs>.13&&fs<.87){
        const fu=(fs-.13)/.74,fv=(hh-.8)/2.3,dd=Math.abs(fu-.5)/.4+Math.abs(fv-.5)/.45;
        if(dd<1)return[dd>.8?GOLDD:GOLD,fog];
        if(fu<.07||fu>.93||fv<.06||fv>.94)return[FR,fog];
        return[WIN,fog]}
      return[WALL,fog]};
    for(let x=0;x<w;x++){
      const ax=Math.abs(x+.5-cx);
      if(ax<12)continue;// entrada: transparente, o céu aparece
      if(ax<L*K/Dend){// parede do fundo com moldura de arco
        const top=Math.round(hz+(.6-Hc)*K/Dend),bot=Math.round(hz+.6*K/Dend);
        for(let y=0;y<top;y++){if(y<hz){const[cl,f]=ceilPix(x,y);put(x,y,cl,f)}}
        for(let y=top;y<bot;y++){const edge=ax<13.5||ax>L*K/Dend-1.2;
          put(x,y,edge?FR:((y-top)%6===0?COR:WIN),.6)}
        continue}
      const dw=K*L/ax,ceil=Math.round(hz+(.6-Hc)*K/dw),floor=Math.round(hz+.6*K/dw);
      for(let y=0;y<ceil&&y<hz;y++){const[cl,f]=ceilPix(x,y);put(x,y,cl,f)}
      // paredes laterais são desenhadas a cada quadro (wallsFrame) para acompanhar a câmera
      wallCols.push({x,dw,ceil:Math.max(0,ceil),floor})
    }
    x2.putImageData(img,0,0);this.hallC=c;
    this.wallCols=wallCols;this.wallFn=wallPix;
    this.wc=mk(w,h);this.wcx=this.wc.getContext('2d');this.wImg=this.wcx.createImageData(w,h);
  },
  // paredes laterais com padrão preso ao mundo: sh cresce com o tempo de cena, como a estrada
  wallsFrame(tt){
    const w=this.lw,img=this.wImg,d=img.data,sh=tt*.8;
    d.fill(0);
    for(const c of this.wallCols){
      for(let y=c.ceil;y<c.floor;y++){
        const[col,fog]=this.wallFn(c.dw,y,sh);
        const k=(y*w+c.x)*4;d[k]=col[0]*fog;d[k+1]=col[1]*fog;d[k+2]=col[2]*fog;d[k+3]=255}
    }
    this.wcx.putImageData(img,0,0);
    this.bx.drawImage(this.wc,0,0);
  },
  // skyline contínua de ruínas no horizonte
  skyline(scroll,hz,w){
    const g=this.bx;g.fillStyle='#0d1a24';
    for(let x=0;x<w;x+=3){const u=x+scroll*5;
      const n=Math.abs(Math.sin(Math.floor(u/12)*127.1)*43758.5)%1;
      const hh=9+6*Math.sin(u*.05)+4*Math.sin(u*.19+1)+n*7;
      g.fillRect(x,Math.round(hz-hh),3,Math.round(hh)+1)}
  },
  // cenário base: templo com paredes, teto e entrada ao fundo; estrada e pilares dependem de tt (tempo de cena)
  world(tt,glow=.6,red=0,clock=tt){
    const g=this.bx,w=this.lw,h=this.lh,hz=this.hz(),cx=Math.round(w/2),K=this.K;
    const L=2.6,Hc=4.2,Dend=5,PL=1.9,D0=5;
    this.t=clock;
    g.setTransform(1,0,0,1,0,0);g.globalAlpha=1;g.globalCompositeOperation='source-over';
    g.drawImage(this.sky,0,0);
    this.skyline(0,hz,w);
    // piso: grama nas laterais, pedras da estrada em perspectiva (param a cada tt)
    for(let y=hz+1;y<h;y++){
      const dd=.6*K/(y-hz),f=this.fOf(dd),rw=1.1*f;
      const x0=Math.round(cx-rw),x1=Math.round(cx+rw),z=dd-tt*.8;
      g.fillStyle=(Math.floor(y*.5)%2)?'#1c3b2b':'#183323';g.fillRect(0,y,w,1);
      const phase=((z%.5)+.5)%.5,row=Math.floor(z/.5);const mortar=phase<.07;
      g.fillStyle=mortar?'#24242c':(((row%2)+2)%2?'#4d4d57':'#45454f');
      g.fillRect(x0,y,Math.max(1,x1-x0),1);
      if(!mortar){const sp=Math.max(3,f*.55),off=(((row%2)+2)%2)*sp/2;g.fillStyle='rgba(18,18,26,.55)';
        for(let jx=cx-rw+off;jx<cx+rw;jx+=sp)g.fillRect(Math.round(jx),y,1,1)}
    }
    this.bx.drawImage(this.hallC,0,0);
    this.wallsFrame(tt);
    // pilares: nascem no fundo, aproximam-se e somem ao sair do quadro pela lateral
    const items=[],kc=Math.floor(tt/.9);
    for(let k=kc-8;k<=kc+1;k++){const sSpawn=k*.9,d=D0-(tt-sSpawn);if(d<.3||d>D0)continue;
      for(const side of[-1,1])items.push({d,side,crys:k%4===2&&side>0,torch:k%2===0})}
    items.sort((a,b)=>b.d-a.d);
    for(const it of items){const x=cx+it.side*PL*this.fOf(it.d);this.column(x,it.d,it.crys,it.torch,glow)}
    g.fillStyle='#ffd9a0';
    for(const m of this.motes){const x=Math.round(((m.x*w+Math.sin(clock*.4*m.s+m.p)*6)%w+w)%w),y=Math.round(((m.y*h-clock*(3+m.s*4))%h+h)%h);
      g.globalAlpha=.3+.4*Math.abs(Math.sin(clock*1.7*m.s+m.p));g.fillRect(x,y,1,1)}
    g.globalAlpha=1;
    if(red>0){g.fillStyle=`rgba(130,10,34,${.3*red})`;g.fillRect(0,0,w,h)}
  },
  // fluxo do Éter: feixes de luz do céu até um anel na estrada
  guardian(cx,mode,alpha=1){
    const hz=this.hz(),g=this.bx,col=mode==='red'?'#ff5d6c':'#5fe3ff',rgb=mode==='red'?'255,93,108':'95,227,255';
    const t=this.t,pulse=.8+.2*Math.sin(t*2.2);
    const top=hz+5;
    g.globalAlpha=alpha;
    // feixes: faixas que afinam em direção ao chão, com gradiente e poeira subindo
    for(const[dx,wd]of[[-16,4],[-7,2],[6,2],[15,4]]){
      const xTop=cx+dx,xBot=cx+dx*.2;
      const grd=g.createLinearGradient(0,0,0,top);
      grd.addColorStop(0,`rgba(${rgb},.05)`);grd.addColorStop(.6,`rgba(${rgb},${.34*pulse})`);grd.addColorStop(1,`rgba(${rgb},${.7*pulse})`);
      g.fillStyle=grd;g.beginPath();
      g.moveTo(xTop-wd/2,0);g.lineTo(xTop+wd/2,0);g.lineTo(xBot+.8,top);g.lineTo(xBot-.8,top);g.closePath();g.fill();
      g.fillStyle=`rgb(${rgb})`;
      for(let k=0;k<6;k++){const p=((t*.35+k/6+Math.abs(dx)*.03)%1),y=Math.round(top*(1-p)),x=Math.round(xTop+(xBot-xTop)*p);
        g.globalAlpha=alpha*.9*Math.sin(p*Math.PI);g.fillRect(x,y,1,1)}
      g.globalAlpha=alpha;
    }
    // halo e anel no chão
    glowDot(g,cx,top,26+6*pulse,col,.4*pulse);
    g.strokeStyle=col;g.lineWidth=1;g.globalAlpha=alpha*(.25+.15*pulse);
    g.beginPath();g.ellipse(cx,hz+6,22+3*pulse,4,0,0,Math.PI*2);g.stroke();
    g.globalAlpha=alpha;
    glowDot(g,cx,top,5+3*pulse,'#e8fdff',.7*pulse);
    g.globalAlpha=1;
  },
  // personagem de costas, com escala de profundidade; pés em (x, yFeet)
  walker(key,spec,x,yFeet,sc,walking,t){
    const g=this.bx,fr=walking?Math.floor(t*8)%4:0;
    const s=sprGet(`intro|${key}|${walking?fr:'i'}`,()=>drawHuman(spec,{face:'b',walk:walking,idle:!walking,fr,t:0}),false,false);
    const w=s.c.width*sc,h=s.c.height*sc;
    // sombra no chão que encolhe a cada passo
    const step=walking?Math.abs(Math.sin(t*8*Math.PI/2)):0,sw=(5-step*.8)*sc;
    g.fillStyle='rgba(0,8,12,.4)';g.beginPath();g.ellipse(Math.round(x),Math.round(yFeet),sw,1.6*sc,0,0,Math.PI*2);g.fill();
    // poeira dos passos: partículas que sobem e somem junto aos pés
    if(walking)for(let k=0;k<3;k++){const p=(t*3+k/3)%1,dxp=(k-1)*(5+p*4)*sc;
      g.globalAlpha=.5*(1-p);g.fillStyle='#d8efe0';g.fillRect(Math.round(x+dxp),Math.round(yFeet-p*4*sc),Math.max(1,Math.round(sc)),Math.max(1,Math.round(sc)));}
    g.globalAlpha=1;
    // leve respiração quando parado
    const breath=walking?0:Math.round(Math.sin(t*2.4)*.6)*sc;
    g.drawImage(s.c,Math.round(x-s.ax*sc),Math.round(yFeet-s.ay*sc+(walking&&fr&1?-1:0)*sc+breath),w,h);
    return s;
  },
  beatScene(i,lt,t){
    const g=this.bx,w=this.lw,h=this.lh,hz=this.hz(),cx=Math.round(w/2),GT=12.8;
    if(i===0){// éter em repouso: um cristal cresce do chão no escuro
      g.fillStyle='#02070c';g.fillRect(0,0,w,h);
      const gr=clampN(lt/3.2,0,1),base=hz+30,hgt=Math.round(64*gr);
      glowDot(g,cx,base-hgt*.5,6+40*gr,'#5fe3ff',.5*gr);
      for(let r=0;r<hgt;r++){const half=Math.max(1,Math.round((r<hgt*.5?r*.22:(hgt-r)*.22)+1));
        g.fillStyle=r<hgt*.4?'#bff6ff':'#5fe3ff';g.fillRect(cx-half,base-r,half*2,1)}
      g.fillStyle='#2bb6e6';g.fillRect(cx-22,base,44,1);
      g.fillStyle='#9ff0ff';for(const m of this.motes){if(m.s<.9)continue;const x=Math.round(m.x*w),y=Math.round(((m.y*h-t*4)%h+h)%h);g.globalAlpha=.25+.4*gr;g.fillRect(x,y,1,1)}
      g.globalAlpha=1;
      return}
    if(i===1){// as ruínas vivem: estrada e pilares em movimento
      this.world(t,.6+.4*clampN(lt/4,0,1),0,t);return}
    if(i===2){// o Guardião surge: a estrada e os pilares param
      this.world(Math.min(t,GT),.5,0,t);this.guardian(cx,'cyan',clampN((t-GT)/.8,0,1));return}
    if(i===3){// a corrupção: o templo e o Guardião ficam vermelhos
      this.world(GT,.3,clampN(lt/2,0,1),t);this.guardian(cx,'red');
      for(let k=0;k<14;k++){const x=cx+((k*37)%41)-20,y=Math.round(hz-40+((t*26+k*17)%60));g.fillStyle='#ff5d6c';g.fillRect(x,y,1,2)}
      return}
    // cena final: o herói e Larah andam até a entrada, onde o portal brilha
    this.world(GT,.9,0,t);
    const pw=clampN((lt-1)/4,0,1),px=cx,py=hz+7;
    glowDot(g,px,py,10+40*pw,'#5fe3ff',.35+.35*pw);
    g.fillStyle=`rgba(190,250,255,${.3+.5*pw})`;g.fillRect(px-Math.round(2+10*pw),py-1,Math.round(4+20*pw),2);
    const p=ease(clampN((lt-1.8)/3.4,0,1)),walking=lt>1.8&&p<1,by=h*.78,yEnd=py+8;
    const yFeet=by+(yEnd-by)*p,sc=1.3+(.6-1.3)*p;
    const lyX=cx-22+(cx-6-(cx-22))*p,heX=cx+18+(cx+6-(cx+18))*p;
    this.walker('lyra',HSPEC.lyra,lyX,yFeet,sc,walking,t);
    this.walker('hero',HSPEC.hero,heX,yFeet,sc,walking,t);
    glowDot(g,heX+6*sc,yFeet-44*sc,8*sc,'#5fe3ff',.7);
  },
  // título: a mesma cena do Guardião em loop lento, com paralaxe pelo mouse
  title(ctx,W,H,t,mx=0){
    this.ensure(W,H);
    this.world(t*.4,.5,0,t);this.guardian(Math.round(this.lw/2),'cyan');
    const g=this.bx,w=this.lw,h=this.lh,vg=g.createRadialGradient(w/2,h*.5,h*.3,w/2,h*.5,h*.9);
    vg.addColorStop(0,'rgba(0,0,0,0)');vg.addColorStop(1,'rgba(0,4,8,.85)');g.fillStyle=vg;g.fillRect(0,0,w,h);
    ctx.save();ctx.setTransform(1,0,0,1,0,0);ctx.imageSmoothingEnabled=false;ctx.drawImage(this.buf,0,0,W,H);ctx.restore();
  },
  // intro: cena pelo tempo global t (segundos)
  paint(ctx,W,H,t){
    this.ensure(W,H);
    let i=0;for(let k=0;k<this.BEATS.length;k++)if(t>=this.BEATS[k][0])i=k;
    const[s,e]=this.BEATS[i],lt=t-s,dur=e-s;
    this.beatScene(i,lt,t);
    // transição: escurece nas bordas de cada cena
    const fade=clampN(Math.min(1,lt/.7,(dur-lt)/.7),0,1);
    const g=this.bx;if(fade<1){g.fillStyle=`rgba(0,4,8,${1-fade})`;g.fillRect(0,0,this.lw,this.lh)}
    ctx.save();ctx.setTransform(1,0,0,1,0,0);ctx.imageSmoothingEnabled=false;ctx.drawImage(this.buf,0,0,W,H);ctx.restore();
  }
};
function clampN(v,a,b){return v<a?a:v>b?b:v}

/* ============ FONTE PIXEL (bitmap própria, sem fontes externas) ============ */
const PXF={
  A:[" ### ","#   #","#   #","#####","#   #","#   #","#   #"],
  B:["#### ","#   #","#   #","#### ","#   #","#   #","#### "],
  C:[" ### ","#   #","#    ","#    ","#    ","#   #"," ### "],
  D:["#### ","#   #","#   #","#   #","#   #","#   #","#### "],
  E:["#####","#    ","#    ","#### ","#    ","#    ","#####"],
  F:["#####","#    ","#    ","#### ","#    ","#    ","#    "],
  G:[" ### ","#   #","#    ","# ###","#   #","#   #"," ####"],
  H:["#   #","#   #","#   #","#####","#   #","#   #","#   #"],
  I:[" ### ","  #  ","  #  ","  #  ","  #  ","  #  "," ### "],
  J:["  ###","   # ","   # ","   # ","   # ","#  # "," ##  "],
  K:["#   #","#  # ","# #  ","##   ","# #  ","#  # ","#   #"],
  L:["#    ","#    ","#    ","#    ","#    ","#    ","#####"],
  M:["#   #","## ##","# # #","# # #","#   #","#   #","#   #"],
  N:["#   #","##  #","# # #","#  ##","#   #","#   #","#   #"],
  O:[" ### ","#   #","#   #","#   #","#   #","#   #"," ### "],
  P:["#### ","#   #","#   #","#### ","#    ","#    ","#    "],
  Q:[" ### ","#   #","#   #","#   #","# # #","#  # "," ## #"],
  R:["#### ","#   #","#   #","#### ","# #  ","#  # ","#   #"],
  S:[" ####","#    ","#    "," ### ","    #","    #","#### "],
  T:["#####","  #  ","  #  ","  #  ","  #  ","  #  ","  #  "],
  U:["#   #","#   #","#   #","#   #","#   #","#   #"," ### "],
  V:["#   #","#   #","#   #","#   #","#   #"," # # ","  #  "],
  W:["#   #","#   #","#   #","# # #","# # #","## ##","#   #"],
  X:["#   #","#   #"," # # ","  #  "," # # ","#   #","#   #"],
  Y:["#   #","#   #"," # # ","  #  ","  #  ","  #  ","  #  "],
  Z:["#####","    #","   # ","  #  "," #   ","#    ","#####"],
  "É":["  ## ","#####","#    ","#### ","#    ","#    ","#####"],
  "Ç":[" ### ","#   #","#    ","#    ","#   #"," ### ","  ## "],
  "0":[" ### ","#   #","#  ##","# # #","##  #","#   #"," ### "],
  "1":["  #  "," ##  ","  #  ","  #  ","  #  ","  #  "," ### "],
  "!":["  #  ","  #  ","  #  ","  #  ","  #  ","     ","  #  "],
  "?":[" ### ","#   #","    #","   # ","  #  ","     ","  #  "],
  ".":["     ","     ","     ","     ","     ","  ## ","  ## "],
  ",":["     ","     ","     ","     ","  ## ","   # ","  #  "],
  "-":["     ","     ","     ","#####","     ","     ","     "],
  " ":["   ","   ","   ","   ","   ","   ","   "]
};
/* Desenha texto em pixel art: gradiente por linha, contorno escuro e sombra.
   Retorna um canvas com 1 px por px da fonte; o CSS escala com image-rendering:pixelated. */
function pxCanvas(text,opt={}){
  const up=text.toUpperCase(),gap=1,pad=2;
  const gl=[...up].map(ch=>PXF[ch]||PXF[' ']);
  const W=gl.reduce((s,g)=>s+g[0].length+gap,-gap)+pad*2+1,H=7+pad*2+1;
  const c=mk(W,H),x=c.getContext('2d');
  const mask=mk(W,H),mx=mask.getContext('2d');
  let cx=pad;
  for(const g of gl){for(let r=0;r<7;r++)for(let k=0;k<g[r].length;k++)if(g[r][k]==='#')mx.fillRect(cx+k,pad+r,1,1);cx+=g[0].length+gap}
  const top=opt.top||'#ffffff',mid=opt.mid||'#9ff0ff',bot=opt.bot||'#2bb6e6',edge=opt.edge||'#04101a',shadow=opt.shadow||'#0a3a52';
  // máscara tingida: a forma da fonte preenchida com uma cor
  const tint=col=>{const t=mk(W,H),tx=t.getContext('2d');tx.fillStyle=col;tx.fillRect(0,0,W,H);tx.globalCompositeOperation='destination-in';tx.drawImage(mask,0,0);return t};
  // contorno e sombra
  const ed=tint(edge);for(const[dx,dy]of[[-1,0],[1,0],[0,-1],[0,1],[-1,-1],[1,1],[-1,1],[1,-1]])x.drawImage(ed,dx,dy);
  x.drawImage(tint(shadow),0,1);
  // preenchimento com gradiente de pixel: cada linha da fonte tem uma cor
  const rowCol=r=>r<3?top:r<5?mid:bot;
  for(let r=0;r<7;r++){const band=tint(rowCol(r));const y=pad+r;x.drawImage(band,0,y,W,1,0,y,W,1)}
  return c;
}
/* Substitui todo [data-px] por um logo/rótulo em pixel art.
   data-k = escala CSS (px por pixel da fonte). data-top / data-mid / data-bot = cores. */
function initPixelText(root=document){
  root.querySelectorAll('[data-px]').forEach(el=>{
    const k=+el.dataset.k||4;
    const c=pxCanvas(el.dataset.px,{top:el.dataset.top,mid:el.dataset.mid,bot:el.dataset.bot});
    c.className='pxtext';c.setAttribute('role','img');c.setAttribute('aria-label',el.dataset.px);
    c.style.width=(c.width*k)+'px';c.style.height='auto';
    el.replaceWith(c);
  });
}

/* ============ NOVOS MOBS E BOSSES (inspirados na arte de referência) ============ */

/* ---- mobs comuns ---- */
function drawMobLobo(c,e,t,fl){
  const K=x=>fl?'#fff':x,f=sdir(e.face),dir=f.x>=0?1:-1,mv=e.state==='chase'||e.state==='lunge',st=mv?Math.sin(e.t*11):0;
  shadowAt(c,.5);c.save();c.scale(dir,1);
  c.strokeStyle=K('#4a5470');c.lineWidth=2.4;c.beginPath();c.moveTo(-10,-14);c.quadraticCurveTo(-18,-18,-17,-26+Math.sin(e.t*6)*2);c.stroke();
  c.fillStyle=K('#4a5470');
  [[-6,st],[-2,-st],[3,-st],[7,st]].forEach(([x,s])=>c.fillRect(x,-8,2.4,8+s*2));
  c.beginPath();c.ellipse(0,-12,10,6,0,0,TAU);c.fill();
  c.beginPath();c.ellipse(9,-16,5.5,4.5,0,0,TAU);c.fill();
  c.beginPath();c.moveTo(12,-18);c.lineTo(17,-16);c.lineTo(12,-14);c.fill();
  c.beginPath();c.moveTo(6,-20);c.lineTo(7,-26);c.lineTo(10,-20);c.fill();c.beginPath();c.moveTo(9,-20);c.lineTo(11,-25);c.lineTo(13,-19);c.fill();
  c.shadowColor='#ff5a5a';c.shadowBlur=6;c.fillStyle=K('#ff6a6a');c.fillRect(10,-18,2,1.6);c.shadowBlur=0;
  c.restore();
}
function drawMobAranha(c,e,t,fl){
  const K=x=>fl?'#fff':x,mv=e.state==='chase'||e.state==='atk';shadowAt(c,.55);
  c.save();c.strokeStyle=K('#6a2a7a');c.lineWidth=1.6;
  for(let i=0;i<8;i++){const s=i<4?1:-1,j=i%4,wob=Math.sin(e.t*(mv?12:4)+i*1.3)*1.6;
    const kx=s*(8+j*0.6),ky=-12-(j-1.5)*2.6+wob,fx=s*(16+j*1.8),fy=-1+(j-1.5)*1.2;
    c.beginPath();c.moveTo(s*2,-10);c.lineTo(kx,ky);c.lineTo(fx,fy);c.stroke()}
  c.fillStyle=K('#7a2a8e');c.beginPath();c.ellipse(-1,-10,7.5,6,0,0,TAU);c.fill();
  c.fillStyle=K('#9a3aa8');c.beginPath();c.ellipse(-6,-9,4,3.4,0,0,TAU);c.fill();
  c.fillStyle=K('#3a1a44');c.fillRect(-2,-6,1.4,3);c.fillRect(-3,-5,1.4,3);
  c.shadowColor='#ff3a3a';c.shadowBlur=6;c.fillStyle=K('#ff5a5a');[[-8,-12],[-6,-13],[-9,-11],[-5,-11]].forEach(([x,y])=>c.fillRect(x,y,1.4,1.4));c.shadowBlur=0;
  c.restore();
}
function drawMobGoblin(c,e,t,fl){
  const K=x=>fl?'#fff':x,f=sdir(e.face),dir=f.x>=0?1:-1,mv=e.state==='chase',bob=mv?Math.abs(Math.sin(e.t*9))*2:0;
  shadowAt(c,.36);c.save();c.scale(dir,1);
  c.fillStyle=K('#3d6a2e');c.fillRect(-4,-10,3,10);c.fillRect(1,-10,3,10);
  c.fillStyle=K('#7a5a2a');c.beginPath();c.moveTo(-6,-10-bob);c.lineTo(-5,-22-bob);c.lineTo(5,-22-bob);c.lineTo(6,-10-bob);c.fill();
  c.fillStyle=K('#7fd46a');c.beginPath();c.arc(0,-26-bob,6,0,TAU);c.fill();
  c.beginPath();c.moveTo(4,-28-bob);c.lineTo(12,-31-bob);c.lineTo(6,-24-bob);c.fill();
  c.beginPath();c.moveTo(-4,-28-bob);c.lineTo(-11,-30-bob);c.lineTo(-5,-24-bob);c.fill();
  c.shadowColor='#ffd34a';c.shadowBlur=5;c.fillStyle=K('#ffd34a');c.fillRect(1,-27-bob,1.6,1.6);c.fillRect(-3,-27-bob,1.6,1.6);c.shadowBlur=0;
  c.strokeStyle=K('#5a3a1a');c.lineWidth=1.2;c.beginPath();c.moveTo(9,-6-bob);c.lineTo(9,-34-bob);c.stroke();
  c.fillStyle=K('#c8d0d8');c.beginPath();c.moveTo(9,-34-bob);c.lineTo(12,-38-bob);c.lineTo(7,-37-bob);c.fill();
  c.restore();
}
function drawMobEspectro(c,e,t,fl){
  const K=x=>fl?'#fff':x,bob=Math.sin(e.t*3+e.ph)*3,z=24+bob,wv=Math.sin(e.t*6);
  ell(c,0,1,9,4,'rgba(0,0,0,.25)');c.save();c.translate(0,-z);c.globalCompositeOperation='lighter';
  const g=c.createRadialGradient(0,-6,2,0,-6,20);g.addColorStop(0,K('rgba(230,240,255,.9)'));g.addColorStop(1,K('rgba(120,160,255,0)'));c.fillStyle=g;c.beginPath();c.arc(0,-6,20,0,TAU);c.fill();
  c.globalCompositeOperation='source-over';
  c.fillStyle=K('rgba(190,215,255,.85)');c.beginPath();c.arc(0,-8,8,Math.PI,0);c.lineTo(8,6);
  for(let i=0;i<4;i++){c.lineTo(8-(i+1)*4,(i%2?2:8)+wv)}c.lineTo(-8,6);c.closePath();c.fill();
  c.fillStyle='#0a1430';c.fillRect(-4,-9,3,4);c.fillRect(1,-9,3,4);
  c.shadowColor='#8ab8ff';c.shadowBlur=6;c.fillStyle='#e0f0ff';c.fillRect(-3.5,-8,2,2);c.fillRect(1.5,-8,2,2);c.shadowBlur=0;
  c.restore();
}
function drawMobCultista(c,e,t,fl){
  const K=x=>fl?'#fff':x,f=sdir(e.face),dir=f.x>=0?1:-1,mv=e.state==='chase',st=mv?Math.sin(e.t*8)*1.2:0;
  shadowAt(c,.4);c.save();c.scale(dir,1);
  const g=c.createLinearGradient(-9,0,9,0);g.addColorStop(0,K('#5a1a14'));g.addColorStop(.5,K('#a83a24'));g.addColorStop(1,K('#4a120c'));c.fillStyle=g;
  c.beginPath();c.moveTo(-10,0);c.lineTo(-5+st,-28);c.lineTo(5+st,-28);c.lineTo(10,0);c.closePath();c.fill();
  c.fillStyle=K('#2a0a08');c.beginPath();c.moveTo(-6,-30);c.lineTo(0,-40);c.lineTo(6,-30);c.lineTo(5,-24);c.lineTo(-5,-24);c.closePath();c.fill();
  c.fillStyle=K('#ff9a3a');c.shadowColor='#ff6a2a';c.shadowBlur=8;c.fillStyle=K('#ffb070');c.fillRect(-1,-28,2,2);c.shadowBlur=0;
  c.shadowColor='#ff7a3a';c.shadowBlur=12;c.fillStyle=K('#ffb03a');c.beginPath();c.arc(11,-14+Math.sin(e.t*4)*1.5,3.2,0,TAU);c.fill();c.shadowBlur=0;
  c.restore();
}
function drawMobMago(c,e,t,fl){
  const K=x=>fl?'#fff':x,f=sdir(e.face),dir=f.x>=0?1:-1,mv=e.state==='chase';
  shadowAt(c,.4);c.save();c.scale(dir,1);
  c.fillStyle=K('#3a2a6a');c.beginPath();c.moveTo(-9,0);c.lineTo(-6,-26);c.lineTo(6,-26);c.lineTo(9,0);c.closePath();c.fill();
  c.fillStyle=K('#5a3aa0');c.fillRect(-6,-22,12,2);
  c.fillStyle=K('#d8c8e8');c.beginPath();c.arc(0,-30,5,0,TAU);c.fill();
  c.fillStyle=K('#2a1a4a');c.beginPath();c.moveTo(-7,-32);c.lineTo(0,-50+(mv?Math.sin(e.t*6):0));c.lineTo(7,-32);c.fill();
  c.fillStyle='#1a0a2a';c.fillRect(-2,-31,1.4,1.4);c.fillRect(1,-31,1.4,1.4);
  c.strokeStyle=K('#7a5a3a');c.lineWidth=1.4;c.beginPath();c.moveTo(12,0);c.lineTo(12,-36);c.stroke();
  c.shadowColor='#c47dff';c.shadowBlur=10;c.fillStyle=K('#e0b0ff');c.beginPath();c.arc(12,-38,3.4,0,TAU);c.fill();c.shadowBlur=0;
  c.restore();
}

/* ---- bosses: silhuetas com contorno escuro, luz de borda e pontos focais brilhantes (legibilidade) ---- */
const BOL='#0b0614';
function bpoly(c,pts,fill,lw=1.6){c.beginPath();c.moveTo(pts[0][0],pts[0][1]);for(let i=1;i<pts.length;i++)c.lineTo(pts[i][0],pts[i][1]);c.closePath();c.fillStyle=fill;c.fill();c.lineWidth=lw;c.strokeStyle=BOL;c.stroke()}
function bell(c,x,y,rx,ry,fill,lw=1.6,rot=0){c.beginPath();c.ellipse(x,y,rx,ry,rot,0,TAU);c.fillStyle=fill;c.fill();c.lineWidth=lw;c.strokeStyle=BOL;c.stroke()}
function bglow(c,x,y,r,col,a){c.save();c.globalCompositeOperation='lighter';glowDot(c,x,y,r,col,a);c.restore()}
function drawBossRei(c,e,t,fl){
  const K=x=>fl?'#fff':x,wd=e.pat&&e.pst<1,bob=Math.sin(t*2)*2.5,sw=Math.sin(t*2.6)*2.5;
  shadowAt(c,.8,.35);
  c.save();c.scale(2,2);
  bglow(c,0,-40,52,'#9a6cff',.5);
  // manto fantasmagórico: cauda ondulante com brilho na borda
  const tg=c.createLinearGradient(0,-60,0,4);tg.addColorStop(0,K('#7a5ad8'));tg.addColorStop(1,K('#2a1656'));
  c.beginPath();c.moveTo(-16,-52-bob);c.quadraticCurveTo(-30,-18,-26,2+sw);for(let i=0;i<=6;i++)c.lineTo(-26+i*8.7,(i%2?-3:5)+sw*(i%2?-1:1));c.quadraticCurveTo(30,-18,16,-52-bob);c.closePath();
  c.fillStyle=tg;c.fill();c.lineWidth=1.6;c.strokeStyle=BOL;c.stroke();
  // túnica
  bpoly(c,[[-13,-52-bob],[13,-52-bob],[11,-22],[18,0],[-18,0],[-11,-22]],K('#5a34b0'));
  bpoly(c,[[-3,-50-bob],[3,-50-bob],[3,0],[-3,0]],K('#e8c060'),1);
  c.fillStyle=K('#e8c060');c.fillRect(-18,-3,36,3);
  // ombreiras com espinhos dourados
  [-1,1].forEach(s=>bpoly(c,[[s*11,-56-bob],[s*22,-52-bob],[s*20,-44-bob],[s*12,-46-bob]],K('#7a4ac8')));
  // braço esquerdo com orbe mágica
  bpoly(c,[[-14,-48-bob],[-22,-36-bob],[-20,-22],[-14,-26]],K('#4a2a98'));
  bglow(c,-18,-18,10,'#ff7ae0',.7);bell(c,-18,-18,3.4,3.4,K('#ffd6f6'),1.2);
  // cabeça pálida com olhos incandescentes
  bell(c,0,-62-bob,8.5,9,K('#ece2ff'));
  bell(c,-3.4,-63-bob,2.6,1.9,K('#1a0c30'),.8);bell(c,3.4,-63-bob,2.6,1.9,K('#1a0c30'),.8);
  bglow(c,-3.4,-63-bob,4,'#9fe8ff',.9);bglow(c,3.4,-63-bob,4,'#9fe8ff',.9);
  c.fillStyle=K('#fff');c.fillRect(-4.2,-63.8-bob,1.6,1.2);c.fillRect(2.6,-63.8-bob,1.6,1.2);
  c.strokeStyle=K('#3a2070');c.lineWidth=.9;c.beginPath();c.moveTo(-3,-56-bob);c.lineTo(3,-56-bob);c.stroke();
  // coroa dourada com joias
  bpoly(c,[[-10,-68-bob],[-11,-80-bob],[-5,-73-bob],[0,-84-bob],[5,-73-bob],[11,-80-bob],[10,-68-bob]],K('#f0c040'));
  bell(c,0,-74-bob,2,2,K('#ff7ae0'),.8);bell(c,-6.5,-70-bob,1.4,1.4,K('#9fe8ff'),.6);bell(c,6.5,-70-bob,1.4,1.4,K('#9fe8ff'),.6);
  // espada na mão direita, com lâmina brilhante
  c.save();c.translate(20,-34-bob);c.rotate(wd?-1.25:-.25);
  bpoly(c,[[-2,0],[2,0],[2.6,-40],[0,-46],[-2.6,-40]],K('#eaf2ff'),1.1);
  bpoly(c,[[-6,0],[6,0],[6,2.5],[-6,2.5]],K('#e8c060'),1);bell(c,0,-1.3,1.6,1.6,K('#b48cff'),.6);
  c.restore();
  c.restore();
}
function drawBossDragao(c,e,t,fl){
  const K=x=>fl?'#fff':x,wd=e.pat&&e.pst<1,flap=Math.sin(t*3)*5;
  shadowAt(c,1.5,.4);
  c.save();c.scale(1.9,1.9);
  bglow(c,4,-26,44,'#ff6a2a',wd?.6:.35);
  // asas: membrana escura com ossos em destaque
  [-1,1].forEach(s=>{const fx=s;
    bpoly(c,[[s*4,-30],[s*26,-54-flap],[s*42,-50-flap*.6],[s*34,-40],[s*44,-34],[s*30,-26],[s*36,-18],[s*18,-16],[s*6,-18]],K(s>0?'#8a1e1e':'#6a1616'),1.4);
    c.strokeStyle=K('#ffb070');c.lineWidth=1.1;c.beginPath();c.moveTo(s*4,-30);c.lineTo(s*26,-54-flap);c.moveTo(s*26,-54-flap);c.lineTo(s*44,-34);c.moveTo(s*4,-30);c.lineTo(s*36,-18);c.stroke()});
  // cauda com espinho
  c.lineWidth=7;c.strokeStyle=BOL;c.beginPath();c.moveTo(-10,-18);c.quadraticCurveTo(-34,-8,-46,-16+Math.sin(t*4)*3);c.stroke();
  c.lineWidth=4.4;c.strokeStyle=K('#c83a24');c.stroke();
  bpoly(c,[[-46,-16+Math.sin(t*4)*3],[-54,-22+Math.sin(t*4)*3],[-48,-12+Math.sin(t*4)*3]],K('#f0c060'),1);
  // corpo com barriga clara
  const bg=c.createLinearGradient(0,-40,0,0);bg.addColorStop(0,K('#f05a40'));bg.addColorStop(1,K('#7a1a14'));
  c.beginPath();c.ellipse(0,-20,22,12,-.08,0,TAU);c.fillStyle=bg;c.fill();c.lineWidth=1.6;c.strokeStyle=BOL;c.stroke();
  bell(c,2,-14,14,5,K('#ffb090'),.8,-.08);
  // placas dorsais
  for(let i=0;i<5;i++){bpoly(c,[[-14+i*6,-30+i*.5],[-11+i*6,-40+i*.4],[-8+i*6,-30+i*.5]],K('#ffa040'),1)}
  // patas
  bpoly(c,[[-14,-10],[-10,-10],[-10,0],[-18,0],[-16,-6]],K('#8a2418'),1);bpoly(c,[[6,-10],[10,-10],[12,0],[4,0],[6,-6]],K('#8a2418'),1);
  // pescoço e cabeça grande
  bpoly(c,[[16,-28],[22,-44],[28,-54],[34,-50],[28,-36],[30,-24]],K('#f05a40'),1.5);
  bpoly(c,[[26,-52],[46,-46],[46,-40],[28,-40]],K('#e04a34'),1.5);
  bpoly(c,[[46,-46],[50,-44],[46,-41]],K('#ffb070'),.8);
  bpoly(c,[[24,-54],[22,-68],[30,-55]],K('#f2e6c8'),1.1);bpoly(c,[[32,-54],[34,-66],[38,-53]],K('#f2e6c8'),1.1);
  // olho brilhante
  bell(c,32,-50,4,3.6,K('#ffe060'),1);bglow(c,32,-50,7,'#ffcc40',.8);bell(c,32.8,-50,1.3,2.4,K('#200606'),.5);
  // mandíbula com brasas quando vai soltar fogo
  if(wd){bglow(c,50,-42,16,'#ffb03a',.9);for(let i=0;i<6;i++){bglow(c,50+i*6,-42+Math.sin(i*1.7)*2,5+i*1.4,'#ffd060',.8)}}
  c.restore();
}
function drawBossGelo(c,e,t,fl){
  const K=x=>fl?'#fff':x,wd=e.pat&&e.pst<1,bob=Math.sin(t*1.8)*2;
  shadowAt(c,1,.35);
  c.save();c.scale(2,2);
  bglow(c,0,-34,46,'#7fe0ff',.45);
  // capa de gelo com bordas claras
  const cg=c.createLinearGradient(0,-50,0,0);cg.addColorStop(0,K('#2a6aa0'));cg.addColorStop(1,K('#153a5e'));
  bpoly(c,[[-16,-50-bob],[-24,-6],[-14,2],[14,2],[24,-6],[16,-50-bob]],cg,1.6);
  // placas da armadura (peitoral com linhas claras)
  bpoly(c,[[-14,-50-bob],[14,-50-bob],[12,-22],[0,-16],[-12,-22]],K('#b8ecff'),1.6);
  c.strokeStyle=K('#2a7aa8');c.lineWidth=1.2;c.beginPath();c.moveTo(0,-46-bob);c.lineTo(0,-18);c.moveTo(-9,-36);c.lineTo(9,-36);c.stroke();
  bpoly(c,[[-14,-22],[-18,-6],[-8,-8],[-6,-22]],K('#7fd0f0'),1.2);bpoly(c,[[14,-22],[18,-6],[8,-8],[6,-22]],K('#7fd0f0'),1.2);
  // pernas
  bpoly(c,[[-12,-6],[-3,-6],[-4,6],[-13,6]],K('#1a4a72'),1.4);bpoly(c,[[3,-6],[12,-6],[13,6],[4,6]],K('#1a4a72'),1.4);
  // ombreiras em forma de cristal
  [-1,1].forEach(s=>bpoly(c,[[s*14,-54-bob],[s*26,-60-bob],[s*22,-46-bob]],K('#dff8ff'),1.4));
  // cabeça com elmo e visor brilhante
  bell(c,0,-54-bob,9,9.5,K('#cfeeff'),1.6);
  bpoly(c,[[-7,-56-bob],[7,-56-bob],[6,-50-bob],[0,-47-bob],[-6,-50-bob]],K('#1a4a72'),1.2);
  bglow(c,-3.2,-53-bob,3.4,'#9ff0ff',1);bglow(c,3.2,-53-bob,3.4,'#9ff0ff',1);
  c.fillStyle=K('#eaffff');c.fillRect(-4.2,-54-bob,2,1.4);c.fillRect(2.2,-54-bob,2,1.4);
  // coroa de espinhos de gelo
  for(let i=0;i<5;i++){const x=-8+i*4,h=i%2?12:18;bpoly(c,[[x-2.2,-62-bob],[x,-62-bob-h],[x+2.2,-62-bob]],K('#f2fcff'),1)}
  // alabarda de gelo na mão direita
  c.save();c.translate(22,-30-bob);c.rotate(wd?-1.1:.05);
  bpoly(c,[[-1.4,0],[1.4,0],[1.4,-44],[-1.4,-44]],K('#5a9ad0'),1);
  bpoly(c,[[1.4,-44],[10,-50],[12,-40],[4,-36],[1.4,-36]],K('#e6fbff'),1.2);
  bpoly(c,[[-1.4,-38],[-9,-42],[-9,-34],[-1.4,-32]],K('#a6e8ff'),1.1);
  c.restore();
  // partículas de neve orbitando
  for(let i=0;i<8;i++){const a=t*.6+i/8*TAU,x=Math.cos(a)*36,y=-30+Math.sin(a)*12;bell(c,x,y,1.4,1.4,K('#f2fcff'),.4)}
  c.restore();
}
function drawBossDevorador(c,e,t,fl){
  const K=x=>fl?'#fff':x,bob=Math.sin(t*1.6)*3;
  shadowAt(c,1.2,.35);
  c.save();c.scale(1.8,1.8);
  bglow(c,0,-36-bob,52,'#c060ff',.5);
  // tentáculos grossos com ventosas e pontas enroladas
  for(let i=0;i<6;i++){const a=i/6*TAU+t*.45,R=24,ex=Math.cos(a)*(R+30+Math.sin(t*3+i)*5),ey=-34-bob+Math.sin(a)*(R*.9+16);
    const mx=Math.cos(a+.7)*R*1.1,my=-34-bob+Math.sin(a+.7)*R*.9;
    c.beginPath();c.moveTo(Math.cos(a)*16,-34-bob+Math.sin(a)*12);c.quadraticCurveTo(mx,my,ex,ey);c.lineWidth=8;c.strokeStyle=BOL;c.stroke();
    c.lineWidth=5;c.strokeStyle=K(i%2?'#9a40d0':'#7a2aa8');c.stroke();
    c.fillStyle=K('#f0c8ff');for(let k=1;k<=3;k++){const px=lerp(Math.cos(a)*16,ex,k/4),py=lerp(-34-bob+Math.sin(a)*12,ey,k/4);c.beginPath();c.arc(px,py,1.2,0,TAU);c.fill()}}
  // corpo: esfera de carne com brilho de borda
  const g=c.createRadialGradient(-8,-44-bob,4,0,-34-bob,28);g.addColorStop(0,K('#f0b8ff'));g.addColorStop(.55,K('#8a34b8'));g.addColorStop(1,K('#3a0e56'));
  c.beginPath();c.arc(0,-34-bob,24,0,TAU);c.fillStyle=g;c.fill();c.lineWidth=2;c.strokeStyle=BOL;c.stroke();
  // olhos menores ao redor
  [[-14,-50,4.2],[14,-48,4.2],[-16,-22,3.4],[15,-22,3.4],[0,-58,3.6]].forEach(([x,y,r],i)=>{
    bell(c,x,y-bob*.5,r,r,K('#ffffff'),1.1);bell(c,x,y-bob*.5,r*.5,r*.5,K('#8a1aa8'),.6);bell(c,x,y-bob*.5,r*.22,r*.22,K('#120018'),.3)});
  // olho central gigante com íris e pupila
  const ey=-34-bob+Math.sin(t*2)*1;bell(c,0,ey,11.5,11.5,K('#fff6ff'),1.8);
  bell(c,0,ey,6.6,6.6,K('#b028e0'),1.2);bglow(c,0,ey,8,'#ff9af0',.7);
  bell(c,0,ey,3,3.6,K('#0a0010'),.8);
  c.fillStyle=K('#fff');c.fillRect(-2.6,ey-4,1.2,1.2);
  c.restore();
}
const NEWDRAW={lobo:drawMobLobo,aranha:drawMobAranha,goblin:drawMobGoblin,espectro:drawMobEspectro,cultista:drawMobCultista,mago:drawMobMago,rei:drawBossRei,dragao:drawBossDragao,gelo:drawBossGelo,devorador:drawBossDevorador};

/* ================= NOVOS ASSETS (pixel art) ================= */
const bay=(x,y)=>[0,8,2,10,12,4,14,6,3,11,1,9,15,7,13,5][(y&3)*4+(x&3)]/16;
const hs=(a,b)=>{const h=Math.sin(a*127.1+b*311.7)*43758.5;return h-Math.floor(h)};
// esfera/elipse com luz no canto superior esquerdo, tons em degradê com dither ordenado
function ball(x,cx,cy,rx,ry,pal,rim){const n=pal.length;
  for(let j=Math.floor(cy-ry);j<=Math.ceil(cy+ry);j++)for(let i=Math.floor(cx-rx);i<=Math.ceil(cx+rx);i++){
    const nx=(i+.5-cx)/rx,ny=(j+.5-cy)/ry,d=nx*nx+ny*ny;if(d>1)continue;
    const l=Math.max(0,Math.min(.999,-.45*nx-.55*ny+.7*Math.sqrt(1-d))),v=l*(n-1);let k=Math.floor(v);const f=Math.max(0,Math.min(1,(v-k-.35)/.3));if(f>bay(i,j)&&k<n-1)k++;
    x.fillStyle=(rim&&nx*.6+ny*.6>.74)?rim:pal[k];x.fillRect(i,j,1,1)}}
function flame(x,cx,by,h,w,t,cl){for(let r=0;r<h;r++){const k=r/h,ww=Math.max(1,Math.round(w*(1-k)*(.85+.25*Math.sin(t*13+r*.9)))),o=Math.round(Math.sin(t*9+r*.55)*k*2.5);RR(x,cx+o-ww/2-1,by-r,ww+2,1,cl[2]);RR(x,cx+o-ww/2,by-r,ww,1,k<.3?cl[0]:cl[1])}}
function spark(x,cx,cy,r,n,t,cl){for(let i=0;i<n;i++){const a=t*(.9+i%3*.3)+i*2.4,px=Math.round(cx+Math.cos(a)*r*(.55+.45*Math.sin(i*1.7))),py=Math.round(cy+Math.sin(a*1.3+i)*r*.8-((t*14+i*7)%10));if(((t*7+i*3)|0)%3)RR(x,px,py,1,1,cl[i%cl.length])}}
function spike(x,X,Y,h,w,pal){for(let r=0;r<h;r++){const ww=Math.max(1,Math.round(w*(1-r/h)));RR(x,X-ww/2,Y-r,ww,1,pal[1]);RR(x,X-ww/2,Y-r,1,1,pal[2]);RR(x,X+ww/2-1,Y-r,1,1,pal[0])}}
const GLOW=(x,a)=>{x.save();x.globalCompositeOperation='lighter';a.forEach(g=>glowDot(x,...g));x.restore()};


function skelN(t){const[c,x]=spC(56,64),cx=26,gy=60,sn=Math.sin(t*7),bob=Math.round(Math.abs(sn)*1),P=(a,b,w,h,col)=>RR(x,cx+a,gy+b,w,h,col),BN=['#6c6652','#a8a48c','#e6e2cc','#fffbe8'],fk=((t*10)|0)%3===0;
  [-1,1].forEach(s=>{const l=Math.max(0,Math.round(sn*s*3));P(s*3-1,-13,2,7,BN[2]);ball(x,cx+s*3,gy-6,2,2,BN);P(s*3-1,-6-l,2,5,BN[1]);P(s*3-2+(s>0?1:0),-2-l,5,2,BN[1]);P(s*3-2+(s>0?1:0),-2-l,5,1,BN[3])});
  ball(x,cx,gy-14+bob,5.5,2.8,BN);P(-1,-26+bob,2,13,BN[0]);for(let i=0;i<7;i++)P(-1,-26+bob+i*2,2,1,BN[3]);
  for(let i=0;i<5;i++){const w=5-(Math.abs(i-1.5)*.7|0),y=-26+bob+i*2.4;P(-w-1,y+1,2*w+2,1,'#15121c');P(-w-1,y,w,1,BN[2]);P(1,y,w,1,BN[1]);P(-w-1,y,1,2,BN[3])}
  GLOW(x,[[cx,gy-21+bob,9,'#5fe0b0',.3+.15*Math.sin(t*5)]]);
  P(-8,-28+bob,16,1,BN[3]);ball(x,cx-8,gy-27+bob,2.4,2.4,BN);ball(x,cx+8,gy-27+bob,2.4,2.4,BN);
  P(-10,-26+bob,2,7,BN[2]);ball(x,cx-9,gy-19+bob,2,2,BN);P(-10,-19+bob,2,6,BN[1]);P(-11,-13+bob,4,2,BN[2]);
  P(7,-26+bob,2,5,BN[2]);spLine(x,cx+8,gy-22+bob,cx+11,gy-33+bob,BN[1],2);P(10,-34+bob,4,3,BN[2]);
  const hy=gy-34+bob;ball(x,cx,hy-4,7.5,5,['#3a2c22','#6a5a48','#9a8668','#c8b490']);ball(x,cx,hy,6,6,BN);
  P(-4,-28+bob,8,3,BN[1]);for(let i=0;i<4;i++)P(-3+i*2,-27+bob,1,2,i&1?BN[2]:BN[3]);
  P(-7,-39+bob,14,2,'#6a5a48');P(-7,-39+bob,14,1,'#9a8668');P(0,-39+bob,1,6,'#6a5a48');[-5,4].forEach(r=>P(r,-39+bob,1,1,'#c8b490'));P(-6,-37+bob,2,1,'#8a4a22');P(3,-38+bob,3,1,'#8a4a22');
  P(-4,-36+bob,3,3,'#120d18');P(1,-36+bob,3,3,'#120d18');P(-3,-35+bob,1,1,fk?'#ff9a5a':'#ff3a2a');P(2,-35+bob,1,1,fk?'#ff9a5a':'#ff3a2a');P(-1,-33+bob,2,2,'#1a1620');spLine(x,cx+3,hy-7,cx+2,hy-3,'#2a2a30');
  spLine(x,cx+12,gy-32+bob,cx+13,gy-43+bob,'#6a4426',2);
  spOutline(c);flame(x,cx+13,gy-43+bob,15,6,t,['#fff3b0','#ffb23a','#c8401a']);
  GLOW(x,[[cx+13,gy-50+bob,16,'#ff9a3c',.5],[cx-2,hy-2,7,'#ff3a2a',.12]]);spark(x,cx+13,gy-52+bob,8,6,t,['#ffd070','#ff8a3a']);return{c,ax:cx,ay:gy}}

function wispN(t){const[c,x]=spC(64,76),cx=32,gy=70,col=['#0e2aa0','#1c52e0','#3d8dff','#8fd0ff','#e6f8ff'];
  for(let r=0;r<48;r++){const hw=r<12?3+r*1.05:r<26?15-(r-12)*.08:Math.max(0,15-(r-26)*.72),wv=Math.sin(t*5+r*.3)*(r/48)*6;
    for(let i=-Math.ceil(hw);i<=Math.ceil(hw);i++){const d=Math.abs(i)/(hw||1);if(d>1)continue;if(r>34&&bay(i+40,r)<(r-34)/14*(.4+d*.7))continue;
      let k=d>.85?0:d>.6?1:d>.32?2:d>.12?3:4;if(i<0&&k<4&&d>.3)k++;x.fillStyle=col[k];x.fillRect(Math.round(cx+wv+i),gy-58+r,1,1)}}
  const P=(a,b,w,h,cc)=>RR(x,cx+a,gy+b,w,h,cc),ex=Math.sin(t*2)>0?1:0;
  P(-7,-45,4,5,'#fff');P(3,-45,4,5,'#fff');P(-6+ex,-44,2,3,'#0a1040');P(4+ex,-44,2,3,'#0a1040');P(-7,-46,4,1,col[3]);P(3,-46,4,1,col[3]);P(-2,-38,4,3+(((t*4)|0)&1),'#0a1040');
  for(let s=-1;s<=1;s+=2){let px=cx+s*13,py=gy-36;for(let i=0;i<11;i++){px+=s*.9;py+=Math.sin(t*5+i*.6+s)*1.1+.6;RR(x,px,py,2,2,i>7?col[4]:col[2]);RR(x,px,py,1,1,col[3])}for(let f=-1;f<=1;f++)RR(x,px+s*2,py+2+f*2,2,1,col[4])}
  spOutline(c);[[-4,-52,5],[0,-55,7],[4,-51,5]].forEach(([a,b,h],i)=>flame(x,cx+a,gy+b+6,h+Math.round(Math.sin(t*9+i*2)*1.5),3,t+i,['#e6f8ff','#8fd0ff','#3d8dff']));
  GLOW(x,[[cx,gy-34,26,'#3d8dff',.5],[cx,gy-34,10,'#e6f8ff',.18]]);spark(x,cx,gy-34,24,9,t,['#e6f8ff','#8fd0ff','#3d8dff']);return{c,ax:cx,ay:gy}}

function slimeN(t){const[c,x]=spC(64,52),cx=32,gy=46,hop=Math.max(0,Math.sin(t*5)),sq=1+.1*Math.sin(t*5+1.6),rx=Math.round(17*sq),ry=Math.round(12/sq),cy=gy-ry-Math.round(hop*7),P=(a,b,w,h,cc)=>RR(x,a,b,w,h,cc),pu=.5+.5*Math.sin(t*3);
  ball(x,cx,gy-1,rx+4-Math.round(hop*3),2.4,['#0a4a58','#0f6e78','#2cc3bd']);
  ball(x,cx,cy,rx,ry,['#0a4a58','#0f6e78','#2cc3bd','#78f0e0','#c8fff6'],'#4fe0d0');
  [[-8,-ry+2,8,4],[1,-ry+1,10,5],[7,-ry+3,6,3]].forEach(([a,b,h,w],i)=>spike(x,cx+a,cy+b,h,w,['#2cc3bd','#9ff8ff','#e8ffff']));
  const g=pu>.5?'#e8ffb0':'#b8ff7a';for(let r=-4;r<=4;r++)P(cx-4+Math.abs(r)-1+1,cy+1+r,9-2*Math.abs(r),1,r<0?g:'#5fbf3a');P(cx-1,cy-1,2,2,'#fff');
  for(let i=0;i<3;i++){const by=cy+ry-3-((t*6+i*9)%(ry*1.6)),bx=cx-8+i*8+Math.round(Math.sin(t*3+i)*1.5);if(by>cy-ry+2){x.fillStyle='#d8fff8';[[1,0],[0,1],[2,1],[1,2]].forEach(([a,b])=>x.fillRect(bx+a,Math.round(by)+b,1,1));P(bx+1,Math.round(by)+1,1,1,'#7fe8ff')}}
  P(cx-9,cy-1,4,5,'#0a2a30');P(cx+3,cy-2,4,5,'#0a2a30');P(cx-8,cy,1,1,'#fff');P(cx+4,cy-1,1,1,'#fff');P(cx-7,cy+2,1,1,'#7fe8ff');P(cx+5,cy+1,1,1,'#7fe8ff');P(cx-2,cy+5,4,1,'#0a2a30');
  P(cx-10,cy-ry+3,3,1,'#fff');P(cx-11,cy-ry+4,1,2,'#fff');
  spOutline(c);GLOW(x,[[cx,cy+1,14,'#b8ff7a',.2+.2*pu],[cx,cy,rx+6,'#2cc3bd',.15]]);spark(x,cx,cy,rx,5,t,['#e8ffff','#7fe8ff']);return{c,ax:cx,ay:gy}}

function golemN(t){const[c,x]=spC(88,100),cx=44,gy=92,sn=Math.sin(t*4),bob=Math.round(Math.abs(sn)),g='#5fe3ff',gl='#c8f8ff',R=['#232a38','#3a4256','#5a6378','#7e8aa2','#a6b2c8'],pu=.5+.5*Math.sin(t*3),P=(a,b,w,h,cc)=>RR(x,cx+a,gy+b,w,h,cc);
  const blk=(a,b,w,h,s=1)=>{P(a,b,w,h,R[2]);P(a,b,w,1,R[4]);P(a,b,1,h,R[3]);P(a+w-2,b,2,h,R[1]);P(a,b+h-1,w,1,R[0]);for(let i=0;i<w*h/22;i++)P(a+1+Math.floor(hs(a+i,s)*(w-3)),b+1+Math.floor(hs(i,b+s)*(h-2)),1,1,hs(i,a)>.5?R[1]:R[3]);if(h>12){spLine(x,cx+a+w*.3,gy+b+2,cx+a+w*.55,gy+b+h*.6,R[0]);spLine(x,cx+a+w*.55,gy+b+h*.6,cx+a+w*.4,gy+b+h-2,R[0])}};
  const l1=Math.max(0,Math.round(-sn*3)),l2=Math.max(0,Math.round(sn*3));
  blk(-15,-20,12,20-l1,1);P(-17,-4-l1,14,4,R[1]);P(-17,-4-l1,14,1,R[3]);blk(3,-20,12,20-l2,2);P(3,-4-l2,14,4,R[1]);P(3,-4-l2,14,1,R[3]);
  blk(-30,-46+bob,10,20,3);blk(20,-46+bob,10,20,4);
  blk(-19,-50+bob,38,32,5);P(-19,-22+bob,38,3,R[0]);
  for(let r=0;r<5;r++){P(-18+r*7+(r&1)*3,-50+bob,3,1,'#3f8a4a');P(-17+r*7+(r&1)*3,-51+bob,1,1,'#6fc06a')}
  [[-14,-44,-10,-34],[-10,-34,-14,-26],[12,-44,15,-32],[15,-32,10,-24],[-4,-30,-9,-20],[5,-30,9,-22],[-16,-26,-13,-20]].forEach(([a,b,d,e])=>{spLine(x,cx+a,gy+b+bob,cx+d,gy+e+bob,g,1);spLine(x,cx+a+1,gy+b+bob,cx+d+1,gy+e+bob,sh(g,.5),1)});
  ball(x,cx,gy-36+bob,7,7,['#0a5a78','#1ca0c8','#5fe3ff',gl,'#fff']);
  [-7,5].forEach(a=>{P(a,-24+bob,2,1,Math.sin(t*3+a)>0?g:R[1])});P(-2,-22+bob,4,1,Math.sin(t*3)>0?g:R[1]);
  ball(x,cx-25,gy-52+bob,10,7,R);ball(x,cx+25,gy-52+bob,10,7,R);spike(x,cx-27,gy-56+bob,13,4,[R[1],g,gl]);spike(x,cx-21,gy-56+bob,9,3,[R[1],g,gl]);spike(x,cx+27,gy-56+bob,13,4,[R[1],g,gl]);spike(x,cx+21,gy-56+bob,9,3,[R[1],g,gl]);
  blk(-35,-27+bob,14,13,6);blk(21,-27+bob,14,13,7);P(-34,-24+bob,12,1,g);P(22,-24+bob,12,1,g);
  [-1,1].forEach((s,i)=>{for(let k=0;k<3;k++){const o=t*2+k*2.1+i;blk(Math.round(s*(41+Math.sin(o)*3))-3,Math.round(-34+Math.cos(o*1.3)*5+k*5)+bob,5,5,8+k)}});
  blk(-9,-65+bob,18,15,9);P(-7,-60+bob,14,3,'#05222c');P(-6,-59+bob,12,1,g);const sx=Math.round(Math.sin(t*2)*4);P(sx-1,-60+bob,3,3,gl);P(sx,-59+bob,1,1,'#fff');
  spike(x,cx-6,gy-65+bob,9,3,[R[1],g,gl]);spike(x,cx+6,gy-65+bob,9,3,[R[1],g,gl]);spike(x,cx,gy-65+bob,12,3,[R[1],g,gl]);P(-6,-65+bob,4,1,'#3f8a4a');
  spOutline(c);GLOW(x,[[cx,gy-36+bob,22,g,.4+.2*pu],[cx,gy-59+bob,12,g,.3],[cx-27,gy-60+bob,9,g,.3],[cx+27,gy-60+bob,9,g,.3]]);
  spark(x,cx,gy-36+bob,26,10,t,[g,gl,'#fff']);return{c,ax:cx,ay:gy}}

/* ===== polígono pixelado com 3 tons + dither ===== */
function poly(x,p,pal){const A=Array.isArray(pal),ys=p.map(q=>q[1]),y0=Math.floor(Math.min(...ys)),y1=Math.ceil(Math.max(...ys));
  for(let y=y0;y<=y1;y++){const xs=[];for(let i=0;i<p.length;i++){const[a,b]=p[i],[c,d]=p[(i+1)%p.length];if((b<=y+.5&&d>y+.5)||(d<=y+.5&&b>y+.5))xs.push(a+(y+.5-b)/(d-b)*(c-a))}
    xs.sort((u,v)=>u-v);for(let k=0;k+1<xs.length;k+=2){const s=Math.round(xs[k]),e=Math.max(s+1,Math.round(xs[k+1]));for(let i=s;i<e;i++){if(!A)x.fillStyle=pal;else{const u=(i-s+.5)/(e-s)+(bay(i,y)-.5)*.18;x.fillStyle=y<y0+2?pal[2]:u<.3?pal[2]:u>.72?pal[0]:pal[1]}x.fillRect(i,y,1,1)}}}}
const PX=(x,cx,gy)=>(a,b,w,h,cc)=>RR(x,cx+a,gy+b,w,h,cc);

function loboN(t){const[c,x]=spC(72,52),cx=34,gy=47,st=Math.sin(t*10),P=PX(x,cx,gy),W=['#161b2c','#2e3752','#4a5470','#7080a8','#aebfe0'];
  for(let i=0;i<10;i++)ball(x,cx-12-i*1.5,gy-19-i*.7+Math.sin(t*6+i*.5)*i*.3,3.2-i*.18,2.6-i*.1,W);
  [[-10,-st,.62],[7,st,.62],[-5,st,1],[11,-st,1]].forEach(([lx,s,k])=>{const l=Math.max(0,Math.round(s*3)),o=s>0?1:0;P(lx,-14,4,7,sh(W[2],k));P(lx,-14,1,7,sh(W[3],k));P(lx+o,-8-l,3,5,sh(W[1],k));P(lx+o-1,-4-l,6,4,sh(W[2],k));P(lx+o-1,-4-l,6,1,sh(W[4],k));P(lx+o+4,-1-l,1,1,'#fff')});
  ball(x,cx,gy-19,15,8,W);ball(x,cx+2,gy-14,10,3,[W[2],W[3],W[4]]);
  for(let i=0;i<7;i++)spike(x,cx-12+i*4,gy-24,5+(i&1)*2,3,[W[1],W[3],W[4]]);
  ball(x,cx+15,gy-22,7,6,W);poly(x,[[cx+19,gy-24],[cx+29,gy-20],[cx+29,gy-16],[cx+19,gy-14]],[W[1],W[2],W[3]]);
  P(28,-21,2,2,'#0a0c14');P(20,-17,1,2,'#fff');P(24,-17,1,2,'#fff');spike(x,cx+12,gy-27,7,4,[W[1],W[3],W[4]]);spike(x,cx+17,gy-27,7,4,[W[1],W[3],W[4]]);
  P(18,-24,4,2,'#ff3a3a');P(19,-24,1,1,'#fff');spOutline(c);GLOW(x,[[cx+19,gy-24,9,'#ff4a4a',.6]]);spark(x,cx+30,gy-17,8,4,t,['#cfeeff','#7fb8ff']);return{c,ax:cx,ay:gy}}

function aranhaN(t){const[c,x]=spC(72,52),cx=36,gy=46,P=PX(x,cx,gy),V=['#1c0a28','#4a1a5e','#7a2a8e','#b050c8','#e0a0f0'];
  for(let i=0;i<8;i++){const s=i<4?1:-1,j=i%4,w=Math.sin(t*12+i*1.3)*1.8,hx=cx+s*3,hy=gy-17,kx=cx+s*(11+j),ky=gy-27-(j-1.5)*3+w,fx=cx+s*(21+j*3),fy=gy-2+(j-1.5)*1.5;
    spLine(x,hx,hy,kx,ky,V[2],2);spLine(x,kx,ky,fx,fy,V[1],2);RR(x,kx-1,ky-1,3,3,V[3]);RR(x,fx,fy,1,1,V[4])}
  ball(x,cx-9,gy-16,11,8.5,V,V[3]);ball(x,cx+6,gy-16,6.5,5.5,V);const pu=Math.sin(t*3)>0;
  [[-12,-20,2,2],[-12,-17,2,3],[-11,-14,4,1]].forEach(([a,b,w,h])=>P(a,b,w,h,pu?'#ff7ae0':'#c83ab0'));
  [[7,-21],[10,-21],[8,-19],[11,-19]].forEach(([a,b])=>{P(a,b,2,2,'#ff3a3a');P(a,b,1,1,'#fff')});
  poly(x,[[cx+10,gy-14],[cx+13,gy-14],[cx+12,gy-9]],'#e8e0c8');poly(x,[[cx+5,gy-14],[cx+8,gy-14],[cx+7,gy-9]],'#e8e0c8');
  spOutline(c);GLOW(x,[[cx+9,gy-20,9,'#ff3a3a',.4],[cx-11,gy-17,8,'#ff7ae0',.3]]);return{c,ax:cx,ay:gy}}

function goblinN(t){const[c,x]=spC(60,62),cx=24,gy=58,sn=Math.sin(t*9),bob=Math.round(Math.abs(sn)*2),P=PX(x,cx,gy),G=['#1f4a22','#3d6a2e','#5fa04a','#8ee070','#c4ffa0'];
  spLine(x,cx+9,gy-4-bob,cx+9,gy-44-bob,'#5a3a1a',2);poly(x,[[cx+9,gy-54-bob],[cx+13,gy-46-bob],[cx+9,gy-44-bob],[cx+6,gy-46-bob]],['#6a7480','#c8d0d8','#fff']);P(6,-45-bob,7,1,'#8a5a2a');
  [0,1].forEach(i=>{const l=Math.max(0,Math.round(sn*(i?1:-1)*3)),k=i?1:.75;P(-5+i*4,-12,4,8,sh(G[1],k));P(-5+i*4,-12,1,8,sh(G[3],k));P(-6+i*4,-4-l,6,4,sh('#6a4a2a',k));P(-6+i*4,-4-l,6,1,'#9a7040')});
  P(-5,-12-bob,10,4,'#5a3a1a');poly(x,[[cx-6,gy-14-bob],[cx+6,gy-14-bob],[cx+5,gy-27-bob],[cx-5,gy-27-bob]],['#4a3018','#7a5a2a','#a07838']);P(-6,-14-bob,12,2,'#3a2410');P(-1,-14-bob,3,2,'#e0b85c');P(-3,-24-bob,1,1,'#e0b85c');P(2,-21-bob,1,1,'#e0b85c');
  P(5,-26-bob,3,8,G[2]);P(5,-26-bob,1,8,G[3]);P(7,-21-bob,3,3,G[2]);
  ball(x,cx,gy-34-bob,7,6.5,G);poly(x,[[cx+5,gy-36-bob],[cx+14,gy-41-bob],[cx+6,gy-31-bob]],[G[1],G[2],G[3]]);poly(x,[[cx-5,gy-36-bob],[cx-13,gy-40-bob],[cx-5,gy-31-bob]],[G[0],G[1],G[2]]);poly(x,[[cx+6,gy-34-bob],[cx+11,gy-31-bob],[cx+6,gy-29-bob]],[G[2],G[3],G[4]]);
  P(1,-36-bob,3,2,'#ffd34a');P(2,-36-bob,1,1,'#fff');P(-4,-36-bob,3,2,'#ffd34a');P(0,-38-bob,5,1,G[0]);P(-3,-38-bob,3,1,G[0]);P(-1,-30-bob,7,1,G[0]);P(2,-30-bob,1,2,'#fff');P(5,-30-bob,1,2,'#fff');
  spOutline(c);GLOW(x,[[cx+2,gy-35-bob,8,'#ffd34a',.4],[cx+9,gy-52-bob,8,'#cfe8ff',.25]]);return{c,ax:cx,ay:gy}}

function espN(t){const[c,x]=spC(56,72),cx=28,gy=66,z=Math.round(Math.sin(t*3)*2),pal=['#3a54a8','#6a8ce0','#a8c8ff','#dcecff','#fff'];
  for(let r=0;r<46;r++){const hw=r<10?Math.sqrt(r)*3.4+1:9+(r-10)*.22,wv=Math.sin(t*6+r*.35)*(r/46)*3;
    for(let i=-Math.ceil(hw);i<=Math.ceil(hw);i++){const d=Math.abs(i)/hw;if(d>1)continue;if(r>38&&r-38>(Math.sin(i*1.3+t*5)+1)*3.5)continue;if(r>26&&bay(i+30,r)<(r-26)/26*.7)continue;
      let k=d>.88?0:d>.65?1:d>.35?2:d>.12?3:4;if(i<0&&k<3)k++;x.fillStyle=pal[k];x.fillRect(Math.round(cx+wv+i),gy-52+r+z,1,1)}}
  const P=PX(x,cx,gy);P(-5,-45+z,4,5,'#06102a');P(2,-45+z,4,5,'#06102a');P(-4,-44+z,2,2,'#9fe8ff');P(3,-44+z,2,2,'#9fe8ff');P(-1,-40+z,2,2,'#06102a');P(-3,-36+z,6,3,'#06102a');[-2,0,2].forEach(a=>P(a,-36+z,1,1,'#dcecff'));
  for(let s=-1;s<=1;s+=2){let px=cx+s*8,py=gy-34+z;for(let i=0;i<10;i++){px+=s*1.1;py+=Math.sin(t*5+i*.6+s)*1.2+.5;RR(x,px,py,2,2,i>6?pal[4]:pal[2])}}
  spOutline(c);GLOW(x,[[cx,gy-36+z,22,'#8ab8ff',.5],[cx-3,gy-43+z,5,'#9fe8ff',.6],[cx+4,gy-43+z,5,'#9fe8ff',.6]]);spark(x,cx,gy-34,22,7,t,['#e0f0ff','#8ab8ff']);return{c,ax:cx,ay:gy}}

function cultN(t){const[c,x]=spC(60,76),cx=28,gy=70,sw=Math.sin(t*2.5),pu=.5+.5*Math.sin(t*4),P=PX(x,cx,gy),R=['#2a0806','#5a1a14','#a83a24','#d8603a','#ff9a5a'],sg=pu>.5?'#ffd8a0':'#ff9a3a';
  poly(x,[[cx-6,gy-32],[cx+6,gy-32],[cx+12,gy],[cx-12,gy]],[R[0],R[2],R[3]]);for(let i=0;i<4;i++)P(-9+i*5,-24+i%2,1,24-i%2,R[1]);
  for(let i=0;i<12;i++)if((i+((t*2)|0))%3)P(-12+i*2,-(i&1)-1,2,2+((i*7)&1),R[1]);P(-12,-4,24,1,'#e0b85c');P(-6,-15,12,2,'#e0b85c');P(0,-13,1,7,'#e0b85c');
  P(0,-28,1,8,sg);P(-3,-24,7,1,sg);P(-1,-27,3,1,sg);
  poly(x,[[cx-8,gy-30],[cx,gy-47+Math.round(sw)],[cx+8,gy-30],[cx+6,gy-24],[cx-6,gy-24]],[R[0],R[1],R[2]]);poly(x,[[cx-5,gy-32],[cx,gy-38],[cx+5,gy-32],[cx+4,gy-26],[cx-4,gy-26]],'#080206');
  P(-4,-33,2,2,'#ffb03a');P(2,-33,2,2,'#ffb03a');P(-3,-30,6,1,'#e6e2cc');P(-14,-30,4,14,R[1]);P(-14,-30,1,14,R[3]);P(-14,-16,4,3,'#c89878');
  poly(x,[[cx+8,gy-30],[cx+12,gy-30],[cx+17,gy-20],[cx+13,gy-17]],[R[0],R[2],R[3]]);P(14,-20,3,3,'#c89878');
  const oy=gy-27+Math.round(Math.sin(t*4)*1.5);ball(x,cx+17,oy,4,4,['#8a2a08','#e86a1a','#ffb03a','#fff0b0']);spOutline(c);flame(x,cx+17,oy-4,9,4,t,['#fff0b0','#ffb03a','#e8561c']);
  GLOW(x,[[cx-3,gy-32,6,'#ffb03a',.6],[cx+3,gy-32,6,'#ffb03a',.6],[cx+17,oy,14,'#ff7a3a',.6],[cx,gy-24,8,sg,.25]]);spark(x,cx+17,oy,13,6,t,['#ffd070','#ff8a3a']);return{c,ax:cx,ay:gy}}

function magoN(t){const[c,x]=spC(64,90),cx=30,gy=84,bob=Math.round(Math.sin(t*2)),P=PX(x,cx,gy),M=['#1a1038','#3a2a6a','#5a3aa0','#8a68d8'],tw=Math.round(Math.sin(t*2)*2);
  poly(x,[[cx-6,gy-28+bob],[cx+6,gy-28+bob],[cx+11,gy],[cx-11,gy]],[M[0],M[1],M[2]]);P(-11,-3,22,2,'#e0b85c');P(-1,-28+bob,2,26,'#e0b85c');P(-6,-20+bob,12,2,M[3]);
  for(let i=0;i<3;i++)if(((t*2+i)|0)%3<2)P(-7+i*6,-12+(i%2)*3,2,2,'#c47dff');
  const by=gy-26+Math.round(Math.sin(t*3)*2);RR(x,cx-22,by,10,8,'#5a2a2a');RR(x,cx-21,by+1,4,6,'#f0e8d0');RR(x,cx-16,by+1+(Math.sin(t*8)>.5?1:0),4,6,'#f0e8d0');RR(x,cx-22,by+7,10,1,'#e0b85c');
  P(-10,-27+bob,4,9,M[1]);P(-12,-19+bob,3,3,'#d8c8e8');P(8,-27+bob,4,9,M[1]);P(9,-19+bob,3,3,'#d8c8e8');
  spLine(x,cx+11,gy+1,cx+11,gy-54+bob,'#7a5a3a',2);ball(x,cx+11,gy-58+bob,4.5,4.5,['#5a2a9a','#a05ae0','#e0b0ff','#fff']);P(7,-64+bob,2,2,'#e0b85c');P(13,-64+bob,2,2,'#e0b85c');
  ball(x,cx,gy-34+bob,5.5,5.5,['#8a7898','#b8a8c8','#d8c8e8','#f2e8fa']);poly(x,[[cx-5,gy-32+bob],[cx+5,gy-32+bob],[cx+3,gy-22+bob],[cx,gy-19+bob],[cx-3,gy-22+bob]],['#9a9ab0','#d8d8e8','#fff']);P(-3,-37+bob,2,2,'#c47dff');P(1,-37+bob,2,2,'#c47dff');
  ball(x,cx,gy-40+bob,10,2.2,['#1a1038','#2a1a4a','#3a2a6a']);poly(x,[[cx-7,gy-40+bob],[cx+7,gy-40+bob],[cx+4,gy-53+bob],[cx+9+tw,gy-62+bob],[cx,gy-57+bob],[cx-4,gy-51+bob]],[M[0],M[1],M[2]]);P(-7,-43+bob,14,2,'#e0b85c');P(-1,-44+bob,3,4,'#fff0a8');
  spOutline(c);GLOW(x,[[cx+11,gy-58+bob,16,'#c47dff',.7],[cx-17,by+4,10,'#c47dff',.4],[cx-2,gy-36+bob,5,'#c47dff',.4],[cx+3,gy-36+bob,5,'#c47dff',.4]]);spark(x,cx+11,gy-58+bob,16,8,t,['#e0b0ff','#fff','#a05ae0']);return{c,ax:cx,ay:gy}}

function reiN(t){const[c,x]=spC(112,116),cx=56,gy=108,bob=Math.round(Math.sin(t*2)*2),sw=Math.sin(t*2.6)*3,P=PX(x,cx,gy),pu=.5+.5*Math.sin(t*3);
  for(let r=0;r<56;r++){const hw=Math.round(13+r*.28),o=Math.round(Math.sin(t*2.5+r*.12)*(r/56)*4+sw*(r/56)),y=gy-58+r+Math.round(bob*(1-r/56));
    for(let i=-hw;i<=hw;i++){const d=Math.abs(i)/hw;if(r>44&&bay(i+60,r)<(r-44)/12*(.4+d*.6))continue;x.fillStyle=d>.85?'#1c0e3a':d>.55?(i<0?'#4a2a98':'#3a2278'):d>.25?(i<0?'#6a48c8':'#5a3ab0'):'#7a5ad8';x.fillRect(cx+i+o,y,1,1)}}
  poly(x,[[cx-11,gy-52+bob],[cx+11,gy-52+bob],[cx+10,gy-24],[cx+16,gy-2],[cx-16,gy-2],[cx-10,gy-24]],['#2a1666','#5a34b0','#7a56d8']);P(-2,-50+bob,4,48,'#e8c060');P(-2,-50+bob,1,48,'#fff0a8');P(-16,-4,32,3,'#e8c060');P(-16,-4,32,1,'#fff0a8');for(let i=0;i<4;i++)P(-8+i*5,-30,2,2,'#e8c060');
  [-1,1].forEach(s=>{poly(x,[[cx+s*10,gy-56+bob],[cx+s*22,gy-54+bob],[cx+s*24,gy-62+bob],[cx+s*19,gy-47+bob],[cx+s*11,gy-46+bob]],['#4a2a98','#7a4ac8','#a888f0']);P(s*20-1,-58+bob,2,2,'#e8c060')});
  poly(x,[[cx-13,gy-48+bob],[cx-21,gy-36+bob],[cx-19,gy-22],[cx-13,gy-26]],['#2a1666','#4a2a98','#6a48c8']);ball(x,cx-18,gy-18,3.5,3.5,['#a03a90','#ff7ae0','#ffd6f6','#fff']);
  ball(x,cx,gy-62+bob,9,9.5,['#6a5a9a','#a898d8','#d8ccf8','#f4eeff']);P(-5,-66+bob,4,3,'#1a0c30');P(2,-66+bob,4,3,'#1a0c30');P(-4,-65+bob,2,2,'#9fe8ff');P(3,-65+bob,2,2,'#9fe8ff');P(-4,-66+bob,1,1,'#fff');P(3,-66+bob,1,1,'#fff');P(-3,-57+bob,6,1,'#3a2070');
  poly(x,[[cx-10,gy-69+bob],[cx-11,gy-81+bob],[cx-5,gy-74+bob],[cx,gy-85+bob],[cx+5,gy-74+bob],[cx+11,gy-81+bob],[cx+10,gy-69+bob]],['#a07818','#f0c040','#fff0a8']);P(-1,-76+bob,3,3,'#ff7ae0');P(-7,-72+bob,2,2,'#9fe8ff');P(5,-72+bob,2,2,'#9fe8ff');
  const sx=cx+22,sy=gy-34+bob,tx=sx+9,ty=sy-46;spLine(x,sx,sy,tx,ty,'#8a9ab8',4);spLine(x,sx+1,sy,tx+1,ty,'#eaf2ff',2);spLine(x,sx+1,sy-1,tx+1,ty+2,'#fff',1);poly(x,[[sx-6,sy+1],[sx+6,sy+1],[sx+6,sy+4],[sx-6,sy+4]],['#a07818','#f0c040','#fff0a8']);P(23,-31+bob,3,3,'#b48cff');
  spOutline(c);GLOW(x,[[cx,gy-50,60,'#9a6cff',.4+.1*pu],[cx-3,gy-64+bob,5,'#9fe8ff',.8],[cx+4,gy-64+bob,5,'#9fe8ff',.8],[cx-18,gy-18,11,'#ff7ae0',.7],[tx,ty,10,'#cfe0ff',.5]]);spark(x,cx,gy-50,40,12,t,['#e8d8ff','#9fe8ff','#ff7ae0']);return{c,ax:cx,ay:gy}}

function dragaoN(t){const[c,x]=spC(130,112),cx=62,gy=102,fl=Math.sin(t*3)*5,P=PX(x,cx,gy),D=['#4a0e0c','#8a1e1e','#c83a24','#f05a40','#ffa080'],ts=Math.sin(t*4)*3;
  [[0,1],[8,.7]].forEach(([o,k])=>{const R=[cx-4+o,gy-34],A=[cx-34+o,gy-70-fl],B=[cx-12+o,gy-74-fl*.8],C=[cx+8+o,gy-62-fl*.6];
    poly(x,[R,A,[(A[0]+B[0])/2-2,(A[1]+B[1])/2+9],B,[(B[0]+C[0])/2-2,(B[1]+C[1])/2+9],C,[cx+8+o,gy-36]].map(p=>[...p]),[sh(D[0],k),sh(D[1],k),sh(D[2],k)]);
    [A,B,C].forEach(q=>spLine(x,R[0],R[1],q[0],q[1],sh('#ffb070',k),1))});
  for(let i=0;i<10;i++){const u=i/9;ball(x,cx-20-u*34,gy-22+Math.sin(u*2)*4+ts*u,6-u*4,5-u*3.4,D)}poly(x,[[cx-54,gy-20+ts],[cx-62,gy-27+ts],[cx-56,gy-15+ts]],['#a07818','#f0c060','#fff0a8']);
  ball(x,cx,gy-24,24,13,D);ball(x,cx+3,gy-17,17,6,['#a06040','#e8b090','#ffd8b8']);for(let i=0;i<6;i++)P(-10+i*4,-21,1,8,'#a06040');
  for(let i=0;i<6;i++)spike(x,cx-14+i*6,gy-34+(i>2?1:0),7,4,['#c86a1a','#ffa040','#ffe0a0']);
  [[-12,1],[6,.8]].forEach(([lx,k])=>{poly(x,[[cx+lx,gy-16],[cx+lx+8,gy-16],[cx+lx+8,gy-3],[cx+lx+14,gy-1],[cx+lx-2,gy-1]],[sh(D[0],k),sh(D[1],k),sh(D[2],k)]);[0,3,6].forEach(q=>P(lx+q+(lx>0?2:0),-1,2,2,'#f2e6c8'))});
  poly(x,[[cx+14,gy-30],[cx+22,gy-48],[cx+32,gy-60],[cx+41,gy-56],[cx+32,gy-40],[cx+30,gy-22]],[D[1],D[2],D[3]]);for(let i=0;i<4;i++)P(22+i*2,-46+i*3,1,3,D[1]);
  poly(x,[[cx+32,gy-62],[cx+54,gy-56],[cx+54,gy-49],[cx+33,gy-48]],[D[1],D[3],D[4]]);poly(x,[[cx+34,gy-48],[cx+54,gy-49],[cx+49,gy-42],[cx+34,gy-44]],[D[0],D[1],D[2]]);
  [38,42,46,50].forEach(q=>poly(x,[[cx+q,gy-49],[cx+q+2,gy-49],[cx+q+1,gy-45]],'#fff'));P(52,-56,2,2,'#2a0606');
  poly(x,[[cx+28,gy-62],[cx+23,gy-77],[cx+35,gy-62]],['#a89870','#f2e6c8','#fff']);poly(x,[[cx+36,gy-62],[cx+38,gy-75],[cx+42,gy-60]],['#a89870','#f2e6c8','#fff']);
  ball(x,cx+37,gy-56,3.5,3,['#c08a10','#ffe060','#fff6b0']);P(37,-57,1,3,'#200606');
  spOutline(c);GLOW(x,[[cx+4,gy-26,46,'#ff6a2a',.35],[cx+37,gy-56,8,'#ffcc40',.8],[cx+54,gy-50,9,'#ffb03a',.4+.2*Math.sin(t*5)]]);spark(x,cx+56,gy-52,10,6,t,['#ffd070','#ff8a3a','#888']);return{c,ax:cx,ay:gy}}

function geloN(t){const[c,x]=spC(100,116),cx=50,gy=110,bob=Math.round(Math.sin(t*1.8)*2),P=PX(x,cx,gy),pu=.5+.5*Math.sin(t*3),I=['#4a7aa8','#9ad0f0','#cfeeff','#f4fcff'];
  poly(x,[[cx-16,gy-62+bob],[cx-26,gy-8],[cx-14,gy+2],[cx+14,gy+2],[cx+26,gy-8],[cx+16,gy-62+bob]],['#0f2a46','#1a4a72','#2a6aa0']);for(let i=0;i<7;i++)spike(x,cx-22+i*7,gy+2+(i&1)*2,5,4,['#1a4a72','#7fd0f0','#dff8ff']);
  [-1,1].forEach(s=>{P(s*8-4,-14,8,14,'#1a4a72');P(s*8-4,-14,1,14,'#4a9ac8');P(s*8-5,-4,10,5,'#9ad0f0');P(s*8-5,-4,10,1,'#f4fcff')});
  poly(x,[[cx-14,gy-62+bob],[cx+14,gy-62+bob],[cx+12,gy-32],[cx,gy-24],[cx-12,gy-32]],['#4a9ac8','#b8ecff','#eaffff']);P(0,-58+bob,1,30,'#2a7aa8');P(-9,-46,18,1,'#2a7aa8');P(-11,-38,22,1,'#2a7aa8');ball(x,cx,gy-46,3.5,3.5,['#2a8ac8','#7fe0ff','#fff']);
  poly(x,[[cx-14,gy-32],[cx-18,gy-12],[cx-8,gy-14],[cx-6,gy-32]],['#3a7aa8','#7fd0f0','#cfeeff']);poly(x,[[cx+14,gy-32],[cx+18,gy-12],[cx+8,gy-14],[cx+6,gy-32]],['#3a7aa8','#7fd0f0','#cfeeff']);
  [-1,1].forEach(s=>{spike(x,cx+s*23,gy-58+bob,17,7,['#4a9ac8','#dff8ff','#fff']);ball(x,cx+s*17,gy-60+bob,7,4.5,I,'#fff')});
  ball(x,cx,gy-66+bob,9.5,10,I);poly(x,[[cx-7,gy-68+bob],[cx+7,gy-68+bob],[cx+6,gy-62+bob],[cx,gy-58+bob],[cx-6,gy-62+bob]],'#0f2a46');P(-5,-66+bob,3,2,'#9ff0ff');P(2,-66+bob,3,2,'#9ff0ff');
  for(let i=0;i<5;i++)spike(x,cx-8+i*4,gy-73+bob,i%2?12:18,4,['#9ad0f0','#f2fcff','#fff']);
  spLine(x,cx+27,gy-2,cx+27,gy-64+bob,'#5a9ad0',2);poly(x,[[cx+28,gy-64+bob],[cx+38,gy-72+bob],[cx+40,gy-60+bob],[cx+32,gy-55+bob],[cx+28,gy-55+bob]],['#7fd0f0','#e6fbff','#fff']);poly(x,[[cx+26,gy-58+bob],[cx+18,gy-62+bob],[cx+18,gy-52+bob],[cx+26,gy-50+bob]],['#5aa0d0','#a6e8ff','#eaffff']);P(24,-32,5,4,'#9ad0f0');
  spOutline(c);for(let i=0;i<10;i++){const a=t*.6+i/10*TAU;RR(x,cx+Math.cos(a)*42,gy-40+Math.sin(a)*12,2,2,'#f2fcff')}
  GLOW(x,[[cx,gy-40,50,'#7fe0ff',.35],[cx,gy-46,7,'#9ff0ff',.4+.4*pu],[cx-4,gy-65+bob,5,'#9ff0ff',.9],[cx+4,gy-65+bob,5,'#9ff0ff',.9],[cx+35,gy-64+bob,9,'#cfeeff',.4]]);spark(x,cx,gy-45,36,10,t,['#fff','#9ff0ff','#cfeeff']);return{c,ax:cx,ay:gy}}

function devN(t){const[c,x]=spC(128,120),cx=64,bob=Math.round(Math.sin(t*1.6)*3),cy=60-bob,pu=.5+.5*Math.sin(t*3),T=['#2a0a40','#7a2aa8','#9a40d0','#c870e8'];
  for(let i=0;i<6;i++){const a=i/6*TAU+t*.45,ex=cx+Math.cos(a)*(40+Math.sin(t*3+i)*4),ey=cy+Math.sin(a)*34,mx=cx+Math.cos(a+.7)*30,my=cy+Math.sin(a+.7)*27,sx=cx+Math.cos(a)*18,sy=cy+Math.sin(a)*14;
    for(let k=0;k<=16;k++){const u=k/16,px=(1-u)*(1-u)*sx+2*(1-u)*u*mx+u*u*ex,py=(1-u)*(1-u)*sy+2*(1-u)*u*my+u*u*ey,r=5.2-u*3.6;ball(x,px,py,r,r,[T[0],T[1],i%2?T[2]:T[1],T[3]]);if(k%3===1&&k<14)RR(x,px+Math.cos(a+1.57)*r*.4,py+Math.sin(a+1.57)*r*.4,1,1,'#f0c8ff')}}
  ball(x,cx,cy,24,24,['#3a0e56','#6a1e96','#8a34b8','#c870e8','#f0b8ff'],'#a050d0');
  [[-14,-16,4],[14,-14,4],[-16,12,3.4],[15,12,3.4],[0,-23,3.6]].forEach(([a,b,r],i)=>{ball(x,cx+a,cy+b,r,r,['#c8b8d8','#f0e8f8','#fff']);RR(x,cx+a-1+Math.round(Math.sin(t*2+i)),cy+b-1,2,3,'#8a1aa8');RR(x,cx+a,cy+b,1,1,'#120018')});
  const ey=cy+Math.round(Math.sin(t*2)),ix=Math.round(Math.sin(t*1.3)*2);ball(x,cx,ey,11.5,11.5,['#c8b0d8','#e8d8f0','#fff6ff','#fff']);ball(x,cx+ix,ey,6.8,6.8,['#5a0a80','#b028e0','#e060ff','#ffb0ff']);RR(x,cx+ix-1,ey-4,3,8,'#0a0010');RR(x,cx+ix-3,ey-4,1,1,'#fff');
  for(let k=0;k<6;k++){RR(x,cx-9+k*3,ey-12+Math.abs(k-2.5)|0,2,1,'#7a1a98')}
  spOutline(c);GLOW(x,[[cx,cy,60,'#c060ff',.4+.1*pu],[cx+ix,ey,9,'#ff9af0',.7]]);spark(x,cx,cy,46,12,t,['#f0c8ff','#ff9af0','#c060ff']);return{c,ax:cx,ay:cy+36}}

/* detalhes próprios de cada humano: só pinta sobre pixels já existentes (silhueta intacta) */


const NSPR={skel:skelN,wisp:wispN,slime:slimeN,golem:golemN,lobo:loboN,aranha:aranhaN,goblin:goblinN,espectro:espN,cultista:cultN,mago:magoN,rei:reiN,dragao:dragaoN,gelo:geloN,devorador:devN};
const NBAR={lobo:40,aranha:38,goblin:62,espectro:50,cultista:52,mago:76};/* altura da barra de vida dos inimigos comuns */
let NCNT=0;
function nGet(key,make,fl,flip){
  if(!SPR.cache.has(key)&&++NCNT>480){let n=0;for(const k of SPR.cache.keys()){if(k.charCodeAt(0)===78&&k.charCodeAt(1)===124){SPR.cache.delete(k);if(++n>=300)break}}NCNT-=n}
  return sprGet(key,make,fl,flip)}
function nSprite(e,t,fl,flip){
  const fn=NSPR[e.type],wind=(e.state==='wind'||(e.boss&&e.pat&&e.pst<1))?1:0,
    ph=Math.floor((((e.ph||0)%TAU)+TAU)%TAU/TAU*4)*.31,q=Math.floor((t+ph)*12);
  return nGet(`N|${e.type}|${q}|${wind}`,()=>{const s=fn(q/12);
    if(wind){const x=s.c.getContext('2d');x.globalCompositeOperation='source-atop';x.fillStyle='rgba(255,60,40,.34)';x.fillRect(0,0,s.c.width,s.c.height);x.globalCompositeOperation='source-over'}
    return s},fl,e.type==='wisp'?false:flip)}

/* ---- cristais ressonantes: ativação com o item certo ---- */
function tryPuzzle(pr){
  const pz=Object.values(PZ).find(z=>z.pid===pr.key);if(!pz)return;G.flags.pz=G.flags.pz||{};
  if(G.flags.pz[pz.pid])return;
  if(invCount(pz.item)<1){toast(`O cristal está adormecido. Requer: ${ITEMS[pz.item].n} (dropado por ${ENEMIES[pz.mob].n}).`,'warn');Snd.p('error');return}
  invRemove(pz.item,1);G.flags.pz[pz.pid]=1;Snd.p('open');
  burst(pr.x+.5,pr.y+.5,50,pr.light,{sp:5,up:4,glow:1,size:3});ring(pr.x+.5,pr.y+.5,pr.light,3);shake(6);
  dropItem(pr.x+.5,pr.y+1.1,pz.reward,1);dropGold(pr.x+.5,pr.y+1.1,rint(120,200));
  questEvent('puzzle',pz.pid);toast('Cristal ressonante ativado! Algo caiu do cristal.','quest');refreshHud();autosave(true);
}

/* ============ DADOS ============ */
const HERO_NAME='Elian';/* nome do herói */
const EVO_NAME=['Sem evolução','Despertado','Ascendido','Transcendente'];
const RARITY=[{n:'Comum',c:'#c8d6da'},{n:'Incomum',c:'#5cf08a'},{n:'Raro',c:'#4fb4ff'},{n:'Épico',c:'#c47dff'},{n:'Lendário',c:'#ffb84a'}];
const ITEMS={
  pot_hp:{n:'Poção de Vida',t:'use',ic:'♥',c:'#ff5d6c',r:0,heal:70,v:24,d:'Restaura 70 de vida.'},
  pot_hp2:{n:'Elixir Vital',t:'use',ic:'♥',c:'#ff8aa0',r:1,heal:180,v:70,d:'Restaura 180 de vida.'},
  pot_et:{n:'Poção de Éter',t:'use',ic:'◆',c:'#4fd8ff',r:0,eth:60,v:24,d:'Restaura 60 de Éter.'},
  pot_et2:{n:'Essência Etérea',t:'use',ic:'◆',c:'#9ff0ff',r:1,eth:150,v:70,d:'Restaura 150 de Éter.'},
  frag:{n:'Fragmento de Éter',t:'quest',ic:'✦',c:'#7ff6ff',r:2,v:0,d:'Um fragmento pulsante de energia pura. Item de missão.'},
  sigil:{n:'Sigilo do Guardião',t:'quest',ic:'❂',c:'#ffd479',r:3,v:0,d:'Selo antigo que abre o Santuário. Item de missão.'},
  crystal:{n:'Cristal Bruto',t:'mat',ic:'◇',c:'#6fe4ff',r:0,v:14,d:'Cristal sem forma. Vale algumas moedas.'},
  essence:{n:'Essência Espectral',t:'mat',ic:'❋',c:'#b8a8ff',r:1,v:26,d:'Resíduo de fogos-fátuos.'},
  bone:{n:'Osso Rúnico',t:'mat',ic:'☠',c:'#d8e0dc',r:0,v:12,d:'Osso gravado com runas apagadas.'},
  core:{n:'Núcleo de Golem',t:'mat',ic:'⬢',c:'#7fa8ff',r:2,v:60,d:'Coração ressonante de um golem.'},
  wpn_rust:{n:'Espada Enferrujada',t:'weapon',ic:'⚔',c:'#b9c2c4',r:0,atk:6,v:12,d:'Uma lâmina gasta, mas leal.'},
  wpn_steel:{n:'Lâmina de Aço Antigo',t:'weapon',ic:'⚔',c:'#9fd0e0',r:1,atk:12,crit:2,v:90,d:'Forjada nas oficinas de Aetheria.'},
  wpn_crys:{n:'Lâmina de Cristal',t:'weapon',ic:'⚔',c:'#5fe3ff',r:2,atk:20,crit:5,v:260,d:'Corta o ar deixando um rastro azul.'},
  wpn_ether:{n:'Lâmina do Éter',t:'weapon',ic:'⚔',c:'#c47dff',r:3,atk:30,crit:8,eth:15,v:600,d:'Vibra com o próprio Éter.'},
  wpn_guard:{n:'Espada do Guardião',t:'weapon',ic:'⚔',c:'#ffb84a',r:4,atk:44,crit:12,eth:25,v:1500,d:'A arma do último Guardião.'},
  arm_cloth:{n:'Túnica de Viajante',t:'armor',ic:'⛊',c:'#b9c2c4',r:0,def:2,v:10,d:'Tecido simples e resistente.'},
  arm_leath:{n:'Couro Reforçado',t:'armor',ic:'⛊',c:'#9fd0a0',r:1,def:6,hp:12,v:100,d:'Couro curtido com resina.'},
  arm_rune:{n:'Manto Rúnico',t:'armor',ic:'⛊',c:'#5fb8ff',r:2,def:10,eth:20,v:280,d:'Runas protetoras tecidas na barra.'},
  arm_ether:{n:'Armadura Etérea',t:'armor',ic:'⛊',c:'#c47dff',r:3,def:17,hp:45,eth:20,v:650,d:'Placas que flutuam ao redor do corpo.'},
  amu_cop:{n:'Amuleto de Cobre',t:'amulet',ic:'◉',c:'#d9a066',r:1,hp:25,v:80,d:'Pequeno talismã de proteção.'},
  amu_res:{n:'Amuleto Ressonante',t:'amulet',ic:'◉',c:'#5fe3ff',r:2,eth:35,spd:4,v:240,d:'Ressoa com o Éter ao redor.'},
  amu_heart:{n:'Coração de Cristal',t:'amulet',ic:'◉',c:'#ff7b9c',r:3,hp:70,def:4,crit:5,v:520,d:'Pulsa como um coração vivo.'},
  rel1:{n:'Pedra de Ressonância',t:'mat',ic:'◈',c:'#9fd8ff',r:1,v:40,d:'Vibra perto de um cristal adormecido. Serve para ativar cristais ressonantes.'},
  rel2:{n:'Lágrima de Magma',t:'mat',ic:'◈',c:'#ff8a4a',r:2,v:90,d:'Pedra ainda quente. Serve para ativar cristais ressonantes.'},
  rel3:{n:'Núcleo Glacial',t:'mat',ic:'◈',c:'#9fefff',r:3,v:160,d:'Gelo que nunca derrete. Serve para ativar cristais ressonantes.'},
  rel4:{n:'Essência Abissal',t:'mat',ic:'◈',c:'#c060ff',r:4,v:300,d:'Trevas condensadas. Serve para ativar cristais ressonantes.'},
  wpn_antiga:{n:'Lâmina do Rei Antigo',t:'weapon',ic:'⚔',c:'#b48cff',r:3,atk:30,crit:8,eth:12,v:520,d:'Forjada para um rei que não existe mais.'},
  arm_magma:{n:'Couraça de Magma',t:'armor',ic:'⛊',c:'#ff8a4a',r:3,def:17,hp:40,v:540,d:'Placas que ainda guardam o calor do vulcão.'},
  amu_gelo:{n:'Amuleto Glacial',t:'amulet',ic:'◉',c:'#9fefff',r:3,eth:40,spd:4,crit:4,v:560,d:'Gelo eterno que protege a mente.'},
  wpn_abismo:{n:'Foice do Abismo',t:'weapon',ic:'⚔',c:'#c060ff',r:4,atk:44,crit:12,eth:30,v:1400,d:'Corta a própria escuridão.'}
};
const SLOT_NAMES={weapon:'Arma',armor:'Armadura',amulet:'Amuleto'};
const STAT_LABEL={atk:'Ataque',def:'Defesa',hp:'Vida',eth:'Éter',crit:'Crítico %',spd:'Velocidade %'};

const ENEMIES={
  slime:{n:'Slime Cristalino',hp:34,atk:7,spd:2.0,r:.36,xp:9,gold:[1,5],aggro:7,col:'#4fe3d8',tier:1},
  wisp:{n:'Fogo-Fátuo',hp:24,atk:8,spd:2.5,r:.3,xp:11,gold:[2,6],aggro:8,col:'#b8a8ff',tier:1},
  skel:{n:'Sentinela Esquelética',hp:70,atk:12,spd:2.7,r:.38,xp:20,gold:[4,12],aggro:7.5,col:'#cfe0dc',tier:2},
  golem:{n:'Golem Ressonante',hp:230,atk:22,spd:1.4,r:.62,xp:58,gold:[15,32],aggro:8,col:'#6f8fff',tier:3},
  knight:{n:'Cavaleiro Corrompido',hp:150,atk:18,spd:2.5,r:.4,xp:60,gold:[10,28],aggro:8,col:'#ff7a7a',tier:3},
  boss:{n:'Guardião do Éter',hp:2800,atk:34,spd:2.3,r:.95,xp:900,gold:[300,300],aggro:20,col:'#5fe3ff',tier:5},
  escarlate:{n:'Cavaleiro Escarlate',hp:2600,atk:42,spd:2.8,r:.95,xp:1400,gold:[450,450],aggro:20,col:'#ff5d6c',tier:6},
  arquiteto:{n:'Arquiteto das Sombras',hp:1800,atk:38,spd:2.2,r:1,xp:2600,gold:[800,800],aggro:22,col:'#b07fff',tier:6},
  lobo:{n:'Lobo Sombrio',hp:64,atk:13,spd:3.3,r:.4,xp:16,gold:[3,9],aggro:9,col:'#8ea0c8',tier:2,ai:'knight'},
  aranha:{n:'Aranha Gigante',hp:96,atk:17,spd:2.3,r:.5,xp:24,gold:[5,13],aggro:8,col:'#b04ad0',tier:2,ai:'skel'},
  goblin:{n:'Goblin Saqueador',hp:72,atk:14,spd:2.6,r:.36,xp:18,gold:[4,11],aggro:8,col:'#7fd46a',tier:2,ai:'skel'},
  espectro:{n:'Espectro',hp:58,atk:15,spd:2.4,r:.34,xp:20,gold:[4,11],aggro:8,col:'#a8c8ff',tier:2,ai:'wisp'},
  cultista:{n:'Cultista Rubro',hp:88,atk:17,spd:2.2,r:.36,xp:26,gold:[6,14],aggro:9,col:'#ff6a4a',tier:3,ai:'wisp'},
  mago:{n:'Mago Sombrio',hp:118,atk:22,spd:2.0,r:.36,xp:34,gold:[8,18],aggro:10,col:'#c47dff',tier:3,ai:'wisp'},
  rei:{n:'Rei Espectral',hp:3400,atk:38,spd:2.2,r:1,xp:3200,gold:[1000,1000],aggro:22,col:'#b48cff',tier:7},
  dragao:{n:'Dragão Rubro',hp:4100,atk:46,spd:2.6,r:1.1,xp:4200,gold:[1400,1400],aggro:22,col:'#ff5a3a',tier:8},
  gelo:{n:'Senhor do Gelo',hp:4700,atk:50,spd:2.2,r:1,xp:5200,gold:[1800,1800],aggro:22,col:'#7fe0ff',tier:8},
  devorador:{n:'Devorador Etéreo',hp:5400,atk:54,spd:1.8,r:1.2,xp:6400,gold:[2300,2300],aggro:22,col:'#c060ff',tier:9}
};
/* chance de drop do item de ativação cai a cada fase; itens de recompensa ficam melhores */
const PZ={
  antiga:{pid:'pz1',item:'rel1',mob:'espectro',ch:.30,reward:'wpn_antiga',color:'#b48cff',map:'antiga'},
  vulcao:{pid:'pz2',item:'rel2',mob:'cultista',ch:.18,reward:'arm_magma',color:'#ff8a4a',map:'vulcao'},
  gelo:{pid:'pz3',item:'rel3',mob:'mago',ch:.11,reward:'amu_gelo',color:'#9fefff',map:'gelo'},
  abismo:{pid:'pz4',item:'rel4',mob:'aranha',ch:.06,reward:'wpn_abismo',color:'#c060ff',map:'abismo'}
};
const TIER={hub:1,forest:2,cave:3,sanctum:4,bosque:4,torre:5,antiga:4,vulcao:5,gelo:6,abismo:7};
/* padrões de ataque de cada novo boss, por fase de vida */
const BP={
  rei:[['ring','warp','sweep'],['ring','warp','summon','lance'],['spiral','warp','summon','sweep']],
  dragao:[['lance','charge','slam'],['meteor','lance','charge','slam'],['meteor','spiral','meteor','charge']],
  gelo:[['frost','slam','ring'],['frost','rain','cleave','ring'],['frost','spiral','rain','cleave']],
  devorador:[['tentacle','sweep','ring'],['tentacle','summon','rain','ring'],['tentacle','spiral','summon','cleave']]
};
/* pistas de NPCs que só conversam e explicam os quebra-cabeças */
const CLUES={
  eco_antiga:{n:'Eco do Andarilho',col:'#b48cff',lines:['O Rei Espectral não foi destruído... apenas esquecido.','Os espectros carregam pedaços da sua coroa. Quem cai do céu às vezes deixa cair a pedra que você procura.','Um cristal responde à Pedra de Ressonância. Ele pulsa perto das ruínas, para quem tiver paciência.']},
  guia_magma:{n:'Guia Brasa',col:'#ff8a4a',lines:['Os cultistas acreditam que a montanha desperta quando o fogo sobe.','A Lágrima de Magma só cai dos cultistas mais fanáticos. Ela é rara, e fica mais rara a cada passo que você dá na montanha.','Quando tiver a lágrima, ative o cristal. Ele fica aceso, esperando.']},
  eremita_gelo:{n:'Eremita Gélido',col:'#9fefff',lines:['O frio desta planície não é natural. Os magos o trouxeram.','O Núcleo Glacial só se solta dos magos, e com chances mínimas. Paciência é a única arma aqui.','Quem ativar o cristal gelado recebe um amuleto que nem o inverno consegue apagar.']},
  voz_abismo:{n:'Voz do Abismo',col:'#c060ff',lines:['Eu ouço você... mais um que quer descer.','Aranhas são as guardiãs das últimas essências. A chance de cair uma Essência Abissal é a menor de todas, por isso ela vale tanto.','Ative o último cristal com a essência. Depois, enfrente o que devora a luz.']}
};

const SPELLS={
  s1:{n:'Rajada de Éter',ic:'✧',cost:10,cd:.55,lvl:1,col:'#5fe3ff',d:'Dispara um projétil de Éter na direção do alvo.'},
  s2:{n:'Nova Arcana',ic:'❂',cost:28,cd:4.5,lvl:2,col:'#c47dff',d:'Explosão de energia ao redor. Empurra inimigos.'},
  s3:{n:'Égide de Éter',ic:'⬡',cost:22,cd:11,lvl:3,col:'#ffe08a',d:'Escudo que absorve dano por 6 segundos.'},
  s4:{n:'Corrente de Raios',ic:'ϟ',cost:34,cd:6.5,lvl:5,col:'#9fd4ff',d:'Raio que salta entre até 5 inimigos.'}
};

const QUESTS={
  q1:{n:'Chamado das Ruínas',giver:'lyra',turn:'lyra',pre:null,
    desc:'Larah sente o Éter vacilar ao norte. Viaje até a Floresta Cristalina pelo portal de pedra.',
    obj:[{k:'visit',map:'forest',n:1,txt:'Chegar à Floresta Cristalina'}],
    rew:{xp:70,gold:40,items:[['pot_hp',2]]}},
  q2:{n:'Fragmentos Perdidos',giver:'lyra',turn:'lyra',pre:'q1',
    desc:'Cristais de ressonância na floresta guardam fragmentos de Éter. Colete 5 deles (interaja com os cristais brilhantes).',
    obj:[{k:'item',id:'frag',n:5,txt:'Coletar Fragmentos de Éter'}],consume:[['frag',5]],
    rew:{xp:160,gold:90,items:[['wpn_steel',1],['pot_et',2]]}},
  q3:{n:'Praga Cristalina',giver:'torin',turn:'torin',pre:'q2',
    desc:'Criaturas corrompidas bloqueiam as rotas de comércio. Torin quer a floresta limpa.',
    obj:[{k:'kill',types:['slime','wisp'],n:10,txt:'Derrotar criaturas da floresta'}],
    rew:{xp:240,gold:150,items:[['amu_cop',1],['pot_hp',3]]}},
  q4:{n:'Ecos nas Cavernas',giver:'lyra',turn:'lyra',pre:'q3',
    desc:'Sentinelas e golems vigiam as Cavernas Ressoantes. Traga o Sigilo do Guardião que um dos golems carrega.',
    obj:[{k:'kill',types:['skel'],n:6,txt:'Destruir Sentinelas Esqueléticas'},{k:'kill',types:['golem'],n:2,txt:'Derrotar Golems Ressonantes'},{k:'item',id:'sigil',n:1,txt:'Obter o Sigilo do Guardião'}],consume:[['sigil',1]],
    rew:{xp:520,gold:280,items:[['arm_rune',1],['pot_hp2',2]]}},
  q5:{n:'O Guardião do Éter',giver:'lyra',turn:'lyra',pre:'q4',
    desc:'O Santuário está aberto. Enfrente o Guardião corrompido e restaure o fluxo do Éter.',
    obj:[{k:'boss',bt:'boss',n:1,txt:'Derrotar o Guardião do Éter'}],
    rew:{xp:1200,gold:600,items:[['wpn_guard',1]]}},
  q6:{n:'A Lâmina Escarlate',giver:'bram',turn:'bram',pre:'q5',
    desc:'Cavaleiros corrompidos patrulham o Bosque Sombrio, ao sul. Derrote oito deles e enfrente o Cavaleiro Escarlate.',
    obj:[{k:'kill',types:['knight'],n:8,txt:'Derrotar Cavaleiros Corrompidos'},{k:'boss',bt:'escarlate',n:1,txt:'Derrotar o Cavaleiro Escarlate'}],
    rew:{xp:1400,gold:520,items:[['wpn_ether',1],['pot_hp2',3]]}},
  q7:{n:'Ecos da Torre',giver:'vael',turn:'vael',pre:'q6',
    desc:'Uma torre de sombras surgiu no sudeste. Vael acredita que o Arquiteto das Sombras a ergueu com Éter roubado. Derrote-o.',
    obj:[{k:'boss',bt:'arquiteto',n:1,txt:'Derrotar o Arquiteto das Sombras'}],
    rew:{xp:2600,gold:1000,items:[['amu_heart',1]]}},
  q8:{n:'Caçadores de Espectros',giver:'vael',turn:'vael',pre:'q4',
    desc:'Espectros e slimes se multiplicam na floresta. Vael pede que você os reduza a cinzas.',
    obj:[{k:'kill',types:['wisp','slime'],n:15,txt:'Derrotar espectros e slimes'}],
    rew:{xp:320,gold:220,items:[['pot_et2',2]]}},
  q9:{n:'O Rei sem Coroa',giver:'oren',turn:'oren',pre:'q8',
    desc:'Espectros da Floresta Antiga obedecem a um rei esquecido. Ative o cristal da floresta com a Pedra de Ressonância e derrote o Rei Espectral.',
    obj:[{k:'visit',map:'antiga',n:1,txt:'Chegar à Floresta Antiga'},{k:'kill',types:['espectro','lobo'],n:8,txt:'Derrotar espectros e lobos'},{k:'puzzle',pid:'pz1',map:'antiga',n:1,txt:'Ativar o Cristal Ressonante'},{k:'boss',bt:'rei',n:1,txt:'Derrotar o Rei Espectral'}],
    rew:{xp:2400,gold:900,items:[['wpn_antiga',1],['pot_hp2',3]]}},
  q10:{n:'Chama sob as Montanhas',giver:'thea',turn:'thea',pre:'q9',
    desc:'Cultistas acenderam um ritual sob a Montanha Vulcânica. Ative o cristal com a Lágrima de Magma e enfrente o Dragão Rubro.',
    obj:[{k:'visit',map:'vulcao',n:1,txt:'Chegar à Montanha Vulcânica'},{k:'kill',types:['cultista'],n:8,txt:'Derrotar cultistas rubros'},{k:'puzzle',pid:'pz2',map:'vulcao',n:1,txt:'Ativar o Cristal Ressonante'},{k:'boss',bt:'dragao',n:1,txt:'Derrotar o Dragão Rubro'}],
    rew:{xp:3600,gold:1400,items:[['arm_magma',1],['pot_hp2',4]]}},
  q11:{n:'O Frio Eterno',giver:'oren',turn:'oren',pre:'q10',
    desc:'Magos sombrios drenam o calor da Planície Congelada. Ative o cristal com o Núcleo Glacial e derrote o Senhor do Gelo.',
    obj:[{k:'visit',map:'gelo',n:1,txt:'Chegar à Planície Congelada'},{k:'kill',types:['mago','espectro'],n:8,txt:'Derrotar magos e espectros'},{k:'puzzle',pid:'pz3',map:'gelo',n:1,txt:'Ativar o Cristal Ressonante'},{k:'boss',bt:'gelo',n:1,txt:'Derrotar o Senhor do Gelo'}],
    rew:{xp:5200,gold:2000,items:[['amu_gelo',1],['pot_et2',4]]}},
  q12:{n:'O Devorador do Abismo',giver:'idris',turn:'idris',pre:'q11',
    desc:'Algo devora a luz do Abismo Etéreo. Ative o último cristal com a Essência Abissal e enfrente o Devorador.',
    obj:[{k:'visit',map:'abismo',n:1,txt:'Chegar ao Abismo Etéreo'},{k:'kill',types:['aranha','goblin'],n:12,txt:'Derrotar aranhas e goblins'},{k:'puzzle',pid:'pz4',map:'abismo',n:1,txt:'Ativar o Cristal Ressonante'},{k:'boss',bt:'devorador',n:1,txt:'Derrotar o Devorador Etéreo'}],
    rew:{xp:7000,gold:2600,items:[['wpn_abismo',1],['pot_hp2',5]]}}
};
const QUEST_ORDER=['q1','q2','q3','q4','q5','q6','q7','q8','q9','q10','q11','q12'];
const NPCN={lyra:'Larah',torin:'Torin',bram:'Bram',vael:'Vael',oren:'Oren',thea:'Thea',idris:'Idris'};

const MAPS={
  hub:{id:'hub',name:'Vila de Aetheria',sub:'O Despertar',w:46,h:46,seed:101,theme:'ruins',mood:'hub',spawn:[23,33],
    portals:[{x:23,y:5,to:'forest',lab:'Floresta Cristalina',req:null},{x:40,y:23,to:'cave',lab:'Cavernas Ressoantes',req:'q2'},{x:6,y:23,to:'sanctum',lab:'Santuário do Guardião',req:'q4'},{x:23,y:42,to:'bosque',lab:'Bosque Sombrio',req:'q5'},{x:40,y:40,to:'torre',lab:'Torre das Sombras',req:'q6'},{x:6,y:6,to:'antiga',lab:'Floresta Antiga',req:'q8'},{x:40,y:6,to:'vulcao',lab:'Montanha Vulcânica',req:'q9'},{x:6,y:40,to:'gelo',lab:'Planície Congelada',req:'q10'},{x:14,y:42,to:'abismo',lab:'Abismo Etéreo',req:'q11'}]},
  forest:{id:'forest',name:'Floresta Cristalina',sub:'Nível 1–4',w:56,h:56,seed:202,theme:'forest',mood:'forest',spawn:[28,50],
    portals:[{x:28,y:53,to:'hub',back:true,lab:'Vila de Aetheria'}]},
  cave:{id:'cave',name:'Cavernas Ressoantes',sub:'Nível 4–8',w:52,h:52,seed:303,theme:'cave',mood:'cave',spawn:[8,26],
    portals:[{x:5,y:26,to:'hub',back:true,lab:'Vila de Aetheria'}]},
  sanctum:{id:'sanctum',name:'Santuário do Guardião',sub:'Nível 8+',w:32,h:32,seed:404,theme:'sanctum',mood:'sanctum',spawn:[16,27],
    portals:[{x:16,y:29,to:'hub',back:true,lab:'Vila de Aetheria'}]},
  bosque:{id:'bosque',name:'Bosque Sombrio',sub:'Nível 8–12',w:50,h:50,seed:505,theme:'forest',mood:'bosque',spawn:[25,44],
    portals:[{x:25,y:47,to:'hub',back:true,lab:'Vila de Aetheria'}]},
  torre:{id:'torre',name:'Torre das Sombras',sub:'Nível 12+',w:32,h:32,seed:606,theme:'sanctum',mood:'torre',spawn:[16,27],
    portals:[{x:16,y:29,to:'hub',back:true,lab:'Vila de Aetheria'}]},
  antiga:{id:'antiga',name:'Floresta Antiga',sub:'Nível 9–12',w:50,h:50,seed:707,theme:'forest',layout:'forest',mood:'antiga',spawn:[25,44],
    portals:[{x:25,y:47,to:'hub',back:true,lab:'Vila de Aetheria'}]},
  vulcao:{id:'vulcao',name:'Montanha Vulcânica',sub:'Nível 12–15',w:52,h:52,seed:808,theme:'lava',layout:'cave',mood:'vulcao',spawn:[8,26],
    portals:[{x:5,y:26,to:'hub',back:true,lab:'Vila de Aetheria'}]},
  gelo:{id:'gelo',name:'Planície Congelada',sub:'Nível 15–18',w:52,h:52,seed:909,theme:'snow',layout:'forest',mood:'gelo',spawn:[26,46],
    portals:[{x:26,y:49,to:'hub',back:true,lab:'Vila de Aetheria'}]},
  abismo:{id:'abismo',name:'Abismo Etéreo',sub:'Nível 18+',w:46,h:46,seed:1010,theme:'abyss',layout:'bosque',mood:'abismo',spawn:[23,40],
    portals:[{x:23,y:43,to:'hub',back:true,lab:'Vila de Aetheria'}]}
};

/* ============ ESTADO GLOBAL ============ */
const G={state:'boot',map:null,mapId:'hub',maps:{},player:null,projs:[],tele:[],parts:[],drops:[],texts:[],bolts:[],motes:[],
  t:0,cam:{x:0,y:0,z:1,tz:1,shake:0,wz:1},quests:{},flags:{chests:{},boss:false,seen:{}},playtime:0,hitstop:0,slow:0,
  settings:{shake:true,dmgnum:true,glow:true,particles:1,touch:false,zoomauto:true},paused:false,uiOpen:null,dialog:null,transition:0,
  nearby:null,portalHold:0,bossEnt:null,kills:0,autosave:60,ending:false,zoneT:0};
const Store={mem:{},ok:null,
  get(k){try{const v=localStorage.getItem(k);this.ok=true;return v}catch(e){this.ok=false;return this.mem[k]||null}},
  set(k,v){try{localStorage.setItem(k,v);this.ok=true;return true}catch(e){this.ok=false;this.mem[k]=v;return false}}};
const SAVE_KEY='aetheria_save_v1',SET_KEY='aetheria_settings_v1',KEYS_KEY='aetheria_keys_v1';

/* ============ ISO ============ */
const TPX=48,TPY=34;/* tamanho do tile (px de mundo): vista 3/4 estilo HD-2D */
const toS=(x,y)=>[x*TPX,y*TPY];
const fromS=(sx,sy)=>[sx/TPX,sy/TPY];

/* ============ JOGADOR ============ */
const xpNeed=l=>Math.floor(45*Math.pow(l,1.55));
function newPlayer(){
  const p={kind:'player',x:0,y:0,vx:0,vy:0,face:{x:1,y:1},r:.3,lvl:1,xp:0,pts:0,at:{vig:5,eth:5,str:5,agi:5},gold:30,evo:0,
    inv:[{id:'pot_hp',n:3},{id:'pot_et',n:2}],eq:{weapon:'wpn_rust',armor:'arm_cloth',amulet:null},hp:1,eth:1,shield:0,shieldT:0,
    combo:0,comboT:0,atkT:0,atkDur:.3,atkHit:false,atkBuf:false,swing:null,dashT:0,dashCd:0,dashDir:{x:1,y:1},invT:0,
    cds:{s1:0,s2:0,s3:0,s4:0,pot:0,potE:0},anim:0,moving:false,dead:false,flash:0,castT:0,stepT:0,st:null};
  computeStats(p);p.hp=p.st.hp;p.eth=p.st.eth;return p;
}
function eqStat(p,k){let s=0;for(const sl in p.eq){const it=p.eq[sl]&&ITEMS[p.eq[sl]];if(it&&it[k])s+=it[k]}return s}
function computeStats(p){
  const a=p.at,s={};
  s.hp=Math.round(80+a.vig*12+p.lvl*7+eqStat(p,'hp'));
  s.eth=Math.round(50+a.eth*8+p.lvl*3+eqStat(p,'eth'));
  s.atk=Math.round(8+a.str*2.2+p.lvl*1.2+eqStat(p,'atk'));
  s.mag=Math.round(s.atk*.5+a.eth*2.4+p.lvl*1.5+eqStat(p,'eth')*.2);
  s.def=Math.round(p.lvl*.6+a.agi*.4+eqStat(p,'def'));
  s.crit=.05+a.agi*.006+eqStat(p,'crit')/100;
  s.spd=4.9*(1+a.agi*.008+eqStat(p,'spd')/100);
  s.regen=2.2+a.eth*.35;
  // evolução do herói: cada etapa aumenta os atributos principais em 15%
  const ev=1+.15*(p.evo||0);s.hp=Math.round(s.hp*ev);s.atk=Math.round(s.atk*ev);s.mag=Math.round(s.mag*ev);s.def=Math.round(s.def*ev);s.eth=Math.round(s.eth*ev);
  const old=p.st;p.st=s;if(old){p.hp=Math.min(p.hp,s.hp);p.eth=Math.min(p.eth,s.eth)}
}
function invCount(id){let n=0;for(const s of G.player.inv)if(s.id===id)n+=s.n;return n}
function invAdd(id,n=1){
  const p=G.player,it=ITEMS[id];if(!it)return false;
  if(it.t==='use'||it.t==='mat'||it.t==='quest'){const s=p.inv.find(s=>s.id===id);if(s){s.n+=n;return true}}
  if(p.inv.length>=24){toast('Inventário cheio!','warn');return false}
  p.inv.push({id,n});return true;
}
function invRemove(id,n=1){
  const p=G.player;for(let i=0;i<p.inv.length&&n>0;i++){const s=p.inv[i];if(s.id!==id)continue;const t=Math.min(n,s.n);s.n-=t;n-=t;if(s.n<=0){p.inv.splice(i,1);i--}}
}
function addXp(n){
  const p=G.player;p.xp+=n;let up=false;
  while(p.xp>=xpNeed(p.lvl)){p.xp-=xpNeed(p.lvl);p.lvl++;p.pts+=3;up=true;computeStats(p);p.hp=p.st.hp;p.eth=p.st.eth;
    const unlocked=Object.values(SPELLS).find(s=>s.lvl===p.lvl);
    toast(`NÍVEL ${p.lvl}! +3 pontos de atributo`+(unlocked?` • Nova magia: ${unlocked.n}`:''),'level');}
  if(up){Snd.p('level');ring(p.x,p.y,'#ffe08a',2.5);burst(p.x,p.y,40,'#ffe08a',{sp:5,up:4,glow:1,size:3});G.cam.shake=Math.max(G.cam.shake,6);refreshHud(true)}
}
function healP(n,col='#7dff9a'){const p=G.player;const h=Math.min(n,p.st.hp-p.hp);p.hp+=h;if(h>0)floatText(p.x,p.y,'+'+Math.round(h),col,{big:0});}

/* ============ GERAÇÃO DE MAPAS ============ */
function getMap(id){return G.maps[id]||(G.maps[id]=genMap(id))}
function genMap(id){
  const LAMPC=id==='hub'?'#ff8a2a':'#ffb050';/* vila: luz mais quente */
  const cfg=MAPS[id],W=cfg.w,H=cfg.h,th=cfg.theme,n=makeNoise(cfg.seed),n2=makeNoise(cfg.seed+9),n3=makeNoise(cfg.seed+31),r=mulberry(cfg.seed*7+1);
  const m={id,cfg,w:W,h:H,theme:th,T:THEMES[th],tile:new Uint8Array(W*H),tv:new Uint8Array(W*H),blk:new Uint8Array(W*H),road:new Uint8Array(W*H),
    props:[],npcs:[],portals:[],ents:[],reach:new Uint8Array(W*H),minimap:null,water:[]};
  const I=(x,y)=>y*W+x,inb=(x,y)=>x>=0&&y>=0&&x<W&&y<H;
  const keys=[];// pontos importantes
  const cx=W/2,cy=H/2;const L=cfg.layout||id;
  // tiles base
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){
    const v=fbm(n,x*.12,y*.12),w=fbm(n3,x*.2,y*.2);let t=TT.STONE;
    if(th==='ruins'){t=w>.58?TT.GRASS:TT.STONE;if(v>.62&&w<.5)t=TT.DIRT}
    else if(th==='forest'){t=w>.34?TT.GRASS:TT.DIRT;if(v>.66)t=TT.STONE}
    else if(th==='cave'){t=w>.6?TT.GRASS:(v>.55?TT.DARK:TT.STONE)}
    else {t=v>.5?TT.DARK:TT.STONE}
    m.tile[I(x,y)]=t;m.tv[I(x,y)]=(x*7+y*13+((r()*4)|0))&3;
  }
  const mark=(x,y,rad,type)=>{for(let j=-rad;j<=rad;j++)for(let i=-rad;i<=rad;i++){const xx=Math.round(x+i),yy=Math.round(y+j);if(inb(xx,yy)&&i*i+j*j<=rad*rad+.5){m.road[I(xx,yy)]=1;if(type!==undefined)m.tile[I(xx,yy)]=type}}};
  const carve=(x0,y0,x1,y1,wid,wind,type=TT.PATH)=>{
    const len=Math.hypot(x1-x0,y1-y0),steps=Math.ceil(len*2),px=-(y1-y0)/len,py=(x1-x0)/len,ph=r()*TAU,k=2+r()*2;
    for(let s=0;s<=steps;s++){const t=s/steps,off=Math.sin(t*Math.PI*k+ph)*wind*Math.sin(t*Math.PI);mark(lerp(x0,x1,t)+px*off,lerp(y0,y1,t)+py*off,wid/2,type)}};
  const sp=cfg.spawn;
  if(id==='hub'){
    mark(cx,cy,8,TT.STONE);for(let y=0;y<H;y++)for(let x=0;x<W;x++){const d=Math.hypot(x-cx,y-cy);if(d<=8&&d>6.2&&inb(x,y))m.tile[I(x,y)]=TT.RUNE;if(d<=2.6)m.tile[I(x,y)]=TT.RUNE}
    carve(cx,cy+8,sp[0],sp[1],3,0);cfg.portals.forEach(p=>carve(cx,cy,p.x,p.y,3,id==='hub'?1.2:0));
    mark(cx,cy+8,3,TT.PATH);
  }else if(L==='forest'){carve(sp[0],sp[1],cx,cy,3,5);carve(cx,cy,cx-14,12,3,4);carve(cx,cy,cx+14,14,3,4);carve(cx,cy,cx+16,cy+4,3,3);carve(cx,cy,cx-15,cy+6,3,3)}
  else if(L==='cave'){carve(sp[0],sp[1],cx,cy,3,5);carve(cx,cy,cx+16,cy-14,3,4);carve(cx,cy,cx+14,cy+14,3,4);carve(cx,cy,cx,cy-16,3,3);carve(cx,cy,cx-4,cy+16,3,3)}
  else if(L==='bosque'){carve(sp[0],sp[1],cx,cy,3,4);carve(cx,cy,cx-14,cy-12,3,4);carve(cx,cy,cx+14,cy-10,3,4);carve(cx,cy,cx-10,cy+5,3,3);
    for(let y=0;y<H;y++)for(let x=0;x<W;x++){const d=Math.hypot(x-cx,y-cy);if(d<=8&&inb(x,y)){m.tile[I(x,y)]=d>6.6?TT.RUNE:TT.DARK}}}
  else{ // santuário / torre
    mark(cx,13,9,TT.DARK);for(let y=0;y<H;y++)for(let x=0;x<W;x++){const d=Math.hypot(x-cx,y-13);if(d<=9&&d>7.4)m.tile[I(x,y)]=TT.RUNE;if(d<=3)m.tile[I(x,y)]=TT.RUNE}
    carve(sp[0],sp[1],cx,13,3,0)}
  mark(sp[0],sp[1],2);cfg.portals.forEach(p=>mark(p.x,p.y,2));
  // água
  if(th!=='sanctum')for(let y=2;y<H-2;y++)for(let x=2;x<W-2;x++){if(m.road[I(x,y)])continue;if(Math.hypot(x-sp[0],y-sp[1])<5)continue;
    if(fbm(n2,x*.14+40,y*.14+40)>(th==='ruins'?.74:.7)){m.tile[I(x,y)]=TT.WATER;m.blk[I(x,y)]=1;m.water.push(I(x,y))}}
  // props
  const addProp=(t,x,y,v=0,o={})=>{const p={t,x,y,v:v,blk:o.blk!==false,dyn:o.dyn||null,st:o.st||0,depth:y+.95,...o};p.sx=(x+.5)*TPX;p.sy=(y+.95)*TPY;m.props.push(p);if(p.blk){if(t==='tree'){(m.trunks||(m.trunks=[])).push([x+.5,y+.62,.2])}else m.blk[I(x,y)]=1}return p};
  const occ=new Set();const free=(x,y)=>inb(x,y)&&!m.road[I(x,y)]&&!m.blk[I(x,y)]&&!occ.has(I(x,y));
  const nearKey=(x,y,rad)=>{if(Math.hypot(x-sp[0],y-sp[1])<rad)return true;for(const p of cfg.portals)if(Math.hypot(x-p.x,y-p.y)<rad)return true;if(id==='hub'&&Math.hypot(x-cx,y-cy)<9)return true;if((id==='sanctum'||id==='torre')&&Math.hypot(x-cx,y-13)<10)return true;return false};
  const place=(t,x,y,v,o)=>{if(!free(x,y))return null;occ.add(I(x,y));return addProp(t,x,y,v,o)};
  const force=(t,x,y,v,o)=>{if(!inb(x,y)||m.water.includes(I(x,y)))return null;occ.add(I(x,y));return addProp(t,x,y,v,o)};
  // bordas
  const bt=th==='forest'?['tree','tree','tree','rock']:th==='ruins'?['tree','tree','wall','rock','tree']:th==='cave'?['stalag','wall','rock','stalag']:['wall','pillar','wall','statue'];
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){const e=Math.min(x,y,W-1-x,H-1-y);if(e<=1){if(!(m.road[I(x,y)]&&e===1&&false)){let t=bt[(x*3+y*5+((r()*4)|0))%bt.length];if(e===1&&r()<.45)t=th==='forest'?'tree':'rock';
      // ao redor dos portais abrir espaço
      if(cfg.portals.some(p=>Math.hypot(x-p.x,y-p.y)<2.6))continue;if(Math.hypot(x-sp[0],y-sp[1])<2.5)continue;
      occ.add(I(x,y));addProp(t,x,y,(x+y)&3)}}}
  // paredes invisíveis na borda e vegetação densa para esconder os limites
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){const k=I(x,y),e=Math.min(x,y,W-1-x,H-1-y);
    if(e<=1){m.blk[k]=1;continue}
    if(e<=3&&r()<.55&&!m.road[k]&&!occ.has(k)&&!m.water.includes(k)&&!cfg.portals.some(p=>Math.hypot(x-p.x,y-p.y)<2.6)&&Math.hypot(x-sp[0],y-sp[1])>=2.5){occ.add(k);addProp(th==='cave'||th==='sanctum'?'rock':'tree',x,y,(x*3+y)&3,{blk:false})}}
  // dispersão por tema
  for(let y=2;y<H-2;y++)for(let x=2;x<W-2;x++){
    if(!free(x,y)||nearKey(x,y,4))continue;const v=fbm(n2,x*.3,y*.3),q=r();
    if(th==='forest'){if(v>.56&&q<.42)place('tree',x,y,(x*3+y)&3);else if(q<.035)place('rock',x,y,q*100|0);else if(q<.06)place('crystal',x,y,(x+y)&3,{glow:1});else if(q<.095)place('mush',x,y,x&3,{blk:false,light:'#6fffe0'});else if(q<.13)place('flower',x,y,x&3,{blk:false})}
    else if(th==='ruins'){if(v>.6&&q<.3)place('tree',x,y,(x*3+y)&3);else if(q<.03)place('rock',x,y,q*100|0);else if(q<.045)place('pillar_b',x,y,x&3);else if(q<.06)place('crystal',x,y,(x+y)&3,{glow:1});else if(q<.11)place('rubble',x,y,x&3,{blk:false});else if(q<.17)place('flower',x,y,x&3,{blk:false});else if(q<.19&&v>.5)place('barrel',x,y,x&3)}
    else if(th==='cave'){if(v>.58&&q<.3)place('stalag',x,y,(x+y)&3);else if(q<.06)place('rock',x,y,q*100|0);else if(q<.085)place('crystal',x,y,(x+y)&3,{glow:1});else if(q<.11)place('wall',x,y,0);else if(q<.15)place('mush',x,y,x&3,{blk:false,light:'#b07fff'});else if(q<.17)place('bones',x,y,x&3,{blk:false});else if(q<.2)place('rubble',x,y,x&3,{blk:false})}
    else{if(q<.04)place('wall',x,y,0);else if(q<.07)place('crystal',x,y,(x+y)&3,{glow:1});else if(q<.1)place('rubble',x,y,x&3,{blk:false})}
  }
  // estruturas
  if(id==='hub'){
    const big=(t,x,y,w,h,vv,o={})=>{for(let j=0;j<h;j++)for(let i=0;i<w;i++){const k=I(x+i,y+j);if(!inb(x+i,y+j)||m.road[k]||m.blk[k]||occ.has(k)||m.water.includes(k))return null}
      for(let j=0;j<h;j++)for(let i=0;i<w;i++){m.blk[I(x+i,y+j)]=1;occ.add(I(x+i,y+j))}
      const p={t,x,y,v:vv,blk:true,dyn:null,st:0,depth:y+h-.05,sx:(x+w/2)*TPX,sy:(y+h-.1)*TPY,light:null,...o};m.props.push(p);return p};
    // limpa a vegetação onde as casas vão ficar
    const HOUSES=[[6,8,0],[13,9,1],[29,9,2],[36,8,3],[6,34,2],[11,31,0],[30,35,1],[36,32,3],[8,15,1],[34,15,0],[8,28,3],[33,29,2]];
    HOUSES.forEach(([hx,hy,hv])=>{m.props=m.props.filter(p=>!(p.x>=hx-1&&p.x<=hx+4&&p.y>=hy-1&&p.y<=hy+2&&p.t!=='wall'));for(let j=-1;j<=2;j++)for(let i=-1;i<=4;i++){const k=I(hx+i,hy+j);if(inb(hx+i,hy+j)&&!m.road[k]){m.blk[k]=0;occ.delete(k)}}
      const hp=big('house',hx,hy,4,2,hv);if(hp){place('barrel',hx,hy+2,hv);place('crate',hx+3,hy+2,hv+1);if(hv%2===0)place('barrel',hx+4,hy+2,hv)}});
    for(let i=0;i<=3;i++){[[cx-3,cy+10+i*2.5|0],[cx+3,cy+10+i*2.5|0]].forEach(([x,y])=>{if(inb(x,y)&&y<H-3)force('lamp',x,y,0,{light:LAMPC,glow:1})})}
    force('brazier',cx-3,cy+8,0,{dyn:'brazier',light:'#ff9a3c'});force('brazier',cx+3,cy+8,0,{dyn:'brazier',light:'#ff9a3c'});
    [[cx-6,cy-6],[cx+6,cy-6],[cx-6,cy+6],[cx+6,cy+6]].forEach(([x,y],i)=>force('statue',x,y,i));
    place('well',cx-9,cy+3,0);place('well',cx+10,cy-5,0);place('well',cx+9,cy+9,0);
    for(let i=-4;i<=-1;i++){place('fence',cx+i-3,cy-10,0);place('fence',cx+i+9,cy-10,0)}
    for(let i=0;i<4;i++){place('fence',cx-10+i,cy+13,0);place('fence',cx+7+i,cy+13,0)}
    [[cx-9,cy+11],[cx-9,cy+12],[cx-8,cy+12]].forEach(([x,y],i)=>place(i<2?'crate':'barrel',x,y,i));
    force('lamp',cx-9,cy-1,0,{light:LAMPC,glow:1});force('lamp',cx+9,cy+1,0,{light:LAMPC,glow:1});force('lamp',cx-1,cy-9,0,{light:LAMPC,glow:1});force('lamp',cx+1,cy-9,0,{light:LAMPC,glow:1});
  }
  if(id==='sanctum'||id==='torre'){
    for(let i=0;i<12;i++){const a=i/12*TAU,x=Math.round(cx+Math.cos(a)*10.5),y=Math.round(13+Math.sin(a)*10.5);if(inb(x,y)&&x>1&&y>1&&x<W-2&&y<H-2&&Math.hypot(x-sp[0],y-sp[1])>3.5)force(i%3?'pillar':'statue',x,y,i)}
  }
  // portais (objetos dinâmicos)
  cfg.portals.forEach(p=>{m.portals.push({...p,sx:(p.x+.5)*TPX,sy:(p.y+.7)*TPY,depth:p.y+.7})});
  // flood fill
  const q=[I(Math.round(sp[0]),Math.round(sp[1]))];m.reach[q[0]]=1;
  while(q.length){const c=q.pop(),x=c%W,y=(c/W)|0;for(const[dx,dy]of[[1,0],[-1,0],[0,1],[0,-1]]){const xx=x+dx,yy=y+dy;if(inb(xx,yy)&&!m.blk[I(xx,yy)]&&!m.reach[I(xx,yy)]){m.reach[I(xx,yy)]=1;q.push(I(xx,yy))}}}
  // pontos livres alcançáveis
  const pts=[];for(let y=3;y<H-3;y++)for(let x=3;x<W-3;x++)if(m.reach[I(x,y)]&&!occ.has(I(x,y)))pts.push([x,y]);
  m.free=pts;const far=(minD)=>{for(let k=0;k<200;k++){const p=pts[(r()*pts.length)|0];if(p&&Math.hypot(p[0]-sp[0],p[1]-sp[1])>=minD&&!nearKey(p[0],p[1],3))return p}return pts[0]};
  // baús
  const nCh={hub:3,forest:6,cave:6,sanctum:2}[id]??4;
  for(let i=0;i<nCh;i++){const p=far(id==='hub'?8:14);if(p&&free(p[0],p[1])){const key=id+'_'+p[0]+'_'+p[1];place('chest',p[0],p[1],0,{dyn:'chest',key,blk:true,light:null})}}
  // nós de éter
  const nNo={hub:0,forest:11,cave:5,sanctum:0}[id];
  for(let i=0;i<nNo;i++){const p=far(10);if(p&&free(p[0],p[1]))place('node',p[0],p[1],0,{dyn:'node',blk:true,light:'#6ff6ff',cool:0})}
  // quebra-cabeça: cristal ressonante que exige um item de ativação
  const pzd=PZ[id];if(pzd){for(let k=0;k<60;k++){const p=far(16);if(p&&free(p[0],p[1])){place('crystal',p[0],p[1],0,{dyn:'puzzle',key:pzd.pid,blk:true,light:pzd.color,glow:1});break}}}
  // luzes
  m.props.forEach(p=>{if(p.t==='crystal'&&!p.light)p.light='#4fe3ff'});
  m.props.forEach(p=>{if(p.t==='lamp'&&!p.light)p.light=LAMPC});m.props.sort((a,b)=>a.depth-b.depth);m.far=far;bakeGround(m);
  return m;
}
function solid(m,x,y){const tx=Math.floor(x),ty=Math.floor(y);if(tx<0||ty<0||tx>=m.w||ty>=m.h)return true;return m.blk[ty*m.w+tx]===1}
function canStand(m,x,y,r){r*=.85;if(solid(m,x-r,y-r)||solid(m,x+r,y-r)||solid(m,x-r,y+r)||solid(m,x+r,y+r))return false;
  if(m.trunks)for(const[tx,ty,tr]of m.trunks){if(Math.abs(tx-x)<tr+r&&Math.abs(ty-y)<tr+r&&Math.hypot(tx-x,ty-y)<tr+r)return false}return true}
function moveEnt(m,e,dx,dy){if(canStand(m,e.x+dx,e.y,e.r))e.x+=dx;if(canStand(m,e.x,e.y+dy,e.r))e.y+=dy}

/* ============ EFEITOS ============ */
function burst(x,y,n,col,o={}){
  if(G.parts.length>1200)return;n=Math.ceil(n*G.settings.particles);
  for(let i=0;i<n;i++){const a=rnd(TAU),s=rnd(.3,1)*(o.sp||3);G.parts.push({x,y,z:o.z||.4,vx:Math.cos(a)*s,vy:Math.sin(a)*s,vz:rnd(.3,1)*(o.up||2),life:rnd(.4,1)*(o.life||.8),t:0,col,size:rnd(.6,1)*(o.size||2.5),g:o.g===undefined?7:o.g,glow:o.glow||0})}
}
function ring(x,y,col,rad,o={}){G.parts.push({ring:1,x,y,z:0,r:.2,rmax:rad,life:o.life||.5,t:0,col,vx:0,vy:0,vz:0,g:0,size:0})}
function floatText(x,y,txt,col,o={}){if(!G.settings.dmgnum&&!o.force)return;G.texts.push({x:x+rnd(-.2,.2),y:y+rnd(-.2,.2),z:1.2,txt,col,t:0,life:o.big?1.1:.85,big:o.big||0})}
function shake(a){if(G.settings.shake)G.cam.shake=Math.max(G.cam.shake,a)}

/* ============ INIMIGOS ============ */
function mkEnemy(type,x,y,lvl){
  const d=ENEMIES[type],sc=1+.2*(lvl-1);
  return{kind:'enemy',type,x,y,vx:0,vy:0,kx:0,ky:0,r:d.r,lvl,maxhp:Math.round(d.hp*sc),hp:Math.round(d.hp*sc),atk:Math.round(d.atk*(1+.13*(lvl-1))),spd:d.spd*(.95+rnd(.15)),
    state:'idle',st:0,ph:rnd(TAU),home:{x,y},face:{x:1,y:1},flash:0,dead:false,dt:0,t:rnd(10),cd:rnd(.8,2),wx:x,wy:y,wt:0,stun:0,name:d.n,done:false,lungeX:0,lungeY:0,did:false}
}
/* ponto seguro para nascer um boss: espaço livre em volta, sem árvores, paredes ou pilares encostados */
function bossSpot(m,r,minD){
  const sp=m.cfg.spawn,pts=m.free||[];
  for(let k=0;k<3000&&pts.length;k++){const p=pts[(Math.random()*pts.length)|0],x=p[0]+.5,y=p[1]+.5;
    if(Math.hypot(x-sp[0],y-sp[1])<minD)continue;if(!canStand(m,x,y,r+.4))continue;
    let ok=true;for(let j=-2;j<=2&&ok;j++)for(let i=-2;i<=2;i++){if(solid(m,x+i,y+j)){ok=false;break}}
    if(m.trunks&&m.trunks.some(([tx,ty])=>Math.hypot(tx-x,ty-y)<2.2))ok=false;
    if(ok)return[x,y]}
  return[m.w/2,m.h/2];
}
/* caminho em grade (BFS) para bosses grandes: contorna árvores e paredes em vez de encostar nelas */
function bfsPath(m,x0,y0,x1,y1,r){
  const Wd=m.w,Hd=m.h,sx=Math.floor(x0),sy=Math.floor(y0),tx=Math.floor(x1),ty=Math.floor(y1);
  if(sx===tx&&sy===ty)return[];
  /* só entra em um tile se o corpo do boss (raio r) couber nele, sem encostar em nada */
  const ok=k=>{const x=k%Wd,y=(k/Wd)|0;return m.blk[k]!==1&&canStand(m,x+.5,y+.5,r)};
  const start=sy*Wd+sx,goal=ty*Wd+tx,prev=new Int32Array(Wd*Hd).fill(-1);prev[start]=start;const q=[start];let found=false;
  for(let qi=0;qi<q.length&&!found;qi++){const c=q[qi],x=c%Wd,y=(c/Wd)|0;
    for(const[dx,dy]of[[1,0],[-1,0],[0,1],[0,-1]]){const nx=x+dx,ny=y+dy;if(nx<0||ny<0||nx>=Wd||ny>=Hd)continue;const k=ny*Wd+nx;if(prev[k]>=0)continue;if(k!==goal&&!ok(k))continue;prev[k]=c;if(k===goal){found=true;break}q.push(k)}}
  if(!found)return null;
  const out=[];let k=goal;while(k!==start){out.unshift([(k%Wd)+.5,((k/Wd)|0)+.5]);k=prev[k]}return out;
}
/* direção do próximo passo do boss até o herói */
function bossDir(m,e,P){
  const now=G.t||0;
  if(!e.pathT||now-e.pathT>.6||!e.path){e.pathT=now;e.path=bfsPath(m,e.x,e.y,P.x,P.y,e.r)||[]}
  while(e.path.length&&Math.hypot(e.path[0][0]-e.x,e.path[0][1]-e.y)<.35)e.path.shift();
  /* parado num canto do caminho: descarta o ponto atual e tenta o próximo */
  if(!e.pp||now-e.pp.t>.8){if(e.pp&&e.path.length&&Math.hypot(e.x-e.pp.x,e.y-e.pp.y)<.12)e.path.shift();e.pp={x:e.x,y:e.y,t:now}}
  if(!e.path.length){
    /* sem caminho que caiba o corpo do boss: se ficar assim por 2 s, ele reaparece perto do herói */
    if(!e.nop)e.nop=now;
    if(now-e.nop>2){e.nop=0;bossSnap(m,e,P)}
    return{x:0,y:0}
  }
  e.nop=0;const wp=e.path[0],dx=wp[0]-e.x,dy=wp[1]-e.y,l=Math.hypot(dx,dy)||1;return{x:dx/l,y:dy/l};
}
function bossSnap(m,e,P){
  const c=(m.free||[]).filter(([x,y])=>{const cx=x+.5,cy=y+.5,d=Math.hypot(cx-P.x,cy-P.y);return d>4.5&&d<6.5&&canStand(m,cx,cy,e.r)});
  if(!c.length)return;const p=c[(Math.random()*c.length)|0];
  burst(e.x,e.y,20,'#c060ff',{sp:4,glow:1});e.x=p[0]+.5;e.y=p[1]+.5;e.path=[];burst(e.x,e.y,20,'#c060ff',{sp:4,glow:1});
}
/* dificuldade: bosses têm mais vida e dano; a cada fase o dano e a cadência crescem em progressão geométrica */
const BOSS_K={hp:1.8,atk:1.3,grow:1.35};
function bossAt(type,m,x,y,lvl){const b=mkEnemy(type,x,y,lvl);b.maxhp=Math.round(b.maxhp*BOSS_K.hp);b.hp=b.maxhp;b.atkBase=Math.round(b.atk*BOSS_K.atk);b.atk=b.atkBase;b.boss=1;b.pat=null;b.pst=0;b.phase=1;b.last='';b.home={x,y};b.wake=false;m.ents.push(b);G.bossEnt=b;return b}
function spawnEnemies(m){
  m.ents=m.ents.filter(e=>e.kind!=='enemy');const r=Math.random;const far=m.far;
  const mk=(type,lo,hi,minD=14)=>{for(let k=0;k<30;k++){const p=far(minD);if(!p)return;if(m.ents.some(e=>e.kind==='enemy'&&Math.hypot(e.x-p[0],e.y-p[1])<2.5))continue;const lvl=rint(lo,hi);m.ents.push(mkEnemy(type,p[0]+.5,p[1]+.5,lvl));return}};
  if(m.id==='forest'){for(let i=0;i<14;i++)mk('slime',1,3,12);for(let i=0;i<10;i++)mk('wisp',2,4,14)}
  else if(m.id==='cave'){for(let i=0;i<11;i++)mk('skel',4,7,10);for(let i=0;i<5;i++)mk('golem',5,8,16);for(let i=0;i<5;i++)mk('wisp',4,6,12)}
  else if(m.id==='bosque'){for(let i=0;i<9;i++)mk('knight',8,10,12);for(let i=0;i<6;i++)mk('wisp',7,9,12);if(!G.flags.escarlate)bossAt('escarlate',m,m.w/2,m.h/2,8)}
  else if(m.id==='sanctum'&&!G.flags.boss)bossAt('boss',m,m.w/2,13,10);
  else if(m.id==='antiga'){for(let i=0;i<9;i++)mk('espectro',8,10,12);for(let i=0;i<6;i++)mk('lobo',8,10,12);if(!G.flags.rei){const p=bossSpot(m,1.2,16);bossAt('rei',m,p[0],p[1],10)}}
  else if(m.id==='vulcao'){for(let i=0;i<8;i++)mk('cultista',12,14,12);for(let i=0;i<4;i++)mk('goblin',12,14,12);if(!G.flags.dragao){const p=bossSpot(m,1.2,16);bossAt('dragao',m,p[0],p[1],14)}}
  else if(m.id==='gelo'){for(let i=0;i<7;i++)mk('mago',15,17,12);for(let i=0;i<4;i++)mk('espectro',15,17,12);if(!G.flags.gelo){const p=bossSpot(m,1.2,16);bossAt('gelo',m,p[0],p[1],16)}}
  else if(m.id==='abismo'){for(let i=0;i<9;i++)mk('aranha',18,20,12);for(let i=0;i<6;i++)mk('goblin',18,20,12);if(!G.flags.devorador){const p=bossSpot(m,1.2,16);bossAt('devorador',m,p[0],p[1],20)}}
  else if(m.id==='torre'){for(let i=0;i<8;i++)mk('golem',10,12,12);for(let i=0;i<6;i++)mk('knight',10,12,12);if(!G.flags.arquiteto)bossAt('arquiteto',m,m.w/2,13,12)}
}
function enemyAlive(m){return m.ents.filter(e=>e.kind==='enemy'&&!e.dead)}

function rollLoot(tier,lvl){
  const L=[];const q=Math.random();
  if(q<.38)L.push([pick(['crystal','crystal','bone','essence']),1]);
  if(Math.random()<.14+tier*.02)L.push([Math.random()<.7?'pot_hp':'pot_et',1]);
  if(Math.random()<.04+tier*.025){const pool=Object.keys(ITEMS).filter(k=>['weapon','armor','amulet'].includes(ITEMS[k].t)&&ITEMS[k].r<=Math.min(3,Math.floor((lvl+1)/3))&&ITEMS[k].r>=1);if(pool.length)L.push([pick(pool),1])}
  return L;
}
function dropItem(x,y,id,n=1){G.drops.push({kind:'item',id,n,x:x+rnd(-.4,.4),y:y+rnd(-.4,.4),z:0,vz:3,t:0})}
function dropGold(x,y,n){const k=Math.min(5,Math.ceil(n/6));for(let i=0;i<k;i++)G.drops.push({kind:'gold',n:Math.max(1,Math.round(n/k)),x:x+rnd(-.5,.5),y:y+rnd(-.5,.5),z:0,vz:rnd(2,4),t:0})}

function hurtEnemy(e,dmg,o={}){
  if(e.dead)return;
  e.hp-=dmg;e.flash=.12;e.stun=Math.max(e.stun,o.stun||(e.boss?0:.18));if(e.state==='idle')e.state='chase';
  const k=(o.kb||0)*(e.boss?.1:ENEMIES[e.type].tier>=3?.4:1);if(o.fx!==undefined){const dx=e.x-o.fx,dy=e.y-o.fy,l=Math.hypot(dx,dy)||1;e.kx+=dx/l*k;e.ky+=dy/l*k}
  floatText(e.x,e.y,Math.round(dmg),o.crit?'#ffd34a':'#ffffff',{big:o.crit?1:0});
  burst(e.x,e.y,o.crit?14:7,o.crit?'#ffd34a':ENEMIES[e.type].col,{sp:3,up:2,size:2.2});
  Snd.p(o.crit?'crit':'hit');if(o.crit)G.hitstop=Math.max(G.hitstop,.06);else G.hitstop=Math.max(G.hitstop,.03);
  shake(o.crit?4:2);if(e.hp<=0)killEnemy(e);
}
function killEnemy(e){
  e.dead=true;e.dt=0;G.kills++;const d=ENEMIES[e.type],p=G.player;Snd.p('die');
  burst(e.x,e.y,e.boss?120:26,d.col,{sp:e.boss?8:4,up:3,glow:1,size:3,life:1.2});ring(e.x,e.y,d.col,e.boss?6:1.6);
  addXp(Math.round(d.xp*(1+.22*(e.lvl-1))));
  const g=rint(d.gold[0],d.gold[1])*(1+.1*(e.lvl-1));dropGold(e.x,e.y,Math.round(g));
  if(Math.random()<.3||e.boss)G.drops.push({kind:'orb',n:e.boss?60:14,x:e.x,y:e.y,z:0,vz:3,t:0});
  if(Math.random()<.16)G.drops.push({kind:'hp',n:20,x:e.x,y:e.y,z:0,vz:3,t:0});
  rollLoot(d.tier,e.lvl).forEach(([id,n])=>dropItem(e.x,e.y,id,n));
  if(e.type==='golem'&&Math.random()<.45)dropItem(e.x,e.y,'core',1);
  if(e.type==='wisp'&&G.quests.q2&&G.quests.q2.s==='active'&&Math.random()<.3){dropItem(e.x,e.y,'frag',1)}
  if(e.type==='golem'&&G.quests.q4&&G.quests.q4.s==='active'&&invCount('sigil')===0){const kills=G.quests.q4.p[1]||0;if(kills+1>=2)dropItem(e.x,e.y,'sigil',1)}
  const pz=PZ[G.mapId];if(pz&&e.type===pz.mob&&!(G.flags.pz&&G.flags.pz[pz.pid])&&invCount(pz.item)<1&&Math.random()<pz.ch)dropItem(e.x,e.y,pz.item,1);
  questEvent('kill',e.type);
  if(e.boss){G.flags[e.type]=true;if(e.type==='boss')G.flags.boss=true;G.slow=2.4;shake(14);Snd.p('boss');['arm_ether','amu_heart','wpn_ether'].forEach(id=>dropItem(e.x,e.y,id,1));questEvent('boss',e.type);if(e.type==='arquiteto')setTimeout(()=>{if(G.state==='play')showEnding()},4200)}
  refreshHud();
}
function hurtPlayer(dmg,fx,fy,o={}){
  const p=G.player;if(p.dead||p.invT>0||p.dashT>0)return false;
  let d=Math.max(1,dmg*(1-p.st.def/(p.st.def+45))*rnd(.92,1.08));
  if(p.shield>0){const a=Math.min(p.shield,d);p.shield-=a;d-=a;floatText(p.x,p.y,'⬡'+Math.round(a),'#ffe08a');Snd.p('shield');if(d<=0){p.invT=.3;return true}}
  p.hp-=d;p.invT=.55;p.flash=.15;p.castT=0;
  const l=Math.hypot(p.x-fx,p.y-fy)||1;p.vx+=(p.x-fx)/l*5;p.vy+=(p.y-fy)/l*5;
  floatText(p.x,p.y,Math.round(d),'#ff5d6c',{big:1});burst(p.x,p.y,10,'#ff5d6c',{sp:3,up:2});Snd.p('hurt');shake(7);G.hitstop=.06;
  G.flashRed=.35;
  if(p.hp<=0){p.hp=0;playerDie()}refreshHud();return true;
}
function playerDie(){const p=G.player;p.dead=true;burst(p.x,p.y,50,'#5fe3ff',{sp:5,up:3,glow:1,size:3});Snd.p('die');setTimeout(()=>showDeath(),900)}
function respawnPlayer(){
  const p=G.player;p.dead=false;p.hp=p.st.hp;p.eth=p.st.eth;p.invT=2;p.gold=Math.floor(p.gold*.9);G.flags.boss;
  goMap('hub',G.mapId,true);toast('Você despertou no Altar de Éter. (−10% de moedas)','warn');
}

/* ============ PROJÉTEIS / TELEGRAFIAS ============ */
function shoot(from,x,y,ang,sp,dmg,o={}){G.projs.push({from,x,y,vx:Math.cos(ang)*sp,vy:Math.sin(ang)*sp,r:o.r||.22,dmg,life:o.life||2,col:o.col||'#5fe3ff',pierce:o.pierce||0,hit:new Set(),crit:o.crit,sz:o.sz||1,t:0,kb:o.kb||2,homing:o.homing||0})}
function telegraph(x,y,r,dur,dmg,o={}){G.tele.push({x,y,r,t:0,dur,dmg,col:o.col||'#ff4d63',after:o.after||null,src:o.src});Snd.p('tele')}

/* ============ QUESTS ============ */
function isAvail(id){const q=QUESTS[id];return!G.quests[id]&&(!q.pre||(G.quests[q.pre]&&G.quests[q.pre].s==='done'))}
function qs(id){return G.quests[id]?G.quests[id].s:(isAvail(id)?'avail':'locked')}
function objCount(id,i){const q=QUESTS[id],o=q.obj[i],st=G.quests[id];if(!st)return 0;if(o.k==='item')return Math.min(o.n,invCount(o.id));return Math.min(o.n,st.p[i]||0)}
function startQuest(id){const q=QUESTS[id];G.quests[id]={s:'active',p:q.obj.map(()=>0)};toast('Missão aceita: '+q.n,'quest');Snd.p('quest');
  if(q.obj[0].k==='visit'&&G.mapId===q.obj[0].map)G.quests[id].p[0]=1;checkQuests();refreshHud(true)}
function questEvent(k,v){
  for(const id in G.quests){const st=G.quests[id];if(st.s!=='active')continue;const q=QUESTS[id];
    q.obj.forEach((o,i)=>{if(o.k!==k)return;if(k==='kill'&&o.types.includes(v))st.p[i]=Math.min(o.n,(st.p[i]||0)+1);else if(k==='visit'&&o.map===v)st.p[i]=1;else if(k==='boss'&&(!o.bt||o.bt===v))st.p[i]=1;else if(k==='puzzle'&&o.pid===v)st.p[i]=1})}
  checkQuests();refreshHud();
}
function checkQuests(){
  for(const id in G.quests){const st=G.quests[id];if(st.s==='done')continue;const q=QUESTS[id];
    const all=q.obj.every((o,i)=>objCount(id,i)>=o.n);
    if(st.s==='active'&&all){st.s='ready';toast(`Missão pronta: ${q.n} — fale com ${NPCN[q.turn]}`,'quest');Snd.p('quest');refreshHud(true)}
    else if(st.s==='ready'&&!all){st.s='active';refreshHud(true)}}
}
function turnIn(id){
  const q=QUESTS[id],st=G.quests[id];if(!st||st.s!=='ready')return;
  (q.consume||[]).forEach(([i,n])=>invRemove(i,n));const R=q.rew;
  G.player.gold+=R.gold;(R.items||[]).forEach(([i,n])=>invAdd(i,n));addXp(R.xp);st.s='done';
  toast(`Missão concluída: ${q.n} (+${R.xp} XP, +${R.gold} moedas)`,'quest');Snd.p('quest');checkQuests();refreshHud(true);autosave(true);
}

/* ============ NPCs ============ */
function placeNpcs(m){
  m.npcs=[];const cx=m.w/2,cy=m.h/2;
  const put=(id,name,x,y,col,o={})=>{m.npcs.push({kind:'npc',id,name,x,y,r:.35,col,face:{x:1,y:1},ph:rnd(TAU),...o})};
  if(m.id==='hub'){put('lyra','Larah, Anciã do Éter',cx+2.5,cy+4.2,'#5fe3ff');put('torin','Torin, Mercador',cx-6.5,cy+11,'#e8b45a');put('altar','Altar de Éter',cx,cy,'#5fe3ff',{obj:1});put('bram','Bram, Ferreiro',cx-12.5,cy-3.5,'#ff9a4a');put('vael','Vael, Explorador',cx+12.5,cy+3.5,'#9fe8a0')}
  if(m.id==='cave')put('kael','Eco de Kael',m.cfg.spawn[0]+3,m.cfg.spawn[1]-3,'#9fb4ff');
  if(m.id==='hub'){put('oren','Oren, Caçador',cx-13.5,cy-12.5,'#c8a040');put('thea','Thea, Guardiã de Fogo',cx+13.5,cy-12.5,'#ff8a4a');put('idris','Idris, Cartógrafo',cx-4,cy+14,'#9fb8e0')}
  const sp=m.cfg.spawn,CL={antiga:['eco_antiga','Eco do Andarilho','#b48cff'],vulcao:['guia_magma','Guia Brasa','#ff8a4a'],gelo:['eremita_gelo','Eremita Gélido','#9fefff'],abismo:['voz_abismo','Voz do Abismo','#c060ff']}[m.id];
  if(CL)put(CL[0],CL[1],sp[0]+3.5,sp[1]-4,CL[2],{clue:1});
  m.npcs.forEach(n=>{const k=m.id+'_'+n.id;/*só decorativo*/});
}

/* ============ SIMULAÇÃO ============ */
let VW=1280,VH=720,DPR=1;
function mouseWorld(){const c=G.cam,sx=(Input.mouse.x-VW/2)/c.z+c.x,sy=(Input.mouse.y-VH/2)/c.z+c.y+14;return fromS(sx,sy)}
function nearestEnemy(x,y,maxD,dirx,diry,cone){
  let best=null,bd=maxD;for(const e of G.map.ents){if(e.kind!=='enemy'||e.dead)continue;const d=Math.hypot(e.x-x,e.y-y);if(d>bd)continue;
    if(cone!==undefined){const l=d||1,dot=((e.x-x)*dirx+(e.y-y)*diry)/l;if(dot<cone)continue}best=e;bd=d}
  return best;
}
function getAim(useMouse=true){
  const p=G.player;let ax=p.face.x,ay=p.face.y;
  if(useMouse&&Input.mouse.used&&!Input.touch){const[mx,my]=mouseWorld();const dx=mx-p.x,dy=my-p.y,l=Math.hypot(dx,dy);if(l>.2){ax=dx/l;ay=dy/l}}
  else{const l0=Math.hypot(ax,ay)||1;ax/=l0;ay/=l0;const t=nearestEnemy(p.x,p.y,Input.touch?6:3,ax,ay,.45);if(t){const dx=t.x-p.x,dy=t.y-p.y,l=Math.hypot(dx,dy)||1;ax=dx/l;ay=dy/l}}
  return{x:ax,y:ay,a:Math.atan2(ay,ax)};
}
function startAttack(){
  const p=G.player;if(p.dashT>0)return;
  p.combo=p.comboT>0?(p.combo+1)%3:0;const c=p.combo,aim=getAim(false);/* ataque corpo a corpo sempre para onde o herói anda/olha (ignora o mouse) */p.face={x:aim.x,y:aim.y};
  const dur=[.3,.3,.46][c];p.atkDur=dur;p.atkT=dur;p.atkHit=false;p.atkBuf=false;p.comboT=dur+.45;
  p.swing={a:aim.a,t:0,dur,step:c,arc:[2.1,2.1,TAU*.9][c],rad:[1.7,1.7,2.1][c],hitAt:dur*.33,mult:[1,1.15,1.7][c]};
  p.vx+=aim.x*(c===2?6:4);p.vy+=aim.y*(c===2?6:4);Snd.p('swing');
}
function meleeHit(){
  const p=G.player,s=p.swing;let hits=0;
  for(const e of G.map.ents){if(e.kind!=='enemy'||e.dead)continue;const dx=e.x-p.x,dy=e.y+hoff(e)-p.y,d=Math.hypot(dx,dy);if(d-hrad(e)>s.rad)continue;
    if(s.arc<TAU*.85){let da=Math.atan2(dy,dx)-s.a;da=Math.atan2(Math.sin(da),Math.cos(da));if(Math.abs(da)>s.arc/2)continue}
    const crit=Math.random()<p.st.crit,dmg=p.st.atk*s.mult*rnd(.9,1.1)*(crit?1.85:1);
    hurtEnemy(e,dmg,{crit,fx:p.x,fy:p.y,kb:s.step===2?9:5,stun:.25});hits++}
  if(hits){p.eth=Math.min(p.st.eth,p.eth+2.5*hits)}
  // quebrar projéteis inimigos
  for(const q of G.projs)if(q.from==='e'&&Math.hypot(q.x-p.x,q.y-p.y)<s.rad){q.life=0;burst(q.x,q.y,5,q.col,{sp:2})}
}
/* o fogo-fátuo flutua: o ponto de acerto fica no orbe, acima do chão */
const hoff=e=>e.type==='wisp'?-2.0:0;/* sprite do fogo-fátuo: corpo entre ~1 e ~3 tiles acima do chão */
const hrad=e=>e.r+(e.type==='wisp'?.6:0);
const NOVA_R=5.4;/* alcance da Nova Arcana (antes 3.4) */
function castSpell(k){
  const p=G.player,S=SPELLS[k];if(p.dead||p.lvl<S.lvl||p.cds[k]>0||G.dialog)return;
  if(p.eth<S.cost){Snd.p('error');floatText(p.x,p.y,'Éter insuficiente','#9ff',{force:1});return}
  p.eth-=S.cost;p.cds[k]=S.cd;p.castT=.28;const aim=getAim();p.face={x:aim.x,y:aim.y};Snd.p({s1:'magic',s2:'nova',s3:'shield',s4:'chain'}[k]);
  const mag=p.st.mag;
  if(k==='s1'){const crit=Math.random()<p.st.crit;shoot('p',p.x+aim.x*.5,p.y+aim.y*.5,aim.a,13,mag*1.7*(crit?1.8:1),{col:S.col,crit,life:1.6,r:.3,kb:4,pierce:1,homing:9});burst(p.x+aim.x*.6,p.y+aim.y*.6,10,S.col,{sp:2,glow:1})}
  if(k==='s2'){ring(p.x,p.y,S.col,NOVA_R,{life:.55});ring(p.x,p.y,'#fff',NOVA_R*.65,{life:.35});burst(p.x,p.y,50,S.col,{sp:6,glow:1,size:3});shake(8);
    for(const e of G.map.ents)if(e.kind==='enemy'&&!e.dead&&Math.hypot(e.x-p.x,e.y+hoff(e)-p.y)<NOVA_R+hrad(e)){hurtEnemy(e,mag*2.6*rnd(.9,1.1),{fx:p.x,fy:p.y,kb:12,stun:.5})}
    for(const q of G.projs)if(q.from==='e'&&Math.hypot(q.x-p.x,q.y-p.y)<NOVA_R)q.life=0}
  if(k==='s3'){p.shield=45+mag*1.8;p.shieldT=6;ring(p.x,p.y,S.col,1.6);burst(p.x,p.y,24,S.col,{sp:3,glow:1,up:3})}
  if(k==='s4'){
    const first=nearestEnemy(p.x,p.y,8,aim.x,aim.y,.2);const pts=[[p.x,p.y-.5]];
    if(first){let cur=first;const hit=new Set();for(let i=0;i<5&&cur;i++){hit.add(cur);pts.push([cur.x,cur.y-.5]);hurtEnemy(cur,mag*2.0*Math.pow(.88,i)*rnd(.9,1.1),{fx:p.x,fy:p.y,kb:3,stun:.3});
      let nx=null,bd=4.2;for(const e of G.map.ents)if(e.kind==='enemy'&&!e.dead&&!hit.has(e)){const d=Math.hypot(e.x-cur.x,e.y-cur.y);if(d<bd){bd=d;nx=e}}cur=nx}}
    else{pts.push([p.x+aim.x*5,p.y+aim.y*5-.5])}
    G.bolts.push({pts,t:0,life:.35,col:S.col});shake(4)}
  refreshHud();
}
function usePotion(kind){
  const p=G.player;if(p.dead)return;const key=kind==='hp'?'pot':'potE';if(p.cds[key]>0)return;
  const ids=kind==='hp'?['pot_hp','pot_hp2']:['pot_et','pot_et2'];const id=ids.find(i=>invCount(i)>0);
  if(!id){Snd.p('error');floatText(p.x,p.y,kind==='hp'?'Sem poções de vida':'Sem poções de Éter','#fff',{force:1});return}
  useItem(id);p.cds[key]=1.2;
}
function useItem(id){
  const p=G.player,it=ITEMS[id];if(it.heal){if(p.hp>=p.st.hp){toast('Vida já está cheia');return}invRemove(id,1);healP(it.heal);burst(p.x,p.y,16,'#7dff9a',{sp:2,up:3,glow:1});Snd.p('heal')}
  else if(it.eth){if(p.eth>=p.st.eth){toast('Éter já está cheio');return}invRemove(id,1);p.eth=Math.min(p.st.eth,p.eth+it.eth);floatText(p.x,p.y,'+'+it.eth+' Éter','#7fe8ff');burst(p.x,p.y,16,'#7fe8ff',{sp:2,up:3,glow:1});Snd.p('heal')}
  refreshHud();if(G.uiOpen)renderPanels();
}

function updatePlayer(dt){
  const p=G.player,m=G.map,st=p.st;
  for(const k in p.cds)p.cds[k]=Math.max(0,p.cds[k]-dt);
  p.invT-=dt;p.flash-=dt;p.atkT-=dt;p.dashCd-=dt;p.comboT-=dt;p.castT-=dt;p.dashT-=dt;
  if(p.dead){p.vx=p.vy=0;return}
  if(p.shieldT>0){p.shieldT-=dt;if(p.shieldT<=0){p.shield=0}}
  p.eth=Math.min(st.eth,p.eth+st.regen*dt);
  const lock=G.dialog||G.uiOpen||G.paused||G.fade&&G.fade.dir>0;
  let tx=0,ty=0,mag=0;
  if(!lock){
    const a=Input.axis();mag=Math.min(1,Math.hypot(a.x,a.y));
    if(mag>.05){let wx=a.x,wy=a.y;const l=Math.hypot(wx,wy);wx/=l;wy/=l;tx=wx*mag;ty=wy*mag;if(p.atkT<=0&&p.castT<=0){p.face={x:wx,y:wy}}}
    if(Input.hit('dash')&&p.dashCd<=0&&p.dashT<=0){const d=mag>.05?{x:tx/mag,y:ty/mag}:{x:p.face.x,y:p.face.y};const l=Math.hypot(d.x,d.y)||1;p.dashDir={x:d.x/l,y:d.y/l};p.dashT=.22;p.dashCd=.8;p.atkT=0;Snd.p('dash');ring(p.x,p.y,'#9ff',1.2,{life:.3})}
    const want=Input.hit('attack')||Input.mouse.hit||Input.is('attack')||(Input.mouse.down&&!Input.touch);
    if(want){const kbAtk=Input.hit('attack')||Input.is('attack'),msAtk=Input.mouse.hit||(Input.mouse.down&&!Input.touch);p.atkMouse=msAtk&&!kbAtk;/* só mira no mouse se o ataque veio do clique; teclado/toque atacam para onde o herói olha/anda */
      if(p.atkT<=0)startAttack();else if(Input.hit('attack')||Input.mouse.hit)p.atkBuf=true}
    if(p.atkBuf&&p.atkT<=.04)startAttack();
    for(const k of['s1','s2','s3','s4'])if(Input.hit(k))castSpell(k);
    if(Input.hit('pot'))usePotion('hp');if(Input.hit('potE'))usePotion('et');
  }
  p.moving=mag>.05;
  const sp=st.spd*(p.atkT>0?.5:1)*(p.castT>0?.7:1);
  if(p.dashT>0){p.vx=p.dashDir.x*13;p.vy=p.dashDir.y*13;if(Math.random()<.9)G.parts.push({x:p.x,y:p.y,z:.5,vx:0,vy:0,vz:0,life:.3,t:0,col:'#7ff3ff',size:5,g:0,glow:1})}
  else{const k=1-Math.exp(-16*dt);p.vx=lerp(p.vx,tx*sp,k);p.vy=lerp(p.vy,ty*sp,k)}
  moveEnt(m,p,p.vx*dt,p.vy*dt);
  p.anim+=dt*(p.moving?1:.3);
  if(p.moving&&p.dashT<=0){p.stepT-=dt;if(p.stepT<=0){p.stepT=.32;Snd.p('step')}}
  if(p.swing){p.swing.t+=dt;if(!p.atkHit&&p.swing.t>=p.swing.hitAt){p.atkHit=true;meleeHit()}if(p.swing.t>p.swing.dur+.12)p.swing=null}
  // vida passiva fora de combate
  if(!G.combat)p.hp=Math.min(st.hp,p.hp+st.hp*.004*dt);
}

function updEnemy(e,dt,m,P){
  if(e.dead){e.dt+=dt;return}
  e.t+=dt;e.flash=Math.max(0,e.flash-dt);
  if(e.kx||e.ky){moveEnt(m,e,e.kx*dt,e.ky*dt);const f=Math.exp(-9*dt);e.kx*=f;e.ky*=f;if(Math.abs(e.kx)<.05)e.kx=0;if(Math.abs(e.ky)<.05)e.ky=0}
  if(e.stun>0){e.stun-=dt;return}
  const dx=P.x-e.x,dy=P.y-e.y,d=Math.hypot(dx,dy)||.001,nx=dx/d,ny=dy/d,D=ENEMIES[e.type];
  if(e.boss)return updBoss(e,dt,m,P,d,nx,ny);
  e.cd-=dt;const walk=(vx,vy,s)=>moveEnt(m,e,vx*s*dt,vy*s*dt);
  if(e.state==='idle'){
    e.wt-=dt;if(e.wt<=0){e.wt=rnd(1.5,4);const a=rnd(TAU),r=rnd(0,2.5);e.wx=e.home.x+Math.cos(a)*r;e.wy=e.home.y+Math.sin(a)*r}
    const wd=Math.hypot(e.wx-e.x,e.wy-e.y);if(wd>.3){const l=wd;walk((e.wx-e.x)/l,(e.wy-e.y)/l,e.spd*.35);e.face={x:(e.wx-e.x)/l,y:(e.wy-e.y)/l}}
    if(!P.dead&&d<D.aggro){e.state='chase';e.alert=.4;floatText(e.x,e.y,'!','#ffd34a',{force:1})}
    return}
  if(P.dead||Math.hypot(e.x-e.home.x,e.y-e.home.y)>20){e.state='idle';e.hp=Math.min(e.maxhp,e.hp+e.maxhp*.5);return}
  if(e.alert>0){e.alert-=dt;return}
  // separação
  for(const o of m.ents){if(o===e||o.kind!=='enemy'||o.dead)continue;const ox=e.x-o.x,oy=e.y-o.y,od=Math.hypot(ox,oy);if(od<(e.r+o.r)*.95&&od>.001)moveEnt(m,e,ox/od*dt*1.6,oy/od*dt*1.6)}
  if(e.state==='chase')e.face={x:nx,y:ny};
  switch(D.ai||e.type){
    case'slime':
      if(e.state==='chase'){const hop=Math.max(0,Math.sin(e.t*5.5));walk(nx,ny,e.spd*(.2+hop*1.2));if(d<1.2&&e.cd<=0){e.state='wind';e.st=.5;e.lx=nx;e.ly=ny}}
      else if(e.state==='wind'){e.st-=dt;if(e.st<=0){e.state='atk';e.st=.22;e.did=false}}
      else if(e.state==='atk'){walk(e.lx,e.ly,7);if(!e.did&&d<e.r+.6){e.did=true;hurtPlayer(e.atk,e.x,e.y)}e.st-=dt;if(e.st<=0){e.state='rec';e.st=.7}}
      else if(e.state==='rec'){e.st-=dt;if(e.st<=0){e.state='chase';e.cd=1.1}}break;
    case'skel':
      if(e.state==='chase'){if(d>1.4)walk(nx,ny,e.spd);else if(e.cd>0){walk(-ny,nx,e.spd*.5*(e.ph>3?1:-1))}if(d<1.6&&e.cd<=0){e.state='wind';e.st=.5;e.lx=nx;e.ly=ny}}
      else if(e.state==='wind'){e.st-=dt;e.face={x:nx,y:ny};if(e.st<=0){e.state='atk';e.st=.2;e.did=false}}
      else if(e.state==='atk'){walk(e.lx,e.ly,5);if(!e.did){e.did=true;if(d<1.9)hurtPlayer(e.atk,e.x,e.y)}e.st-=dt;if(e.st<=0){e.state='rec';e.st=.6}}
      else if(e.state==='rec'){e.st-=dt;if(e.st<=0){e.state='chase';e.cd=1;e.ph=rnd(6)}}break;
    case'golem':
      if(e.state==='chase'){walk(nx,ny,e.spd);if(d<2.4&&e.cd<=0){e.state='wind';e.st=.95;telegraph(e.x,e.y,2.3,.95,e.atk,{src:e,col:'#7fa8ff'})}}
      else if(e.state==='wind'){e.st-=dt;if(e.st<=0){e.state='rec';e.st=1.3}}
      else if(e.state==='rec'){e.st-=dt;if(e.st<=0){e.state='chase';e.cd=1.2}}break;
    case'knight':// cavaleiro corrompido: investida reta ou varredura em volta de si
      if(e.state==='chase'){walk(nx,ny,e.spd);if(d<6.5&&e.cd<=0){if(Math.random()<.55){e.state='wind';e.st=.55;e.lx=nx;e.ly=ny}else{e.state='swind';e.st=.8;telegraph(e.x,e.y,2.1,.8,e.atk*.9,{src:e,col:'#ff7a7a'})}}}
      else if(e.state==='wind'){e.st-=dt;e.face={x:e.lx,y:e.ly};if(e.st<=0){e.state='lunge';e.st=.32;e.did=false;Snd.p('tele')}}
      else if(e.state==='lunge'){walk(e.lx,e.ly,13);if(!e.did&&d<1.5){e.did=true;hurtPlayer(e.atk*1.2,e.x,e.y)}e.st-=dt;if(e.st<=0){e.state='rec';e.st=.9}}
      else if(e.state==='swind'){e.st-=dt;if(e.st<=0){e.state='rec';e.st=.5;burst(e.x,e.y,18,'#ff7a7a',{sp:4,glow:1})}}
      else if(e.state==='rec'){e.st-=dt;if(e.st<=0){e.state='chase';e.cd=rnd(1.8,2.8)}}break;
    case'wisp':
      if(e.state==='chase'){const s=e.ph>3?1:-1;if(d<3.8)walk(-nx,-ny,e.spd);else if(d>6.5)walk(nx,ny,e.spd);else walk(-ny*s,nx*s,e.spd*.6);
        if(e.cd<=0&&d<9){e.state='wind';e.st=.45}}
      else if(e.state==='wind'){e.st-=dt;e.face={x:nx,y:ny};if(e.st<=0){shoot('e',e.x,e.y,Math.atan2(P.y+P.vy*.25-e.y,P.x+P.vx*.25-e.x),6.5,e.atk,{col:'#c8b8ff',r:.2,life:2.5});Snd.p('magic');e.state='rec';e.st=.35}}
      else if(e.state==='rec'){e.st-=dt;if(e.st<=0){e.state='chase';e.cd=rnd(1.6,2.6);e.ph=rnd(6)}}break;
  }
}
function bossEnd(e,cd){e.pat=null;e.cd=cd/Math.pow(BOSS_K.grow,(e.phase||1)-1)}
function updBoss(e,dt,m,P,d,nx,ny){
  if(!e.wake){if(d<12&&!P.dead){e.wake=true;e.wakeT=0;Snd.p('boss');Snd.setMood('boss');shake(12);toast(ENEMIES[e.type].n+' desperta!','boss');showBossBar(true)}return}
  e.wakeT+=dt;if(e.wakeT<1.7){if(Math.random()<.5)burst(e.x,e.y,2,'#5fe3ff',{sp:3,glow:1});return}
  const ratio=e.hp/e.maxhp,ph=ratio>.66?1:ratio>.33?2:3;
  if(ph!==e.lastPhase){if(e.lastPhase){toast(ph===2?`${ENEMIES[e.type].n} libera o poder acumulado!`:`${ENEMIES[e.type].n} entra em fúria!`,'boss');ring(e.x,e.y,'#ff9a4a',7,{life:.9});burst(e.x,e.y,80,'#ff9a4a',{sp:7,glow:1,size:3.5});shake(12);Snd.p('boss');e.pat=null;e.cd=1.2}e.lastPhase=ph}
  if(ph!==e.phase)e.atk=Math.round((e.atkBase||e.atk)*Math.pow(BOSS_K.grow,ph-1));
  e.phase=ph;e.cd-=dt;
  if(d<e.r+.45)hurtPlayer(e.atk*.55,e.x,e.y);
  if(!e.pat){
    e.face={x:nx,y:ny};
    if(e.cd>0){if(d>6){const w=bossDir(m,e,P);moveEnt(m,e,w.x*2.4*dt,w.y*2.4*dt)}else if(d<3.2)moveEnt(m,e,-nx*1.2*dt,-ny*1.2*dt);return}
    const esc=e.type==='escarlate';
    const pool=BP[e.type]?BP[e.type][ph-1].slice():esc?['lance','cleave','charge']:['ring','slam','charge','sweep'];
    if(!BP[e.type]){if(ph>=2)pool.push(...(esc?['cleave','rain','lance']:['rain','summon','rain']));
    if(ph>=3)pool.push(...(esc?['charge','cleave']:['spiral','spiral']))}
    let pt=pick(pool);if(pt===e.last)pt=pick(pool);if(pt==='summon'&&enemyAlive(m).filter(x=>!x.boss).length>=3)pt='rain';
    e.pat=pt;e.last=pt;e.pst=0;e.pn=0;e.did=false;return;
  }
  e.pst+=dt;
  switch(e.pat){
    case'ring':{const T=ph>=2?[.7,1.25,1.8]:[.7,1.3];if(e.pn<T.length&&e.pst>=T[e.pn]){const N=ph===1?12:ph===2?16:20,off=e.pn*(TAU/N/2);for(let i=0;i<N;i++)shoot('e',e.x,e.y,i/N*TAU+off,5,e.atk*.7,{col:'#9fe8ff',r:.25,life:3.4});Snd.p('magic');ring(e.x,e.y,'#9fe8ff',2,{life:.4});e.pn++}
      if(e.pst>T[T.length-1]+.7)bossEnd(e,1.1);break}
    case'slam':{if(!e.did){e.did=true;telegraph(e.x,e.y,3.8,1.05,e.atk*1.5,{src:e,col:'#ff6a4a',after:()=>{if(ph>=2){for(let i=0;i<10;i++)shoot('e',e.x,e.y,i/10*TAU,4.5,e.atk*.6,{col:'#ffb36a',life:2.6})}}})}if(e.pst>1.8)bossEnd(e,1);break}
    case'charge':{if(e.pst<.85){e.cx=nx;e.cy=ny;if(!e.did&&e.pst<.1)Snd.p('tele')}else if(e.pst<1.4){if(!canStand(m,e.x+e.cx*.4,e.y+e.cy*.4,e.r*.8)){e.pst=1.4;shake(10);burst(e.x,e.y,20,'#9fe8ff',{sp:5})}else moveEnt(m,e,e.cx*15*dt,e.cy*15*dt);
        if(Math.random()<.8)G.parts.push({x:e.x,y:e.y,z:.6,vx:0,vy:0,vz:0,life:.4,t:0,col:'#5fe3ff',size:9,g:0,glow:1});
        if(!e.did&&d<e.r+.7){e.did=true;hurtPlayer(e.atk*1.4,e.x,e.y)}}
      else if(e.pst>2.3)bossEnd(e,.8);break}
    case'rain':{if(e.pn===0&&e.pst>.15){e.pn=1;const n=ph>=3?8:6;for(let i=0;i<n;i++){const a=rnd(TAU),r=i===0?0:rnd(1,5);const x=clamp(P.x+Math.cos(a)*r+(i===0?P.vx*.5:0),3,m.w-3),y=clamp(P.y+Math.sin(a)*r+(i===0?P.vy*.5:0),3,m.h-3);telegraph(x,y,1.6,1.1+i*.13,e.atk,{col:'#ff4d63'})}}
      if(e.pst>2.6)bossEnd(e,.8);break}
    case'summon':{if(!e.did&&e.pst>.6){e.did=true;for(let k=0;k<2;k++){const a=k*Math.PI+rnd(1),w=mkEnemy('wisp',clamp(e.x+Math.cos(a)*2.6,3,m.w-3),clamp(e.y+Math.sin(a)*2.6,3,m.h-3),6);w.state='chase';m.ents.push(w);burst(w.x,w.y,20,'#b8a8ff',{sp:4,glow:1})}Snd.p('magic')}if(e.pst>1.4)bossEnd(e,1);break}
    case'lance':{const T=ph>=2?[.5,1.4]:[.5];if(e.pn<T.length&&e.pst>=T[e.pn]){e.pn++;const base=Math.atan2(P.y-e.y,P.x-e.x);for(let k=-2;k<=2;k++)shoot('e',e.x,e.y,base+k*.2,7.5,e.atk*.55,{col:'#ff8a9a',r:.24,life:2.4});Snd.p('magic')}
      if(e.pst>T[T.length-1]+.6)bossEnd(e,.9);break}
    case'cleave':{const T=ph>=2?[.3,1.1,1.9]:[.3,1.3];if(e.pn<T.length&&e.pst>=T[e.pn]){e.pn++;telegraph(P.x+P.vx*.2,P.y+P.vy*.2,1.5,.7,e.atk*1.1,{col:'#ff5d6c'})}
      if(e.pst>T[T.length-1]+1)bossEnd(e,1);break}
    case'sweep':{e.ang=(e.ang||0)+dt*3.2;const n=Math.floor(e.pst*9);if(n>e.pn){e.pn=n;for(let a=0;a<3;a++)shoot('e',e.x,e.y,e.ang+a*TAU/3,5.2,e.atk*.5,{col:'#5fe3ff',life:3,r:.22});if(n%2)Snd.p('magic')}if(e.pst>2.8)bossEnd(e,1);break}
    case'warp':{if(e.pn===0&&e.pst>=.6){e.pn=1;const a=rnd(TAU),tx=clamp(P.x+Math.cos(a)*3.5,3,m.w-3),ty=clamp(P.y+Math.sin(a)*3.5,3,m.h-3);burst(e.x,e.y,30,'#b48cff',{sp:5,glow:1});if(!solid(m,tx,ty)){e.x=tx;e.y=ty}burst(e.x,e.y,30,'#b48cff',{sp:5,glow:1});Snd.p('tele')}
      if(e.pn===1&&e.pst>=1){e.pn=2;for(let i=0;i<12;i++)shoot('e',e.x,e.y,i/12*TAU,5,e.atk*.6,{col:'#c8a8ff',r:.24,life:3});ring(e.x,e.y,'#c8a8ff',3,{life:.5});Snd.p('magic')}
      if(e.pst>1.5)bossEnd(e,.9);break}
    case'meteor':{if(!e.did&&e.pst>.2){e.did=true;const n=ph>=2?4:3;for(let i=0;i<n;i++){const x=clamp(P.x+rnd(-3,3),3,m.w-3),y=clamp(P.y+rnd(-3,3),3,m.h-3);telegraph(x,y,1.5,1.1+i*.25,e.atk*1.1,{col:'#ff6a3a'})}
        for(let i=-2;i<=2;i++)shoot('e',e.x,e.y,Math.atan2(ny,nx)+i*.18,6,e.atk*.5,{col:'#ffb03a',r:.26,life:2.6});Snd.p('magic')}
      if(e.pst>2.2)bossEnd(e,.9);break}
    case'frost':{if(e.pn===0&&e.pst>=.5){e.pn=1;for(let i=-2;i<=2;i++)shoot('e',e.x,e.y,Math.atan2(P.y-e.y,P.x-e.x)+i*.22,6.5,e.atk*.5,{col:'#9fefff',r:.22,life:2.6});Snd.p('magic')}
      if(e.pn===1&&e.pst>=1.2){e.pn=2;for(let i=0;i<8;i++)shoot('e',e.x,e.y,i/8*TAU+.2,3.4,e.atk*.4,{col:'#cfffff',r:.2,life:4});ring(e.x,e.y,'#9fefff',3.4,{life:.6});Snd.p('magic')}
      if(e.pst>2.1)bossEnd(e,.9);break}
    case'tentacle':{if(!e.did&&e.pst>.2){e.did=true;for(let i=0;i<4;i++){const a=i/4*TAU+rnd(.4),x=clamp(P.x+Math.cos(a)*2.4,2.5,m.w-2.5),y=clamp(P.y+Math.sin(a)*2.4,2.5,m.h-2.5);telegraph(x,y,1.1,.9+i*.2,e.atk*.9,{col:'#c060ff'})}}
      if(e.pst>1.9)bossEnd(e,.9);break}
    case'spiral':{e.ang=(e.ang||0)+dt*2.4;const n=Math.floor(e.pst*8);if(n>e.pn){e.pn=n;shoot('e',e.x,e.y,e.ang,4.8,e.atk*.6,{col:'#ff9a4a',life:3.4,r:.22});shoot('e',e.x,e.y,e.ang+Math.PI,4.8,e.atk*.6,{col:'#ff9a4a',life:3.4,r:.22});if(n%2)Snd.p('magic')}if(e.pst>3.4)bossEnd(e,1);break}
  }
}
function updateProjs(dt){
  const m=G.map,P=G.player;
  for(let i=G.projs.length-1;i>=0;i--){
    const q=G.projs[i];q.t+=dt;q.life-=dt;let dead=q.life<=0;
    // teleguiado: gira suavemente em direção ao inimigo vivo mais próximo do Elian (ainda não atingido)
    if(q.homing&&!dead){let best=null,bd=q.homing;for(const e of m.ents){if(e.kind!=='enemy'||e.dead||q.hit.has(e))continue;const d=Math.hypot(e.x-q.x,e.y+hoff(e)-q.y);if(d<bd){bd=d;best=e}}
      if(best){const sp=Math.hypot(q.vx,q.vy),want=Math.atan2(best.y+hoff(best)-q.y,best.x-q.x),cur=Math.atan2(q.vy,q.vx);let df=want-cur;df=Math.atan2(Math.sin(df),Math.cos(df));const mx=dt*7;
        const na=cur+clamp(df,-mx,mx);q.vx=Math.cos(na)*sp;q.vy=Math.sin(na)*sp}}
    for(let s=0;s<2&&!dead;s++){q.x+=q.vx*dt/2;q.y+=q.vy*dt/2;
      // água não bloqueia magia: o projétil atravessa os tiles de água
      if(solid(m,q.x,q.y)&&!(m.tile[Math.floor(q.y)*m.w+Math.floor(q.x)]===TT.WATER)){dead=true;burst(q.x,q.y,8,q.col,{sp:3,glow:1})}
      else if(q.from==='p'){for(const e of m.ents){if(e.kind!=='enemy'||e.dead||q.hit.has(e))continue;if(Math.hypot(e.x-q.x,e.y+hoff(e)-q.y)<hrad(e)+q.r){q.hit.add(e);hurtEnemy(e,q.dmg,{crit:q.crit,fx:q.x-q.vx*.1,fy:q.y-q.vy*.1,kb:q.kb});burst(q.x,q.y,12,q.col,{sp:4,glow:1});if(q.pierce-->0)continue;dead=true;break}}}
      else if(!P.dead&&Math.hypot(P.x-q.x,P.y-q.y)<.28+q.r){if(hurtPlayer(q.dmg,q.x-q.vx*.1,q.y-q.vy*.1)||P.dashT>0){if(P.dashT<=0){dead=true;burst(q.x,q.y,10,q.col,{sp:3,glow:1})}}}
    }
    if(Math.random()<.6)G.parts.push({x:q.x,y:q.y,z:.5,vx:rnd(-.3,.3),vy:rnd(-.3,.3),vz:0,life:.3,t:0,col:q.col,size:q.r*14,g:0,glow:1});
    if(dead)G.projs.splice(i,1);
  }
}
function updateTele(dt){
  const P=G.player;
  for(let i=G.tele.length-1;i>=0;i--){const t=G.tele[i];t.t+=dt;if(t.src&&t.src.dead){G.tele.splice(i,1);continue}
    if(t.t>=t.dur){if(!P.dead&&Math.hypot(P.x-t.x,P.y-t.y)<t.r)hurtPlayer(t.dmg,t.x,t.y);
      burst(t.x,t.y,t.r*14,t.col,{sp:t.r*2.2,up:3,glow:1,size:3});ring(t.x,t.y,t.col,t.r,{life:.4});Snd.p('explode');shake(5+t.r);if(t.after)t.after();G.tele.splice(i,1)}}
}
function updateDrops(dt){
  const P=G.player;
  for(let i=G.drops.length-1;i>=0;i--){const d=G.drops[i];d.t+=dt;d.vz-=12*dt;d.z=Math.max(0,d.z+d.vz*dt);if(d.z===0&&d.vz<0)d.vz=d.vz<-2?-d.vz*.35:0;
    const dist=Math.hypot(P.x-d.x,P.y-d.y);
    if(d.t>.5&&dist<3&&!P.dead){d.x+=(P.x-d.x)/dist*9*dt;d.y+=(P.y-d.y)/dist*9*dt}
    if(d.t>.35&&dist<.75&&!P.dead){
      if(d.kind==='gold'){P.gold+=d.n;Snd.p('coin');floatText(P.x,P.y,'+'+d.n+' ◈','#ffd34a');refreshHud();}
      else if(d.kind==='orb'){P.eth=Math.min(P.st.eth,P.eth+d.n);Snd.p('pickup');floatText(P.x,P.y,'+'+d.n+' Éter','#7fe8ff')}
      else if(d.kind==='hp'){healP(d.n);Snd.p('pickup')}
      else if(d.kind==='item'){if(!invAdd(d.id,d.n))continue;const it=ITEMS[d.id];Snd.p('pickup');floatText(P.x,P.y,'+ '+it.n,RARITY[it.r].c);if(it.r>=2)toast(`Obteve: ${it.n}`,'loot');checkQuests();refreshHud();if(G.uiOpen)renderPanels()}
      burst(d.x,d.y,6,'#fff',{sp:2,up:2,glow:1,size:2});G.drops.splice(i,1);continue}
    if(d.t>90)G.drops.splice(i,1);}
}
function updateFx(dt){
  for(let i=G.parts.length-1;i>=0;i--){const p=G.parts[i];p.t+=dt;if(p.t>=p.life){G.parts.splice(i,1);continue}
    if(p.ring){p.r=lerp(.2,p.rmax,Math.min(1,p.t/p.life));continue}
    p.x+=p.vx*dt;p.y+=p.vy*dt;p.vz-=p.g*dt;p.z=Math.max(0,p.z+p.vz*dt);if(p.z===0&&p.vz<0)p.vz*=-.3;p.vx*=1-1.5*dt;p.vy*=1-1.5*dt}
  for(let i=G.texts.length-1;i>=0;i--){const t=G.texts[i];t.t+=dt;t.z+=dt*1.3;if(t.t>=t.life)G.texts.splice(i,1)}
  for(let i=G.bolts.length-1;i>=0;i--){G.bolts[i].t+=dt;if(G.bolts[i].t>=G.bolts[i].life)G.bolts.splice(i,1)}
  // motes ambientes
  const P=G.player,want=Math.round(46*G.settings.particles);
  while(G.motes.length<want)G.motes.push({x:P.x+rnd(-16,16),y:P.y+rnd(-16,16),z:rnd(.2,2.4),ph:rnd(TAU),s:rnd(.4,1.1)});
  for(const m of G.motes){m.x+=Math.sin(G.t*.4+m.ph)*.25*dt;m.y+=Math.cos(G.t*.35+m.ph)*.25*dt;m.z+=Math.sin(G.t*.5+m.ph)*.2*dt;if(Math.hypot(m.x-P.x,m.y-P.y)>18){m.x=P.x+rnd(-14,14);m.y=P.y+rnd(-14,14)}}
}

/* ============ INTERAÇÃO / PORTAIS ============ */
function findNearby(){
  const p=G.player,m=G.map;let best=null,bd=2.0;
  for(const n of m.npcs){const d=Math.hypot(n.x-p.x,n.y-p.y);if(d<bd){bd=d;best={type:'npc',ref:n,label:n.id==='altar'?'Orar no Altar de Éter':'Falar com '+n.name.split(',')[0]}}}
  for(const pr of m.props){if(!pr.dyn||pr.dyn==='brazier')continue;const d=Math.hypot(pr.x+.5-p.x,pr.y+.5-p.y);if(d<Math.min(bd,1.7)){
    if(pr.dyn==='chest'&&!G.flags.chests[pr.key]){bd=d;best={type:'chest',ref:pr,label:'Abrir baú'}}
    if(pr.dyn==='node'&&pr.cool<=0){bd=d;best={type:'node',ref:pr,label:'Colher Fragmento de Éter'}}
    if(pr.dyn==='puzzle'&&!(G.flags.pz&&G.flags.pz[pr.key])){bd=d;best={type:'puzzle',ref:pr,label:'Ativar Cristal Ressonante'}}}}
  G.nearby=best;
}
function doInteract(){
  const nb=G.nearby;if(!nb||G.dialog)return;const p=G.player;
  if(nb.type==='npc')openNpc(nb.ref);
  else if(nb.type==='chest'){const pr=nb.ref;G.flags.chests[pr.key]=true;pr.v=1;Snd.p('open');burst(pr.x+.5,pr.y+.5,30,'#9ff',{sp:4,up:4,glow:1});
    const tier=TIER[G.mapId]||4,gold=rint(25,60)*tier;dropGold(pr.x+.5,pr.y+1,gold);
    const pool=Object.keys(ITEMS).filter(k=>['weapon','armor','amulet'].includes(ITEMS[k].t)&&ITEMS[k].r>=1&&ITEMS[k].r<=tier);
    if(Math.random()<.55&&pool.length)dropItem(pr.x+.5,pr.y+1,pick(pool),1);
    dropItem(pr.x+.5,pr.y+1,pick(['pot_hp','pot_et','pot_hp','pot_et2','pot_hp2']),rint(1,2));if(Math.random()<.5)dropItem(pr.x+.5,pr.y+1,'crystal',rint(1,3));
    toast('Baú aberto!','loot');shake(3)}
  else if(nb.type==='puzzle')tryPuzzle(nb.ref);
  else if(nb.type==='node'){const pr=nb.ref;pr.cool=80;pr.blk=false;G.map.blk[pr.y*G.map.w+pr.x]=0;Snd.p('harvest');burst(pr.x+.5,pr.y+.5,26,'#6ff6ff',{sp:4,up:4,glow:1});
    invAdd('frag',1);floatText(p.x,p.y,'+ Fragmento de Éter','#7ff6ff',{big:1});if(Math.random()<.35)dropItem(pr.x+.5,pr.y+1,'crystal',1);
    checkQuests();refreshHud();if(G.uiOpen)renderPanels()}
}
function updatePortals(dt){
  const p=G.player,m=G.map;let near=null;
  for(const po of m.portals){if(Math.hypot(po.x+.5-p.x,po.y+.5-p.y)<1.2){near=po;break}}
  if(near&&!p.dead&&!G.fade){
    if(near.req&&!(G.quests[near.req]&&G.quests[near.req].s==='done')){G.portalHold=0;if(G.t-(G.portalMsg||-9)>3.5){G.portalMsg=G.t;toast(`O portal está selado. Conclua: ${QUESTS[near.req].n}`,'warn');Snd.p('error')}}
    else{G.portalHold+=dt;if(G.portalHold>.7){G.portalHold=0;Snd.p('portal');goMap(near.to,G.mapId)}}
  }else G.portalHold=Math.max(0,G.portalHold-dt*2);
}
function fadeTo(cb){if(G.fade)return;G.fade={t:0,dir:1,cb}}
function goMap(id,from,respawn){
  fadeTo(()=>{swapMap(id,from,respawn)});
}
function swapMap(id,from,respawn){
  const m=getMap(id),p=G.player;G.map=m;G.mapId=id;placeNpcs(m);
  if(!(id==='sanctum'&&G.flags.boss))spawnEnemies(m);else m.ents=m.ents.filter(e=>e.kind!=='enemy');
  G.bossEnt=m.ents.find(e=>e.boss)||null;showBossBar(false);
  m.props.forEach(pr=>{if(pr.dyn==='chest')pr.v=G.flags.chests[pr.key]?1:0});
  let sx=m.cfg.spawn[0]+.5,sy=m.cfg.spawn[1]+.5;
  if(id==='hub'&&from&&!respawn){const po=m.portals.find(q=>q.to===from);if(po){const dx=m.w/2-po.x,dy=m.h/2-po.y,l=Math.hypot(dx,dy);sx=po.x+.5+dx/l*3;sy=po.y+.5+dy/l*3}}
  p.x=sx;p.y=sy;p.vx=p.vy=0;p.swing=null;
  G.projs.length=0;G.tele.length=0;G.drops.length=0;G.parts.length=0;G.texts.length=0;G.bolts.length=0;G.portalHold=0;
  const[csx,csy]=toS(p.x,p.y);G.cam.x=csx;G.cam.y=csy-14;
  Snd.setMood(m.cfg.mood);G.zoneT=0;showZone(m.cfg.name,m.cfg.sub);buildMinimap(m);
  questEvent('visit',id);
  if(!G.flags.seen[id]){G.flags.seen[id]=1}
  autosave(true);
}
function updateCamera(dt,real){
  const c=G.cam,p=G.player,m=G.map;
  const baseZ=clamp(Math.min(VW/1049,VH/590),.55,1.9);/* 1280x720 → 1.22, celular em pé → menor zoom para caber mais mundo */
  c.wz=clamp(c.wz-Input.wheel*.06,.7,1.4);
  let tz=baseZ*c.wz;
  if(G.settings.zoomauto){if(G.combat)tz*=G.bossEnt&&G.bossEnt.wake?.82:.9;if(G.dialog)tz*=1.2}
  c.z=lerp(c.z,tz,1-Math.exp(-2.2*real));
  const[sx,sy]=toS(p.x+p.vx*.12,p.y+p.vy*.12);
  const k=1-Math.exp(-7*real);c.x=lerp(c.x,sx,k);c.y=lerp(c.y,sy-14,k);const hw2=VW/(2*c.z),hh2=VH/(2*c.z),mw=m.w*TPX,mh=m.h*TPY;c.x=mw<=2*hw2?mw/2:clamp(c.x,hw2,mw-hw2);c.y=mh<=2*hh2?mh/2:clamp(c.y,hh2,mh-hh2);
  c.shake=Math.max(0,c.shake-real*22);
}
function updateGame(dt,real){
  const m=G.map,P=G.player;
  G.t+=real;G.playtime+=real;
  // fade
  if(G.fade){const f=G.fade;f.t+=real*f.dir/.4;if(f.dir>0&&f.t>=1){f.t=1;f.dir=-1;f.cb&&f.cb()}else if(f.dir<0&&f.t<=0){G.fade=null}}
  if(G.flashRed>0)G.flashRed-=real;
  if(G.paused||G.uiOpen==='pause'){updateCamera(0,real);return}
  const lockSim=G.dialog||G.uiOpen;
  const sdt=lockSim?0:dt;
  updatePlayer(sdt);
  G.combat=false;
  for(const e of m.ents){if(e.kind!=='enemy')continue;updEnemy(e,sdt,m,P);if(!e.dead&&(e.state!=='idle'&&!(e.boss&&!e.wake)))G.combat=true}
  m.ents=m.ents.filter(e=>!(e.dead&&e.dt>.7));
  if(!lockSim){updateProjs(dt);updateTele(dt);updateDrops(dt);updatePortals(dt);findNearby();
    for(const pr of m.props)if(pr.dyn==='node'){if(pr.cool>0)pr.cool-=dt;
      // o cristal volta a bloquear quando reaparece, desde que ninguém esteja em cima dele
      if(pr.cool<=0&&!pr.blk&&Math.hypot(G.player.x-(pr.x+.5),G.player.y-(pr.y+.5))>1.2){pr.blk=true;m.blk[pr.y*m.w+pr.x]=1}}
    G.autosave-=real;if(G.autosave<=0){G.autosave=60;autosave(true)}
    if(Math.floor(G.t*2)!==G._cq){G._cq=Math.floor(G.t*2);checkQuests()}}
  updateFx(dt);
  Snd.tgtTension=G.combat?(G.bossEnt&&G.bossEnt.wake&&!G.bossEnt.dead?1:.65):0;
  if(G.bossEnt&&G.bossEnt.wake&&!G.bossEnt.dead)updateBossBar();else if(G.bossEnt&&G.bossEnt.dead)showBossBar(false);
  if(Input.hit('use')&&!lockSim)doInteract();
  updateCamera(dt,real);
  if(Math.floor(G.t*10)!==G._hud){G._hud=Math.floor(G.t*10);refreshHud()}
}

/* ============ SAVE ============ */
function hasSave(){try{const s=Store.get(SAVE_KEY);return s?JSON.parse(s):null}catch(e){return null}}
function saveGame(){
  const p=G.player;if(!p)return false;
  const data={v:1,time:Date.now(),map:G.mapId,player:{lvl:p.lvl,evo:p.evo||0,xp:p.xp,pts:p.pts,at:p.at,gold:p.gold,inv:p.inv,eq:p.eq,hp:p.hp,eth:p.eth},quests:G.quests,flags:G.flags,play:G.playtime,kills:G.kills};
  return Store.set(SAVE_KEY,JSON.stringify(data));
}
function autosave(silent){const ok=saveGame();if(!silent)toast(ok?'Progresso salvo.':'Salvo apenas nesta sessão (armazenamento do navegador indisponível).',ok?'':'warn');showSaveIcon()}
function newGame(){
  G.player=newPlayer();G.quests={};G.flags={chests:{},boss:false,seen:{}};G.maps={};G.playtime=0;G.kills=0;G.ending=false;G.fade=null;G.dialog=null;G.uiOpen=null;G.paused=false;
  swapMap('hub',null);G.player.invT=1.5;
}
function loadGame(){
  const s=hasSave();if(!s)return false;
  G.player=newPlayer();const p=G.player,sp=s.player;Object.assign(p,{lvl:sp.lvl,evo:sp.evo||0,xp:sp.xp,pts:sp.pts,at:sp.at,gold:sp.gold,inv:sp.inv,eq:sp.eq});computeStats(p);p.hp=clamp(sp.hp||p.st.hp,1,p.st.hp);p.eth=Math.min(sp.eth||p.st.eth,p.st.eth);
  G.quests=s.quests||{};G.flags=Object.assign({chests:{},boss:false,seen:{}},s.flags);G.maps={};G.playtime=s.play||0;G.kills=s.kills||0;G.ending=false;G.fade=null;G.dialog=null;G.uiOpen=null;G.paused=false;
  swapMap(s.map&&MAPS[s.map]&&s.map!=='sanctum'?s.map:'hub',null);G.player.invT=1.5;checkQuests();return true;
}
function loadSettings(){try{const s=Store.get(SET_KEY);if(s){const o=JSON.parse(s);Object.assign(G.settings,o.s||{});Object.assign(Snd.vol,o.v||{})}}catch(e){}}
function saveSettings(){Store.set(SET_KEY,JSON.stringify({s:G.settings,v:Snd.vol}))}

/* ============ RENDER ============ */
let CV,CTX,LC,LCTX;
function resize(){
  DPR=Math.min(window.devicePixelRatio||1,2);VW=innerWidth;VH=innerHeight;
  [$('#bg'),$('#game')].forEach(c=>{c.width=Math.round(VW*DPR);c.height=Math.round(VH*DPR)});
  LC.width=Math.ceil(VW/2);LC.height=Math.ceil(VH/2);
}
const sdir=f=>{const x=f.x,y=f.y*.71,l=Math.hypot(x,y)||1;return{x:x/l,y:y/l}};
const ell=(c,x,y,rx,ry,f)=>{c.fillStyle=f;c.beginPath();c.ellipse(x,y,rx,ry,0,0,TAU);c.fill()};
function shadowAt(c,r,a=.4){ell(c,0,1,r*34,r*19,`rgba(0,0,0,${a})`)}

/* ---- Herói ---- */
const EVO_COL=['#7ff6ff','#c47dff','#ffb84a'];
/* aura da evolução do herói: brilho no chão e partículas girando, mais fortes a cada etapa */
function evoAura(S,bx,by,evo,t){
  if(!evo)return;const col=EVO_COL[evo-1],n=6+evo*3,pulse=.75+.25*Math.sin(t*3);
  const g=S.createRadialGradient(bx,by,2,bx,by,18+evo*4);g.addColorStop(0,col);g.addColorStop(1,'rgba(0,0,0,0)');
  S.save();S.globalAlpha=.42*pulse;S.fillStyle=g;S.beginPath();S.ellipse(bx,by,18+evo*4,7+evo*1.5,0,0,TAU);S.fill();
  S.fillStyle=col;
  for(let i=0;i<n;i++){const a=t*(.8+evo*.35)+i/n*TAU,r=16+evo*2+Math.sin(t*3+i)*2.5,x=bx+Math.cos(a)*r,y=by-22+Math.sin(a)*r*.45+Math.sin(t*2+i)*2;
    S.globalAlpha=.75+.25*Math.sin(t*4+i);S.fillRect(Math.round(x),Math.round(y),3,3)}
  S.restore();
}
/* ---- seta da missão: aparece por 5 s a cada 10 s, apontando para o próximo objetivo ---- */
const QMAP={escarlate:'bosque',arquiteto:'torre',boss:'sanctum',knight:'bosque',slime:'forest',wisp:'forest',skel:'cave',golem:'cave',rei:'antiga',dragao:'vulcao',gelo:'gelo',devorador:'abismo',espectro:'antiga',lobo:'antiga',cultista:'vulcao',goblin:'vulcao',mago:'gelo',aranha:'abismo'};
function questTarget(){
  const m=G.map;const id=QUEST_ORDER.find(k=>['active','ready','avail'].includes(qs(k)));if(!id)return null;
  const q=QUESTS[id],o=q.obj.find((ob,i)=>objCount(id,i)<ob.n)||q.obj[0],st=qs(id),toPortal=mid=>m.portals.find(po=>po.to===mid);
  // missão pronta ou ainda não aceita: a seta aponta para quem entrega/recebe a missão
  if(st!=='active'){const who=st==='ready'?q.turn:q.giver,npc=m.npcs.find(n=>n.id===who);if(npc)return{x:npc.x,y:npc.y};const po=toPortal('hub');return po?{x:po.x+.5,y:po.y+.5}:null}
  if(o&&o.k==='visit'&&o.map!==m.id){const po=toPortal(o.map);return po?{x:po.x+.5,y:po.y+.5}:null}
  if(o&&o.k==='puzzle'){const pr=m.props.find(p=>p.dyn==='puzzle'&&p.key===o.pid);if(pr)return{x:pr.x+.5,y:pr.y+.5};const po=toPortal(o.map);return po?{x:po.x+.5,y:po.y+.5}:null}
  if(o&&o.k==='boss'){const e=m.ents.find(x=>x.type===o.bt&&!x.dead);if(e)return{x:e.x,y:e.y};const mid=QMAP[o.bt];if(mid&&mid!==m.id){const po=toPortal(mid);return po?{x:po.x+.5,y:po.y+.5}:null}return null}
  if(o&&o.k==='kill'){let best=null,bd=1e9;for(const e of m.ents){if(e.kind!=='enemy'||e.dead||!o.types.includes(e.type))continue;const d=Math.hypot(e.x-G.player.x,e.y-G.player.y);if(d<bd){bd=d;best=e}}if(best)return{x:best.x,y:best.y};const mid=QMAP[o.types[0]];if(mid&&mid!==m.id){const po=toPortal(mid);return po?{x:po.x+.5,y:po.y+.5}:null}return null}
  const npc=m.npcs.find(n=>n.id===q.turn||n.id===q.giver);if(npc)return{x:npc.x,y:npc.y};
  const po=toPortal('hub');return po?{x:po.x+.5,y:po.y+.5}:null;
}
function questArrow(S,bx,by,t){
  if(G.state!=='play'||G.uiOpen||(G.t%10)>=5)return;
  const tg=questTarget();if(!tg)return;
  const[sx,sy]=toS(tg.x,tg.y),tx=sx/AP-OX,ty=sy/AP-OY,ox=bx,oy=by-22;
  const dx=tx-ox,dy=ty-oy,d=Math.hypot(dx,dy);if(d<4)return;
  const ux=dx/d,uy=dy/d,fade=Math.min(1,(5-(G.t%10))/.4,(G.t%10)/.3),bob=Math.sin(t*6)*2;
  const px=ox+ux*(34+bob),py=oy+uy*(34+bob);
  S.save();S.globalAlpha=.9*fade;S.translate(px,py);S.rotate(Math.atan2(uy,ux));
  S.fillStyle='#0a1420';S.beginPath();S.moveTo(8,0);S.lineTo(-6,-7);S.lineTo(-3,0);S.lineTo(-6,7);S.closePath();S.fill();
  S.fillStyle='#ffd34a';S.beginPath();S.moveTo(7,0);S.lineTo(-5,-5.5);S.lineTo(-2.5,0);S.lineTo(-5,5.5);S.closePath();S.fill();
  S.restore();
}function drawHero(c,p,t){
  const f=sdir(p.face),dir=f.x>=0?1:-1,back=f.y<-.3,ph=p.anim*11,mv=p.moving&&p.dashT<=0;
  const bob=mv?Math.abs(Math.sin(ph))*2.2:Math.sin(t*2.2)*.7;
  shadowAt(c,.34);

  if(p.invT>0&&Math.floor(t*24)%2===0)c.globalAlpha=.55;
  if(p.shield>0){const g=c.createRadialGradient(0,-24,8,0,-24,32);g.addColorStop(0,'rgba(255,224,138,0)');g.addColorStop(.8,'rgba(255,224,138,.16)');g.addColorStop(1,`rgba(255,224,138,${.5+Math.sin(t*6)*.15})`);c.fillStyle=g;c.beginPath();c.arc(0,-24,32,0,TAU);c.fill()}
  c.save();c.scale(dir,1);
  const lean=p.dashT>0?6:(mv?1.5:0);c.translate(lean,0);
  // capa
  c.fillStyle='#0b2b3a';c.beginPath();c.moveTo(-5,-36-bob);c.quadraticCurveTo(-15-Math.sin(t*4)*2,-18,-12-(mv?4:0),-1);c.lineTo(3,-3);c.lineTo(2,-34-bob);c.fill();
  c.fillStyle='#1c6a80';c.beginPath();c.moveTo(-4,-35-bob);c.quadraticCurveTo(-11,-18,-9-(mv?3:0),-3);c.lineTo(-1,-4);c.closePath();c.globalAlpha*=.6;c.fill();c.globalAlpha=p.invT>0&&Math.floor(t*24)%2===0?.55:1;
  // pernas
  const l1=mv?Math.sin(ph)*5:0,l2=mv?-Math.sin(ph)*5:0;c.fillStyle='#10202a';c.fillRect(-4+l1*.3,-12,4,12-Math.max(0,-l1)*.3);c.fillRect(1+l2*.3,-12,4,12-Math.max(0,-l2)*.3);c.fillStyle='#2a4452';c.fillRect(-4+l1*.3,-3,5,3);c.fillRect(1+l2*.3,-3,5,3);
  // torso
  const tg=c.createLinearGradient(-8,0,8,0);tg.addColorStop(0,'#1b4b60');tg.addColorStop(.6,'#2f7f98');tg.addColorStop(1,'#14394a');c.fillStyle=tg;
  c.beginPath();c.moveTo(-7,-14);c.lineTo(-6,-35-bob);c.lineTo(6,-35-bob);c.lineTo(8,-14);c.closePath();c.fill();
  c.fillStyle='#d9b45a';c.fillRect(-7,-20-bob*.5,14,2.5);c.shadowColor='#5fe3ff';c.shadowBlur=6;c.fillStyle='#8ff3ff';c.fillRect(-1.5,-28-bob,3,5);c.shadowBlur=0;
  // cabeça/capuz
  c.fillStyle='#143444';c.beginPath();c.arc(0,-41-bob,8.5,0,TAU);c.fill();c.fillStyle='#0b2230';c.beginPath();c.arc(1.5,-41-bob,6,0,TAU);c.fill();
  if(!back){c.shadowColor='#5fe3ff';c.shadowBlur=7;c.fillStyle='#bff9ff';c.fillRect(2.5,-42-bob,2.6,1.8);c.fillRect(-.6,-42-bob,2.2,1.8);c.shadowBlur=0}
  c.fillStyle='#1c5c74';c.beginPath();c.moveTo(-8,-41-bob);c.quadraticCurveTo(-2,-53-bob,8,-41-bob);c.quadraticCurveTo(0,-47-bob,-8,-41-bob);c.fill();
  c.restore();
  // espada
  const w=ITEMS[p.eq.weapon],col=w?RARITY[w.r].c:'#bcd';const hx=dir*(8+lean),hy=-24-bob;let ang=dir>0?1.15:Math.PI-1.15;
  const sw=p.swing;
  if(sw){const u=clamp(sw.t/sw.dur,0,1.1),sa=Math.atan2((Math.cos(sw.a)+Math.sin(sw.a))*.5,Math.cos(sw.a)-Math.sin(sw.a)),e=ease(Math.min(1,u*1.4)),sg=sw.step%2?-1:1;ang=sa+sg*lerp(-sw.arc*.5,sw.arc*.5,e)*(sw.step===2?1:.6)}
  else if(p.castT>0){ang=-1.2*dir+(dir<0?Math.PI*0:0)-.3;}
  c.save();c.translate(hx,hy);c.rotate(ang);c.fillStyle='#2b2118';c.fillRect(-3,-1.5,6,3);c.fillStyle='#d9b45a';c.fillRect(3,-3.5,2.5,7);
  c.shadowColor=col;c.shadowBlur=sw?14:6;const bg=c.createLinearGradient(5,0,26,0);bg.addColorStop(0,'#eaffff');bg.addColorStop(1,col);c.fillStyle=bg;c.beginPath();c.moveTo(5,-2);c.lineTo(24,-1);c.lineTo(28,0);c.lineTo(24,1);c.lineTo(5,2);c.fill();c.restore();
  c.globalAlpha=1;
}
function drawSwing(c,p){
  const s=p.swing;if(!s)return;const u=clamp(s.t/(s.dur+.1),0,1);if(u>=1)return;
  const e=ease(Math.min(1,u*1.5)),sg=s.step%2?-1:1,a0=s.a-sg*s.arc/2,a1=s.a+sg*s.arc/2,cur=lerp(a0,a1,e),N=22;
  const pts=[];for(let i=0;i<=N;i++){const a=lerp(a0,cur,i/N),r=s.rad*(.78+.22*(i/N)),[x,y]=toS(Math.cos(a)*r,Math.sin(a)*r);pts.push([x,y-16])}
  c.save();c.translate(...toS(p.x,p.y));c.lineCap='round';c.globalCompositeOperation='lighter';
  for(let pass=0;pass<3;pass++){c.beginPath();pts.forEach((q,i)=>i?c.lineTo(q[0],q[1]):c.moveTo(q[0],q[1]));c.strokeStyle=['rgba(80,200,255,.25)','rgba(150,235,255,.5)','rgba(255,255,255,.9)'][pass];c.lineWidth=[16,9,3][pass]*(1-u*.7);c.stroke()}
  c.restore();
}

/* ---- Inimigos ---- */
function drawEnemy(c,e,t){
  const D=ENEMIES[e.type],fl=e.flash>0,f=sdir(e.face),dir=f.x>=0?1:-1;
  let a=1;if(e.dead){a=clamp(1-e.dt/.6,0,1);c.globalAlpha=a}
  const wind=e.state==='wind',atk=e.state==='atk';
  const K=(col)=>fl?'#fff':col;
  switch(e.type){
    case'slime':{shadowAt(c,.4);const hop=Math.max(0,Math.sin(e.t*5.5)),sq=e.state==='chase'?1+.14*hop:1+Math.sin(e.t*3)*.04;const rise=e.state==='chase'?hop*7:0,w=17*sq*(wind?1.15:1),h=14/sq*(wind?.8:1);
      c.save();c.translate(0,-rise);const g=c.createRadialGradient(-3,-h*.9,2,0,-h*.5,w*1.1);g.addColorStop(0,K('rgba(200,255,250,.95)'));g.addColorStop(.55,K('rgba(60,210,200,.85)'));g.addColorStop(1,K('rgba(10,110,130,.9)'));
      c.fillStyle=g;c.beginPath();c.moveTo(-w,0);c.bezierCurveTo(-w,-h*1.5,w,-h*1.5,w,0);c.quadraticCurveTo(0,4,-w,0);c.fill();
      c.shadowColor=wind?'#ff6a4a':'#4fe3d8';c.shadowBlur=10;c.fillStyle=K(wind?'#ffb08a':'#d9fffb');[[-8,-14,5],[6,-16,6]].forEach(([x,y,s])=>{c.beginPath();c.moveTo(x-s*.5,y+4);c.lineTo(x,y-s*1.2);c.lineTo(x+s*.5,y+4);c.fill()});c.shadowBlur=0;
      c.fillStyle='#06303a';c.fillRect(dir*4-3,-h*.7,2.5,4);c.fillRect(dir*4+2,-h*.7,2.5,4);if(wind){c.strokeStyle='#ff6a4a';c.lineWidth=2;c.beginPath();c.ellipse(0,-h*.4,w+4,h*.9,0,0,TAU);c.stroke()}c.restore();break}
    case'wisp':{const z=30+Math.sin(e.t*3+e.ph)*4;ell(c,0,1,10,5,'rgba(0,0,0,.28)');c.save();c.translate(0,-z);c.globalCompositeOperation='lighter';
      for(let i=3;i>=1;i--){c.globalAlpha=a*.14*(4-i);ell(c,-f.x*i*5,f.y*i*3+i*3,7-i,7-i,K('#b8a8ff'))}c.globalAlpha=a;
      const g=c.createRadialGradient(0,0,0,0,0,wind?26:18);g.addColorStop(0,'rgba(255,255,255,1)');g.addColorStop(.3,wind?'rgba(255,170,120,.9)':'rgba(190,170,255,.85)');g.addColorStop(1,'rgba(120,90,255,0)');c.fillStyle=g;c.beginPath();c.arc(0,0,wind?26:18,0,TAU);c.fill();
      c.strokeStyle='rgba(230,220,255,.7)';c.lineWidth=1.4;c.beginPath();c.ellipse(0,0,13,5,e.t*2,0,TAU);c.stroke();c.restore();if(fl){c.fillStyle='#fff';c.beginPath();c.arc(0,-z,9,0,TAU);c.fill()}break}
    case'skel':{shadowAt(c,.34);c.save();c.scale(dir,1);const mv=e.state==='chase',ph=e.t*8,bob=mv?Math.abs(Math.sin(ph))*2:0,sw=atk?1:0;
      c.fillStyle=K('#aab8b4');const l=mv?Math.sin(ph)*3:0;c.fillRect(-4+l,-12,3,12);c.fillRect(1-l,-12,3,12);
      c.fillStyle=K('#14201f');c.fillRect(-6,-26-bob,12,14);c.fillStyle=K('#cfe0dc');for(let i=0;i<4;i++)c.fillRect(-5,-25+i*3.2-bob,10,1.6);c.fillRect(-1,-27-bob,2,16);
      c.fillStyle=K('#dfeae6');c.beginPath();c.arc(0,-33-bob,6.5,0,TAU);c.fill();c.fillRect(-4,-30-bob,8,5);c.fillStyle='#0a1416';c.fillRect(-4,-35-bob,3,3);c.fillRect(1,-35-bob,3,3);
      c.shadowColor=wind?'#ff6a4a':'#5fe3ff';c.shadowBlur=7;c.fillStyle=wind?'#ff8a5a':'#8ff3ff';c.fillRect(-3,-34.5-bob,1.5,1.5);c.fillRect(2,-34.5-bob,1.5,1.5);c.shadowBlur=0;
      c.save();c.translate(6,-22-bob);c.rotate(wind?-2.2:atk?1.3:.4);c.fillStyle='#5a6c70';c.fillRect(0,-1.5,22,3);c.fillStyle='#caa24a';c.fillRect(-1,-3,3,6);c.restore();c.restore();break}
    case'golem':{shadowAt(c,.7);c.save();c.scale(dir,1);const mv=e.state==='chase',ph=e.t*3.5,bob=mv?Math.abs(Math.sin(ph))*2:0,arm=wind?-1.6:e.state==='rec'?.9:0;
      const rk=fl?'#fff':'#3a4a78';c.fillStyle=rk;c.fillRect(-14,-18,10,18);c.fillRect(4,-18,10,18);
      const tg=c.createLinearGradient(-18,0,18,0);tg.addColorStop(0,K('#2c3a66'));tg.addColorStop(.5,K('#5a74b8'));tg.addColorStop(1,K('#232e52'));c.fillStyle=tg;c.beginPath();c.moveTo(-20,-18-bob);c.lineTo(-16,-52-bob);c.lineTo(16,-52-bob);c.lineTo(20,-18-bob);c.closePath();c.fill();
      c.strokeStyle='rgba(0,0,0,.4)';c.lineWidth=1.2;c.stroke();c.shadowColor=wind?'#ff6a4a':'#6fe3ff';c.shadowBlur=14;c.fillStyle=wind?'#ff9a6a':'#9ff0ff';c.beginPath();c.moveTo(0,-44-bob);c.lineTo(6,-36-bob);c.lineTo(0,-28-bob);c.lineTo(-6,-36-bob);c.fill();c.shadowBlur=0;
      c.fillStyle=K('#47609e');c.beginPath();c.arc(0,-58-bob,9,0,TAU);c.fill();c.shadowColor='#6fe3ff';c.shadowBlur=8;c.fillStyle='#bff';c.fillRect(-4,-59-bob,8,2.4);c.shadowBlur=0;
      [-1,1].forEach(s=>{c.save();c.translate(s*20,-48-bob);c.rotate(s*(.25)+arm*s*-.5+(s>0?0:0));c.fillStyle=K('#34457d');c.fillRect(-6,0,12,26);c.fillStyle=K('#4a64a8');c.fillRect(-8,24,16,12);c.restore()});c.restore();break}
    case'boss':drawBoss(c,e,t,fl);break;
    default:if(NEWDRAW[e.type])NEWDRAW[e.type](c,e,t,fl);
  }
  c.globalAlpha=1;
  if(!e.dead&&!e.boss&&e.hp<e.maxhp){const w=30;c.fillStyle='rgba(0,0,0,.6)';c.fillRect(-w/2-1,-(e.type==='golem'?76:e.type==='wisp'?52:56)-1,w+2,5);c.fillStyle=e.hp/e.maxhp>.35?'#ff5d6c':'#ff9a4a';c.fillRect(-w/2,-(e.type==='golem'?76:e.type==='wisp'?52:56),w*e.hp/e.maxhp,3)}
}
function drawBoss(c,e,t,fl){
  const ph=e.phase||1,tint=ph===1?['#5fe3ff','#2a5a7c','#1b3a54']:ph===2?['#ffb36a','#7c4a2a','#54301b']:['#ff5d6c','#7c2a3a','#541b28'];const K=x=>fl?'#fff':x;
  const wk=e.wake?Math.min(1,(e.wakeT||0)/1.6):0;shadowAt(c,1.1,.5);
  const bob=Math.sin(t*1.8)*3,sc=1.9,windup=e.pat&&e.pst<1;
  c.save();c.scale(sc,sc);c.globalAlpha*=.4+wk*.6;
  // aura no chão
  c.save();c.globalCompositeOperation='lighter';c.scale(1,.5);const ag=c.createRadialGradient(0,0,6,0,0,60);ag.addColorStop(0,rgba(tint[0],.35));ag.addColorStop(1,rgba(tint[0],0));c.fillStyle=ag;c.beginPath();c.arc(0,0,60,0,TAU);c.fill();c.restore();
  // estilhaços orbitando
  for(let i=0;i<6;i++){const a=t*(.8+ph*.25)+i/6*TAU,x=Math.cos(a)*30,y=-38+Math.sin(a)*9-bob*.5+Math.sin(t*2+i)*4,z=Math.sin(a);if(z<0){c.save();c.translate(x,y);c.rotate(a);c.fillStyle=K(tint[0]);c.shadowColor=tint[0];c.shadowBlur=10;c.beginPath();c.moveTo(0,-8);c.lineTo(4,0);c.lineTo(0,8);c.lineTo(-4,0);c.fill();c.restore()}}
  // pernas e corpo
  c.fillStyle=K(tint[2]);c.fillRect(-12,-20,9,20);c.fillRect(3,-20,9,20);
  const tg=c.createLinearGradient(-22,0,22,0);tg.addColorStop(0,K(tint[2]));tg.addColorStop(.5,K(tint[1]));tg.addColorStop(1,K(tint[2]));c.fillStyle=tg;
  c.beginPath();c.moveTo(-24,-18-bob);c.lineTo(-16,-58-bob);c.lineTo(16,-58-bob);c.lineTo(24,-18-bob);c.quadraticCurveTo(0,-8-bob,-24,-18-bob);c.fill();c.strokeStyle='rgba(0,0,0,.5)';c.lineWidth=1.5;c.stroke();
  c.strokeStyle=K(tint[0]);c.lineWidth=1.6;c.shadowColor=tint[0];c.shadowBlur=8;c.beginPath();c.moveTo(-16,-52-bob);c.lineTo(0,-24-bob);c.lineTo(16,-52-bob);c.stroke();
  // núcleo
  const pulse=1+Math.sin(t*4)*.15+(windup?.5:0);c.fillStyle=K('#fff');c.beginPath();c.arc(0,-40-bob,5*pulse,0,TAU);c.fill();c.globalCompositeOperation='lighter';glowDot(c,0,-40-bob,26*pulse,tint[0],.7);c.globalCompositeOperation='source-over';c.shadowBlur=0;
  // ombros
  [-1,1].forEach(s=>{c.fillStyle=K(tint[1]);c.beginPath();c.moveTo(s*14,-58-bob);c.lineTo(s*34,-54-bob);c.lineTo(s*30,-40-bob);c.lineTo(s*16,-44-bob);c.fill();c.strokeStyle=K(tint[0]);c.lineWidth=1.2;c.stroke();
    c.fillStyle=K(tint[2]);c.fillRect(s*26-4,-40-bob,8,22+(windup?-10:0))});
  // elmo
  c.fillStyle=K(tint[1]);c.beginPath();c.moveTo(-9,-58-bob);c.lineTo(-7,-72-bob);c.lineTo(0,-76-bob);c.lineTo(7,-72-bob);c.lineTo(9,-58-bob);c.fill();
  c.fillStyle=K(tint[0]);c.beginPath();c.moveTo(-9,-70-bob);c.lineTo(-17,-84-bob);c.lineTo(-5,-74-bob);c.fill();c.beginPath();c.moveTo(9,-70-bob);c.lineTo(17,-84-bob);c.lineTo(5,-74-bob);c.fill();
  c.shadowColor=tint[0];c.shadowBlur=10;c.fillStyle='#fff';c.fillRect(-5,-68-bob,3.5,2.4);c.fillRect(1.5,-68-bob,3.5,2.4);c.shadowBlur=0;
  for(let i=0;i<6;i++){const a=t*(.8+ph*.25)+i/6*TAU,x=Math.cos(a)*30,y=-38+Math.sin(a)*9-bob*.5+Math.sin(t*2+i)*4,z=Math.sin(a);if(z>=0){c.save();c.translate(x,y);c.rotate(a);c.fillStyle=K(tint[0]);c.shadowColor=tint[0];c.shadowBlur=10;c.beginPath();c.moveTo(0,-8);c.lineTo(4,0);c.lineTo(0,8);c.lineTo(-4,0);c.fill();c.restore()}}
  c.restore();
}

/* ---- NPCs ---- */
function drawNpc(c,n,t){
  if(n.id==='altar')return;
  const bob=Math.sin(t*2+n.ph)*1;shadowAt(c,.34);
  if(n.id==='kael'){c.globalAlpha=.55+Math.sin(t*2)*.12}
  const robe=n.id==='lyra'?['#0f5a6a','#37b8cc']:n.id==='torin'?['#6a4a22','#d9a85a']:['#3a4590','#9fb4ff'];
  const wide=n.id==='torin'?1.25:1;
  const g=c.createLinearGradient(-10,0,10,0);g.addColorStop(0,robe[0]);g.addColorStop(.6,robe[1]);g.addColorStop(1,robe[0]);c.fillStyle=g;
  c.beginPath();c.moveTo(-11*wide,0);c.lineTo(-6*wide,-34-bob);c.lineTo(6*wide,-34-bob);c.lineTo(11*wide,0);c.closePath();c.fill();
  c.fillStyle=robe[1];c.fillRect(-8*wide,-18,16*wide,2.4);
  c.fillStyle=n.id==='torin'?'#e6b98a':'#1a2e38';c.beginPath();c.arc(0,-40-bob,8,0,TAU);c.fill();
  if(n.id==='torin'){c.fillStyle='#4a3216';c.beginPath();c.ellipse(0,-46-bob,13,4,0,0,TAU);c.fill();c.fillRect(-7,-54-bob,14,8);c.fillStyle='#e6b98a';c.fillRect(-5,-39-bob,10,5);c.fillStyle='#fff';c.fillRect(-5,-37-bob,10,3);c.fillStyle='#2a2018';c.fillRect(-3,-42-bob,2,2);c.fillRect(2,-42-bob,2,2);
    c.fillStyle='#5a3a1a';c.fillRect(-18,-40,10,26);c.fillStyle='#d9a85a';c.fillRect(-18,-30,10,2)}
  else{c.fillStyle=robe[0];c.beginPath();c.arc(0,-42-bob,9,Math.PI,0);c.lineTo(9,-36-bob);c.lineTo(-9,-36-bob);c.fill();c.shadowColor=robe[1];c.shadowBlur=8;c.fillStyle='#d9ffff';c.fillRect(-4,-40-bob,2.5,2);c.fillRect(2,-40-bob,2.5,2);c.shadowBlur=0}
  if(n.id==='lyra'){c.strokeStyle='#8a6a3a';c.lineWidth=2.5;c.beginPath();c.moveTo(14,0);c.lineTo(14,-52);c.stroke();c.shadowColor='#5fe3ff';c.shadowBlur=12;c.fillStyle='#bff9ff';c.beginPath();c.arc(14,-56+Math.sin(t*3)*1.5,4.5,0,TAU);c.fill();c.shadowBlur=0}
  c.globalAlpha=1;
  // marcador de missão
  const mk=npcMarker(n);if(mk){const y=-66-bob+Math.sin(t*4)*2;c.font='bold 22px Cinzel,serif';c.textAlign='center';c.shadowColor=mk.c;c.shadowBlur=10;c.fillStyle=mk.c;c.fillText(mk.t,0,y);c.shadowBlur=0}
  const near=G.nearby&&G.nearby.ref===n;if(near){c.font='600 11px Cinzel,serif';c.textAlign='center';c.fillStyle='#e8fbff';c.fillText(n.name.split(',')[0],0,-84-bob)}
}
function npcMarker(n){
  const ids=QUEST_ORDER.filter(q=>QUESTS[q].giver===n.id||QUESTS[q].turn===n.id);
  for(const q of ids){const s=qs(q);if(s==='ready'&&QUESTS[q].turn===n.id)return{t:'?',c:'#ffd34a'}}
  for(const q of ids){if(qs(q)==='avail'&&QUESTS[q].giver===n.id)return{t:'!',c:'#ffd34a'}}
  return null;
}
function drawAltar(c,n,t){
  c.save();c.scale(1,.5);const g=c.createRadialGradient(0,0,6,0,0,56);g.addColorStop(0,'#3b5560');g.addColorStop(1,'#1b2d36');ell(c,0,10,50,50,'#162630');ell(c,0,0,46,46,g);
  c.strokeStyle='rgba(95,227,255,.8)';c.lineWidth=3;c.shadowColor='#5fe3ff';c.shadowBlur=12;c.beginPath();c.arc(0,0,38,0,TAU);c.stroke();c.lineWidth=1.5;c.beginPath();c.arc(0,0,26,0,TAU);c.stroke();
  for(let i=0;i<8;i++){const a=i/8*TAU+t*.4;c.fillStyle='#bff9ff';c.fillRect(Math.cos(a)*32-2,Math.sin(a)*32-2,4,4)}c.restore();
  c.save();c.translate(0,-30+Math.sin(t*1.6)*4);c.rotate(Math.sin(t*.7)*.15);c.shadowColor='#5fe3ff';c.shadowBlur=22;const gl=c.createLinearGradient(-8,-20,8,20);gl.addColorStop(0,'#fff');gl.addColorStop(.5,'#5fe3ff');gl.addColorStop(1,'#0a7a96');c.fillStyle=gl;c.beginPath();c.moveTo(0,-22);c.lineTo(10,0);c.lineTo(0,22);c.lineTo(-10,0);c.fill();c.restore();
  c.save();c.globalCompositeOperation='lighter';glowDot(c,0,-30,70,'#5fe3ff',.35);c.restore();
  if(G.nearby&&G.nearby.ref===n){c.font='600 11px Cinzel,serif';c.textAlign='center';c.fillStyle='#e8fbff';c.fillText('Altar de Éter',0,-70)}
}
function drawPortal(c,po,t){
  const locked=po.req&&!(G.quests[po.req]&&G.quests[po.req].s==='done');const col=locked?'#7a8fb0':po.back?'#7fffd0':'#5fe3ff';
  c.save();c.scale(1,.5);c.strokeStyle=col;c.lineWidth=5;c.shadowColor=col;c.shadowBlur=16;c.beginPath();c.arc(0,0,32,0,TAU);c.stroke();c.lineWidth=2;c.beginPath();c.arc(0,0,24+Math.sin(t*3)*2,0,TAU);c.stroke();
  if(G.portalHold>0&&G.nearby!==undefined){c.strokeStyle='#fff';c.lineWidth=6;c.beginPath();c.arc(0,0,38,-Math.PI/2,-Math.PI/2+TAU*Math.min(1,G.portalHold/.7));c.stroke()}c.restore();
  // véu vertical
  c.save();c.translate(0,-36);const g=c.createRadialGradient(0,0,4,0,0,42);g.addColorStop(0,rgba(col,locked?.18:.7));g.addColorStop(.7,rgba(col,locked?.1:.3));g.addColorStop(1,rgba(col,0));c.globalCompositeOperation='lighter';c.fillStyle=g;c.beginPath();c.ellipse(0,0,24,42,0,0,TAU);c.fill();
  if(!locked){c.strokeStyle='rgba(255,255,255,.7)';c.lineWidth=1.4;for(let i=0;i<3;i++){c.beginPath();c.ellipse(0,0,6+i*6,12+i*10,t*(1+i*.4),0,Math.PI*1.3);c.stroke()}}
  c.restore();
  c.font='600 11px Cinzel,serif';c.textAlign='center';c.fillStyle=locked?'#9fb0c8':'#e8fbff';c.fillText((locked?'🔒 ':'')+po.lab,0,-92);
}

/* ---- Props dinâmicos (espaço de arte: 1 px = 1 px de pixel-art) ---- */
function drawPropArt(S,pr,t,bx,by){
  const s=propSprite(pr.t,pr.v||0,G.map.theme);
  if(pr.dyn==='node'){const on=pr.cool<=0;S.globalAlpha=on?1:.35;S.drawImage(s.c,bx-s.ax,by-s.ay);S.globalAlpha=1;
    if(on){S.save();S.globalCompositeOperation='lighter';glowDot(S,bx,by-24,18+Math.sin(t*3+pr.x)*3,'#6ff6ff',.5);S.restore();S.fillStyle='#fff';for(let i=0;i<3;i++){const a=t*1.5+i*2.1;S.fillRect(bx+Math.round(Math.cos(a)*7),by-24-Math.round(Math.abs(Math.sin(a*1.3))*8),1,1)}}
    return}
  S.drawImage(s.c,bx-s.ax,by-s.ay);
  if(pr.dyn==='brazier'){
    const fl=.85+Math.sin(t*10+pr.x)*.1+Math.sin(t*23+pr.y)*.06,fx=bx,fy=by-17,h=Math.round(11*fl);
    S.save();S.globalCompositeOperation='lighter';glowDot(S,fx,fy-4,17*fl,'#ff9a3c',.55);S.restore();
    for(let r=0;r<h;r++){const w=Math.max(1,Math.round((h-r)*.6*(1+.22*Math.sin(t*14+r*.9))));S.fillStyle=r<h*.3?'#fff0b0':r<h*.62?'#ffb03a':'#e8641e';S.fillRect(fx-(w>>1),fy-r,w,1)}
  }
  if(pr.dyn==='puzzle'){const on=!!(G.flags.pz&&G.flags.pz[pr.key]);S.save();S.globalCompositeOperation='lighter';glowDot(S,bx,by-22,on?30:14+Math.sin(t*2+pr.x)*3,on?'#ffffff':pr.light,on?.7:.4);S.restore()}
  if(pr.dyn==='chest'&&!pr.v){S.save();S.globalCompositeOperation='lighter';glowDot(S,bx,by-8,12,'#5fe3ff',.25+Math.sin(t*3)*.08);S.restore()}
}
function drawDrop(c,o){
  const b=Math.sin(G.t*4+o.x)*2;c.translate(0,-o.z*16);ell(c,0,o.z*16,5,2.5,'rgba(0,0,0,.35)');
  if(o.kind==='gold'){c.fillStyle='#ffd34a';c.beginPath();c.arc(0,-8+b,4.2,0,TAU);c.fill();c.fillStyle='#fff3b0';c.fillRect(-1,-10+b,2,3)}
  else if(o.kind==='item'){const it=ITEMS[o.id];c.fillStyle=RARITY[it.r].c;c.beginPath();c.moveTo(0,-17+b);c.lineTo(7,-10+b);c.lineTo(0,-3+b);c.lineTo(-7,-10+b);c.fill();c.fillStyle='rgba(255,255,255,.8)';c.fillRect(-1.5,-12+b,3,3)}
  else{const col=o.kind==='hp'?'#ff5d6c':'#5fe3ff';c.fillStyle=col;c.beginPath();c.arc(0,-9+b,5,0,TAU);c.fill();c.fillStyle='#fff';c.beginPath();c.arc(-1.4,-10.5+b,1.8,0,TAU);c.fill()}
}

/* ---- Cena principal (HD-2D) ---- */
function worldVisible(m){
  const c=G.cam,hw=VW/2/c.z+90,hh=VH/2/c.z+130;
  return{x0:c.x-hw,x1:c.x+hw,y0:c.y-hh-20,y1:c.y+hh+60};
}
const OCCL={tree:1,pillar:1,pillar_b:1,house:1,statue:1,wall:1,stalag:1,well:1,crystal:1};
const SCN={c:null,x:null,w:0,h:0};let OX=0,OY=0,ARTINIT=false;
const LEAVES=[];
function drawGame(){
  const c=CTX,m=G.map,cam=G.cam,t=G.t,P=G.player,th=m.T;
  FX.on=G.settings.fx!==false&&!FX.auto;
  if(!ARTINIT){ARTINIT=true;[ETX,ETBX].forEach(x=>{x.fillText=x.strokeText=()=>{}})}
  const z=cam.z,k=z*AP,shx=cam.shake>0?rnd(-1,1)*cam.shake:0,shy=cam.shake>0?rnd(-1,1)*cam.shake:0;
  const sw=Math.ceil(VW/k)+3,sh=Math.ceil(VH/k)+3;
  if(!SCN.c||SCN.w<sw||SCN.h<sh){SCN.w=Math.ceil(sw*1.3);SCN.h=Math.ceil(sh*1.3);SCN.c=mk(SCN.w,SCN.h);SCN.x=SCN.c.getContext('2d');SCN.x.imageSmoothingEnabled=false}
  const S=SCN.x,cax=cam.x/AP,cay=cam.y/AP,hw=VW/2/k,hh=VH/2/k;
  OX=Math.floor(cax-hw);OY=Math.floor(cay-hh);const fx=cax-hw-OX,fy=cay-hh-OY;
  const W=()=>S.setTransform(1/AP,0,0,1/AP,-OX,-OY),ID=()=>S.setTransform(1,0,0,1,0,0);
  const shd=(bx,by,rx,a=1)=>{S.fillStyle=`rgba(2,6,16,${.4*a})`;S.beginPath();S.ellipse(bx,by,rx,rx*.42,0,0,TAU);S.fill()};
  const PE=(wx,wy,fn,o)=>pixEnt(S,Math.round(wx/AP-OX),Math.round(wy/AP-OY),fn,o);
  ID();S.globalAlpha=1;S.globalCompositeOperation='source-over';S.fillStyle='#14301f';S.fillRect(0,0,sw,sh);
  // chão pré-renderizado
  const gr=m.ground,gx0=Math.max(0,OX),gy0=Math.max(0,OY),gx1=Math.min(gr.width,OX+sw),gy1=Math.min(gr.height,OY+sh);
  if(gx1>gx0&&gy1>gy0){S.drawImage(gr,gx0,gy0,gx1-gx0,gy1-gy0,gx0-OX,gy0-OY,gx1-gx0,gy1-gy0);
    if(m.wsp){S.globalAlpha=.9;S.drawImage(m.wsp[(t*1.7|0)&1],gx0,gy0,gx1-gx0,gy1-gy0,gx0-OX,gy0-OY,gx1-gx0,gy1-gy0);S.globalAlpha=1}}
  W();
  // decalques de chão
  const RY=TPY/TPX;
  for(const tl of G.tele){const[sx,sy]=toS(tl.x,tl.y),u=tl.t/tl.dur,r=tl.r*TPX;S.save();S.translate(sx,sy);S.scale(1,RY);S.fillStyle=rgba(tl.col,.1+.22*u*u+Math.sin(t*20)*.03);S.beginPath();S.arc(0,0,r,0,TAU);S.fill();S.strokeStyle=rgba(tl.col,.8);S.lineWidth=4;S.beginPath();S.arc(0,0,r,0,TAU);S.stroke();S.fillStyle=rgba(tl.col,.35);S.beginPath();S.arc(0,0,r*u,0,TAU);S.fill();S.restore()}
  const B=G.bossEnt;if(B&&!B.dead&&B.wake&&B.pat==='charge'&&B.pst<.85){const[sx,sy]=toS(B.x,B.y),[ex,ey]=toS(B.x+B.cx*14,B.y+B.cy*14);S.save();S.strokeStyle=`rgba(255,80,100,${.3+B.pst*.5})`;S.lineWidth=40;S.lineCap='round';S.beginPath();S.moveTo(sx,sy);S.lineTo(ex,ey);S.stroke();S.restore()}
  for(const pt of G.parts)if(pt.ring){const[sx,sy]=toS(pt.x,pt.y),u=pt.t/pt.life;S.save();S.translate(sx,sy);S.scale(1,RY);S.strokeStyle=rgba(pt.col,(1-u)*.9);S.lineWidth=6*(1-u)+1.5;S.beginPath();S.arc(0,0,pt.r*TPX,0,TAU);S.stroke();S.restore()}
  // entidades + props ordenados por profundidade (y)
  const V=worldVisible(m),ents=[];ents.push({k:'p',d:P.y,o:P});
  for(const e of m.ents)ents.push({k:'e',d:e.y,o:e});for(const n of m.npcs)ents.push({k:'n',d:n.y,o:n});
  for(const po of m.portals)ents.push({k:'po',d:po.depth,o:po});
  for(const d of G.drops)ents.push({k:'d',d:d.y,o:d});
  ents.sort((a,b)=>a.d-b.d);
  let ei=0;const props=m.props;
  const drawEnt=q=>{const o=q.o;let sx,sy;
    if(q.k==='po'){sx=o.sx;sy=o.sy}else[sx,sy]=toS(o.x,o.y);
    if(sx<V.x0-60||sx>V.x1+60||sy<V.y0||sy>V.y1+120)return;
    if(q.k==='p'){if(o.dead)return;ID();const s=sprHero(o,t),bx=Math.round(sx/AP-OX),by=Math.round(sy/AP-OY);
      shd(bx,by,9);evoAura(S,bx,by,o.evo||0,t);questArrow(S,bx,by,t);let al=o.dashT>0?.8:1;if(o.invT>0&&Math.floor(t*24)%2===0)al=.55;
      if(o.shield>0){S.save();S.globalCompositeOperation='lighter';glowDot(S,bx,by-18,22,'#ffe08a',.3+Math.sin(t*6)*.1);S.restore()}
      huBack(S,'hero',bx,by,t);S.globalAlpha=al;S.drawImage(s.c,bx-s.ax,by-s.ay);S.globalAlpha=1;
      {const fl=Math.hypot(o.face.x,o.face.y)||1;huFront(S,'hero',s,bx,by,t,{al,moving:o.moving,mx:o.face.x/fl,my:o.face.y/fl*.7})}}
    else if(q.k==='e'){ID();const s=sprEnemy(o,t);if(!s){PE(sx,sy,X=>drawEnemy(X,o,t),{big:!!o.boss});return}
      const bx=Math.round(sx/AP-OX),by=Math.round(sy/AP-OY);let al=o.dead?clamp(1-o.dt/.6,0,1):1,dy=0,sr={skel:9,golem:22,boss:30,escarlate:30,arquiteto:30,knight:9,slime:12,wisp:7,lobo:11,aranha:12,goblin:8,espectro:8,cultista:8,mago:8,rei:28,dragao:34,gelo:26,devorador:34}[o.type]||8;
      if(o.type==='wisp'){dy=-Math.round(5+Math.sin(o.t*3+o.ph)*2);sr=6}
      if(o.boss){const ph=o.phase||1,wk=o.wake?Math.min(1,(o.wakeT||0)/1.6):0,tint=o.type!=='boss'?ENEMIES[o.type].col:(ph===1?'#5fe3ff':ph===2?'#ffb36a':'#ff5d6c');al*=.45+wk*.55;
        for(let i=0;i<(NSPR[o.type]?0:6);i++){const ang=t*(.8+ph*.25)+i/6*TAU,px=bx+Math.round(Math.cos(ang)*34),py=by-44+Math.round(Math.sin(ang)*9+Math.sin(t*2+i)*3);if(Math.sin(ang)<0){S.fillStyle=tint;S.fillRect(px,py-3,1,7);S.fillRect(px-1,py-1,3,3);S.fillStyle='#fff';S.fillRect(px,py,1,1)}}
        o._px=[bx,by]}
      shd(bx,by,sr,al*.9);const kn=o.type==='knight';if(kn)huBack(S,'knight',bx,by,t+(o.ph||0),al);S.globalAlpha=al;S.drawImage(s.c,bx-s.ax,by-s.ay+dy);S.globalAlpha=1;if(NBAR[o.type]&&!o.dead&&o.hp<o.maxhp){const bh=by-NBAR[o.type],r=Math.max(0,o.hp/o.maxhp);S.fillStyle='rgba(0,0,0,.7)';S.fillRect(bx-9,bh-1,18,3);S.fillStyle=r>.35?'#ff5d6c':'#ff9a4a';S.fillRect(bx-8,bh,Math.round(16*r),1)}if(kn)huFront(S,'knight',s,bx,by,t+(o.ph||0),{al,n:3});
      if(o.boss){const ph=o.phase||1,tint=o.type!=='boss'?ENEMIES[o.type].col:(ph===1?'#5fe3ff':ph===2?'#ffb36a':'#ff5d6c');for(let i=0;i<(NSPR[o.type]?0:6);i++){const ang=t*(.8+ph*.25)+i/6*TAU,px=bx+Math.round(Math.cos(ang)*34),py=by-44+Math.round(Math.sin(ang)*9+Math.sin(t*2+i)*3);if(Math.sin(ang)>=0){S.fillStyle=tint;S.fillRect(px,py-3,1,7);S.fillRect(px-1,py-1,3,3);S.fillStyle='#fff';S.fillRect(px,py,1,1)}}}}
    else if(q.k==='n'){if(o.id==='altar')PE(sx,sy,X=>drawAltar(X,o,t),{big:true});else{ID();const s=sprNpc(o,t),bx=Math.round(sx/AP-OX),by=Math.round(sy/AP-OY);shd(bx,by,8);const hid=HSPEC[o.id]?o.id:'lyra',al=o.id==='kael'?.6+Math.sin(t*2)*.12:1;huBack(S,hid,bx,by,t+o.ph,al);S.globalAlpha=al;S.drawImage(s.c,bx-s.ax,by-s.ay);S.globalAlpha=1;huFront(S,hid,s,bx,by,t+o.ph,{al})}}
    else if(q.k==='po'){PE(sx,sy,X=>drawPortal(X,o,t),{big:true})}
    else if(q.k==='d'){PE(sx,sy,X=>drawDrop(X,o),{outline:false})}};
  for(const pr of props){
    if(pr.sx<V.x0||pr.sx>V.x1||pr.sy<V.y0||pr.sy>V.y1+60)continue;
    while(ei<ents.length&&ents[ei].d<=pr.depth){drawEnt(ents[ei]);ei++}
    ID();{const bx=Math.round(pr.sx/AP-OX),by=Math.round(pr.sy/AP-OY);let occ=false;
      if(!pr.dyn&&pr.depth>P.y&&OCCL[pr.t]){const s=propSprite(pr.t,pr.v||0,m.theme),hx=P.x*TPX/AP-OX,hy=P.y*TPY/AP-OY-10;occ=hx>bx-s.ax-2&&hx<bx-s.ax+s.c.width+2&&hy>by-s.ay&&hy<by;}
      pr.oa=occ?Math.max(.45,(pr.oa===undefined?1:pr.oa)-.12):Math.min(1,(pr.oa===undefined?1:pr.oa)+.1);
      if(pr.oa<1)S.globalAlpha=pr.oa;drawPropArt(S,pr,t,bx,by);S.globalAlpha=1}
  }
  while(ei<ents.length){drawEnt(ents[ei]);ei++}
  W();drawSwing(S,P);
  // projéteis, partículas, raios
  S.save();S.globalCompositeOperation='lighter';
  for(const q of G.projs){const[sx,sy]=toS(q.x,q.y);glowDot(S,sx,sy-14,q.r*70,q.col,.8);glowDot(S,sx,sy-14,q.r*28,'#ffffff',.9)}
  for(const pt of G.parts){if(pt.ring)continue;const[sx,sy]=toS(pt.x,pt.y),u=pt.t/pt.life,a=1-u;if(pt.glow)glowDot(S,sx,sy-pt.z*16,pt.size*(3-u*1.5),pt.col,a*.8);else{S.fillStyle=rgba(pt.col,a);S.fillRect(sx-pt.size/2,sy-pt.z*16-pt.size/2,pt.size,pt.size)}}
  for(const b of G.bolts){const u=b.t/b.life;S.strokeStyle=`rgba(190,230,255,${1-u})`;S.lineWidth=4*(1-u)+2;S.beginPath();let first=true;for(let i=0;i<b.pts.length-1;i++){const[ax,ay]=toS(b.pts[i][0],b.pts[i][1]),[bx,by]=toS(b.pts[i+1][0],b.pts[i+1][1]);const n=8;for(let q=0;q<=n;q++){const f=q/n,jx=q===0||q===n?0:rnd(-9,9),jy=q===0||q===n?0:rnd(-9,9);const X=lerp(ax,bx,f)+jx,Y=lerp(ay,by,f)+jy-16;if(first){S.moveTo(X,Y);first=false}else S.lineTo(X,Y)}}S.stroke()}
  for(const mo of G.motes){const[sx,sy]=toS(mo.x,mo.y);const a=(.35+.65*Math.abs(Math.sin(G.t*1.2+mo.ph)))*.6;glowDot(S,sx,sy-mo.z*16,5*mo.s+3,th.mote,a)}
  S.restore();
  // folhas / esporos caindo (espaço da tela, em px de arte)
  ID();{const P2=PAL[m.theme]||PAL.ruins,cols=P2.leaf,dt=Math.min(.05,G.dtReal||.016);
    while(LEAVES.length<46)LEAVES.push({x:Math.random()*sw,y:Math.random()*sh,vy:6+Math.random()*9,ph:Math.random()*6.28,c:Math.random()*cols.length|0,s:Math.random()<.35?2:1});
    for(const l of LEAVES){l.y+=l.vy*dt;l.x+=Math.sin(t*1.3+l.ph)*9*dt+7*dt;if(l.y>sh+2){l.y=-3;l.x=Math.random()*sw}if(l.x>sw+2)l.x=-2;
      S.fillStyle=cols[l.c%cols.length];S.fillRect(Math.round(l.x),Math.round(l.y),l.s+((t*3+l.ph|0)&1),l.s)}}
  // ampliação pixel-perfeita para a tela
  c.setTransform(1,0,0,1,0,0);c.imageSmoothingEnabled=false;c.globalAlpha=1;c.globalCompositeOperation='source-over';c.fillStyle='#14301f';c.fillRect(0,0,CV.width,CV.height);
  c.drawImage(SCN.c,0,0,sw,sh,(-fx*k+shx)*DPR,(-fy*k+shy)*DPR,sw*k*DPR,sh*k*DPR);
  c.imageSmoothingEnabled=true;
  // iluminação + pós-processamento HD-2D (bloom, tilt-shift, color grading, vinheta)
  if(G.settings.glow)drawLighting(c,m,th);
  if(FX.on)FX.post(c,CV,CV.width,CV.height,CV.width,CV.height,{bloom:th.bloom!==undefined?th.bloom:.3,tilt:1,warm:1.2,vig:1});
  // rótulos e textos nítidos (resolução total)
  const T=()=>c.setTransform(z*DPR,0,0,z*DPR,(VW/2*DPR)-cam.x*z*DPR+shx*DPR,(VH/2*DPR)-cam.y*z*DPR+shy*DPR);
  T();c.textAlign='center';c.lineJoin='round';
  const lab=(txt,x,y,col='#e8fbff',f='600 12px Cinzel,serif')=>{c.font=f;c.lineWidth=3;c.strokeStyle='rgba(0,0,0,.8)';c.strokeText(txt,x,y);c.fillStyle=col;c.fillText(txt,x,y)};
  for(const n of m.npcs){const[sx,sy]=toS(n.x,n.y);if(sx<V.x0||sx>V.x1||sy<V.y0||sy>V.y1)continue;
    const near=G.nearby&&G.nearby.ref===n;
    if(n.id==='altar'){if(near)lab('Altar de Éter',sx,sy-84);continue}
    const mk=npcMarker(n),bob=Math.sin(t*2+n.ph);
    if(mk){const y=sy-96-bob+Math.sin(t*4)*2;c.save();c.shadowColor=mk.c;c.shadowBlur=10;lab(mk.t,sx,y,mk.c,'bold 24px Cinzel,serif');c.restore()}
    if(near)lab(n.name.split(',')[0],sx,sy-112-bob)}
  for(const po of m.portals){if(po.sx<V.x0||po.sx>V.x1||po.sy<V.y0||po.sy>V.y1)continue;const locked=po.req&&!(G.quests[po.req]&&G.quests[po.req].s==='done');lab((locked?'🔒 ':'')+po.lab,po.sx,po.sy-92,locked?'#9fb0c8':'#e8fbff')}
  for(const pr of m.props){if(!pr.dyn||!G.nearby||G.nearby.ref!==pr)continue;if(pr.dyn==='chest'&&G.flags.chests[pr.key])continue;if(pr.dyn==='node'&&pr.cool>0)continue;if(pr.dyn==='chest'||pr.dyn==='node'||pr.dyn==='puzzle')lab(G.nearby.label,pr.sx,pr.sy-(pr.dyn==='chest'?50:pr.dyn==='puzzle'?70:86))}
  for(const tx of G.texts){const[sx,sy]=toS(tx.x,tx.y),u=tx.t/tx.life;c.globalAlpha=1-u*u;c.font=`${tx.big?'800 19':'700 14'}px Cinzel,serif`;c.lineWidth=3;c.strokeStyle='rgba(0,0,0,.85)';c.strokeText(tx.txt,sx,sy-tx.z*16);c.fillStyle=tx.col;c.fillText(tx.txt,sx,sy-tx.z*16)}c.globalAlpha=1;
}
function drawLighting(c,m,th){
  const cam=G.cam,z=cam.z,lw=LC.width,lh=LC.height,P=G.player;
  const L=LCTX;L.setTransform(1,0,0,1,0,0);L.globalCompositeOperation='source-over';L.clearRect(0,0,lw,lh);
  const amb=Math.min(.86,(m.id==='sanctum'&&G.bossEnt&&G.bossEnt.wake&&!G.bossEnt.dead?th.amb+.1:th.amb)+.12);
  L.fillStyle=`rgba(${th.amc},${amb})`;L.fillRect(0,0,lw,lh);L.globalCompositeOperation='destination-out';
  const sc=.5*z,ox=VW/2*.5,oy=VH/2*.5;const V=worldVisible(m);const lights=[];
  const add=(sx,sy,r,a,col,ca)=>{if(sx<V.x0-r||sx>V.x1+r||sy<V.y0-r||sy>V.y1+r)return;lights.push([sx,sy,r,a,col,ca])};
  const[px,py]=toS(P.x,P.y);add(px,py-18,300,.95,'#6fdcff',.05);
  for(const pr of m.props){if(!pr.light)continue;if(pr.dyn==='node'&&pr.cool>0)continue;const fl=pr.dyn==='brazier'?.85+Math.sin(t0()*10+pr.x)*.12:1;add(pr.sx,pr.sy-24,(pr.dyn==='brazier'?240:pr.t==='crystal'?170:120)*fl,.85,pr.light,.1)}
  for(const po of m.portals)add(po.sx,po.sy-30,200,.9,'#5fe3ff',.1);
  for(const n of m.npcs){const[sx,sy]=toS(n.x,n.y);add(sx,sy-30,n.id==='altar'?260:130,.85,n.col,.08)}
  for(const q of G.projs){const[sx,sy]=toS(q.x,q.y);add(sx,sy-14,160,.9,q.col,.15)}
  for(const e of m.ents){if(e.kind!=='enemy'||e.dead)continue;const[sx,sy]=toS(e.x,e.y);const r=e.boss?360:e.type==='wisp'?150:e.type==='slime'?90:70;add(sx,sy-24,r,.8,ENEMIES[e.type].col,.08)}
  for(const tl of G.tele){const[sx,sy]=toS(tl.x,tl.y);add(sx,sy,tl.r*60,.7,tl.col,.1)}
  for(const pt of G.parts)if(pt.ring){const[sx,sy]=toS(pt.x,pt.y);add(sx,sy,pt.r*70+60,.7*(1-pt.t/pt.life),pt.col,.1)}
  for(const l of lights){const[sx,sy,r,a]=l,X=(sx-cam.x)*sc+ox,Y=(sy-cam.y)*sc+oy,R=r*sc;const g=L.createRadialGradient(X,Y,0,X,Y,R);g.addColorStop(0,`rgba(0,0,0,${a})`);g.addColorStop(.5,`rgba(0,0,0,${a*.45})`);g.addColorStop(1,'rgba(0,0,0,0)');L.fillStyle=g;L.fillRect(X-R,Y-R,R*2,R*2)}
  c.save();c.setTransform(1,0,0,1,0,0);c.drawImage(LC,0,0,CV.width,CV.height);
  c.globalCompositeOperation='lighter';c.setTransform(z*DPR,0,0,z*DPR,(VW/2*DPR)-cam.x*z*DPR,(VH/2*DPR)-cam.y*z*DPR);
  for(const l of lights){const[sx,sy,r,a,col,ca]=l;glowDot(c,sx,sy,r*.8,col,ca)}
  c.restore();
}
const t0=()=>G.t;

/* ---- Minimapa ---- */
const MINI_COL={0:'#3a5560',1:'#2f6a4c',2:'#5a727b',3:'#145a78',4:'#4a5440',5:'#3a6a86',6:'#262a44'};
function buildMinimap(m){
  const c=mk(m.w,m.h),x=c.getContext('2d');
  for(let j=0;j<m.h;j++)for(let i=0;i<m.w;i++){const k=j*m.w+i;x.fillStyle=MINI_COL[m.tile[k]];x.fillRect(i,j,1,1);if(m.blk[k]&&m.tile[k]!==TT.WATER){x.fillStyle='rgba(0,0,0,.55)';x.fillRect(i,j,1,1)}}
  m.minimap=c;
}
function drawMinimap(){
  const cv=$('#mini'),x=cv.getContext('2d'),m=G.map,P=G.player,S=cv.width,cx=S/2,cy=S/2,s=3.4;
  x.setTransform(1,0,0,1,0,0);x.clearRect(0,0,S,S);x.save();x.beginPath();x.arc(cx,cy,S/2-2,0,TAU);x.clip();x.fillStyle='#04090e';x.fillRect(0,0,S,S);
  x.setTransform(s,0,0,s,cx-s*P.x,cy-s*P.y);x.imageSmoothingEnabled=false;x.drawImage(m.minimap,0,0);x.setTransform(1,0,0,1,0,0);
  const mp=(wx,wy)=>[cx+s*(wx-P.x),cy+s*(wy-P.y)];
  m.portals.forEach(po=>{const[a,b]=mp(po.x+.5,po.y+.5);x.fillStyle=po.back?'#7fffd0':'#5fe3ff';x.save();x.translate(a,b);x.rotate(.785);x.fillRect(-3,-3,6,6);x.restore()});
  m.npcs.forEach(n=>{const[a,b]=mp(n.x,n.y);x.fillStyle=n.id==='altar'?'#5fe3ff':'#ffd34a';x.beginPath();x.arc(a,b,2.6,0,TAU);x.fill()});
  m.props.forEach(pr=>{if(pr.dyn==='chest'&&!G.flags.chests[pr.key]){const[a,b]=mp(pr.x+.5,pr.y+.5);x.fillStyle='#d9a85a';x.fillRect(a-2,b-2,4,4)}if(pr.dyn==='node'&&pr.cool<=0){const[a,b]=mp(pr.x+.5,pr.y+.5);x.fillStyle='#9ff6ff';x.fillRect(a-1.5,b-1.5,3,3)}});
  m.ents.forEach(e=>{if(e.kind!=='enemy'||e.dead)return;const[a,b]=mp(e.x,e.y);if(Math.hypot(a-cx,b-cy)>S/2)return;x.fillStyle=e.boss?'#ff4d63':'#ff6a6a';x.beginPath();x.arc(a,b,e.boss?4:2,0,TAU);x.fill()});
  x.fillStyle='#fff';x.beginPath();x.arc(cx,cy,3,0,TAU);x.fill();x.strokeStyle='#5fe3ff';x.lineWidth=1.2;x.beginPath();x.arc(cx,cy,5,0,TAU);x.stroke();x.restore();
}

/* ============ EFEITOS HD-2D (pós-processamento) ============ */
const FX={
  m:[null,null,null],mx:[null,null,null],bl:null,blx:null,tc:null,tcx:null,on:true,
  ensure(w,h){
    if(this.m[0]&&this.w>=w&&this.h>=h)return;this.w=w;this.h=h;
    for(let i=0;i<3;i++){const d=2<<i;const c=mk(Math.ceil(w/d)+2,Math.ceil(h/d)+2);this.m[i]=c;this.mx[i]=c.getContext('2d');this.mx[i].imageSmoothingEnabled=true;this.mx[i].imageSmoothingQuality='high'}
    this.bl=mk(this.m[2].width,this.m[2].height);this.blx=this.bl.getContext('2d');
    this.bl2=mk(this.m[1].width,this.m[1].height);this.bl2x=this.bl2.getContext('2d');
    this.tc=mk(Math.ceil(w/4)+2,Math.ceil(h/4)+2);this.tcx=this.tc.getContext('2d');this.tcx.imageSmoothingEnabled=true;
  },
  /* src: canvas com a imagem (região 0,0,sw,sh). dctx: destino (dw x dh). */
  post(dctx,src,sw,sh,dw,dh,o={}){
    if(!this.on)return;const bloom=o.bloom===undefined?1:o.bloom,tilt=o.tilt===undefined?1:o.tilt,warm=o.warm===undefined?1:o.warm,vig=o.vig===undefined?1:o.vig;
    this.ensure(Math.ceil(sw),Math.ceil(sh));
    const w1=Math.ceil(sw/2),h1=Math.ceil(sh/2),w2=Math.ceil(sw/4),h2=Math.ceil(sh/4),w3=Math.ceil(sw/8),h3=Math.ceil(sh/8);
    const M=this.mx;M[0].clearRect(0,0,w1,h1);M[0].drawImage(src,0,0,sw,sh,0,0,w1,h1);
    M[1].clearRect(0,0,w2,h2);M[1].drawImage(this.m[0],0,0,w1,h1,0,0,w2,h2);
    M[2].clearRect(0,0,w3,h3);M[2].drawImage(this.m[1],0,0,w2,h2,0,0,w3,h3);
    dctx.save();dctx.setTransform(1,0,0,1,0,0);dctx.imageSmoothingEnabled=true;dctx.imageSmoothingQuality='high';
    // --- tilt-shift: desfoque no topo e na base
    if(tilt>0){
      const tc=this.tcx,tw=Math.ceil(dw/4),th=Math.ceil(dh/4);tc.setTransform(1,0,0,1,0,0);tc.globalCompositeOperation='source-over';tc.clearRect(0,0,tw,th);
      tc.drawImage(this.m[1],0,0,w2,h2,0,0,tw,th);
      tc.globalCompositeOperation='destination-in';const g=tc.createLinearGradient(0,0,0,th);
      g.addColorStop(0,`rgba(0,0,0,${tilt})`);g.addColorStop(.17,`rgba(0,0,0,${tilt*.85})`);g.addColorStop(.36,'rgba(0,0,0,0)');g.addColorStop(.66,'rgba(0,0,0,0)');g.addColorStop(.84,`rgba(0,0,0,${tilt*.8})`);g.addColorStop(1,`rgba(0,0,0,${tilt})`);
      tc.fillStyle=g;tc.fillRect(0,0,tw,th);tc.globalCompositeOperation='source-over';
      dctx.drawImage(this.tc,0,0,tw,th,0,0,dw,dh);
    }
    // --- bloom (brilho nas partes claras)
    if(bloom>0){
      const b=this.blx;b.setTransform(1,0,0,1,0,0);b.globalCompositeOperation='source-over';b.clearRect(0,0,w3,h3);b.drawImage(this.m[2],0,0,w3,h3,0,0,w3,h3);b.globalCompositeOperation='multiply';b.drawImage(this.m[2],0,0,w3,h3,0,0,w3,h3);b.globalCompositeOperation='source-over';
      
      dctx.globalCompositeOperation='lighter';dctx.globalAlpha=Math.min(1,bloom*1.5);dctx.drawImage(this.bl,0,0,w3,h3,0,0,dw,dh);dctx.globalAlpha=1;dctx.globalCompositeOperation='source-over';
    }
    // --- correção de cor: sombras azuladas, luzes quentes
    if(warm>0){
      dctx.globalCompositeOperation='soft-light';let g=dctx.createLinearGradient(0,0,0,dh);g.addColorStop(0,`rgba(120,110,170,${.32*warm})`);g.addColorStop(.55,`rgba(170,120,100,${.22*warm})`);g.addColorStop(1,`rgba(255,160,80,${.4*warm})`);dctx.fillStyle=g;dctx.fillRect(0,0,dw,dh);
      dctx.globalCompositeOperation='source-over';
    }
    // --- vinheta
    if(vig>0){const r=Math.hypot(dw,dh)/2,g=dctx.createRadialGradient(dw/2,dh*.52,r*.38,dw/2,dh*.52,r*1.02);g.addColorStop(0,'rgba(0,0,12,0)');g.addColorStop(.7,`rgba(0,2,14,${.28*vig})`);g.addColorStop(1,`rgba(0,0,10,${.72*vig})`);dctx.fillStyle=g;dctx.fillRect(0,0,dw,dh)}
    dctx.restore();
  }
};

/* ---- Pixeliza o conteúdo de um contexto (bordas duras + paleta reduzida + contorno) ---- */
function pixelizeCtx(X,w,h,step,outline){
  const id=X.getImageData(0,0,w,h),d=id.data,op=new Uint8Array(w*h);
  for(let i=0,j=0;i<d.length;i+=4,j++){
    const a=d[i+3];
    if(a>=118){d[i+3]=255;d[i]=Math.min(255,Math.round(d[i]/step)*step);d[i+1]=Math.min(255,Math.round(d[i+1]/step)*step);d[i+2]=Math.min(255,Math.round(d[i+2]/step)*step);op[j]=1}
    else if(a>26&&d[i]<40&&d[i+1]<40&&d[i+2]<50){d[i+3]=a>80?110:60;op[j]=2}
    else d[i+3]=0;
  }
  if(outline){for(let y=0;y<h;y++)for(let x=0;x<w;x++){const j=y*w+x;if(op[j]===1)continue;
    if((x>0&&op[j-1]===1)||(x<w-1&&op[j+1]===1)||(y>0&&op[j-w]===1)||(y<h-1&&op[j+w]===1)){const i=j*4;d[i]=8;d[i+1]=12;d[i+2]=22;d[i+3]=175}}}
  X.putImageData(id,0,0);
}
const ET=mk(96,112),ETX=ET.getContext('2d',{willReadFrequently:true}),ETB=mk(176,176),ETBX=ETB.getContext('2d',{willReadFrequently:true});
function pixEnt(B,bx,by,fn,o={}){
  const big=!!o.big,w=big?176:96,h=big?176:112,ax=big?88:48,ay=big?136:94,E=big?ETB:ET,X=big?ETBX:ETX;
  X.setTransform(1,0,0,1,0,0);X.globalAlpha=1;X.globalCompositeOperation='source-over';X.clearRect(0,0,w,h);
  X.setTransform(.5,0,0,.5,ax,ay);fn(X);X.setTransform(1,0,0,1,0,0);X.globalAlpha=1;X.globalCompositeOperation='source-over';X.shadowBlur=0;
  pixelizeCtx(X,w,h,o.step||18,o.outline!==false);
  B.setTransform(1,0,0,1,0,0);B.globalAlpha=o.alpha===undefined?1:o.alpha;B.drawImage(E,0,0,w,h,bx-ax,by-ay,w,h);B.globalAlpha=1;
}

/* ============ INTERFACE ============ */
const esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
function toast(msg,kind=''){
  const box=$('#toasts');if(!box)return;const d=document.createElement('div');d.className='toast '+kind;d.textContent=msg;box.appendChild(d);
  while(box.children.length>5)box.firstChild.remove();setTimeout(()=>{d.classList.add('out');setTimeout(()=>d.remove(),500)},kind==='level'||kind==='boss'?4200:3200);
}
function showZone(name,sub){const z=$('#zone');if(!z)return;$('#zone-title').textContent=name;$('#zone-sub').textContent=sub||'';z.classList.remove('show');void z.offsetWidth;z.classList.add('show')}
function showSaveIcon(){const s=$('#saveic');if(!s)return;s.classList.remove('show');void s.offsetWidth;s.classList.add('show')}
function showBossBar(on){const b=$('#bossbar');if(!b)return;b.classList.toggle('hidden',!on);if(on){$('#boss-name').textContent=G.bossEnt?ENEMIES[G.bossEnt.type].n:'Guardião do Éter';updateBossBar()}}
function updateBossBar(){const e=G.bossEnt;if(!e)return;$('#boss-fill').style.width=Math.max(0,e.hp/e.maxhp*100)+'%';$('#boss-fill2').style.width=Math.max(0,e.hp/e.maxhp*100)+'%';$('#boss-phase').textContent=['','I','II','III'][e.phase||1]}

/* ---- HUD ---- */
/* ---- teclas editáveis: o jogador troca cada ação pela tecla que preferir (salvo no navegador) ---- */
const REBIND=[['attack','Ataque'],['dash','Esquiva'],['s1','Magia: Rajada de Éter'],['s2','Magia: Nova Arcana'],['s3','Magia: Égide'],['s4','Magia: Corrente de Raios'],
  ['use','Interagir / falar / colher'],['pot','Poção de vida'],['potE','Poção de éter'],['inv','Inventário'],['chr','Personagem'],['qst','Missões'],['pause','Pausa'],
  ['up','Mover para cima'],['down','Mover para baixo'],['left','Mover para a esquerda'],['right','Mover para a direita']];
const KEY_NAMES={Space:'Espaço',ShiftLeft:'Shift',ShiftRight:'Shift direito',ControlLeft:'Ctrl',ControlRight:'Ctrl direito',AltLeft:'Alt',Escape:'Esc',ArrowUp:'↑',ArrowDown:'↓',ArrowLeft:'←',ArrowRight:'→',Tab:'Tab',Backspace:'Backspace',Enter:'Enter',CapsLock:'Caps',Backquote:'`',Minus:'-',Equal:'=',BracketLeft:'[',BracketRight:']',Semicolon:';',Quote:"'",Comma:',',Period:'.',Slash:'/',Backslash:'\\'};
function keyLabel(c){if(!c)return '—';if(KEY_NAMES[c])return KEY_NAMES[c];return c.replace(/^Key/,'').replace(/^Digit/,'').replace(/^Numpad/,'Num ')}
function saveKeys(){try{Store.set(KEYS_KEY,JSON.stringify(ACT))}catch(e){}}
function loadKeys(){try{const s=Store.get(KEYS_KEY);if(!s)return;const o=JSON.parse(s);for(const k in o)if(ACT[k]&&Array.isArray(o[k])&&o[k].length)ACT[k]=o[k]}catch(e){}}
function syncHotbarKeys(){SK.forEach(s=>{if(ACT[s.k]&&ACT[s.k][0])s.key=keyLabel(ACT[s.k][0])})}
function buildCtrls(){
  const box=$('#kedit');if(!box)return;
  let h='';for(const[a,l] of REBIND)h+=`<div class="krow2"><span>${l}</span><button class="kbtn" data-kb="${a}">${keyLabel(ACT[a][0])}</button></div>`;
  h+=`<div class="kfoot"><button class="btn ghost" id="kreset">Restaurar padrões</button></div>`;
  box.innerHTML=h;
  box.querySelectorAll('.kbtn').forEach(b=>b.addEventListener('click',()=>startRebind(b.dataset.kb)));
  $('#kreset').addEventListener('click',()=>{for(const k in DEF_ACT)ACT[k]=DEF_ACT[k].slice();saveKeys();syncHotbarKeys();buildHud();buildCtrls();toast('Teclas restauradas ao padrão','')});
}
function startRebind(a){
  G.rebind=a;const b=$(`#kedit [data-kb="${a}"]`);if(b){b.textContent='aperte uma tecla…';b.classList.add('listen')}
  window.addEventListener('keydown',onRebindKey,true);
}
function onRebindKey(e){
  if(!G.rebind)return;e.preventDefault();e.stopPropagation();
  const a=G.rebind;
  const stop=()=>{G.rebind=null;window.removeEventListener('keydown',onRebindKey,true)};
  if(e.code==='Escape'){stop();buildCtrls();return}
  if(['Enter','Tab','CapsLock'].includes(e.code)){toast('Essa tecla está reservada. Escolha outra.','warn');stop();buildCtrls();return}
  const old=ACT[a][0];
  // se a tecla já estava em outra ação, as duas trocam de tecla
  for(const b in ACT)if(b!==a&&ACT[b].includes(e.code))ACT[b]=[old||DEF_ACT[b][0]];
  ACT[a]=[e.code];saveKeys();stop();syncHotbarKeys();buildHud();buildCtrls();
}
const SK=[{k:'attack',key:'Espaço',ic:'⚔',n:'Ataque'},{k:'s1',key:'Q',ic:'✧'},{k:'s2',key:'E',ic:'❂'},{k:'s3',key:'R',ic:'⬡'},{k:'s4',key:'T',ic:'ϟ'},{k:'dash',key:'Shift',ic:'➤',n:'Esquiva'},{k:'pot',key:'Z',ic:'♥'},{k:'potE',key:'X',ic:'◆'}];
let HUDready=false,hudSig='',trkSig='';
function buildHud(){
  const sb=$('#skillbar');sb.innerHTML='';
  SK.forEach(s=>{const d=document.createElement('div');d.className='sk '+(s.k.startsWith('pot')?'pot':'');d.dataset.k=s.k;d.innerHTML=`<span class="ic">${s.ic}</span><span class="kb">${s.key}</span><i class="cd"></i><b class="cnt"></b>`;
    d.addEventListener('pointerdown',e=>{e.preventDefault();triggerAct(s.k)});sb.appendChild(d)});
  HUDready=true;
}
function triggerAct(k){
  if(!G.player||G.state!=='play'||G.dialog||G.uiOpen)return;
  if(['s1','s2','s3','s4'].includes(k))castSpell(k);else if(k==='pot')usePotion('hp');else if(k==='potE')usePotion('et');else if(k==='dash'){Input.vhit.dash=true}else if(k==='attack'){Input.vhit.attack=true}
}
function refreshHud(force){
  if(!HUDready||!G.player)return;const p=G.player,st=p.st;
  $('#hp-fill').style.width=clamp(p.hp/st.hp*100,0,100)+'%';$('#hp-text').textContent=`${Math.ceil(p.hp)} / ${st.hp}`;
  $('#sh-fill').style.width=p.shield>0?clamp(p.shield/60*100,0,100)+'%':'0%';
  $('#et-fill').style.width=clamp(p.eth/st.eth*100,0,100)+'%';$('#et-text').textContent=`${Math.floor(p.eth)} / ${st.eth}`;
  $('#xp-fill').style.width=clamp(p.xp/xpNeed(p.lvl)*100,0,100)+'%';
  $('#lvl').textContent=p.lvl;$('#gold').textContent='◈ '+fmt(p.gold);$('#pts-badge').classList.toggle('hidden',p.pts<=0);$('#pts-badge').textContent=p.pts>0?'+'+p.pts:'';
  $$('#skillbar .sk').forEach(el=>{const k=el.dataset.k,cd=el.querySelector('.cd'),cnt=el.querySelector('.cnt');
    if(SPELLS[k]){const S=SPELLS[k],lock=p.lvl<S.lvl;el.classList.toggle('lock',lock);el.classList.toggle('noeth',!lock&&p.eth<S.cost);el.style.setProperty('--c',S.col);el.title=`${S.n} — custo ${S.cost} Éter`+(lock?` (nível ${S.lvl})`:'');
      cd.style.height=lock?'100%':(p.cds[k]>0?clamp(p.cds[k]/S.cd*100,0,100)+'%':'0%');cnt.textContent=lock?'Nv'+S.lvl:''}
    else if(k==='dash'){cd.style.height=p.dashCd>0?clamp(p.dashCd/.8*100,0,100)+'%':'0%'}
    else if(k==='pot'){const n=invCount('pot_hp')+invCount('pot_hp2');cnt.textContent=n;el.classList.toggle('lock',n===0);cd.style.height=p.cds.pot>0?clamp(p.cds.pot/1.2*100,0,100)+'%':'0%'}
    else if(k==='potE'){const n=invCount('pot_et')+invCount('pot_et2');cnt.textContent=n;el.classList.toggle('lock',n===0);cd.style.height=p.cds.potE>0?clamp(p.cds.potE/1.2*100,0,100)+'%':'0%'}
  });
  // tracker
  let h='';const act=QUEST_ORDER.filter(q=>G.quests[q]&&G.quests[q].s!=='done');
  act.slice(0,2).forEach(id=>{const q=QUESTS[id],st=G.quests[id];h+=`<div class="tq ${st.s}"><b>${esc(q.n)}</b>`;
    if(st.s==='ready')h+=`<div class="to done">➤ Entregar a ${NPCN[q.turn]}</div>`;
    else q.obj.forEach((o,i)=>{const c=objCount(id,i);h+=`<div class="to ${c>=o.n?'done':''}">${c>=o.n?'✔':'◇'} ${esc(o.txt)}${o.n>1?` (${c}/${o.n})`:''}</div>`});h+='</div>'});
  if(!act.length){const nx=QUEST_ORDER.find(q=>isAvail(q));if(nx)h=`<div class="tq"><b>Próximo objetivo</b><div class="to">◇ Fale com ${NPCN[QUESTS[nx].giver]}</div></div>`}
  if(h!==trkSig){trkSig=h;$('#tracker').innerHTML=h}
  // prompt
  const pr=$('#prompt');const nb=G.nearby;const t=(nb&&!G.dialog&&!G.uiOpen)?`<kbd>${keyLabel(ACT.use[0])}</kbd> ${esc(nb.label)}`:'';if(pr.dataset.t!==t){pr.dataset.t=t;pr.innerHTML=t;pr.classList.toggle('show',!!t)}
}

/* ---- Diálogo ---- */
// retrato do NPC: recorte da cabeça e ombros do próprio sprite, ampliado em pixel
const PORT_KEY={'Larah':'lyra','Torin':'torin','Bram':'bram','Vael':'vael','Eco de Kael':'kael','Oren':'oren','Thea':'thea','Idris':'idris'};
function setPortrait(speaker){
  const el=$('#dlg-portrait'),key=PORT_KEY[speaker];el.innerHTML='';PORT.c=null;
  if(!key||!HSPEC[key]){el.textContent=speaker[0];return}
  const sp=sprGet('port|'+key,()=>drawHuman(HSPEC[key],{face:'f',idle:true,fr:0,t:0}),false,false);
  const[c,x]=spC(72,72);x.imageSmoothingEnabled=false;
  x.drawImage(sp.c,14,24,36,36,0,0,72,72);c.style.cssText='width:100%;height:100%;border-radius:10px';
  const[base,bx]=spC(72,72);bx.drawImage(c,0,0);PORT.c=c;PORT.base=base;PORT.open=null;
  el.appendChild(c);
}
// boca animada: a cada quadro de digitação a boca abre e fecha; parada quando o texto termina
const PORT={c:null,base:null,open:null};const MOUTH={x:33,y:34,w:6};
function drawPortMouth(open){
  if(!PORT.c||PORT.open===open)return;PORT.open=open;
  const x=PORT.c.getContext('2d');x.drawImage(PORT.base,0,0);x.fillStyle='#2a0f0c';
  if(open)x.fillRect(MOUTH.x,MOUTH.y,MOUTH.w,5);else x.fillRect(MOUTH.x,MOUTH.y+1,MOUTH.w,2);
}
/* ---- Evolução do herói (ferreiro Torin): materiais vêm de inimigos e nós de Éter ---- */
const EVO=[null,{n:'Despertar',lvl:5,gold:30,mats:{essence:4,bone:2}},{n:'Ascensão',lvl:10,gold:120,mats:{essence:8,bone:4,crystal:2}},{n:'Transcendência',lvl:15,gold:400,mats:{essence:14,bone:8,crystal:6}}];
function openEvolve(){
  const p=G.player,t=(p.evo||0)+1;
  if(t>3){Dlg.start('Torin','#e8b45a',['Não há mais o que evoluir. Você chegou ao limite do seu caminho.']);return}
  const r=EVO[t],miss=[];
  if(p.lvl<r.lvl)miss.push(`nível ${r.lvl}`);
  if(p.gold<r.gold)miss.push(`${r.gold} moedas`);
  for(const id in r.mats)if(invCount(id)<r.mats[id])miss.push(`${r.mats[id]}× ${ITEMS[id].n}`);
  const need=Object.entries(r.mats).map(([id,n])=>n+'× '+ITEMS[id].n).join(', ');
  const pages=[`Próxima evolução: ${r.n}. Requer nível ${r.lvl}, ${r.gold} moedas e ${need}.`,
    miss.length?'Ainda faltam: '+miss.join(', ')+'.':'Você tem tudo o que precisa. Quer evoluir agora?'];
  Dlg.start('Torin','#e8b45a',pages,{choices:miss.length?[{t:'Voltar'}]:[{t:'Evoluir agora',fn:doEvolve},{t:'Voltar'}]});
}
function doEvolve(){
  const p=G.player,t=(p.evo||0)+1,r=EVO[t];if(!r||p.lvl<r.lvl||p.gold<r.gold)return;
  for(const id in r.mats)if(invCount(id)<r.mats[id])return;
  p.gold-=r.gold;for(const id in r.mats)invRemove(id,r.mats[id]);
  p.evo=t;computeStats(p);p.hp=p.st.hp;p.eth=p.st.eth;refreshHud();renderPanels&&renderPanels();
  const col=EVO_COL[t-1];ring(p.x,p.y,col,3);burst(p.x,p.y,70,col,{sp:5,up:5,glow:1,size:3});G.cam.shake=Math.max(G.cam.shake,8);
  Snd.p('portal');toast(`${HERO_NAME} evoluiu: ${r.n}! Seus atributos aumentaram.`,'quest');
  Dlg.start('Torin','#e8b45a',[`Sinta o Éter fluir por você, ${HERO_NAME}. ${r.n} é só o começo.`]);
}
const Dlg={pages:[],i:0,pos:0,acc:0,cool:0,choices:null,end:null,sp:'',col:'#5fe3ff',shown:false,
  start(speaker,col,pages,opts={}){
    this.sp=speaker;this.col=col;this.pages=pages;this.i=0;this.pos=0;this.acc=0;this.cool=.25;this.choices=opts.choices||null;this.end=opts.end||null;this.shown=false;
    G.dialog=this;const d=$('#dialog');d.classList.remove('hidden');$('#dlg-name').textContent=speaker;$('#dlg-name').style.color=col;$('#dlg-portrait').style.setProperty('--c',col);setPortrait(speaker);$('#dlg-choices').innerHTML='';$('#dlg-text').textContent='';$('#dlg-next').classList.add('hidden');
  },
  update(dt){
    if(!G.dialog)return;this.cool-=dt;const txt=this.pages[this.i];
    const talking=this.pos<txt.length;this.mt=(this.mt||0)+dt;
    drawPortMouth(talking?Math.floor(this.mt*9)%2===0:false);$('#dlg-portrait').classList.toggle('talking',talking);
    if(this.pos<txt.length){this.acc+=dt*58;while(this.acc>=1&&this.pos<txt.length){const ch=txt[this.pos++];this.acc--;if(ch!==' ')Snd.p('blip')}$('#dlg-text').textContent=txt.slice(0,this.pos)}
    else if(!this.shown){this.shown=true;if(this.i>=this.pages.length-1&&this.choices)this.renderChoices();else $('#dlg-next').classList.remove('hidden')}
    if(this.cool<=0&&(Input.hit('use')||Input.hits.Enter||Input.hit('attack')))this.advance();
    if(this.choices&&this.shown&&this.i>=this.pages.length-1){this.choices.forEach((c,k)=>{if(Input.hits['Digit'+(k+1)])this.choose(k)})}
  },
  advance(){
    if(this.cool>0)return;const txt=this.pages[this.i];
    if(this.pos<txt.length){this.pos=txt.length;$('#dlg-text').textContent=txt;return}
    if(this.i<this.pages.length-1){this.i++;this.pos=0;this.acc=0;this.shown=false;$('#dlg-next').classList.add('hidden');Snd.p('click');return}
    if(!this.choices)this.close();
  },
  renderChoices(){const box=$('#dlg-choices');box.innerHTML='';$('#dlg-next').classList.add('hidden');this.choices.forEach((c,k)=>{const b=document.createElement('button');b.className='btn';b.innerHTML=`<kbd>${k+1}</kbd> ${esc(c.t)}`;b.onclick=e=>{e.stopPropagation();this.choose(k)};box.appendChild(b)})},
  choose(k){const c=this.choices[k];Snd.p('click');this.close(true);c.fn&&c.fn()},
  close(skipEnd){G.dialog=null;$('#dialog').classList.add('hidden');const e=this.end;this.end=null;if(!skipEnd&&e)e()}
};
$('#dialog')&&$('#dialog').addEventListener('pointerdown',e=>{if(e.target.closest('button'))return;Dlg.advance()});

const DLG={
  q1:{offer:['Jovem viajante... você sente? O Éter ao norte vacila como uma chama ao vento.','Outrora, a Floresta Cristalina era o coração do fluxo. Agora, criaturas corrompidas vagam entre as raízes brilhantes.','Atravesse o portal de pedra ao norte e veja com seus próprios olhos. O Altar de Éter aqui no centro restaura seu corpo sempre que precisar.'],
    remind:['O portal ao norte aguarda. A Floresta Cristalina precisa de você.'],
    turn:['Você voltou... e trouxe a luz da floresta nos olhos.','Os cristais estão despedaçados, mas seus fragmentos ainda guardam Éter. Precisamos deles para entender o que está acontecendo.']},
  q2:{offer:['Os cristais de ressonância da floresta guardam fragmentos de Éter puro. Interaja com eles para colher.','Fogos-fátuos também carregam resíduos. Traga-me cinco fragmentos e eu poderei ler o que o Éter tenta nos dizer.'],
    remind:['Ainda preciso de fragmentos de Éter. Procure os cristais brilhantes na Floresta Cristalina.'],
    turn:['Estes fragmentos... eles sussurram. Algo desperta sob as cavernas ao leste.','O portal leste agora responde a você. Mas antes, fale com Torin — as rotas de comércio estão bloqueadas.']},
  q3:{offer:['Ei, aventureiro! Torin, mercador de Aetheria — às ordens. Bem... às ordens de quem paga.','Esses slimes e fogos-fátuos da floresta estão arruinando meus negócios. Limpe dez deles e eu lhe darei algo especial.'],
    remind:['Ainda há bichos demais na floresta. Dez, lembra? Dez!'],
    turn:['Dez! Você é rápido. Meus carregamentos agora passam em paz.','Pegue este amuleto — e as cavernas ao leste estão abertas. Cuidado com o que dorme lá.']},
  q4:{offer:['Nas Cavernas Ressoantes, sentinelas esqueléticas e golems guardam o Sigilo do Guardião — a chave do Santuário.','Destrua seis sentinelas e dois golems. O sigilo cairá de um deles. Traga-o para mim.'],
    remind:['O Sigilo do Guardião ainda está nas cavernas. Sentinelas e golems o protegem.'],
    turn:['O Sigilo... brilha como nos antigos relatos. Você carrega o destino de Aetheria.','O portal oeste, o Santuário do Guardião, está aberto. Descanse no altar antes de partir.']},
  q5:{offer:['O último Guardião foi corrompido pelo próprio Éter. Ele aguarda no Santuário, a oeste.','Restaure o fluxo. Derrote-o — e liberte-o. Leve tudo o que aprendeu.'],
    remind:['O Santuário a oeste aguarda. Que o Éter proteja seus passos.'],
    turn:['O Éter flui novamente... Eu o sinto em cada pedra.','Você devolveu a Aetheria seu coração.']},
  q6:{offer:['Bram, o ferreiro, não para de reclamar: cavaleiros corrompidos saíram do Bosque Sombrio, ao sul.','Derrote oito deles e o líder deles, o Cavaleiro Escarlate. Sua lâmina foi forjada com o mesmo Éter que o corrompeu.'],
    remind:['O Bosque Sombrio ainda tem cavaleiros. Volte quando o aço estiver cantando.'],
    turn:['Essa lâmina... ela ainda tem um eco do antigo juramento.','Leve esta Lâmina do Éter. E, se precisar de reparos, minha forja está sempre acesa.']},
  q7:{offer:['Vael aponta para o céu: uma torre de sombras surgiu no sudeste, onde não havia nada.','Dizem que o Arquiteto das Sombras ergueu aquilo com o Éter roubado. Ele precisa cair.'],
    remind:['A torre no sudeste espera por você. O Arquiteto ainda não foi derrotado.'],
    turn:['Ele caiu... e a torre começa a se desfazer em luz.','Aetheria tem um novo capítulo, e você o escreveu.']},
  q8:{offer:['Espectros e slimes estão se multiplicando perto da floresta. Preciso de alguém rápido com a lâmina.','Reduza quinze deles a cinzas e eu lhe pago bem pela ajuda.'],
    remind:['Ainda há espectros e slimes soltos na floresta. Quinze, lembra?'],
    turn:['Excelente! A floresta respira melhor sem esse caos.','Leve estas poções de Éter. Você vai precisar delas.']},
  q9:{offer:['Espectros da Floresta Antiga obedecem a um rei esquecido. Oren, caçador de recompensas, já perdeu três companheiros lá.','Ative o cristal da floresta com a Pedra de Ressonância. Ela cai dos espectros, mas raramente. Derrote o Rei Espectral.'],
    remind:['O Rei Espectral ainda reina sobre a floresta antiga.'],
    turn:['A coroa dele se partiu. Finalmente, um pouco de paz.','Thea, lá no leste, fala de uma montanha que acorda. Vá até ela.']},
  q10:{offer:['Thea fala de cultistas que acenderam um ritual sob a montanha vulcânica, a leste.','A Lágrima de Magma só cai dos cultistas, e é rara. Ative o cristal e derrote o Dragão Rubro.'],
    remind:['O fogo da montanha ainda não se apagou. Procure a lágrima e o dragão.'],
    turn:['O calor da montanha cedeu. Você é mais forte do que o fogo.','Ouvi falar de uma planície congelada, ao oeste. Idris, o cartógrafo, pode ajudar.']},
  q11:{offer:['Oren voltou da Planície Congelada com a voz tremendo: magos sombrios drenam o calor do mundo.','O Núcleo Glacial é raro entre os magos. Ative o cristal e derrote o Senhor do Gelo.'],
    remind:['O frio não vai embora sozinho. Magos e o Senhor do Gelo ainda estão lá.'],
    turn:['O gelo recua. Pela primeira vez em dias eu sinto o sol.','Idris mapeou um último caminho: o Abismo Etéreo. Vá com cuidado.']},
  q12:{offer:['Idris traçou um mapa de algo que devora a luz. Chama-se Abismo Etéreo.','Aranhas e goblins guardam a última essência. Ative o último cristal e enfrente o Devorador.'],
    remind:['A luz ainda desaparece no abismo. Termine o que começou.'],
    turn:['Aetheria respira de novo, de ponta a ponta. Você fez o que nenhum de nós conseguiu.','Obrigado, viajante. Eu escrevo essa história no meu mapa.']}
};
function questDialogue(npc,col,name){
  const mine=QUEST_ORDER.filter(q=>QUESTS[q].giver===npc||QUESTS[q].turn===npc);
  for(const id of mine){if(QUESTS[id].turn===npc&&qs(id)==='ready'){Dlg.start(name,col,DLG[id].turn,{end:()=>{turnIn(id);const nx=QUEST_ORDER.find(q=>isAvail(q)&&QUESTS[q].giver===npc);if(nx)setTimeout(()=>openNpc(G.map.npcs.find(n=>n.id===npc)),350)}});return true}}
  for(const id of mine){if(QUESTS[id].giver===npc&&qs(id)==='avail'){Dlg.start(name,col,DLG[id].offer,{choices:[{t:'Aceitar missão: '+QUESTS[id].n,fn:()=>startQuest(id)},{t:'Agora não'}]});return true}}
  for(const id of mine){if(qs(id)==='active'){Dlg.start(name,col,DLG[id].remind);return true}}
  return false;
}
function openNpc(n){
  if(n.id==='altar'){const p=G.player;p.hp=p.st.hp;p.eth=p.st.eth;Snd.p('heal');burst(p.x,p.y,40,'#5fe3ff',{sp:3,up:5,glow:1,size:3});ring(p.x,p.y,'#5fe3ff',2.5);autosave(false);toast('O Altar de Éter restaura sua vida e Éter.','quest');refreshHud();return}
  if(n.id==='lyra'){
    if(questDialogue('lyra','#5fe3ff','Larah'))return;
    if(G.flags.boss||(G.quests.q5&&G.quests.q5.s==='done'))Dlg.start('Larah','#5fe3ff',['O Éter canta novamente. Aetheria despertou graças a você.','Fique o quanto quiser. As ruínas agora são um lar.']);
    else Dlg.start('Larah','#5fe3ff',['Que o Éter guie seus passos, viajante.','Descanse no altar quando a jornada pesar.']);return}
  if(n.id==='torin'){
    if(questDialogue('torin','#e8b45a','Torin'))return;
    Dlg.start('Torin','#e8b45a',['Bem-vindo! Poções, lâminas, amuletos... tudo a preço justo. Quase.'],{choices:[{t:'Comerciar',fn:openShop},{t:'Evoluir o herói',fn:openEvolve},{t:'Rumores',fn:()=>Dlg.start('Torin','#e8b45a',['Dizem que baús antigos guardam armas raras nas cavernas.','E que o Guardião do Éter ainda patrulha o santuário... Eu? Nem chego perto.'])},{t:'Sair'}]});return}
  if(n.id==='bram'){
    if(questDialogue('bram','#ff9a4a','Bram'))return;
    Dlg.start('Bram','#ff9a4a',['Ei! Cuidado com a bigorna. Minha forja está sempre quente — lâminas, reparos, o que precisar.'],{choices:[{t:'Comerciar',fn:openShop},{t:'Sair'}]});return}
  if(n.id==='vael'){
    if(questDialogue('vael','#9fe8a0','Vael'))return;
    Dlg.start('Vael','#9fe8a0',['Ah, um rosto vivo! Sou Vael, explorador. Mapeei cada trilha desta região.'],{choices:[{t:'Rumores',fn:()=>Dlg.start('Vael','#9fe8a0',['Cavaleiros corrompidos patrulham o bosque ao sul.','E uma torre de sombras surgiu no sudeste, sem nenhum caminho conhecido até ela.'])},{t:'Sair'}]});return}
  if(n.id==='oren'){if(questDialogue('oren','#c8a040','Oren'))return;Dlg.start('Oren','#c8a040',['Caçador de recompensas. Se algo sombrio anda rondando Aetheria, eu é que vou atrás.']);return}
  if(n.id==='thea'){if(questDialogue('thea','#ff8a4a','Thea'))return;Dlg.start('Thea','#ff8a4a',['Thea, guardiã do fogo. A montanha ao leste respira quando algo a perturba. Fique atento.']);return}
  if(n.id==='idris'){if(questDialogue('idris','#9fb8e0','Idris'))return;Dlg.start('Idris','#9fb8e0',['Já mapeei quatro fronteiras de Aetheria. A última é a mais perigosa, e a mais bonita.']);return}
  if(CLUES[n.id]){Dlg.start(CLUES[n.id].n,CLUES[n.id].col,CLUES[n.id].lines);return}
  if(n.id==='kael'){
    if(!G.flags.kael){G.flags.kael=1;Dlg.start('Eco de Kael','#9fb4ff',['...Eu fui um Guardião. Kael. O Éter me desfez, mas não me apagou.','O Guardião que você procura era meu irmão de armas. Ele não é o inimigo — a corrupção é.','Use a Égide quando as esferas caírem, e a Esquiva quando a linha vermelha surgir. Pegue isto.'],{end:()=>{invAdd('pot_hp2',2);invAdd('pot_et2',1);toast('Recebeu: 2× Elixir Vital, 1× Essência Etérea','loot');Snd.p('pickup')}})}
    else Dlg.start('Eco de Kael','#9fb4ff',['Que o Éter o proteja... onde eu falhei.']);return}
}

/* ---- Equipar / usar ---- */
function equipItem(idx){
  const p=G.player,s=p.inv[idx];if(!s)return;const it=ITEMS[s.id];if(!['weapon','armor','amulet'].includes(it.t))return;
  const old=p.eq[it.t];p.inv.splice(idx,1);p.eq[it.t]=s.id;if(old)p.inv.push({id:old,n:1});computeStats(p);Snd.p('pickup');selInv=null;renderPanels();refreshHud(true);
}
function unequipItem(slot){const p=G.player,id=p.eq[slot];if(!id)return;if(p.inv.length>=24){toast('Inventário cheio!','warn');return}p.inv.push({id,n:1});p.eq[slot]=null;computeStats(p);Snd.p('click');renderPanels();refreshHud(true)}
function dropFromInv(idx){const p=G.player,s=p.inv[idx];if(!s)return;const it=ITEMS[s.id];if(it.t==='quest'){toast('Itens de missão não podem ser descartados.','warn');return}p.inv.splice(idx,1);selInv=null;Snd.p('click');renderPanels();refreshHud(true)}
function spendPoint(k){const p=G.player;if(p.pts<=0)return;p.pts--;p.at[k]++;const oh=p.st.hp,oe=p.st.eth;computeStats(p);p.hp+=p.st.hp-oh;p.eth+=p.st.eth-oe;Snd.p('click');renderPanels();refreshHud(true)}

/* ---- Menu com abas ---- */
let menuTab='inv',selInv=null;
function openMenu(tab){if(G.state!=='play'||G.dialog)return;menuTab=tab||menuTab;G.uiOpen='menu';$('#menu').classList.remove('hidden');renderPanels();Snd.p('click')}
function closeMenu(){G.uiOpen=null;$('#menu').classList.add('hidden');Snd.p('click')}
function statLine(label,val,delta){const d=delta?`<em class="${delta>0?'up':'dn'}">${delta>0?'+':''}${delta}</em>`:'';return `<div class="sl"><span>${label}</span><b>${val}${d}</b></div>`}
function itemTip(id,cmp){
  const it=ITEMS[id],r=RARITY[it.r];let h=`<div class="it-name" style="color:${r.c}">${esc(it.n)}</div><div class="it-sub">${r.n} • ${it.t==='weapon'?'Arma':it.t==='armor'?'Armadura':it.t==='amulet'?'Amuleto':it.t==='use'?'Consumível':it.t==='mat'?'Material':'Missão'}</div><p>${esc(it.d)}</p>`;
  if(['weapon','armor','amulet'].includes(it.t)){const cur=cmp&&G.player.eq[it.t]?ITEMS[G.player.eq[it.t]]:null;
    ['atk','def','hp','eth','crit','spd'].forEach(k=>{if(it[k]||(cur&&cur[k])){const dv=cmp?(it[k]||0)-(cur?cur[k]||0:0):0;h+=statLine(STAT_LABEL[k],'+'+(it[k]||0),dv)}})}
  if(it.heal)h+=statLine('Cura',it.heal);if(it.eth&&it.t==='use')h+=statLine('Éter',it.eth);
  if(it.v)h+=`<div class="it-val">Valor: ◈ ${it.v}</div>`;return h;
}
function renderPanels(){
  if(G.uiOpen!=='menu'&&G.uiOpen!=='shop')return;const p=G.player;
  if(G.uiOpen==='shop'){renderShop();return}
  $$('#menu .tab').forEach(t=>t.classList.toggle('on',t.dataset.t===menuTab));const body=$('#menu-body');let h='';
  if(menuTab==='inv'){
    h+='<div class="inv-wrap"><div class="inv-left"><div class="grid">';
    for(let i=0;i<24;i++){const s=p.inv[i];if(s){const it=ITEMS[s.id];h+=`<div class="slot ${selInv===i?'sel':''}" data-i="${i}" style="--rc:${RARITY[it.r].c}"><span style="color:${it.c}">${it.ic}</span>${s.n>1?`<i>${s.n}</i>`:''}</div>`}else h+='<div class="slot empty"></div>'}
    h+='</div><div class="gold-line">◈ '+fmt(p.gold)+' moedas de Éter</div></div><div class="inv-right"><div class="eqs">';
    ['weapon','armor','amulet'].forEach(sl=>{const id=p.eq[sl],it=id&&ITEMS[id];h+=`<div class="eq ${it?'':'empty'}" data-eq="${sl}" style="--rc:${it?RARITY[it.r].c:'#345'}"><small>${SLOT_NAMES[sl]}</small><span style="color:${it?it.c:'#456'}">${it?it.ic:'—'}</span><div>${it?esc(it.n):'Vazio'}</div></div>`});
    h+='</div><div class="tip">';
    if(selInv!==null&&p.inv[selInv]){const s=p.inv[selInv],it=ITEMS[s.id];h+=itemTip(s.id,true)+'<div class="acts">';
      if(['weapon','armor','amulet'].includes(it.t))h+=`<button class="btn" data-a="equip">Equipar</button>`;if(it.t==='use')h+=`<button class="btn" data-a="use">Usar</button>`;if(it.t!=='quest')h+=`<button class="btn ghost" data-a="drop">Descartar</button>`;h+='</div>'}
    else h+='<p class="muted">Selecione um item para ver detalhes. Clique em um equipamento para removê-lo.</p>';
    h+='</div></div></div>';
  }else if(menuTab==='chr'){
    const st=p.st,need=xpNeed(p.lvl);
    h+=`<div class="chr"><div class="chr-l"><div class="big-lvl"><b>${HERO_NAME}</b> · ${EVO_NAME[p.evo||0]}<br>Nível <b>${p.lvl}</b></div><div class="xpbar"><i style="width:${p.xp/need*100}%"></i></div><div class="muted">${p.xp} / ${need} XP</div>
    <h4>Atributos <span class="pts">${p.pts>0?p.pts+' pontos':''}</span></h4>`;
    [['vig','Vigor','+12 Vida por ponto'],['eth','Éter','+8 Éter, +poder mágico'],['str','Força','+2,2 Ataque'],['agi','Agilidade','+Crítico, +Defesa, +Velocidade']].forEach(([k,n,d])=>{h+=`<div class="attr"><div><b>${n}</b> <span class="muted">${d}</span></div><div class="av">${p.at[k]}${p.pts>0?`<button class="plus" data-p="${k}">+</button>`:''}</div></div>`});
    h+=`</div><div class="chr-r"><h4>Estatísticas</h4>${statLine('Vida',st.hp)}${statLine('Éter',st.eth)}${statLine('Ataque',st.atk)}${statLine('Poder Mágico',st.mag)}${statLine('Defesa',st.def)}${statLine('Crítico',(st.crit*100).toFixed(1)+'%')}${statLine('Velocidade',st.spd.toFixed(1))}${statLine('Regen. de Éter',st.regen.toFixed(1)+'/s')}
    <h4>Magias de Éter</h4>`;
    Object.entries(SPELLS).forEach(([k,S])=>{const lock=p.lvl<S.lvl;h+=`<div class="spell ${lock?'lock':''}" style="--c:${S.col}"><span class="ic">${S.ic}</span><div><b>${S.n}</b> <span class="muted">[${k.slice(1)}] • ${S.cost} Éter • ${S.cd}s</span><div class="muted">${lock?'Desbloqueia no nível '+S.lvl:S.d}</div></div></div>`});
    h+='</div></div>';
  }else if(menuTab==='qst'){
    h+='<div class="qlist">';let any=false;
    QUEST_ORDER.forEach(id=>{const s=qs(id);if(s==='locked')return;any=true;const q=QUESTS[id],st=G.quests[id];
      h+=`<div class="q ${s}"><div class="qh"><b>${esc(q.n)}</b><span class="tag ${s}">${{avail:'Disponível',active:'Em andamento',ready:'Entregar',done:'Concluída'}[s]}</span></div><p>${esc(q.desc)}</p>`;
      if(st&&s!=='done')q.obj.forEach((o,i)=>{const c=objCount(id,i);h+=`<div class="to ${c>=o.n?'done':''}">${c>=o.n?'✔':'◇'} ${esc(o.txt)}${o.n>1?` (${c}/${o.n})`:''}</div>`});
      if(s==='avail')h+=`<div class="muted">Fale com ${q.giver==='lyra'?'Larah':'Torin'} na Vila de Aetheria.</div>`;
      if(s!=='done')h+=`<div class="rew">Recompensa: ${q.rew.xp} XP • ◈ ${q.rew.gold}${(q.rew.items||[]).map(([i,n])=>` • ${n}× ${ITEMS[i].n}`).join('')}</div>`;h+='</div>'});
    if(!any)h+='<p class="muted">Nenhuma missão ainda. Fale com Larah na Vila.</p>';h+='</div>';
  }
  body.innerHTML=h;
}
$('#menu')&&$('#menu').addEventListener('click',e=>{
  const t=e.target.closest('.tab');if(t){menuTab=t.dataset.t;selInv=null;Snd.p('click');renderPanels();return}
  if(e.target.closest('#menu-close')){closeMenu();return}
  const sl=e.target.closest('.slot[data-i]');if(sl){selInv=+sl.dataset.i;Snd.p('click');renderPanels();return}
  const eq=e.target.closest('[data-eq]');if(eq){unequipItem(eq.dataset.eq);return}
  const pl=e.target.closest('[data-p]');if(pl){spendPoint(pl.dataset.p);return}
  const a=e.target.closest('[data-a]');if(a&&selInv!==null){const s=G.player.inv[selInv];if(!s)return;if(a.dataset.a==='equip')equipItem(selInv);else if(a.dataset.a==='use'){useItem(s.id);if(!G.player.inv[selInv])selInv=null;renderPanels()}else if(a.dataset.a==='drop')dropFromInv(selInv)}
});

/* ---- Loja ---- */
const STOCK=['pot_hp','pot_et','pot_hp2','pot_et2','wpn_steel','arm_leath','amu_cop','wpn_crys','arm_rune','amu_res'];
function openShop(){G.uiOpen='shop';$('#shop').classList.remove('hidden');renderShop();Snd.p('open')}
function closeShop(){G.uiOpen=null;$('#shop').classList.add('hidden');Snd.p('click')}
function renderShop(){
  const p=G.player;let h=`<div class="shop-col"><h4>Estoque de Torin</h4>`;
  STOCK.forEach(id=>{const it=ITEMS[id];h+=`<div class="srow"><span class="ic" style="color:${it.c}">${it.ic}</span><div class="sn"><b style="color:${RARITY[it.r].c}">${esc(it.n)}</b><small>${esc(it.d)}${it.atk?` ATQ +${it.atk}`:''}${it.def?` DEF +${it.def}`:''}${it.hp&&it.t!=='use'?` VIDA +${it.hp}`:''}${it.eth&&it.t!=='use'?` ÉTER +${it.eth}`:''}</small></div><button class="btn ${p.gold<it.v?'ghost':''}" data-buy="${id}">◈ ${it.v}</button></div>`});
  h+=`</div><div class="shop-col"><h4>Sua mochila <span class="gold-line">◈ ${fmt(p.gold)}</span></h4>`;
  p.inv.forEach((s,i)=>{const it=ITEMS[s.id];if(it.t==='quest')return;const v=Math.max(1,Math.floor(it.v*.4));h+=`<div class="srow"><span class="ic" style="color:${it.c}">${it.ic}</span><div class="sn"><b style="color:${RARITY[it.r].c}">${esc(it.n)}${s.n>1?' ×'+s.n:''}</b></div><button class="btn ghost" data-sell="${i}">Vender ◈ ${v}</button></div>`});
  h+='</div>';$('#shop-body').innerHTML=h;
}
$('#shop')&&$('#shop').addEventListener('click',e=>{
  if(e.target.closest('#shop-close')){closeShop();return}const p=G.player;
  const b=e.target.closest('[data-buy]');if(b){const id=b.dataset.buy,it=ITEMS[id];if(p.gold<it.v){Snd.p('error');toast('Moedas insuficientes.','warn');return}if(!invAdd(id,1))return;p.gold-=it.v;Snd.p('coin');renderShop();refreshHud(true);return}
  const s=e.target.closest('[data-sell]');if(s){const i=+s.dataset.sell,sl=p.inv[i];if(!sl)return;const it=ITEMS[sl.id];p.gold+=Math.max(1,Math.floor(it.v*.4));invRemove(sl.id,1);Snd.p('coin');renderShop();refreshHud(true)}
});

/* ---- Pausa / opções / controles ---- */
function openPause(){if(G.state!=='play'||G.uiOpen||G.dialog)return;G.uiOpen='pause';$('#pause').classList.remove('hidden');Snd.p('click')}
function closePause(){G.uiOpen=null;$('#pause').classList.add('hidden');$('#opts').classList.add('hidden');$('#ctrls').classList.add('hidden');$('#pause-main').classList.remove('hidden')}
function buildOptions(){
  const S=G.settings,box=$('#opts-body');
  const sl=(id,lab,val)=>`<label class="opt"><span>${lab}</span><input type="range" min="0" max="100" value="${Math.round(val*100)}" data-v="${id}"><b>${Math.round(val*100)}%</b></label>`;
  const tg=(id,lab,val)=>`<label class="opt"><span>${lab}</span><input type="checkbox" ${val?'checked':''} data-s="${id}"><i class="sw"></i></label>`;
  box.innerHTML=sl('master','Volume geral',Snd.vol.master)+sl('music','Música',Snd.vol.music)+sl('sfx','Efeitos sonoros',Snd.vol.sfx)+sl('amb','Ambiente',Snd.vol.amb)+tg('fx','Efeitos HD-2D (bloom, tilt-shift)',S.fx!==false)+tg('shake','Tremor de tela',S.shake)+tg('dmgnum','Números de dano',S.dmgnum)+tg('glow','Iluminação dinâmica (desative p/ mais desempenho)',S.glow)+tg('zoomauto','Zoom dinâmico da câmera',S.zoomauto)+tg('touch','Forçar controles de toque',S.touch)+
  `<label class="opt"><span>Partículas</span><select data-s="particles"><option value="1" ${S.particles===1?'selected':''}>Alto</option><option value=".5" ${S.particles===.5?'selected':''}>Médio</option><option value=".2" ${S.particles===.2?'selected':''}>Baixo</option></select></label>`+`<button class="btn ghost" data-lab style="margin-top:12px;width:100%">🔊 Laboratório de som (testar músicas e efeitos)</button>`;
}
$('#opts-body')&&$('#opts-body').addEventListener('input',e=>{const t=e.target;if(t.dataset.v){Snd.vol[t.dataset.v]=t.value/100;t.nextElementSibling.textContent=t.value+'%';Snd.applyVol();saveSettings()}
  else if(t.dataset.s){const k=t.dataset.s;G.settings[k]=t.type==='checkbox'?t.checked:+t.value;if(k==='touch')updateTouchVis();if(k==='fx')FX.auto=false;saveSettings()}});
$('#opts-body')&&$('#opts-body').addEventListener('click',e=>{if(e.target.closest('[data-lab]')){Snd.init();Snd.lab()}});
function showOptions(from){$('#opts').dataset.from=from;buildOptions();$('#opts').classList.remove('hidden');if(from==='pause')$('#pause-main').classList.add('hidden')}
function hideOptions(){const f=$('#opts').dataset.from;$('#opts').classList.add('hidden');$('#ctrls').classList.add('hidden');if(f==='pause'||G.uiOpen==='pause')$('#pause-main').classList.remove('hidden')}

function showDeath(){if(G.state!=='play')return;G.uiOpen='death';$('#death').classList.remove('hidden')}
function showEnding(){
  if(G.ending)return;G.ending=true;G.uiOpen='ending';Snd.setMood('ending');const p=G.player,m=Math.floor(G.playtime/60);
  $('#end-stats').innerHTML=`Nível <b>${p.lvl}</b> • Tempo <b>${m} min</b> • Inimigos derrotados <b>${G.kills}</b>`;$('#ending').classList.remove('hidden');Snd.p('level');saveGame();
}

/* ---- Toque ---- */
function updateTouchVis(){const on=G.settings.touch||Input.touch;$('#touch').classList.toggle('hidden',!(on&&G.state==='play'));$('#skillbar').style.display=on?'none':''}
function initTouch(){
  const zone=$('#joy'),knob=$('#joy-knob');let id=null,ox=0,oy=0;
  zone.addEventListener('pointerdown',e=>{e.preventDefault();id=e.pointerId;zone.setPointerCapture(id);const r=zone.getBoundingClientRect();ox=r.left+r.width/2;oy=r.top+r.height/2;Input.touch=true;Input.mouse.used=false;mv(e)});
  const mv=e=>{if(e.pointerId!==id)return;let dx=e.clientX-ox,dy=e.clientY-oy;const l=Math.hypot(dx,dy),R=52;if(l>R){dx=dx/l*R;dy=dy/l*R}knob.style.transform=`translate(${dx}px,${dy}px)`;const m=l<10?0:1;Input.stick.x=dx/R*m;Input.stick.y=dy/R*m};
  zone.addEventListener('pointermove',mv);const up=e=>{if(e.pointerId!==id)return;id=null;knob.style.transform='';Input.stick.x=Input.stick.y=0};zone.addEventListener('pointerup',up);zone.addEventListener('pointercancel',up);
  $$('#touch .tb').forEach(b=>{const a=b.dataset.a;b.addEventListener('pointerdown',e=>{e.preventDefault();Input.touch=true;Input.mouse.used=false;b.classList.add('on');
    if(['attack','dash','use'].includes(a)){Input.vhit[a]=true;Input.vhold[a]=true}else if(['s1','s2','s3','s4'].includes(a))castSpell(a);else if(a==='pot')usePotion('hp')});
    const rel=()=>{b.classList.remove('on');Input.vhold[a]=false};b.addEventListener('pointerup',rel);b.addEventListener('pointercancel',rel);b.addEventListener('pointerleave',rel)});
  addEventListener('touchstart',()=>{Input.touch=true;updateTouchVis()},{once:true,passive:true});
}

// tela cheia: PC e Android via Fullscreen API; iPhone (Safari) não permite tela cheia de página
const FS_BLOCKED='Tela cheia não é permitida nesta janela. Abra o jogo pelo link em uma aba nova do navegador.';
function toggleFS(){
  const d=document,on=d.fullscreenElement||d.webkitFullscreenElement,ok=d.fullscreenEnabled||d.webkitFullscreenEnabled;
  if(on){try{(d.exitFullscreen||d.webkitExitFullscreen).call(d)}catch(e){}setTimeout(syncFSBtn,50);return}
  if(!ok){toast(FS_BLOCKED,'warn');return}
  try{const el=d.documentElement,rq=el.requestFullscreen||el.webkitRequestFullscreen;
    if(rq){const r=rq.call(el);if(r&&r.catch)r.catch(()=>toast(FS_BLOCKED,'warn'))}}catch(e){toast(FS_BLOCKED,'warn')}
  setTimeout(syncFSBtn,50);
}
function syncFSBtn(){
  const b=$('#hud-btns [data-a="fs"]');if(!b)return;
  const d=document,on=d.fullscreenElement||d.webkitFullscreenElement;
  b.style.display='';b.textContent=on?'⧉':'⛶';b.title=on?'Sair da tela cheia':'Tela cheia';
}
document.addEventListener('fullscreenchange',syncFSBtn);document.addEventListener('webkitfullscreenchange',syncFSBtn);
/* ============ PRINCIPAL ============ */
const INTRO=[
  [0.8,5.0,'Antes dos reinos, existia o Éter: a energia que sustentava o mundo.'],
  [6.2,11.2,'Ele pulsava nas pedras, nas raízes e até nas estrelas.'],
  [12.0,17.2,'Os Guardiões protegiam esse fluxo e mantinham Aetheria em equilíbrio.'],
  [18.2,23.0,'Até que a corrupção tomou as ruínas, e o Éter começou a sangrar.'],
  [23.8,28.8,'Agora, a última centelha desperta. Só você pode restaurar o mundo.']
];
const INTRO_LEN=34;let introT=0,introOn=false,logoShown=false,titleSel=0,confirmNew=false;
const bgC=()=>$('#bg').getContext('2d');

function startIntro(){
  G.state='intro';introT=0;introOn=true;logoShown=false;$('#boot').classList.add('hidden');$('#intro').classList.remove('hidden');$('#bg').classList.remove('hidden');
  Snd.setMood('title');Scene.init();
}
function finishIntro(){
  if(!introOn)return;introOn=false;$('#intro').classList.add('hidden');$('#intro-logo').classList.remove('show');showTitle(true);
}
function showTitle(fromIntro){
  G.state='title';$('#title').classList.remove('hidden');$('#bg').classList.remove('hidden');$('#game').classList.add('hidden');$('#hud').classList.add('hidden');$('#touch').classList.add('hidden');
  $('#title').classList.toggle('instant',!!fromIntro);buildTitleMenu();Snd.setMood('title');Snd.tgtTension=0;
}
function buildTitleMenu(){
  const sv=hasSave(),items=[];
  if(sv)items.push({t:'Continuar',s:`Nível ${sv.player.lvl} • ${MAPS[sv.map]?MAPS[sv.map].name:'Aetheria'}`,fn:()=>startPlay('load')});
  items.push({t:'Novo Jogo',fn:()=>{if(sv&&!confirmNew){confirmNew=true;buildTitleMenu();titleSel=sv?1:0;return}confirmNew=false;startPlay('new')},conf:confirmNew});
  items.push({t:'Controles',fn:()=>$('#ctrls').classList.remove('hidden')});
  items.push({t:'Opções',fn:()=>showOptions('title')});
  items.push({t:'Tela cheia',fn:toggleFS});
  items.push({t:'Créditos',fn:()=>$('#credits').classList.remove('hidden')});
  window._titleItems=items;titleSel=Math.min(titleSel,items.length-1);
  $('#menu-list').innerHTML=items.map((it,i)=>`<button class="mi ${i===titleSel?'sel':''} ${it.conf?'warn':''}" data-i="${i}"><span>${it.conf?'Confirmar — apagar progresso salvo?':it.t}</span>${it.s?`<small>${esc(it.s)}</small>`:''}</button>`).join('');
}
function startPlay(mode){
  Snd.init();const f=$('#fade');f.style.transition='opacity .5s';f.style.opacity=1;Snd.p('portal');
  setTimeout(()=>{
    if(mode==='load'){if(!loadGame())newGame()}else newGame();
    $('#title').classList.add('hidden');$('#bg').classList.add('hidden');$('#game').classList.remove('hidden');$('#hud').classList.remove('hidden');
    G.state='play';G.titleFade=true;refreshHud(true);updateTouchVis();f.style.transition='opacity .8s';f.style.opacity=0;
    setTimeout(()=>{G.titleFade=false},850);
    if(mode!=='load'){setTimeout(()=>{toast('Mova-se com WASD / setas • Espaço ou clique para atacar','');setTimeout(()=>toast('Fale com Larah (!) perto do Altar de Éter — interaja com o que estiver brilhando','quest'),2400)},900)}
  },560);
}
function toTitle(){
  saveGame();closePause();$('#death').classList.add('hidden');$('#ending').classList.add('hidden');$('#menu').classList.add('hidden');$('#shop').classList.add('hidden');$('#dialog').classList.add('hidden');
  G.uiOpen=null;G.dialog=null;G.fade=null;$('#fade').style.opacity=0;showBossBar(false);Snd.tgtTension=0;showTitle(false);
}

/* ---- intro ---- */
function drawIntro(dt){
  introT+=dt;const t=introT,c=bgC(),W=VW*DPR,H=VH*DPR;
  const reveal=clamp((t-7)/12,0,1),dolly=ease(clamp(t/INTRO_LEN,0,1));
  c.setTransform(DPR,DPR,0,0,0,0);c.setTransform(DPR,0,0,DPR,0,0);
  PixIntro.paint(c,W,H,t);c.setTransform(DPR,0,0,DPR,0,0);
  // legenda
  let a=0,txt='';for(const[s,e,x]of INTRO){if(t>=s&&t<=e){txt=x;a=Math.min(1,(t-s)/.9,(e-t)/.9)}}
  const el=$('#intro-sub');el.textContent=txt;el.style.opacity=a;
  // logo
  if(t>=29.4&&!logoShown){logoShown=true;$('#intro-logo').classList.add('show');Snd.p('portal');Snd.p('level');G.cam.shake=0}
  if(t>=29.4&&t<30.8){c.fillStyle=`rgba(190,250,255,${(1-(t-29.4)/1.4)*.9})`;c.fillRect(0,0,VW,VH)}
  $('#intro-skip').style.opacity=t>1.5&&t<30?.7:0;
  if(t>=INTRO_LEN)finishIntro();
}

/* ---- loop ---- */
let last=performance.now(),fpsA=60;
function frame(now){
  requestAnimationFrame(frame);
  let real=Math.min(.05,(now-last)/1000);last=now;if(real<=0)return;
  fpsA=lerp(fpsA,1/real,.05);
  if(G.state==='play'&&!FX.auto&&G.settings.fx!==false){FX.low=fpsA<24?(FX.low||0)+real:0;if(FX.low>5){FX.auto=true;toast('Efeitos HD-2D reduzidos para manter o desempenho (reative em Opções)','warn')}}
  try{
  if(G.state==='boot'){PixIntro.title(bgC(),VW*DPR,VH*DPR,now/1000)}
  else if(G.state==='intro'){if(Input.anyKey&&introT>.6||Input.mouse.hit&&introT>.6)finishIntro();else drawIntro(real)}
  else if(G.state==='title'){
    G.t+=real;G.dtReal=real;const mx=(Input.mouse.x/VW-.5)*2||0,my=(Input.mouse.y/VH-.5)*2||0;
    PixIntro.title(bgC(),VW*DPR,VH*DPR,G.t,lerp(G._mx||0,mx,.05));G._mx=lerp(G._mx||0,mx,.05);G._my=lerp(G._my||0,my,.05);
    if(!$('#ctrls').classList.contains('hidden')||!$('#opts').classList.contains('hidden')||!$('#credits').classList.contains('hidden')){if(Input.hits.Escape){$('#ctrls').classList.add('hidden');$('#credits').classList.add('hidden');hideOptions();Snd.p('click')}}
    else{const items=window._titleItems||[];if(Input.hits.ArrowDown||Input.hits.KeyS){titleSel=(titleSel+1)%items.length;buildTitleMenu();Snd.p('hover')}
      if(Input.hits.ArrowUp||Input.hits.KeyW){titleSel=(titleSel+items.length-1)%items.length;buildTitleMenu();Snd.p('hover')}
      if(Input.hits.Enter||Input.hits.Space){Snd.p('click');items[titleSel]&&items[titleSel].fn()}}
  }
  else if(G.state==='play'){
    handleKeys();
    let dt=real;if(G.hitstop>0){G.hitstop-=real;dt=0}else if(G.slow>0){G.slow-=real;dt=real*.3}
    updateGame(dt,real);Dlg.update(real);
    drawGame();drawMinimap();
    if(!G.titleFade){const f=$('#fade');f.style.transition='none';f.style.opacity=G.fade?clamp(G.fade.t,0,1):0}
    const hurt=$('#hurt');const low=G.player.hp/G.player.st.hp<.3&&!G.player.dead?(.15+.1*Math.sin(G.t*5)):0;hurt.style.opacity=clamp((G.flashRed||0)*1.4,0,.55)+low;
  }
  }catch(err){console.error(err);if(!G._errShown){G._errShown=true;const d=document.createElement('div');d.className='toast warn';d.textContent='Erro: '+err.message;$('#toasts').appendChild(d)}}
  Input.clear();
}
function handleKeys(){
  if(G.uiOpen==='death'||G.uiOpen==='ending')return;
  if(Input.hit('pause')){
    if(G.dialog){Dlg.close()}
    else if(G.uiOpen==='shop')closeShop();
    else if(G.uiOpen==='menu')closeMenu();
    else if(G.uiOpen==='pause'){if(!$('#opts').classList.contains('hidden')||!$('#ctrls').classList.contains('hidden')){hideOptions();Snd.p('click')}else closePause()}
    else openPause();
  }
  const tabKey=(a,tab)=>{if(Input.hit(a)){if(G.uiOpen==='menu'&&menuTab===tab)closeMenu();else if(!G.uiOpen||G.uiOpen==='menu')openMenu(tab)}};
  if(!G.dialog){tabKey('inv','inv');tabKey('chr','chr');tabKey('qst','qst');if(Input.hit('tab')){if(G.uiOpen==='menu')closeMenu();else if(!G.uiOpen)openMenu(menuTab)}}
  if(G.uiOpen==='menu'&&Input.hits.KeyH)closeMenu();
}

/* ---- eventos ---- */
function bindEvents(){
  addEventListener('resize',resize);
  const cv=$('#game');
  cv.addEventListener('pointermove',e=>{if(e.pointerType!=='mouse')return;Input.mouse.x=e.clientX;Input.mouse.y=e.clientY;Input.mouse.used=true;Input.touch=false});
  cv.addEventListener('pointerdown',e=>{if(e.pointerType!=='mouse'||e.button!==0)return;Input.mouse.x=e.clientX;Input.mouse.y=e.clientY;Input.mouse.used=true;Input.mouse.down=true;Input.mouse.hit=true});
  addEventListener('pointerup',e=>{if(e.button===0)Input.mouse.down=false});
  addEventListener('pointermove',e=>{if(e.pointerType==='mouse'){Input.mouse.x=e.clientX;Input.mouse.y=e.clientY}});
  addEventListener('contextmenu',e=>e.preventDefault());
  // tela inicial / boot
  const fsOn=()=>!!(document.fullscreenElement||document.webkitFullscreenElement);
  const goIntro=()=>{$('#fsgate').classList.add('hidden');G.fsGate=false;startIntro()};
  const showFsGate=()=>{G.fsGate=true;$('#fsgate').classList.remove('hidden');$('#fsnope').classList.add('hidden');$('#fsgo').focus()};
  $('#fsgo').addEventListener('click',()=>{
    const el=document.documentElement,rq=el.requestFullscreen||el.webkitRequestFullscreen;
    const fail=msg=>{$('#fsmsg').textContent=msg;$('#fsnope').classList.remove('hidden')};
    if(!rq||!(document.fullscreenEnabled||document.webkitFullscreenEnabled)){fail('Este navegador não permite tela cheia aqui. Você pode continuar em janela.');return}
    try{const r=rq.call(el);if(r&&r.then)r.then(()=>{if(fsOn())goIntro()},()=>fail('Não foi possível ativar a tela cheia. Tente de novo ou continue em janela.'));else if(fsOn())goIntro()}catch(e){fail('Não foi possível ativar a tela cheia. Tente de novo ou continue em janela.')}
  });
  $('#fsskip').addEventListener('click',goIntro);
  document.addEventListener('fullscreenchange',()=>{if(G.fsGate&&fsOn())goIntro()});
  document.addEventListener('webkitfullscreenchange',()=>{if(G.fsGate&&fsOn())goIntro()});
  const boot=()=>{if(G.state!=='boot'||G.fsGate)return;Snd.init();if(!fsOn()){showFsGate();return}startIntro()};
  $('#boot').addEventListener('pointerdown',boot);addEventListener('keydown',e=>{if(G.state==='boot'&&!['F5','F12'].includes(e.code))boot()});
  addEventListener('pointerdown',()=>{if(G.state==='intro'&&introT>.6)Input.mouse.hit=true});
  // título
  $('#menu-list').addEventListener('click',e=>{const b=e.target.closest('.mi');if(!b)return;titleSel=+b.dataset.i;Snd.p('click');window._titleItems[titleSel].fn()});
  $('#menu-list').addEventListener('pointerover',e=>{const b=e.target.closest('.mi');if(b&&+b.dataset.i!==titleSel){titleSel=+b.dataset.i;$$('#menu-list .mi').forEach((x,i)=>x.classList.toggle('sel',i===titleSel));Snd.p('hover')}});
  $$('.close-x').forEach(b=>b.addEventListener('click',()=>{$('#ctrls').classList.add('hidden');$('#credits').classList.add('hidden');if(!$('#opts').classList.contains('hidden'))hideOptions();if(G.uiOpen==='pause')$('#pause-main').classList.remove('hidden');Snd.p('click')}));
  // pausa
  $('#pause-main').addEventListener('click',e=>{const b=e.target.closest('button');if(!b)return;Snd.p('click');const a=b.dataset.a;
    if(a==='resume')closePause();else if(a==='save')autosave(false);else if(a==='opts')showOptions('pause');else if(a==='ctrls'){$('#ctrls').classList.remove('hidden');$('#pause-main').classList.add('hidden')}else if(a==='title')toTitle()});
  $('#death-btn').addEventListener('click',()=>{$('#death').classList.add('hidden');G.uiOpen=null;respawnPlayer()});
  $('#end-continue').addEventListener('click',()=>{$('#ending').classList.add('hidden');G.uiOpen=null;Snd.setMood('hub');toast('O Éter flui livre. Continue explorando.','quest')});
  $('#end-title').addEventListener('click',toTitle);
  // botões do HUD
  $$('#hud-btns button').forEach(b=>b.addEventListener('click',()=>{const a=b.dataset.a;if(a==='fs'){toggleFS();return}if(G.state!=='play'||G.dialog)return;if(a==='pause'){if(!G.uiOpen)openPause();else if(G.uiOpen==='pause')closePause()}else{if(G.uiOpen==='menu'&&menuTab===a)closeMenu();else if(!G.uiOpen||G.uiOpen==='menu')openMenu(a)}Snd.p('click')}));
  $('#hud-btns').addEventListener('pointerdown',e=>e.stopPropagation());
  document.addEventListener('visibilitychange',()=>{if(document.hidden&&G.state==='play'&&!G.uiOpen&&!G.dialog)openPause()});
  // hover sons nos botões
  document.addEventListener('pointerover',e=>{const b=e.target.closest&&e.target.closest('.btn,.tab,.slot:not(.empty)');if(b&&b!==G._hv){G._hv=b;Snd.p('hover')}});
  addEventListener('beforeunload',()=>{if(G.state==='play'&&G.player&&!G.player.dead)saveGame()});
}

function boot(){
  CV=$('#game');CTX=CV.getContext('2d');LC=document.createElement('canvas');LCTX=LC.getContext('2d');
  loadSettings();loadKeys();syncHotbarKeys();buildCtrls();resize();initPixelText();buildHud();initTouch();bindEvents();
  if(matchMedia('(pointer:coarse)').matches){Input.touch=true}
  requestAnimationFrame(t=>{last=t;frame(t)});
  window.AET={G,Snd,Input,newGame,loadGame,startPlay,swapMap,goMap,castSpell,addXp,ITEMS,MAPS,mkEnemy,hurtEnemy,getMap,openMenu,showEnding,startIntro,finishIntro};
}
boot();

