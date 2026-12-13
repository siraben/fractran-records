'use strict';
if (window.renderMathInElement) {
  renderMathInElement(document.body, {delimiters:[
    {left:'\\[',right:'\\]',display:true}, {left:'\\(',right:'\\)',display:false}
  ], throwOnError:false, trust:false});
}
const adder=document.getElementById('adder');
if (adder) drawFlow(adder,['2/3'],0);
const preview=document.querySelector('.prime-preview');
if (preview) {
  preview.classList.add('flow');
  const fs=preview.dataset.fractions.split(' ');
  const first=fs.findIndex(f=>{const [a,b]=f.split('/').map(BigInt);return 10n*a%b===0n;});
  drawFlow(preview,fs,first);
}
const entry=document.querySelector('main.entry');
if (entry) setup(entry);

function setup(root) {
  const get=id=>document.getElementById(id);
  const list=Array.from(root.querySelectorAll('.listing code'));
  const fs=list.map(el=>el.textContent);
  const pairs=fs.map(f=>f.split('/').map(BigInt));
  const self=root.dataset.slug==='interpreter';
  const initial=()=>self?boot(parseProgram('3/2, 1/5','5')):{n:BigInt(get('seed').textContent),steps:0n};
  const select=s=>self?choose(s.x):pairs.findIndex(([a,b])=>s.n*a%b===0n);
  // Only recognize outputs from the integer actually reached. The step
  // counter excludes seeds when the specification calls for a later power.
  function observe(s) {
    if (self) return scanReady(s.x)?`Full scan · guest input ${s.x[7]}`:'';
    let v=s.n;
    function strip(p) {
      let e=0;
      while (v%p===0n) {v/=p;e++;}
      return e;
    }
    switch (root.dataset.slug) {
      case 'primegame': {
        if (!s.steps || v%10n) return '';
        const e=strip(10n);
        return v===1n?`Prime exponent: ${e}`:'';
      }
      case 'pigame': {
        if (!s.steps || (v & (v-1n))) return '';
        return `Digit of π: ${strip(2n)}`;
      }
      case 'fibonacci': {
        if (v%5n===0n || v%7n===0n || v%11n===0n) return '';
        const a=strip(2n), b=strip(3n);
        return v===1n?`Fibonacci pair: (${a}, ${b})`:'';
      }
      case 'hamming': return select(s)<0?`Hamming weight: ${strip(13n)}`:'';
      default: return '';
    }
  }
  get('markers').textContent=controls[root.dataset.slug].join(', ');
  for (const id of ['whole','choices']) get(id).onclick=()=>{
    const whole=id==='whole';
    get('whole-view').hidden=!whole;
    get('node-view').hidden=whole;
    get('whole').setAttribute('aria-pressed',String(whole));
    get('choices').setAttribute('aria-pressed',String(!whole));
    render();
  };
  const history=[];
  let state=initial();
  function render(note='') {
    const i=select(state);
    if (get('whole-view').hidden) drawChoices(get('control'),root.dataset.slug,pairs,state,i);
    else drawFlow(get('diagram'),fs,i);
    list.forEach((el,j)=>el.parentNode.classList.toggle('active',i===j));
    get('position').textContent=`Step ${state.steps.toLocaleString('en-US')} ${note?'· '+note:''}`;
    const value=get('value');
    value.replaceChildren();
    if (self) {
      state.x.forEach((k,j)=>{
        if (k===0n) return;
        if (value.childNodes.length) value.append(' · ');
        value.append(String(primes[j]));
        if (k!==1n) {
          const sup=document.createElement('sup'); sup.textContent=k; value.append(sup);
        }
      });
    } else value.textContent=state.n;
    get('observation').textContent=observe(state);
    get('operation').textContent=i<0?'Halted. No integral product.':`Next: #${i+1} · multiply by ${fs[i]}`;
    get('back').disabled=!history.length;
    get('restart').disabled=!state.steps;
    for (const id of ['step','batch','digit','scan','observe']) if (get(id)) get(id).disabled=i<0;
  }
  function move(kind) {
    history.push(structuredClone(state));
    if (history.length>100) history.shift();
    if (self) return render(advance(state,kind==='step'?'single':kind));
    const count=kind==='observe'?50000:kind==='batch'?100:1;
    for (let k=0;k<count;k++) {
      const i=select(state);
      if (i<0) break;
      const [a,b]=pairs[i];
      state.n=state.n*a/b;
      state.steps++;
      if (kind==='observe' && observe(state)) break;
    }
    render(kind==='observe' && !observe(state) && select(state)>=0?'Paused at step limit':'');
  }
  for (const id of ['step','batch','digit','scan','observe']) if (get(id)) get(id).onclick=()=>move(id);
  get('back').onclick=()=>{state=history.pop();render();};
  get('restart').onclick=()=>{history.length=0;state=initial();render();};
  render();
}
