'use strict';
if (window.renderMathInElement) {
  renderMathInElement(document.body, {delimiters:[
    {left:'\\[',right:'\\]',display:true}, {left:'\\(',right:'\\)',display:false}
  ], throwOnError:false, trust:false});
}
const adder=document.getElementById('adder');
if (adder) network(adder,'guest',[[2n,3n]],true)(null,0);
for (const preview of document.querySelectorAll('.card-preview')) {
  const {slug,seed,fractions}=preview.dataset;
  const pairs=fractions.split(' ').map(f=>f.split('/').map(BigInt));
  const self=slug==='interpreter';
  const state=self?boot(parseProgram('3/2, 1/5','5')):{n:BigInt(seed)};
  const next=self?choose(state.x):pairs.findIndex(([a,b])=>state.n*a%b===0n);
  network(preview,slug,pairs,true)(state,next);
}
const entry=document.querySelector('main.entry');
if (entry) setup(entry);

function setup(root) {
  const get=id=>document.getElementById(id);
  const list=Array.from(root.querySelectorAll('.decimal code'));
  const factored=Array.from(root.querySelectorAll('.factored li'));
  const fs=list.map(el=>el.textContent);
  const pairs=fs.map(f=>f.split('/').map(BigInt));
  const self=root.dataset.slug==='interpreter';
  const initial=()=>self?boot(parseProgram('3/2, 1/5','5')):{n:BigInt(get('seed').dataset.integer),steps:0n};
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
      case 'gcd': return select(s)<0?`Greatest common divisor: ${strip(5n)}`:'';
      case 'rootgame': return select(s)<0?`Digit of √2: ${strip(2n)}`:'';
      case 'hamming': return select(s)<0?`Hamming weight: ${strip(13n)}`:'';
      default: return '';
    }
  }
  get('markers').textContent=controls[root.dataset.slug].join(', ');
  const updateMap=network(get('network'),root.dataset.slug,pairs);
  const views={map:'map-view',whole:'whole-view',choices:'node-view'};
  for (const id of Object.keys(views)) get(id).onclick=()=>{
    for (const [button,pane] of Object.entries(views)) {
      get(pane).hidden=button!==id;
      get(button).setAttribute('aria-pressed',String(button===id));
    }
    render();
  };
  const history=[];
  let state=initial();
  function render(note='') {
    const i=select(state);
    if (!get('map-view').hidden) updateMap(state,i);
    if (!get('node-view').hidden) drawChoices(get('control'),root.dataset.slug,pairs,state,i);
    if (!get('whole-view').hidden) drawFlow(get('diagram'),fs,i);
    list.forEach((el,j)=>el.parentNode.classList.toggle('active',i===j));
    factored.forEach((el,j)=>el.classList.toggle('active',i===j));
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
    } else {
      const fact=factorText(state.n);
      get('factors').textContent=fact===String(state.n)?'':fact;
      value.textContent=state.n;
    }
    get('observation').textContent=observe(state);
    get('operation').textContent=i<0?'Halted. No integral product.':`Next: #${i+1} · multiply by ${fractionText(pairs[i])}`;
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
  if (get('query')) get('query').onsubmit=event=>{
    event.preventDefault();
    const n=root.dataset.slug==='rootgame'?173n<<BigInt(get('index').value):
      2n**BigInt(get('a').valueAsNumber)*3n**BigInt(get('b').valueAsNumber);
    const seed=get('seed');
    seed.dataset.integer=String(n);
    const factors=factorText(n);
    seed.textContent=factors===String(n)?factors:`${factors} = ${n}`;
    history.length=0;state=initial();render();
  };
  get('back').onclick=()=>{state=history.pop();render();};
  get('restart').onclick=()=>{history.length=0;state=initial();render();};
  render();
}
