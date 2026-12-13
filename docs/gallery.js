'use strict';
if (window.renderMathInElement) {
  renderMathInElement(document.body, {delimiters:[
    {left:'\\[',right:'\\]',display:true}, {left:'\\(',right:'\\)',display:false}
  ], throwOnError:false, trust:false});
}
const adder=document.getElementById('adder');
if (adder) drawFlow(adder,['2/3'],0);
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
  const history=[];
  let state=initial();
  function render(note='') {
    const i=select(state);
    drawFlow(get('diagram'),fs,i);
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
    get('operation').textContent=i<0?'Halted. No integral product.':`Next: #${i+1} · multiply by ${fs[i]}`;
    get('back').disabled=!history.length;
    get('restart').disabled=!state.steps;
    for (const id of ['step','batch','digit','scan']) if (get(id)) get(id).disabled=i<0;
  }
  function move(kind) {
    history.push(structuredClone(state));
    if (history.length>100) history.shift();
    if (self) return render(advance(state,kind==='step'?'single':kind));
    const count=kind==='batch'?100:1;
    for (let k=0;k<count;k++) {
      const i=select(state);
      if (i<0) break;
      const [a,b]=pairs[i];
      state.n=state.n*a/b;
      state.steps++;
    }
    render();
  }
  for (const id of ['step','batch','digit','scan']) if (get(id)) get(id).onclick=()=>move(id);
  get('back').onclick=()=>{state=history.pop();render();};
  get('restart').onclick=()=>{history.length=0;state=initial();render();};
  render();
}
