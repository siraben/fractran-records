'use strict';
const el = id => document.getElementById(id);
const reg = ['2','3','5','7','P','T','C','X','Y','A','B','D','R'];
const descriptions = ['Restore mode (2/3)','Restore mode (5/7)','Reject or reset the remainder','Drop spent weight','Cancel Y against B','Transfer saved state','Load or rewind program','Clear divisor','Seed multiplication','Add denominator bit','Increment remainder','Carry into quotient','Prepare bit weight','Extract ternary digit','Consume separator','Read a set bit','Double weight','Load program unit','Advance mode'];
const guest = {past:[]}, machine = {past:[]};
let data, current=guest;
function node(tag,text,parent=el('panel')) {
  const item=document.createElement(tag);
  item.textContent=text;
  parent.append(item);
  return item;
}
function table(headers) {
  const wrap=node('div',''); wrap.className='table-wrap';
  const t=node('table','',wrap);
  function line(values,active=false,tag='td') {
    const tr=node('tr','',t);
    if (active) tr.className='selected';
    for (const value of values) node(tag,String(value),tr);
  }
  line(headers,false,'th');
  return line;
}
function setStatus(title,message,halt) {
  el('headline').textContent=title;
  el('message').textContent=message;
  for (const id of ['step','digit','scan']) el(id).disabled=halt;
}
function guestChoice(n) { return data.guest.findIndex(([a,d])=>n*a%d===0n); }
function renderGuest() {
  const {n}=guest.state;
  const chosen=guestChoice(n);
  if (chosen===-1) setStatus(`Halted at ${n}`,'No fraction produces an integer.',true);
  else {
    const [a,d]=data.guest[chosen];
    const q=n*a/d;
    setStatus(`N = ${n}`,`Next: ${n} × ${a}/${d} = ${q}.${n===q?' This step repeats the same state.':''}`,false);
  }
  if (!data.guest.length) return;
  const line=table(['#','Fraction','Product','Decision']);
  data.guest.forEach(([a,d],i)=>{
    const product=n*a;
    const skipped=chosen>=0 && i>chosen;
    line([i+1,`${a}/${d}`,skipped?'—':(product%d ? `${product}/${d}` : product/d),skipped?'Not tested':chosen===i?'Apply next':'Reject'],i===chosen);
  });
}
function changes(row) {
  return row.flatMap((v,i)=>v ? [`${reg[i]} ${v>0n?'+':'−'} ${v<0n?-v:v}`] : []).join(', ');
}
function renderMachine() {
  const {x}=machine.state;
  const chosen=choose(x);
  const restoring=x[1] || x[3];
  const title=chosen===-1?'Interpreter halted':scanReady(x)?`Full scan · Y = ${x[8]}`:
    restoring?'Restoring mode':`Mode ${x[0]}`;
  const changesNext=chosen===-1?'No fraction applies. The guest halts.':`Next: #${chosen+1} · ${descriptions[chosen]}`;
  setStatus(title,changesNext,chosen===-1);
  if (readerReady(x)) {
    const unread=(x[5]-x[0]-3n)/28n;
    const trit=['zero bit','one bit','separator'][Number(unread%3n)];
    node('p',unread===0n?'End of tape. The weight transfer precedes the halt.':`${x[0]===22n?'Denominator':'Numerator'} · ${trit} · unread code ${unread}`);
  }
  const detail=node('details','');node('summary','Input encoding',detail);
  node('p',`Tape: ${data.tape || 'empty'} · F = ${data.f}`,detail);
  node('p',`11^${data.f} × 37^${data.n} × 2² × 5³⁶ × 13⁵ × 19²`,detail);
  node('h3','Prime exponents');
  const line=table(['Register','Prime','Exponent','Next Δ']);
  const labels=['Mode','Restore','Mode','Restore','Unread P','Reader T','Spent C','Saved X','Quotient Y','Weight A','Weight B','Divisor D','Remainder R'];
  x.forEach((v,i)=>{
    const delta=rows[chosen]?.[i] || 0n;
    line([labels[i],primes[i],v,delta===0n?'—':delta>0n?`+${delta}`:delta],delta!==0n);
  });
  node('h3','The 19 rules');
  node('p','Numbers 2, 3, 5 and 7 stand for the four control exponents. A rule is eligible when none of its updates makes a counter negative.');
  const rules=table(['#','Effect','Exponent changes']);
  rows.forEach((row,i)=>rules([i+1,descriptions[i],changes(row)],i===chosen));
}
function render() {
  const raw=current===machine;
  el('panel').replaceChildren();
  el('summary').textContent=`[${data.guest.map(pair=>pair.join('/')).join(', ')}] · Initial N = ${data.n}`;
  el('direct').setAttribute('aria-pressed',String(!raw));
  el('raw').setAttribute('aria-pressed',String(raw));
  el('digit').hidden=el('scan').hidden=!raw;
  el('undo').disabled=!current.past.length;
  const {steps,note}=current.state;
  el('count').textContent=`${raw?'Interpreter':'Guest'} step ${steps.toLocaleString('en-US')}${note?' · '+note:''}`;
  if (raw) renderMachine(); else renderGuest();
}
function reset(m) {
  m.state=m===guest?{n:data.n,steps:0n}:boot(data);
  m.past=[];
}
function load() {
  try {
    data=parseProgram(el('program').value,el('input').value);
    el('error').textContent='';
    reset(guest); reset(machine); render();
  } catch(error) { el('error').textContent=error.message; }
}
function step(kind) {
  current.past.push(structuredClone(current.state));
  if (current.past.length>100) current.past.shift();
  const state=current.state;
  if (current===guest) {
    const i=guestChoice(state.n);
    const [a,d]=data.guest[i];
    state.n=state.n*a/d;
    state.note=`Applied #${i+1}`;
    state.steps++;
  } else {
    const before=state.steps;
    state.note=advance(state,kind);
    if (kind!=='single') state.note+=` (+${(state.steps-before).toLocaleString('en-US')})`;
  }
  render();
}
el('load').onsubmit=event=>{event.preventDefault();load()};
for (const b of document.querySelectorAll('[data-program]')) b.onclick=()=>{
  el('program').value=b.dataset.program; el('input').value=b.dataset.n; load();
};
el('direct').onclick=()=>{current=guest;render()};
el('raw').onclick=()=>{current=machine;render()};
el('restart').onclick=()=>{reset(current);render()};
el('undo').onclick=()=>{current.state=current.past.pop();render()};
el('step').onclick=()=>step('single');
el('digit').onclick=()=>step('digit');
el('scan').onclick=()=>step('scan');
load();
