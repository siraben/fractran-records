'use strict';
const el = id => document.getElementById(id);
const reg = ['2','3','7','5','P','T','C','X','Y','B','D','R'];
const descriptions = ['Restore mode (2/3)','Restore mode (7/5)','Borrow a separator','Discard old input','Load the tape','Transfer Y to X','Discard rejected quotient','Count one unit','Carry into quotient','Extract a binary digit','Consume separator','Move X to B','Reload tape','Advance mode'];
const guest = {}, machine = {};
const showHistory=timeline(el('timeline'),seek);
let data, current=guest, running;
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
  for (const id of ['step','digit','scan','batch']) el(id).disabled=halt || !!running;
  el('pause').hidden=current===guest;
  el('pause').disabled=!running;
}
function guestChoice(n) { return data.guest.findIndex(([a,d])=>n*a%d===0n); }
let chart;
function renderChart(chosen) {
  const raw=current===machine;
  el('raw-key').hidden=!raw;
  el('guest-key').hidden=raw;
  if (el('network-view').hidden) {
    el('diagram').dataset.slug=raw?'interpreter':'guest';
    drawFlow(el('diagram'),raw?machineFractions:data.guest.map(pair=>pair.join('/')),chosen);
    return;
  }
  if (!chart || chart.owner!==current || chart.input!==data) {
    const host=el('network');
    host.replaceChildren();
    const pairs=raw?machineFractions.map(f=>f.split('/').map(BigInt)):data.guest;
    chart={owner:current,input:data,update:network(host,raw?'interpreter':'guest',pairs)};
  }
  chart.update(current.state,chosen);
}
function renderGuest() {
  const {n}=guest.state;
  const chosen=guestChoice(n);
  renderChart(chosen);
  if (chosen===-1) setStatus(`Halted at ${n}`,'No fraction produces an integer.',true);
  else {
    const [a,d]=data.guest[chosen];
    const q=n*a/d;
    setStatus(`N = ${n}`,`Next: ${n} × ${a}/${d} = ${q}.${n===q?' This step repeats the same state.':''}`,false);
  }
  node('p',`N in factors: ${factorText(n)}`);
  if (!data.guest.length) return;
  const line=table(['#','Fraction','Product','Decision']);
  data.guest.forEach(([a,d],i)=>{
    const product=n*a;
    const skipped=chosen>=0 && i>chosen;
    line([i+1,fractionText([a,d]),skipped?'—':(product%d ? fractionText([product,d]) : factorText(product/d)),skipped?'Not tested':chosen===i?'Apply next':'Reject'],i===chosen);
  });
}
function changes(row) {
  return row.flatMap((v,i)=>v ? [`${reg[i]} ${v>0n?'+':'−'} ${v<0n?-v:v}`] : []).join(', ');
}
function renderMachine() {
  const {x}=machine.state;
  const chosen=choose(x);
  renderChart(chosen);
  const restoring=x[1] || x[3];
  const title=chosen===-1?'Interpreter halted':scanReady(x)?`Full scan · X = ${x[7]}`:
    restoring?'Restoring mode':`Mode ${x[0]}`;
  const changesNext=chosen===-1?'No fraction applies. The guest halts.':`Next: #${chosen+1} · ${fractionText(machineFractions[chosen].split('/').map(BigInt))} · ${descriptions[chosen]}`;
  setStatus(title,changesNext,chosen===-1);
  if (readerReady(x)) {
    const unread=(x[5]-1n)/2n;
    const digit=unread%2n?'separator':'unary mark';
    node('p',unread===0n?'End of tape.':`Scaled numerator · ${digit} · unread code ${unread}`);
  }
  const detail=node('details','');node('summary','Input encoding',detail);
  node('p',`Tape: ${data.tape || 'empty'} · F = ${data.f}`,detail);
  const seed=node('p',`Common denominator d = ${data.d}. Seed: 7`,detail);
  node('sup','8',seed);
  seed.append(' · 11');
  for (const [prime,exponent] of [[17,data.f],[29,data.n],[37,data.d-1n]]) {
    seed.append(` · ${prime}`);
    node('sup',exponent,seed);
  }
  node('h3','Prime exponents');
  const line=table(['Register','Prime','Exponent','Next Δ']);
  const labels=['Mode','Restore','Mode','Restore','Unread P','Reader T','Spent C','Saved X','Quotient Y','Buffer B','Countdown D','Remainder R'];
  x.forEach((v,i)=>{
    const delta=rows[chosen]?.[i] || 0n;
    line([labels[i],primes[i],v,delta===0n?'—':delta>0n?`+${delta}`:delta],delta!==0n);
  });
  node('h3','The 14 rules');
  node('p','Numbers 2, 3, 5 and 7 stand for the four control exponents. A rule is eligible when none of its updates makes a counter negative.');
  const rules=table(['#','Fraction','Effect','Exponent changes']);
  rows.forEach((row,i)=>rules([i+1,fractionText(machineFractions[i].split('/').map(BigInt)),descriptions[i],changes(row)],i===chosen));
}
function render() {
  const raw=current===machine;
  el('panel').replaceChildren();
  el('summary').textContent=`[${data.guest.map(pair=>pair.join('/')).join(', ')}] · Initial N = ${data.n}`;
  el('direct').setAttribute('aria-pressed',String(!raw));
  el('raw').setAttribute('aria-pressed',String(raw));
  el('digit').hidden=el('scan').hidden=!raw;
  el('batch').hidden=raw;
  el('undo').disabled=!current.state.steps;
  showHistory(current.run,current.state,raw?machineLabels:guest.labels,raw?undefined:guest.values);
  const {steps,note}=current.state;
  el('count').textContent=`${raw?'Interpreter':'Guest'} step ${steps.toLocaleString('en-US')}${note?' · '+note:''}`;
  if (raw) renderMachine(); else renderGuest();
}
function guestTick(state) {
  const [a,b]=data.guest[guestChoice(state.n)];
  state.n=state.n*a/b;
  state.steps++;
}
function reset(m) {
  m.state=m===guest?{n:data.n,steps:0n}:boot(data);
  m.run=new RunTrace(m.state,m===guest?guestTick:machineTick);
  if (m!==guest) return;
  // The guest can contain large unfactored operands. Never treat a composite
  // cofactor as a prime register. The table still gives the complete integer.
  const ps=new Set();
  for (let n of [data.n,...data.guest.flat()]) {
    for (let p=2n;p*p<=n && p<=10000n;p=p===2n?3n:p+2n) {
      if (n%p) continue;
      ps.add(p);while (n%p===0n) n/=p;
    }
    if (n>1n && n<=100000000n) ps.add(n);
  }
  const basis=[...ps].sort((a,b)=>Number(a-b));
  guest.labels=basis.map(String);
  guest.values=({n})=>basis.map(p=>extractPower(n,p)[1]);
}
function seek(t) {
  running=null;
  current.state=current.run.at(t);
  current.state.note='';render();
}
function load() {
  try {
    data=parseProgram(el('program').value,el('input').value);
    el('error').textContent='';
    running=null;
    reset(guest); reset(machine); render();
  } catch(error) { el('error').textContent=error.message; }
}
function step(kind) {
  const {state,run}=current;
  if (current===guest) {
    const seen=new Map();
    for (let j=0;j<(kind==='batch'?1000:1);j++) {
      const i=guestChoice(state.n);
      if (i<0) break;
      if (kind==='batch' && state.n>=(1n<<16384n)) {state.note='Batch size limit';break;}
      seen.set(state.n,state.steps);
      guestTick(state);
      state.note=`Applied #${i+1}`;
      if (state.steps%64n===0n) run.save(state);
      if (seen.has(state.n)) {
        const start=seen.get(state.n);
        state.note=`Cycle from step ${start} · period ${state.steps-start}`;break;
      }
    }
  } else {
    const before=state.steps;
    const token=running={};
    let remaining=100000;
    function chunk() {
      if (running!==token) return;
      const limit=Math.min(2048,remaining);
      state.note=advance(state,kind,(s,c)=>run.save(s,c),limit);
      remaining-=limit;
      if (remaining && state.note.startsWith('Paused')) {
        state.note='Running…';setTimeout(chunk,0);
      } else {
        running=null;
        if (kind!=='single') state.note+=` (+${(state.steps-before).toLocaleString('en-US')})`;
      }
      run.save(state);render();
    }
    return chunk();
  }
  run.save(state);render();
}
el('load').onsubmit=event=>{event.preventDefault();load()};
for (const b of document.querySelectorAll('[data-program]')) b.onclick=()=>{
  el('program').value=b.dataset.program; el('input').value=b.dataset.n; load();
};
for (const id of ['map','whole']) el(id).onclick=()=>{
  const map=id==='map';
  el('network-view').hidden=!map;
  el('priority-view').hidden=map;
  el('map').setAttribute('aria-pressed',String(map));
  el('whole').setAttribute('aria-pressed',String(!map));
  render();
};
function pause() {
  if (running) {running=null;current.state.note='Paused';}
}
el('pause').onclick=()=>{pause();render();};
el('direct').onclick=()=>{pause();current=guest;render()};
el('raw').onclick=()=>{pause();current=machine;render()};
el('restart').onclick=()=>seek(0n);
el('undo').onclick=()=>seek(current.state.steps-1n);
el('batch').onclick=()=>step('batch');
el('step').onclick=()=>step('single');
el('digit').onclick=()=>step('digit');
el('scan').onclick=()=>step('scan');
load();
