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
  for (const id of ['step','digit','scan','batch','fast']) el(id).disabled=halt || !!running;
  el('pause').disabled=!running;
}
function guestInteger(x) {
  // Avoid expanding a huge accelerated state just to display its decimal form.
  const bits=x.reduce((n,v,j)=>n+Number(v)*Math.log2(Number(guest.program.basis[j])),0);
  if (bits>=16384) return null;
  return x.reduce((n,v,j)=>n*guest.program.basis[j]**v,1n);
}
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
  const {x}=guest.state;
  const n=guest.state.n=guestInteger(x);
  const chosen=guest.program.select(guest.state);
  renderChart(chosen);
  if (n===null) {
    setStatus(chosen<0?'Halted':'Large integer',chosen<0?'No integral product.':`Next: #${chosen+1} · ${fractionText(data.guest[chosen])}`,chosen<0);
    const factors=x.flatMap((v,i)=>v?[registerPower(guest.labels[i],v)]:[]);
    node('p',`N in factors: ${factors.join(' · ')}`);
    return;
  }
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
  el('batch').hidden=el('fast').hidden=raw;
  el('work').textContent=raw?'':guest.work;
  el('undo').disabled=!current.state.steps;
  showHistory(current.run,current.state,raw?machineLabels:guest.labels);
  const {steps,note}=current.state;
  el('count').textContent=`${raw?'Interpreter':'Guest'} step ${shortCount(steps)}${note?' · '+note:''}`;
  if (raw) renderMachine(); else renderGuest();
}
function reset(m) {
  if (m===guest) {
    m.program=counterProgram(data.guest,data.n);
    m.labels=m.program.basis.map(p=>p>100000000n?`[${p}]`:String(p));
    m.work='';
    m.state=m.program.seed(data.n);
  } else m.state=boot(data);
  m.run=new RunTrace(m.state,m===guest?m.program.tick:machineTick);
}
function seek(t) {
  pause();
  if (current===guest) guest.work='';
  current.state=current.run.at(t);
  current.state.note='';render();
}
function load() {
  try {
    data=parseProgram(el('program').value,el('input').value);
    el('error').textContent='';
    pause();
    reset(guest); reset(machine); render();
  } catch(error) { el('error').textContent=error.message; }
}
function step(kind) {
  const {state,run}=current;
  if (current===guest) {
    if (kind==='fast') {
      const token=running={};
      return runGuarded(token,guest.program,state,run,null,(reason,stats)=>{
        if (token!==running) return;
        if (reason) running=null;
        state.note=reason || 'Running…';
        guest.work=workSummary(stats);
        render();
      });
    }
    guest.work='';
    const seen=new Map();
    for (let j=0;j<(kind==='batch'?1000:1);j++) {
      const i=guest.program.select(state);
      if (i<0) break;
      if (kind==='batch' && guestInteger(state.x)===null) {state.note='Batch size limit';break;}
      seen.set(state.x.join(),state.steps);
      guest.program.tick(state,i);
      state.note=`Applied #${i+1}`;
      if (state.steps%64n===0n) run.save(state);
      if (seen.has(state.x.join())) {
        const start=seen.get(state.x.join());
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
  if (running) {running.cancel?.();running=null;current.state.note='Paused';}
}
el('pause').onclick=()=>{pause();render();};
el('direct').onclick=()=>{pause();current=guest;render()};
el('raw').onclick=()=>{pause();current=machine;render()};
el('restart').onclick=()=>seek(0n);
el('undo').onclick=()=>seek(current.state.steps-1n);
el('batch').onclick=()=>step('batch');
el('fast').onclick=()=>step('fast');
el('step').onclick=()=>step('single');
el('digit').onclick=()=>step('digit');
el('scan').onclick=()=>step('scan');
load();
