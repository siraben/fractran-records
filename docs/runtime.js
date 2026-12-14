'use strict';

// Endpoint-only runs: all answers come from the selected ordered listing.
// No cost formulas or precomputed digits are used in this page.
function experiment(slug,listing,[n,b]) {
  const pairs=listing.split(', ').map(row=>row.split('/').map(BigInt));
  const program=counterProgram(pairs);
  let input,keep,outputs=1;
  switch (slug) {
    case 'gcd': input={2:n,3:b};break;
    case 'rootgame': input={173:1,2:n};break;
    case 'pigame': input={2:n};keep=[2];break;
    case 'primegame': input={2:1,5:1};keep=[2,5];outputs=n;break;
    case 'fibonacci': input={3:1};keep=[2,3];outputs=n;break;
    case 'hamming': input={2:n};break;
    case 'interpreter': {
      const {f,d}=parseProgram('3/2, 1/5',String(n));
      input={7:8,11:1,17:f,29:n,37:d-1n};break;
    }
  }
  const basis=program.basis.map(Number);
  const watch=keep?{zero:basis.flatMap((p,j)=>keep.includes(p)?[]:[j])}:null;
  if (slug==='primegame') watch.equal=[basis.indexOf(2),basis.indexOf(5)];
  const state={steps:0n,x:basis.map(p=>BigInt(input[p]??0))};
  const reg=p=>state.x[basis.indexOf(p)];
  function result() {
    switch (slug) {
      case 'gcd': return `GCD: ${reg(5)}`;
      case 'rootgame': case 'pigame': return `Digit: ${reg(2)}`;
      case 'primegame': return `Prime: ${reg(2)}`;
      case 'fibonacci': return `Pair: (${reg(2)}, ${reg(3)})`;
      case 'hamming': return `Ones: ${reg(13)}`;
      case 'interpreter': return 'Interpreter halted';
    }
  }
  return {program,state,watch,outputs,result};
}

if (typeof document!=='undefined') for (const form of document.querySelectorAll('.experiments form')) {
  const slug=form.closest('section').id;
  const select=form.querySelector('select'),codes=form.querySelectorAll('code');
  const [start,pause]=form.querySelectorAll('button');
  const full=form.querySelector('.steps');
  let job,run;
  function stop(text,finished=false) {
    job?.cancel?.();job=null;
    start.disabled=false;pause.disabled=true;
    start.textContent=finished?'Run again':'Resume';
    form.querySelector('output').textContent=`${text} · ${shortCount(run.state.steps)} steps`;
    if (finished) run=null;
  }
  function reset() {
    job?.cancel?.();job=run=null;
    codes.forEach((code,j)=>code.hidden=j!==select.selectedIndex);
    start.disabled=false;start.textContent='Run';pause.disabled=true;
    form.querySelector('output').textContent='Ready';full.textContent='0';
  }
  function resume() {
    const token=job={};
    runGuarded(token,run.program,run.state,null,run.watch,reason=>{
      if (job!==token) return;
      full.textContent=String(run.state.steps);
      form.querySelector('output').textContent=`Running · ${shortCount(run.state.steps)} steps`;
      if (!reason) return;
      if (reason==='Output' && --run.outputs>0) {
        setTimeout(()=>{if (job===token) resume();},0);
      } else if (reason==='Output' || reason==='Halted') stop(run.result(),true);
      else stop(reason);
    });
  }
  form.oninput=reset;
  select.onchange=reset;
  pause.onclick=()=>stop('Paused');
  form.onsubmit=e=>{
    e.preventDefault();
    if (job) return;
    run??=experiment(slug,codes[select.selectedIndex].textContent,
      Array.from(form.querySelectorAll('input'),input=>input.valueAsNumber));
    start.disabled=true;pause.disabled=false;
    resume();
  };
  reset();
}
if (typeof module!=='undefined') module.exports={experiment};
