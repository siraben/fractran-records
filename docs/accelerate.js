'use strict';

// Guarded translation of observed instruction blocks. Inspired by the
// control-cycle search in https://github.com/pimlu/fractran. No arithmetic
// specific to any of the gallery's programs is used here.
const workerContext=typeof importScripts==='function';
if (workerContext) importScripts('timeline.js');
const compileAccelerated=typeof module==='undefined'?compileRules:require('./timeline.js').compileRules;

// lo[j] and hi[j] are the distances the entry state can move down or up
// in register j before a decision in this block might change. They apply
// simultaneously. null means that no upper bound was observed.
function guardedRunner(rules,state,watch=null,growthBits=16384n) {
  const {needs,select,tick}=compileAccelerated(rules);
  const history=[];
  // A growing program can exhaust browser memory in seconds once loops
  // collapse. Endpoint-only runs have room for larger registers because
  // they retain no history. Resuming starts a fresh growth allowance.
  const ceiling=(state.steps+1n)<<growthBits;
  let previous=-1;
  const stats={literal:0n,blocks:0n,skipped:0n,nested:0n};
  function guard(i) {
    const x=state.x.slice(),lo=x.slice(),hi=x.map(()=>null);
    for (const [j,v] of needs[i]) lo[j]=x[j]-v;
    // Retain one failing test for EVERY earlier row, even when the fast
    // dispatcher could omit it on this particular step.
    for (let k=0;k<i;k++) {
      for (const [j,v] of needs[k]) if (x[j]<v) {
        const slack=v-1n-x[j];
        if (hi[j]===null || slack<hi[j]) hi[j]=slack;
        break;
      }
    }
    return {i,x,lo,hi,start:state.steps};
  }
  function repeat(i,save) {
    // Try the shortest recurrence first. A missed candidate affects speed
    // only. The guard intersection, not the recurring row, proves safety.
    let tries=0;
    for (let h=history.length-1;h>=0;h--) {
      const first=history[h];
      if (first.i!==i) continue;
      if (++tries>3) break;
      const delta=state.x.map((v,j)=>v-first.x[j]);
      const lo=first.lo.slice(),hi=first.hi.slice();
      let count=null;
      for (let j=0;j<delta.length;j++) {
        for (let k=h+1;k<history.length;k++) {
          const unit=history[k];
          if (unit.lo[j]<lo[j]) lo[j]=unit.lo[j];
          const upper=unit.hi[j];
          if (upper!==null && (hi[j]===null || upper<hi[j])) hi[j]=upper;
        }
        const d=delta[j];
        if (!d || (d>0n && hi[j]===null)) continue;
        const bound=d<0n?lo[j]/(-d):hi[j]/d;
        if (count===null || bound<count) count=bound;
        if (!count) break;
      }
      if (count===0n) continue;
      const period=state.steps-first.start;
      if (count===null) return delta.every(d=>!d)?`Cycle · period ${period}`:
        `Repeating block of ${period} step${period===1n?'':'s'} · unbounded growth`;
      save(state,{period,count,delta,source:first.start});
      const skipped=count*period;
      state.steps+=skipped;
      stats.skipped+=skipped;stats.blocks++;
      if (period>BigInt(history.length-h)) stats.nested++;
      // Summarize both the first execution and the translations. For each
      // inequality the tightest slack occurs at one of the two endpoints.
      for (let j=0;j<delta.length;j++) {
        const shift=count*delta[j];
        state.x[j]+=shift;
        if (shift<0n) lo[j]+=shift;
        if (shift>0n && hi[j]!==null) hi[j]-=shift;
      }
      history.length=h;
      history.push({...first,lo,hi});
      save(state);
      return true;
    }
    return false;
  }
  function chunk(budget,save) {
    for (let k=0;k<budget;k++) {
      const i=select(state,previous);
      if (i<0) return 'Halted';
      const result=repeat(i,save);
      if (typeof result==='string') return result;
      if (result) {
        if (state.steps>=ceiling) return 'Paused · very large counters · resume to continue';
        previous=-1;continue;
      }
      const unit=guard(i);
      tick(state,i);previous=i;stats.literal++;
      if (stats.literal%256n===0n) save(state);
      if (watch) {
        // At least one forbidden factor must stay present after EACH step.
        // Otherwise check the full observation and never translate across it.
        const j=watch.zero.find(j=>state.x[j]>0n);
        if (j===undefined) {
          history.length=0;
          if (!watch.equal) return 'Output';
          const [a,b]=watch.equal;
          if (state.x[a]>0n && state.x[a]===state.x[b]) return 'Output';
          continue;
        }
        const slack=state.x[j]-1n;
        if (slack<unit.lo[j]) unit.lo[j]=slack;
      }
      if (history.length===48) history.shift();
      history.push(unit);
    }
    return '';
  }
  return {chunk,stats};
}

// One outstanding message at a time bounds the queue when the tab is hidden.
// The UI always owns a complete, seekable prefix, including on cancellation.
if (workerContext) {
  let runner,state,record;
  self.onmessage=({data})=>{
    if (data) {
      state=data.state;
      record=data.record;
      runner=guardedRunner(data.rules,state,data.watch,data.growthBits);
    }
    const points=[];
    const reason=runner.chunk(2048,record?(s,cycle)=>points.push([{x:s.x.slice(),steps:s.steps},cycle]):()=>{});
    self.postMessage({state,points,reason,stats:runner.stats});
  };
}

function runGuarded(token,program,state,trace,watch,update) {
  const save=trace?(s,c)=>trace.save(s,c):()=>{};
  const growthBits=trace?16384n:65536n;
  const runner=guardedRunner(program.rules,state,watch,growthBits);
  const startPoints=trace?.points.length;
  let worker,timer,stopped=false;
  token.cancel=()=>{stopped=true;worker?.terminate();clearTimeout(timer);};
  function report(reason,stats) {
    save(state);
    // Avoid filling the tab with checkpoints on programs that keep
    // producing distinct, non-translatable blocks. Resume is always possible.
    if (trace && !reason && trace.points.length-startPoints>=180000)
      reason='Paused · large trace · resume to continue';
    if (reason) token.cancel();
    update(reason,stats);
  }
  // Small runs complete immediately. For sustained work, continue in a
  // worker, or yield between chunks on file:// and browsers without workers.
  const reason=runner.chunk(256,save);
  report(reason,runner.stats);
  if (stopped) return;
  function fallback() {
    if (stopped) return;
    report(runner.chunk(2048,save),runner.stats);
    if (!stopped) timer=setTimeout(fallback,0);
  }
  if (location.protocol==='file:' || typeof Worker==='undefined') return fallback();
  try {worker=new Worker('accelerate.js');} catch {return fallback();}
  worker.onmessage=({data})=>{
    if (stopped) return;
    for (const [s,c] of data.points) save(s,c);
    Object.assign(state,data.state);
    for (const k of Object.keys(runner.stats)) data.stats[k]+=runner.stats[k];
    report(data.reason,data.stats);
    if (!stopped) worker.postMessage(null);
  };
  worker.onerror=()=>{
    if (!stopped) report('Worker stopped. Resume from this checkpoint.',runner.stats);
  };
  worker.postMessage({rules:program.rules,state,watch,record:!!trace,growthBits});
}
function workSummary({literal,blocks,skipped,nested}) {
  return `${shortCount(literal)} individual · ${shortCount(skipped)} steps in ${shortCount(blocks)} guarded jumps`+
    (nested?` (${shortCount(nested)} nested)`:'');
}
if (typeof module!=='undefined') module.exports={guardedRunner};
