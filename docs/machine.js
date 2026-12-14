// Signed exponent changes in priority order, checked against program.compile_rules.
const primes = [2,3,7,5,19,11,17,13,29,23,37,31];
const rows = [
  [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 6, -6, 0, 1, 1, -1, 0, 0, 0, 1, -1],
  [0, 0, -8, 8, 0, 0, 0, -1, 0, 0, 0, 0],
  [0, 0, -8, 8, 0, 2, -1, 0, 0, 0, 0, 0],
  [-1, 1, -7, 7, 0, 0, 0, 1, -1, 0, 0, 0],
  [-6, 6, -2, 2, 0, 0, 0, 0, -1, 0, 0, 0],
  [-4, 4, -4, 4, 0, 0, 0, 1, 0, -1, -1, 1],
  [-4, 2, -4, 6, 0, 0, 0, 1, 1, -1, 0, 0],
  [-5, 5, -2, 2, 2, -4, 1, 0, 0, 0, 0, 0],
  [-5, 0, -1, 6, 0, -2, 1, 0, 0, 0, 0, 0],
  [-5, 5, -2, 2, 0, 0, 0, -1, 0, 1, 0, 0],
  [-4, 3, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0],
  [0, 1, -4, 3, 0, 0, 0, 0, 0, 0, 0, 0],
].map(row => row.map(BigInt));

const machineFractions = rows.map(row=>[1n,-1n].map(sign=>
  row.reduce((v,e,j)=>e*sign>0n?v*BigInt(primes[j])**(e*sign):v,1n)).join('/'));

function parseProgram(text, input) {
  const positive = s => {
    if (!/^\d{1,30}$/.test(s) || BigInt(s) < 1n) throw Error('Enter positive integers of at most 30 digits.');
    return BigInt(s);
  };
  const parts = text.trim() ? text.trim().split(/[,\s]+/) : [];
  if (parts.length > 32) throw Error('Use at most 32 fractions.');
  const guest = parts.map(item => {
    const fields = item.split('/');
    if (fields.length !== 2) throw Error('Use fractions like 3/2, 1/5 separated by spaces or commas.');
    return fields.map(positive);
  });
  function gcd(a,b) {
    while (b) [a,b] = [b,a%b];
    return a;
  }
  const d = guest.reduce((m,[,b])=>m/gcd(m,b)*b,1n);
  const fields = guest.slice().reverse().map(([a,b])=>a*(d/b));
  if (fields.reduce((sum,k)=>sum+k+1n,0n)>4096n) throw Error('Unary tape exceeds 4,096 bits. Try smaller fractions.');
  const tape = fields.map(k=>'1'+'0'.repeat(Number(k))).join('');
  const f = tape ? BigInt('0b'+tape) : 0n;
  return {guest, n:positive(input.trim()), tape, f, d};
}
function boot({n,f,d}) {
  return {x:[0n,0n,8n,0n,0n,1n,f,0n,n,0n,d-1n,0n], steps:0n};
}
const needs = rows.map(row => row.flatMap((v,i) => v<0n ? [[i,-v]] : []));
function choose(x, guards) {
  for (let i=0; i<rows.length; i++) {
    const miss = needs[i].find(([p,n]) => x[p]<n);
    if (!miss) {
      if (guards) for (const [p,n] of needs[i]) guards.push([p,1n,x[p]-n]);
      return i;
    }
    // Keeping one failing comparison per earlier row preserves priority.
    if (guards) guards.push([miss[0],-1n,miss[1]-1n-x[miss[0]]]);
  }
  return -1;
}
function applyRow(state,i) {
  state.x = state.x.map((v,j) => v+rows[i][j]);
  state.steps++;
}
function restore(state) {
  const x = state.x;
  state.steps += x[1]+x[3];
  x[0]+=x[1]; x[2]+=x[3]; x[1]=x[3]=0n;
}
function readerReady(x) {
  return x[0]===5n && !x[1] && !x[3] && !x[4] && !x[9];
}
function scanReady(x) {
  return readerReady(x) && !x[6];
}
// At a mode revisit the entire path can be translated by its net delta.
// Skip only repetitions for which every guard witness still holds.
function skipCycles(state,history,start,checkpoint) {
  const first = history[start];
  const delta = state.x.map((v,i) => v-first.x[i]);
  let count = null;
  for (let i=start;i<history.length;i++) {
    for (const [p,sign,slack] of history[i].guards) {
      const loss = -sign*delta[p];
      if (loss<=0n) continue;
      const bound = slack/loss;
      if (!bound) return false;
      if (count===null || bound<count) count=bound;
    }
  }
  if (count===null) return false;
  const period=state.steps-first.steps;
  // The guard proof above also lets the timeline replay any prefix of this skip.
  if (checkpoint) checkpoint(state,{period,delta,count});
  state.x = state.x.map((v,i) => v+count*delta[i]);
  state.steps += count*period;
  if (checkpoint) checkpoint(state);
  return true;
}
function advance(state,kind,checkpoint,limit=100000) {
  if (kind==='single') {
    const i=choose(state.x);
    if (i<0) return 'Halted';
    applyRow(state,i);
    return `Applied fraction ${i+1}`;
  }
  const history=[], last=new Map();
  const clear=()=>{ history.length=0; last.clear(); };
  for (let i=0;i<limit;i++) {
    if (checkpoint && i%64===0) checkpoint(state);
    if (state.x[1] || state.x[3]) restore(state);
    else {
      const guards=[];
      const row=choose(state.x,guards);
      if (row<0) return 'Halted';
      const m=state.x[0];
      last.set(m,history.length);
      history.push({x:state.x,steps:state.steps,guards});
      applyRow(state,row);
      restore(state);
      const dest=state.x[0];
      // Do not skip the reader boundary in a repeating guest.
      if (dest!==m && dest===5n) clear();
      else if (last.has(dest) && skipCycles(state,history,last.get(dest),checkpoint)) clear();
      if (history.length>=64) clear();
    }
    // An empty suffix still moves X into B before halting.
    if (choose(state.x)<0) return 'Halted';
    if (scanReady(state.x)) return 'Full scan';
    if (kind==='digit' && readerReady(state.x)) return 'Digit boundary';
  }
  return 'Paused at work limit — continue to resume';
}

if (typeof module !== 'undefined') {
  module.exports = {parseProgram,boot,choose,advance,readerReady,scanReady};
}
