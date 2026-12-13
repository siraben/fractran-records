// Signed exponent changes in priority order, checked against verify.compile_rules.
const primes = [2,3,5,7,31,13,11,17,37,19,29,41,23];
const rows = [
  [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2, 27, -25, 0, 1, 74, -2, 0, 0, -1, 0, 3, -1],
  [-1, 1, -34, 34, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, 0, -32, 32, 0, 0, 0, 0, -1, 0, -1, 0, 0],
  [-2, 0, -32, 34, 0, -2, 0, -1, 1, 0, 1, 0, 0],
  [-2, 2, -36, 36, 0, 28, -1, 0, 0, 0, 0, 0, 0],
  [-6, 6, -32, 32, 0, 0, 0, 0, 0, 0, 0, -2, 0],
  [-7, 7, -31, 31, 0, 0, 0, 1, -1, 2, 0, 0, 0],
  [-14, 14, -24, 24, 0, 0, 0, 0, 0, 4, -1, 2, 0],
  [-15, 15, -23, 23, 0, 0, 0, 0, 0, 4, -1, -2, 1],
  [-15, 13, -23, 25, 0, -2, 0, 0, 1, 4, -1, 0, 0],
  [-22, 22, -15, 15, 0, 0, 0, 0, 0, -2, 1, 0, 0],
  [-22, 22, -15, 15, 4, -84, 2, 0, 0, 0, 0, 0, 0],
  [-22, 1, 0, 21, 0, -77, 2, 0, 0, 1, 0, -1, 0],
  [-22, 14, -15, 23, 2, -50, 1, 0, 0, 0, 0, 0, 0],
  [-18, 18, -19, 19, 0, 0, 0, 0, 0, 4, -1, 0, 0],
  [-18, 14, 0, 4, -1, 3, 0, 0, 0, 0, 0, 0, 0],
  [0, 2, -17, 15, 0, 2, 0, 0, 0, 0, 0, 0, 0],
].map(row => row.map(BigInt));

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
  const tape = guest.slice().reverse().flat().map(n => '2'+n.toString(2)).join('');
  let f = 0n;
  for (const digit of tape) f = 3n*f + BigInt(digit);
  return {guest, n:positive(input.trim()), tape, f};
}
function boot({n,f}) {
  return {x:[2n,0n,36n,0n,0n,5n,f,0n,n,2n,0n,0n,0n], steps:0n};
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
  return (x[0]===22n || x[0]===23n) && !x[1] && !x[3] && !x[4] && !x[10] && x[9]>=2n;
}
function scanReady(x) {
  return readerReady(x) && x[0]===22n && x[9]===2n && !x[6];
}
// At a mode revisit the entire path can be translated by its net delta.
// Skip only repetitions for which every guard witness still holds.
function skipCycles(state,history,start) {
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
  state.x = state.x.map((v,i) => v+count*delta[i]);
  state.steps += count*(state.steps-first.steps);
  return true;
}
function advance(state,kind) {
  if (kind==='single') {
    const i=choose(state.x);
    if (i<0) return 'Halted';
    applyRow(state,i);
    return `Applied fraction ${i+1}`;
  }
  const history=[], last=new Map();
  const clear=()=>{ history.length=0; last.clear(); };
  for (let i=0;i<10000;i++) {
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
      // Never skip over entry to either reader, even in a repeating guest.
      if (dest!==m && (dest===22n || dest===23n)) clear();
      else if (last.has(dest) && skipCycles(state,history,last.get(dest))) clear();
      if (history.length>=64) clear();
    }
    if (scanReady(state.x)) return 'Full scan';
    if (kind==='digit' && readerReady(state.x)) return 'Digit boundary';
  }
  return 'Paused at work limit — continue to resume';
}

if (typeof module !== 'undefined') {
  module.exports = {parseProgram,boot,choose,advance,readerReady,scanReady};
}
