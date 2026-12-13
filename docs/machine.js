// Signed exponent changes in priority order, checked against verify.compile_rules.
const primes = [3,2,5,7,37,11,17,19,29,23,13,31];
const rows = [
  [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [-2, 6, -11, 7, 0, 0, 0, 0, 0, 0, 0, -1],
  [-2, 2, -11, 11, 0, 0, 0, -1, 0, 0, 0, 0],
  [-2, 2, -11, 11, 0, 1, -1, 0, 0, 0, 0, 0],
  [-4, 4, -9, 9, 0, 0, 0, 1, -1, 0, 0, 0],
  [-6, 6, -7, 7, 0, 0, 0, 0, -1, 0, 0, 0],
  [-6, 6, -6, 6, 0, 0, 0, 0, 0, 0, 2, -1],
  [-6, 6, -7, 7, 0, 0, 0, 0, 0, 0, -2, 0],
  [-11, 11, -2, 2, 0, 0, 0, 1, 0, -1, -2, 1],
  [-11, 7, -2, 6, 0, 0, 0, 1, 1, -1, 0, 0],
  [-12, 12, 0, 0, 1, -2, 1, 0, 0, 0, 0, 0],
  [-12, 1, 0, 11, 0, -1, 1, 0, 0, 0, -1, 0],
  [-12, 10, -1, 3, -1, 1, 0, 0, 0, 0, 2, 0],
  [-13, 13, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0],
  [-10, 8, 0, 2, -1, 1, 0, 0, 0, 0, 0, 0],
  [-1, 3, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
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
  const fields = guest.slice().reverse().flat();
  if (fields.reduce((sum,k)=>sum+k+1n,0n)>4096n) throw Error('Unary tape exceeds 4,096 bits. Try smaller fractions.');
  const tape = fields.map(k=>'1'+'0'.repeat(Number(k))).join('');
  const f = tape ? BigInt('0b'+tape) : 0n;
  return {guest, n:positive(input.trim()), tape, f};
}
function boot({n,f}) {
  return {x:[12n,0n,1n,0n,0n,f,0n,n,0n,0n,0n,0n], steps:0n};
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
  return (x[0]===12n || x[0]===13n) && !x[1] && !x[3] && !x[4] && !x[9];
}
function scanReady(x) {
  return readerReady(x) && x[0]===12n && !x[6];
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
      if (dest!==m && (dest===12n || dest===13n)) clear();
      else if (last.has(dest) && skipCycles(state,history,last.get(dest))) clear();
      if (history.length>=64) clear();
    }
    if (readerReady(state.x) && !state.x[5]) return 'Halted';
    if (scanReady(state.x)) return 'Full scan';
    if (kind==='digit' && readerReady(state.x)) return 'Digit boundary';
  }
  return 'Paused at work limit — continue to resume';
}

if (typeof module !== 'undefined') {
  module.exports = {parseProgram,boot,choose,advance,readerReady,scanReady};
}
