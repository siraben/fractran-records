const assert=require('node:assert/strict');
const {RunTrace,counterProgram,compileRules}=require('./docs/timeline.js');
const {guardedRunner}=require('./docs/accelerate.js');

function fast(rules,s,watch=null,budget=50000,trace=new RunTrace(s,compileRules(rules).tick)) {
  const start=s.steps;
  const runner=guardedRunner(rules,s,watch);
  const reason=runner.chunk(budget,(v,c)=>trace.save(v,c));
  trace.save(s);
  assert.equal(s.steps-start,runner.stats.literal+runner.stats.skipped);
  return {s,reason,trace,stats:runner.stats};
}

// A growing register enables a higher-priority rule long before the source
// empties. Also check that a valid output inside an otherwise safe loop wins.
const transfer=[[0n,-7n,1n],[-1n,1n,0n]];
const seed={x:[20n,0n,0n],steps:0n};
const interrupted=fast(transfer,structuredClone(seed));
assert.deepEqual(interrupted.trace.at(8n).x,[13n,0n,1n]);
assert.equal(interrupted.s.steps,22n);
const power=fast([[-1n,0n],[1n,0n]],{x:[100000000000000000n,9n],steps:0n},{zero:[0]});
assert.equal(power.reason,'Output');
assert.equal(power.s.steps,100000000000000000n);
assert.match(fast([[0n]],{x:[3n],steps:0n}).reason,/Cycle/);
assert.match(fast([[1n]],{x:[3n],steps:0n}).reason,/unbounded/);

// Translate an inner block with a period too large for literal replay, and
// then translate the whole nested loop. All arithmetic must stay exact.
const size=10n**35n;
const nestedRules=[[0n,-1n,1n],[-1n,size,-size]];
const nestedSeed={x:[size,size,0n],steps:0n};
const nested=fast(nestedRules,structuredClone(nestedSeed));
assert.equal(nested.reason,'Halted');
assert(nested.stats.nested>0n && nested.stats.literal<10n);
assert.equal(nested.s.steps,(size+1n)**2n-1n);
for (const round of [0n,1n,2n,size/2n,size]) for (const offset of [0n,1n,size/2n,size]) {
  const t=round*(size+1n)+offset;
  assert.deepEqual(nested.trace.at(t),{x:[size-round,size-offset,offset],steps:t});
}
// Restart a compressed run from a checkpoint that precedes the old frontier.
const prefix=new RunTrace(nestedSeed,compileRules(nestedRules).tick);
fast(nestedRules,structuredClone(nestedSeed),null,2,prefix);
const resumed=fast(nestedRules,prefix.at(4n),null,100,prefix);
assert.deepEqual(resumed.s,nested.s);
assert.deepEqual(prefix.at(nested.s.steps-1n),nested.trace.at(nested.s.steps-1n));

// Check split cofactors, cancellation and arbitrary seeds in the evaluator.
const a=1000000007n,b=1000000009n;
const guest=counterProgram([[a*b,a*a],[1n,b]],a**3n);
assert.deepEqual(guest.basis,[a,b]);
assert.deepEqual(fast(guest.rules,guest.seed(a**3n)).s,{x:[0n,0n],steps:6n});

// Differential replay against a naive selector, independent of the fast
// dispatcher's sparse comparisons and previous-instruction optimization.
function compare(rules,initial,watch,budget) {
  const {s,reason,trace}=fast(rules,structuredClone(initial),watch,budget);
  const x=initial.x.slice();
  const matches=()=>watch && watch.zero.every(j=>!x[j]) && (!watch.equal ||
    (x[watch.equal[0]]>0n && x[watch.equal[0]]===x[watch.equal[1]]));
  const select=()=>rules.findIndex(r=>r.every((v,j)=>x[j]+v>=0n));
  for (let t=0n;t<s.steps;t++) {
    if (t) assert(!matches(),'skipped an output');
    if (s.steps<100n || t%101n===0n) assert.deepEqual(trace.at(t).x,x);
    const i=select();assert(i>=0);
    rules[i].forEach((v,j)=>x[j]+=v);
  }
  assert.deepEqual(s.x,x);
  if (reason==='Output') assert(matches());
  if (reason==='Halted') assert.equal(select(),-1);
  return {reason,s};
}
let random=12345;
function draw(n) {random=(Math.imul(random,1664525)+1013904223)>>>0;return random%n;}
for (let trial=0;trial<500;trial++) {
  const rules=Array.from({length:1+draw(7)},()=>Array.from({length:3},()=>BigInt(draw(7)-3)));
  const s={x:[BigInt(draw(60)),BigInt(draw(30)),BigInt(draw(8))],steps:0n};
  compare(rules,s,trial%2?null:{zero:[2],equal:[0,1]},32);
}
for (const slug of ['primegame','fibonacci','pigame','hamming','rootgame','gcd']) {
  const data=require(`./programs/${slug}/program.json`);
  const m=counterProgram(data.fractions.map(f=>f.split('/').map(BigInt)));
  const seed=m.seed(BigInt(data.seed));
  const allowed={primegame:[2n,5n],fibonacci:[2n,3n],pigame:[2n]}[slug];
  const watch=allowed?{zero:m.basis.flatMap((p,j)=>allowed.includes(p)?[]:[j])}:null;
  if (slug==='primegame') watch.equal=allowed.map(p=>m.basis.indexOf(p));
  for (let i=0;i<(slug==='primegame'||slug==='fibonacci'?10:1);i++) {
    const {s,reason}=compare(m.rules,seed,watch,50000);
    assert.equal(reason,watch?'Output':'Halted');
    seed.x=s.x;
  }
}
console.log('Guarded acceleration: priority, output barriers, nested replay, 500 generated programs and six listings passed');
