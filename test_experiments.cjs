// Exercise the exact lists embedded in the runtime comparison page, not
// just the programs used by the individual research scripts.
const assert=require('node:assert/strict');
const {readFileSync}=require('node:fs');
const {guardedRunner}=require('./docs/accelerate.js');
const {experiment}=require('./docs/runtime.js');
global.counterProgram=require('./docs/timeline.js').counterProgram;
global.parseProgram=require('./docs/machine.js').parseProgram;
const html=readFileSync('docs/runtime.html','utf8');
const tests={
  gcd:[[512,511],'GCD: 1',[3861,4601,5625,393985]],
  hamming:[[13],'Ones: 3',[59,75]],
  fibonacci:[[18],'Pair: (2584, 4181)',[32922,46450]],
  primegame:[[10],'Prime: 29',[8796,44274]],
  rootgame:[[3],'Digit: 4',[37169,41166,47886,8487830]],
  interpreter:[[5],'Interpreter halted',[11209325,21827299]],
  pigame:[[0],'Digit: 3',[868,868,1850]],
};
for (const [slug,[params,result,steps]] of Object.entries(tests)) {
  const body=html.split(`<section id="${slug}">`)[1].split('</section>')[0];
  const listings=Array.from(body.matchAll(/<code(?: hidden)?>([^<]+)<\/code>/g),m=>m[1]);
  assert.equal(listings.length,steps.length);
  const counts=listings.map(code=>code.split(', ').length);
  assert.equal(counts[0],counts.at(-1));
  assert(counts.every(n=>n<=counts[0]));
  for (const [i,listing] of listings.entries()) {
    const run=experiment(slug,listing,params);
    for (let j=0;j<run.outputs;j++) {
      const engine=guardedRunner(run.program.rules,run.state,run.watch);
      assert.equal(engine.chunk(50000,()=>{}),run.watch?'Output':'Halted',slug);
    }
    assert.equal(run.result(),result,slug);
    assert.equal(run.state.steps,BigInt(steps[i]),slug);
  }
}
console.log('All seven runtime comparisons passed');
