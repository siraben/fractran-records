// Supplement the unaccelerated tests with the first zero digit (index 13).
const assert = require('node:assert/strict');
const {counterProgram} = require('../../../docs/timeline.js');
const {guardedRunner} = require('../../../docs/accelerate.js');
const programs = require('./listings.json');

// Formula column at n = 13 from check.py, not used to drive the execution.
const costs = {digits: 154971662664010n, compact: 201760726928506n, batch: 157464166984454n};
for (const [name, listing] of Object.entries(programs)) {
  const pairs = listing.map(f => f.split('/').map(BigInt));
  const program = counterProgram(pairs);
  const s = program.seed(173n << 13n);
  const runner = guardedRunner(program.rules, s, null);
  assert.equal(runner.chunk(50000, () => {}), 'Halted');
  assert(s.x.every(x => x === 0n));
  assert.equal(s.steps, costs[name]);
  console.log(`${name}: n=13, halt at 1, ${s.steps} steps (guarded acceleration)`);
}
