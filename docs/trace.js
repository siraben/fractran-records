'use strict';

const byId = id => document.getElementById(id);
// The interpreter counts both trials in tenths.
const fractions = [[15, 10], [2, 10]];

// Each success decreases the exponent of 2 or 5, so these traces are finite.
function trials(n) {
  const trace = [];
  let i = 0;
  while (i < fractions.length) {
    const [a, d] = fractions[i];
    const q = Math.floor(n * a / d);
    const r = n * a % d;
    const units = n * a;
    const equation = `${n} × ${a}/${d} = ${q}` + (r ? ` + ${r}/${d}` : '');
    const explain = !r ? `An integer. Keep ${q} and restart at the first fraction.`
      : i === 0 ? `Not an integer. Keep ${n} and try the second fraction.`
      : `Not an integer. Neither fraction works at ${n}, so the guest halts.`;
    trace.push({n, i, q, r, units, equation, explain});
    if (r) i++;
    else { n = q; i = 0; }
  }
  return trace;
}

let trace, position;
function show(index) {
  position = index;
  const {n, i, q, r, units, equation, explain} = trace[position];
  byId('counter').textContent = `Trial ${position+1} of ${trace.length} · Input ${n}`;
  byId('first').classList.toggle('active', i === 0);
  byId('second').classList.toggle('active', i === 1);
  byId('equation').textContent = equation;
  byId('explain').textContent = explain;
  byId('quotient').textContent = q;
  byId('remainder').textContent = r;
  byId('units').textContent = units;
  byId('prev').disabled = position === 0;
  byId('next').disabled = position === trace.length - 1;
}
function reset() {
  trace = trials(Number(byId('start').value));
  show(0);
}
byId('start').addEventListener('change', reset);
byId('prev').addEventListener('click', () => show(position-1));
byId('next').addEventListener('click', () => show(position+1));
byId('reset').addEventListener('click', reset);
reset();
