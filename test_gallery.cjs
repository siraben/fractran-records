// Exercise the factor-labelled control view independently of SVG layout.
const assert = require('node:assert/strict');
const fs = require('node:fs');
const {factorText,fractionText}=require('./docs/flow.js');
const {layout,networkState}=require('./docs/network.js');
Object.assign(globalThis,{factorText});
assert.equal(factorText(1n),'1');
assert.equal(factorText(2n**100n*17n**9n),'2¹⁰⁰·17⁹');
assert.equal(fractionText([8408717260453125n,89n]),'(3⁷·5⁶·7⁵·11⁴)/89');
assert.equal(fractionText([4719n,1n]),'3·11²·13');
const {controls,controlPart,outgoing} = require('./docs/control.js');
Object.assign(globalThis,{controlPart,controls});
const katex = require('./docs/vendor/katex/katex.min.js');
const {counterProgram}=require('./docs/timeline.js');
// Nontrivial digit queries must follow the same priorities as the literal
// integer program, including the optional 89 tag and restoration rows.
for (const [slug,seed] of [['pigame',8n],['pigame',89n*8n],['rootgame',173n*16n]]) {
  const pairs=require(`./programs/${slug}/program.json`).fractions.map(f=>f.split('/').map(BigInt));
  const m=counterProgram(pairs),s=m.seed(seed);
  let n=seed;
  for (let step=0;step<5000;step++) {
    const i=pairs.findIndex(([a,b])=>n*a%b===0n);
    assert(i>=0);
    assert.equal(m.select(s),i);
    n=n*pairs[i][0]/pairs[i][1];
    m.tick(s);
  }
  assert.equal(m.basis.reduce((v,p,i)=>v*p**BigInt(s.x[i]),1n),n);
}
const {parseProgram,boot,choose,advance} = require('./docs/machine.js');
for (const slug of ['index','evaluate',...Object.keys(controls)]) {
  const html=fs.readFileSync(`docs/${slug}.html`,'utf8');
  assert.match(html,/<meta name="description" content="[^"]+"/);
  if (slug==='index' || slug==='evaluate') assert(!html.includes('vendor/katex/'),slug);
  if (slug!=='evaluate') {
    const intro=html.split('<figure id="map-view">')[0];
    assert(intro.includes('<math '),slug);
    assert(!intro.includes('\\('),slug);
  }
}
for (const [slug,ps] of Object.entries(controls)) {
  const path=`docs/${slug}.html`;
  const html=fs.readFileSync(path,'utf8');
  assert(html.includes('<table class="costs">'),slug);
  const pairs=[...html.matchAll(/<li><code>(\d+)\/(\d+)<\/code><\/li>/g)].map(m=>[BigInt(m[1]),BigInt(m[2])]);
  assert(pairs.length>0);
  const listing=html.split('<ol class="listing factored">')[1].split('</ol>')[0];
  const labels=[...listing.matchAll(/<li>\\\((.*?)\\\)<\/li>/g)].map(m=>m[1]);
  const product=s=>s.split('\\cdot ').reduce((n,f)=>{
    const [,p,e]=f.match(/^(\d+)(?:\^\{(\d+)\})?$/);
    return n*BigInt(p)**BigInt(e||1);
  },1n);
  assert.deepEqual(labels.map(label=>{
    const m=label.match(/^\\dfrac\{(.+)\}\{(.+)\}$/);
    return m?[product(m[1]),product(m[2])]:[product(label),1n];
  }),pairs);
  const math=[...html.matchAll(/\\\(([\s\S]*?)\\\)|\\\[([\s\S]*?)\\\]/g)];
  assert(math.length>0,slug);
  for (const m of math) {
    const tex=(m[1]||m[2]).replaceAll('&lt;','<').replaceAll('&gt;','>').replaceAll('&amp;','&');
    katex.renderToString(tex,{throwOnError:true,displayMode:!!m[2]});
  }
  const self=slug==='interpreter';
  const sample=self?boot(parseProgram('1/2','4')):null;
  let n;
  if (self) n=7n**8n*11n*17n**2n*29n**4n*37n;
  else {
    const data=JSON.parse(fs.readFileSync(`programs/${slug}/program.json`));
    n=BigInt(data.seed);
    assert.deepEqual(pairs.map(f=>f.join('/')),data.fractions);
  }
  const map=layout(slug);
  const folded=self || slug==='pigame'?2:slug==='rootgame'?1:0;
  const shown=new Set(map.edges.flatMap(e=>e.ids));
  for (let i=folded+1;i<=pairs.length;i++) assert(shown.has(i),`${slug} missing #${i}`);
  for (const [id] of map.nodes) {
    const edges=map.edges.filter(e=>e.from===id);
    assert(edges.length<=4);
    const ids=edges.flatMap(e=>e.ids);
    assert.deepEqual(ids,[...ids].sort((a,b)=>a-b));
    for (const edge of edges) for (const i of edge.ids) {
      const control=k=>{
        if (folded!==2) return BigInt(k);
        if (k==='off') return 1n;
        if (k==='tag') return 89n;
        const m=BigInt(k);
        return self?2n**m*7n**(8n-m):5n**m*13n**(6n-m);
      };
      const [u,v]=pairs[i-1].map(n=>controlPart(n,ps));
      const start=control(id);
      assert.equal(start%v,0n);
      let target=start/v*u;
      for (const [a,b] of pairs.slice(0,folded)) while (target%b===0n) target=target/b*a;
      assert.equal(target,control(edge.to),`${slug} ${id} row ${i}`);
    }
  }
  const reached=new Set();
  for (let k=0;k<3000;k++) {
    const c=controlPart(n,ps), v=n/c;
    const choices=outgoing(pairs,c,ps);
    const selected=choices.find(row=>v%row.den===0n);
    const i=pairs.findIndex(([a,b])=>n*a%b===0n);
    assert.equal(selected?.i??-1,i,slug);
    if (self) assert.equal(choose(sample.x),i);
    if (i===-1) break;
    reached.add(i);
    if (i>=folded) {
      const from=networkState(slug,sample || {n});
      assert(map.edges.some(e=>e.from===from && e.ids.includes(i+1)),`${slug} ${from} missing row ${i+1}`);
    }
    const [a,b]=pairs[i];
    n=n*a/b;
    assert.equal(n,selected.dest*(v/selected.den)*selected.num);
    if (self) advance(sample,'single');
  }
  console.log(`${slug}: ${math.length} expressions and ${reached.size} rules checked in control view`);
}
