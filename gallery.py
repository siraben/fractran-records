"""Build static GitHub Pages articles from the checked programs and HTML proofs."""
import argparse
from html import escape as esc, unescape
import json
from pathlib import Path
import re
import subprocess

from compact import factor
from program import encode, fractions, rules
from research.runtime.page import runtime_page

ROOT = Path(__file__).resolve().parent
SITE = ROOT / 'docs'
REPO = 'https://github.com/siraben/fractran-records'
PAPER = 'https://www.cs.unc.edu/~stotts/COMP210-s23/madMath/Conway87.pdf#page=10'


REFERENCES = {
    'rootgame': (59, 'Kaushik, Murphy and Weed', 'https://www.irishmathsoc.org/bull95/wef/Articles/Fractran/Fractran-wef.pdf#page=6'),
    'primegame': (9, 'Kilminster', 'https://oeis.org/A183132'),
    'hamming': (7, 'Wikipedia', 'https://en.wikipedia.org/wiki/FRACTRAN#Other_examples'),
    'fibonacci': (11, 'French Wikipedia', 'https://fr.wikipedia.org/w/index.php?title=FRACTRAN&oldid=236722987#Suite_de_Fibonacci'),
    'pigame': (40, 'Conway', PAPER.split('#')[0]+'#page=2'),
    'interpreter': (24, 'benrg', 'https://codegolf.stackexchange.com/a/246682'),
}


def product_tex(n):
    return r'\cdot '.join(str(p) if e==1 else f'{p}^{{{e}}}' for p,e in factor(n).items()) or '1'


def fraction_tex(text):
    a,b = (product_tex(int(v)) for v in text.split('/'))
    return a if b=='1' else rf'\dfrac{{{a}}}{{{b}}}'


def rule_table():
    lines = ['<div class="table-wrap"><table><thead><tr><th>Rule</th><th>Mode</th><th>Jump</th><th>Data</th></tr></thead><tbody>']
    for i,(l,h,j,ops) in enumerate(rules,3):
        mode = str(l) if l==h else f'{l}–{h}'
        lines.append(f'<tr><td>{i}</td><td>{mode}</td><td>{j:+d}</td><td>{ops or "—"}</td></tr>')
    return '\n'.join(lines+['</tbody></table></div>'])


def entries():
    for path in sorted((ROOT/'programs').glob('*/program.json')):
        data = json.loads(path.read_text())
        slug = path.parent.name
        assert re.fullmatch('[a-z0-9-]+', slug)
        assert data['fractions'] and all(re.fullmatch('[1-9][0-9]*/[1-9][0-9]*', f) for f in data['fractions'])
        assert re.fullmatch('[1-9][0-9]*', data['seed'])
        data['article'] = path.with_name('proof.html').read_text()
        data['proof'] = f'programs/{slug}/Proof.v'
        data['source'] = f'programs/{slug}/program.json'
        yield slug,data
    f,d = encode([(3,2),(1,5)])
    yield 'interpreter', dict(title='Self-interpreter',
        summary='Run a FRACTRAN program encoded in the prime exponents of a single integer.',
        seed=rf'7^8\cdot 11\cdot 17^{{{f}}}\cdot 29^5\cdot 37^{{{d-1}}}', fractions=list(fractions()),
        example='[3/2, 1/5] at 5 → 1 → halt',
        output='At the start of a full scan, X holds the guest integer. A halt means the guest halts.',
        formal='For every finite guest program and every positive input, the encoded interpreter halts if and only if the guest halts.',
        proof='proof/SharedTheorem.v', source='program.py', article=(ROOT/'site/interpreter.html').read_text().replace('<!-- rules -->',rule_table()))


def initial_math(body):
    # The gallery and article introductions use only short inline expressions.
    # Emit native MathML so these are typeset even before scripts load.
    intro, marker, rest = body.partition('<figure id="map-view">')
    inline = re.compile(r'\\\((.*?)\\\)')
    formulas = [unescape(tex) for tex in inline.findall(intro)]
    render = '''
      const katex = require('./docs/vendor/katex/katex.min.js');
      const formulas = JSON.parse(require('node:fs').readFileSync(0, 'utf8'));
      console.log(JSON.stringify(formulas.map(tex => katex.renderToString(tex, {output:'mathml'}))));
    '''
    result = subprocess.check_output(['node', '-e', render], cwd=ROOT,
                                     input=json.dumps(formulas), text=True)
    rendered = iter(json.loads(result))
    return inline.sub(lambda _: next(rendered), intro) + marker + rest


def page(title,body,description,scripts=()):
    body = initial_math(body)
    src = ''.join(f'<script defer src="{s}.js"></script>\n' for s in scripts)
    math = ''
    if r'\(' in body or r'\[' in body:
        math = '''<link rel="stylesheet" href="vendor/katex/katex.min.css">
<script defer src="vendor/katex/katex.min.js"></script><script defer src="vendor/katex/auto-render.min.js"></script>'''
    return f'''<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{esc(title)} · FRACTRAN Records</title>
<meta name="description" content="{esc(description)}">
<link rel="icon" href="favicon.svg" type="image/svg+xml">
{math}<link rel="stylesheet" href="style.css">
<script defer src="flow.js"></script><script defer src="control.js"></script><script defer src="network.js"></script>{src}<script defer src="gallery.js"></script>
</head><body>
<header><a href="./" class="brand">FRACTRAN <span>/</span> Records</a>
<nav aria-label="Main"><a href="./">Gallery</a><a href="evaluate.html">Evaluator</a><a href="{REPO}">GitHub</a></nav></header>
{body}
<footer>Flowchart notation after <a href="{PAPER}">John Conway, §7 (1987)</a> · <a href="{REPO}">Source and proofs</a> · <a href="https://creativecommons.org/licenses/by-sa/4.0/">CC BY-SA 4.0</a></footer>
</body></html>
'''


def count(data):
    n = len(data['fractions'])
    return f'{n} fraction' + ('s' if n!=1 else '')


def comparison(slug, data, linked=False):
    if slug == 'gcd':
        note = 'Minimal for comparison and reload'
        return count(data), (f'<a href="#minimality">{note}</a>. Unrestricted minimality is open.' if linked else note)
    before, name, url = REFERENCES[slug]
    if linked:
        note = f'Reference: <a href="{esc(url)}">{name}, {before} fractions</a>'
        note += ' (different input encoding).' if slug == 'interpreter' else '.'
    else:
        note = f'Reference: {name}' + (' · different encoding' if slug == 'interpreter' else '')
    return f'{before} → {count(data)}', note


def index(items):
    cards = []
    for slug,data in sorted(items.items(),key=lambda item:(item[0]!='interpreter',len(item[1]['fractions']))):
        heading, note = comparison(slug, data)
        seed = '' if slug=='interpreter' else data['seed']
        preview = (f'<div class="card-preview flow" aria-hidden="true" data-slug="{slug}" '
                   f'data-seed="{seed}" data-fractions="{" ".join(data["fractions"])}"></div>')
        cards.append(f'''<a class="card {slug}" href="{slug}.html">
<div class="tag"><span>{heading}</span> <span aria-hidden="true">↗</span></div>
<h2>{esc(data['title'])}</h2><p>{esc(data['summary'])}</p>
{preview}<div class="sample">{esc(data['example'])}<small>{note}</small></div></a>''')
    return page('Gallery',f'''<main class="catalog">
<div class="hero"><div class="tag">Program gallery</div><h1>FRACTRAN Records</h1>
<p class="intro">Take a positive integer. Multiply it by the first fraction that gives an integer, then try the list again from the beginning. If no fraction works, stop.</p>
<p>Start with the self-interpreter: fourteen fractions run a program encoded in the input itself. An arrow between counts means reference → current listing, not a lower bound.</p>
<a href="runtime.html">Compare faster experimental listings →</a></div>
<div class="cards">{''.join(cards)}</div>
<section><h2>Reading a flowchart</h2>
<p>Conway’s adder starts at \\(2^a 3^b\\). Each trip around the loop trades one factor of 3 for one factor of 2. The last number is \\(2^{{a+b}}\\).</p>
<figure><div class="flow" id="adder"></div><figcaption>The loop has priority. When 2/3 no longer applies, take the exit to stop.</figcaption></figure>
<p>For example, starting at 18 gives \\(18 \\to 12 \\to 8\\). The exponents start at 1 and 2 and finish at 3 and 0. <a href="evaluate.html">Try a program of your own.</a></p></section></main>''',
                'Explore compact FRACTRAN programs with interactive flowcharts, worked examples and Rocq proofs, including a 14-fraction self-interpreter.', ['machine'])


def cost_table(slug, rows):
    bound = {
        'hamming': r'For exponent \(n\), the runtime is \(6n-H(n)=\Theta(n)\).',
        'gcd': r'For maximum input exponent \(M\ge1\), the worst case is \(3M(M+1)/2+1\).',
        'fibonacci': r'Return \(n\) takes \(\Theta(\varphi^n)\) steps from the seed.',
        'primegame': r'Candidate \(n\) costs \(\Theta(n f(n))\) for least divisor \(f(n)>1\).',
        'rootgame': r'Digit \(n\) takes \(\Theta(100^n)\) steps.',
        'pigame': r'For digit \(n\), \(\log\log T(n)=\Theta(10^n)\).',
        'interpreter': r'Each nonempty scan costs \(\Theta(F+nK)\) for tape value \(F\), guest input \(n\) and \(K\) marks tried.',
    }[slug]
    first, result, note = {
        'primegame': ('Output no.', 'Prime', 'Cumulative from seed 10, excluding the seed as an output.'),
        'fibonacci': ('Return no.', 'Pair', 'Cumulative from (0, 1). Each return adds the cost of a full update.'),
        'gcd': ('Inputs', 'GCD', 'From each input pair to halt, including conversion to the output prime.'),
        'hamming': ('Input', 'Ones', 'From each input exponent to halt.'),
        'interpreter': ('Guest input', 'Guest result', 'Interpreter steps to halt for the guest [3/2, 1/5], including tape loading and the final failed scan. The middle column shows the guest’s own final integer.'),
        'rootgame': ('Index', 'Seed', 'Exact counts from a fresh seed to halt.'),
        'pigame': ('Index', 'Seed', 'From a fresh, untagged seed to the first subsequent power of two. The tag 89 saves one step. Index 0 is exact; &gt; marks a proven lower bound, not a measured count.'),
    }[slug]
    lines = ''.join(f'<tr><th scope="row">{esc(str(a))}</th><td>{esc(str(b))}</td><td>{esc(c)}</td></tr>\n'
                    for a,b,c in rows)
    return f'''<h3 id="steps">How many steps?</h3>
<p>{bound} <a href="#cost">Runtime proof</a> · <a href="runtime.html#{slug}">Try faster listings</a></p>
<p class="aside">One step is one successful multiplication, including control restoration. {note}</p>
<table class="costs"><thead><tr><th scope="col">{first}</th><th scope="col">{result}</th><th scope="col">Steps</th></tr></thead>
<tbody>{lines}</tbody></table>'''


def article(slug,data,counts):
    fs = data['fractions']
    is_self = slug=='interpreter'
    buttons = ('<button id="digit">Next digit</button><button id="scan">Next scan</button>' if is_self
               else '<button id="batch">100 steps</button><button id="observe">Next output</button>')
    heading, note = comparison(slug, data, linked=True)
    listing = ''.join(rf'<li>\({fraction_tex(f)}\)</li>' for f in fs)
    decimals = ''.join(f'<li><code>{f}</code></li>' for f in fs)
    seed = data['seed'] if is_self else product_tex(int(data['seed']))
    seed_text = rf'\({seed}\)'
    if not is_self and seed!=data['seed']:
        seed_text += f" = {data['seed']}"
    source = f'{REPO}/blob/main/'
    graph_key = {
        'gcd': 'Nodes show the control factor (1, 7 or 13). Pairing uses 11 to store the minimum.',
        'rootgame': 'Nodes show powers of 173. Each arrow includes restoration by rule 1. During restoration the destination is marked.',
        'interpreter': r'Node \(m_i\) stands for \(2^i 7^{8-i}\).',
        'pigame': r'Node \(m_i\) stands for \(5^i 13^{6-i}\); 1 and 89 are separate states.',
        'hamming': 'Nodes show the powers of 3 and 7 in the integer.',
        'primegame': 'Nodes show the powers of 3 and 7 in the integer.',
        'fibonacci': 'Nodes show the powers of 5 and 7 in the integer.',
    }[slug]
    if slug in ('interpreter','pigame'):
        graph_key += ' Edges include restoration by rules 1 and 2. During restoration the destination is marked.'
    def number(label, key, value, maximum=10000):
        return f'<label>{label} <input id="{key}" type="number" min="0" max="{maximum}" required value="{value}"></label>'
    inputs = {
        'rootgame': number('Digit index', 'index', 1, 32),
        'pigame': number('Digit index', 'index', 0, 32) + '<label><input id="tagged" type="checkbox"> Include 89</label>',
        'gcd': number('a', 'a', 6) + number('b', 'b', 4),
        'fibonacci': number('a', 'a', 0) + number('b', 'b', 1),
        'hamming': number('n', 'n', 13, 1000000),
        'primegame': '<label>Start <select id="start-kind"><option>Original seed 10</option><option>Before candidate</option></select></label><label>Candidate <input id="candidate" type="number" min="2" max="10000" required value="2"></label>',
        'interpreter': '<label>Guest program <input id="program" maxlength="2100" value="3/2, 1/5"></label><label>Input N <input id="input" inputmode="numeric" maxlength="30" required value="5"></label>'
    }[slug]
    query = f'<form id="query" class="buttons">{inputs}<button>Load input</button></form><div id="query-error" role="alert"></div>'
    acceleration = '' if is_self else '''<div class="acceleration"><label><input type="checkbox" id="accelerate" checked> Accelerate loops</label><span id="work"></span></div>'''
    hint = ('Next output repeats a block at once only when the same fractions must win and no output can be missed. '
            'Uncheck Accelerate loops for literal execution. Step and 100 steps always run literally. '
            'Very large traces pause to limit memory use. Press Next output again to resume.')
    if is_self:
        hint = 'Next scan first loads the guest, then runs to a restart or halt. Back moves one multiplication, even inside an accelerated block. Each click allows 100,000 accelerated iterations. <a href="evaluate.html">Trace the guest directly.</a>'
    elif slug=='pigame':
        hint += ' Only index 0 finishes in practical time, even with acceleration. See the <a href="#steps">step bounds</a> below.'
    body = f'''<main class="entry" data-slug="{slug}">
<div class="hero"><div class="tag">{heading} · <a href="./">All programs</a></div>
<h1>{esc(data['title'])}</h1><p class="intro">{esc(data['summary'])}</p>
<p class="aside">{note}</p>
<div class="actions"><a href="#run">Trace</a><a href="#steps">Step counts</a><a href="#listing">Listing</a><a href="#proof">Proof</a><a href="{source}{data['proof']}">Rocq ↗</a></div></div>
<section id="run"><h2>Follow the program</h2><p>{esc(data['output'])}</p>
{query}<p class="aside">Start at <span id="seed" data-integer="{'' if is_self else data['seed']}">{seed_text}</span>.</p>
<div class="switch" role="group" aria-label="Diagram view"><button id="map" aria-pressed="true">Flowchart</button><button id="whole" aria-pressed="false">Priority order</button><button id="choices" aria-pressed="false">Control node</button></div>
<p class="aside">Drag to pan, scroll or pinch to zoom, and double-click to fit.</p>
<figure id="map-view"><div class="flow" id="network"></div>
<figcaption>{graph_key} Arrows show the multiplier on the remaining factors. A blank label means 1. Try single, double, triangle, then triangle with chevron. Commas separate successive choices. Dotted boxes group related states. The highlighted caption names the current phase.</figcaption></figure>
<figure id="whole-view" hidden><div class="flow" id="diagram"></div>
<figcaption>From A, try each fraction in order. Follow the upper path back to A after a multiplication. A double arrow skips a failed test. {'The final integer rule always applies if reached.' if fs[-1].endswith('/1') else 'The last exit halts.'}</figcaption></figure>
<figure id="node-view" hidden><div class="flow" id="control"></div>
<figcaption>Split off all factors of <span id="markers"></span>. The left node shows their product. Each arrow multiplies the remaining integer by its label (blank means 1) and replaces the control factor with the number at the right. Try arrows from top to bottom: single, double, triangle, triangle with chevron, then numbered priorities. A # marks the original rule.</figcaption></figure>
<div class="console"><div class="buttons"><button id="back">← Back</button><button id="restart">Reset</button><button class="primary" id="step">Step →</button>{buttons}<button id="pause" disabled>Pause</button></div>
{acceleration}<div aria-live="polite"><div class="tag" id="position"></div><div id="factors"></div><div id="value"></div><div id="observation"></div><div id="operation"></div></div>
<div id="timeline"></div></div>
<noscript>Enable JavaScript for the flowchart and controls. The listing and proof are below.</noscript>
<p class="aside">{hint}</p>
{cost_table(slug, counts)}
<h3 id="listing">The {count(data)}</h3><ol class="listing factored">{listing}</ol>
<details><summary>Decimal fractions</summary><ol class="listing decimal">{decimals}</ol></details>
<p class="aside"><a href="{source}{data['source']}">Program source ↗</a>{' · <a href="'+source+'programs/prime-search/EIGHT.md">Search and reconstruction ↗</a>' if slug=='primegame' else ''}</p></section>
<section id="proof">{data['article']}
<aside class="scope"><h3>What Rocq checks</h3><p>{esc(data['formal'])}</p>
<a href="{source}{data['proof']}">Read the formal proof ↗</a></aside></section></main>'''
    scripts = ['machine','trace','timeline'] if is_self else ['timeline','accelerate']
    return page(data['title'],body,data['summary'],scripts)


def pages():
    items = dict(entries())
    yield 'index.html',index(items)
    yield 'runtime.html',runtime_page(items,page,REPO)
    counts = json.loads(subprocess.check_output(['node','step_counts.cjs'], cwd=ROOT))
    for slug,data in items.items():
        yield f'{slug}.html',article(slug,data,counts[slug])


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    for name,html in pages():
        path = SITE/name
        if args.check:
            if not path.exists() or path.read_text()!=html:
                raise SystemExit(f'Stale {path}: run python3 gallery.py')
        else:
            path.write_text(html)
