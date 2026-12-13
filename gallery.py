"""Build static GitHub Pages articles from the checked programs and HTML proofs."""
import argparse
from html import escape as esc
import json
from pathlib import Path
import re

from program import encode, fractions, rules

ROOT = Path(__file__).resolve().parent
SITE = ROOT / 'docs'
REPO = 'https://github.com/siraben/fractran-records'
PAPER = 'https://www.cs.unc.edu/~stotts/COMP210-s23/madMath/Conway87.pdf#page=10'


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
        seed=f'7⁸ · 11 · 17^{f} · 29⁵ · 37^{d-1}', fractions=list(fractions()),
        example='[3/2, 1/5] at 5 → 1 → halt',
        output='At the start of a full scan, X holds the guest integer. A halt means the guest halts.',
        formal='For every finite guest program and every positive input, the encoded interpreter halts if and only if the guest halts.',
        proof='proof/SharedTheorem.v', source='program.py', article=(ROOT/'site/interpreter.html').read_text().replace('<!-- rules -->',rule_table()))


def page(title,body,scripts=()):
    src = ''.join(f'<script defer src="{s}.js"></script>\n' for s in scripts)
    return f'''<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>{esc(title)} · FRACTRAN Records</title>
<link rel="stylesheet" href="vendor/katex/katex.min.css"><link rel="stylesheet" href="style.css">
<script defer src="vendor/katex/katex.min.js"></script><script defer src="vendor/katex/auto-render.min.js"></script>
<script defer src="flow.js"></script>{src}<script defer src="gallery.js"></script>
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


def index(items):
    cards = []
    for slug,data in sorted(items.items(),key=lambda item:(item[0]!='primegame',len(item[1]['fractions']))):
        preview = ''
        if slug=='primegame':
            preview = '<div class="prime-preview" data-fractions="'+' '.join(data['fractions'])+'"></div>'
        cards.append(f'''<a class="card {slug}" href="{slug}.html">
<div class="tag">{count(data)} <span aria-hidden="true">↗</span></div>
<h2>{esc(data['title'])}</h2><p>{esc(data['summary'])}</p>
<div class="sample">{esc(data['example'])}</div>{preview}</a>''')
    return page('Gallery',f'''<main class="catalog">
<div class="hero"><div class="tag">Program gallery</div><h1>FRACTRAN Records</h1>
<p class="intro">Take a positive integer. Multiply it by the first fraction that gives an integer, then try the list again from the beginning. If no fraction works, stop.</p>
<p>Choose a program to follow its arrows, try a run and read the proof. Counts refer to the listed fractions. They are not lower bounds.</p></div>
<div class="cards">{''.join(cards)}</div>
<section><h2>Reading a flowchart</h2>
<p>Conway’s adder starts at \\(2^a 3^b\\). Each trip around the loop trades one factor of 3 for one factor of 2. The last number is \\(2^{{a+b}}\\).</p>
<figure><div class="flow" id="adder"></div><figcaption>The single arrow has priority. When 2/3 no longer applies, take the double arrow to stop.</figcaption></figure>
<p>For example, starting at 18 gives \\(18 \\to 12 \\to 8\\). The exponents start at 1 and 2 and finish at 3 and 0. <a href="evaluate.html">Try a program of your own.</a></p></section></main>''')


def article(slug,data):
    fs = data['fractions']
    is_self = slug=='interpreter'
    buttons = ('<button id="digit">Next digit</button><button id="scan">Next scan</button>' if is_self
               else '<button id="batch">100 steps</button><button id="observe">Next output</button>')
    listing = ''.join(f'<li><code>{f}</code></li>' for f in fs)
    source = f'{REPO}/blob/main/'
    body = f'''<main class="entry" data-slug="{slug}">
<div class="hero"><div class="tag">{count(data)} · <a href="./">All programs</a></div>
<h1>{esc(data['title'])}</h1><p class="intro">{esc(data['summary'])}</p>
<div class="actions"><a href="#run">Trace</a><a href="#listing">Listing</a><a href="#proof">Proof</a><a href="{source}{data['proof']}">Rocq ↗</a></div></div>
<section id="run"><h2>Follow the program</h2><p>{esc(data['output'])}</p>
<p class="aside">Start at <code id="seed">{esc(data['seed'])}</code>.</p>
<div class="switch" role="group" aria-label="Diagram view"><button id="whole" aria-pressed="true">Whole program</button><button id="choices" aria-pressed="false">Control node</button></div>
<figure id="whole-view"><div class="flow" id="diagram"></div>
<figcaption>Start at A. Try each group left to right. A single arrow returns to A with the first integral product. A double arrow skips a failed group without multiplying. {'The final integer rule always applies if reached.' if fs[-1].endswith('/1') else 'The last exit halts.'}</figcaption></figure>
<figure id="node-view" hidden><div class="flow" id="control"></div>
<figcaption>Split off all factors of <span id="markers"></span>. The left node shows their product. Each arrow multiplies the remaining integer by its label (blank means 1) and replaces the control factor with the number at the right. Try arrows from top to bottom: single, double, triangle, triangle with chevron, then numbered priorities. A # marks the original rule.</figcaption></figure>
<div class="console"><div aria-live="polite"><div class="tag" id="position"></div><div id="value"></div><div id="observation"></div><div id="operation"></div></div>
<div class="buttons"><button id="back">← Back</button><button id="restart">Reset</button><button class="primary" id="step">Step →</button>{buttons}</div></div>
<noscript>Enable JavaScript for the flowchart and controls. The listing and proof are below.</noscript>
<p class="aside">{'Next scan first loads the guest [3/2, 1/5] at 5. Then it runs to a restart or halt. <a href="evaluate.html">Change the guest.</a>' if is_self else 'Next output stops at the next observation, halt or 50,000 steps. A pause is not a halt.'}</p>
<h3 id="listing">The {count(data)}</h3><ol class="listing">{listing}</ol>
<p class="aside"><a href="{source}{data['source']}">Program source ↗</a>{' · <a href="'+source+'programs/prime-search/EIGHT.md">Search and reconstruction ↗</a>' if slug=='primegame' else ''}</p></section>
<section id="proof">{data['article']}
<aside class="scope"><h3>What Rocq checks</h3><p>{esc(data['formal'])}</p>
<a href="{source}{data['proof']}">Read the formal proof ↗</a></aside></section></main>'''
    return page(data['title'],body,['control'] + (['machine','trace'] if is_self else []))


def pages():
    items = dict(entries())
    yield 'index.html',index(items)
    for slug,data in items.items():
        yield f'{slug}.html',article(slug,data)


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
