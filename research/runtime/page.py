"""Generate the runtime experiments directly from the research listings."""
from html import escape
import json
from pathlib import Path

from .fibonacci.check import FASTER
from .gcd.compare import SEVEN, EIGHT, batched
from .hamming.check import NEW
from .interpreter.interpreter import listing as interpreter
from .pigame.pigame import listing as pigame
from .primegame.check import FAST


def listings():
    roots = json.loads(Path(__file__).with_name('rootgame').joinpath('listings.json').read_text())
    return {
        'gcd': {'Batched reload': batched(8), 'Simple reload': EIGHT, 'Seven': SEVEN},
        'rootgame': {'Batched refill': roots['batch'], 'Digit by digit': roots['digits'], 'Compact': roots['compact']},
        'pigame': {'Two batches': pigame(22), 'One batch': pigame(21)},
        'primegame': {'Odd trials': FAST},
        'interpreter': {'Biased reader': list(interpreter())},
        'fibonacci': {'Save threes': FASTER},
        'hamming': {'Borrow output': NEW},
    }


# Name, default, minimum, maximum. No computed outputs go into the seed.
INPUTS = {
    'gcd': [('a', 512, 0, 10000), ('b', 511, 0, 10000)],
    'rootgame': [('Digit index', 5, 0, 32)],
    'pigame': [('Digit index', 3, 0, 32)],
    'primegame': [('Prime no.', 31, 1, 500)],
    'interpreter': [('Guest input', 5, 1, 1000000)],
    'fibonacci': [('Return no.', 18, 1, 100)],
    'hamming': [('n', 1000000, 0, 1000000)],
}

NOTES = {
    'gcd': r'''Leave the difference in the output register and reload only the minimum. For \(M=\max(a,b)\), the worst case falls from quadratic to linear. The eight-rule batch version takes at most \((15M+43)/2\) steps. Seven takes exactly \(7a+4b-3\gcd(a,b)\). The original can still win on equal inputs.''',
    'rootgame': r'''Instead of building the full radicand, carry the partial root and remainder from one decimal place to the next. All three variants take \(\Theta(10^n)\) rather than \(\Theta(100^n)\) steps. Compact keeps every operand below \(2^{31}\). Batching is faster on some, not all, digits.''',
    'pigame': r'''Increase precision on each input decrement rather than once per unit of decimal scale. This reduces \(\log\log T(n)\) from \(\Theta(10^n)\) to \(\Theta(n)\). The 22-rule listing reaches index 3 with a cutoff of 4,056, at the price of an operand with 1,856 digits. The 21-rule listing has smaller operands but a much higher cutoff there. Try index 2 for that version. Index 0 is the units digit.''',
    'primegame': r'''From seed 10, skip even trial divisors after testing parity. Even candidates take 16 steps. The leading cost per prime candidate drops from \(14n^2\) to \(3n^2\); the growth rate for the stream is unchanged. Some operands grow to twelve digits.''',
    'interpreter': r'''The same seed encodes the guest [3/2, 1/5]. The new control restorers also supply reader units. Every halting run takes less than \(19/24\) of the original time, but uses more primes and larger operands. Compare time to halt, not the two final integers.''',
    'fibonacci': r'''From seed 3, count returns after the initial pair. Saving the threes instead of the twos reduces a return from \(3a+5b+5\) to \(3a+3b+5\) steps. This saves about 29% in the limit. The output exponents themselves force exponential time in the return number.''',
    'hamming': r'''Borrow a unit of output during copying. For input \(2^n\) the time drops from \(6n-H(n)\) to \(5n-2H(n)\), where \(H\) counts set bits. Any fixed listing needs linear time to remove all the twos.''',
}


def runtime_page(items, page, repo):
    blocks = []
    links = []
    for slug, variants in listings().items():
        data = items[slug]
        title = escape(data['title'])
        links.append(f'<a href="#{slug}">{title}</a>')
        inputs = ''.join(f'<label>{label} <input type="number" min="{lo}" max="{hi}" value="{value}" required></label>'
                         for label,value,lo,hi in INPUTS[slug])
        options, codes = [], []
        variants['Gallery'] = data['fractions']
        for name,rows in variants.items():
            options.append(f'<option>{name} · {len(rows)} fractions</option>')
            text = ', '.join(f if isinstance(f, str) else f'{f[0]}/{f[1]}' for f in rows)
            codes.append(f'<code{" hidden" if len(codes) else ""}>{escape(text)}</code>')
        status = 'Rocq checked' if slug in ('gcd','hamming','fibonacci') else 'Research · not Rocq checked'
        blocks.append(f'''<section id="{slug}"><div class="tag">{status}</div>
<h2>{title}</h2><p>{NOTES[slug]}</p>
<form class="demo"><div class="buttons"><label>Listing <select>{''.join(options)}</select></label>{inputs}</div>
<div class="buttons"><button class="primary">Run</button><button type="button" disabled>Pause</button></div>
<output>Ready</output><details><summary>Exact step count</summary><div class="steps">0</div></details>
<details><summary>Ordered fractions</summary>{''.join(codes)}</details></form>
<p class="aside"><a href="{repo}/tree/main/research/runtime/{slug}">Derivation and checks ↗</a> · <a href="{slug}.html#steps">Gallery step counts</a></p></section>''')
    body = f'''<main class="experiments"><div class="hero"><div class="tag">Runtime experiments</div>
<h1>Fewer steps</h1><p class="intro">Seven comparisons at the original fraction counts. GCD and PIGAME also have shorter variants.</p>
<p>Choose a listing and run it from the same input. The simulator counts every logical multiplication, including restorations. It accelerates guarded loops without storing a rewind timeline. Large counters can trigger a pause. Change an input or listing to start over.</p>
<nav aria-label="Experiments">{' · '.join(links)}</nav></div>{''.join(blocks)}</main>'''
    return page('Fewer steps',body,'Run faster experimental FRACTRAN listings and compare their logical step counts with the gallery.',
                ['machine','timeline','accelerate','runtime'])
