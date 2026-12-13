"""Priority-preserving acceleration for interval-mode FRACTRAN programs."""


def dispatch(code, width, primes):
    # Fold the initial 2/3 and 5/7 restorations into every transition.
    assert code[:2] == [{2: 1, 3: -1}, {5: 1, 7: -1}]
    table = [[] for _ in range(width + 1)]
    for row in code[2:]:
        change = {i: row[p] for i, p in enumerate(primes) if p in row}
        need = [(i, -v) for i, v in change.items() if v < 0]
        jump = row.get(2, 0) + row.get(3, 0)
        for m in range(-row.get(2, 0), width + row.get(5, 0) + 1):
            table[m].append((need, change, m + jump))
    return table


def leap(history, index, state):
    """Repeat a path returning to the same mode. None means unbounded."""
    delta = [x-y for x,y in zip(state, history[index][0])]
    repeats = None
    for _, guards in history[index:]:
        # Each recorded guard is slack + sign * displacement >= 0.
        for i, sign, slack in guards:
            loss = -sign * delta[i]
            if loss > 0:
                bound = slack // loss
                if not bound:
                    return 0
                if repeats is None or bound < repeats:
                    repeats = bound
    if repeats:
        for i, v in enumerate(delta):
            state[i] += repeats * v
    return repeats


def run(table, mode, state, limit, observe=None, scan_mode=30):
    seen = set()
    history, last = [], {}
    for _ in range(limit):
        if observe is not None and mode == scan_mode:
            # Never skip across an observation, including a newly enabled one.
            history.clear()
            last.clear()
            if observe(state):
                return None
        key = (mode, tuple(state))
        if observe is None:
            if key in seen:
                return False
            seen.add(key)

        guards = []
        for need, change, dest in table[mode]:
            for i, v in need:
                if state[i] < v:
                    # One failed test suffices to keep this earlier rule disabled.
                    guards.append((i, -1, v-1-state[i]))
                    break
            else:
                break
        else:
            return True

        # Batch stationary runs, recording the tightest slack over the run
        # so an enclosing cycle can repeat this exact number of steps safely.
        count = 1
        if dest == mode and (observe is None or mode != scan_mode or need):
            bounds = [state[i] // v for i, v in need]
            for i, _, slack in guards:
                gain = change.get(i, 0)
                if gain > 0:
                    bounds.append(1 + slack // gain)
            if not bounds:
                return False
            count = min(bounds)
        guards.extend((i, 1, state[i]-v) for i, v in need)
        if count > 1:
            guards = [(i, s, slack + min(0, s*change.get(i, 0))*(count-1))
                      for i, s, slack in guards]
        if len(history) >= 64:
            history.clear()
            last.clear()
        if dest != mode and (observe is None or mode != scan_mode):
            last[mode] = len(history)
        history.append((key[1], guards))
        for i, v in change.items():
            state[i] += count * v
        if dest != mode and dest in last:
            skipped = leap(history, last[dest], state)
            if skipped is None:
                return False
            if skipped:
                history.clear()
                last.clear()
        mode = dest
    raise TimeoutError('simulator step budget exhausted')
