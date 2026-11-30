"""Delete the declarations that `scripts/Dead.lean` reports as unused.

A source range is deleted when no live declaration overlaps it. A `set_option ... in`
line directly in front of a deleted range is deleted with it. Usage:
    lake env lean scripts/Dead.lean > ranges.tsv && python3 scripts/prune.py ranges.tsv
"""
import re, sys
from collections import defaultdict
from pathlib import Path

ranges = defaultdict(list)
for line in Path(sys.argv[1]).read_text().splitlines():
    if not line.strip():
        continue
    mod, s, e, flag, name = line.split('\t')
    ranges[mod].append((int(s), int(e), flag == 'live'))

total = 0
for mod, rs in ranges.items():
    live = [(s, e) for s, e, l in rs if l]
    dead = [(s, e) for s, e, l in rs if not l]
    kill = set()
    for s, e in dead:
        if any(not (le < s or ls > e) for ls, le in live):
            continue
        kill.update(range(s, e + 1))
    if not kill:
        continue
    path = Path(mod.replace('.', '/') + '.lean')
    lines = path.read_text().splitlines(keepends=True)
    for s in sorted(kill):
        if s - 1 not in kill and s - 2 >= 0 and re.match(r'\s*(set_option|open) .* in\s*$', lines[s - 2]):
            kill.add(s - 1)
    out = [l for i, l in enumerate(lines, 1) if i not in kill]
    text = re.sub(r'\n{3,}', '\n\n', ''.join(out))
    path.write_text(text)
    total += len(kill)
print('deleted lines:', total)
