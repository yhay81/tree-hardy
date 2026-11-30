"""Remove scaffolding left empty by prune.py: empty `mutual` blocks and `variable`/`include`
lines that are followed only by blank lines, comments, or the end of their scope."""
import re
from pathlib import Path
changed = 0
for p in Path('TreeLean').rglob('*.lean'):
    t = p.read_text()
    o = t
    t = re.sub(r'\nmutual\s*\nend\n', '\n', t)
    lines = t.split('\n')
    keep = [True] * len(lines)
    for i, l in enumerate(lines):
        if re.match(r'(variable|include|omit|open)\b', l) and not l.rstrip().endswith(' in'):
            j = i + 1
            # continuation lines of a multi-line variable
            while j < len(lines) and lines[j].startswith(' '):
                j += 1
            k = j
            while k < len(lines) and (lines[k].strip() == '' or lines[k].startswith('/-!') or re.match(r'(variable|include|omit|open)\b|\s', lines[k])):
                k += 1
            if k == len(lines) or re.match(r'end\b', lines[k]):
                for m in range(i, j):
                    keep[m] = False
    t = '\n'.join(l for l, k in zip(lines, keep) if k)
    t = re.sub(r'\n{3,}', '\n\n', t)
    if t != o:
        p.write_text(t); changed += 1
print('files tidied:', changed)
