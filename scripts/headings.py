"""Cosmetic clean-up after pruning: drop one-line section headers that no longer head any
declaration, and empty `namespace X ... end X` or `section ... end` pairs."""
import re
from pathlib import Path
n = 0
for p in Path('TreeLean').rglob('*.lean'):
    t = o = p.read_text()
    for _ in range(5):
        t = re.sub(r'(?m)^/-! #+ [^\n]*-/\n\s*\n(?=(/-! #+ |end\b|namespace |section\b))', '', t)
        t = re.sub(r'(?m)^/-! #+ [^\n]*-/\n\s*(?=(end\b))', '', t)
        t = re.sub(r'(?m)^namespace (\S+)\n\s*end \1\n', '', t)
        t = re.sub(r'(?m)^section( \S+)?\n\s*end\1?\n', '', t)
        t = re.sub(r'\n{3,}', '\n\n', t)
    if t != o:
        p.write_text(t); n += 1
print('files cleaned:', n)
