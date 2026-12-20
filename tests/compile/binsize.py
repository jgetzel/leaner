#!/usr/bin/env python3
import collections, json, os, re, subprocess, sys
args = [a for a in sys.argv[1:] if a != '--json']; as_json = '--json' in sys.argv
if len(args) != 2: sys.exit("usage: tests/compile/binsize.py LINK.map EXECUTABLE [--json]; link with -Wl,-Map=LINK.map")
mapf, exe = args
OWNED = ('.text', '.rodata', '.data', '.data.rel.ro', '.eh_frame', '.gcc_except_table', '.init_array', '.fini_array', '.tdata')
def origin(f):
    m = re.search(r'lib([\w+.-]+?)\.a\(', f)
    return m.group(1) if m else os.path.basename(f.split('(')[0])
by = collections.defaultdict(collections.Counter); cur = pend = None
for line in open(mapf, errors='replace'):
    m = re.match(r'^\s+[0-9a-f]+\s+[0-9a-f]+\s+([0-9a-f]+)\s+\d+\s+(\S+)\s*$', line)
    if m and re.fullmatch(r'\.[\w.]+', m.group(2)): cur = m.group(2); continue
    m = re.match(r'^\s+[0-9a-f]+\s+[0-9a-f]+\s+([0-9a-f]+)\s+\d+\s+(\S.*:\(.*\))\s*$', line)
    if m:
        if cur in OWNED: by[origin(m.group(2).split(':(')[0])][cur] += int(m.group(1), 16)
        continue
    m = re.match(r'^(\.[\w.]+)\s', line)
    if m: cur = m.group(1); pend = None; continue
    m = re.match(r'^ (\S+)\s+0x[0-9a-f]+\s+0x([0-9a-f]+)\s+(\S.*)$', line) or \
        (pend and re.match(r'^()\s+0x[0-9a-f]+\s+0x([0-9a-f]+)\s+(\S.*)$', line))
    if m:
        if cur in OWNED: by[origin(m.group(3))][cur] += int(m.group(2), 16)
        pend = None; continue
    pend = re.match(r'^ (\S+)$', line)
sects = {}
for l in subprocess.run(['readelf', '-SW', exe], capture_output=True, text=True, check=True).stdout.splitlines():
    m = re.match(r'\s*\[\s*\d+\]\s+(\S+)\s+(\S+)\s+[0-9a-f]+\s+[0-9a-f]+\s+([0-9a-f]+)', l)
    if m and m.group(2) != 'NOBITS' and m.group(1) not in OWNED: sects[m.group(1)] = int(m.group(3), 16)
rows = sorted(((o, sum(c.values()), dict(c.most_common())) for o, c in by.items() if sum(c.values())), key=lambda r: (-r[1], r[0]))
other = sorted(((s, n) for s, n in sects.items() if n), key=lambda r: (-r[1], r[0]))
total = os.path.getsize(exe)
if as_json:
    print(json.dumps({'executable': exe, 'total': total, 'origins': [{'origin': o, 'bytes': n, 'sections': s} for o, n, s in rows],
                      'sections': [{'section': s, 'bytes': n} for s, n in other]}))
else:
    for o, n, s in rows: print(f"binsize origin={o} bytes={n} " + ' '.join(f"{k}={v}" for k, v in s.items()))
    for s, n in other: print(f"binsize section={s} bytes={n}")
    o, s = sum(r[1] for r in rows), sum(n for _, n in other)
    print(f"binsize total file={total} origins={o} sections={s} headers_and_padding={total - o - s}")
