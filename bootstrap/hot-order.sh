#!/usr/bin/env bash
set -euo pipefail
bin=$(realpath "$1"); shift; t=$(mktemp -d)
for f in "$@"; do
  (cd "$(dirname "$f")" && valgrind --tool=callgrind --callgrind-out-file="$t/cg.out" "$bin" "$(basename "$f")" --runtime leaner -o "$t/o.c" > /dev/null 2>&1)
  python3 -I - "$t/cg.out" <<'EOF'
import sys,re
ids={}
for l in open(sys.argv[1],errors='replace'):
    m=re.match(r'^c?fn=\((\d+)\)(?: (.*))?$',l.rstrip('\n'))
    if m:
        if m.group(2): ids[m.group(1)]=m.group(2)
        if l.startswith('fn=') and ids.get(m.group(1)): print(ids[m.group(1)])
EOF
done | awk '!s[$0]++' | grep -v '^0x\| \|(' > "$t/names"
nm --defined-only "$bin" | awk '{print $3}' | sort -u > "$t/defs"
echo "hot-order: listed=$(wc -l < "$t/names") found=$(sort -u "$t/names" | comm -12 - "$t/defs" | wc -l)" >&2
cat "$t/names"; rm -rf "$t"
