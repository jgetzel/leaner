import os, re, subprocess, sys, collections

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MARK = "/* hpl: "

src = open(os.path.join(ROOT, "gear/Gear/CText.lean")).read()
table = src[src.index("def familyPrefixes"):src.index("def familyOrder")]
PREFIXES = re.findall(r'\("([A-Za-z0-9_]+)", "([a-z.\-]+)"\)', table)
PERTYPE = re.compile(r"^hpl_[satv][0-9]")


def family(n):
    if PERTYPE.match(n):
        return "per-type"
    best = None
    for p, k in PREFIXES:
        if n.startswith(p) and (best is None or len(p) > len(best[0])):
            best = (p, k)
    return best[1] if best else ("hpl-other" if n.startswith("hpl_") else None)


def parse_cg(path):
    costs = collections.defaultdict(lambda: collections.defaultdict(int))
    fnmin = {}
    names = {}
    ob = fn = None
    last = 0
    skip = False
    total = None
    with open(path) as f:
        for line in f:
            c = line[0]
            if c.isdigit() or c in "+-*":
                parts = line.split()
                pos = parts[0]
                if pos.startswith("0x"):
                    last = int(pos, 16)
                elif pos[0] == "+":
                    last += int(pos[1:], 16) if pos[1:].startswith("0x") else int(pos[1:])
                elif pos[0] == "-":
                    last -= int(pos[1:], 16) if pos[1:].startswith("0x") else int(pos[1:])
                if skip:
                    skip = False
                    continue
                ir = int(parts[1]) if len(parts) > 1 else 0
                costs[(ob, fn)][last] += ir
                k = (ob, fn)
                if k not in fnmin or last < fnmin[k]:
                    fnmin[k] = last
                continue
            if line.startswith("calls="):
                skip = True
                continue
            m = re.match(r"^(ob|fn|fl|fi|fe|cob|cfn|cfi|cfl)=(?:\((\d+)\))?\s*(.*)$", line.rstrip("\n"))
            if m:
                kind, ident, name = m.groups()
                key = ("ob" if kind in ("ob", "cob") else "fn" if kind in ("fn", "cfn") else "fl", ident)
                if ident is not None and name:
                    names[key] = name
                val = names.get(key, name) if ident is not None else name
                if kind == "ob":
                    ob = val
                elif kind == "fn":
                    fn = val
                continue
            if line.startswith("totals:") or line.startswith("summary:"):
                total = int(line.split()[1])
    return costs, fnmin, total


def syms(binary):
    out = subprocess.run(["nm", "--defined-only", binary], capture_output=True, text=True).stdout
    m = {}
    for l in out.splitlines():
        a = l.split()
        if len(a) == 3:
            m.setdefault(a[2], int(a[0], 16))
    return m


def frames(binary, addrs):
    inp = "".join("0x%x\n" % a for a in addrs)
    out = subprocess.run(["addr2line", "-f", "-i", "-a", "-e", binary], input=inp, capture_output=True, text=True).stdout.splitlines()
    res = {}
    cur = None
    i = 0
    while i < len(out):
        l = out[i]
        if re.match(r"^0x[0-9a-f]+$", l):
            cur = int(l, 16)
            res[cur] = []
            i += 1
            continue
        fn = l
        loc = out[i + 1] if i + 1 < len(out) else "??:0"
        fl, _, ln = loc.rpartition(":")
        ln = ln.split()[0] if ln else "0"
        res[cur].append((fn, fl, int(ln) if ln.isdigit() else 0))
        i += 2
    return res


def frame_class(fn, fl, ln, cname, markline):
    if fn.startswith("mi_") or fn.startswith("_mi_"):
        return "mimalloc", None
    if fl.endswith("/" + cname) or fl == cname:
        if fn.startswith("hpl_l_") or fn.startswith("l_") or fn.startswith("lp_"):
            return ("hplrt" if "HplRt" in fn else "program"), None
        fam = family(fn)
        if fam == "startup" or fn in ("main", "run_main", "_lean_main"):
            return "startup", None
        if fam == "per-type":
            return "per-type", fn
        if ln and ln < markline:
            return "prelude:" + (fam or "other"), fn
        if fam and fam not in ("lean.h", "lean-lib"):
            return "c:" + fam, fn
        if fn.startswith("lean_"):
            return "glue", None
        return "program", None
    if fl.endswith("lean/lean.h"):
        return "lean.h", None
    if "/runtime/platform/" in fl:
        return "platform", None
    if fl.endswith(".cpp") or fn.startswith("lean_"):
        return "leanrt", None
    return "other", None


def obj_class(ob):
    b = os.path.basename(ob or "")
    if b.startswith("libc.") or b.startswith("libc-") or b.startswith("libm."):
        return "libc"
    if b.startswith("ld-linux"):
        return "ld.so"
    return "lib:" + re.sub(r"[.-][0-9].*$", "", b)


def one(d, stem):
    binary = os.path.join(d, stem)
    cfile = binary + ".c"
    cg = binary + ".cg"
    markline = 1 << 60
    with open(cfile) as f:
        for i, l in enumerate(f, 1):
            if l.startswith(MARK.strip()):
                markline = i
                break
    costs, fnmin, total = parse_cg(cg)
    rb = os.path.realpath(binary)
    sm = syms(binary)
    base = None
    for (ob, fn), lo in fnmin.items():
        if ob and os.path.realpath(ob) == rb and fn == "main" and "main" in sm:
            base = lo - sm["main"]
    if base is None:
        base = 0
    selfc = collections.Counter()
    incl = collections.Counter()
    helpers = collections.Counter()
    mine = {}
    for (ob, fn), cs in costs.items():
        if ob and os.path.realpath(ob) == rb:
            for a, ir in cs.items():
                mine[a - base] = mine.get(a - base, 0) + ir
        else:
            c = obj_class(ob)
            n = sum(cs.values())
            selfc[c] += n
            incl[c] += n
    fr = frames(binary, sorted(mine))
    cname = os.path.basename(cfile)
    for a, ir in mine.items():
        fs = fr.get(a) or [("??", "??", 0)]
        cls = [frame_class(fn, fl, ln, cname, markline) for fn, fl, ln in fs]
        selfc[cls[0][0]] += ir
        for k in set(c for c, _ in cls):
            incl[k] += ir
        if any(c.startswith("prelude:") for c, _ in cls):
            incl["prelude"] += ir
        for f in set(c.split(":", 1)[1] if ":" in c else c for c, _ in cls if c.startswith("prelude:") or c.startswith("c:") or c == "per-type"):
            incl["fam:" + f] += ir
        for h in set(n for c, n in cls if n is not None):
            helpers[h] += ir
    s = sum(selfc.values())
    return total, s, selfc, incl, helpers


def main():
    d = sys.argv[1]
    stems = sorted(f[:-3] for f in os.listdir(d) if f.endswith(".cg"))
    for stem in stems:
        prog, _, rt = stem.rpartition("-")
        try:
            total, s, selfc, incl, helpers = one(d, stem)
        except Exception as e:
            print("cshare-error\tprog=%s\trt=%s\t%s" % (prog, rt, e))
            continue
        print("cshare-total\tprog=%s\trt=%s\tcallgrind_ir=%s\tsummed=%d" % (prog, rt, total, s))
        for k in sorted(set(selfc) | set(incl)):
            print("cshare-class\tprog=%s\trt=%s\tclass=%s\tself=%d\tincl=%d" % (prog, rt, k, selfc[k], incl[k]))
        for h, ir in helpers.most_common():
            fam = family(h) or "hpl-other"
            print("cshare-helper\tprog=%s\trt=%s\tname=%s\tfamily=%s\tincl=%d" % (prog, rt, h, fam, ir))


main()
