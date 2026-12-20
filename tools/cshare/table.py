import collections, os, re, sys

OUT = sys.argv[1]
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
RTS = ["lean", "leaner"]
FAMS = ["int", "array", "release", "pass", "per-type", "string", "reuse", "boundary", "hpl-other"]
RTC = ("leanrt", "mimalloc", "platform", "libc", "ld.so", "glue")
PERTYPE = re.compile(r"^(hpl_[satv])[0-9]+_")


def path(name):
    p = os.path.join(OUT, name)
    return p if os.path.exists(p) else None


def fields(line, start):
    return dict(x.split("=", 1) for x in line.split()[start:] if "=" in x)


def pct(n, t):
    return "%.1f" % (100.0 * n / t) if n else "0"


def rtkey(key):
    return (key[0], RTS.index(key[1]) if key[1] in RTS else len(RTS))


totals, rows, helpers = {}, collections.defaultdict(dict), collections.defaultdict(dict)
if path("share.tsv"):
    for line in open(path("share.tsv")):
        f = line.rstrip("\n").split("\t")
        kv = dict(x.split("=", 1) for x in f[1:] if "=" in x)
        key = (kv.get("prog"), kv.get("rt"))
        if f[0] == "cshare-total":
            totals[key] = int(kv["summed"])
        elif f[0] == "cshare-class":
            rows[key][kv["class"]] = (int(kv["self"]), int(kv["incl"]))
        elif f[0] == "cshare-helper" and int(kv["incl"]) > 0:
            helpers[key][kv["name"]] = (kv["family"], int(kv["incl"]))

perf = {}
if path("runs.txt"):
    for line in open(path("runs.txt")):
        kv = fields(line, 1)
        if kv.get("instr_u", "NA").isdigit():
            perf[(kv["prog"], kv["rt"])] = int(kv["instr_u"])

cm, cmfam = {}, collections.defaultdict(lambda: [0, 0])
if path("cmodel.tsv"):
    for line in open(path("cmodel.tsv")):
        f = line.rstrip("\n").split("\t")
        if len(f) < 4 or f[2] != "c-model":
            continue
        if f[3].startswith("fns="):
            kv = dict(x.split("=", 1) for x in f[3:] if "=" in x)
            cm[(f[0], f[1])] = (int(kv["fns"]), int(kv["modelled"]))
        elif f[3] == "family":
            kv = dict(x.split("=", 1) for x in f[5:] if "=" in x)
            c = cmfam[(f[4], f[1])]
            c[0] += int(kv["fns"])
            c[1] += int(kv["sole"])


def g(key, k, i=1):
    return rows[key].get(k, (0, 0))[i]


progs = sorted(set(p for p, _ in totals))
if totals:
    cols = ["Ir", "perf vs Ir", "prelude"] + FAMS + ["lean.h", "HplRt", "rt C", "helpers"] + (["c-model fns/modelled"] if cm else [])
    print("### Per program (% of the program's instructions)")
    print("| program | rt | " + " | ".join(cols) + " |")
    print("|" + "---|" * (len(cols) + 2))
    for key in sorted(totals):
        t = totals[key]
        r = rows[key]
        rtc = sum(g(key, k, 0) for k in r if k in RTC or k.startswith("lib:"))
        pv = perf.get(key)
        nh = sum(1 for fam, _ in helpers[key].values() if fam not in ("hpl-other", "boundary"))
        cells = ["%.2fG" % (t / 1e9), ("%+.1f%%" % (100.0 * (pv - t) / t)) if pv else "NA", pct(g(key, "prelude"), t)] + \
                [pct(g(key, "fam:" + f), t) for f in FAMS] + \
                [pct(g(key, "lean.h", 0), t), pct(g(key, "hplrt", 0), t), pct(rtc, t), str(nh)]
        if cm:
            cells.append("%d/%d" % cm[key] if key in cm else "NA")
        print("| %s | %s | %s |" % (key[0], key[1], " | ".join(cells)))

    print()
    print("### Per family, over the %d programs (inclusive; the corpus share is weighted by instructions)" % len(progs))
    print("| family | rt | corpus share (incl, weighted by instructions) | mean over programs | programs over 1% | largest (program, %) |")
    print("|---|---|---|---|---|---|")
    for fam in FAMS:
        for rt in RTS:
            keys = [k for k in totals if k[1] == rt]
            if not keys:
                continue
            ps = {k[0]: 100.0 * g(k, "fam:" + fam) / totals[k] for k in keys}
            share = 100.0 * sum(g(k, "fam:" + fam) for k in keys) / sum(totals[k] for k in keys)
            top = max(sorted(ps), key=lambda p: ps[p])
            largest = "%s %.1f" % (top, ps[top]) if any(g(k, "fam:" + fam) for k in keys) else "-"
            print("| %s | %s | %.2f%% | %.2f%% | %d | %s |" % (fam, rt, share, sum(ps.values()) / len(ps), sum(1 for v in ps.values() if v > 1.0), largest))

    merged = collections.defaultdict(dict)
    for key, hs in helpers.items():
        for name, (fam, ir) in hs.items():
            m = PERTYPE.sub(r"\1#_", name)
            old = merged[m].get(key, (fam, 0))
            merged[m][key] = (fam, max(old[1], ir))
    hot = []
    for m, per in merged.items():
        best = max(sorted(per), key=lambda k: per[k][1] / totals[k])
        hot.append((100.0 * per[best][1] / totals[best], m, next(iter(per.values()))[0], len(per), best))
    hot.sort(key=lambda h: (-h[0], h[1]))
    print()
    print("### Hottest helpers (per-type hashes elided)")
    print("| helper (hpl_a#: per-type, hash elided) | family | programs/rt reaching it (of %d) | largest share (program/rt, %% incl) |" % len(totals))
    print("|---|---|---|---|")
    for share, m, fam, n, best in hot[:int(os.environ.get("HOT", "30"))]:
        print("| %s | %s | %d | %s/%s %.1f |" % (m, fam, n, best[0], best[1], share))

if path("csize.txt"):
    cs = {}
    for line in open(path("csize.txt")):
        if line.startswith("csize "):
            kv = fields(line, 1)
            cs[(kv["prog"], kv["rt"])] = kv
    print()
    print("### Prelude share of C and clang")
    print("| program | rt | C bytes | bytes before the prelude mark | clang -O3 -flto=thin -c instructions: prelude-only TU / whole file | -O3, no LTO | -O0 |")
    print("|---|---|---|---|---|---|---|")

    def cc(kv, k):
        a, b = int(kv[k + "_prelude"]), int(kv[k])
        return "%.2fG / %.2fG (%.0f%%)" % (a / 1e9, b / 1e9, 100.0 * a / b)

    for key in sorted(cs, key=rtkey):
        kv = cs[key]
        if "bytes" not in kv:
            print("| %s | %s | build failed | | | | |" % key)
            continue
        b, pb = int(kv["bytes"]), int(kv["prelude_bytes"])
        print("| %s | %s | %d | %d (%.0f%%) | %s | %s | %s |" % (key[0], key[1], b, pb, 100.0 * pb / b, cc(kv, "cc_thin"), cc(kv, "cc_o3"), cc(kv, "cc_o0")))

if cm:
    src = open(os.path.join(ROOT, "gear/Gear/CText.lean")).read()
    order = re.findall(r'"([a-z.\-]+)"', src[src.index("def familyOrder"):].split("\n\n", 1)[0])
    n = len(set(p for p, _ in cm))
    print()
    print("### -T c-model per family (sum over the %d programs)" % n)
    print("- " + ". ".join("%s: fns=%d, modelled=%d" % (rt, sum(v[0] for k, v in cm.items() if k[1] == rt), sum(v[1] for k, v in cm.items() if k[1] == rt)) for rt in RTS) + ".")
    print()
    print("| family | " + " | ".join("%s: fns with a leaf / sole blocker" % rt for rt in RTS) + " |")
    print("|---|" + "---|" * len(RTS))
    for fam in order:
        print("| %s | %s |" % (fam, " | ".join("%d / %d" % tuple(cmfam[(fam, rt)]) for rt in RTS)))
