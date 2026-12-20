import json, subprocess, sys, os

path = os.path.abspath(sys.argv[1]); text = open(path).read(); uri = "file://" + path
p = subprocess.Popen(["lean", "--server"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
nid = 0
diags = []
def send(m):
    b = json.dumps(m).encode(); p.stdin.write(b"Content-Length: %d\r\n\r\n" % len(b) + b); p.stdin.flush()
def recv():
    n = 0
    while True:
        l = p.stdout.readline()
        if not l: raise SystemExit("server closed")
        if l.lower().startswith(b"content-length:"): n = int(l.split(b":")[1])
        if l in (b"\r\n", b"\n"): break
    return json.loads(p.stdout.read(n))
def call(method, params):
    global nid; nid += 1; send({"jsonrpc": "2.0", "id": nid, "method": method, "params": params})
    while True:
        m = recv()
        if m.get("id") == nid and "method" not in m: return m
        if m.get("method") == "textDocument/publishDiagnostics": diags[:] = m["params"]["diagnostics"]
        if "method" in m and "id" in m: send({"jsonrpc": "2.0", "id": m["id"], "result": None})
send({"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {"processId": None, "rootUri": None, "capabilities": {}}})
while recv().get("id") != 0: pass
send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}}})
assert "error" not in call("textDocument/waitForDiagnostics", {"uri": uri, "version": 1}), "waitForDiagnostics"
r = call("textDocument/inlayHint", {"textDocument": {"uri": uri}, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 10**6, "character": 0}}})
assert "error" not in r, r
lines = text.split("\n")
hints = r["result"]
w = call("textDocument/codeAction", {"textDocument": {"uri": uri}, "range": {"start": {"line": len(lines) - 2, "character": 0}, "end": {"line": len(lines) - 2, "character": 1}}, "context": {"diagnostics": []}})
assert "error" not in w, w
for d in diags: print("diag %d:%d severity %d `%s`" % (d["range"]["start"]["line"] + 1, d["range"]["start"]["character"], d["severity"], d["message"].split("\n")[0][:90]))
for h in hints:
    l, c = h["position"]["line"], h["position"]["character"]
    print("hint %d:%d after `%s` label `%s` tooltip `%s`" % (l + 1, c, lines[l][:c].split()[-1] if lines[l][:c].split() else "", h["label"].strip(), h.get("tooltip", {}).get("value", "")))
for a in w["result"]:
    if a.get("kind") != "quickfix": continue
    ch = a["edit"]["changes"] if "changes" in a["edit"] else {d["textDocument"]["uri"]: d["edits"] for d in a["edit"]["documentChanges"]}
    for e in ch[uri]:
        s, t = e["range"]["start"], e["range"]["end"]
        print("action %d:%d-%d:%d `%s` -> `%s` title `%s`" % (s["line"] + 1, s["character"], t["line"] + 1, t["character"], lines[s["line"]][s["character"]:t["character"]] if s["line"] == t["line"] else "?", e["newText"], a["title"]))
send({"jsonrpc": "2.0", "id": 99, "method": "shutdown"}); send({"jsonrpc": "2.0", "method": "exit"})
