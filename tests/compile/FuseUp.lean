import Leaner.Annot.Expect
def go (n : Nat) (acc : Array Nat) : Nat → Array Nat
  | 0 => acc
  | i + 1 => go n (acc.push (n - i - 1)) i

def goAt (t : Array Nat) (n : Nat) (acc : Array Nat) : Nat → Array Nat
  | 0 => acc
  | i + 1 => goAt t n (acc.push t[n - i - 1]!) i

def goShift (n : Nat) (acc : Array Nat) : Nat → Array Nat
  | 0 => acc
  | i + 1 => goShift (n + 1) (acc.push (n - i - 1)) i

@[noinline, expect decl,
  c "^/\\* hpl: " under "-Z enable=wf-strict",
  c "^/\\* hpl: " under "-Z enable=wf-strict -Z no-unbox"] def upMap (k : Nat) : Array Float := (go k (Array.mkEmpty k) k).map (fun i => i.toFloat * 2.0)
@[noinline, expect decl] def upSum (k : Nat) : Nat := (go k (Array.mkEmpty k) k).foldl (· + ·) 0
@[noinline, expect decl] def upAt (k : Nat) (t : Array Nat) : Nat := (goAt t k (Array.mkEmpty k) k).foldl (· * 3 + ·) 0
@[noinline, expect decl] def upBelow (k : Nat) : Nat := (go (k + 2) (Array.mkEmpty k) k).foldl (· * 3 + ·) 0
@[noinline, expect decl] def upShift (k : Nat) : Nat := (goShift k (Array.mkEmpty k) k).foldl (· * 3 + ·) 0
@[noinline, expect decl] def upOnto (k : Nat) : Array Float := (go k #[7, 8] k).map (fun i => i.toFloat)
@[noinline, expect decl] def rangeMap (k : Nat) : Array Float := (Array.range k).map (fun i => i.toFloat * 0.5)
@[noinline, expect decl] def rangeDot (k : Nat) (v : Array Float) : Float :=
  (Array.zipWith (· * ·) ((Array.range k).map (·.toFloat)) v).foldl (· + ·) 0.0
@[noinline, expect decl] def ofFnSum (k : Nat) : Nat := (Array.ofFn (n := k) fun i => i.val * i.val).foldl (· + ·) 0

@[expect run,
  variant "-Z" "disable=namerules",
  herr "^fuse\\tupMap(\\._hpl_r)?\\t.*\\tfused\\t[^\\t]*\\tcounted up from its bound$" under "--explain",
  herr "^fuse\\tupSum\\t.*\\tfused\\t[^\\t]*\\tcounted up from its bound$" under "--explain",
  herr "^fuse\\tupAt\\t.*\\tfused\\t[^\\t]*\\tcounted up from its bound$" under "--explain",
  herr "^fuse\\trangeMap(\\._hpl_r)?\\t.*\\tfused\\t[^\\t]*\\tcounted up from its bound$" under "--explain",
  herr "^fuse\\trangeDot(\\._hpl_r)?\\t.*\\tfused\\t[^\\t]*\\tcounted up from its bound$" under "--explain",
  herr "^fuse\\tofFnSum\\t.*\\tfused\\t[^\\t]*\\tcounted up from its bound$" under "--explain",
  herr "^fuse\\tupMap(\\._hpl_r)?\\t[^\\t]*\\tgo\\t[^\\t]*Array.mapMUnsafe.map[^\\t]*\\tfused\\t" under "--explain",
  herr "^fuse\\tupBelow(\\._hpl_r)?\\t.*\\tcounted up from its bound" under "--explain" × 0,
  herr "^fuse\\tupShift(\\._hpl_r)?\\t.*\\tcounted up from its bound" under "--explain" × 0,
  herr "^fuse\\tupOnto(\\._hpl_r)?\\t.*\\tcounted up from its bound" under "--explain" × 0,
  herr "^fuse\\tupMap(\\._hpl_r)?\\t.*\\tfused\\t[^\\t]*\\tcounted up from its bound$" under "-Z disable=namerules --explain",
  herr "^fuse\\tupSum\\t.*\\tfused\\t[^\\t]*\\tcounted up from its bound$" under "-Z disable=namerules --explain",
  herr "^fuse\\tupAt\\t.*\\tfused\\t[^\\t]*\\tcounted up from its bound$" under "-Z disable=namerules --explain",
  herr "^fuse\\trangeMap(\\._hpl_r)?\\t.*\\tfused\\t[^\\t]*\\tcounted up from its bound$" under "-Z disable=namerules --explain",
  herr "^fuse\\trangeDot(\\._hpl_r)?\\t.*\\tfused\\t[^\\t]*\\tcounted up from its bound$" under "-Z disable=namerules --explain",
  herr "^fuse\\tofFnSum\\t.*\\tfused\\t[^\\t]*\\tcounted up from its bound$" under "-Z disable=namerules --explain",
  herr "^fuse\\tupMap(\\._hpl_r)?\\t[^\\t]*\\tgo\\t[^\\t]*Array.mapMUnsafe.map[^\\t]*\\tfused\\t" under "-Z disable=namerules --explain",
  herr "^fuse\\tupBelow(\\._hpl_r)?\\t.*\\tcounted up from its bound" under "-Z disable=namerules --explain" × 0,
  herr "^fuse\\tupShift(\\._hpl_r)?\\t.*\\tcounted up from its bound" under "-Z disable=namerules --explain" × 0,
  herr "^fuse\\tupOnto(\\._hpl_r)?\\t.*\\tcounted up from its bound" under "-Z disable=namerules --explain" × 0,
  oracle "^oracle\\tsummary\\t.*\\tfailures=0\\t" under "--only upMap --only upSum --only upAt --only upBelow --only upShift --only upOnto -T cases=20"]
def main : IO Unit := do
  let t : Array Nat := #[5, 1, 4, 1, 5, 9, 2, 6]
  for k in [0, 1, 5, 8, 9, 40] do
    IO.println s!"{upMap k} {upSum k} {upAt k t} {upBelow k} {upShift k} {upOnto k}"
    IO.println s!"{rangeMap k} {rangeDot k #[1.0, 2.0, 3.0]} {ofFnSum k}"
