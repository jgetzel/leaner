#!/usr/bin/env bash
. "$(dirname "$0")/../tests/Harness/memcap.sh"
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
[ -n "${HPL_NIX_ENV:-}" ] || exec nix develop "$root" -c "$0" "$@"

nf() { sed -E -e 's/"hpl":"[0-9a-f]+"/"hpl":"-"/' -e 's#\.lake/boot/stage[0-9a-z]+/#.lake/boot/STAGE/#g' "$1"; }
nt() { sed -E -e 's/(_ms|cases_per_min)=[0-9]+/\1=T/g' "$1"; }

case ${1:-} in
one)
  w=$2 A=$3 B=$4 f=$5 id=$6; d=$w/$id; mkdir -p "$d/run" "$d/a" "$d/b"
  lp=$root/.lake/build/lib/lean; p=$(dirname "$(realpath "$f")")
  while [ "$p" != / ]; do
    if ls "$p"/lakefile.* > /dev/null 2>&1; then for x in "$p"/.lake/build/lib/lean "$p"/.lake/packages/*/.lake/build/lib/lean; do [ -d "$x" ] && lp+=:$x; done; break; fi
    p=$(dirname "$p"); done
  dp=$(LEAN_PATH=$lp "$root/bootstrap/bootstrap-deps.sh" "$w/../oleans" "$f"); [ -z "$dp" ] || lp+=:$dp
  export LEAN_PATH=$lp${LEAN_PATH:+:$LEAN_PATH}
  run() { timeout "${BOOT_TIMEOUT:-600}" "$1" "$f" --runtime leaner -o "$d/run/out.c" > "$d/run/stdout" 2> "$d/run/stderr"; echo $? > "$d/run/exit"; }
  run "$B"; mv "$d/run"/* "$d/b/"
  run "$A"; mv "$d/run"/* "$d/a/"
  ta=$(dirname "$(dirname "$(realpath "$A")")")/ tb=$(dirname "$(dirname "$(realpath "$B")")")/
  ni() { awk -v a="$ta" -v b="$tb" 'BEGIN { FS = OFS = "\t" } $1 == "path" && index($2, b) == 1 { $2 = a substr($2, length(b) + 1) } !s[$0]++' "$1"; }
  wh=
  for x in $( (ls "$d/a"; ls "$d/b") | sort -u); do
    [ -f "$d/a/$x" ] && [ -f "$d/b/$x" ] || { wh+=" only:$x"; continue; }
    case $x in stdout) cmp -s "$d/a/$x" "$d/b/$x" || wh+=" $x" ;;
      stderr) cmp -s <(nt "$d/a/$x") <(nt "$d/b/$x") || wh+=" $x" ;;
      exit) cmp -s "$d/a/exit" "$d/b/exit" || wh+=" exit:$(cat "$d/a/exit")/$(cat "$d/b/exit")" ;;
      *.hpli) cmp -s <(nf "$d/a/$x") <(nf "$d/b/$x") || wh+=" $x" ;;
      *.inputs) cmp -s <(ni "$d/a/$x") <(ni "$d/b/$x") || wh+=" $x" ;;
      *) cmp -s "$d/a/$x" "$d/b/$x" || wh+=" $x" ;; esac
  done
  ea=$(cat "$d/a/exit"); eb=$(cat "$d/b/exit"); ex=$ea
  [ "$ex" = 0 ] || ! grep -qE "No directory '[^']*' or file '[^']*\.olean'|unknown module prefix|object file .* does not exist" "$d/a/stderr" "$d/a/stdout" || ex=imports
  printf '%s\t%s\t%s\texit=%s\texits=%s/%s\t%s\n' "$([ -z "$wh" ] && echo same || echo differ)" "${wh# }" "$f" "$ex" "$ea" "$eb" "$d" > "$d/result"
  exit 0 ;;
files)
  shift; w=$root/.lake/boot/compare; J=${BOOT_JOBS:-3}
  while :; do case ${1:-} in -w) w=$(realpath -m "${2:?-w needs a directory}"); shift 2 ;; -j) J=${2:?-j needs a number}; shift 2 ;; *) break ;; esac; done
  [ $# -ge 3 ] || { echo "usage: bootstrap/compare.sh files [-w WORKDIR] [-j N] A B FILE..." >&2; exit 2; }
  A=$(realpath -e "$1") B=$(realpath -e "$2"); shift 2
  rm -rf "$w"; mkdir -p "$w"; : > "$w/list"; : > "$w/results.tsv"; n=0
  for f in "$@"; do n=$((n+1)); printf '%s\n%04d\n' "$f" "$n" >> "$w/list"; done
  xargs -d '\n' -n 2 -P "$J" "$0" one "$w" "$A" "$B" < "$w/list"
  d=0; e=0; u=0; n=0
  while IFS= read -r f && IFS= read -r id; do
    n=$((n+1)); r=$(cat "$w/$id/result" 2> /dev/null || printf 'differ\tno result\t%s\texit=NA\texits=NA\t-' "$f"); echo "$r" >> "$w/results.tsv"
    case $(cut -f4 <<< "$r") in exit=0) ;; exit=imports) u=$((u+1)) ;; *) e=$((e+1)) ;; esac
    [ "$(cut -f1 <<< "$r")" = same ] || { d=$((d+1)); echo "$r"; }
  done < "$w/list"
  echo "compare: files=$n differ=$d refused=$e unresolved_imports=$u results=$w/results.tsv"; [ $d = 0 ] && [ $n -gt 0 ]; exit ;;
dirs)
  [ $# = 3 ] || { echo "usage: bootstrap/compare.sh dirs A B" >&2; exit 2; }
  a=$(realpath "$2") b=$(realpath "$3"); n=0; d=0
  for x in $( (cd "$a" && ls *.c *.hpli; cd "$b" && ls *.c *.hpli) 2> /dev/null | sort -u); do
    n=$((n+1)); case $x in *.hpli) cmp -s <(nf "$a/$x") <(nf "$b/$x") ;; *) cmp -s "$a/$x" "$b/$x" ;; esac || {
      d=$((d+1)); printf 'differ\t%s\t%s\n' "$( [ -f "$a/$x" ] && [ -f "$b/$x" ] && echo content || echo missing)" "$x"; }
  done
  echo "compare: dirs files=$n differ=$d"; [ $d = 0 ] && [ $n -gt 0 ]; exit ;;
*) echo "usage: bootstrap/compare.sh files [-w WORKDIR] [-j N] A B FILE... | dirs A B" >&2; exit 2 ;;
esac
