rsp_line() {
  local s=$1 m o k tok= have= re_ws='^[[:space:]]+' re_dq='^"(([^"\\]|\\.)*)"' re_sq="^'([^']*)'" re_bs='^\\(.)' re_pl='^[^[:space:]"'"'"'\\]+'
  toks=()
  while [ -n "$s" ]; do
    k=
    if [[ $s =~ $re_ws ]]; then
      [ -z "$have" ] || toks+=("$tok"); tok=; have=
    elif [[ $s =~ $re_dq ]]; then
      k=${#BASH_REMATCH[0]}; m=${BASH_REMATCH[1]}; o=
      while [[ $m =~ ^([^\\]*)\\(.)(.*)$ ]]; do o+=${BASH_REMATCH[1]}${BASH_REMATCH[2]}; m=${BASH_REMATCH[3]}; done
      tok+=$o$m; have=1
    elif [[ $s =~ $re_sq ]]; then tok+=${BASH_REMATCH[1]}; have=1
    elif [[ $s =~ $re_bs ]]; then tok+=${BASH_REMATCH[1]}; have=1
    elif [[ $s =~ $re_pl ]]; then tok+=${BASH_REMATCH[0]}; have=1
    else return 1
    fi
    s=${s:${k:-${#BASH_REMATCH[0]}}}
  done
  [ -z "$have" ] || toks+=("$tok")
}

rsp_emit() {
  if [ "${1:0:1}" = @ ] && [ -f "${1:1}" ] && [ "$rsp_depth" -lt 16 ]; then
    response_files+=("${1:1}")
    rsp_file "${1:1}"
  else
    expanded+=("$1")
  fi
}

rsp_file() {
  local line pend= toks t
  rsp_depth=$((rsp_depth + 1))
  while IFS= read -r line || [ -n "$line" ]; do
    [ -z "$pend" ] || { line=$pend$'\n'$line; pend=; }
    if rsp_line "$line"; then for t in "${toks[@]}"; do rsp_emit "$t"; done; else pend=$line; fi
  done < "$1"
  [ -z "$pend" ] || expanded+=("$pend")
  rsp_depth=$((rsp_depth - 1))
}

expand_args() {
  local a
  expanded=(); response_files=(); rsp_depth=0
  for a in "$@"; do rsp_emit "$a"; done
}

partial_link() {
  local a
  for a in "$@"; do case $a in -c|-E|-S|-r|--version|--print-*|-M*|-fsyntax-only) return 0 ;; esac; done
  return 1
}

link_inputs() {
  local a skip=
  ins=()
  for a in "$@"; do
    if [ -n "$skip" ]; then skip=; continue; fi
    case $a in
      -o|-x|-Xlinker|-T|-u|-e|-L|-I|-isystem|-include|-MF|-MT|-MQ) skip=1 ;;
      -*) ;;
      *) [ -f "$a" ] && ins+=("$a") ;;
    esac
  done
}

archive_index() {
  local m name size w n
  IFS= read -r -N 8 m < "$1" 2>/dev/null || return 0
  case $m in '!<arch>'*|'!<thin>'*) ;; *) return 0 ;; esac
  name=$(head -c 24 "$1" | tail -c 16)
  case $name in '/ '*) w=4 ;; '/SYM64/ '*) w=8 ;; *) return 0 ;; esac
  size=$(head -c 66 "$1" | tail -c 10)
  size=${size//[!0-9]/}
  n=$(tail -c +69 "$1" | head -c $w | od -An -tu1 | awk '{for (i = 1; i <= NF; i++) v = v * 256 + $i} END {print v + 0}')
  [ $((w + w * n)) -le "$size" ] || return 0
  tail -c +$((69 + w + w * n)) "$1" | head -c $((size - w - w * n)) | tr '\0' '\n'
}

defined_syms() {
  local f m objs=() t
  for f in "$@"; do
    m=; IFS= read -r -N 8 m < "$f" 2>/dev/null
    case $m in '!<arch>'*|'!<thin>'*) archive_index "$f" ;; *) objs+=("$f") ;; esac
  done
  [ ${#objs[@]} -gt 0 ] || return 0
  t=$(mktemp -d)
  "$ar" qc --thin --format=gnu "$t/syms.a" "${objs[@]}" 2>/dev/null && archive_index "$t/syms.a"
  rm -r "$t"
}

hpl_closed() {
  [ $# -gt 0 ] || return 1
  ! grep -qaE 'initialize_(Lean|Lake|Std|LeanExport)' "$@" 2>/dev/null && defined_syms "$@" | grep -qx hpl_link_closed
}

drop_lean_ld() {
  local -n seq
  local n i j
  kept=("$@")
  for seq in lean_ld lean_ld_shared; do
    n=${#seq[@]}
    [ "$n" -gt 0 ] || continue
    for ((i = ${#kept[@]} - n; i >= 0; i--)); do
      for ((j = 0; j < n; j++)); do [ "${kept[i + j]}" = "${seq[j]}" ] || continue 2; done
      kept=("${kept[@]:0:i}" "${kept[@]:i+n}")
      return 0
    done
  done
}

closed_ld=(-Wl,--as-needed -lgmp -lm -lpthread -Wl,--no-as-needed -Wl,--gc-sections)

run_rsp() {
  local t rc a
  t=$(mktemp -d)
  for a in "${@:2}"; do a=${a//\\/\\\\}; printf '"%s"\n' "${a//\"/\\\"}"; done > "$t/args"
  "$1" @"$t/args"; rc=$?
  rm -r "$t"
  exit $rc
}

link_closed() {
  link_inputs "${expanded[@]}"
  if hpl_closed "${ins[@]}"; then
    drop_lean_ld "${expanded[@]}"
    run_rsp "$1" "${kept[@]}" "${closed_ld[@]}" "${@:2}"
  fi
}
