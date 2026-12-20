LB=${LANG_BENCH:-$HOME/workspace/lang-bench}
RW=$LB/hpl-bench/runtime-wall
cshare_progs() {
  (cd "$RW" && ls -d */ | tr -d /)
  (cd "$LB" && for v in */lean-*/; do [ -f "${v%%/*}/spec" ] && echo "${v%%/*}.${v#*/}"; done | tr -d /)
}
cshare_where() {
  case $1 in
    *.*) dir=$LB/${1%%.*}; src=$dir/${1#*.}/Main.lean ;;
    *) dir=$RW/$1; src=$dir/Main.lean; [ -f "$ROOT/tests/run/runtime-wall/$1/Main.lean" ] && src=$ROOT/tests/run/runtime-wall/$1/Main.lean ;;
  esac
}
export LB RW
export -f cshare_progs cshare_where
