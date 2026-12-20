STATE=${CI_STATE:-$HOME/.cache/hpl-ci}
CI_SRC_DEFAULT=$STATE/work/high-perf-lean/high-perf-lean
ci_clone() { [ -d "$1/.git" ] || git clone -q --no-checkout "$2" "$1"; }
ci_checkout() { git -C "$1" checkout -q -f --detach "$2" && git -C "$1" clean -qfdx -e .lake -e target; }
ci_fail_row() { printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$now" "$c10" "$2" "$3" "$(tr '\t\n' '  ' <<< "$4" | cut -c1-300)" "$5" "$6" >> "$1"; }
