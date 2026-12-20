if [ -z "${HPL_TEST_GEN:-}" ]; then
  HPL_TEST_GEN=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && lake query leanercc) || exit 2
fi
export PATH=$HPL_TEST_GEN/bin:$PATH
