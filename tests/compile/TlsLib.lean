import Leaner.Annot.Expect
@[expect emitted,
  c "^#define HPL_TLS_IE$",
  noc "tls_model\\(\"initial-exec\"\\)" except "^#define HPL_RT_TLS_MODEL __attribute__\\(\\(tls_model\\(\"initial-exec\"\\)\\)\\)$"]
def tlsProbe (n : Nat) : Nat := n + n
