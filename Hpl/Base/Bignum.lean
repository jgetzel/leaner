module


public section

namespace Hpl.Bignum
open Lean

def gmpTypes : String := r#"typedef struct { int alloc; int size; uint64_t* d; } hpl_mpz;
extern uint64_t __gmpn_add(uint64_t*, const uint64_t*, long, const uint64_t*, long);
extern uint64_t __gmpn_sub(uint64_t*, const uint64_t*, long, const uint64_t*, long);
extern uint64_t __gmpn_mul(uint64_t*, const uint64_t*, long, const uint64_t*, long);
extern void __gmpn_tdiv_qr(uint64_t*, uint64_t*, long, const uint64_t*, long, const uint64_t*, long);
extern int __gmpn_cmp(const uint64_t*, const uint64_t*, long);
extern void __gmpz_init(hpl_mpz*);
extern void __gmpz_clear(hpl_mpz*);
extern void __gmpz_and(hpl_mpz*, const hpl_mpz*, const hpl_mpz*);
extern void __gmpz_ior(hpl_mpz*, const hpl_mpz*, const hpl_mpz*);
extern void __gmpz_xor(hpl_mpz*, const hpl_mpz*, const hpl_mpz*);
extern void __gmpz_mul_2exp(hpl_mpz*, const hpl_mpz*, unsigned long);
extern void __gmpz_tdiv_q_2exp(hpl_mpz*, const hpl_mpz*, unsigned long);
extern void __gmpz_pow_ui(hpl_mpz*, const hpl_mpz*, unsigned long);
extern void __gmpz_powm(hpl_mpz*, const hpl_mpz*, const hpl_mpz*, const hpl_mpz*);
extern void __gmpz_gcd(hpl_mpz*, const hpl_mpz*, const hpl_mpz*);
extern size_t __gmpz_sizeinbase(const hpl_mpz*, int);
extern int __gmpz_set_str(hpl_mpz*, const char*, int);
extern void __gmpz_tdiv_q(hpl_mpz*, const hpl_mpz*, const hpl_mpz*);
extern void __gmpz_tdiv_r(hpl_mpz*, const hpl_mpz*, const hpl_mpz*);
extern void __gmpz_fdiv_q(hpl_mpz*, const hpl_mpz*, const hpl_mpz*);
extern void __gmpz_cdiv_q(hpl_mpz*, const hpl_mpz*, const hpl_mpz*);
extern void __gmpz_mod(hpl_mpz*, const hpl_mpz*, const hpl_mpz*);
typedef struct { const uint64_t* d; long n; int neg; } hpl_bng;
static inline hpl_bng hpl_bng_nat(b_lean_obj_arg x, uint64_t* t) {
  if (lean_is_scalar(x)) { *t = lean_unbox(x); hpl_bng v = { t, *t != 0, 0 }; return v; }
  hpl_bng v = { HPL_BN(x)->d, (long)hpl_bn_len(x), HPL_BN(x)->size < 0 }; return v;
}
static inline hpl_bng hpl_bng_int(b_lean_obj_arg x, uint64_t* t) {
  if (lean_is_scalar(x)) { int64_t s = lean_scalar_to_int64(x); *t = s < 0 ? 0 - (uint64_t)s : (uint64_t)s; hpl_bng v = { t, s != 0, s < 0 }; return v; }
  return hpl_bng_nat(x, t);
}
static inline hpl_mpz hpl_bng_z(hpl_bng v, int neg) { hpl_mpz z = { 0, neg ? -(int)v.n : (int)v.n, (uint64_t*)v.d }; return z; }
static inline int hpl_bng_cmp(hpl_bng a, hpl_bng b) { return a.n != b.n ? (a.n < b.n ? -1 : 1) : __gmpn_cmp(a.d, b.d, a.n); }
static inline lean_object* hpl_bng_alloc(size_t k) {
  if (LEAN_UNLIKELY(k > HPL_BN_MAX)) lean_internal_panic_out_of_memory();
  lean_object* o = lean_alloc_small_object((unsigned)(sizeof(hpl_bn_obj) + 8 * k));
  lean_set_st_header(o, LeanMPZ, 0);
  HPL_BN(o)->alloc = 0; HPL_BN(o)->size = (int)k; HPL_BN(o)->d = (uint64_t*)(HPL_BN(o) + 1); return o;
}
static lean_object* hpl_bng_of_z(hpl_mpz* z, int isInt) {
  size_t n = (size_t)(z->size < 0 ? -(int64_t)z->size : z->size); lean_object* r = hpl_bng_alloc(n);
  if (n) memcpy(HPL_BN_RAW(r), z->d, 8 * n);
  int neg = z->size < 0; __gmpz_clear(z);
  return isInt ? hpl_rt_bn_finish_int(r, (uint8_t)neg) : hpl_rt_bn_finish(r);
}
static lean_object* hpl_bng_addm(hpl_bng a, hpl_bng b, int isInt, int neg) {
  if (a.n < b.n) { hpl_bng t = a; a = b; b = t; }
  lean_object* r = hpl_bng_alloc((size_t)a.n + 1); uint64_t* d = HPL_BN_RAW(r);
  if (b.n == 0) { if (a.n) memcpy(d, a.d, 8 * (size_t)a.n); d[a.n] = 0; } else d[a.n] = __gmpn_add(d, a.d, a.n, b.d, b.n);
  return isInt ? hpl_rt_bn_finish_int(r, (uint8_t)neg) : hpl_rt_bn_finish(r);
}
static lean_object* hpl_bng_subm(hpl_bng a, hpl_bng b, int isInt, int neg) {
  lean_object* r = hpl_bng_alloc((size_t)a.n); uint64_t* d = HPL_BN_RAW(r);
  if (b.n == 0) { if (a.n) memcpy(d, a.d, 8 * (size_t)a.n); } else __gmpn_sub(d, a.d, a.n, b.d, b.n);
  return isInt ? hpl_rt_bn_finish_int(r, (uint8_t)neg) : hpl_rt_bn_finish(r);
}
static lean_object* hpl_bng_mulm(hpl_bng a, hpl_bng b, int isInt, int neg) {
  if (a.n == 0 || b.n == 0) return lean_box(0);
  if (a.n < b.n) { hpl_bng t = a; a = b; b = t; }
  lean_object* r = hpl_bng_alloc((size_t)(a.n + b.n));
  __gmpn_mul(HPL_BN_RAW(r), a.d, a.n, b.d, b.n);
  return isInt ? hpl_rt_bn_finish_int(r, (uint8_t)neg) : hpl_rt_bn_finish(r);
}
static lean_object* hpl_bng_divm(hpl_bng a, hpl_bng b, int want_r, int isInt, int neg) {
  lean_object* q = hpl_bng_alloc((size_t)(a.n - b.n + 1)); lean_object* r = hpl_bng_alloc((size_t)b.n);
  __gmpn_tdiv_qr(HPL_BN_RAW(q), HPL_BN_RAW(r), 0, a.d, a.n, b.d, b.n);
  lean_object* k = want_r ? r : q; lean_free_small_object(want_r ? q : r);
  return isInt ? hpl_rt_bn_finish_int(k, (uint8_t)neg) : hpl_rt_bn_finish(k);
}
__attribute__((noinline, cold)) lean_object* lean_nat_big_succ(lean_object* a) { uint64_t t, o = 1; hpl_bng one = { &o, 1, 0 }; return hpl_bng_addm(hpl_bng_nat(a, &t), one, 0, 0); }
__attribute__((noinline, cold)) lean_object* lean_nat_big_add(lean_object* a1, lean_object* a2) { uint64_t t1, t2; return hpl_bng_addm(hpl_bng_nat(a1, &t1), hpl_bng_nat(a2, &t2), 0, 0); }
__attribute__((noinline, cold)) lean_object* lean_nat_big_sub(lean_object* a1, lean_object* a2) {
  uint64_t t1, t2; hpl_bng a = hpl_bng_nat(a1, &t1), b = hpl_bng_nat(a2, &t2);
  return hpl_bng_cmp(a, b) <= 0 ? lean_box(0) : hpl_bng_subm(a, b, 0, 0);
}
__attribute__((noinline, cold)) lean_object* lean_nat_big_mul(lean_object* a1, lean_object* a2) { uint64_t t1, t2; return hpl_bng_mulm(hpl_bng_nat(a1, &t1), hpl_bng_nat(a2, &t2), 0, 0); }
__attribute__((noinline, cold)) lean_object* lean_nat_overflow_mul(size_t a1, size_t a2) {
  unsigned __int128 p = (unsigned __int128)a1 * a2; lean_object* r = hpl_bng_alloc(2);
  HPL_BN_RAW(r)[0] = (uint64_t)p; HPL_BN_RAW(r)[1] = (uint64_t)(p >> 64); return hpl_rt_bn_finish(r);
}
__attribute__((noinline, cold)) lean_object* lean_nat_big_div(lean_object* a1, lean_object* a2) {
  uint64_t t1, t2; hpl_bng a = hpl_bng_nat(a1, &t1), b = hpl_bng_nat(a2, &t2);
  return b.n == 0 || hpl_bng_cmp(a, b) < 0 ? lean_box(0) : hpl_bng_divm(a, b, 0, 0, 0);
}
__attribute__((noinline, cold)) lean_object* lean_nat_big_div_exact(lean_object* a1, lean_object* a2) { return lean_nat_big_div(a1, a2); }
__attribute__((noinline, cold)) lean_object* lean_nat_big_mod(lean_object* a1, lean_object* a2) {
  uint64_t t1, t2; hpl_bng a = hpl_bng_nat(a1, &t1), b = hpl_bng_nat(a2, &t2);
  if (b.n == 0 || hpl_bng_cmp(a, b) < 0) { lean_inc(a1); return a1; }
  return hpl_bng_divm(a, b, 1, 0, 0);
}
__attribute__((noinline, cold)) bool lean_nat_big_eq(lean_object* a1, lean_object* a2) { uint64_t t1, t2; return hpl_bng_cmp(hpl_bng_nat(a1, &t1), hpl_bng_nat(a2, &t2)) == 0; }
__attribute__((noinline, cold)) bool lean_nat_big_le(lean_object* a1, lean_object* a2) { uint64_t t1, t2; return hpl_bng_cmp(hpl_bng_nat(a1, &t1), hpl_bng_nat(a2, &t2)) <= 0; }
__attribute__((noinline, cold)) bool lean_nat_big_lt(lean_object* a1, lean_object* a2) { uint64_t t1, t2; return hpl_bng_cmp(hpl_bng_nat(a1, &t1), hpl_bng_nat(a2, &t2)) < 0; }
"#

def gmpTypeSyms : List String :=
  ["hpl_bng_nat", "hpl_bng_int", "hpl_bng_z", "hpl_bng_cmp", "hpl_bng_alloc", "hpl_bng_of_z", "hpl_bng_addm", "hpl_bng_subm", "hpl_bng_mulm",
   "hpl_bng_divm", "lean_nat_big_succ", "lean_nat_big_add", "lean_nat_big_sub", "lean_nat_big_mul", "lean_nat_overflow_mul", "lean_nat_big_div",
   "lean_nat_big_div_exact", "lean_nat_big_mod", "lean_nat_big_eq", "lean_nat_big_le", "lean_nat_big_lt"]

def gmpTypeRefs : List String :=
  ["HPL_BN", "HPL_BN_MAX", "HPL_BN_RAW", "__gmpn_add", "__gmpn_cmp", "__gmpn_mul", "__gmpn_sub", "__gmpn_tdiv_qr", "__gmpz_clear", "hpl_bn_len",
   "hpl_rt_bn_finish", "hpl_rt_bn_finish_int", "lean_alloc_small_object", "lean_box", "lean_free_small_object", "lean_inc",
   "lean_internal_panic_out_of_memory", "lean_is_scalar", "lean_scalar_to_int64", "lean_set_st_header", "lean_unbox", "memcpy"]

def gmpOps : String := r#"__attribute__((noinline, cold)) lean_object* lean_nat_big_land(lean_object* a1, lean_object* a2) { HPL_BNG_Z2(__gmpz_and, a1, a2, 0); }
__attribute__((noinline, cold)) lean_object* lean_nat_big_lor(lean_object* a1, lean_object* a2) { HPL_BNG_Z2(__gmpz_ior, a1, a2, 0); }
__attribute__((noinline, cold)) lean_object* lean_nat_big_xor(lean_object* a1, lean_object* a2) { HPL_BNG_Z2(__gmpz_xor, a1, a2, 0); }
__attribute__((noinline, cold)) lean_obj_res lean_nat_big_shiftl(b_lean_obj_arg a1, b_lean_obj_arg a2) {
  if (a1 == lean_box(0)) return lean_box(0);
  if (!lean_is_scalar(a2) || lean_unbox(a2) > UINT_MAX) lean_internal_panic("Nat.shiftl exponent is too big");
  uint64_t t; hpl_bng v = hpl_bng_nat(a1, &t); hpl_mpz z = hpl_bng_z(v, 0), r; __gmpz_init(&r);
  __gmpz_mul_2exp(&r, &z, lean_unbox(a2)); return hpl_bng_of_z(&r, 0);
}
__attribute__((noinline, cold)) lean_obj_res lean_nat_big_shiftr(b_lean_obj_arg a1, b_lean_obj_arg a2) {
  if (!lean_is_scalar(a2)) return lean_box(0);
  uint64_t t; hpl_bng v = hpl_bng_nat(a1, &t); hpl_mpz z = hpl_bng_z(v, 0), r; __gmpz_init(&r);
  __gmpz_tdiv_q_2exp(&r, &z, lean_unbox(a2)); return hpl_bng_of_z(&r, 0);
}
__attribute__((noinline, cold)) lean_obj_res lean_nat_pow(b_lean_obj_arg a1, b_lean_obj_arg a2) {
  if (!lean_is_scalar(a2) || lean_unbox(a2) > UINT_MAX) {
    if (a1 == lean_box(0)) return lean_box(0);
    if (a1 == lean_box(1)) return lean_box(1);
    lean_internal_panic("Nat.pow exponent is too big");
  }
  uint64_t t; hpl_bng v = hpl_bng_nat(a1, &t); hpl_mpz z = hpl_bng_z(v, 0), r; __gmpz_init(&r);
  __gmpz_pow_ui(&r, &z, lean_unbox(a2)); return hpl_bng_of_z(&r, 0);
}
__attribute__((noinline, cold)) lean_obj_res lean_nat_powmod(b_lean_obj_arg b, b_lean_obj_arg e, b_lean_obj_arg m) {
  if (m == lean_box(0)) return lean_nat_pow(b, e);
  uint64_t t1, t2, t3; hpl_bng vb = hpl_bng_nat(b, &t1), ve = hpl_bng_nat(e, &t2), vm = hpl_bng_nat(m, &t3);
  hpl_mpz zb = hpl_bng_z(vb, 0), ze = hpl_bng_z(ve, 0), zm = hpl_bng_z(vm, 0), r; __gmpz_init(&r);
  __gmpz_powm(&r, &zb, &ze, &zm); return hpl_bng_of_z(&r, 0);
}
__attribute__((noinline, cold)) lean_obj_res lean_nat_gcd(b_lean_obj_arg a1, b_lean_obj_arg a2) { HPL_BNG_Z2(__gmpz_gcd, a1, a2, 0); }
__attribute__((noinline, cold)) lean_obj_res lean_nat_log2(b_lean_obj_arg a) {
  uint64_t t; hpl_bng v = hpl_bng_nat(a, &t); if (v.n == 0) return lean_box(0);
  return lean_box(64 * (size_t)(v.n - 1) + 63 - (size_t)__builtin_clzll(v.d[v.n - 1]));
}
__attribute__((noinline, cold)) lean_obj_res lean_cstr_to_nat(char const * n) { hpl_mpz r; __gmpz_init(&r); __gmpz_set_str(&r, n, 10); return hpl_bng_of_z(&r, 0); }
__attribute__((noinline, cold)) lean_obj_res lean_big_usize_to_nat(size_t n) { lean_object* r = hpl_bng_alloc(1); HPL_BN_RAW(r)[0] = n; return hpl_rt_bn_finish(r); }
__attribute__((noinline, cold)) lean_obj_res lean_big_uint64_to_nat(uint64_t n) { lean_object* r = hpl_bng_alloc(1); HPL_BN_RAW(r)[0] = n; return hpl_rt_bn_finish(r); }
__attribute__((noinline, cold)) size_t lean_usize_of_big_nat(b_lean_obj_arg a) { return HPL_BN(a)->d[0]; }
__attribute__((noinline, cold)) uint64_t lean_uint64_of_big_nat(b_lean_obj_arg a) { return HPL_BN(a)->d[0]; }
__attribute__((noinline, cold)) uint32_t lean_uint32_of_big_nat(b_lean_obj_arg a) { return (uint32_t)HPL_BN(a)->d[0]; }
__attribute__((noinline, cold)) uint16_t lean_uint16_of_big_nat(b_lean_obj_arg a) { return (uint16_t)HPL_BN(a)->d[0]; }
__attribute__((noinline, cold)) uint8_t lean_uint8_of_big_nat(b_lean_obj_arg a) { return (uint8_t)HPL_BN(a)->d[0]; }
static lean_object* hpl_bng_iadd(hpl_bng a, hpl_bng b) {
  if (a.neg == b.neg) return hpl_bng_addm(a, b, 1, a.neg);
  int c = hpl_bng_cmp(a, b);
  return c == 0 ? lean_box(0) : c > 0 ? hpl_bng_subm(a, b, 1, a.neg) : hpl_bng_subm(b, a, 1, b.neg);
}
__attribute__((noinline, cold)) lean_object* lean_int_big_neg(lean_object* a) { uint64_t t, z = 0; hpl_bng v = hpl_bng_int(a, &t), o = { &z, 0, 0 }; return hpl_bng_addm(v, o, 1, !v.neg); }
__attribute__((noinline, cold)) lean_object* lean_int_big_add(lean_object* a1, lean_object* a2) { uint64_t t1, t2; return hpl_bng_iadd(hpl_bng_int(a1, &t1), hpl_bng_int(a2, &t2)); }
__attribute__((noinline, cold)) lean_object* lean_int_big_sub(lean_object* a1, lean_object* a2) { uint64_t t1, t2; hpl_bng b = hpl_bng_int(a2, &t2); b.neg = !b.neg; return hpl_bng_iadd(hpl_bng_int(a1, &t1), b); }
__attribute__((noinline, cold)) lean_object* lean_int_big_mul(lean_object* a1, lean_object* a2) { uint64_t t1, t2; hpl_bng a = hpl_bng_int(a1, &t1), b = hpl_bng_int(a2, &t2); return hpl_bng_mulm(a, b, 1, a.neg != b.neg); }
__attribute__((noinline, cold)) lean_object* lean_int_big_div(lean_object* a1, lean_object* a2) {
  uint64_t t1, t2; hpl_bng a = hpl_bng_int(a1, &t1), b = hpl_bng_int(a2, &t2);
  return b.n == 0 || hpl_bng_cmp(a, b) < 0 ? lean_box(0) : hpl_bng_divm(a, b, 0, 1, a.neg != b.neg);
}
__attribute__((noinline, cold)) lean_object* lean_int_big_div_exact(lean_object* a1, lean_object* a2) { return lean_int_big_div(a1, a2); }
__attribute__((noinline, cold)) lean_object* lean_int_big_mod(lean_object* a1, lean_object* a2) {
  uint64_t t1, t2; hpl_bng a = hpl_bng_int(a1, &t1), b = hpl_bng_int(a2, &t2);
  if (b.n == 0 || hpl_bng_cmp(a, b) < 0) { lean_inc(a1); return a1; }
  return hpl_bng_divm(a, b, 1, 1, a.neg);
}
__attribute__((noinline, cold)) lean_object* lean_int_big_ediv(lean_object* a1, lean_object* a2) {
  uint64_t tb; if (hpl_bng_int(a2, &tb).n == 0) return lean_box(0);
  if (hpl_bng_int(a2, &tb).neg) { HPL_BNG_Z2(__gmpz_cdiv_q, a1, a2, 1); } else { HPL_BNG_Z2(__gmpz_fdiv_q, a1, a2, 1); }
}
__attribute__((noinline, cold)) lean_object* lean_int_big_emod(lean_object* a1, lean_object* a2) {
  uint64_t tb; if (hpl_bng_int(a2, &tb).n == 0) { lean_inc(a1); return a1; }
  HPL_BNG_Z2(__gmpz_mod, a1, a2, 1);
}
static inline int hpl_bng_icmp(b_lean_obj_arg a1, b_lean_obj_arg a2) {
  uint64_t t1, t2; hpl_bng a = hpl_bng_int(a1, &t1), b = hpl_bng_int(a2, &t2);
  if (a.n == 0) a.neg = 0; if (b.n == 0) b.neg = 0;
  if (a.neg != b.neg) return a.neg ? -1 : 1;
  int c = hpl_bng_cmp(a, b); return a.neg ? -c : c;
}
__attribute__((noinline, cold)) bool lean_int_big_eq(lean_object* a1, lean_object* a2) { return hpl_bng_icmp(a1, a2) == 0; }
__attribute__((noinline, cold)) bool lean_int_big_le(lean_object* a1, lean_object* a2) { return hpl_bng_icmp(a1, a2) <= 0; }
__attribute__((noinline, cold)) bool lean_int_big_lt(lean_object* a1, lean_object* a2) { return hpl_bng_icmp(a1, a2) < 0; }
__attribute__((noinline, cold)) bool lean_int_big_nonneg(lean_object* a) { uint64_t t; return !hpl_bng_int(a, &t).neg; }
__attribute__((noinline, cold)) lean_object* lean_cstr_to_int(char const * n) { hpl_mpz r; __gmpz_init(&r); __gmpz_set_str(&r, n, 10); return hpl_bng_of_z(&r, 1); }
static lean_object* hpl_bng_of_i64(int64_t n) { lean_object* r = hpl_bng_alloc(1); HPL_BN_RAW(r)[0] = n < 0 ? 0 - (uint64_t)n : (uint64_t)n; return hpl_rt_bn_finish_int(r, (uint8_t)(n < 0)); }
__attribute__((noinline, cold)) lean_object* lean_big_int_to_int(int n) { return hpl_bng_of_i64(n); }
__attribute__((noinline, cold)) lean_object* lean_big_int64_to_int(int64_t n) { return hpl_bng_of_i64(n); }
__attribute__((noinline, cold)) lean_object* lean_big_size_t_to_int(size_t n) { lean_object* r = hpl_bng_alloc(1); HPL_BN_RAW(r)[0] = n; return hpl_rt_bn_finish_int(r, 0); }
__attribute__((noinline, cold)) lean_obj_res lean_big_int_to_nat(lean_obj_arg a) {
  uint64_t t; hpl_bng v = hpl_bng_int(a, &t); lean_object* r;
  if (v.neg || v.n == 0) r = lean_box(0); else { r = hpl_bng_alloc((size_t)v.n); memcpy(HPL_BN_RAW(r), v.d, 8 * (size_t)v.n); r = hpl_rt_bn_finish(r); }
  hpl_dec(a); return r;
}
static inline uint64_t hpl_bng_low(b_lean_obj_arg a) { uint64_t t; hpl_bng v = hpl_bng_int(a, &t); uint64_t x = v.n ? v.d[0] : 0; return v.neg ? 0 - x : x; }
__attribute__((noinline, cold)) int8_t lean_int8_of_big_int(b_lean_obj_arg a) { return (int8_t)hpl_bng_low(a); }
__attribute__((noinline, cold)) int16_t lean_int16_of_big_int(b_lean_obj_arg a) { return (int16_t)hpl_bng_low(a); }
__attribute__((noinline, cold)) int32_t lean_int32_of_big_int(b_lean_obj_arg a) { return (int32_t)hpl_bng_low(a); }
__attribute__((noinline, cold)) int64_t lean_int64_of_big_int(b_lean_obj_arg a) { return (int64_t)hpl_bng_low(a); }
__attribute__((noinline, cold)) ptrdiff_t lean_isize_of_big_int(b_lean_obj_arg a) { return (ptrdiff_t)hpl_bng_low(a); }
"#

def gmpTypeGlob : List String := gmpTypeSyms.filter (·.startsWith "lean_")

def gmpOpSyms : List String :=
  ["lean_nat_big_land", "lean_nat_big_lor", "lean_nat_big_xor", "lean_nat_big_shiftl", "lean_nat_big_shiftr", "lean_nat_pow", "lean_nat_powmod",
   "lean_nat_gcd", "lean_nat_log2", "lean_cstr_to_nat", "lean_big_usize_to_nat", "lean_big_uint64_to_nat", "lean_usize_of_big_nat",
   "lean_uint64_of_big_nat", "lean_uint32_of_big_nat", "lean_uint16_of_big_nat", "lean_uint8_of_big_nat", "hpl_bng_iadd", "lean_int_big_neg",
   "lean_int_big_add", "lean_int_big_sub", "lean_int_big_mul", "lean_int_big_div", "lean_int_big_div_exact", "lean_int_big_mod",
   "lean_int_big_ediv", "lean_int_big_emod", "hpl_bng_icmp", "lean_int_big_eq", "lean_int_big_le", "lean_int_big_lt", "lean_int_big_nonneg",
   "lean_cstr_to_int", "hpl_bng_of_i64", "lean_big_int_to_int", "lean_big_int64_to_int", "lean_big_size_t_to_int", "lean_big_int_to_nat",
   "hpl_bng_low", "lean_int8_of_big_int", "lean_int16_of_big_int", "lean_int32_of_big_int", "lean_int64_of_big_int", "lean_isize_of_big_int"]

def gmpOpGlob : List String := gmpOpSyms.filter (·.startsWith "lean_")

def gmpOpRefs : List String :=
  ["HPL_BN", "HPL_BNG_Z2", "HPL_BN_RAW", "__gmpz_and", "__gmpz_cdiv_q", "__gmpz_fdiv_q", "__gmpz_gcd", "__gmpz_init", "__gmpz_ior", "__gmpz_mod",
   "__gmpz_mul_2exp", "__gmpz_pow_ui", "__gmpz_powm", "__gmpz_set_str", "__gmpz_tdiv_q_2exp", "__gmpz_xor", "hpl_bng_addm", "hpl_bng_alloc",
   "hpl_bng_cmp", "hpl_bng_divm", "hpl_bng_int", "hpl_bng_mulm", "hpl_bng_nat", "hpl_bng_of_z", "hpl_bng_subm", "hpl_bng_z", "hpl_dec",
   "hpl_rt_bn_finish", "hpl_rt_bn_finish_int", "lean_box", "lean_inc", "lean_internal_panic", "lean_is_scalar", "lean_unbox", "memcpy"]

end Hpl.Bignum
