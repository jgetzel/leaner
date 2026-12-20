#include "mimalloc.h"
#include "mimalloc/internal.h"
#include "mimalloc/prim.h"
#include <errno.h>
#if defined(__unix__) || defined(__APPLE__)
#include <pthread.h>
#include <sched.h>
#define HPL_MI_PTHREADS 1
#endif

#if !HPL_PLAT_HAS_PAGES && !HPL_PLAT_HAS_ARENA
#error "--allocator mimalloc: the platform has neither a pages nor an arena group (runtime/platform/<name>.desc)"
#endif

void _mi_prim_mem_init(mi_os_mem_config_t* config) {
#if HPL_PLAT_HAS_PAGES
  size_t ps = hpl_plat_page_size();
  config->page_size = ps;
  config->alloc_granularity = ps;
  config->large_page_size = 0;
#ifdef HPL_PLAT_PAGES_OVERCOMMIT
  config->has_overcommit = true;
#else
  config->has_overcommit = false;
#endif
  config->has_partial_free = false;
  config->has_virtual_reserve = true;
#else
  config->page_size = 4096;
  config->alloc_granularity = 65536;
  config->large_page_size = 0;
  config->has_overcommit = false;
  config->has_partial_free = false;
  config->has_virtual_reserve = false;
#endif
  config->has_transparent_huge_pages = false;
}

#if HPL_PLAT_HAS_PAGES
int _mi_prim_free(void* addr, size_t size) {
  if (size == 0) return 0;
  hpl_plat_pages_release(addr, size);
  return 0;
}
int _mi_prim_alloc(void* hint_addr, size_t size, size_t try_alignment, bool commit, bool allow_large, bool* is_large, bool* is_zero, void** addr) {
  (void)hint_addr; (void)allow_large;
  *is_large = false;
  *is_zero = true;
  *addr = NULL;
  size_t ps = hpl_plat_page_size();
  size_t align = try_alignment > ps && (try_alignment & (try_alignment - 1)) == 0 ? try_alignment : ps;
  void* p = hpl_plat_pages_reserve(size, align);
  if (p == NULL) return ENOMEM;
  if (commit && hpl_plat_pages_commit(p, size).kind != HPL_PLAT_OK) { hpl_plat_pages_release(p, size); return ENOMEM; }
  *addr = p;
  return 0;
}
int _mi_prim_commit(void* addr, size_t size, bool* is_zero) {
  *is_zero = false;
  return hpl_plat_pages_commit(addr, size).kind == HPL_PLAT_OK ? 0 : ENOMEM;
}
int _mi_prim_decommit(void* addr, size_t size, bool* needs_recommit) {
  *needs_recommit = true;
  return hpl_plat_pages_decommit(addr, size).kind == HPL_PLAT_OK ? 0 : EINVAL;
}
int _mi_prim_reset(void* addr, size_t size) { (void)addr; (void)size; return 0; }
int _mi_prim_reuse(void* addr, size_t size) { (void)addr; (void)size; return 0; }
int _mi_prim_protect(void* addr, size_t size, bool protect) {
  return (protect ? hpl_plat_pages_decommit(addr, size) : hpl_plat_pages_commit(addr, size)).kind == HPL_PLAT_OK ? 0 : EINVAL;
}
#else
size_t hpl_span_take(size_t n, size_t al);
void hpl_span_give(size_t a, size_t n);
static size_t hpl_mi_span(size_t size) { return (size + 65535) & ~(size_t)65535; }
int _mi_prim_free(void* addr, size_t size) { if (size != 0) hpl_span_give((size_t)addr, hpl_mi_span(size)); return 0; }
int _mi_prim_alloc(void* hint_addr, size_t size, size_t try_alignment, bool commit, bool allow_large, bool* is_large, bool* is_zero, void** addr) {
  (void)hint_addr; (void)commit; (void)allow_large;
  *is_large = false;
  *is_zero = false;
  size_t al = 65536;
  while (al < try_alignment && al != 0) al <<= 1;
  size_t a = size == 0 || al == 0 || size > SIZE_MAX - 65535 ? 0 : hpl_span_take(hpl_mi_span(size), al);
  *addr = (void*)a;
  return a == 0 ? ENOMEM : 0;
}
int _mi_prim_commit(void* addr, size_t size, bool* is_zero) { (void)addr; (void)size; *is_zero = false; return 0; }
int _mi_prim_decommit(void* addr, size_t size, bool* needs_recommit) { (void)addr; (void)size; *needs_recommit = false; return 0; }
int _mi_prim_reset(void* addr, size_t size) { (void)addr; (void)size; return 0; }
int _mi_prim_reuse(void* addr, size_t size) { (void)addr; (void)size; return 0; }
int _mi_prim_protect(void* addr, size_t size, bool protect) { (void)addr; (void)size; (void)protect; return 0; }
#endif

int _mi_prim_alloc_huge_os_pages(void* hint_addr, size_t size, int numa_node, bool* is_zero, void** addr) {
  (void)hint_addr; (void)size; (void)numa_node;
  *is_zero = false;
  *addr = NULL;
  return ENOMEM;
}
size_t _mi_prim_numa_node(void) { return 0; }
size_t _mi_prim_numa_node_count(void) { return 1; }

mi_msecs_t _mi_prim_clock_now(void) {
#if HPL_PLAT_HAS_CLOCK
  return (mi_msecs_t)(hpl_plat_clock_mono_ns() / 1000000u);
#else
  return 0;
#endif
}
void _mi_prim_process_info(mi_process_info_t* pinfo) { (void)pinfo; }

void _mi_prim_out_stderr(const char* msg) {
#if HPL_PLAT_HAS_CONSOLE
  hpl_plat_write(HPL_PLAT_STDERR, msg, _mi_strlen(msg));
#else
  (void)msg;
#endif
}
int _mi_prim_getenv(const char* name, char* result, size_t result_size) { (void)name; (void)result; (void)result_size; return 0; }

bool _mi_prim_random_buf(void* buf, size_t buf_len) {
#if HPL_PLAT_HAS_RANDOM
  return hpl_plat_random(buf, buf_len).kind == HPL_PLAT_OK;
#else
  (void)buf; (void)buf_len;
  return false;
#endif
}

#ifdef HPL_MI_PTHREADS
static pthread_key_t hpl_mi_theap_key;
static bool hpl_mi_theap_key_set;
static void hpl_mi_thread_end(void* theap) { if (theap != NULL) _mi_thread_done((mi_theap_t*)theap); }
void _mi_prim_thread_init_auto_done(void) { hpl_mi_theap_key_set = pthread_key_create(&hpl_mi_theap_key, &hpl_mi_thread_end) == 0; }
void _mi_prim_thread_done_auto_done(void) {
  if (hpl_mi_theap_key_set) { hpl_mi_theap_key_set = false; pthread_key_delete(hpl_mi_theap_key); }
}
void _mi_prim_thread_associate_default_theap(mi_theap_t* theap) {
  if (hpl_mi_theap_key_set) pthread_setspecific(hpl_mi_theap_key, theap);
}
void _mi_prim_thread_yield(void) { sched_yield(); }
#else
void _mi_prim_thread_init_auto_done(void) {}
void _mi_prim_thread_done_auto_done(void) {}
void _mi_prim_thread_associate_default_theap(mi_theap_t* theap) { (void)theap; }
void _mi_prim_thread_yield(void) {}
#endif
bool _mi_prim_thread_is_in_threadpool(void) { return false; }

#if defined(__clang__)
#define HPL_MI_CTOR __attribute__((constructor(101)))
#define HPL_MI_DTOR __attribute__((destructor(101)))
#else
#define HPL_MI_CTOR __attribute__((constructor))
#define HPL_MI_DTOR __attribute__((destructor))
#endif
static void HPL_MI_CTOR hpl_mi_process_attach(void) { _mi_auto_process_init(); }
static void HPL_MI_DTOR hpl_mi_process_detach(void) { _mi_auto_process_done(); }
bool _mi_is_redirected(void) { return false; }
bool _mi_allocator_init(const char** message) { if (message != NULL) *message = NULL; return true; }
void _mi_allocator_done(void) {}
