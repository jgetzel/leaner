HPL_RT_TLS_MODEL __thread hpl_rt_tls_t lean_g_tls = { 0, (void*)&_mi_theap_empty };
void lean_mi_theap_cache_init(void) { lean_g_tls.theap = mi_theap_get_default(); }
