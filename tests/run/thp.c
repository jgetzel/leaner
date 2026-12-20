#include <stdio.h>
#include <string.h>
#include <lean/lean.h>
uint64_t thp_probe(lean_object* u) {
  (void)u;
  unsigned long a = (unsigned long)mi_malloc(64), s, e; int in = 0, hg = 0; char l[512];
  FILE* f = fopen("/proc/self/smaps", "r");
  while (f && fgets(l, sizeof l, f))
    if (sscanf(l, "%lx-%lx ", &s, &e) == 2 && strchr(l, '-') < strchr(l, ' ')) in = s <= a && a < e;
    else if (in && !strncmp(l, "VmFlags:", 8)) hg = strstr(l, " hg") != NULL;
  if (f) fclose(f);
  return mi_option_get(mi_option_allow_thp) + 2 * hg;
}
