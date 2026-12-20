#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <dirent.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/file.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <sys/stat.h>
#define HPL_PLAT_PAGES_OVERCOMMIT 1

static int hpl_plat_linux_argc;
static char** hpl_plat_linux_argv;

int main(int argc, char** argv) {
  hpl_plat_linux_argc = argc;
  hpl_plat_linux_argv = argv;
  return hpl_start();
}

#define HPL_PLAT_LINUX_ERRS(X) \
  X(E2BIG, RESOURCE_EXHAUSTED, "argument list too long") X(EACCES, PERMISSION_DENIED, "permission denied") \
  X(EADDRINUSE, RESOURCE_BUSY, "address already in use") X(EADDRNOTAVAIL, UNSUPPORTED, "address not available") \
  X(EAFNOSUPPORT, UNSUPPORTED, "address family not supported") X(EAGAIN, RESOURCE_EXHAUSTED, "resource temporarily unavailable") \
  X(EBADF, INVALID_ARGUMENT, "bad file descriptor") X(EBUSY, RESOURCE_BUSY, "resource busy or locked") \
  X(ECONNABORTED, PERMISSION_DENIED, "software caused connection abort") X(ECONNREFUSED, NO_SUCH_THING, "connection refused") \
  X(ECONNRESET, RESOURCE_VANISHED, "connection reset by peer") X(EDESTADDRREQ, INVALID_ARGUMENT, "destination address required") \
  X(EEXIST, ALREADY_EXISTS, "file already exists") X(EFAULT, OTHER, "bad address in system call argument") \
  X(EFBIG, PERMISSION_DENIED, "file too large") X(EHOSTUNREACH, NO_SUCH_THING, "host is unreachable") \
  X(EILSEQ, INVALID_ARGUMENT, "illegal byte sequence") X(EINTR, INTERRUPTED, "interrupted system call") \
  X(EINVAL, INVALID_ARGUMENT, "invalid argument") X(EIO, HARDWARE_FAULT, "i/o error") \
  X(EISCONN, ALREADY_EXISTS, "socket is already connected") X(EISDIR, INAPPROPRIATE_TYPE, "illegal operation on a directory") \
  X(ELOOP, INVALID_ARGUMENT, "too many symbolic links encountered") X(EMFILE, RESOURCE_EXHAUSTED, "too many open files") \
  X(EMLINK, RESOURCE_EXHAUSTED, "too many links") X(EMSGSIZE, RESOURCE_EXHAUSTED, "message too long") \
  X(ENAMETOOLONG, INVALID_ARGUMENT, "name too long") X(ENETDOWN, RESOURCE_VANISHED, "network is down") \
  X(ENETUNREACH, NO_SUCH_THING, "network is unreachable") X(ENFILE, RESOURCE_EXHAUSTED, "file table overflow") \
  X(ENOBUFS, RESOURCE_EXHAUSTED, "no buffer space available") X(ENODEV, UNSUPPORTED, "no such device") \
  X(ENOENT, NO_FILE_OR_DIRECTORY, "no such file or directory") X(ENOMEM, RESOURCE_EXHAUSTED, "not enough memory") \
  X(ENOPROTOOPT, UNSUPPORTED, "protocol not available") X(ENOSPC, RESOURCE_EXHAUSTED, "no space left on device") \
  X(ENOSYS, UNSUPPORTED, "function not implemented") X(ENOTCONN, INVALID_ARGUMENT, "socket is not connected") \
  X(ENOTDIR, INAPPROPRIATE_TYPE, "not a directory") X(ENOTEMPTY, UNSATISFIED_CONSTRAINTS, "directory not empty") \
  X(ENOTSOCK, INVALID_ARGUMENT, "socket operation on non-socket") X(ENOTTY, ILLEGAL_OPERATION, "inappropriate ioctl for device") \
  X(ENXIO, NO_SUCH_THING, "no such device or address") X(EOPNOTSUPP, UNSUPPORTED, "operation not supported on socket") \
  X(EPERM, PERMISSION_DENIED, "operation not permitted") X(EPIPE, RESOURCE_VANISHED, "broken pipe") \
  X(EPROTO, PROTOCOL_ERROR, "protocol error") X(EPROTONOSUPPORT, PROTOCOL_ERROR, "protocol not supported") \
  X(EPROTOTYPE, PROTOCOL_ERROR, "protocol wrong type for socket") X(ERANGE, UNSUPPORTED, "result too large") \
  X(EROFS, PERMISSION_DENIED, "read-only file system") X(ESPIPE, UNSUPPORTED, "invalid seek") \
  X(ESRCH, NO_SUCH_THING, "no such process") X(ETIMEDOUT, TIME_EXPIRED, "connection timed out") \
  X(ETXTBSY, RESOURCE_BUSY, "text file is busy") X(EXDEV, UNSUPPORTED, "cross-device link not permitted") \
  X(ENODATA, NO_SUCH_THING, "no data available") X(ENOMSG, NO_SUCH_THING, "no data available") \
  X(ENOEXEC, INVALID_ARGUMENT, "invalid argument") \
  X(EBADMSG, PROTOCOL_ERROR, "protocol error") X(ECHILD, NO_SUCH_THING, "no such process") \
  X(EDEADLK, RESOURCE_BUSY, "resource busy or locked") X(EDOM, INVALID_ARGUMENT, "invalid argument") \
  X(EIDRM, RESOURCE_VANISHED, "broken pipe") X(EINPROGRESS, ALREADY_EXISTS, "socket is already connected") \
  X(ENETRESET, RESOURCE_VANISHED, "connection reset by peer") X(ENOLCK, RESOURCE_EXHAUSTED, "resource temporarily unavailable") \
  X(ENOLINK, RESOURCE_VANISHED, "connection reset by peer") X(ENOSR, RESOURCE_EXHAUSTED, "no buffer space available") \
  X(ENOSTR, INVALID_ARGUMENT, "invalid argument") X(ETIME, TIME_EXPIRED, "connection timed out") \
  X(EALREADY, OTHER, "connection already in progress") X(ECANCELED, OTHER, "operation canceled") \
  X(EOVERFLOW, OTHER, "value too large for defined data type") X(EHOSTDOWN, OTHER, "host is down") \
  X(ESHUTDOWN, OTHER, "cannot send after transport endpoint shutdown") X(EREMOTEIO, OTHER, "remote I/O error") \
  X(ESOCKTNOSUPPORT, OTHER, "socket type not supported") X(EUNATCH, OTHER, "protocol driver not attached")
static hpl_plat_err hpl_plat_linux_err(int e) {
  hpl_plat_err r = { HPL_PLAT_OTHER, e, NULL };
  switch (e) {
#define X(n, k, t) case n: r.kind = HPL_PLAT_##k; r.text = t; break;
  HPL_PLAT_LINUX_ERRS(X)
#undef X
  default: break;
  }
  return r;
}
static const hpl_plat_err hpl_plat_linux_ok = { HPL_PLAT_OK, 0, NULL };

void hpl_plat_exit(int code) { exit(code); }
void hpl_plat_abort(void) { abort(); }

hpl_plat_err hpl_plat_write(int stream, const void* p, size_t n) {
  const char* q = (const char*)p;
  while (n > 0) {
    ssize_t r = write(stream, q, n);
    if (r < 0) { if (errno == EINTR) continue; return hpl_plat_linux_err(errno); }
    q += r; n -= (size_t)r;
  }
  return hpl_plat_linux_ok;
}

hpl_plat_err hpl_plat_read(int stream, void* p, size_t n, size_t* got) {
  for (;;) {
    ssize_t r = read(stream, p, n);
    if (r >= 0) { *got = (size_t)r; return hpl_plat_linux_ok; }
    if (errno != EINTR) { *got = 0; return hpl_plat_linux_err(errno); }
  }
}

int hpl_plat_is_terminal(int stream) { return isatty(stream); }

size_t hpl_plat_buffer_size(int stream) {
  struct stat st;
  if (fstat(stream, &st) == 0 && st.st_blksize > 0 && st.st_blksize < 8192) return (size_t)st.st_blksize;
  return 8192;
}

char** hpl_plat_args(int* argc) { *argc = hpl_plat_linux_argc; return hpl_plat_linux_argv; }

size_t hpl_plat_page_size(void) { return (size_t)sysconf(_SC_PAGESIZE); }

void* hpl_plat_pages_reserve(size_t size, size_t align) {
  size_t extra = align > hpl_plat_page_size() ? align : 0;
  char* p = (char*)mmap(NULL, size + extra, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == (char*)MAP_FAILED) return NULL;
  if (extra == 0) return p;
  char* a = (char*)(((uintptr_t)p + align - 1) & ~(uintptr_t)(align - 1));
  if (a > p) munmap(p, (size_t)(a - p));
  if (a + size < p + size + extra) munmap(a + size, (size_t)(p + size + extra - (a + size)));
  return a;
}

hpl_plat_err hpl_plat_pages_commit(void* p, size_t n) {
  return mprotect(p, n, PROT_READ | PROT_WRITE) == 0 ? hpl_plat_linux_ok : hpl_plat_linux_err(errno);
}

hpl_plat_err hpl_plat_pages_decommit(void* p, size_t n) {
  return mmap(p, n, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE | MAP_FIXED, -1, 0) != MAP_FAILED ? hpl_plat_linux_ok
    : hpl_plat_linux_err(errno);
}

hpl_plat_err hpl_plat_pages_purge(void* p, size_t n) {
  return madvise(p, n, MADV_DONTNEED) == 0 ? hpl_plat_linux_ok : hpl_plat_linux_err(errno);
}

void hpl_plat_pages_release(void* p, size_t size) { munmap(p, size); }

uint64_t hpl_plat_clock_mono_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}
hpl_plat_err hpl_plat_clock_wall(int64_t* sec, uint32_t* nsec) {
  struct timespec ts;
  if (clock_gettime(CLOCK_REALTIME, &ts) != 0) return hpl_plat_linux_err(errno);
  *sec = ts.tv_sec; *nsec = (uint32_t)ts.tv_nsec;
  return hpl_plat_linux_ok;
}
void hpl_plat_sleep_ns(uint64_t ns) {
  struct timespec ts = { (time_t)(ns / 1000000000u), (long)(ns % 1000000000u) };
  while (nanosleep(&ts, &ts) != 0 && errno == EINTR) {}
}

hpl_plat_err hpl_plat_random(void* p, size_t n) {
  char* q = (char*)p;
  while (n > 0) {
    ssize_t r = getrandom(q, n, 0);
    if (r < 0) { if (errno == EINTR) continue; return hpl_plat_linux_err(errno); }
    q += r; n -= (size_t)r;
  }
  return hpl_plat_linux_ok;
}

static hpl_plat_err hpl_plat_linux_text(const char* s, char* buf, size_t cap, size_t* len) {
  size_t n = strlen(s);
  *len = n;
  if (cap > 0) { size_t k = n < cap - 1 ? n : cap - 1; memcpy(buf, s, k); buf[k] = 0; }
  return hpl_plat_linux_ok;
}
hpl_plat_err hpl_plat_env_get(const char* name, char* buf, size_t cap, size_t* len) {
  const char* v = getenv(name);
  if (!v) { hpl_plat_err r = { HPL_PLAT_NO_SUCH_THING, 0, NULL }; *len = 0; return r; }
  return hpl_plat_linux_text(v, buf, cap, len);
}

hpl_plat_err hpl_plat_file_open(const char* path, uint32_t mode, hpl_plat_file* f) {
  int fl = O_CLOEXEC;
  if ((mode & HPL_PLAT_FILE_READ) && (mode & HPL_PLAT_FILE_WRITE)) fl |= O_RDWR;
  else if (mode & HPL_PLAT_FILE_WRITE) fl |= O_WRONLY;
  else fl |= O_RDONLY;
  if (mode & HPL_PLAT_FILE_CREATE) fl |= O_CREAT;
  if (mode & HPL_PLAT_FILE_TRUNCATE) fl |= O_TRUNC;
  if (mode & HPL_PLAT_FILE_APPEND) fl |= O_APPEND;
  if (mode & HPL_PLAT_FILE_EXCLUSIVE) fl |= O_EXCL;
  int fd = open(path, fl, (mode & HPL_PLAT_FILE_PRIVATE) ? 0600 : 0666);
  if (fd < 0) return hpl_plat_linux_err(errno);
  *f = fd;
  return hpl_plat_linux_ok;
}
hpl_plat_err hpl_plat_file_close(hpl_plat_file f) { return close((int)f) == 0 ? hpl_plat_linux_ok : hpl_plat_linux_err(errno); }
hpl_plat_err hpl_plat_file_read(hpl_plat_file f, void* p, size_t n, size_t* got) {
  for (;;) {
    ssize_t r = read((int)f, p, n);
    if (r >= 0) { *got = (size_t)r; return hpl_plat_linux_ok; }
    if (errno != EINTR) { *got = 0; return hpl_plat_linux_err(errno); }
  }
}
hpl_plat_err hpl_plat_file_write(hpl_plat_file f, const void* p, size_t n) {
  const char* q = (const char*)p;
  while (n > 0) {
    ssize_t r = write((int)f, q, n);
    if (r < 0) { if (errno == EINTR) continue; return hpl_plat_linux_err(errno); }
    q += r; n -= (size_t)r;
  }
  return hpl_plat_linux_ok;
}
hpl_plat_err hpl_plat_file_seek(hpl_plat_file f, int64_t off, int whence, uint64_t* pos) {
  off_t r = lseek((int)f, (off_t)off, whence == HPL_PLAT_SEEK_SET ? SEEK_SET : whence == HPL_PLAT_SEEK_CUR ? SEEK_CUR : SEEK_END);
  if (r < 0) return hpl_plat_linux_err(errno);
  *pos = (uint64_t)r;
  return hpl_plat_linux_ok;
}
hpl_plat_err hpl_plat_file_size(hpl_plat_file f, uint64_t* size) {
  struct stat st;
  if (fstat((int)f, &st) != 0) return hpl_plat_linux_err(errno);
  *size = (uint64_t)st.st_size;
  return hpl_plat_linux_ok;
}
hpl_plat_err hpl_plat_file_truncate(hpl_plat_file f, uint64_t size) {
  return ftruncate((int)f, (off_t)size) == 0 ? hpl_plat_linux_ok : hpl_plat_linux_err(errno);
}
int hpl_plat_file_is_terminal(hpl_plat_file f) { return isatty((int)f); }
hpl_plat_err hpl_plat_file_lock(hpl_plat_file f, int exclusive, int wait, int* got) {
  *got = 1;
  while (flock((int)f, (exclusive ? LOCK_EX : LOCK_SH) | (wait ? 0 : LOCK_NB)) != 0) {
    if (errno == EINTR) continue;
    if (!wait && errno == EWOULDBLOCK) { *got = 0; return hpl_plat_linux_ok; }
    return hpl_plat_linux_err(errno);
  }
  return hpl_plat_linux_ok;
}
hpl_plat_err hpl_plat_file_unlock(hpl_plat_file f) { return flock((int)f, LOCK_UN) == 0 ? hpl_plat_linux_ok : hpl_plat_linux_err(errno); }
hpl_plat_err hpl_plat_stat_path(const char* path, int follow, hpl_plat_stat* out) {
  struct stat st;
  if ((follow ? stat(path, &st) : lstat(path, &st)) != 0) return hpl_plat_linux_err(errno);
  out->size = (uint64_t)st.st_size; out->nlink = (uint64_t)st.st_nlink;
  out->atime_s = st.st_atim.tv_sec; out->atime_ns = (uint32_t)st.st_atim.tv_nsec;
  out->mtime_s = st.st_mtim.tv_sec; out->mtime_ns = (uint32_t)st.st_mtim.tv_nsec;
  out->type = S_ISDIR(st.st_mode) ? HPL_PLAT_TYPE_DIR : S_ISREG(st.st_mode) ? HPL_PLAT_TYPE_FILE : S_ISLNK(st.st_mode) ? HPL_PLAT_TYPE_SYMLINK
    : HPL_PLAT_TYPE_OTHER;
  return hpl_plat_linux_ok;
}
hpl_plat_err hpl_plat_dir_create(const char* path) { return mkdir(path, 0777) == 0 ? hpl_plat_linux_ok : hpl_plat_linux_err(errno); }
hpl_plat_err hpl_plat_dir_create_private(const char* path) { return mkdir(path, 0700) == 0 ? hpl_plat_linux_ok : hpl_plat_linux_err(errno); }
hpl_plat_err hpl_plat_dir_remove(const char* path) { return rmdir(path) == 0 ? hpl_plat_linux_ok : hpl_plat_linux_err(errno); }
hpl_plat_err hpl_plat_remove(const char* path) { return unlink(path) == 0 ? hpl_plat_linux_ok : hpl_plat_linux_err(errno); }
hpl_plat_err hpl_plat_rename(const char* from, const char* to) { return rename(from, to) == 0 ? hpl_plat_linux_ok : hpl_plat_linux_err(errno); }
hpl_plat_err hpl_plat_link(const char* from, const char* to) { return link(from, to) == 0 ? hpl_plat_linux_ok : hpl_plat_linux_err(errno); }
hpl_plat_err hpl_plat_chmod(const char* path, uint32_t mode) { return chmod(path, (mode_t)mode) == 0 ? hpl_plat_linux_ok : hpl_plat_linux_err(errno); }
hpl_plat_err hpl_plat_realpath(const char* path, char* buf, size_t cap, size_t* len) {
  char* r = realpath(path, NULL);
  if (!r) return hpl_plat_linux_err(errno);
  hpl_plat_err e = hpl_plat_linux_text(r, buf, cap, len);
  free(r);
  return e;
}
hpl_plat_err hpl_plat_current_dir(char* buf, size_t cap, size_t* len) {
  char* r = getcwd(NULL, 0);
  if (!r) return hpl_plat_linux_err(errno);
  hpl_plat_err e = hpl_plat_linux_text(r, buf, cap, len);
  free(r);
  return e;
}
hpl_plat_err hpl_plat_app_path(char* buf, size_t cap, size_t* len) {
  char b[4096];
  ssize_t n = readlink("/proc/self/exe", b, sizeof b - 1);
  if (n < 0) return hpl_plat_linux_err(errno);
  b[n] = 0;
  return hpl_plat_linux_text(b, buf, cap, len);
}
hpl_plat_err hpl_plat_dir_open(const char* path, hpl_plat_dir* d) {
  DIR* p = opendir(path);
  if (!p) return hpl_plat_linux_err(errno);
  *d = (hpl_plat_dir)p;
  return hpl_plat_linux_ok;
}
hpl_plat_err hpl_plat_dir_next(hpl_plat_dir d, char* buf, size_t cap, size_t* len) {
  struct dirent* e;
  while ((e = readdir((DIR*)d)) != NULL) {
    if (strcmp(e->d_name, ".") == 0 || strcmp(e->d_name, "..") == 0) continue;
    if (strlen(e->d_name) >= cap) return hpl_plat_linux_err(ENAMETOOLONG);
    return hpl_plat_linux_text(e->d_name, buf, cap, len);
  }
  *len = 0;
  return hpl_plat_linux_ok;
}
void hpl_plat_dir_close(hpl_plat_dir d) { closedir((DIR*)d); }

#if HPL_PLAT_HAS_THREADS && defined(HPL_PLAT_USE_THREADS)
#include <limits.h>
#include <pthread.h>
#include <linux/futex.h>
#include <sys/syscall.h>
unsigned hpl_plat_thread_count(void) {
  unsigned long m[64];
  long r = syscall(SYS_sched_getaffinity, 0, sizeof m, m);
  unsigned n = 0;
  for (long i = 0; i < r / (long)sizeof m[0]; i++) n += (unsigned)__builtin_popcountl(m[i]);
  if (n > 0) return n;
  long k = sysconf(_SC_NPROCESSORS_ONLN);
  return k < 1 ? 1 : (unsigned)k;
}
typedef struct { void (*entry)(void*); void* arg; } hpl_plat_linux_start_t;
static void* hpl_plat_linux_thread(void* p) {
  hpl_plat_linux_start_t s = *(hpl_plat_linux_start_t*)p;
  free(p);
  s.entry(s.arg);
  return NULL;
}
int hpl_plat_thread_start(void (*entry)(void*), void* arg, size_t stack) {
  hpl_plat_linux_start_t* s = (hpl_plat_linux_start_t*)malloc(sizeof *s);
  if (!s) return ENOMEM;
  s->entry = entry; s->arg = arg;
  pthread_attr_t a;
  int r = pthread_attr_init(&a);
  if (r == 0) r = pthread_attr_setdetachstate(&a, PTHREAD_CREATE_DETACHED);
  if (r == 0 && stack) r = pthread_attr_setstacksize(&a, stack < PTHREAD_STACK_MIN ? PTHREAD_STACK_MIN : stack);
  pthread_t t;
  if (r == 0) r = pthread_create(&t, &a, hpl_plat_linux_thread, s);
  pthread_attr_destroy(&a);
  if (r != 0) free(s);
  return r;
}
void hpl_plat_park(uint32_t* addr, uint32_t v) { syscall(SYS_futex, addr, FUTEX_WAIT_PRIVATE, v, NULL, NULL, 0); }
void hpl_plat_unpark(uint32_t* addr) { syscall(SYS_futex, addr, FUTEX_WAKE_PRIVATE, INT_MAX, NULL, NULL, 0); }
#endif

#include <pthread.h>
extern int pthread_getattr_np(pthread_t, pthread_attr_t*);
int hpl_plat_stack_bounds(uintptr_t* lo, uintptr_t* hi) {
  pthread_attr_t a;
  void* p;
  size_t n;
  if (pthread_getattr_np(pthread_self(), &a) != 0) return -1;
  int r = pthread_attr_getstack(&a, &p, &n);
  pthread_attr_destroy(&a);
  if (r != 0) return -1;
  *lo = (uintptr_t)p;
  *hi = (uintptr_t)p + n;
  return 0;
}

void* hpl_plat_malloc(size_t n) { return malloc(n); }
void hpl_plat_free(void* p) { free(p); }
