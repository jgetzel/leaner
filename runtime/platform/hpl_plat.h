#ifndef HPL_PLAT_H
#define HPL_PLAT_H
#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
#ifndef HPL_PLAT_NAME
#error "hpl_plat.h: HPL_PLAT_NAME is not set (hpl --platform)"
#endif
#if defined(__clang__) || (defined(__GNUC__) && __GNUC__ >= 12)
#define HPL_PLAT_MISSING(g) __attribute__((unavailable("the platform " HPL_PLAT_NAME " has no group " g " (runtime/platform/" HPL_PLAT_NAME ".desc)")))
#else
#define HPL_PLAT_MISSING(g)
#endif
#define HPL_PLAT_NORETURN __attribute__((noreturn))

enum {
  HPL_PLAT_OK = 0, HPL_PLAT_ALREADY_EXISTS, HPL_PLAT_OTHER, HPL_PLAT_RESOURCE_BUSY, HPL_PLAT_RESOURCE_VANISHED,
  HPL_PLAT_UNSUPPORTED, HPL_PLAT_HARDWARE_FAULT, HPL_PLAT_UNSATISFIED_CONSTRAINTS, HPL_PLAT_ILLEGAL_OPERATION,
  HPL_PLAT_PROTOCOL_ERROR, HPL_PLAT_TIME_EXPIRED, HPL_PLAT_INTERRUPTED, HPL_PLAT_NO_FILE_OR_DIRECTORY, HPL_PLAT_INVALID_ARGUMENT,
  HPL_PLAT_PERMISSION_DENIED, HPL_PLAT_RESOURCE_EXHAUSTED, HPL_PLAT_INAPPROPRIATE_TYPE, HPL_PLAT_NO_SUCH_THING, HPL_PLAT_UNEXPECTED_EOF
};
typedef struct { int32_t kind; int32_t raw; const char* text; } hpl_plat_err;

int hpl_start(void);

HPL_PLAT_NORETURN void hpl_plat_exit(int code);
HPL_PLAT_NORETURN void hpl_plat_abort(void);

#define HPL_PLAT_STDIN 0
#define HPL_PLAT_STDOUT 1
#define HPL_PLAT_STDERR 2
#if HPL_PLAT_HAS_CONSOLE
#define HPL_PLAT_CONSOLE_FN
#else
#define HPL_PLAT_CONSOLE_FN HPL_PLAT_MISSING("console")
#endif
HPL_PLAT_CONSOLE_FN hpl_plat_err hpl_plat_write(int stream, const void* p, size_t n);
HPL_PLAT_CONSOLE_FN hpl_plat_err hpl_plat_read(int stream, void* p, size_t n, size_t* got);
HPL_PLAT_CONSOLE_FN int hpl_plat_is_terminal(int stream);
HPL_PLAT_CONSOLE_FN size_t hpl_plat_buffer_size(int stream);

#if HPL_PLAT_HAS_ARGS
#define HPL_PLAT_ARGS_FN
#else
#define HPL_PLAT_ARGS_FN HPL_PLAT_MISSING("args")
#endif
HPL_PLAT_ARGS_FN char** hpl_plat_args(int* argc);

#if HPL_PLAT_HAS_PAGES
#define HPL_PLAT_PAGES_FN
#else
#define HPL_PLAT_PAGES_FN HPL_PLAT_MISSING("pages")
#endif
HPL_PLAT_PAGES_FN size_t hpl_plat_page_size(void);
HPL_PLAT_PAGES_FN void* hpl_plat_pages_reserve(size_t size, size_t align);
HPL_PLAT_PAGES_FN hpl_plat_err hpl_plat_pages_commit(void* p, size_t n);
HPL_PLAT_PAGES_FN hpl_plat_err hpl_plat_pages_decommit(void* p, size_t n);
HPL_PLAT_PAGES_FN hpl_plat_err hpl_plat_pages_purge(void* p, size_t n);
HPL_PLAT_PAGES_FN void hpl_plat_pages_release(void* p, size_t size);

#if HPL_PLAT_HAS_ARENA
#define HPL_PLAT_ARENA_FN
#else
#define HPL_PLAT_ARENA_FN HPL_PLAT_MISSING("arena")
#endif
HPL_PLAT_ARENA_FN void* hpl_plat_arena(size_t* size);

#if HPL_PLAT_HAS_CLOCK
#define HPL_PLAT_CLOCK_FN
#else
#define HPL_PLAT_CLOCK_FN HPL_PLAT_MISSING("clock")
#endif
HPL_PLAT_CLOCK_FN uint64_t hpl_plat_clock_mono_ns(void);
HPL_PLAT_CLOCK_FN hpl_plat_err hpl_plat_clock_wall(int64_t* sec, uint32_t* nsec);
HPL_PLAT_CLOCK_FN void hpl_plat_sleep_ns(uint64_t ns);

#if HPL_PLAT_HAS_RANDOM
#define HPL_PLAT_RANDOM_FN
#else
#define HPL_PLAT_RANDOM_FN HPL_PLAT_MISSING("random")
#endif
HPL_PLAT_RANDOM_FN hpl_plat_err hpl_plat_random(void* p, size_t n);

typedef intptr_t hpl_plat_file;
typedef intptr_t hpl_plat_dir;
enum { HPL_PLAT_FILE_READ = 1, HPL_PLAT_FILE_WRITE = 2, HPL_PLAT_FILE_APPEND = 4, HPL_PLAT_FILE_CREATE = 8, HPL_PLAT_FILE_TRUNCATE = 16,
       HPL_PLAT_FILE_EXCLUSIVE = 32, HPL_PLAT_FILE_PRIVATE = 64 };
enum { HPL_PLAT_SEEK_SET = 0, HPL_PLAT_SEEK_CUR = 1, HPL_PLAT_SEEK_END = 2 };
#if HPL_PLAT_HAS_FILES
#define HPL_PLAT_FILES_FN
#else
#define HPL_PLAT_FILES_FN HPL_PLAT_MISSING("files")
#endif
enum { HPL_PLAT_TYPE_DIR = 0, HPL_PLAT_TYPE_FILE = 1, HPL_PLAT_TYPE_SYMLINK = 2, HPL_PLAT_TYPE_OTHER = 3 };
typedef struct { uint64_t size, nlink; int64_t atime_s, mtime_s; uint32_t atime_ns, mtime_ns; uint32_t type; } hpl_plat_stat;
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_file_open(const char* path, uint32_t mode, hpl_plat_file* f);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_file_close(hpl_plat_file f);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_file_read(hpl_plat_file f, void* p, size_t n, size_t* got);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_file_write(hpl_plat_file f, const void* p, size_t n);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_file_seek(hpl_plat_file f, int64_t off, int whence, uint64_t* pos);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_file_size(hpl_plat_file f, uint64_t* size);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_file_truncate(hpl_plat_file f, uint64_t size);
HPL_PLAT_FILES_FN int hpl_plat_file_is_terminal(hpl_plat_file f);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_file_lock(hpl_plat_file f, int exclusive, int wait, int* got);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_file_unlock(hpl_plat_file f);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_stat_path(const char* path, int follow, hpl_plat_stat* st);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_dir_create(const char* path);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_dir_create_private(const char* path);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_dir_remove(const char* path);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_realpath(const char* path, char* buf, size_t cap, size_t* len);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_current_dir(char* buf, size_t cap, size_t* len);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_app_path(char* buf, size_t cap, size_t* len);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_remove(const char* path);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_rename(const char* from, const char* to);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_link(const char* from, const char* to);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_chmod(const char* path, uint32_t mode);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_dir_open(const char* path, hpl_plat_dir* d);
HPL_PLAT_FILES_FN hpl_plat_err hpl_plat_dir_next(hpl_plat_dir d, char* buf, size_t cap, size_t* len);
HPL_PLAT_FILES_FN void hpl_plat_dir_close(hpl_plat_dir d);

#if HPL_PLAT_HAS_ENV
#define HPL_PLAT_ENV_FN
#else
#define HPL_PLAT_ENV_FN HPL_PLAT_MISSING("env")
#endif
HPL_PLAT_ENV_FN hpl_plat_err hpl_plat_env_get(const char* name, char* buf, size_t cap, size_t* len);

#if HPL_PLAT_HAS_THREADS
#define HPL_PLAT_THREADS_FN
#else
#define HPL_PLAT_THREADS_FN HPL_PLAT_MISSING("threads")
#endif
HPL_PLAT_THREADS_FN unsigned hpl_plat_thread_count(void);
HPL_PLAT_THREADS_FN int hpl_plat_thread_start(void (*entry)(void*), void* arg, size_t stack);
HPL_PLAT_THREADS_FN void hpl_plat_park(uint32_t* addr, uint32_t v);
HPL_PLAT_THREADS_FN void hpl_plat_unpark(uint32_t* addr);
HPL_PLAT_THREADS_FN int hpl_plat_stack_bounds(uintptr_t* lo, uintptr_t* hi);

#if HPL_PLAT_HAS_MALLOC
#define HPL_PLAT_MALLOC_FN
#else
#define HPL_PLAT_MALLOC_FN HPL_PLAT_MISSING("malloc")
#endif
HPL_PLAT_MALLOC_FN void* hpl_plat_malloc(size_t n);
HPL_PLAT_MALLOC_FN void hpl_plat_free(void* p);

#ifdef __cplusplus
}
#endif
#endif
