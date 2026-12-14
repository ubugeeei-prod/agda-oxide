/* Copy once per module before releasing the OCaml domain lock. Rust never
   observes GC-managed pointers and never calls back into OCaml. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <caml/alloc.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <caml/threads.h>
#include <caml/custom.h>
#include <caml/bigarray.h>
#if (defined(__unix__) || defined(__APPLE__)) && (defined(__aarch64__) || defined(__x86_64__))
#define AGX_UNARY_MAPPING
#include <sys/mman.h>
#include <unistd.h>
#endif

struct agx_cranelift_output {
  int32_t status;
  uint8_t *data;
  size_t length;
  size_t capacity;
};

extern struct agx_cranelift_output agx_aot_build_v2(const int64_t *, size_t, int32_t);
extern void agx_aot_free_v2(struct agx_cranelift_output);

static void release_output(value owner) {
  struct agx_cranelift_output *output =
      *(struct agx_cranelift_output **)Data_custom_val(owner);
  if (output) {
    if (output->data) agx_aot_free_v2(*output);
    free(output);
  }
}

static struct custom_operations output_operations = {
  .identifier = "agx.cranelift.output.v1",
  .finalize = release_output,
  .compare = custom_compare_default,
  .hash = custom_hash_default,
  .serialize = custom_serialize_default,
  .deserialize = custom_deserialize_default,
  .compare_ext = custom_compare_ext_default,
  .fixed_length = custom_fixed_length_default
};

static value build(int32_t action, value commands) {
  CAMLparam1(commands);
  CAMLlocal1(owner);
  size_t length = Wosize_val(commands);
  if (length > 1000000) caml_invalid_argument("Cranelift command buffer limit");
  owner = caml_alloc_custom(&output_operations, sizeof(void *), 0, 1);
  *(struct agx_cranelift_output **)Data_custom_val(owner) = NULL;
  struct agx_cranelift_output *output = calloc(1, sizeof(*output));
  if (!output) caml_raise_out_of_memory();
  *(struct agx_cranelift_output **)Data_custom_val(owner) = output;
  int64_t *copy = malloc((length ? length : 1) * sizeof(int64_t));
  if (!copy) caml_raise_out_of_memory();
  for (size_t i = 0; i < length; ++i) copy[i] = Long_val(Field(commands, i));
  caml_enter_blocking_section();
  *output = agx_aot_build_v2(copy, length, action);
  free(copy);
  caml_leave_blocking_section();
  CAMLreturn(owner);
}

CAMLprim value agx_cranelift_compile(value mode, value commands) {
  CAMLparam2(mode, commands);
  CAMLlocal3(result, bytes, owner);
  owner = build((int32_t)Long_val(mode), commands);
  struct agx_cranelift_output *output =
      *(struct agx_cranelift_output **)Data_custom_val(owner);
  /* Native output stays owned until all OCaml allocations succeed. An OCaml
     custom block gives it a finalizer even when allocation raises. */
  bytes = caml_alloc_initialized_string(output->length, (const char *)output->data);
  int status = output->status;
  agx_aot_free_v2(*output);
  output->data = NULL;
  result = caml_alloc_tuple(2);
  Store_field(result, 0, Val_int(status));
  Store_field(result, 1, bytes);
  CAMLreturn(result);
}

#ifdef AGX_UNARY_MAPPING
/* [arena] is 0 for an entry without one, or the arena's byte size. */
struct unary { void *address; size_t length; size_t arena; };

static void release_unary(value handle) {
  struct unary *code = Data_custom_val(handle);
  if (code->address) munmap(code->address, code->length);
}

static const struct custom_operations unary_operations = {
  .identifier = "agx.cranelift.unary.v1", .finalize = release_unary
};

/* The only source of instructions is the verified unary compiler. Never
   expose an interface for mapping caller-supplied bytes. */
static value publish(const struct agx_cranelift_output *output, size_t arena) {
  CAMLparam0();
  CAMLlocal1(handle);
  const size_t length = output->length;
  long page = sysconf(_SC_PAGESIZE);
  if (page <= 0 || !length || length > 65536) CAMLreturn(Val_none);
  size_t rounded = ((length - 1) / page + 1) * page;
  handle = caml_alloc_custom_mem(&unary_operations, sizeof(struct unary), rounded);
  struct unary *code = Data_custom_val(handle);
  code->address = NULL;
  code->length = length;
  code->arena = arena;
  void *address = mmap(NULL, length, PROT_READ | PROT_WRITE,
                       MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (address == MAP_FAILED) CAMLreturn(Val_none);
  memcpy(address, output->data, length);
  if (mprotect(address, length, PROT_READ | PROT_EXEC) != 0) {
    munmap(address, length);
    CAMLreturn(Val_none);
  }
  __builtin___clear_cache((char *)address, (char *)address + length);
  code->address = address;
  CAMLreturn(caml_alloc_some(handle));
}
#endif

CAMLprim value agx_cranelift_unary(value commands) {
  CAMLparam1(commands);
  CAMLlocal4(result, owner, code, message);
  code = Val_none;
#ifdef AGX_UNARY_MAPPING
  owner = build(3, commands);
  struct agx_cranelift_output *output =
      *(struct agx_cranelift_output **)Data_custom_val(owner);
  if (output->status == 0) {
    code = publish(output, 0);
    message = caml_copy_string("");
  } else {
    message = caml_alloc_initialized_string(output->length, (const char *)output->data);
  }
  agx_aot_free_v2(*output);
  output->data = NULL;
#else
  message = caml_copy_string("");
#endif
  result = caml_alloc_tuple(2);
  Store_field(result, 0, code);
  Store_field(result, 1, message);
  CAMLreturn(result);
}

CAMLprim value agx_cranelift_unary_call(value handle, value input) {
#ifdef AGX_UNARY_MAPPING
  struct unary *code = Data_custom_val(handle);
  /* An arena entry takes a second argument. */
  if (code->arena) return Val_long(-4);
  return Val_long(((int64_t (*)(int64_t))code->address)(Long_val(input)));
#else
  return Val_long(0);
#endif
}

CAMLprim value agx_cranelift_arena_unary(value commands, value mode, value bytes) {
  CAMLparam3(commands, mode, bytes);
  CAMLlocal4(result, owner, code, message);
  code = Val_none;
#ifdef AGX_UNARY_MAPPING
  owner = build((int32_t)Long_val(mode), commands);
  struct agx_cranelift_output *output =
      *(struct agx_cranelift_output **)Data_custom_val(owner);
  if (output->status == 0) {
    code = publish(output, (size_t)Long_val(bytes));
    message = caml_copy_string("");
  } else {
    message = caml_alloc_initialized_string(output->length, (const char *)output->data);
  }
  agx_aot_free_v2(*output);
  output->data = NULL;
#else
  message = caml_copy_string("");
#endif
  result = caml_alloc_tuple(2);
  Store_field(result, 0, code);
  Store_field(result, 1, message);
  CAMLreturn(result);
}

/* The compiled code masks every access to its own arena size, so a buffer
   of at least that size, 8-byte aligned, keeps every access inside it. */
CAMLprim value agx_cranelift_arena_call(value handle, value input, value arena) {
#ifdef AGX_UNARY_MAPPING
  struct unary *code = Data_custom_val(handle);
  struct caml_ba_array *buffer = Caml_ba_array_val(arena);
  uintptr_t data = (uintptr_t)buffer->data;
  if (!code->arena || (size_t)buffer->dim[0] < code->arena || data % 8 != 0)
    return Val_long(-4);
  return Val_long(((int64_t (*)(int64_t, int64_t))code->address)(
      Long_val(input), (int64_t)data));
#else
  return Val_long(-4);
#endif
}

CAMLprim value agx_cranelift_unary_size(value handle) {
#ifdef AGX_UNARY_MAPPING
  struct unary *code = Data_custom_val(handle);
  return Val_long(code->length);
#else
  return Val_long(0);
#endif
}
