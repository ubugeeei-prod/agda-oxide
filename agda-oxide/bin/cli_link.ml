(* The C programs that wrap a checked native entry when [ag2o build] links a
   host executable. *)

(* Keep the same decimal and batch bounds as [ag2o run --nat]. All inputs
   and their results must succeed before the first line is published. *)
let unary_driver ~entry ~call ~print =
  Printf.sprintf
    {|
#include <inttypes.h>
#include <stdio.h>

%s

static int usage(void) {
  fputs("expected 1 to 4096 comma-separated natural numbers\n", stderr);
  return 2;
}

int main(int argc, char **argv) {
  if (argc != 2) return usage();
  const char *p = argv[1];
  const int64_t limit = INT64_MAX / 2;
  int64_t values[4096];
  size_t count = 0;
  for (;;) {
    if (count == 4096 || *p < '0' || *p > '9') return usage();
    int64_t n = 0;
    do {
      int digit = *p++ - '0';
      if (p - argv[1] > 81920 || n > (limit - digit) / 10) return usage();
      n = 10 * n + digit;
    } while (*p >= '0' && *p <= '9');
    values[count++] = n;
    if (!*p) break;
    if (*p++ != ',') return usage();
  }
  for (size_t i = 0; i < count; ++i) {
    values[i] = %s;
    if (values[i] == -2) {
      fputs("natural recursion budget exhausted\n", stderr);
      return 3;
    }
    if (values[i] == -3) {
      fputs("natural arena exhausted\n", stderr);
      return 3;
    }
    if (values[i] < 0) {
      fputs("natural intermediate exceeds the supported range\n", stderr);
      return 1;
    }
  }
  for (size_t i = 0; i < count; ++i)
    if (%s < 0) return 1;
  return fflush(stdout) == EOF;
}
|}
    entry call print

(* A Nat → Bool entry returns 0 or 1. Print the Boolean literals. A program
   that allocates takes an arena of [arena] bytes, reset for each input by
   the entry itself. *)
let driver ~arena ~print =
  if arena = 0 then
    unary_driver ~entry:"extern int64_t agx_entry_nat(int64_t);"
      ~call:"agx_entry_nat(values[i])" ~print
  else
    unary_driver
      ~entry:
        (Printf.sprintf
           "extern int64_t agx_entry_data(int64_t, uint8_t *);\n\
            static uint64_t arena[%d];"
           (arena / 8))
      ~call:"agx_entry_data(values[i], (uint8_t *)arena)" ~print

let natural_print = {|printf("%" PRId64 "\n", values[i])|}
let boolean_print = {|puts(values[i] ? "true" : "false")|}

let wrapper_source (result : Lower.result_kind) ~arena =
  let closed print =
    Printf.sprintf
      "#include <inttypes.h>\n\
       #include <stdio.h>\n\
       extern int64_t agx_entry(void);\n\
       int main(void) { return %s < 0 || fflush(stdout) == EOF; }\n"
      print
  in
  match result with
  | Bool_result -> closed {|puts(agx_entry() ? "true" : "false")|}
  | Nat_result -> closed {|printf("%" PRId64 "\n", agx_entry())|}
  | Nat_function -> driver ~arena ~print:natural_print
  | Bool_function -> driver ~arena ~print:boolean_print
