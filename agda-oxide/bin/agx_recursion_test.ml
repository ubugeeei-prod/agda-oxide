let require, equal_string = Test.(require, equal_string)
let run_with_exit, containing = Agx_process_test.(run_with_exit, containing)

let check_series_batches, check_terms, check_object =
  Agx_abi_test.(check_series_batches, check_terms, check_object)

let register it =
  it "should link one natural function and reuse it across input batches"
    (fun () ->
      let input =
        {|module test where
import Agda.Builtin.Nat as N
main : N.Nat → N.Nat
main N.zero = 7
main (N.suc n) = N._*_ n n
|}
      in
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "cases" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let run code args =
            let result = Exec.run (program :: args) in
            require (result.status = Exec.Exited code) result.stderr;
            if code <> 0 then equal_string ~expected:"" result.stdout;
            result
          in
          List.iter
            (fun values ->
              let jit =
                run_with_exit ~input 0 [ "run"; "--nat"; values; "-" ]
              in
              equal_string ~expected:jit.stdout (run 0 [ values ]).stdout)
            [
              "0,1,2,6,0";
              "00002";
              String.concat "," (List.init 4096 string_of_int);
            ];
          containing (run 1 [ "2,4294967297" ]).stderr "natural intermediate";
          List.iter
            (fun values -> containing (run 2 values).stderr "expected")
            [
              [];
              [ "" ];
              [ "-1" ];
              [ "0x3" ];
              [ "1,"; "2" ];
              [ "1," ];
              [ "3,,4" ];
              [ "4611686018427387904" ];
              [ String.make 81921 '0' ];
              [ String.concat "," (List.init 4097 (fun _ -> "0")) ];
            ]));
  it "should compile factorial with the recursive result under multiplication"
    (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main N.zero = 1
main (N.suc k) = N._*_ (N.suc k) (main k)
|}
      in
      let run code args =
        run_with_exit ~input code [ "run"; "--nat"; args; "-" ]
      in
      let args = "0,1,2,5,10,20" in
      let expected = "1\n1\n2\n120\n3628800\n2432902008176640000\n" in
      equal_string ~expected (run 0 args).stdout;
      equal_string ~expected:"" (run 1 "5,21").stdout;
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "factorial" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let result = Exec.run [ program; args ] in
          require (result.status = Exec.Exited 0) result.stderr;
          equal_string ~expected result.stdout;
          let overflow = Exec.run [ program; "5,21" ] in
          require (overflow.status = Exec.Exited 1) overflow.stderr;
          equal_string ~expected:"" overflow.stdout);
      let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
      check_object obj.stdout
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  int64_t expected = 1;
  for (int64_t i = 0; i <= 20; ++i) {
    if (i > 0) expected *= i;
    if (agx_entry_nat(i) != expected) return 1;
  }
  return agx_entry_nat(21) != -1 || agx_entry_nat(-1) != -1;
}
|});
  it "should compile Fibonacci through the last representable term" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

fib : N.Nat → N.Nat
fib N.zero = 0
fib (N.suc N.zero) = 1
fib (N.suc (N.suc n)) = N._+_ (fib (N.suc n)) (fib n)

main : N.Nat → N.Nat
main n = fib n
|}
      in
      let fib = Array.make 91 0 in
      fib.(1) <- 1;
      for n = 2 to 90 do
        fib.(n) <- fib.(n - 1) + fib.(n - 2)
      done;
      let args = String.concat "," (List.init 91 string_of_int) in
      let expected =
        String.concat "" (List.init 91 (fun i -> Printf.sprintf "%d\n" fib.(i)))
      in
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "fib" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let check code args expected =
            let jit = run_with_exit ~input code [ "run"; "--nat"; args; "-" ] in
            let aot = Exec.run [ program; args ] in
            require (aot.status = Exec.Exited code) aot.stderr;
            equal_string ~expected jit.stdout;
            equal_string ~expected aot.stdout;
            if code = 1 then (
              containing jit.stderr "natural intermediate exceeds";
              containing aot.stderr "natural intermediate exceeds")
          in
          check 0 args expected;
          check 1 "90,91,0" "");
      let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
      check_object obj.stdout
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  if (agx_entry_nat(0) != 0) return 1;
  int64_t prev = 0, current = 1;
  for (int64_t n = 1; n <= 90; ++n) {
    if (agx_entry_nat(n) != current) return 1;
    int64_t next = prev + current;
    prev = current;
    current = next;
  }
  return current <= INT64_MAX / 2 || agx_entry_nat(91) != -1 ||
         agx_entry_nat(90) != prev;
}
|});
  it "should compile a power with a runtime base and exponent" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

pow : N.Nat → N.Nat → N.Nat
pow b N.zero = 1
pow b (N.suc k) = N._*_ b (pow b k)

main : N.Nat → N.Nat
main n = pow n n
|}
      in
      let run code args =
        run_with_exit ~input code [ "run"; "--nat"; args; "-" ]
      in
      let args = "0,1,2,3,15" in
      let expected = "1\n1\n4\n27\n437893890380859375\n" in
      equal_string ~expected (run 0 args).stdout;
      equal_string ~expected:"" (run 1 "2,16").stdout;
      let dump = run_with_exit ~input 0 [ "dump"; "clif"; "--nat"; "-" ] in
      containing dump.stdout "umulhi";
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "power" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let result = Exec.run [ program; args ] in
          require (result.status = Exec.Exited 0) result.stderr;
          equal_string ~expected result.stdout;
          let failed = Exec.run [ program; "2,16" ] in
          require (failed.status = Exec.Exited 1) failed.stderr;
          equal_string ~expected:"" failed.stdout);
      let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
      check_object obj.stdout
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 15; ++n) {
    int64_t x = 1;
    for (int64_t k = 0; k < n; ++k) x *= n;
    if (agx_entry_nat(n) != x) return 1;
  }
  return agx_entry_nat(16) != -1 || agx_entry_nat(-1) != -1;
}
|});
  it "should compile an unsaturated power as a unary entry" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

pow : N.Nat → N.Nat → N.Nat
pow b N.zero = 1
pow b (N.suc k) = N._*_ b (pow b k)

main : N.Nat → N.Nat
main = pow 2
|}
      in
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "powers" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let check code args expected =
            let jit = run_with_exit ~input code [ "run"; "--nat"; args; "-" ] in
            let aot = Exec.run [ program; args ] in
            require (aot.status = Exec.Exited code) aot.stderr;
            equal_string ~expected jit.stdout;
            equal_string ~expected aot.stdout
          in
          check 0 "0,1,10,61" "1\n2\n1024\n2305843009213693952\n";
          check 1 "1,62" ""));
  it "should link a bounded tail loop and report exhaustion before output"
    (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc n) = sum (N._+_ a (N.suc n)) n

main : N.Nat → N.Nat
main n = sum 0 n
|}
      in
      let jit code args =
        run_with_exit ~input code [ "run"; "--nat"; args; "-" ]
      in
      let args = "0,1,10,4096,5" and too_many = "10,4097" in
      let expected = "0\n1\n55\n8390656\n15\n" in
      equal_string ~expected (jit 0 args).stdout;
      let exhausted = jit 3 too_many in
      equal_string ~expected:"" exhausted.stdout;
      containing exhausted.stderr "recursion budget exhausted";
      let clif = run_with_exit ~input 0 [ "dump"; "clif"; "--nat"; "-" ] in
      containing clif.stdout "brif";
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "sum" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let result = Exec.run [ program; args ] in
          require (result.status = Exec.Exited 0) result.stderr;
          equal_string ~expected result.stdout;
          let limited = Exec.run [ program; too_many ] in
          require (limited.status = Exec.Exited 3) limited.stderr;
          equal_string ~expected:"" limited.stdout;
          containing limited.stderr "recursion budget exhausted");
      let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
      check_object obj.stdout
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t i = 0; i <= 4096; ++i)
    if (agx_entry_nat(i) != i * (i + 1) / 2) return 1;
  return agx_entry_nat(4097) != -2 || agx_entry_nat(-1) != -1 ||
         agx_entry_nat(INT64_MAX) != -1 || agx_entry_nat(INT64_MAX / 2) != -1;
}
|});
  let check_progression ~first ~stride ~c_stride input =
    let args = String.concat "," (List.init 4096 string_of_int) in
    let sum n = (n + 1) * ((2 * first) + (n * stride n)) / 2 in
    let expected =
      String.concat "" (List.init 4096 (fun n -> Printf.sprintf "%d\n" (sum n)))
    in
    check_series_batches input
      (fun check ->
        check 0 args expected;
        check 0 "4096,0,4096"
          (Printf.sprintf "%d\n%d\n%d\n" (sum 4096) first (sum 4096));
        check 1 ("1," ^ string_of_int max_int) "";
        check 3 "4096,4097" "")
      (Printf.sprintf
         {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  int64_t base = 0, offsets = 0, expected = 0;
  for (int64_t n = 0; n <= 4096; ++n) {
    base += %d;
    offsets += n;
    expected = base + offsets * (%s);
    if (agx_entry_nat(n) != expected) return 1;
  }
  return agx_entry_nat(4097) != -2 || agx_entry_nat(4096) != expected ||
         agx_entry_nat(INT64_MAX / 2) != -1;
}
|}
         first c_stride)
  in
  let check_series ~first ~stride step =
    let input =
      Printf.sprintf
        {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc k) = N._+_ a (sum (%s) k)

main : N.Nat → N.Nat
main n = sum %d n
|}
        step first
    in
    check_progression ~first ~stride:(Fun.const stride)
      ~c_stride:(string_of_int stride) input
  in
  it "should restore a changing parameter after each recursive call" (fun () ->
      check_series ~first:3 ~stride:1 "N.suc a");
  it "should restore a stride of three in JIT and both AOT outputs" (fun () ->
      check_series ~first:2 ~stride:3 "N._+_ a 3");
  let runtime_series step delta =
    Printf.sprintf
      {|module sample where
import Agda.Builtin.Nat as N

series : N.Nat → N.Nat → N.Nat → N.Nat
series a d N.zero = a
series a d (N.suc k) = N._+_ a (series (%s) d k)

main : N.Nat → N.Nat
main n = series 2 %s n
|}
      step delta
  in
  it "should restore a runtime stride added on the right" (fun () ->
      check_progression ~first:2 ~stride:Fun.id ~c_stride:"n"
        (runtime_series "N._+_ a d" "n"));
  it "should restore a runtime stride added on the left, including zero"
    (fun () ->
      check_progression ~first:2
        ~stride:(fun n -> max 0 (n - 3))
        ~c_stride:"n > 3 ? n - 3 : 0"
        (runtime_series "N._+_ d a" "(N._-_ n 3)"));
  let descending_series step depth =
    Printf.sprintf
      {|module sample where
import Agda.Builtin.Nat as N

series : N.Nat → N.Nat → N.Nat → N.Nat
series a d N.zero = a
series a d (N.suc k) = %s (series (N._-_ a d) d k)

main : N.Nat → N.Nat
main n = series 17 n %s
|}
      step depth
  in
  it "should recover each term before the parameter saturates at zero"
    (fun () ->
      let input = descending_series "N._+_ a" "n" in
      let expected n =
        let last = if n = 0 then 0 else min n (17 / n) in
        Printf.sprintf "%d\n" ((last + 1) * (34 - (n * last)) / 2)
      in
      check_series_batches input
        (fun check ->
          check 0
            (String.concat "," (List.init 4096 string_of_int))
            (String.concat "" (List.init 4096 expected));
          check 0 "4096,2,4096" "17\n45\n17\n";
          check 3 "0,4097" "";
          check 3 ("0," ^ string_of_int max_int) "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 4096; ++n) {
    int64_t a = 17, sum = 0;
    for (int64_t i = 0; i <= n; ++i) {
      sum += a;
      a = a > n ? a - n : 0;
    }
    if (agx_entry_nat(n) != sum) return 1;
  }
  return agx_entry_nat(4097) != -2 || agx_entry_nat(INT64_MAX / 2) != -2 ||
         agx_entry_nat(4096) != 17;
}
|});
  it "should saturate even when the total decrement exceeds 64 bits" (fun () ->
      let input = descending_series "N.suc" "16" in
      (* The products at edge and edge + 1 have low words 0 and 16. *)
      let edge = 1 lsl 60 in
      let values = [ 0; 1; 2; edge - 1; edge; edge + 1; max_int ] in
      check_series_batches input
        (fun check ->
          check 0
            (String.concat "," (List.map string_of_int values))
            "33\n17\n16\n16\n16\n16\n16\n")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  const int64_t edge = INT64_C(1) << 60;
  return agx_entry_nat(0) != 33 || agx_entry_nat(1) != 17 ||
         agx_entry_nat(edge - 1) != 16 || agx_entry_nat(edge) != 16 ||
         agx_entry_nat(edge + 1) != 16 || agx_entry_nat(INT64_MAX / 2) != 16;
}
|});
  let two_seeds zero argument =
    Printf.sprintf
      {|module sample where
import Agda.Builtin.Nat as N

f : N.Nat → N.Nat
f N.zero = %s
f (N.suc N.zero) = 7
f (N.suc (N.suc k)) = N._+_ k (f %s)

main : N.Nat → N.Nat
main n = f n
|}
      zero argument
  in
  it "should charge one step per pair and select the seed by parity" (fun () ->
      let input = two_seeds "3" "k" in
      let term n =
        let m = n / 2 in
        if n mod 2 = 0 then 3 + (m * (m - 1)) else 7 + (m * m)
      in
      check_series_batches input
        (fun check ->
          check_terms check 0 4096 term;
          check_terms check 4096 4096 term;
          check_terms check 8192 2 term;
          check 3 "8193,8194" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  int64_t terms[2] = {3, 7};
  for (int64_t n = 0; n <= 8193; ++n) {
    if (n >= 2) terms[n % 2] += n - 2;
    if (agx_entry_nat(n) != terms[n % 2]) return 1;
  }
  return agx_entry_nat(8194) != -2 || agx_entry_nat(8195) != -2 ||
         agx_entry_nat(8193) != terms[1];
}
|});
  it "should skip the overflowing zero seed for every positive index" (fun () ->
      let input = two_seeds "N.suc 4611686018427387903" "(N.suc k)" in
      let term n = 7 + ((n - 1) * (n - 2) / 2) in
      check_series_batches input
        (fun check ->
          check_terms check 1 4096 term;
          check_terms check 4097 1 term;
          check 1 "1,0" "";
          check 3 "4097,4098" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  if (agx_entry_nat(0) != -1) return 1;
  int64_t term = 7;
  for (int64_t n = 1; n <= 4097; ++n) {
    if (n >= 2) term += n - 2;
    if (agx_entry_nat(n) != term) return 1;
  }
  return agx_entry_nat(4098) != -2 || agx_entry_nat(4097) != term;
}
|});
  it "should divide by literals and check only the selected sum" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main n = N._+_ (N.mod-helper 0 9 n 9) (N.div-helper 4611686018427387800 9 n 9)
|}
      in
      let k = 4611686018427387800 in
      check_series_batches input
        (fun check ->
          check 0 "0,9,10,1000"
            (Printf.sprintf "%d\n%d\n%d\n%d\n" k (k + 9) (k + 1) (k + 100));
          check 1 "1000,999" "";
          check 1 (string_of_int max_int) "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  const int64_t k = INT64_C(4611686018427387800), limit = INT64_MAX / 2;
  for (int64_t n = 0; n <= 100000; ++n) {
    int64_t sum = n / 10 + n % 10;
    int64_t expected = sum > limit - k ? -1 : k + sum;
    if (agx_entry_nat(n) != expected) return 1;
  }
  return agx_entry_nat(limit) != -1 || agx_entry_nat(limit + 1) != -1;
}
|});
  it "should divide by a runtime divisor without a trap site" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main n = N._+_ (N._*_ (N.div-helper 0 n 1000000 n) 1000000) (N.mod-helper 0 n 1000000 n)
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,6,999999,4611686018427387903"
            "1000000000000\n500000000000\n142857000001\n1000000\n1000000\n")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 100000; ++n) {
    int64_t d = n + 1, expected = 1000000 / d * 1000000 + 1000000 % d;
    if (agx_entry_nat(n) != expected) return 1;
  }
  return agx_entry_nat(INT64_MAX / 2) != 1000000 ||
         agx_entry_nat(INT64_MAX / 2 + 1) != -1;
}
|});
  it "should call division wrappers with an irrelevant instance" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

data ⊥ : Set where
record ⊤ : Set where
  constructor tt
data Bool : Set where
  false true : Bool
T : Bool → Set
T true = ⊤
T false = ⊥
positive : N.Nat → Bool
positive N.zero = false
positive (N.suc _) = true
record NonZero (n : N.Nat) : Set where
  field nonZero : T (positive n)
instance
  nonZero : {n : N.Nat} → NonZero (N.suc n)
  nonZero = record { nonZero = tt }
_/_ : (dividend divisor : N.Nat) → .{{_ : NonZero divisor}} → N.Nat
m / N.suc n = N.div-helper 0 n m n

main : N.Nat → N.Nat
main n = 1000000 / N.suc n
|}
      in
      check_series_batches input
        (fun check -> check 0 "0,1,9,999999" "1000000\n500000\n100000\n1\n")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 100000; ++n)
    if (agx_entry_nat(n) != 1000000 / (n + 1)) return 1;
  /* The successor of the largest natural is out of range. */
  return agx_entry_nat(INT64_MAX / 2 - 1) != 0 ||
         agx_entry_nat(INT64_MAX / 2) != -1;
}
|});
  it "should recurse through irrelevant arguments" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

record ⊤ : Set where
  constructor tt

sum : .⊤ → N.Nat → N.Nat → N.Nat
sum _ a N.zero = a
sum p a (N.suc n) = sum tt (N._+_ a (N.suc n)) n

main : N.Nat → N.Nat
main n = sum tt 0 n
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,10,4096" "0\n1\n55\n8390656\n";
          check 3 "4097" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 4096; ++n)
    if (agx_entry_nat(n) != n * (n + 1) / 2) return 1;
  return agx_entry_nat(4097) != -2;
}
|})
