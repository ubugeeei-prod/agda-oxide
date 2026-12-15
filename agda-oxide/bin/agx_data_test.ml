let require, equal_string = Test.(require, equal_string)
let run_with_exit, containing = Agx_process_test.(run_with_exit, containing)

let check_series_batches, check_terms, check_object =
  Agx_abi_test.(check_series_batches, check_terms, check_object)

let register it =
  it "should select with Booleans inside a natural function" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N
open import Agda.Builtin.Bool using (Bool; true; false)

pick : Bool → N.Nat → N.Nat → N.Nat
pick true a b = a
pick false a b = b

main : N.Nat → N.Nat
main n = pick (N._<_ n 10) (N._*_ n n) (pick (N._==_ n 77) 0 (N._+_ n 1))
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,3,9,10,77,2147483647" "0\n9\n81\n11\n0\n2147483648\n";
          (* Both arguments of pick are computed, so n * n overflows. *)
          check 1 "2147483648" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 100000; ++n)
    if (agx_entry_nat(n) != (n < 10 ? n * n : n == 77 ? 0 : n + 1)) return 1;
  return agx_entry_nat(INT64_C(2147483648)) != -1;
}
|});
  it "should print and link a Nat → Bool entry" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N
open import Agda.Builtin.Bool using (Bool; true; false)

even : N.Nat → Bool
even N.zero = true
even (N.suc N.zero) = false
even (N.suc (N.suc n)) = even n

main : N.Nat → Bool
main n = even n
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,10,8191,8192" "true\nfalse\ntrue\nfalse\ntrue\n";
          check 3 "8194" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 8193; ++n)
    if (agx_entry_nat(n) != (n % 2 == 0)) return 1;
  return agx_entry_nat(8194) != -2 || agx_entry_nat(INT64_MAX / 2 + 1) != -1;
}
|});
  it "should lower small records in JIT and AOT" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

record Pair : Set where
  constructor _,_
  field
    fst : N.Nat
    snd : N.Nat
open Pair public

divmod : N.Nat → Pair
divmod n = N.div-helper 0 9 n 9 , N.mod-helper 0 9 n 9

swap : Pair → Pair
swap (a , b) = b , a

order : N.Nat → Pair
order N.zero = 0 , 0
order (N.suc k) = swap (divmod (N.suc k))

main : N.Nat → N.Nat
main n = N._+_ (fst (order n)) (N._*_ (snd (order n)) 1000)
|}
      in
      check_series_batches input
        (fun check -> check 0 "0,7,42,12345" "0\n7\n4002\n1234005\n")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 1; n <= 100000; ++n)
    if (agx_entry_nat(n) != n % 10 + n / 10 * 1000) return 1;
  return agx_entry_nat(0) != 0;
}
|});
  it "should carry a record accumulator through a tail loop" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

record Pair : Set where
  constructor _,_
  field
    fst : N.Nat
    snd : N.Nat

fib : Pair → N.Nat → N.Nat
fib (a , b) N.zero = a
fib (a , b) (N.suc n) = fib (b , N._+_ a b) n

main : N.Nat → N.Nat
main n = fib (0 , 1) n
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,10,89" "0\n1\n55\n1779979416004714189\n";
          check 1 "90" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  int64_t a = 0, b = 1;
  for (int64_t n = 0; n <= 89; ++n) {
    if (agx_entry_nat(n) != a) return 1;
    int64_t c = a + b;
    a = b;
    b = c;
  }
  return agx_entry_nat(90) != -1;
}
|});
  it "should return a record from a tail loop" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

record Pair : Set where
  constructor _,_
  field
    fst : N.Nat
    snd : N.Nat
open Pair public

walk : Pair → N.Nat → Pair
walk (a , b) N.zero = b , a
walk (a , b) (N.suc n) = walk (N.suc a , b) n

main : N.Nat → N.Nat
main n = N._+_ (fst (walk (0 , 7) n)) (N._*_ (snd (walk (0 , 7) n)) 1000)
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,10,2048" "7\n1007\n10007\n2048007\n";
          check 3 "2049" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 2048; ++n)
    if (agx_entry_nat(n) != 7 + n * 1000) return 1;
  return agx_entry_nat(2049) != -2;
}
|});
  it "should update both fields of a record returned by primitive recursion"
    (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

record Pair : Set where
  constructor pair
  field
    fst : N.Nat
    snd : N.Nat

next : Pair → Pair
next p = pair (Pair.snd p) (N.suc (Pair.fst p))

fold : N.Nat → Pair
fold N.zero = pair 0 1
fold (N.suc k) = next (fold k)

encode : Pair → N.Nat
encode p = N._+_ (N._*_ 4096 (Pair.fst p)) (Pair.snd p)

main : N.Nat → N.Nat
main n = encode (fold n)
|}
      in
      let expected n = ((n + 1) / 2 * 4096) + (n / 2) + 1 in
      check_series_batches input
        (fun check ->
          check_terms check 0 4096 expected;
          check 0 "4096,0,4095" "8390657\n1\n8390656\n";
          check 3 "4096,4097" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  int64_t a = 0, b = 1;
  for (int64_t n = 0; n <= 4096; ++n) {
    if (agx_entry_nat(n) != 4096 * a + b) return 1;
    int64_t next = a + 1;
    a = b;
    b = next;
  }
  return agx_entry_nat(4097) != -2 || agx_entry_nat(1) != 4097;
}
|});
  it "should lower Σ and products with substituted parameters" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

divmod : N.Nat → N.Nat × N.Nat
divmod n = N.div-helper 0 9 n 9 , N.mod-helper 0 9 n 9

main : N.Nat → N.Nat
main n = N._+_ (fst (divmod n)) (N._*_ (snd (divmod n)) 1000)
|}
      in
      check_series_batches input
        (fun check -> check 0 "0,7,42,12345" "0\n7000\n2004\n6234\n")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 100000; ++n)
    if (agx_entry_nat(n) != n / 10 + n % 10 * 1000) return 1;
  return 0;
}
|});
  it "should split on Booleans inside primitive recursion" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N
open import Agda.Builtin.Bool using (Bool; true; false)

f : Bool → N.Nat → N.Nat
f b N.zero = 0
f true (N.suc k) = N._+_ (N.suc k) (f true k)
f false (N.suc k) = N._*_ 2 (f false k)

g : Bool → N.Nat → N.Nat
g true N.zero = 7
g false N.zero = 9
g true (N.suc k) = N.suc (g true k)
g false (N.suc k) = N._+_ 3 (g false k)

main : N.Nat → N.Nat
main n = N._+_ (N._+_ (f true n) (f false n)) (N._*_ (g false n) 1000000)
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,10,1365" "9000000\n12000001\n39000055\n4104932295\n";
          check 3 "1366" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 1365; ++n)
    if (agx_entry_nat(n) != n * (n + 1) / 2 + (9 + 3 * n) * 1000000) return 1;
  return agx_entry_nat(1366) != -2;
}
|});
  it "should lower an enumeration in JIT and AOT" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

data Light : Set where
  red amber green : Light

next : Light → Light
next red = green
next green = amber
next amber = red

duration : Light → N.Nat
duration red = 30
duration amber = 5
duration green = 25

cycle : Light → N.Nat → N.Nat → N.Nat
cycle l acc N.zero = N._+_ acc (duration l)
cycle l acc (N.suc n) = cycle (next l) (N._+_ acc (duration l)) n

main : N.Nat → N.Nat
main n = cycle red 0 n
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,2,3,10" "30\n55\n60\n90\n235\n";
          check 3 "4097" "")
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  const int64_t d[3] = {30, 25, 5};
  int64_t total = 0;
  for (int64_t n = 0; n <= 4096; ++n) {
    if (agx_entry_nat(n) != total + d[n % 3]) return 1;
    total += d[n % 3];
  }
  return agx_entry_nat(4097) != -2;
}
|});
  it "should allocate lists in an arena in JIT and AOT" (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N
open import Agda.Builtin.List using (List; []; _∷_)

build : N.Nat → List N.Nat → List N.Nat
build N.zero acc = acc
build (N.suc k) acc = build k (k ∷ acc)

total : N.Nat → List N.Nat → N.Nat
total acc [] = acc
total acc (x ∷ xs) = total (N._+_ acc x) xs

main : N.Nat → N.Nat
main n = total 0 (build n [])
|}
      in
      check_series_batches input
        (fun check ->
          check 0 "0,1,5,100,2048" "0\n0\n10\n4950\n2096128\n";
          check 3 "2049" "")
        {|#include <stdint.h>
extern int64_t agx_entry_data(int64_t, uint8_t *);
static uint64_t arena[131072];
int main(void) {
  for (int64_t n = 0; n <= 2048; ++n)
    if (agx_entry_data(n, (uint8_t *)arena) != n * (n - 1) / 2) return 1;
  return agx_entry_data(2049, (uint8_t *)arena) != -2;
}
|};
      (* A small arena runs out with the resource status, in both. *)
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "small" in
          ignore
            (run_with_exit ~input 0
               [ "build"; "--nat"; "--arena-bytes"; "1024"; "-o"; program; "-" ]);
          let jit =
            run_with_exit ~input 3
              [ "run"; "--arena-bytes"; "1024"; "--nat"; "30,100"; "-" ]
          in
          containing jit.stderr "natural arena exhausted";
          let aot = Exec.run [ program; "30,100" ] in
          require (aot.status = Exec.Exited 3) aot.stderr;
          containing aot.stderr "natural arena exhausted";
          equal_string ~expected:"" aot.stdout;
          let fits = Exec.run [ program; "0,30" ] in
          equal_string ~expected:"0\n435\n" fits.stdout));
  it "should share fuel between a recurrence and each sum in its step"
    (fun () ->
      let input =
        {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat
sum N.zero = 0
sum (N.suc k) = N._+_ (N.suc k) (sum k)

main : N.Nat → N.Nat
main N.zero = 0
main (N.suc n) = N._+_ (sum n) (N.suc (main n))
|}
      in
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "nested" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let check code args expected =
            let jit = run_with_exit ~input code [ "run"; "--nat"; args; "-" ] in
            let aot = Exec.run [ program; args ] in
            require (aot.status = Exec.Exited code) aot.stderr;
            equal_string ~expected jit.stdout;
            equal_string ~expected aot.stdout;
            if code = 3 then (
              containing jit.stderr "recursion budget exhausted";
              containing aot.stderr "recursion budget exhausted")
          in
          (* The two loops need n(n+1)/2 steps, 4095 at 90 and 4186 at 91. *)
          check 0 "0,1,10,90,2,90" "0\n1\n175\n121575\n3\n121575\n";
          check 3 "90,91" "");
      let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
      check_object obj.stdout
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  for (int64_t n = 0; n <= 90; ++n)
    if (agx_entry_nat(n) != n + (n - 1) * n * (n + 1) / 6) return 1;
  return agx_entry_nat(91) != -2 || agx_entry_nat(90) != 121575;
}
|})
