let require, equal_string = Test.(require, equal_string)

let run_with_exit, containing, write, without_path =
  Agx_process_test.(run_with_exit, containing, write, without_path)

let check_object bytes driver_source =
  Exec.with_directory (fun directory ->
      let driver = Filename.concat directory "driver.c" in
      let artifact = Filename.concat directory "main.o" in
      let linked = Filename.concat directory "linked" in
      write artifact bytes;
      write driver driver_source;
      let link = Exec.run [ "cc"; driver; artifact; "-o"; linked ] in
      require (link.status = Exec.Exited 0) link.stderr;
      let result = Exec.run [ linked ] in
      require
        (result.status = Exec.Exited 0)
        ("unexpected result from the linked object: " ^ result.stderr))

let check_series_batches input batches =
  Exec.with_directory (fun directory ->
      let program = Filename.concat directory "sum" in
      ignore (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
      let check code args expected =
        let jit = run_with_exit ~input code [ "run"; "--nat"; args; "-" ] in
        let aot = Exec.run [ program; args ] in
        require (aot.status = Exec.Exited code) aot.stderr;
        equal_string ~expected jit.stdout;
        equal_string ~expected aot.stdout;
        if code = 1 then (
          containing jit.stderr "natural intermediate exceeds";
          containing aot.stderr "natural intermediate exceeds");
        if code = 3 then (
          containing jit.stderr "recursion budget exhausted";
          containing aot.stderr "recursion budget exhausted")
      in
      batches check);
  let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
  check_object obj.stdout

let check_terms check first count term =
  let indices = List.init count (fun i -> first + i) in
  check 0
    (String.concat "," (List.map string_of_int indices))
    (String.concat ""
       (List.map (fun n -> Printf.sprintf "%d\n" (term n)) indices))

let register it =
  it "should preserve loop results and failures through scalar continuations"
    (fun () ->
      let check ?(exhausted = 4097) body successes overflow =
        let input =
          {|module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc n) = sum (N._+_ a (N.suc n)) n

finish : N.Nat → N.Nat
finish x = N._+_ 4611686018427387900 x

series : N.Nat → N.Nat
series x = N._+_ x (sum 0 x)

fromSeven : N.Nat → N.Nat
fromSeven N.zero = 7
fromSeven (N.suc n) = N.suc (fromSeven n)

choose : N.Nat → N.Nat → N.Nat
choose n N.zero = sum 0 n
choose n (N.suc k) = finish (sum 0 (N._-_ 3 k))

seeded : N.Nat → N.Nat → N.Nat
seeded a N.zero = sum 0 a
seeded a (N.suc k) = N.suc (seeded a k)

pick : N.Nat → N.Nat → N.Nat
pick n N.zero = seeded 2 n
pick n (N.suc k) = seeded (N.suc k) 0

main : N.Nat → N.Nat
main n = |}
          ^ body ^ "\n"
        in
        Exec.with_directory (fun directory ->
            let program = Filename.concat directory "continuation" in
            ignore
              (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
            let batch code args expected =
              let jit =
                run_with_exit ~input code [ "run"; "--nat"; args; "-" ]
              in
              let aot = Exec.run [ program; args ] in
              require (aot.status = Exec.Exited code) aot.stderr;
              equal_string ~expected jit.stdout;
              equal_string ~expected aot.stdout
            in
            batch 0
              (String.concat ","
                 (List.map (fun (n, _) -> string_of_int n) successes))
              (String.concat ""
                 (List.map (fun (_, x) -> Printf.sprintf "%d\n" x) successes));
            batch 1 ("0," ^ string_of_int overflow) "";
            batch 3 ("0," ^ string_of_int exhausted) "");
        let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
        let checks =
          List.map
            (fun (n, x) ->
              Printf.sprintf "  if (agx_entry_nat(%d) != %d) return 1;\n" n x)
            ((exhausted, -2) :: (overflow, -1) :: successes)
        in
        check_object obj.stdout
          ("#include <stdint.h>\n\
            extern int64_t agx_entry_nat(int64_t);\n\
            int main(void) {\n" ^ String.concat "" checks ^ "  return 0;\n}\n")
      in
      check "N._+_ n (sum 0 n)"
        [ (0, 0); (1, 2); (4096, 8394752); (10, 65) ]
        max_int;
      (* Each input gets one budget shared by both calls. *)
      check ~exhausted:2049 "N._+_ (sum 0 n) (fromSeven n)"
        [ (0, 7); (2048, 2100231); (10, 72) ]
        max_int;
      (* With no fuel left the second base clause must still run. *)
      check "N._+_ (sum 0 n) (fromSeven (N._-_ 4096 n))"
        [ (0, 4103); (4096, 8390663) ]
        max_int;
      (* Only the selected sum can spend fuel or report overflow. *)
      check "choose n (N._-_ n 4097)"
        [ (0, 0); (4096, 8390656); (4099, max_int); (max_int, max_int - 3) ]
        4098;
      (* The selected seed spends two steps at 4094 and all 4096 at 8191. *)
      check ~exhausted:4095 "pick n (N._-_ n 4095)"
        [ (0, 3); (5, 8); (4094, 4097); (4096, 1); (4105, 55); (8191, 8390656) ]
        max_int;
      check "N.suc (series n)" [ (0, 1); (10, 66); (4096, 8394753) ] max_int;
      check "finish (sum 0 n)" [ (0, max_int - 3); (2, max_int) ] 3;
      check "N._*_ (sum 0 n) 0" [ (0, 0); (4096, 0) ] max_int);
  it "should discard overflow in an unselected nested natural case" (fun () ->
      let input =
        {|{-# OPTIONS --safe --without-K #-}
module nested where

import Agda.Builtin.Nat as N

branch : N.Nat → N.Nat → N.Nat
branch n N.zero = N._*_ n n
branch n (N.suc N.zero) = N.suc n
branch n (N.suc (N.suc k)) = N._-_ k 1

main : N.Nat → N.Nat
main n = branch n (N._-_ n 1000)
|}
      in
      let values = "0,1000,1001,1002,1003,1004,4611686018427387903" in
      let expected = "0\n1000000\n1002\n0\n0\n1\n4611686018427386900\n" in
      let jit = run_with_exit ~input 0 [ "run"; "--nat"; values; "-" ] in
      equal_string ~expected jit.stdout;
      Exec.with_directory (fun directory ->
          let program = Filename.concat directory "nested" in
          ignore
            (run_with_exit ~input 0 [ "build"; "--nat"; "-o"; program; "-" ]);
          let result = Exec.run [ program; values ] in
          require (result.status = Exec.Exited 0) result.stderr;
          equal_string ~expected result.stdout);
      let obj = run_with_exit ~input 0 [ "build"; "object"; "--nat"; "-" ] in
      check_object obj.stdout
        {|#include <stdint.h>
#include <assert.h>
extern int64_t agx_entry_nat(int64_t);

static int64_t expected(int64_t n) {
  if (n <= 1000) return n * n;
  if (n == 1001) return 1002;
  if (n == 1002) return 0;
  return n - 1003;
}

int main(void) {
  const int64_t limit = INT64_MAX / 2;
  assert(agx_entry_nat(INT64_MIN) == -1);
  assert(agx_entry_nat(-1) == -1);
  assert(agx_entry_nat(limit + 1) == -1);
  assert(agx_entry_nat(INT64_MAX) == -1);
  for (int64_t n = 0; n < 1000000; ++n) {
    assert(agx_entry_nat(n) == expected(n));
    assert(agx_entry_nat(limit - n) == expected(limit - n));
  }
  return 0;
}
|});
  it "should export a checked unary object with an independent ABI" (fun () ->
      let input =
        {|module test where
import Agda.Builtin.Nat as N
main : N.Nat → N.Nat
main N.zero = 42
main (N.suc n) = N._+_ n 2
|}
      in
      let build input code =
        run_with_exit ~environment:without_path ~input code
          [ "build"; "object"; "--nat"; "-" ]
      in
      let obj = build input 0 in
      equal_string ~expected:""
        (build "import Agda.Builtin.Nat as N\nmain : N.Nat\nmain = 2\n" 1)
          .stdout;
      check_object obj.stdout
        {|#include <stdint.h>
extern int64_t agx_entry_nat(int64_t);
int main(void) {
  int64_t limit = INT64_MAX / 2;
  return agx_entry_nat(0) != 42 || agx_entry_nat(1) != 2 ||
         agx_entry_nat(limit - 1) != limit || agx_entry_nat(limit) != -1 ||
         agx_entry_nat(-1) != -1 || agx_entry_nat(limit + 1) != -1;
}
|});
  it "should emit a checked host object with a callable entry" (fun () ->
      let input = "open import Agda.Builtin.Nat\nmain : Nat\nmain = 6 * 7\n" in
      let object_ =
        run_with_exit ~environment:without_path ~input 0
          [ "build"; "object"; "-" ]
      in
      equal_string ~expected:"" object_.stderr;
      check_object object_.stdout
        {|#include <stdint.h>
extern int64_t agx_entry(void);
int main(void) { return agx_entry() == 42 ? 0 : 1; }
|});
  it "should withhold object bytes on checking and resource failures" (fun () ->
      let build input code arguments =
        let result =
          run_with_exit ~input code ([ "build"; "object" ] @ arguments)
        in
        equal_string ~expected:"" result.stdout;
        result.stderr
      in
      containing
        (build "open import Agda.Builtin.Nat\nmain : Nat\nmain = ?\n" 1 [ "-" ])
        "unsolved goal";
      containing
        (build "main : Set₁\nmain = Set\n" 1 [ "-" ])
        "cannot lower main";
      containing
        (build "open import Agda.Builtin.Nat\nmain : Nat\nmain = 42\n" 3
           [ "--max-steps"; "0"; "-" ])
        "resource";
      ignore (run_with_exit 2 [ "build"; "object"; "-"; "-" ]));
  it "should dump the verified unary entry within the CLIF byte budget"
    (fun () ->
      let input =
        {|module test where
import Agda.Builtin.Nat as N
main : N.Nat → N.Nat
main N.zero = 7
main (N.suc n) = N._*_ n n
|}
      in
      let dump code args =
        run_with_exit ~input code ([ "dump"; "clif"; "--nat" ] @ args @ [ "-" ])
      in
      let text = (dump 0 []).stdout in
      containing text "(i64) -> i64";
      containing text "umulhi";
      let limit n = [ "--max-dump-bytes"; string_of_int n ] in
      let length = String.length text in
      equal_string ~expected:text (dump 0 (limit length)).stdout;
      let over = dump 3 (limit (length - 1)) in
      equal_string ~expected:"" over.stdout;
      containing over.stderr "CLIF dump byte budget exhausted";
      List.iter
        (fun stage ->
          ignore (run_with_exit ~input 2 [ "dump"; stage; "--nat"; "-" ]))
        [ "hir"; "lossless" ]);
  it "should publish CLIF only within the exact output limit" (fun () ->
      let input = "open import Agda.Builtin.Nat\nmain : Nat\nmain = 42\n" in
      let complete = (run_with_exit ~input 0 [ "dump"; "clif"; "-" ]).stdout in
      let bound bytes =
        [ "dump"; "clif"; "--max-dump-bytes"; string_of_int bytes; "-" ]
      in
      let bytes = String.length complete in
      let exact = run_with_exit ~input 0 (bound bytes) in
      equal_string ~expected:complete exact.stdout;
      let over = run_with_exit ~input 3 (bound (bytes - 1)) in
      equal_string ~expected:"" over.stdout;
      containing over.stderr "CLIF dump byte budget exhausted");
  it "should share the exact native visit limit across result types" (fun () ->
      List.iter
        (fun (kind, literal) ->
          let aliases = Buffer.create 8_192 in
          Printf.bprintf aliases
            "open import Agda.Builtin.%s\na0 : %s\na0 = %s\n" kind kind literal;
          for index = 1 to 255 do
            Printf.bprintf aliases "a%d : %s\na%d = a%d\n" index kind index
              (index - 1)
          done;
          let input index =
            Buffer.contents aliases
            ^ Printf.sprintf "main : %s\nmain = a%d\n" kind index
          in
          let exact = run_with_exit ~input:(input 254) 0 [ "run"; "-" ] in
          equal_string ~expected:(literal ^ "\n") exact.stdout;
          List.iter
            (fun command ->
              let limited =
                run_with_exit ~input:(input 255) 3 (command @ [ "-" ])
              in
              equal_string ~expected:"" limited.stdout;
              containing limited.stderr "native lowering visit budget exhausted")
            [ [ "dump"; "clif" ]; [ "run" ] ])
        [ ("Bool", "false"); ("Nat", "0") ])
