module Entry = Lower_entry
module RuntimeJit = Runtime_jit
module ObjectRunner = Object_runner_test
module ScalarPrograms = Scalar_programs_test

let describe, assert_eq, require, fail =
  Test.(describe, assert_eq, require, fail)

let () =
  describe "lower" @@ fun it ->
  let checked =
    lazy
      (match
         Check.run ~path:"programs.agda"
           (Source.of_string
              {|module programs where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

boolean : Bool
boolean = false

natural : Nat
natural = 6 * 7

kind : Set₁
kind = Set
|})
       with
      | Ok checked -> checked
      | Error error -> fail error.message)
  in
  let lower name =
    let checked = Lazy.force checked in
    let qualified = "programs." ^ name in
    let rec find id =
      if id = Check.Hir.global_count checked then fail ("missing " ^ qualified)
      else if String.equal (Check.Hir.global_name checked id) qualified then id
      else find (id + 1)
    in
    Lower.lower checked ~entry:(find Check.Hir.first_definition)
  in
  it "should dump both admitted scalar programs" (fun () ->
      List.iter
        (fun name ->
          let program = Result.get_ok (lower name) in
          let dump = Result.get_ok (Lower.dump program) in
          require
            (String.starts_with ~prefix:"function u0:0() -> i64 " dump)
            "missing the zero-argument CLIF function")
        [ "boolean"; "natural" ]);
  it "should publish an object only within its byte budget" (fun () ->
      List.iter
        (fun name ->
          let program = Result.get_ok (lower name) in
          let bytes =
            Result.get_ok (Lower.object_code ~max_bytes:65536 program)
          in
          let length = String.length bytes in
          require (length > 0) "expected a native object";
          assert_eq ~expected:(Ok bytes)
            (Lower.object_code ~max_bytes:length program);
          match Lower.object_code ~max_bytes:(length - 1) program with
          | Error (Lower.Limit _) -> ()
          | _ -> fail "expected a native object byte limit")
        [ "boolean"; "natural" ]);
  it "should refuse a checked result type outside the native subset" (fun () ->
      match lower "kind" with
      | Error (Lower.Unsupported_entry _) -> ()
      | _ -> fail "expected an unsupported result type");
  it "should retain a common descent measure across mixed recursive steps"
    (fun () ->
      let check main expected =
        let source =
          {|module chain where
import Agda.Builtin.Nat as N

flip : N.Nat → N.Nat → N.Nat
flip acc N.zero = acc
flip N.zero (N.suc n) = flip 1 n
flip (N.suc acc) (N.suc n) = flip acc n

rows : N.Nat → N.Nat → N.Nat
rows N.zero N.zero = 7
rows (N.suc m) N.zero = rows m 1
rows m (N.suc n) = rows m n

outer : N.Nat → N.Nat → N.Nat
outer acc N.zero = acc
outer acc (N.suc n) = outer (N._+_ acc (rows 1 1)) n

main : N.Nat
main = |}
          ^ main ^ "\n"
        in
        let checked =
          match Check.run ~path:"chain.agda" (Source.of_string source) with
          | Ok value -> value
          | Error diagnostic -> fail diagnostic.message
        in
        let entry = Check.Hir.global_count checked - 1 in
        assert_eq ~expected:(Ok (RuntimeJit.Nat expected))
          (RuntimeJit.run checked ~entry);
        let program = Result.get_ok (Lower.lower checked ~entry) in
        let bytes =
          Result.get_ok (Lower.object_code ~max_bytes:65536 program)
        in
        assert_eq ~expected:(Int64.of_int expected) (ObjectRunner.run bytes)
      in
      (* The first operand alternately grows and shrinks. *)
      check "flip 0 5" 1;
      (* The tuple decreases lexicographically even when no individual
         parameter decreases on every edge. *)
      check "rows 2 1" 7;
      (* The nested helper has a different measure from its caller. *)
      check "outer 0 2" 14);
  it "should return the same failures before publishing either backend's output"
    (fun () ->
      let check source =
        match
          Check.run ~path:"probe.agda"
            (Source.of_string ("module probe where\n" ^ source))
        with
        | Ok checked -> checked
        | Error diagnostic -> fail diagnostic.message
      in
      let boolean = "open import Agda.Builtin.Bool\n" in
      let natural = "open import Agda.Builtin.Nat\n" in
      let alternates start =
        natural
        ^ {|{-# NON_TERMINATING #-}
swap : Nat → Nat → Nat
swap zero zero = zero
swap zero (suc n) = swap (suc n) zero
swap (suc n) m = swap m (suc n)
main : Nat
main = swap |}
        ^ start ^ "\n"
      in
      let accumulate start =
        natural
        ^ {|sum : Nat → Nat → Nat
sum a zero = a
sum a (suc n) = sum (a + suc n) n
main : Nat
main = sum |}
        ^ start ^ "\n"
      in
      List.iter
        (fun (source, expected) ->
          let checked = check source in
          let rec lookup id =
            if id < Check.Hir.first_definition then fail "missing probe.main"
            else if Check.Hir.global_name checked id = "probe.main" then id
            else lookup (id - 1)
          in
          let entry = lookup (Check.Hir.global_count checked - 1) in
          let outcome result = Result.map (fun _ -> ()) result in
          assert_eq ~expected:(Error expected)
            (outcome (Lower.lower checked ~entry));
          assert_eq ~expected:(Error expected)
            (outcome (RuntimeJit.run checked ~entry)))
        [
          ( alternates "0 1",
            Scalar.Unsupported_entry "recursive natural arguments must decrease"
          );
          ( alternates "1 0",
            Scalar.Unsupported_entry "recursive natural arguments must decrease"
          );
          (accumulate "0 1000000", Scalar.visit_limit);
          (accumulate (Printf.sprintf "%d 1" max_int), Scalar.out_of_range);
          ( natural ^ Printf.sprintf "main : Nat\nmain = (%d + 1) * 0\n" max_int,
            Scalar.out_of_range );
          ( natural
            ^ {|copy : Nat → Nat
copy zero = zero
copy (suc n) = suc (copy n)
main : Nat
main = copy 1000000
|},
            Scalar.visit_limit );
          ( natural
            ^ {|{-# NON_TERMINATING #-}
cycle : Nat → Nat
cycle n = cycle n
main : Nat
main = cycle 0
|},
            Scalar.Unsupported_entry "recursive natural arguments must decrease"
          );
          ( boolean
            ^ "postulate hidden : Bool\n\
               choose : Bool → Bool\n\
               choose true = true\n\
               choose false = hidden\n\
               main : Bool\n\
               main = choose true\n",
            Scalar.Unsupported_entry "unsupported Boolean expression" );
        ]);
  it "should execute every linked AOT case against the JIT and its Agda witness"
    (fun () ->
      let checked, naturals, booleans = ScalarPrograms.generate () in
      let check_batch kind cases =
        let program = Cranelift.create () in
        let entry = Cranelift.declare program ~parameters:0 in
        let body, _ = Cranelift.block entry ~parameters:0 in
        let check previous (case : ScalarPrograms.case) =
          let actual =
            match RuntimeJit.run checked ~entry:case.entry with
            | Ok (RuntimeJit.Nat n) when kind = Scalar.Nat_result -> n
            | Ok (RuntimeJit.Bool b) when kind = Scalar.Bool_result ->
                Bool.to_int b
            | _ ->
                Test.failf "JIT refused %s or returned the wrong type" case.name
          in
          if actual <> case.expected then
            Test.failf "JIT disagreed with witness %s" case.name;
          let target =
            Entry.lower_into program kind checked ~entry:case.entry
          in
          let result = Cranelift.call body target.entry [||] in
          let equal =
            Cranelift.compare body Cranelift.Equal result
              (Cranelift.iconst body actual)
          in
          Cranelift.binary body Cranelift.And previous equal
        in
        Cranelift.return body
          (List.fold_left check (Cranelift.iconst body 1) cases);
        let bytes = Cranelift.object_code program ~entry in
        if ObjectRunner.run bytes <> 1L then
          Test.failf "linked object disagreed in batch starting at %s"
            (List.hd cases).name
      in
      (* Each batch pays for a host link and a new executable. Leave room
         for the runner and helper functions within the builder limits. *)
      let batch_size = 1_024 in
      let rec batches kind = function
        | [] -> ()
        | cases ->
            check_batch kind (List.take batch_size cases);
            batches kind (List.drop batch_size cases)
      in
      batches Scalar.Nat_result naturals;
      batches Scalar.Bool_result booleans)
