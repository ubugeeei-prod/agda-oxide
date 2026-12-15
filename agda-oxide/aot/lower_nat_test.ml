module LowerNat = Lower_nat
module Entry = Lower_entry
module ObjectRunner = Object_runner_test

let describe, assert_eq, fail, require =
  Test.(describe, assert_eq, fail, require)

let () =
  describe "lower_nat" @@ fun it ->
  let run_object program =
    LowerNat.object_code program
    |> Result.map (fun bytes -> Int64.to_int (ObjectRunner.run bytes))
  in
  let check ?load ~path text =
    match Check.run ?load ~path (Source.of_string text) with
    | Ok checked -> checked
    | Error diagnostic ->
        Test.failf "%s:%d:%d: %s" path diagnostic.line diagnostic.column
          diagnostic.message
  in
  let entry checked target =
    let rec find id =
      if id = Check.Hir.global_count checked then fail ("missing " ^ target)
      else if String.equal (Check.Hir.global_name checked id) target then id
      else find (id + 1)
    in
    find Check.Hir.first_definition
  in
  let lower checked name = LowerNat.lower checked ~entry:(entry checked name) in
  let native checked name =
    match lower checked name with
    | Ok program -> program
    | Error (LowerNat.Unsupported reason | LowerNat.Backend_error reason) ->
        fail reason
    | Error _ -> fail "unexpected natural lowering limit"
  in
  let check_cases checked ~module_name cases =
    ObjectRunner.check_cases cases ~lower:(fun program name ->
        let entry = entry checked (module_name ^ "." ^ name) in
        (Entry.lower_into program Scalar.Nat_result checked ~entry).entry)
  in
  let model =
    lazy
      (In_channel.with_open_bin "lower_nat.agda" In_channel.input_all
      |> check ~path:"lower_nat.agda")
  in
  let boundary =
    lazy
      (Printf.sprintf
         {|module boundary where
open import Agda.Builtin.Nat

max-add : Nat
max-add = %d + 1

max-mul : Nat
max-mul = %d * 1

overflow-add : Nat
overflow-add = max-add + 1

overflow-mul : Nat
overflow-mul = %d * 2

overflow-suc : Nat
overflow-suc = suc max-mul

overflow-child : Nat
overflow-child = (max-mul + 1) * zero

ordinary-result : Nat
ordinary-result = 4 - max-add

discard : Nat → Nat
discard x = 0

increment : Nat → Nat
increment x = suc x

overflow-call : Nat
overflow-call = discard (increment max-mul)
|}
         (max_int - 1) max_int
         ((max_int / 2) + 1)
      |> check ~path:"boundary.agda")
  in
  it "should execute arithmetic agreed by the checked Agda witnesses" (fun () ->
      check_cases (Lazy.force model) ~module_name:"lower_nat"
        [
          ("successor-of-sum", 42);
          ("polynomial", 42);
          ("truncated", 0);
          ("from-zero", 2);
          ("zero-product", 0);
          ("affine", 42);
          ("accumulated", 45);
          ("both-orders", 9);
          ("saturated", 42);
          ("leading-accumulator", 45);
          ("tenth", 55);
        ]);
  it "should call private functions with machine parameters" (fun () ->
      let program = native (Lazy.force model) "lower_nat.affine" in
      let dump = Result.get_ok (LowerNat.dump program) in
      List.iter
        (fun opcode ->
          require (Test.contains dump opcode) ("missing " ^ opcode))
        [ " = call "; "(i64, i64, i64) -> i64"; " = imul "; " = isub " ]);
  it "should preserve addition, multiplication, and subtraction in CLIF"
    (fun () ->
      let checked = Lazy.force model in
      let program = native checked "lower_nat.polynomial" in
      match LowerNat.dump program with
      | Error _ -> fail "could not dump the verified arithmetic"
      | Ok clif ->
          List.iter
            (fun opcode ->
              require (Test.contains clif opcode) ("missing " ^ opcode))
            [ " = iadd "; " = imul "; " = isub "; "return v" ]);
  it "should accept the exact machine bound and truncate wide subtraction"
    (fun () ->
      check_cases (Lazy.force boundary) ~module_name:"boundary"
        [ ("max-add", max_int); ("max-mul", max_int); ("ordinary-result", 0) ]);
  it "should refuse each unrepresentable intermediate before execution"
    (fun () ->
      let checked = Lazy.force boundary in
      List.iter
        (fun name ->
          match lower checked ("boundary." ^ name) with
          | Error LowerNat.Out_of_range -> ()
          | _ -> fail ("expected representation refusal for " ^ name))
        [
          "overflow-add";
          "overflow-mul";
          "overflow-suc";
          "overflow-child";
          "overflow-call";
        ]);
  it "should link host objects for arithmetic, zero, and the exact bound"
    (fun () ->
      let model = Lazy.force model in
      let boundary = Lazy.force boundary in
      List.iter
        (fun (checked, name, expected) ->
          let program = native checked name in
          let bytes =
            match LowerNat.object_code program with
            | Ok bytes -> bytes
            | Error _ -> fail "object emission refused a lowered natural"
          in
          Exec.with_directory (fun directory ->
              let object_path = Filename.concat directory "value.o" in
              let source_path = Filename.concat directory "main.c" in
              let executable = Filename.concat directory "program" in
              Out_channel.with_open_bin object_path (fun channel ->
                  Out_channel.output_string channel bytes);
              Out_channel.with_open_text source_path (fun channel ->
                  Printf.fprintf channel
                    "#include <stdint.h>\n\
                     extern int64_t agx_entry(void);\n\
                     int main(void) { return agx_entry() == INT64_C(%d) ? 0 : \
                     1; }\n"
                    expected);
              let linked =
                Exec.run [ "cc"; source_path; object_path; "-o"; executable ]
              in
              require (linked.status = Exec.Exited 0) linked.stderr;
              let result = Exec.run [ executable ] in
              require (result.status = Exec.Exited 0) name))
        [
          (model, "lower_nat.polynomial", 42);
          (model, "lower_nat.truncated", 0);
          (model, "lower_nat.accumulated", 45);
          (boundary, "boundary.max-add", max_int);
        ]);
  it "should reject unsupported checked terms and unrelated types" (fun () ->
      let checked =
        check ~path:"rejected.agda"
          {|module rejected where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

postulate unknown : Nat

before : Nat
after : Nat
before = after
after = 0

wrapped : Nat → Nat → Nat
wrapped a b = a + b

postulated-call : Nat
postulated-call = wrapped 1 unknown

partial : Nat → Nat
partial zero = 1
partial (suc n) = unknown

unselected : Nat
unselected = partial zero

implicit : {x : Nat} → Nat
implicit {x} = x

implicit-call : Nat
implicit-call = implicit {3}

higher : (Nat → Nat) → Nat
higher f = f 0

higher-call : Nat
higher-call = higher suc

postulated-operand : Nat
postulated-operand = unknown + 1

bool : Bool
bool = true
|}
      in
      let refused id =
        match LowerNat.lower checked ~entry:id with
        | Error (LowerNat.Unsupported _) -> ()
        | _ -> fail "expected unsupported checked HIR"
      in
      refused (-1);
      refused (Check.Hir.global_count checked);
      List.iter
        (fun name -> refused (entry checked ("rejected." ^ name)))
        [
          "unknown";
          "before";
          "wrapped";
          "postulated-call";
          "unselected";
          "implicit-call";
          "higher-call";
          "postulated-operand";
          "bool";
        ]);
  it
    "should withhold code for rewrites, erased inputs and nondecreasing \
     recursion" (fun () ->
      let reject name source expected =
        let checked = check ~path:(name ^ ".agda") source in
        match lower checked (name ^ ".main") with
        | Error (LowerNat.Unsupported reason) ->
            Test.equal_string ~expected reason
        | _ -> fail ("expected refusal for " ^ name)
      in
      reject "rewritten"
        {|{-# OPTIONS --rewriting #-}
module rewritten where
import Agda.Builtin.Nat as N
import Agda.Builtin.Equality as E
import Agda.Builtin.Equality.Rewrite
postulate peel : (n : N.Nat) → E._≡_ (N.suc n) n
{-# REWRITE peel #-}
main : N.Nat
main = N.suc N.zero
|}
        "natural definition has active rewrite rules";
      reject "erased"
        {|{-# OPTIONS --erasure #-}
module erased where
import Agda.Builtin.Nat as N
constant : (@0 n : N.Nat) → N.Nat
constant x = 1
main : N.Nat
main = constant 3
|}
        "expected a saturated explicit natural function";
      reject "nonterminating"
        {|module nonterminating where
import Agda.Builtin.Nat as N
{-# NON_TERMINATING #-}
cycle : N.Nat → N.Nat
cycle x = cycle x
main : N.Nat
main = cycle 3
|}
        "recursive natural arguments must decrease");
  it "should pass all 64 native parameters and refuse a 65th" (fun () ->
      let many count =
        let names = List.init count (fun i -> Printf.sprintf "x%d" i) in
        let arguments = List.init count string_of_int in
        let source =
          Printf.sprintf
            "module many where\n\
             import Agda.Builtin.Nat as N\n\
             last : (%s : N.Nat) → N.Nat\n\
             last %s = x%d\n\
             value : N.Nat\n\
             value = last %s\n"
            (String.concat " " names) (String.concat " " names) (count - 1)
            (String.concat " " arguments)
        in
        check ~path:"many.agda" source
      in
      assert_eq ~expected:(Ok 63) (run_object (native (many 64) "many.value"));
      match lower (many 65) "many.value" with
      | Error (LowerNat.Unsupported _) -> ()
      | _ -> fail "expected an arity refusal");
  it "should charge specialized recursive calls to one entry budget" (fun () ->
      let checked =
        check ~path:"large.agda"
          {|module large where
import Agda.Builtin.Nat as N
down : N.Nat → N.Nat
down N.zero = 0
down (N.suc n) = down n
value : N.Nat
value = down 1000000
|}
      in
      match lower checked "large.value" with
      | Error LowerNat.Resource_limit -> ()
      | _ -> fail "expected bounded recursive specialization");
  it "should refuse a reordered constructor representation" (fun () ->
      let load = function
        | "Agda.Builtin.Nat" ->
            let source =
              {|module Agda.Builtin.Nat where

data Nat : Set where
  suc : Nat → Nat
  zero : Nat

{-# BUILTIN NATURAL Nat #-}
|}
            in
            Check.Loaded
              ( "Agda/Builtin/Nat.agda",
                Source.of_string source,
                Check.No_library )
        | _ -> Check.Missing
      in
      let checked =
        check ~load ~path:"altered.agda"
          "module altered where\n\
           open import Agda.Builtin.Nat\n\
           n : Nat\n\
           n = zero\n"
      in
      match lower checked "altered.n" with
      | Error (LowerNat.Unsupported "natural constructor representation") -> ()
      | _ -> fail "expected the constructor layout to be refused");
  it "should refuse every other constructor shape of an overridden module"
    (fun () ->
      let layout constructors =
        let load = function
          | "Agda.Builtin.Nat" ->
              Check.Loaded
                ( "Agda/Builtin/Nat.agda",
                  Source.of_string
                    ("module Agda.Builtin.Nat where\n\
                      open import Agda.Builtin.Bool\n\
                      data Nat : Set where\n" ^ constructors),
                  Check.No_library )
          | "Agda.Builtin.Bool" ->
              Check.Loaded
                ( "Agda/Builtin/Bool.agda",
                  Source.of_string
                    "module Agda.Builtin.Bool where\n\
                     data Bool : Set where\n\
                    \  false true : Bool\n",
                  Check.No_library )
          | _ -> Check.Missing
        in
        let checked =
          check ~load ~path:"altered.agda"
            "module altered where\n\
             open import Agda.Builtin.Nat\n\
             n : Nat\n\
             n = zero\n"
        in
        match lower checked "altered.n" with
        | Error (LowerNat.Unsupported "natural constructor representation") ->
            ()
        | _ -> fail ("expected the layout to be refused:\n" ^ constructors)
      in
      List.iter layout
        [
          "  zero : Nat\n  suc : {n : Nat} → Nat\n";
          "  zero : Nat\n  suc : Bool → Nat\n";
          "  zero : Nat\n  suc : (Bool → Nat) → Nat\n";
          "  zero : Nat\n  successor : Nat → Nat\n";
          "  zero : Nat\n  suc : Nat → Nat\n  other : Nat\n";
        ]);
  it "should refuse an entry of a record type" (fun () ->
      let checked =
        check ~path:"boxed.agda"
          "module boxed where\n\
           record Unit : Set where\n\
           unit : Unit\n\
           unit = record {}\n"
      in
      match lower checked "boxed.unit" with
      | Error (LowerNat.Unsupported _) -> ()
      | _ -> fail "expected a record entry to be refused");
  it "should charge both application nodes at the exact visit budget" (fun () ->
      let text = Buffer.create 8_192 in
      Buffer.add_string text
        "module visits where\nopen import Agda.Builtin.Nat\n";
      Buffer.add_string text "b0 : Nat\nb0 = 0\n";
      for index = 1 to 251 do
        Printf.bprintf text "b%d : Nat\nb%d = b%d\n" index index (index - 1)
      done;
      Buffer.add_string text
        "exact : Nat\nexact = b251 + 2\nover : Nat\nover = exact\n";
      let checked = check ~path:"visits.agda" (Buffer.contents text) in
      assert_eq ~expected:(Ok 2) (run_object (native checked "visits.exact"));
      match lower checked "visits.over" with
      | Error LowerNat.Resource_limit -> ()
      | _ -> fail "expected the extra alias to exhaust the visit budget")
