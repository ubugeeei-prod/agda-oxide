module LowerBool = Lower_bool
module Entry = Lower_entry
module ObjectRunner = Object_runner_test

let describe, assert_eq, fail, require =
  Test.(describe, assert_eq, fail, require)

let () =
  describe "lower_bool" @@ fun it ->
  let run_object program =
    LowerBool.object_code program
    |> Result.map (fun bytes -> (fun n -> n = 1L) (ObjectRunner.run bytes))
  in
  let checked ~path text =
    match Check.run ~path (Source.of_string text) with
    | Ok checked -> checked
    | Error diagnostic ->
        Test.failf "%s:%d:%d: %s" path diagnostic.line diagnostic.column
          diagnostic.message
  in
  let entry checked name =
    let rec find id =
      if id = Check.Hir.global_count checked then
        fail ("missing checked definition " ^ name)
      else if String.equal (Check.Hir.global_name checked id) name then id
      else find (id + 1)
    in
    find Check.Hir.first_definition
  in
  let lower checked name =
    match LowerBool.lower checked ~entry:(entry checked name) with
    | Ok native -> native
    | Error (LowerBool.Unsupported message | LowerBool.Backend_error message) ->
        fail message
    | Error LowerBool.Resource_limit -> fail "unexpected lowering limit"
  in
  let check_cases checked cases =
    let cases =
      List.map (fun (name, expected) -> (name, Bool.to_int expected)) cases
    in
    ObjectRunner.check_cases cases ~lower:(fun program name ->
        let entry = entry checked ("lower_bool." ^ name) in
        (Entry.lower_into program Scalar.Bool_result checked ~entry).entry)
  in
  let model =
    lazy
      (In_channel.with_open_bin "lower_bool.agda" In_channel.input_all
      |> checked ~path:"lower_bool.agda")
  in
  it "should execute checked Boolean literals, aliases, and both split branches"
    (fun () ->
      check_cases (Lazy.force model)
        [
          ("literal-true", true);
          ("flip-true", false);
          ("flip-false", true);
          ("alias-false", false);
          ("two-flips", true);
          ("const-selected", true);
          ("nested-false", false);
          ("nested-true", true);
        ]);
  it "should preserve both parameter slots across a binary Boolean case tree"
    (fun () ->
      check_cases (Lazy.force model)
        [
          ("first-operand", true);
          ("second-operand", false);
          ("case-false-false", true);
          ("case-false-true", true);
          ("case-true-false", false);
          ("case-true-true", true);
          ("composed-binary", true);
        ]);
  it "should link host objects for both checked Boolean outcomes" (fun () ->
      let checked = Lazy.force model in
      List.iter
        (fun (name, expected) ->
          let native = lower checked ("lower_bool." ^ name) in
          let bytes =
            match LowerBool.object_code native with
            | Ok bytes -> bytes
            | Error (LowerBool.Backend_error message) -> fail message
            | Error _ -> fail "object emission refused a lowered function"
          in
          Exec.with_directory (fun directory ->
              let object_path = Filename.concat directory "value.o" in
              let source_path = Filename.concat directory "main.c" in
              let program = Filename.concat directory "program" in
              Out_channel.with_open_bin object_path (fun channel ->
                  Out_channel.output_string channel bytes);
              Out_channel.with_open_text source_path (fun channel ->
                  Printf.fprintf channel
                    "#include <stdint.h>\n\
                     extern int64_t agx_entry(void);\n\
                     int main(void) { return agx_entry() == %d ? 0 : 1; }\n"
                    expected);
              let linked =
                Exec.run [ "cc"; source_path; object_path; "-o"; program ]
              in
              require (linked.status = Exec.Exited 0) linked.stderr;
              let ran = Exec.run [ program ] in
              require
                (ran.status = Exec.Exited 0)
                ("linked object disagrees with Agda witness for " ^ name)))
        [
          ("nested-false", 0);
          ("nested-true", 1);
          ("case-true-false", 0);
          ("composed-binary", 1);
        ]);
  it "should expose the verified branch and merge in the official CLIF dump"
    (fun () ->
      let native = lower (Lazy.force model) "lower_bool.flip-true" in
      match LowerBool.dump native with
      | Error _ -> fail "could not dump the lowered function"
      | Ok text ->
          require
            (String.starts_with ~prefix:"function u0:0() -> i64 " text)
            "missing canonical function header";
          let lines = String.split_on_char '\n' text |> List.map String.trim in
          let has prefix = List.exists (String.starts_with ~prefix) lines in
          require (has "brif v1, block1, block2") "missing Boolean branch";
          require (has "jump block3(") "missing jump passing a Boolean";
          require (has "block3(v0: i64):") "missing typed merge parameter");
  it "should snapshot nested splits and their forward merge in official CLIF"
    (fun () ->
      let native = lower (Lazy.force model) "lower_bool.nested-true" in
      let clif =
        match LowerBool.dump native with
        | Ok clif -> clif
        | Error _ -> fail "could not dump the nested selectors"
      in
      let host = Exec.run [ "uname"; "-sm" ] in
      require (host.status = Exec.Exited 0) host.stderr;
      let abi =
        match String.trim host.stdout with
        | "Darwin arm64" | "Darwin aarch64" -> "apple_aarch64"
        | "Darwin x86_64" | "Linux x86_64" | "Linux aarch64" | "Linux arm64" ->
            "system_v"
        | host -> fail ("unsupported CLIF snapshot host " ^ host)
      in
      let file = ".snap/lower_bool_" ^ abi ^ ".snap" in
      Snap.check ~file ~path:("agda-oxide/aot/" ^ file) clif);
  it "should reject entries and bodies outside the represented subset"
    (fun () ->
      let checked =
        checked ~path:"rejected.agda"
          {|module rejected where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat using (Nat)

postulate axiom : Bool

half : Bool → Bool
half false = true
half true = axiom

dead-leaf : Bool
dead-leaf = half false

nat : Nat
nat = 0

first : Bool
later : Bool
first = later
later = false

hidden : {b : Bool} → Bool
hidden {b} = b

implicit-call : Bool
implicit-call = hidden {true}

implicit-second : Bool → {b : Bool} → Bool
implicit-second a {b} = a

implicit-binary : Bool
implicit-binary = implicit-second true {false}

mixed : Bool → Nat → Bool
mixed b n = b

mixed-call : Bool
mixed-call = mixed true 0

immediate-lambda : Bool → Bool → Bool
immediate-lambda a = λ b → a

call-lambda : Bool
call-lambda = immediate-lambda true false

early-selector : Bool → Bool
late-selector : Bool → Bool
early-selector false = true
early-selector true = late-selector true
late-selector b = b

forward-leaf : Bool
forward-leaf = early-selector false

static-value : Bool
static-value = true

capture : Bool → Bool
capture _ = static-value

captured : Bool
captured = capture false

module Shadow where
  data Other : Set where
    no yes : Other
  value : Other
  value = no
|}
      in
      let refused id =
        match LowerBool.lower checked ~entry:id with
        | Error (LowerBool.Unsupported _) -> ()
        | _ -> fail "unsupported checked HIR was not refused"
      in
      refused (-1);
      refused (Check.Hir.global_count checked);
      List.iter
        (fun name -> refused (entry checked ("rejected." ^ name)))
        [
          "axiom";
          "dead-leaf";
          "nat";
          "first";
          "hidden";
          "implicit-call";
          "implicit-binary";
          "mixed-call";
          "call-lambda";
          "forward-leaf";
          "captured";
          "Shadow.value";
        ]);
  it "should validate the constructor layout of an overridden Boolean module"
    (fun () ->
      let load = function
        | "Agda.Builtin.Bool" ->
            let source =
              "module Agda.Builtin.Bool where\n\
               data Bool : Set where\n\
              \  true false : Bool\n"
            in
            Check.Loaded
              ( "Agda/Builtin/Bool.agda",
                Source.of_string source,
                Check.No_library )
        | _ -> Check.Missing
      in
      let source =
        Source.of_string
          "module altered where\n\
           open import Agda.Builtin.Bool\n\
           value : Bool\n\
           value = false\n"
      in
      let checked =
        match Check.run ~path:"altered.agda" ~load source with
        | Ok checked -> checked
        | Error diagnostic -> fail diagnostic.message
      in
      match LowerBool.lower checked ~entry:(entry checked "altered.value") with
      | Error (LowerBool.Unsupported "Boolean constructor representation") -> ()
      | _ -> fail "expected the constructor layout to be refused");
  it "should refuse a constructor with a field or an entry of a record"
    (fun () ->
      let load = function
        | "Agda.Builtin.Bool" ->
            Check.Loaded
              ( "Agda/Builtin/Bool.agda",
                Source.of_string
                  "module Agda.Builtin.Bool where\n\
                   data Bool : Set where\n\
                  \  false : Bool\n\
                  \  true : Bool → Bool\n",
                Check.No_library )
        | _ -> Check.Missing
      in
      let source =
        Source.of_string
          "module altered where\n\
           open import Agda.Builtin.Bool\n\
           value : Bool\n\
           value = false\n\
           record Unit : Set where\n\
           unit : Unit\n\
           unit = record {}\n"
      in
      let checked =
        match Check.run ~path:"altered.agda" ~load source with
        | Ok checked -> checked
        | Error diagnostic -> fail diagnostic.message
      in
      (match LowerBool.lower checked ~entry:(entry checked "altered.value") with
      | Error (LowerBool.Unsupported "Boolean constructor representation") -> ()
      | _ -> fail "expected the constructor with a field to be refused");
      match LowerBool.lower checked ~entry:(entry checked "altered.unit") with
      | Error (LowerBool.Unsupported _) -> ()
      | _ -> fail "expected a record entry to be refused");
  it "should stop lowering when a closed alias chain exceeds the visit limit"
    (fun () ->
      let text = Buffer.create 8_192 in
      Buffer.add_string text
        "module chains where\nopen import Agda.Builtin.Bool\n";
      Buffer.add_string text "b0 : Bool\nb0 = false\n";
      for index = 1 to 256 do
        Printf.bprintf text "b%d : Bool\nb%d = b%d\n" index index (index - 1)
      done;
      let checked = checked ~path:"chains.agda" (Buffer.contents text) in
      assert_eq ~expected:(Ok false) (run_object (lower checked "chains.b255"));
      match LowerBool.lower checked ~entry:(entry checked "chains.b256") with
      | Error LowerBool.Resource_limit -> ()
      | _ -> fail "expected the lowering visit limit");
  it "should charge nested selector visits in an unselected branch" (fun () ->
      let text = Buffer.create 8_192 in
      Buffer.add_string text
        "module branch_limit where\nopen import Agda.Builtin.Bool\n";
      Buffer.add_string text "g0 : Bool → Bool\ng0 b = b\n";
      for index = 1 to 126 do
        Printf.bprintf text "g%d : Bool → Bool\ng%d b = g%d b\n" index index
          (index - 1)
      done;
      Buffer.add_string text
        {|
limit : Bool → Bool
limit false = false
limit true = g125 true

past : Bool → Bool
past false = false
past true = g126 true

exact : Bool
exact = limit false

over : Bool
over = past false
|};
      let checked = checked ~path:"branch_limit.agda" (Buffer.contents text) in
      assert_eq ~expected:(Ok false)
        (run_object (lower checked "branch_limit.exact"));
      match
        LowerBool.lower checked ~entry:(entry checked "branch_limit.over")
      with
      | Error LowerBool.Resource_limit -> ()
      | _ -> fail "expected the unselected branch to spend the visit budget");
  it "should charge the second application and each nested case split"
    (fun () ->
      let text = Buffer.create 8_192 in
      Buffer.add_string text
        "module tree_limit where\nopen import Agda.Builtin.Bool\n";
      Buffer.add_string text "g0 : Bool → Bool\ng0 b = b\n";
      for index = 1 to 123 do
        Printf.bprintf text "g%d : Bool → Bool\ng%d b = g%d b\n" index index
          (index - 1)
      done;
      Buffer.add_string text
        {|
route : Bool → Bool → Bool
route false false = false
route false true = true
route true b = g123 true

exact : Bool
exact = route false false

over : Bool
over = exact
|};
      let checked = checked ~path:"tree_limit.agda" (Buffer.contents text) in
      assert_eq ~expected:(Ok false)
        (run_object (lower checked "tree_limit.exact"));
      match
        LowerBool.lower checked ~entry:(entry checked "tree_limit.over")
      with
      | Error LowerBool.Resource_limit -> ()
      | _ -> fail "expected the nested tree to spend the visit budget")
