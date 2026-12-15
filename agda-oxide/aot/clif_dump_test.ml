module Dump = Clif_dump

let describe, require, assert_eq, fail =
  Test.(describe, require, assert_eq, fail)

let () =
  describe "clif_dump" @@ fun it ->
  let checked text =
    match Check.run ~path:"entries.agda" (Source.of_string text) with
    | Ok checked -> checked
    | Error error -> fail error.message
  in
  let examples =
    lazy
      (checked
         {|module entries where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat

boolean : Bool
boolean = false

natural : Nat
natural = 6 * 7

kind : Set₁
kind = Set

helper : Bool → Bool
helper b = b

postulate assumption : Nat
|})
  in
  let entry checked name =
    let qualified = "entries." ^ name in
    let rec find id =
      if id = Check.Hir.global_count checked then fail ("missing " ^ qualified)
      else if String.equal (Check.Hir.global_name checked id) qualified then id
      else find (id + 1)
    in
    find Check.Hir.first_definition
  in
  let render checked name =
    Dump.render ~max_bytes:4096 checked ~entry:(entry checked name)
  in
  it
    "should dispatch checked Boolean and natural entries to the official writer"
    (fun () ->
      let checked = Lazy.force examples in
      List.iter
        (fun (name, instruction) ->
          match render checked name with
          | Ok text ->
              require
                (String.starts_with ~prefix:"function u0:0() -> i64 " text)
                "missing the CLIF function signature";
              require (Test.contains text instruction) ("missing " ^ instruction)
          | Error _ -> fail ("could not render " ^ name))
        [ ("boolean", "iconst.i64 0"); ("natural", " = imul ") ]);
  it
    "should reject unknown IDs, arguments, assumptions, and unsupported result \
     types" (fun () ->
      let checked = Lazy.force examples in
      let reject entry =
        match Dump.render ~max_bytes:4096 checked ~entry with
        | Error (Dump.Unsupported_entry _) -> ()
        | _ -> fail "expected an unsupported entry"
      in
      reject (-1);
      reject (Check.Hir.global_count checked);
      List.iter
        (fun name -> reject (entry checked name))
        [ "kind"; "helper"; "assumption" ]);
  it "should distinguish natural representation refusal from a dump budget"
    (fun () ->
      let checked =
        checked
          (Printf.sprintf
             "module entries where\n\
              open import Agda.Builtin.Nat\n\
              large : Nat\n\
              large = %d + 1\n"
             max_int)
      in
      assert_eq
        ~expected:
          (Error
             (Dump.Unsupported_entry
                "natural intermediate exceeds the native representation"))
        (render checked "large"));
  it "should accept an exact byte budget and refuse one byte less" (fun () ->
      let checked = Lazy.force examples in
      let entry = entry checked "natural" in
      let text = Result.get_ok (Dump.render ~max_bytes:4096 checked ~entry) in
      let exact = String.length text in
      assert_eq ~expected:(Ok text)
        (Dump.render ~max_bytes:exact checked ~entry);
      assert_eq ~expected:(Error (Dump.Limit "CLIF dump byte budget exhausted"))
        (Dump.render ~max_bytes:(exact - 1) checked ~entry))
