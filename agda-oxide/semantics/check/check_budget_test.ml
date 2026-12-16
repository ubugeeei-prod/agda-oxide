let describe, require, equal_int, fail =
  Test.(describe, require, equal_int, fail)

let identities prefix count =
  String.concat ""
    (List.init count (fun index ->
         Printf.sprintf "%s%d : (A : Set) → A → A\n%s%d A x = x\n" prefix index
           prefix index))

(* The import costs far more than the root's own declarations, and enough
   for a checked snapshot. *)
let leaf = Source.of_string ("module Leaf where\n" ^ identities "f" 384)

let load = function
  | "Leaf" -> Check.Loaded ("Leaf.agda", leaf, Check.No_library)
  | _ -> Check.Missing

let parse text =
  Result.get_ok (Result.bind (Check.scan (Source.of_string text)) Check.parse)

let root name =
  parse ("module " ^ name ^ " where\nopen import Leaf\n" ^ identities "g" 64)

(* The least budget under which [check] succeeds. *)
let least_steps check =
  let rec search exhausted sufficient =
    if sufficient - exhausted = 1 then sufficient
    else
      let steps = exhausted + ((sufficient - exhausted) / 2) in
      match check steps with
      | Ok _ -> search exhausted steps
      | Error { Check.kind = Check.Resource; _ } -> search steps sufficient
      | Error (diagnostic : Check.diagnostic) -> fail diagnostic.message
  in
  search 0 100_000_000

let names_leaf (diagnostic : Check.diagnostic) =
  diagnostic.kind = Check.Resource
  && diagnostic.file = Some "Leaf.agda"
  && diagnostic.source = Some leaf

let run () =
  describe "per-module step budget" @@ fun it ->
  let fresh name max_steps =
    Check.from_syntax ~max_steps ~path:(name ^ ".agda") ~load (root name)
  in
  let budget = least_steps (fresh "Root") in
  it "should check the importer's own declarations after a costly import"
    (fun () ->
      let alone =
        least_steps (fun max_steps ->
            Check.from_syntax ~max_steps ~path:"Own.agda"
              (parse ("module Own where\n" ^ identities "g" 64)))
      in
      let leaf_alone =
        least_steps (fun max_steps ->
            Check.from_syntax ~max_steps ~path:"Leaf.agda"
              (parse (Source.bytes leaf)))
      in
      require
        (budget < alone + leaf_alone)
        "the importer was charged for its import";
      require (alone < budget) "the import should cost the most";
      match fresh "Root" budget with
      | Ok checked ->
          equal_int ~expected:64 (Check.declarations checked);
          let own = budget - Check.remaining_steps checked in
          require (0 < own && own < budget) "the importer's own steps were lost"
      | Error diagnostic -> fail diagnostic.message);
  it "should name an import that exhausts its own budget" (fun () ->
      match fresh "Root" (budget - 1) with
      | Error diagnostic ->
          require (names_leaf diagnostic) "the exhausted import was not named";
          Test.assert_eq ~expected:"checking resource budget exhausted"
            diagnostic.message
      | Ok _ -> fail "an import that exceeds the budget was accepted");
  it "should report a root that exhausts its own budget at the root" (fun () ->
      match
        Check.from_syntax ~max_steps:(budget / 2) ~path:"Leaf.agda"
          (parse (Source.bytes leaf))
      with
      | Error diagnostic ->
          require (diagnostic.kind = Check.Resource) "expected a resource error";
          require (diagnostic.file = None) "the root was reported as an import"
      | Ok _ -> fail "a root that exceeds the budget was accepted");
  it "should not reuse a checked import that exceeds a smaller budget"
    (fun () ->
      let speculate () = (load, fun () -> load) in
      let check cache name max_steps =
        Check.from_syntax_serial cache ~max_steps ~path:(name ^ ".agda") ~load
          ~speculate (root name)
      in
      let cache = Check.serial_import_cache () in
      List.iter
        (fun name ->
          match check cache name budget with
          | Ok checked -> equal_int ~expected:64 (Check.declarations checked)
          | Error diagnostic -> fail diagnostic.message)
        [ "First"; "Second"; "Third"; "Fourth" ];
      (match check cache "Fifth" (budget - 1) with
      | Error diagnostic ->
          require (names_leaf diagnostic) "the reused import was not named"
      | Ok _ -> fail "a reused import bypassed its own budget");
      let parallel = Check.import_cache () in
      List.iter
        (fun name ->
          let checked =
            Check.from_syntax_cached parallel ~max_steps:budget
              ~path:(name ^ ".agda") ~load ~speculate (root name)
          in
          require (Result.is_ok checked) "a cached importer was rejected")
        [ "First"; "Second"; "Third" ];
      match
        Check.from_syntax_cached parallel ~max_steps:(budget - 1)
          ~path:"Fifth.agda" ~load ~speculate (root "Fifth")
      with
      | Error diagnostic ->
          require (names_leaf diagnostic) "the shared import was not named"
      | Ok _ -> fail "a shared import bypassed its own budget")
