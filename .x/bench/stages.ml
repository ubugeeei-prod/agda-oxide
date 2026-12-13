(* The stages of checking one generated Agda fixture, and the same fixture
   as a document that is kept, resent unchanged, or edited. *)

let fixture_declarations = 128

let agda_fixture ~edited =
  let output = Buffer.create 8192 in
  Buffer.add_string output
    "{-# OPTIONS --safe --without-K #-}\n\n\
     module dependent128 where\n\n\
     -- A chain of dependent identities α → α\n\n";
  for index = 0 to fixture_declarations - 1 do
    Printf.bprintf output "id%03d : (A : Set) → A → A\n" index;
    if index = 0 then Printf.bprintf output "id%03d A value = value\n\n" index
    else
      let predecessor =
        if edited && index = fixture_declarations - 1 then 0 else index - 1
      in
      Printf.bprintf output "id%03d A value = id%03d A value\n\n" index
        predecessor
  done;
  Buffer.contents output

let scan source =
  let tokens = Workloads.checked (Check.scan source) in
  if Lex.has_errors tokens then failwith "fixture has lexical errors";
  tokens

let sum_operations operation iterations =
  let checksum = ref 0 in
  for index = 0 to iterations - 1 do
    checksum := !checksum + operation index
  done;
  !checksum

type document_change = Warm | Noop | Edit

let workspace_workload name change source edited =
  let workspace = Workspace.create () in
  let document =
    Workspace.open_document workspace ~uri:"file:///dependent128.agda"
      ~version:0 source
  in
  ignore (Workloads.checked (Workspace.check document));
  let same_bytes =
    Source.bytes source |> Bytes.of_string |> Bytes.to_string
    |> Source.of_string
  in
  let run iterations =
    let start = Workspace.version document in
    let check index =
      let version = start + index + 1 in
      let requested =
        match change with
        | Warm -> source
        | Noop -> same_bytes
        | Edit -> if version land 1 = 1 then edited else source
      in
      (match change with
      | Warm -> ()
      | Noop | Edit -> Workspace.change workspace document ~version requested);
      let result = Workloads.checked (Workspace.check document) in
      (match change with
      | Warm | Noop -> ()
      | Edit ->
          let current = Check.syntax result |> Parse.tokens |> Lex.source in
          if current != requested then
            failwith (name ^ ": checked a stale document revision"));
      Check.declarations result
    in
    sum_operations check iterations
  in
  {
    Workloads.name;
    Workloads.run;
    Workloads.results = Array.make Workloads.variants fixture_declarations;
    Workloads.document_work =
      Some
        {
          Workloads.statistics = (fun () -> Workspace.statistics document);
          Workloads.expect_reuse = change <> Edit;
        };
  }

let agda_workloads () =
  let source = Source.of_string (agda_fixture ~edited:false) in
  let edited = Source.of_string (agda_fixture ~edited:true) in
  let tokens = scan source in
  let syntax = Workloads.checked (Check.parse tokens) in
  let signatures syntax =
    List.fold_left
      (fun count (declaration : Parse.declaration) ->
        match declaration.decl with
        | Parse.Signature _ -> count + 1
        | _ -> count)
      0
      (Parse.declarations syntax)
  in
  let stage name count operation =
    Workloads.workload name
      (sum_operations (fun _ -> operation ()))
      (Array.make Workloads.variants count)
  in
  [
    stage "agda_lex" (Lex.count tokens) (fun () -> Lex.count (scan source));
    stage "agda_parse" fixture_declarations (fun () ->
        signatures (Workloads.checked (Check.parse tokens)));
    stage "agda_typing" fixture_declarations (fun () ->
        Check.declarations (Workloads.checked (Check.from_syntax syntax)));
    stage "agda_check" fixture_declarations (fun () ->
        Check.declarations (Workloads.checked (Check.run source)));
    workspace_workload "agda_warm" Warm source edited;
    workspace_workload "agda_noop" Noop source edited;
    workspace_workload "agda_edit" Edit source edited;
  ]
