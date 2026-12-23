include Erase_ir
module Context = Erase_context
module Relevance = Erase_relevance
module Classification = Erase_classify
module Terms = Erase_terms
module Types = Erase_types
module Pragmas = Erase_pragmas

let refuse, name, definition = Context.(refuse, name, definition)
let short_name, enqueue, canonical = Context.(short_name, enqueue, canonical)
let retained_count = Relevance.retained_count
let classify = Classification.classify

let foreign_pragmas ?(backend = "JS") ~module_name ~path source =
  Pragmas.read ~backend ~module_name ~path source

let lift = Erase_lift.lift

type string_fold = Erase_folds.string_fold = {
  head : int option;
  tail : int;
  on_nil : stmt;
  on_cons : stmt;
}

let string_fold = Erase_folds.string_fold

(* {1 Top-level definitions} *)

(* The elaborator names a with-function [f-with-n]. *)
let generated name =
  match String.rindex_opt name '-' with
  | Some at when at >= 5 && at + 1 < String.length name ->
      String.sub name (at - 5) 5 = "-with"
      && String.for_all
           (function '0' .. '9' -> true | _ -> false)
           (String.sub name (at + 1) (String.length name - at - 1))
  | _ -> false

let top_level ~module_name full =
  let prefix = module_name ^ "." in
  String.starts_with ~prefix full
  &&
  let rest =
    String.sub full (String.length prefix)
      (String.length full - String.length prefix)
  in
  rest <> "" && (not (String.contains rest '.')) && not (generated rest)

let global_ids checked =
  List.init
    (Check.Hir.global_count checked - Check.Hir.first_definition)
    (fun index -> index + Check.Hir.first_definition)

let top_level_names checked ~module_name =
  let prefix = String.length module_name + 1 in
  global_ids checked
  |> List.map (Check.Hir.global_name checked)
  |> List.filter (top_level ~module_name)
  |> List.map (fun full -> String.sub full prefix (String.length full - prefix))
  |> List.sort_uniq String.compare

let closed_value checked term =
  let ctx = Context.create checked no_foreign in
  match Terms.lower ctx [] term with
  | value ->
      if ctx.queue = [] then Ok value else Error "the value calls a definition"
  | exception Context.Refuse message -> Error message

let check_binding ctx checked ({ agda_name; _ } : binding) =
  let found = ref false in
  for id = 0 to Check.Hir.global_count checked - 1 do
    if String.equal (name ctx id) agda_name then
      match definition ctx id with
      | _, Term.Axiom -> found := true
      | _ -> refuse ("COMPILE JS may bind only a postulate, not " ^ agda_name)
  done;
  if not !found then refuse ("COMPILE JS names no postulate " ^ agda_name)

(* The top-level definitions to export: all, or those that [roots] names. *)
let selected ctx checked ~module_name roots =
  let candidates =
    global_ids checked
    |> List.filter (fun id -> top_level ~module_name (name ctx id))
  in
  let find root =
    let full = module_name ^ "." ^ root in
    match
      List.find_opt (fun id -> String.equal (name ctx id) full) candidates
    with
    | Some id -> id
    | None -> refuse ("no top-level definition named " ^ root)
  in
  match roots with None -> candidates | Some roots -> List.map find roots

(* {1 Exports} *)

(* Queue a definition with a run-time value and describe its export. *)
let export ctx id =
  match classify ctx id with
  (* A function whose arguments are all erased runs when the module is
     imported, so one that only refutes an absurd argument, such as
     [⊥-elim], is not exported. *)
  | (Context.Function_def { arity; mask } | Context.Selector { arity; mask; _ })
    when arity > 0 && retained_count mask = 0 ->
      None
  | Context.Function_def { arity; mask } | Context.Selector { arity; mask; _ }
    ->
      enqueue ctx id;
      let type_ =
        match definition ctx id with
        | type_, Term.Function { tree = Some tree; _ } ->
            Classification.pointfree_telescope ctx type_ tree
        | type_, _ -> type_
      in
      let ty, generic = Types.export_type ctx ~arity ~mask type_ in
      Some { name = short_name (name ctx id); target = id; ty; generic }
  | _ -> None

(* Lower every queued definition and those that they queue, in order of
   identifiers. *)
let lower_queued (ctx : Context.context) =
  let lowered = Hashtbl.create 64 in
  let rec drain () =
    match ctx.queue with
    | [] -> ()
    | id :: rest ->
        ctx.queue <- rest;
        if not (Hashtbl.mem lowered id) then
          Hashtbl.replace lowered id (Terms.lower_definition ctx id);
        drain ()
  in
  drain ();
  Hashtbl.fold (fun _ definition acc -> definition :: acc) lowered []
  |> List.sort (fun a b -> compare a.id b.id)

(* {1 Passes} *)

let lower_once ?roots ~foreign (ctx : Context.context) checked ~module_name =
  try
    if Check.Hir.rewriting_active checked then
      refuse "the module has active rewrite rules";
    List.iter (check_binding ctx checked) foreign.bindings;
    let exports =
      List.filter_map (export ctx) (selected ctx checked ~module_name roots)
    in
    let definitions = lower_queued ctx in
    (* The names trusted so far. Describing the datatypes classifies more. *)
    let trusted = List.sort String.compare ctx.trusted in
    Ok
      {
        definitions;
        exports;
        datatypes = Types.collect_datatypes ctx exports;
        blocks = foreign.blocks;
        trusted;
      }
  with
  | Context.Refuse message -> Error message
  | Term.Resource_exhausted _ ->
      Error "the checker's budget ran out while lowering"

(* The defined datatypes whose values no export's type names. *)
let unexported (ctx : Context.context) program =
  let exported = Hashtbl.create 16 in
  List.iter
    (fun data -> Hashtbl.replace exported (canonical ctx data.data_id) ())
    program.datatypes;
  let found = Hashtbl.create 64 in
  for
    id = Check.Hir.first_definition to Check.Hir.global_count ctx.checked - 1
  do
    match Check.Hir.compiled_definition ctx.checked id with
    | _, Term.Datatype info
      when info.defined && not (Hashtbl.mem exported (canonical ctx id)) ->
        Hashtbl.replace found (canonical ctx id) ()
    | _ -> ()
  done;
  found

(* Lower again without the values of the [erased] datatypes, and keep each one
   that the code inspects after all, until it inspects none. After [rounds]
   more passes, settle for the program that erases none. *)
let rec erase_uninspected ~pass ~erased ~rounds program =
  let ctx, result =
    pass (fun (ctx : Context.context) ->
        Hashtbl.iter (fun id () -> Hashtbl.replace ctx.uninspected id ()) erased)
  in
  let inspected id () kept =
    if Hashtbl.mem ctx.Context.inspected id then id :: kept else kept
  in
  match Hashtbl.fold inspected erased [] with
  | [] -> result
  | _ when rounds = 0 -> Ok program
  | kept ->
      List.iter (Hashtbl.remove erased) kept;
      erase_uninspected ~pass ~erased ~rounds:(rounds - 1) program

(* A whole program can erase the values of a datatype it never inspects:
   no split and no projection reads one, so no result depends on which value
   it is. Start by erasing every datatype except those an export's type names,
   whose values JavaScript reads, lower, and keep each erased datatype that the
   lowered code inspects after all; repeat until nothing changes. Proofs that
   only inspect each other, such as the cases of [≤-trans], vanish together.
   A program with foreign bindings keeps everything, since foreign code may
   inspect any value. Values of a datatype in Prop are always erased. *)
let lower ?roots ?(foreign = no_foreign) checked ~module_name =
  let pass prepare =
    let ctx = Context.create checked foreign in
    prepare ctx;
    (ctx, lower_once ?roots ~foreign ctx checked ~module_name)
  in
  let first, result = pass ignore in
  match result with
  | Error _ -> result
  | Ok { trusted = _ :: _; _ } -> result
  (* JavaScript may read any value an export returns or takes. When an
     export's type is not fully known, as for a component behind a type
     alias, its datatypes cannot be listed, so nothing more is erased. *)
  | Ok { exports; _ }
    when List.exists
           (fun (export : export) -> Types.unknown_in export.ty)
           exports ->
      result
  | Ok program ->
      let erased = unexported first program in
      (* A pass differs from the first only where it looks up a datatype it
         erases. When the first pass looked up none of them, every later
         pass repeats it, so its program is the result. *)
      let consulted id () found = found || Hashtbl.mem first.consulted id in
      if Hashtbl.fold consulted erased false then
        erase_uninspected ~pass ~erased ~rounds:64 program
      else result
