module ConstructorIds = Set.MakePortable (Int)
module InferenceIds = Term.Inference_ids

type constructor_mode = Not_inline | Inline_eta | Inline_non_eta
type literal = From_nat | From_neg | From_string

(* Identities are dense, so the key itself spreads them over the buckets. *)
module Ids = Hashtbl.MakePortable (struct
  type t = int

  let equal = Int.equal
  let hash id = id land max_int
end)

type usage = No_usage | Ordinary of string list | Undecided

type 'scope t = {
  id : int;
  path : string;
  source : Source.t;
  scope : 'scope;
  events : 'scope event list;
  replay : 'scope event list;
  options : Options.t;
  warnings : Warnings.report list;
  import_warning : string option;
  usage_warnings : (int * string) list;
  usage : usage;
  cost : int;
  reusable : bool;
}

and 'scope event =
  | Imported of string * 'scope t
  | Bound of string * int
  | Literal_converter of literal * int
  | Naturals of { zero : int; suc : int }
  | Boolean of { value : bool; constructor : int }
  | Instance of { head : int; candidate : int }
  | Inference_mark of int
  | Constructor_mode of int * constructor_mode
  | Rewrite_relation of int
  | Rewrite_rule of int

type 'scope view = {
  builtins : (string, int) Hashtbl.t;
  instances : int list Ids.t;
  mutable inline_eta : ConstructorIds.t;
  mutable inline_non_eta : ConstructorIds.t;
  mutable inference_marks : InferenceIds.t;
  (* Global ids are dense. Nested imports allocate disjoint intervals
     inside the id range of the module being checked. *)
  mutable imported_ranges : (int * int) list;
  (* Rewrite relations and the numbers of rewrite rules, newest first. *)
  mutable rewrite_relations : int list;
  mutable rewrite_rules : int list;
  (* The interfaces whose replayed events the view has, by identifier. *)
  brought : unit Ids.t;
  mutable zero : int;
  mutable suc : int;
  mutable true_ : int;
  mutable false_ : int;
  mutable from_nat : int;
  mutable from_neg : int;
  mutable from_string : int;
  (* The module's own events, newest first. *)
  mutable log : 'scope event list;
  (* Those of the log that change an importing view, newest first. *)
  mutable replayed : 'scope event list;
  mutable reusable : bool;
  mutable import_warning : string option;
  mutable local_usage : string Ids.t option;
  mutable imported_usage : string Ids.t option;
  mutable usage : usage;
  mutable nested : int;
}

let view () =
  {
    builtins = Hashtbl.create 16;
    instances = Ids.create 8;
    inline_eta = ConstructorIds.of_list [];
    inline_non_eta = ConstructorIds.of_list [];
    inference_marks = InferenceIds.of_list [];
    imported_ranges = [];
    rewrite_relations = [];
    rewrite_rules = [];
    brought = Ids.create 16;
    zero = -1;
    suc = -1;
    true_ = -1;
    false_ = -1;
    from_nat = -1;
    from_neg = -1;
    from_string = -1;
    log = [];
    replayed = [];
    reusable = true;
    import_warning = None;
    local_usage = None;
    imported_usage = None;
    usage = No_usage;
    nested = 0;
  }

let fork view =
  {
    view with
    builtins = Hashtbl.copy view.builtins;
    instances = Ids.copy view.instances;
    brought = Ids.copy view.brought;
    local_usage = Option.map Ids.copy view.local_usage;
    imported_usage = Option.map Ids.copy view.imported_usage;
  }

let bring_usage_warnings view = function
  | [] -> ()
  | warnings ->
      let table =
        match view.imported_usage with
        | Some table -> table
        | None ->
            let table = Ids.create 8 in
            view.imported_usage <- Some table;
            table
      in
      List.iter
        (fun (id, message) ->
          if not (Ids.mem table id) then Ids.add table id message)
        warnings

(* A bounded set of plain names can rule out written uses. Losing this
   evidence never discards the actual warning table. *)
let note_usage_warning view spelling =
  match (view.usage, spelling) with
  | Undecided, _ -> ()
  | _, None -> view.usage <- Undecided
  | No_usage, Some name -> view.usage <- Ordinary [ name ]
  | Ordinary names, Some name ->
      if not (List.mem name names) then
        view.usage <-
          (if List.length names < 32 then Ordinary (name :: names)
           else Undecided)

(* Most modules bind no builtin and register no instance, and neither do their
   imports. Importing one brings nothing to replay. *)
let is_replayed interface =
  interface.replay <> [] || interface.usage_warnings <> []

let rec apply : type scope. scope view -> scope event -> unit =
 fun view -> function
  | Imported (_, interface) ->
      (* What an interface says of its imports too holds however often it is
         imported. *)
      if not interface.reusable then view.reusable <- false;
      (match interface.usage with
      | No_usage -> ()
      | Undecided -> view.usage <- Undecided
      | Ordinary names ->
          List.iter (fun name -> note_usage_warning view (Some name)) names);
      if is_replayed interface && not (Ids.mem view.brought interface.id) then (
        Ids.replace view.brought interface.id ();
        List.iter (apply view) interface.replay;
        bring_usage_warnings view interface.usage_warnings)
  | Bound (name, id) -> Hashtbl.replace view.builtins name id
  | Literal_converter (From_nat, id) -> view.from_nat <- id
  | Literal_converter (From_neg, id) -> view.from_neg <- id
  | Literal_converter (From_string, id) -> view.from_string <- id
  | Naturals { zero; suc } ->
      view.zero <- zero;
      view.suc <- suc
  | Boolean { value; constructor } ->
      if value then view.true_ <- constructor else view.false_ <- constructor
  | Instance { head; candidate } ->
      Ids.replace view.instances head
        (candidate
        :: Option.value (Ids.find_opt view.instances head) ~default:[])
  | Inference_mark id ->
      view.inference_marks <- InferenceIds.add id view.inference_marks
  | Constructor_mode (id, mode) ->
      let update expected ids =
        if mode = expected then ConstructorIds.add id ids
        else ConstructorIds.remove id ids
      in
      view.inline_eta <- update Inline_eta view.inline_eta;
      view.inline_non_eta <- update Inline_non_eta view.inline_non_eta
  | Rewrite_relation id ->
      if not (List.mem id view.rewrite_relations) then
        view.rewrite_relations <- id :: view.rewrite_relations
  | Rewrite_rule number -> view.rewrite_rules <- number :: view.rewrite_rules

let naturals view = if view.zero < 0 then None else Some (view.zero, view.suc)

let boolean view value =
  let constructor = if value then view.true_ else view.false_ in
  if constructor < 0 then None else Some constructor

(* The kernel folds literals by the session's bindings. A module whose own
   imports bind them otherwise was checked with bindings it did not bring. *)
let agree ~loaded view =
  let differs ours theirs = Option.is_some ours && ours <> theirs in
  if
    differs (naturals view) (naturals loaded)
    || differs (boolean view true) (boolean loaded true)
    || differs (boolean view false) (boolean loaded false)
  then view.reusable <- false

(* What an importer replays for an event of this module: nothing for an import
   that is without effect or was already brought by an earlier one, and the
   effect itself for an import that only passes one on. Importing then costs
   the modules with effects that are new to the view, not every path to every
   module below it. *)
let rec replayed view event =
  match event with
  | Imported (_, interface) when not (is_replayed interface) -> None
  | Imported (_, { replay = [ (Imported _ as only) ]; usage_warnings = []; _ })
    ->
      replayed view only
  | Imported (_, interface) when Ids.mem view.brought interface.id -> None
  | _ -> Some event

let happened ~loaded view event =
  (match replayed view event with
  | None -> ()
  | Some event -> view.replayed <- event :: view.replayed);
  apply loaded event;
  apply view event;
  view.log <- event :: view.log;
  agree ~loaded view

(* An interval that continues the newest one extends it, so the ranges and
   what testing an id against them costs depend only on the ids imported,
   not on how many imports brought them: a check that restores checked
   imports sees one interval where checking them one by one gave several. *)
let imported_globals view ~first ~limit =
  if first < limit then
    view.imported_ranges <-
      (match view.imported_ranges with
      | (start, stop) :: rest when stop = first -> (start, limit) :: rest
      | ranges -> (first, limit) :: ranges)

let local_ordinal core view id =
  List.fold_left
    (fun ordinal (first, limit) ->
      Term.tick core;
      if limit <= id then ordinal - (limit - first) else ordinal)
    id view.imported_ranges

let inference_marks view = view.inference_marks

let mark_definition core ~loaded view id event =
  if
    List.exists
      (fun (first, limit) ->
        Term.tick core;
        first <= id && id < limit)
      view.imported_ranges
  then apply view event
  else happened ~loaded view event

let mark_for_inference core ~loaded view id =
  mark_definition core ~loaded view id (Inference_mark id)

let mark_constructor core ~loaded view id mode =
  mark_definition core ~loaded view id (Constructor_mode (id, mode))

let has_inline_non_eta view = not (ConstructorIds.is_empty view.inline_non_eta)

let constructor_mode view id =
  if ConstructorIds.mem id view.inline_non_eta then Inline_non_eta
  else if ConstructorIds.mem id view.inline_eta then Inline_eta
  else Not_inline

let builtin ~loaded view name =
  let found = Hashtbl.find_opt loaded.builtins name in
  if Hashtbl.find_opt view.builtins name <> found then view.reusable <- false;
  found

let[@zero_alloc strict] literal_converter view = function
  | From_nat -> view.from_nat
  | From_neg -> view.from_neg
  | From_string -> view.from_string

let bound view name = Hashtbl.find_opt view.builtins name

(* Walk what the import would bring, once per interface, without changing the
   view. *)
let conflict view interface =
  let visited = Ids.create 8 in
  let rec events = function
    | [] -> None
    | Imported (_, inner) :: rest -> (
        match visit inner with None -> events rest | found -> found)
    | Bound (name, id) :: rest -> (
        match bound view name with
        | Some current when current <> id -> Some name
        | _ -> events rest)
    | Literal_converter (kind, id) :: rest ->
        let current = literal_converter view kind in
        if current >= 0 && current <> id then
          Some
            (match kind with
            | From_nat -> "FROMNAT"
            | From_neg -> "FROMNEG"
            | From_string -> "FROMSTRING")
        else events rest
    | ( Naturals _ | Boolean _ | Instance _ | Inference_mark _
      | Constructor_mode _ | Rewrite_relation _ | Rewrite_rule _ )
      :: rest ->
        events rest
  and visit interface =
    if Ids.mem view.brought interface.id || Ids.mem visited interface.id then
      None
    else (
      Ids.replace visited interface.id ();
      events interface.replay)
  in
  visit interface

let candidates view head =
  Option.value (Ids.find_opt view.instances head) ~default:[]

let rewrite_relations view = view.rewrite_relations
let[@zero_alloc strict] rewrite_rules view = view.rewrite_rules
let spend view steps = view.nested <- view.nested + steps
let warn_on_import view message = view.import_warning <- Some message

let has_local_spellings view =
  match view.usage with
  | Ordinary _ -> Option.is_some view.local_usage
  | No_usage | Undecided -> false

let warn_on_usage view id message =
  let table =
    match view.local_usage with
    | Some table -> table
    | None ->
        let table = Ids.create 8 in
        view.local_usage <- Some table;
        table
  in
  Ids.replace table id message

let usage_warning view id =
  let find = function None -> None | Some table -> Ids.find_opt table id in
  match find view.imported_usage with
  | Some _ as warning -> warning
  | None -> find view.local_usage

let finish ~loaded view ~id ~path ~source ~scope ~options ~warnings ~steps =
  Ids.replace loaded.brought id ();
  {
    id;
    path;
    source;
    scope;
    events = List.rev view.log;
    replay = List.rev view.replayed;
    options;
    warnings;
    import_warning = view.import_warning;
    usage_warnings =
      (match view.local_usage with
      | None -> []
      | Some table ->
          Ids.fold (fun id message found -> (id, message) :: found) table []);
    usage = view.usage;
    cost = steps - view.nested;
    reusable = view.reusable;
  }
