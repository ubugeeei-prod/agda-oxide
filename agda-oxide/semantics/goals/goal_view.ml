(* What a goal shows: its type, the variables of its context, and how it can
   be introduced. Values are read back at the goal's level, so every entry is
   printed with the names of the whole context. *)

type entry = {
  slot : int;
  name : string;
  type_ : Goal_display.display;
  value : Goal_display.display option;
  hidden : bool;
  constructors : Forms.split list option;
  may_be_empty : bool;
}

type t = {
  goal_type : Goal_display.display;
  context : entry list;
  intro : (string, string) result;
  arguments : string list;
}

(* A with-clause names copies of the with-function's unnamed parameters.
   Agda lists the copy once, as a variable with its written name. *)
type standing =
  | Itself
  | Copy  (** a named copy of an unnamed variable *)
  | Copied_as of string  (** an unnamed variable, by the name of its copy *)

(* One variable of the context, from the parallel lists of [Context.t]. *)
type variable = {
  written : string;
  shown : string;
  value_type : Term.value;
  operand : Term.operand;
  accessible : bool;
}

let rec variables written shown types env bound =
  match (written, shown, types, env, bound) with
  | ( written :: more_written,
      shown :: more_shown,
      value_type :: types,
      operand :: env,
      accessible :: bound ) ->
      { written; shown; value_type; operand; accessible }
      :: variables more_written more_shown types env bound
  | _ -> []

(* How each slot of the context is listed. *)
let standings core (ctx : Context.t) =
  let level = ctx.level in
  let written = Array.of_list (List.rev ctx.names) in
  let operands = Array.of_list (List.rev ctx.env) in
  let original slot =
    if written.(slot) = "" then None
    else
      match Eval.force_operand core operands.(slot) with
      | Term.VRigid (target, [])
        when target <> slot && target >= 0 && target < level
             && written.(target) = "" ->
          Some target
      | _ -> None
      | exception error when Goal_display.is_failure error -> None
  in
  let standings = Array.make level Itself in
  for slot = 0 to level - 1 do
    match original slot with
    | Some target ->
        standings.(slot) <- Copy;
        standings.(target) <- Copied_as written.(slot)
    | None -> ()
  done;
  standings

(* The value of a variable that a definition or a pattern fixed. *)
let fixed_value core ~show ~slot standing operand =
  match Eval.force_operand core operand with
  | _ when standing = Copy -> None
  | Term.VRigid (rigid, []) when rigid = slot -> None
  | value -> Some (show value)
  | exception error when Goal_display.is_failure error -> None

(* The entry of a variable. A copied slot is listed as its copy, and an
   unnamed slot with a definition, such as one a pattern refined, is not a
   variable of Agda's goal context. *)
let entry core ~level ~in_scope ~show ~slot standing variable =
  let { written; shown; value_type; operand; accessible } = variable in
  let value = fixed_value core ~show ~slot standing operand in
  match standing with
  | Copied_as _ -> None
  | _ when written = "" && Option.is_some value -> None
  | _ ->
      Some
        {
          slot;
          name = shown;
          type_ = show value_type;
          value;
          hidden =
            written = ""
            || written.[0] = '.'
            || ((not accessible) && value = None && standing <> Copy);
          constructors =
            Goal_display.attempt ~otherwise:None (fun () ->
                Forms.constructors ~in_scope core ~level value_type);
          may_be_empty =
            Goal_display.attempt ~otherwise:false (fun () ->
                Forms.may_be_empty core value_type);
        }

(* Fresh names for the leading explicit arguments of the goal's type. *)
let argument_names core ~level names goal_type =
  let name chosen binder = chosen @ [ Forms.fresh (names @ chosen) binder ] in
  Goal_display.attempt ~otherwise:[] (fun () ->
      List.fold_left name [] (Forms.arguments core ~level goal_type))

let print ~print (recorded : Elab.goal) =
  let core = recorded.Session.goal_core in
  let ctx = recorded.goal_ctx and goal_type = recorded.goal_type in
  let level = ctx.Context.level in
  let standings = standings core ctx in
  let slot_of index = level - 1 - index in
  let names =
    List.mapi
      (fun index name ->
        match standings.(slot_of index) with
        | Copied_as copy -> copy
        | Itself | Copy -> name)
      (Goal_display.shown_names ctx)
  in
  let show = Goal_display.show ~print core ~level names in
  let in_scope name = Option.is_some (Scope.find recorded.goal_scope name) in
  let add (index, entries) variable =
    let slot = slot_of index in
    let entry =
      entry core ~level ~in_scope ~show ~slot standings.(slot) variable
    in
    (index + 1, Option.to_list entry @ entries)
  in
  let intro =
    Goal_display.attempt ~otherwise:Forms.no_intro (fun () ->
        Forms.intro core ctx.names goal_type)
  in
  let arguments = argument_names core ~level names goal_type in
  (* The innermost entries take their share of the output first, and the type
     of the goal the last one. *)
  let _, context =
    List.fold_left add (0, [])
      (variables ctx.names names ctx.types ctx.env ctx.bound)
  in
  { goal_type = show goal_type; context; intro; arguments }
