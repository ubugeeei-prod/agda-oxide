(* Which clauses an earlier clause may refine.

   An earlier clause splits every position where it has a constructor. That
   reaches a later clause where it still has a variable, unless constructors
   above the position tell the two apart. Comparing each pair of clauses costs
   the square of their number, so keep the patterns of the earlier clauses in
   one tree of positions and look each clause up once. *)

module Constructors = Hashtbl.MakePortable (struct
  type t = int

  let equal = Int.equal
  let hash id = id land max_int
end)

(* How a clause writes an argument. Clauses that differ here cannot be
   aligned. *)
type shape = { visibility : Term.visibility; argument : string option }

type positions = {
  (* Some clause has no more arguments here. *)
  mutable ends : bool;
  mutable arguments : (shape * position * positions) list;
}

and position = {
  (* Some clause has a constructor or a literal here. *)
  mutable splits : bool;
  mutable fields : positions Constructors.t option;
  (* The same under a name that several constructors share, by all of them.
     Adding the fields under each instead would multiply with the depth. *)
  mutable overloaded : (int list * positions) list;
}

(* Adding a clause visits the patterns that looking it up does, so only the
   lookup is charged. *)
let no_positions () = { ends = false; arguments = [] }
let no_position () = { splits = false; fields = None; overloaded = [] }

let shape (argument : Session.arg_pattern) =
  { visibility = argument.visibility; argument = argument.argument }

let same_shape left right =
  left.visibility = right.visibility
  && Option.equal String.equal left.argument right.argument

(* Where the fields of a constructor pattern go: one place per pattern. *)
let fields_of position = function
  | [ id ] -> (
      let table =
        match position.fields with
        | Some table -> table
        | None ->
            let table = Constructors.create 8 in
            position.fields <- Some table;
            table
      in
      match Constructors.find_opt table id with
      | Some positions -> positions
      | None ->
          let positions = no_positions () in
          Constructors.replace table id positions;
          positions)
  | ids -> (
      match List.assoc_opt ids position.overloaded with
      | Some positions -> positions
      | None ->
          let positions = no_positions () in
          position.overloaded <- (ids, positions) :: position.overloaded;
          positions)

let rec add_arguments positions = function
  | [] -> positions.ends <- true
  | (argument : Session.arg_pattern) :: rest ->
      let shape = shape argument in
      let position, later =
        match
          List.find_opt
            (fun (other, _, _) -> same_shape shape other)
            positions.arguments
        with
        | Some (_, position, later) -> (position, later)
        | None ->
            let position = no_position () and later = no_positions () in
            positions.arguments <-
              (shape, position, later) :: positions.arguments;
            (position, later)
      in
      add_pattern position argument.pattern;
      add_arguments later rest

and add_pattern position pattern =
  match pattern with
  | Session.P_as (_, _, pattern) -> add_pattern position pattern
  | Session.P_literal _ -> position.splits <- true
  | Session.P_con (ids, fields, _) | Session.P_forced (ids, fields, _) ->
      position.splits <- true;
      add_arguments (fields_of position ids) fields
  | Session.P_var _ | Session.P_wild | Session.P_dot _ | Session.P_absurd _ ->
      ()

(* Whether a clause added before may refine these arguments. Clauses that
   cannot be aligned are assumed to. *)
let rec refines_arguments core positions = function
  | [] -> positions.arguments <> []
  | (argument : Session.arg_pattern) :: rest -> (
      positions.ends
      ||
      match positions.arguments with
      | [] -> false
      | [ (other, position, later) ] when same_shape (shape argument) other ->
          refines_pattern core position argument.pattern
          || refines_arguments core later rest
      | _ -> true)

and refines_pattern core position pattern =
  Term.tick core;
  match pattern with
  | Session.P_as (_, _, pattern) -> refines_pattern core position pattern
  | Session.P_var _ | Session.P_wild | Session.P_dot _ -> position.splits
  | Session.P_con (ids, fields, _) | Session.P_forced (ids, fields, _) ->
      (match position.fields with
      | None -> false
      | Some table ->
          List.exists
            (fun id ->
              match Constructors.find_opt table id with
              | None -> false
              | Some positions -> refines_arguments core positions fields)
            ids)
      || List.exists
           (fun (others, positions) ->
             List.exists (fun id -> List.mem id others) ids
             && refines_arguments core positions fields)
           position.overloaded
  | Session.P_literal _ | Session.P_absurd _ -> false

(* A pattern already matched against a variable of the context, by slot. *)
type matched = {
  slot : int;
  position : position;
  (* Some clause has more than a variable here. *)
  mutable decides : bool;
}

type clauses = { mutable matched : matched list; positions : positions }

(* The patterns of a clause: those matched against variables of the context
   and those still written after them. *)
type clause = {
  active : (Session.pattern * int) list;
  written : Session.arg_pattern list;
}

let add clauses clause =
  List.iter
    (fun (pattern, slot) ->
      let entry =
        match
          List.find_opt (fun entry -> entry.slot = slot) clauses.matched
        with
        | Some entry -> entry
        | None ->
            let entry = { slot; position = no_position (); decides = false } in
            clauses.matched <- entry :: clauses.matched;
            entry
      in
      (match pattern with
      | Session.P_var _ | Session.P_wild | Session.P_dot _ -> ()
      | _ -> entry.decides <- true);
      add_pattern entry.position pattern)
    clause.active;
  add_arguments clauses.positions clause.written

(* A clause without a pattern for a slot has a variable there. *)
let refines core clauses clause =
  List.exists
    (fun entry ->
      match
        List.find_opt (fun (_, slot) -> slot = entry.slot) clause.active
      with
      | Some (pattern, _) -> refines_pattern core entry.position pattern
      | None -> entry.decides)
    clauses.matched
  || refines_arguments core clauses.positions clause.written

(* How many clauses there are up to the last one that an earlier clause may
   refine. *)
let count core clauses =
  let earlier = { matched = []; positions = no_positions () } in
  let rec count index found = function
    | [] -> found
    | clause :: rest ->
        let found = if refines core earlier clause then index + 1 else found in
        if rest <> [] then add earlier clause;
        count (index + 1) found rest
  in
  count 0 0 clauses
