(* The hand-written side of the interactive examples, examples.json: for each
   module, in curriculum order, one entry per hole in source order. *)

type solution =
  | Replace of string  (** Replaces the hole. *)
  | Clauses of string  (** Replaces the line of the hole's clause. *)

type agda = { goal : string; context : string list; auto : string option }
(** What pinned Agda 2.8.0 shows for the hole and what its auto gives. *)

type hole = {
  command : string option;
      (** The command the narrative asks for: give, refine, caseSplit or auto,
          run as ag2o.<command>. *)
  expression : string option;
      (** The command's expression; by default a give gives the solution and
          other commands use the hole's contents. *)
  solution : solution;
  gap : string option;
      (** Why ag2o cannot run the command yet, where Agda can: the command is
          expected to fail until the gap is closed. *)
  auto : bool;
      (** Auto is claimed to find a checked fill. The snapshot records which
          one, beside the documented solution. *)
  agda : agda option;
}

type example = { name : string; holes : hole list }

let member value name = Json.member value name

let text value name =
  match member value name with
  | Some (Json.String text) -> Some text
  | _ -> None

let number value name = Option.bind (member value name) Json.integer

let rec path value = function
  | [] -> Some value
  | name :: rest ->
      Option.bind (member value name) (fun inner -> path inner rest)

let strings value name =
  match member value name with
  | Some (Json.Array items) ->
      List.map
        (function
          | Json.String text -> text
          | _ -> Test.fail (name ^ " must list strings"))
        items
  | _ -> []

let hole value =
  let solution =
    match (text value "solution", text value "clauses") with
    | Some text, None -> Replace text
    | None, Some text -> Clauses text
    | _ -> Test.fail "a hole needs exactly one of solution and clauses"
  in
  let command = text value "command" in
  let expression =
    match (text value "expression", command, solution) with
    | Some expression, _, _ -> Some expression
    | None, Some "give", Replace text -> Some text
    | None, _, _ -> None
  in
  {
    command;
    expression;
    solution;
    gap = text value "gap";
    auto =
      (match member value "auto" with
      | Some (Json.Bool true) -> true
      | _ -> false);
    agda =
      Option.map
        (fun agda ->
          {
            goal = Option.value ~default:"" (text agda "goal");
            context = strings agda "context";
            auto = text agda "auto";
          })
        (member value "agda");
  }

let parse source =
  match member (Json.parse source) "examples" with
  | Some (Json.Array examples) ->
      List.map
        (fun example ->
          {
            name = Option.get (text example "module");
            holes =
              (match member example "holes" with
              | Some (Json.Array holes) -> List.map hole holes
              | _ -> []);
          })
        examples
  | _ -> Test.fail "examples.json has no example list"

(* The byte offset of an LSP position: a zero-based line and a column in
   UTF-16 code units. *)
let offset source ~line ~character =
  let rec line_start index line =
    if line = 0 then index
    else
      match String.index_from_opt source index '\n' with
      | Some newline -> line_start (newline + 1) (line - 1)
      | None -> String.length source
  in
  let rec column index units =
    if units <= 0 || index >= String.length source then index
    else
      let byte = Char.code source.[index] in
      let width, code_units =
        if byte < 0x80 then (1, 1)
        else if byte < 0xe0 then (2, 1)
        else if byte < 0xf0 then (3, 1)
        else (4, 2)
      in
      column (index + width) (units - code_units)
  in
  column (line_start 0 line) character

(* The scoreboard: how often the goal display agrees with Agda's, and which
   holes only one of the two searches fills. *)
type tally = {
  mutable compared : int;
  mutable same_display : int;
  mutable ag2o_fills : int;
  mutable agda_fills : int;
  mutable only_ag2o : string list;
  mutable only_agda : string list;
}

let empty_tally () =
  {
    compared = 0;
    same_display = 0;
    ag2o_fills = 0;
    agda_fills = 0;
    only_ag2o = [];
    only_agda = [];
  }

let count_display tally ~same =
  tally.compared <- tally.compared + 1;
  if same then tally.same_display <- tally.same_display + 1

let count_auto tally ~name ~ag2o ~agda =
  if ag2o then tally.ag2o_fills <- tally.ag2o_fills + 1;
  if agda then tally.agda_fills <- tally.agda_fills + 1;
  if ag2o && not agda then tally.only_ag2o <- name :: tally.only_ag2o;
  if agda && not ag2o then tally.only_agda <- name :: tally.only_agda

let summary tally ~examples =
  let list title names =
    title ^ ":\n"
    ^ String.concat "" (List.rev_map (fun name -> "  " ^ name ^ "\n") names)
  in
  Printf.sprintf
    "examples: %d\n\
     holes compared with Agda 2.8.0: %d\n\
     goal and context displayed as Agda does: %d\n\
     holes auto fills, ag2o: %d\n\
     holes auto fills, Agda: %d\n\
     %s%s"
    examples tally.compared tally.same_display tally.ag2o_fills tally.agda_fills
    (list "filled only by ag2o" tally.only_ag2o)
    (list "filled only by Agda" tally.only_agda)
