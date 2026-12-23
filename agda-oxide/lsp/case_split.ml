(* Agda's case split (make-case) on the clause around a goal. The clause is
   found in the document's syntax; its left-hand side is copied once per
   combination of constructors of the split variables, and its right-hand
   side, with every goal written [?], follows each copy. *)

type clause = {
  start : int;  (** The first byte of the clause. *)
  stop : int;  (** The byte after its right-hand side. *)
  indent : string;
  written : string;  (** The left-hand side as written. *)
  expanded : string option;  (** With its ellipsis expanded, if it has one. *)
  middle : string;  (** From the left-hand side to the right-hand side. *)
  rhs : string;
  arguments : (int * int) list;
      (** The byte ranges in [written] of the top-level argument patterns. *)
}

let max_clauses = 64
let max_probes = 16

(* Every clause of the declarations, with the clauses of their [where]
   blocks, modules and blocks, in source order. *)
let rec clauses_of (declarations : Parse.declaration list) acc =
  List.fold_left
    (fun acc (declaration : Parse.declaration) ->
      match declaration.decl with
      | Parse.Clause clause -> (
          let acc = clause :: acc in
          match clause.where_ with
          | Some (Parse.Local_where body) -> clauses_of body acc
          | Some (Parse.Named_where { body; _ }) -> clauses_of body acc
          | None -> acc)
      | Parse.Module { body; _ } | Parse.Block (_, body) -> clauses_of body acc
      | _ -> acc)
    acc declarations

let token_start tokens index = (Lex.token tokens index).#start

let token_stop tokens index =
  let token = Lex.token tokens index in
  token.#start + token.#length

(* The text with [width] bytes at [offset] replaced. *)
let splice text ~offset ~width inserted =
  let rest = offset + width in
  String.sub text 0 offset ^ inserted
  ^ String.sub text rest (String.length text - rest)

let text source ~start ~stop =
  String.sub (Source.bytes source) start (stop - start)

(* The end of a clause's left-hand side: its last with-pattern, if any. *)
let lhs_last (clause : Parse.clause) =
  match List.rev clause.with_patterns with
  | last :: _ -> last.last
  | [] -> clause.lhs.last

let column source offset =
  let bytes = Source.bytes source in
  let rec back index =
    if index > 0 && bytes.[index - 1] <> '\n' then back (index - 1) else index
  in
  offset - back offset

(* The right-hand side with each goal in it written [?], as Agda writes the
   clauses it makes. *)
let rhs_text tokens source (rhs : Parse.expr) =
  let start = token_start tokens rhs.first in
  let rec holes index acc =
    if index > rhs.last then acc
    else
      holes (index + 1)
        (if Lex.kind tokens index = Lex.Hole then index :: acc else acc)
  in
  List.fold_left
    (fun written index ->
      let first = token_start tokens index and last = token_stop tokens index in
      splice written ~offset:(first - start) ~width:(last - first) "?")
    (text source ~start ~stop:(token_stop tokens rhs.last))
    (holes rhs.first [])

(* The ellipsis of a with-clause stands for the left-hand side, without
   with-patterns, of the nearest earlier clause that is not itself a
   with-clause continuation and has a [with]. *)
let expansion tokens source clauses (clause : Parse.clause) =
  let start = token_start tokens clause.lhs.first in
  let stop = token_stop tokens (lhs_last clause) in
  let parent =
    List.fold_left
      (fun found (other : Parse.clause) ->
        match other.lhs.form with
        | Parse.Ellipsis -> found
        | _ when other.withs <> [] && token_start tokens other.lhs.first < start
          ->
            Some other
        | _ -> found)
      None clauses
  in
  Option.map
    (fun (parent : Parse.clause) ->
      text source
        ~start:(token_start tokens parent.lhs.first)
        ~stop:(token_stop tokens parent.lhs.last)
      ^ text source ~start:(token_stop tokens clause.lhs.last) ~stop)
    parent

(* The innermost clause whose right-hand side holds a token, with that side. *)
let holding clauses token =
  let size (rhs : Parse.expr) = rhs.last - rhs.first in
  let inside (rhs : Parse.expr) = rhs.first <= token && token <= rhs.last in
  List.fold_left
    (fun found (clause : Parse.clause) ->
      match (clause.rhs, found) with
      | Some rhs, None when inside rhs -> Some (clause, rhs)
      | Some rhs, Some (_, inner) when inside rhs && size inner > size rhs ->
          Some (clause, rhs)
      | _ -> found)
    None clauses

(* What precedes a clause on its first line, as blanks. *)
let indentation source start =
  let width = column source start in
  let before = text source ~start:(start - width) ~stop:start in
  if String.for_all (fun c -> c = ' ' || c = '\t') before then before
  else String.make width ' '

(* The byte ranges of a clause's arguments, from the clause's start. *)
let argument_ranges tokens (clause : Parse.clause) ~start =
  match clause.lhs.form with
  | Parse.Raw_app (_ :: arguments) ->
      List.map
        (fun (argument : Parse.expr) ->
          ( token_start tokens argument.first - start,
            token_stop tokens argument.last - start ))
        arguments
  | _ -> []

(* The clause whose right-hand side holds the goal, innermost first. *)
let find syntax (goal : Goals.goal) =
  let tokens = Parse.tokens syntax in
  let source = Lex.source tokens in
  let rec goal_token index =
    if index >= Lex.count tokens then None
    else if token_start tokens index = goal.start then Some index
    else goal_token (index + 1)
  in
  let clauses = List.rev (clauses_of (Parse.declarations syntax) []) in
  match Option.bind (goal_token 0) (holding clauses) with
  | None ->
      Error "Case splitting needs a goal in the right-hand side of a clause"
  | Some (clause, rhs) ->
      let start = token_start tokens clause.lhs.first in
      let lhs_stop = token_stop tokens (lhs_last clause) in
      let expanded =
        match clause.lhs.form with
        | Parse.Ellipsis -> expansion tokens source clauses clause
        | _ -> None
      in
      Ok
        {
          start;
          stop = token_stop tokens rhs.last;
          indent = indentation source start;
          written = text source ~start ~stop:lhs_stop;
          expanded;
          middle =
            text source ~start:lhs_stop ~stop:(token_start tokens rhs.first);
          rhs = rhs_text tokens source rhs;
          arguments = argument_ranges tokens clause ~start;
        }

(* The byte offset of a variable in a left-hand side: a whole word between
   spaces, brackets and bars. A variable is never the function's name. *)
let occurrence lhs name =
  let length = String.length lhs and width = String.length name in
  let boundary offset =
    offset < 0 || offset >= length
    ||
    match lhs.[offset] with
    | ' ' | '\t' | '\n' | '(' | ')' | '{' | '}' | ';' | '|' -> true
    | _ -> false
  in
  let rec find offset =
    if offset + width > length then None
    else if
      String.sub lhs offset width = name
      && boundary (offset - 1)
      && boundary (offset + width)
    then Some offset
    else find (offset + 1)
  in
  find 0

(* Where a pattern stands: the whole of a braced, named or with-pattern,
   which needs no parentheses; the first operand of an operator's left-hand
   side, where only an operator pattern needs them; or an argument, where
   any pattern with fields needs them. *)
type position = Whole | Operand | Argument

let position lhs offset =
  let rec back index =
    if index > 0 && (lhs.[index - 1] = ' ' || lhs.[index - 1] = '\t') then
      back (index - 1)
    else index
  in
  let index = back offset in
  if index = 0 then Operand
  else if
    (match lhs.[index - 1] with '{' | '|' | '=' -> true | _ -> false)
    || (index >= 3 && String.sub lhs (index - 3) 3 = "⦃")
  then Whole
  else Argument

let subscript number =
  String.concat ""
    (List.map
       (fun digit ->
         Printf.sprintf "\xe2\x82%c"
           (Char.chr (0x80 + Char.code digit - Char.code '0')))
       (List.of_seq (String.to_seq (string_of_int number))))

let fresh taken base =
  let base = if base = "" || base = "_" then "x" else base in
  let rec choose suffix =
    let candidate = base ^ subscript suffix in
    if List.mem candidate taken then choose (suffix + 1) else candidate
  in
  if List.mem base taken then choose 1 else base

(* One constructor pattern of a split variable, with the names of its
   fields. *)
type pattern = { split : Goals.split; names : string list }

(* A constructor applied to its fields, in the operator's own syntax when it
   has one hole per field, and whether it is an operator pattern. *)
let applied constructor names =
  let parts = String.split_on_char '_' constructor in
  let holes = List.length parts - 1 in
  let operator = holes > 0 && holes = List.length names && constructor <> "_" in
  let words =
    if operator then
      List.mapi
        (fun index part ->
          (if part = "" then [] else [ part ])
          @ if index < holes then [ List.nth names index ] else [])
        parts
      |> List.concat
    else constructor :: names
  in
  (String.concat " " words, operator)

(* With [absurd], the field of that index is written [()]. *)
let render_pattern ~position ?absurd { split; names } =
  let names =
    List.mapi
      (fun index name -> if Some index = absurd then "()" else name)
      names
  in
  match split.form with
  | Goals.Record_syntax ->
      let assignment (field : Goals.field) name =
        field.field_name ^ " = " ^ name
      in
      "record { "
      ^ String.concat " ; " (List.map2 assignment split.fields names)
      ^ " }"
  | Goals.Applied ->
      let text, operator = applied split.constructor names in
      let parenthesized =
        match position with
        | Whole -> false
        | Operand -> operator
        | Argument -> names <> []
      in
      if parenthesized then "(" ^ text ^ ")" else text

(* A constructor's pattern for the variable [name]. Agda names a field of the
   variable's own datatype after the variable, and avoids the names of the
   [others] in scope. *)
let pattern_of ~others name (split : Goals.split) =
  let choose chosen (field : Goals.field) =
    let base = if field.recursive then name else field.field_name in
    let shadowed =
      if field.shadows && not field.recursive then [ base ] else []
    in
    chosen @ [ fresh (others @ chosen @ shadowed) base ]
  in
  { split; names = List.fold_left choose [] split.fields }

(* The patterns of one split variable. *)
let patterns (goal : Goals.goal) name =
  match
    List.find_opt
      (fun (entry : Goals.entry) -> entry.name = name)
      (List.rev goal.context)
  with
  | None -> Error ("Not a variable: " ^ name)
  | Some { constructors = None; type_; _ } ->
      Error ("Cannot split on " ^ name ^ " : " ^ type_.text)
  | Some { constructors = Some splits; _ } ->
      let others =
        List.filter_map
          (fun (entry : Goals.entry) ->
            if entry.name = name then None else Some entry.name)
          goal.context
      in
      Ok (List.map (pattern_of ~others name) splits)

(* A split variable where a left-hand side writes it. *)
type target = { offset : int; width : int; position : position }
type choice = { target : target; pattern : pattern }

(* A left-hand side with each variable replaced by its chosen pattern, and
   the field of the [absurd] choice and index, if any, by the absurd
   pattern. *)
let substitute lhs ?absurd choices =
  List.mapi (fun index choice -> (index, choice)) choices
  |> List.sort (fun (_, left) (_, right) ->
         compare right.target.offset left.target.offset)
  |> List.fold_left
       (fun lhs (index, { target = { offset; width; position }; pattern }) ->
         let absurd =
           match absurd with
           | Some (chosen, field) when chosen = index -> Some field
           | _ -> None
         in
         splice lhs ~offset ~width (render_pattern ~position ?absurd pattern))
       lhs

(* Every combination of the variables' patterns. *)
let rec combinations = function
  | [] -> [ [] ]
  | (target, patterns) :: rest ->
      let tails = combinations rest in
      List.concat_map
        (fun pattern ->
          List.map (fun tail -> { target; pattern } :: tail) tails)
        patterns

(* What can make a clause trivially empty: a new field, or another variable
   of the left-hand side, whose type may have no value. *)
type probe =
  | Field of { choice : int; field : int }
  | Variable of { offset : int; width : int }

let probes (goal : Goals.goal) lhs variables choices =
  let fields_of choice { pattern; _ } =
    List.mapi
      (fun field (info : Goals.field) ->
        if info.may_be_empty then [ Field { choice; field } ] else [])
      pattern.split.fields
    |> List.concat
  in
  let variable (entry : Goals.entry) =
    if
      entry.may_be_empty && (not entry.hidden)
      && not (List.mem entry.name variables)
    then
      Option.map
        (fun offset -> Variable { offset; width = String.length entry.name })
        (occurrence lhs entry.name)
    else None
  in
  List.concat (List.mapi fields_of choices)
  @ List.filter_map variable goal.context

(* One clause of a split: the pattern chosen for each variable, and the
   left-hand side they give. *)
type candidate = { choices : choice list; lhs : string }

(* The left-hand side of a candidate with the absurd pattern at a probe. *)
let absurd_lhs ~original { choices; lhs } = function
  | Field { choice; field } ->
      substitute original choices ~absurd:(choice, field)
  | Variable { offset; width } -> splice lhs ~offset ~width "()"

(* {1 Rewriting the clause} *)

let with_rhs clause lhs = lhs ^ clause.middle ^ clause.rhs
let join clause texts = String.concat ("\n" ^ clause.indent) texts

let check_clause ~(check @ local) clause text =
  check ~start:clause.start ~removed:(clause.stop - clause.start) text

let edit clause text = (clause.start, clause.stop - clause.start, text)

let checked_edit ~(check @ local) clause text =
  match check_clause ~check clause text with
  | Ok () -> Ok (edit clause text)
  | Error (message, _) -> Error message

(* The left-hand side that binds the variables: the ellipsis is expanded when
   only what it stands for binds one. *)
let binding_lhs clause variables =
  List.fold_left
    (fun lhs name ->
      if occurrence lhs name <> None then lhs
      else
        match (occurrence clause.written name, clause.expanded) with
        | None, Some expanded -> expanded
        | _ -> clause.written)
    clause.written variables

let is_hidden (goal : Goals.goal) name =
  List.exists
    (fun (entry : Goals.entry) -> entry.name = name && entry.hidden)
    goal.context

(* As Agda, a hidden variable the clause does not bind is brought into scope
   rather than split: [{name}] follows the arguments for the visible
   variables before it. *)
let bring_into_scope ~(check @ local) clause (goal : Goals.goal) name =
  let rec visible_before count = function
    | [] -> count
    | (entry : Goals.entry) :: rest ->
        if entry.name = name then count
        else visible_before (if entry.hidden then count else count + 1) rest
  in
  let insertion =
    match (visible_before 0 goal.context, clause.arguments) with
    | 0, (first, _) :: _ -> Some (first - 1)
    | 0, [] -> Some (String.length clause.written)
    | count, arguments -> Option.map snd (List.nth_opt arguments (count - 1))
  in
  match (insertion, clause.expanded) with
  | Some offset, None ->
      splice clause.written ~offset ~width:0 (" {" ^ name ^ "}")
      |> with_rhs clause |> checked_edit ~check clause
  | _ -> Error ("Cannot split on " ^ name ^ ", which this clause does not bind")

(* Each split variable with its patterns, in the order given. *)
let rec targets goal lhs = function
  | [] -> Ok []
  | name :: rest -> (
      match (patterns goal name, occurrence lhs name) with
      | Error message, _ -> Error message
      | Ok _, None ->
          (* As Agda, a variable of the goal that no pattern of the clause
             binds belongs to an enclosing clause or module. *)
          Error ("Cannot split on module parameter " ^ name)
      | Ok patterns, Some offset ->
          let target =
            {
              offset;
              width = String.length name;
              position = position lhs offset;
            }
          in
          Result.map
            (fun targets -> (target, patterns) :: targets)
            (targets goal lhs rest))

(* The index of the clause that holds a byte offset of the joined texts. *)
let owner clause texts offset =
  let separator = 1 + String.length clause.indent in
  let rec find index position = function
    | [] -> None
    | text :: rest ->
        let stop = position + String.length text + separator in
        if offset < stop then Some index else find (index + 1) stop rest
  in
  find 0 0 texts

let clause_texts clause candidates =
  List.map (fun candidate -> with_rhs clause candidate.lhs) candidates

(* Drop each clause the checker rejects, as Agda omits impossible cases. *)
let rec drop_rejected ~(check @ local) ~remaining clause = function
  | [] -> Ok []
  | candidates -> (
      let texts = clause_texts clause candidates in
      match check_clause ~check clause (join clause texts) with
      | Ok () -> Ok candidates
      | Error (message, offset) -> (
          match Option.bind offset (owner clause texts) with
          | Some rejected when remaining > 0 ->
              List.filteri (fun index _ -> index <> rejected) candidates
              |> drop_rejected ~check ~remaining:(remaining - 1) clause
          | _ -> Error message))

(* Whether one of the probes shows a clause empty, and the budget left. *)
let rec shown_empty ~budget (accepts @ local) = function
  | [] -> (false, budget)
  | _ when budget = 0 -> (false, budget)
  | probe :: rest ->
      if accepts probe then (true, budget - 1)
      else shown_empty ~budget:(budget - 1) accepts rest

(* Omit a clause that a probe shows empty, as Agda omits a case whose
   telescope is empty, unless every case is. *)
let drop_empty ~(check @ local) clause goal ~original variables candidates =
  let texts = clause_texts clause candidates in
  let rec keep ~budget index = function
    | [] -> []
    | candidate :: rest ->
        let accepts probe =
          let absurd = absurd_lhs ~original candidate probe in
          let texts =
            List.mapi
              (fun other text -> if other = index then absurd else text)
              texts
          in
          check_clause ~check clause (join clause texts) = Ok ()
        in
        let empty, budget =
          shown_empty ~budget accepts
            (probes goal candidate.lhs variables candidate.choices)
        in
        let rest = keep ~budget (index + 1) rest in
        if empty then rest else candidate :: rest
  in
  match keep ~budget:max_probes 0 candidates with
  | [] -> candidates
  | kept -> kept

(* One clause per combination of the variables' patterns. When the checker
   rejects them all, the first variable is absurd. *)
let split_variables ~(check @ local) clause goal lhs variables =
  match targets goal lhs variables with
  | Error message -> Error message
  | Ok [] -> Error "Nothing to split"
  | Ok (({ offset; width; _ }, _) :: _ as targets) -> (
      let combinations = combinations targets in
      if List.length combinations > max_clauses then
        Error "Case splitting would write more than 64 clauses"
      else
        let candidates =
          List.map
            (fun choices -> { choices; lhs = substitute lhs choices })
            combinations
        in
        match drop_rejected ~check ~remaining:max_clauses clause candidates with
        | Error message -> Error message
        | Ok [] -> checked_edit ~check clause (splice lhs ~offset ~width "()")
        | Ok accepted ->
            let kept =
              drop_empty ~check clause goal ~original:lhs variables accepted
            in
            Ok (edit clause (join clause (clause_texts clause kept))))

let split ~(check @ local) syntax (goal : Goals.goal) variables =
  match find syntax goal with
  | Error message -> Error message
  | Ok clause -> (
      let lhs = binding_lhs clause variables in
      match (variables, goal.arguments) with
      | [], [] -> Error "Nothing to split: the goal is not a function type"
      | [], arguments ->
          String.concat " " (clause.written :: arguments)
          |> with_rhs clause |> checked_edit ~check clause
      | [ name ], _ when occurrence lhs name = None && is_hidden goal name ->
          bring_into_scope ~check clause goal name
      | variables, _ -> split_variables ~check clause goal lhs variables)
