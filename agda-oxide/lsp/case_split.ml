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
      let first = token_start tokens index - start
      and last = token_stop tokens index - start in
      String.sub written 0 first ^ "?"
      ^ String.sub written last (String.length written - last))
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

(* The clause whose right-hand side holds the goal, innermost first. *)
let find syntax (goal : Goals.goal) =
  let tokens = Parse.tokens syntax in
  let source = Lex.source tokens in
  let rec hole index =
    if index >= Lex.count tokens then None
    else if token_start tokens index = goal.start then Some index
    else hole (index + 1)
  in
  let clauses = List.rev (clauses_of (Parse.declarations syntax) []) in
  let holding =
    match hole 0 with
    | None -> None
    | Some hole ->
        List.fold_left
          (fun found (clause : Parse.clause) ->
            match (clause.rhs, found) with
            | Some rhs, _ when not (rhs.first <= hole && hole <= rhs.last) ->
                found
            | Some rhs, Some (_, (inner : Parse.expr))
              when inner.last - inner.first <= rhs.last - rhs.first ->
                found
            | Some rhs, _ -> Some (clause, rhs)
            | None, _ -> found)
          None clauses
  in
  match holding with
  | None ->
      Error "Case splitting needs a goal in the right-hand side of a clause"
  | Some (clause, rhs) ->
      let start = token_start tokens clause.lhs.first in
      let lhs_stop = token_stop tokens (lhs_last clause) in
      let rhs_start = token_start tokens rhs.first in
      let line = start - column source start in
      let indent =
        let before = text source ~start:line ~stop:start in
        if String.for_all (fun c -> c = ' ' || c = '\t') before then before
        else String.make (column source start) ' '
      in
      let arguments =
        match clause.lhs.form with
        | Parse.Raw_app (_ :: arguments) ->
            List.map
              (fun (argument : Parse.expr) ->
                ( token_start tokens argument.first - start,
                  token_stop tokens argument.last - start ))
              arguments
        | _ -> []
      in
      Ok
        {
          start;
          stop = token_stop tokens rhs.last;
          indent;
          written = text source ~start ~stop:lhs_stop;
          expanded =
            (match clause.lhs.form with
            | Parse.Ellipsis -> expansion tokens source clauses clause
            | _ -> None);
          middle = text source ~start:lhs_stop ~stop:rhs_start;
          rhs = rhs_text tokens source rhs;
          arguments;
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

let render_pattern ~position ?absurd { split; names } =
  let names =
    List.mapi
      (fun index name -> if Some index = absurd then "()" else name)
      names
  in
  match split.form with
  | Goals.Record_syntax ->
      "record { "
      ^ String.concat " ; "
          (List.map2
             (fun (field : Goals.field) name -> field.field_name ^ " = " ^ name)
             split.fields names)
      ^ " }"
  | Goals.Applied ->
      let parts = String.split_on_char '_' split.constructor in
      let holes = List.length parts - 1 in
      let operator =
        holes > 0 && holes = List.length names && split.constructor <> "_"
      in
      let text =
        if operator then
          let names = ref names in
          String.concat " "
            (List.concat
               (List.mapi
                  (fun index part ->
                    (if part = "" then [] else [ part ])
                    @
                    if index < holes then (
                      let name = List.hd !names in
                      names := List.tl !names;
                      [ name ])
                    else [])
                  parts))
        else String.concat " " (split.constructor :: names)
      in
      let parenthesized =
        match position with
        | Whole -> false
        | Operand -> operator
        | Argument -> names <> []
      in
      if parenthesized then "(" ^ text ^ ")" else text

(* The patterns of one split variable. Agda names a field of the variable's
   own datatype after the variable, and avoids the other variables' names
   and the names in scope. *)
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
      Ok
        (List.map
           (fun (split : Goals.split) ->
             let names =
               List.fold_left
                 (fun chosen (field : Goals.field) ->
                   let base =
                     if field.recursive then name else field.field_name
                   in
                   let taken =
                     others @ chosen
                     @
                     if field.shadows && not field.recursive then [ base ]
                     else []
                   in
                   chosen @ [ fresh taken base ])
                 [] split.fields
             in
             { split; names })
           splits)

type choice = {
  offset : int;
  width : int;
  position : position;
  pattern : pattern;
}

(* A left-hand side with each variable replaced by its chosen pattern, and
   the probed field, if any, by the absurd pattern. *)
let substitute lhs ?absurd choices =
  List.mapi (fun index choice -> (index, choice)) choices
  |> List.sort (fun (_, left) (_, right) -> compare right.offset left.offset)
  |> List.fold_left
       (fun lhs (index, { offset; width; position; pattern }) ->
         let absurd =
           match absurd with
           | Some (`Field (chosen, field)) when chosen = index -> Some field
           | _ -> None
         in
         String.sub lhs 0 offset
         ^ render_pattern ~position ?absurd pattern
         ^ String.sub lhs (offset + width) (String.length lhs - offset - width))
       lhs

let with_absurd_variable lhs = function
  | Some (`Variable (offset, width)) ->
      String.sub lhs 0 offset ^ "()"
      ^ String.sub lhs (offset + width) (String.length lhs - offset - width)
  | _ -> lhs

(* Every combination of the variables' patterns. *)
let rec combinations = function
  | [] -> [ [] ]
  | (offset, width, position, patterns) :: rest ->
      let tails = combinations rest in
      List.concat_map
        (fun pattern ->
          List.map
            (fun tail -> { offset; width; position; pattern } :: tail)
            tails)
        patterns

(* What can make a clause trivially empty: a new field, or another variable
   of the left-hand side, whose type may have no value. *)
let probes (goal : Goals.goal) lhs variables choices =
  let fields =
    List.concat
      (List.mapi
         (fun index { pattern; _ } ->
           List.concat
             (List.mapi
                (fun field (info : Goals.field) ->
                  if info.may_be_empty then [ `Field (index, field) ] else [])
                pattern.split.fields))
         choices)
  in
  let others =
    List.filter_map
      (fun (entry : Goals.entry) ->
        if
          entry.may_be_empty && (not entry.hidden)
          && not (List.mem entry.name variables)
        then
          Option.map
            (fun offset -> `Variable (offset, String.length entry.name))
            (occurrence lhs entry.name)
        else None)
      goal.context
  in
  fields @ others

let split ~(check @ local) syntax (goal : Goals.goal) variables =
  match find syntax goal with
  | Error message -> Error message
  | Ok clause -> (
      let removed = clause.stop - clause.start in
      let attempt text =
        match check ~start:clause.start ~removed text with
        | Ok () -> Ok (clause.start, removed, text)
        | Error (message, _) -> Error message
      in
      let lhs_for name =
        match (occurrence clause.written name, clause.expanded) with
        | Some _, _ | None, None -> clause.written
        | None, Some expanded -> expanded
      in
      let lhs =
        List.fold_left
          (fun lhs name ->
            if occurrence lhs name = None then lhs_for name else lhs)
          clause.written variables
      in
      let render ?absurd lhss =
        String.concat ("\n" ^ clause.indent)
          (List.mapi
             (fun index lhs ->
               match absurd with
               | Some (chosen, text) when chosen = index -> text
               | _ -> lhs ^ clause.middle ^ clause.rhs)
             lhss)
      in
      (* The index of the rendered clause that holds a byte offset. *)
      let owner lhss offset =
        let rec find index position = function
          | [] -> None
          | lhs :: rest ->
              let stop =
                position + String.length lhs
                + String.length clause.middle
                + String.length clause.rhs + 1
                + String.length clause.indent
              in
              if offset < stop then Some index else find (index + 1) stop rest
        in
        find 0 0 lhss
      in
      let hidden name =
        List.exists
          (fun (entry : Goals.entry) -> entry.name = name && entry.hidden)
          goal.context
      in
      match (variables, goal.arguments) with
      | [], [] -> Error "Nothing to split: the goal is not a function type"
      | [], arguments ->
          attempt
            (String.concat " " (clause.written :: arguments)
            ^ clause.middle ^ clause.rhs) [@nontail]
      | [ name ], _ when occurrence lhs name = None && hidden name -> (
          (* As Agda, a hidden variable the clause does not bind is brought
             into scope rather than split. *)
          let rec before count = function
            | [] -> count
            | (entry : Goals.entry) :: rest ->
                if entry.name = name then count
                else before (if entry.hidden then count else count + 1) rest
          in
          let before = before 0 goal.context in
          let insert =
            if before = 0 then
              match clause.arguments with
              | (first, _) :: _ -> Some (first - 1)
              | [] -> Some (String.length clause.written)
            else Option.map snd (List.nth_opt clause.arguments (before - 1))
          in
          match (insert, clause.expanded) with
          | Some offset, None ->
              let written = clause.written in
              attempt
                (String.sub written 0 offset
                ^ " {" ^ name ^ "}"
                ^ String.sub written offset (String.length written - offset)
                ^ clause.middle ^ clause.rhs) [@nontail]
          | _ ->
              Error
                ("Cannot split on " ^ name ^ ", which this clause does not bind")
          )
      | variables, _ -> (
          let splits =
            List.fold_left
              (fun splits name ->
                match splits with
                | Error _ as failure -> failure
                | Ok splits -> (
                    match (patterns goal name, occurrence lhs name) with
                    | Error message, _ -> Error message
                    | Ok patterns, Some offset ->
                        Ok
                          (splits
                          @ [
                              ( offset,
                                String.length name,
                                position lhs offset,
                                patterns );
                            ])
                    | Ok _, None ->
                        (* As Agda, a variable of the goal that no pattern
                           of the clause binds belongs to an enclosing
                           clause or module. *)
                        Error ("Cannot split on module parameter " ^ name)))
              (Ok []) variables
          in
          match splits with
          | Error message -> Error message
          | Ok splits -> (
              let candidates = combinations splits in
              if List.length candidates > max_clauses then
                Error "Case splitting would write more than 64 clauses"
              else
                let lhss =
                  List.map (fun choices -> substitute lhs choices) candidates
                in
                (* Drop each clause the checker rejects, as Agda omits
                   impossible cases; with none left, the first variable is
                   absurd. *)
                let rec settle remaining kept =
                  match kept with
                  | [] -> Error None
                  | _ -> (
                      match
                        check ~start:clause.start ~removed
                          (render (List.map snd kept))
                      with
                      | Ok () -> Ok kept
                      | Error (message, Some offset) when remaining > 0 -> (
                          match owner (List.map snd kept) offset with
                          | Some index ->
                              settle (remaining - 1)
                                (List.filteri
                                   (fun other _ -> other <> index)
                                   kept)
                          | None -> Error (Some message))
                      | Error (message, _) -> Error (Some message))
                in
                match settle max_clauses (List.combine candidates lhss) with
                | Error (Some message) -> Error message
                | Error None -> (
                    match splits with
                    | (offset, width, _, _) :: _ ->
                        attempt
                          (with_absurd_variable lhs
                             (Some (`Variable (offset, width)))) [@nontail]
                    | [] -> Error "Nothing to split")
                | Ok kept ->
                    (* Omit a clause that a probe shows empty, as Agda omits
                       a case whose telescope is empty, unless every case
                       is. *)
                    let lhss = List.map snd kept in
                    let probed index choices probe =
                      let absurd =
                        match probe with
                        | `Field _ -> substitute lhs choices ~absurd:probe
                        | `Variable _ ->
                            with_absurd_variable (substitute lhs choices)
                              (Some probe)
                      in
                      check ~start:clause.start ~removed
                        (render ~absurd:(index, absurd) lhss)
                      = Ok ()
                    in
                    let rec empty budget index choices = function
                      | [] -> (false, budget)
                      | _ when budget = 0 -> (false, budget)
                      | probe :: rest ->
                          if probed index choices probe then (true, budget - 1)
                          else empty (budget - 1) index choices rest
                    in
                    let rec filter budget index = function
                      | [] -> []
                      | ((choices, _) as candidate) :: rest ->
                          let dropped, budget =
                            empty budget index choices
                              (probes goal (substitute lhs choices) variables
                                 choices)
                          in
                          let rest = filter budget (index + 1) rest in
                          if dropped then rest else candidate :: rest
                    in
                    let filled = filter max_probes 0 kept in
                    let kept = if filled = [] then kept else filled in
                    Ok (clause.start, removed, render (List.map snd kept)))))
