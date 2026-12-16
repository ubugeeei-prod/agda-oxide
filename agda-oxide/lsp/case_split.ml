(* Agda's case split (make-case) on the clause around a goal, as text: the
   clause's left-hand side is copied once per combination of constructors
   of the split variables, each with a new goal. *)

type clause = {
  start : int;  (** The first byte of the clause's left-hand side. *)
  indent : string;
  lhs : string;
}

let max_clauses = 64

(* The clause whose whole right-hand side is the goal, on one line, with no
   continuation such as a [where] block below it. *)
let clause source (goal : Goals.goal) =
  let text = Source.bytes source in
  let length = String.length text in
  let line =
    match String.rindex_from_opt text (max 0 (goal.start - 1)) '\n' with
    | Some newline when goal.start > 0 -> newline + 1
    | Some _ | None -> 0
  in
  let rec indentation offset =
    if offset < goal.start && (text.[offset] = ' ' || text.[offset] = '\t') then
      indentation (offset + 1)
    else offset
  in
  let first = indentation line in
  let before = String.sub text first (goal.start - first) in
  let rest_of_line =
    let stop = goal.start + goal.length in
    match String.index_from_opt text stop '\n' with
    | Some newline -> (String.sub text stop (newline - stop), newline + 1)
    | None -> (String.sub text stop (length - stop), length)
  in
  let continues =
    let _, next = rest_of_line in
    let rec blank offset =
      if offset >= length then false
      else
        match text.[offset] with
        | ' ' | '\t' -> blank (offset + 1)
        | '\n' | '\r' -> false
        | _ -> offset - next > first - line
    in
    blank next
  in
  let trimmed = String.trim before in
  if
    String.ends_with ~suffix:"=" trimmed
    && String.trim (fst rest_of_line) = ""
    && not continues
  then
    Ok
      {
        start = first;
        indent = String.sub text line (first - line);
        lhs = String.trim (String.sub trimmed 0 (String.length trimmed - 1));
      }
  else
    Error
      "Case splitting needs a goal that is the whole right-hand side of a \
       one-line clause"

(* The byte offset of a variable in a left-hand side: a whole word between
   spaces and brackets, after the function's name. *)
let occurrence lhs name =
  let length = String.length lhs and width = String.length name in
  let boundary offset =
    offset < 0 || offset >= length
    ||
    match lhs.[offset] with
    | ' ' | '\t' | '(' | ')' | '{' | '}' | ';' -> true
    | _ -> false
  in
  let rec find offset =
    if offset + width > length then None
    else if
      String.sub lhs offset width = name
      && boundary (offset - 1)
      && boundary (offset + width)
      && offset > 0
    then Some offset
    else find (offset + 1)
  in
  find 0

(* A constructor pattern: an operator in mixfix form when its holes match
   its explicit fields, parenthesized when it has fields. *)
let pattern constructor fields =
  let parts = String.split_on_char '_' constructor in
  let holes = List.length parts - 1 in
  let text =
    if holes > 0 && holes = List.length fields && constructor <> "_" then
      let fields = ref fields in
      String.concat " "
        (List.concat
           (List.mapi
              (fun index part ->
                (if part = "" then [] else [ part ])
                @
                if index < holes then (
                  let field = List.hd !fields in
                  fields := List.tl !fields;
                  [ field ])
                else [])
              parts))
    else String.concat " " (constructor :: fields)
  in
  if fields = [] then text else "(" ^ text ^ ")"

let fresh names base =
  let base = if base = "" || base = "_" then "x" else base in
  let subscript number =
    String.concat ""
      (List.map
         (fun digit ->
           Printf.sprintf "\xe2\x82%c"
             (Char.chr (0x80 + Char.code digit - Char.code '0')))
         (List.of_seq (String.to_seq (string_of_int number))))
  in
  let rec choose suffix =
    let candidate = base ^ subscript suffix in
    if List.mem candidate names then choose (suffix + 1) else candidate
  in
  if List.mem base names then choose 1 else base

(* The patterns of one split variable, with field names that no other
   variable of the goal's context has. *)
let patterns (goal : Goals.goal) name =
  let entry =
    List.find_opt
      (fun (entry : Goals.entry) -> entry.name = name)
      (List.rev goal.context)
  in
  match entry with
  | None -> Error ("Not a variable: " ^ name)
  | Some { constructors = None; type_; _ } ->
      Error ("Cannot split on " ^ name ^ " : " ^ type_.text)
  | Some { constructors = Some constructors; _ } ->
      let taken =
        List.filter_map
          (fun (entry : Goals.entry) ->
            if entry.name = name then None else Some entry.name)
          goal.context
      in
      Ok
        (List.map
           (fun (constructor, fields) ->
             let fields =
               List.fold_left
                 (fun chosen field -> chosen @ [ fresh (taken @ chosen) field ])
                 [] fields
             in
             pattern constructor fields)
           constructors)

(* Every combination of the variables' patterns, as left-hand sides. *)
let combinations lhs splits =
  let substitute lhs choices =
    (* Replace from the right, so earlier offsets stay valid. *)
    List.sort (fun (left, _, _) (right, _, _) -> compare right left) choices
    |> List.fold_left
         (fun lhs (offset, width, text) ->
           String.sub lhs 0 offset ^ text
           ^ String.sub lhs (offset + width) (String.length lhs - offset - width))
         lhs
  in
  let rec expand = function
    | [] -> [ [] ]
    | (offset, width, patterns) :: rest ->
        let tails = expand rest in
        List.concat_map
          (fun pattern ->
            List.map (fun tail -> (offset, width, pattern) :: tail) tails)
          patterns
  in
  List.map (substitute lhs) (expand splits)

let render clause lhss =
  String.concat ("\n" ^ clause.indent) (List.map (fun lhs -> lhs ^ " = ?") lhss)

(* Each split variable's offset in the left-hand side, width, and patterns. *)
let splits clause goal variables =
  List.fold_left
    (fun splits name ->
      match splits with
      | Error _ as failure -> failure
      | Ok splits -> (
          match (patterns goal name, occurrence clause.lhs name) with
          | Error message, _ -> Error message
          | Ok patterns, Some offset ->
              Ok (splits @ [ (offset, String.length name, patterns) ])
          | Ok _, None ->
              Error
                ("Cannot split on " ^ name ^ ", which this clause does not bind")
          ))
    (Ok []) variables

(* The absurd clause: the first variable replaced by [()]. *)
let absurd clause = function
  | (offset, width, _) :: _ ->
      Some
        (String.sub clause.lhs 0 offset
        ^ "()"
        ^ String.sub clause.lhs (offset + width)
            (String.length clause.lhs - offset - width))
  | [] -> None

(* The index of the rendered clause that holds a byte offset. *)
let owner clause lhss offset =
  let rec find index position = function
    | [] -> None
    | lhs :: rest ->
        let stop =
          position + String.length lhs + 5 + String.length clause.indent
        in
        if offset < stop then Some index else find (index + 1) stop rest
  in
  find 0 0 lhss

let split ~(check @ local) source (goal : Goals.goal) variables =
  match clause source goal with
  | Error message -> Error message
  | Ok clause -> (
      let removed = goal.start + goal.length - clause.start in
      let attempt text =
        match check ~start:clause.start ~removed text with
        | Ok () -> Ok (clause.start, removed, text)
        | Error (message, _) -> Error message
      in
      match (variables, goal.arguments) with
      | [], [] -> Error "Nothing to split: the goal is not a function type"
      | [], arguments ->
          attempt
            (String.concat " " (clause.lhs :: arguments) ^ " = ?") [@nontail]
      | variables, _ -> (
          match splits clause goal variables with
          | Error message -> Error message
          | Ok splits ->
              let lhss = combinations clause.lhs splits in
              if List.length lhss > max_clauses then
                Error "Case splitting would write more than 64 clauses"
              else
                (* Drop each clause the checker rejects, as Agda omits
                   impossible cases; with none left, the first variable is
                   absurd. *)
                let rec settle remaining lhss =
                  match lhss with
                  | [] -> (
                      match absurd clause splits with
                      | Some text -> attempt text [@nontail]
                      | None -> Error "Nothing to split")
                  | _ -> (
                      let text = render clause lhss in
                      match check ~start:clause.start ~removed text with
                      | Ok () -> Ok (clause.start, removed, text)
                      | Error (message, Some offset) when remaining > 0 -> (
                          match owner clause lhss offset with
                          | Some index ->
                              settle (remaining - 1)
                                (List.filteri
                                   (fun other _ -> other <> index)
                                   lhss)
                          | None -> Error message)
                      | Error (message, _) -> Error message)
                in
                settle max_clauses lhss [@nontail]))
