type error = string

let ( let+ ) result f = Result.map f result

(* {1 Managed blocks} *)

let begin_prefix comment = comment ^ " >>> ag2o editor setup"
let end_prefix comment = comment ^ " <<< ag2o editor setup"

let begin_line comment =
  begin_prefix comment ^ ": managed by `ag2o editor setup`; edits are replaced"

let end_line comment = end_prefix comment ^ " <<<"

(* Each line as its start, the end of its content and the start of the next
   line. *)
let line_spans text =
  let length = String.length text in
  let rec spans start found =
    if start >= length then List.rev found
    else
      match String.index_from_opt text start '\n' with
      | Some stop -> spans (stop + 1) ((start, stop, stop + 1) :: found)
      | None -> List.rev ((start, length, length) :: found)
  in
  spans 0 []

type located = { first : int; body_start : int; body_stop : int; last : int }

let locate ~comment text =
  let marker prefix (start, stop, _) =
    String.starts_with ~prefix
      (String.trim (String.sub text start (stop - start)))
  in
  let opening = marker (begin_prefix comment)
  and closing = marker (end_prefix comment) in
  let rec scan spans found opened =
    match (spans, opened) with
    | [], None -> Ok found
    | [], Some _ -> Error "a managed block has no end marker"
    | ((start, _, next) as span) :: rest, None ->
        if opening span then
          if Option.is_some found then
            Error "the file has more than one managed block"
          else scan rest found (Some (start, next))
        else if closing span then Error "an end marker has no begin marker"
        else scan rest found None
    | ((start, _, next) as span) :: rest, Some (first, body_start) ->
        if closing span then
          scan rest
            (Some { first; body_start; body_stop = start; last = next })
            None
        else if opening span then Error "managed blocks cannot nest"
        else scan rest found opened
  in
  scan (line_spans text) None None

let render_block ~comment body =
  let body =
    if body = "" || String.ends_with ~suffix:"\n" body then body
    else body ^ "\n"
  in
  begin_line comment ^ "\n" ^ body ^ end_line comment ^ "\n"

let suffix text start = String.sub text start (String.length text - start)

let set_block ~comment ~body text =
  let+ located = locate ~comment text in
  let block = render_block ~comment body in
  match located with
  | Some { first; last; _ } ->
      String.sub text 0 first ^ block ^ suffix text last
  | None ->
      if text = "" then block
      else if String.ends_with ~suffix:"\n" text then text ^ "\n" ^ block
      else text ^ "\n\n" ^ block

let remove_block ~comment text =
  let+ located = locate ~comment text in
  match located with
  | None -> text
  | Some { first; last; _ } ->
      let before = String.sub text 0 first and after = suffix text last in
      let before =
        if after = "" && String.ends_with ~suffix:"\n\n" before then
          String.sub before 0 (String.length before - 1)
        else if after = "" && before = "\n" then ""
        else before
      in
      before ^ after

let block ~comment text =
  let+ located = locate ~comment text in
  Option.map
    (fun { body_start; body_stop; _ } ->
      String.sub text body_start (body_stop - body_start))
    located

(* {1 JSON with comments} *)

exception Malformed of string

let maximum_depth = 64

let skip_trivia text position =
  let length = String.length text in
  let rec skip i =
    if i >= length then i
    else
      match text.[i] with
      | ' ' | '\t' | '\r' | '\n' -> skip (i + 1)
      | '/' when i + 1 < length && text.[i + 1] = '/' -> (
          match String.index_from_opt text i '\n' with
          | Some stop -> skip (stop + 1)
          | None -> length)
      | '/' when i + 1 < length && text.[i + 1] = '*' ->
          let rec close j =
            if j + 1 >= length then raise (Malformed "unterminated comment")
            else if text.[j] = '*' && text.[j + 1] = '/' then j + 2
            else close (j + 1)
          in
          skip (close (i + 2))
      | _ -> i
  in
  skip position

let character text i =
  if i < String.length text then text.[i]
  else raise (Malformed "unexpected end of the settings")

(* The offset after the closing quote of the string that starts at [i]. *)
let string_end text i =
  let rec scan j =
    match character text j with
    | '\\' -> scan (j + 2)
    | '"' -> j + 1
    | '\n' -> raise (Malformed "unterminated string")
    | _ -> scan (j + 1)
  in
  scan (i + 1)

type member = {
  key : string;
  key_start : int;
  value_start : int;
  value_stop : int;
  comma : int option;  (** The comma after the value. *)
}

let rec value_end text i depth =
  if depth > maximum_depth then raise (Malformed "settings nest too deeply");
  match character text i with
  | '"' -> string_end text i
  | '{' -> snd (object_members text i (depth + 1)) + 1
  | '[' -> array_end text i (depth + 1)
  | _ ->
      let rec scan j =
        if j >= String.length text then j
        else
          match text.[j] with
          | ',' | '}' | ']' | ' ' | '\t' | '\r' | '\n' | '/' -> j
          | _ -> scan (j + 1)
      in
      let stop = scan i in
      if stop = i then raise (Malformed "expected a value") else stop

and array_end text i depth =
  let rec items j =
    let j = skip_trivia text j in
    if character text j = ']' then j + 1
    else
      let k = skip_trivia text (value_end text j depth) in
      match character text k with
      | ',' -> items (k + 1)
      | ']' -> k + 1
      | _ -> raise (Malformed "expected ',' or ']'")
  in
  items (i + 1)

(* The members of the object that opens at [i], and its closing brace. *)
and object_members text i depth =
  let rec members j found =
    let j = skip_trivia text j in
    match character text j with
    | '}' -> (List.rev found, j)
    | '"' -> (
        let key_stop = string_end text j in
        let key = String.sub text (j + 1) (key_stop - j - 2) in
        let colon = skip_trivia text key_stop in
        if character text colon <> ':' then raise (Malformed "expected ':'");
        let value_start = skip_trivia text (colon + 1) in
        let value_stop = value_end text value_start depth in
        let member comma =
          { key; key_start = j; value_start; value_stop; comma }
        in
        let k = skip_trivia text value_stop in
        match character text k with
        | ',' -> members (k + 1) (member (Some k) :: found)
        | '}' -> (List.rev (member None :: found), k)
        | _ -> raise (Malformed "expected ',' or '}'"))
    | _ -> raise (Malformed "expected a member name")
  in
  members (i + 1) []

(* The top-level object, or [None] for a blank file. *)
let root text =
  let start = skip_trivia text 0 in
  if start >= String.length text then None
  else if text.[start] <> '{' then
    raise (Malformed "the settings are not a JSON object")
  else
    let stop = value_end text start 0 in
    if skip_trivia text stop < String.length text then
      raise (Malformed "unexpected text after the settings object");
    Some start

let guarded operation =
  match operation () with
  | result -> result
  | exception Malformed message -> Error ("malformed JSON: " ^ message)

(* VS Code reads the last of duplicate members. *)
let find_member members key =
  List.find_opt (fun member -> String.equal member.key key) (List.rev members)

let json_member text ~path =
  guarded @@ fun () ->
  let rec find start = function
    | [] -> None
    | key :: rest -> (
        let members, _ = object_members text start 1 in
        match (find_member members key, rest) with
        | None, _ -> None
        | Some member, [] ->
            Some
              (String.sub text member.value_start
                 (member.value_stop - member.value_start))
        | Some member, _ :: _ ->
            if text.[member.value_start] = '{' then find member.value_start rest
            else None)
  in
  Ok (match root text with None -> None | Some start -> find start path)

let line_indentation text offset =
  let line_start =
    match String.rindex_from_opt text (max 0 (offset - 1)) '\n' with
    | Some newline when offset > 0 -> newline + 1
    | _ -> 0
  in
  let rec stop i =
    if i < String.length text && (text.[i] = ' ' || text.[i] = '\t') then
      stop (i + 1)
    else i
  in
  String.sub text line_start (stop line_start - line_start)

let quote key = "\"" ^ key ^ "\""

let rec render_member ~indent keys value =
  match keys with
  | [] -> value
  | [ key ] -> quote key ^ ": " ^ value
  | key :: rest ->
      let inner = indent ^ "  " in
      quote key ^ ": {\n" ^ inner
      ^ render_member ~indent:inner rest value
      ^ "\n" ^ indent ^ "}"

let splice text ~start ~stop insertion =
  String.sub text 0 start ^ insertion ^ suffix text stop

let blank text start stop =
  String.trim (String.sub text start (stop - start)) = ""

let insert text ~open_ ~close members keys value =
  let outer = line_indentation text open_ in
  match List.rev members with
  | [] ->
      let indent = outer ^ "  " in
      let member = render_member ~indent keys value in
      if blank text (open_ + 1) close then
        splice text ~start:(open_ + 1) ~stop:close
          ("\n" ^ indent ^ member ^ "\n" ^ outer)
      else
        splice text ~start:(open_ + 1) ~stop:(open_ + 1) ("\n" ^ indent ^ member)
  | last :: _ -> (
      let indent =
        let own = line_indentation text last.key_start in
        if String.length own > String.length outer then own else outer ^ "  "
      in
      let member = render_member ~indent keys value in
      match last.comma with
      | Some comma ->
          splice text ~start:(comma + 1) ~stop:(comma + 1)
            ("\n" ^ indent ^ member ^ ",")
      | None ->
          splice text ~start:last.value_stop ~stop:last.value_stop
            (",\n" ^ indent ^ member))

let set_json_member text ~path ~value =
  if path = [] then invalid_arg "Config_text.set_json_member: empty path";
  guarded @@ fun () ->
  let rec set open_ keys =
    let members, close = object_members text open_ 1 in
    match keys with
    | [] -> assert false
    | key :: rest -> (
        match (find_member members key, rest) with
        | None, _ -> Ok (insert text ~open_ ~close members keys value)
        | Some member, [] ->
            Ok
              (splice text ~start:member.value_start ~stop:member.value_stop
                 value)
        | Some member, _ :: _ ->
            if text.[member.value_start] = '{' then set member.value_start rest
            else
              Error (String.concat "." path ^ ": " ^ key ^ " is not an object"))
  in
  match root text with
  | Some start -> set start path
  | None -> Ok ("{\n  " ^ render_member ~indent:"  " path value ^ "\n}\n")

let skip_space text i =
  let rec skip j =
    if j < String.length text && String.contains " \t\r\n" text.[j] then
      skip (j + 1)
    else j
  in
  skip i

let remove text ~open_ ~close members member =
  let rec neighbours previous = function
    | [] -> (previous, None)
    | candidate :: rest when candidate == member ->
        (previous, match rest with next :: _ -> Some next | [] -> None)
    | candidate :: rest -> neighbours (Some candidate) rest
  in
  match neighbours None members with
  | _, Some _ ->
      let comma = Option.get member.comma in
      splice text ~start:member.key_start ~stop:(skip_space text (comma + 1)) ""
  | Some previous, None ->
      let stop = Option.value member.comma ~default:member.value_stop in
      splice text ~start:previous.value_stop ~stop ""
  | None, None ->
      let stop =
        match member.comma with
        | Some comma -> comma + 1
        | None -> member.value_stop
      in
      let text = splice text ~start:member.key_start ~stop "" in
      let close = close - (stop - member.key_start) in
      if blank text (open_ + 1) close then
        splice text ~start:(open_ + 1) ~stop:close ""
      else text

let remove_json_member text ~path =
  guarded @@ fun () ->
  let rec find open_ = function
    | [] -> Ok text
    | key :: rest -> (
        let members, close = object_members text open_ 1 in
        match (find_member members key, rest) with
        | None, _ -> Ok text
        | Some member, [] -> Ok (remove text ~open_ ~close members member)
        | Some member, _ :: _ ->
            if text.[member.value_start] = '{' then find member.value_start rest
            else Ok text)
  in
  match root text with None -> Ok text | Some start -> find start path
