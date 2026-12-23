(* Literate sources: which lines are code, and the tokens that keep the prose
   between them. *)

let spells_at = Tokens.spells_at

type layer = Prose | Code | Foreign

exception Malformed

let is_blank byte = byte = ' ' || byte = '\t'

let rec skip_blanks bytes index stop =
  if index < stop && is_blank bytes.[index] then
    skip_blanks bytes (index + 1) stop
  else index

let rec trim_blanks bytes start stop =
  if stop > start && is_blank bytes.[stop - 1] then
    trim_blanks bytes start (stop - 1)
  else stop

(* {2 Formats}

   A format gives the layer after the line from [start] to [stop], from the
   layer before it. *)

(* Agda accepts a Markdown opener at the end of a prose line. The closing
   delimiter, including the one for a non-Agda block, must stand alone. *)
let markdown bytes layer start stop =
  let stop = trim_blanks bytes start stop in
  let first = skip_blanks bytes start stop in
  let begins marker = spells_at bytes stop first marker in
  let ends marker =
    let index = stop - String.length marker in
    index >= first && spells_at bytes stop index marker
  in
  let rec is_language index =
    index = stop
    ||
    match bytes.[index] with
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '-' -> is_language (index + 1)
    | _ -> false
  in
  match layer with
  | Code | Foreign -> if stop - first = 3 && begins "```" then Prose else layer
  | Prose ->
      if begins "````" then raise Malformed
      else if ends "```" || ends "```agda" then
        (* Tildes are prose. Agda and Mikan disagree when a backtick
           opener follows them on the same line. *)
        if begins "~~~" then raise Malformed else Code
      else if begins "```" then
        if is_language (first + 3) then Foreign else raise Malformed
      else Prose

(* Ignore an unescaped percent and the rest of its line. A backslash
   consumes the next character unless it opens the code environment. *)
let latex bytes layer start stop =
  let rec prose index =
    if index >= stop then Prose
    else
      match bytes.[index] with
      | '%' -> Prose
      | '\\' when spells_at bytes stop index "\\begin{code}" -> Code
      | '\\' -> prose (index + 2)
      | _ -> prose (index + 1)
  in
  match layer with
  | Prose -> prose start
  | Code ->
      let first = skip_blanks bytes start stop in
      if spells_at bytes stop first "\\end{code}" then Prose
      else if spells_at bytes stop first "\\begin{code}" then raise Malformed
      else Code
  | Foreign -> assert false

let unsupported _ _ _ _ = raise Malformed

(* {2 Lines} *)

(* The end of the line at [index], before its line break. Uncommon whitespace
   and additional line separators could hide a delimiter from the ordinary
   scanner, so they are rejected. *)
let rec line_end bytes index =
  let stop = String.length bytes in
  if index = stop then index
  else
    match bytes.[index] with
    | '\r' | '\n' -> index
    | '\012' | '\011' -> raise Malformed
    | '\xc2' when spells_at bytes stop index "\xc2\x85" -> raise Malformed
    | '\xe2'
      when spells_at bytes stop index "\xe2\x80\xa8"
           || spells_at bytes stop index "\xe2\x80\xa9" ->
        raise Malformed
    | _ -> line_end bytes (index + 1)

let after_line_break bytes index =
  let stop = String.length bytes in
  if index = stop then stop
  else if spells_at bytes stop index "\r\n" then index + 2
  else index + 1

(* {2 Tokens} *)

(* One token from the current position to [stop]. *)
let consume (tokens : Tokens.t) kind stop =
  let { Tokens.position = start; line; column; _ } = tokens in
  if start < stop then (
    while tokens.position < stop do
      Tokens.advance tokens
    done;
    Tokens.emit tokens kind start line column)

(* The formatter recognizes a final newline by its token kind. *)
let prose (tokens : Tokens.t) stop =
  let bytes = tokens.bytes in
  let newline =
    if stop >= 2 && spells_at bytes stop (stop - 2) "\r\n" then stop - 2
    else if stop > 0 && (bytes.[stop - 1] = '\n' || bytes.[stop - 1] = '\r')
    then stop - 1
    else stop
  in
  consume tokens Block_comment newline;
  consume tokens Newline stop

let code (tokens : Tokens.t) stop =
  while tokens.position < stop do
    if tokens.leading || tokens.markup then Markup_scan.scan_one tokens
    else Agda_scan.scan_agda tokens
  done

(* Report the lines from [start] to [stop] and keep the rest of the source as
   one invalid token. *)
let reject (tokens : Tokens.t) start stop =
  Tokens.report tokens Invalid_literate start (stop - start);
  consume tokens Invalid (String.length tokens.bytes)

(* Inspect complete lines first. Run the ordinary scanner once per code
   region, retaining its original byte offsets and multiline tokens. *)
let scan (tokens : Tokens.t) format =
  let bytes = tokens.bytes in
  let length = String.length bytes in
  let finish layer ~opened =
    if layer = Code then code tokens length;
    if layer = Foreign then reject tokens opened length
    else if Tokens.significant_count tokens = 0 then reject tokens 0 length
    else if layer = Prose then prose tokens length
  in
  (* [opened] is the line that opened the current code or foreign block. *)
  let rec lines layer ~opened start =
    if start = length then finish layer ~opened
    else
      match
        let stop = line_end bytes start in
        #(format bytes layer start stop, after_line_break bytes stop)
      with
      | exception Malformed -> reject tokens start length
      | #(next_layer, next) -> (
          match (layer, next_layer) with
          | Prose, Code ->
              prose tokens next;
              lines Code ~opened:start next
          | Code, Prose ->
              code tokens start;
              (* A token of the code can run over the closing delimiter. *)
              if tokens.position > start then reject tokens start next
              else lines Prose ~opened:start next
          | Prose, Foreign -> lines Foreign ~opened:start next
          | _ -> lines next_layer ~opened next)
  in
  let has_mark = Tokens.starts_with tokens "\xef\xbb\xbf" in
  lines Prose ~opened:0 (if has_mark then 3 else 0)

(* {2 Paths} *)

let source_suffixes = [ ".agda"; ".lagda"; ".lagda.md"; ".lagda.tex" ]

let source_suffix path =
  List.find_opt (fun suffix -> String.ends_with ~suffix path) source_suffixes

(* The literate format of a path, or [None] for ordinary Agda. *)
let format_of_path path =
  match source_suffix path with
  | Some ".lagda.md" -> Some markdown
  | Some (".lagda" | ".lagda.tex") -> Some latex
  | None when String.ends_with ~suffix:".lagda" (Filename.remove_extension path)
    ->
      Some unsupported
  | _ -> None
