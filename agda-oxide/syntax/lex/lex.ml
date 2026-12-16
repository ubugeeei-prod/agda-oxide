module Agda = Agda_scan
module Markup = Markup_scan
include Tokens

let[@zero_alloc] natural tokens index = Agda.natural tokens index
let scan_one = Markup.scan_one
let literal_space = Agda.literal_space

let finish tokens =
  Markup.finish_markup tokens;
  close_ranges tokens

let scan ?max_bytes ?max_tokens ?max_depth ?max_diagnostics source =
  let tokens =
    create ?max_bytes ?max_tokens ?max_depth ?max_diagnostics source
  in
  (* Only the leading pragmas can enable markup. After them, a source
     without markup runs the Agda scanner alone, with no mode check. *)
  while (not (at_end tokens)) && tokens.leading do
    scan_one tokens
  done;
  if tokens.markup then
    while not (at_end tokens) do
      scan_one tokens
    done
  else Agda.scan_remaining tokens;
  finish tokens

(* Literal decoding reads a token back after scanning; the scanner only finds
   where a literal ends. *)

type literal = Text of string | Scalar of int
type decoded_literal = #{ scalar : int; next : int }

exception Literal_error of string

let invalid_decoding message =
  #{ scalar = raise (Literal_error message); next = 0 }

let escape_digit = function
  | '0' .. '9' as c -> Char.code c - Char.code '0'
  | 'a' .. 'f' as c -> Char.code c - Char.code 'a' + 10
  | 'A' .. 'F' as c -> Char.code c - Char.code 'A' + 10
  | _ -> 16

let literal_number bytes stop radix first =
  let rec read position value =
    if position = stop then #{ scalar = value; next = position }
    else
      let next = escape_digit bytes.[position] in
      if next >= radix then #{ scalar = value; next = position }
      else if value > (0x10ffff - next) / radix then
        invalid_decoding "character code out of bounds"
      else read (position + 1) ((radix * value) + next)
  in
  if first = stop || escape_digit bytes.[first] >= radix then
    raise (Literal_error "missing digit in character escape");
  read first 0

(* Whether [spelling] occurs at [start] and ends at or before [stop]. *)
let spells_at bytes stop start spelling =
  let length = String.length spelling in
  let rec matches index =
    index = length
    || (bytes.[start + index] = spelling.[index] && matches (index + 1))
  in
  stop - start >= length && matches 0

let literal_escape bytes stop position =
  if position = stop then raise (Literal_error "incomplete escape");
  let next = position + 1 in
  let single scalar = #{ scalar; next } in
  match bytes.[position] with
  | '&' -> single (-1)
  | 'a' -> single 7
  | 'b' -> single 8
  | 't' -> single 9
  | 'n' -> single 10
  | 'v' -> single 11
  | 'f' -> single 12
  | 'r' -> single 13
  | ('\\' | '"' | '\'') as c -> single (Char.code c)
  | '^' when next < stop && bytes.[next] >= '@' && bytes.[next] <= '_' ->
      #{ scalar = Char.code bytes.[next] - Char.code '@'; next = next + 1 }
  | 'x' -> literal_number bytes stop 16 next
  | 'o' -> literal_number bytes stop 8 next
  | '0' .. '9' -> literal_number bytes stop 10 position
  | _ ->
      let decoded = Utf8.decode bytes ~offset:position in
      if literal_space decoded.#scalar then
        let rec gap at =
          if at = stop then invalid_decoding "unterminated string gap"
          else if bytes.[at] = '\\' then #{ scalar = -1; next = at + 1 }
          else
            let decoded = Utf8.decode bytes ~offset:at in
            if literal_space decoded.#scalar then gap (at + decoded.#width)
            else invalid_decoding "expected whitespace in string gap"
        in
        gap (position + decoded.#width)
      else if spells_at bytes stop position "DEL" then
        #{ scalar = 127; next = position + 3 }
      else if spells_at bytes stop position "SP" then
        #{ scalar = 32; next = position + 2 }
      else
        let rec name code =
          if code = Iarray.length Unicode.ascii_control_names then
            invalid_decoding "unrecognized escape"
          else
            let spelling = Iarray.get Unicode.ascii_control_names code in
            let length = String.length spelling in
            if spells_at bytes stop position spelling then
              #{ scalar = code; next = position + length }
            else name (code + 1)
        in
        name 0

(* One scalar of a literal body that ends before [stop]: an escape or a
   UTF-8 sequence. A zero-width escape decodes to a negative scalar. *)
let decode_scalar bytes stop position =
  if bytes.[position] = '\\' then literal_escape bytes stop (position + 1)
  else
    let decoded = Utf8.decode bytes ~offset:position in
    if decoded.#scalar < 0 || position + decoded.#width > stop then
      raise (Literal_error "invalid UTF-8 in literal");
    #{ scalar = decoded.#scalar; next = position + decoded.#width }

(* A character literal holds exactly one scalar; zero-width escapes such as
   [\&] do not count. *)
let decode_character bytes start stop =
  let rec character position found =
    if position = stop then
      if found >= 0 then Ok (Scalar found) else Error "expected one character"
    else
      let decoded = decode_scalar bytes stop position in
      if decoded.#scalar < 0 then character decoded.#next found
      else if found >= 0 then Error "expected one character"
      else character decoded.#next decoded.#scalar
  in
  character start (-1)

(* The next backslash of a string body at or after [position], or [stop].
   Eight ASCII bytes without a backslash are skipped at once. *)
let rec next_escape bytes stop position =
  if position = stop || bytes.[position] = '\\' then position
  else if Char.code bytes.[position] < 0x80 then
    let width =
      if position <= stop - 8 then
        let word = Agda.load64 bytes position in
        if
          Int64.logand word 0x8080_8080_8080_8080L = 0L
          && not (Agda.contains_byte word 0x5c5c_5c5c_5c5c_5c5cL)
        then 8
        else 1
      else 1
    in
    next_escape bytes stop (position + width)
  else next_escape bytes stop (decode_scalar bytes stop position).#next

(* A string without escapes is one copy of its body. Otherwise the decoded
   text is never longer than the body, so one buffer of that size holds it.
   An escaped surrogate becomes U+FFFD. *)
let decode_string bytes start stop =
  let escape = next_escape bytes stop start in
  if escape = stop then Ok (Text (String.sub bytes start (stop - start)))
  else
    let output = Bytes.create (stop - start) in
    Bytes.blit_string bytes start output 0 (escape - start);
    let rec decode escape offset =
      let value = literal_escape bytes stop (escape + 1) in
      let offset =
        if value.#scalar < 0 then offset
        else
          let scalar =
            if value.#scalar >= 0xd800 && value.#scalar <= 0xdfff then 0xfffd
            else value.#scalar
          in
          offset + Utf8.encode_into output ~offset scalar
      in
      let plain = value.#next in
      let escape = next_escape bytes stop plain in
      let count = escape - plain in
      if count <> 0 then Bytes.blit_string bytes plain output offset count;
      let offset = offset + count in
      if escape = stop then Ok (Text (Bytes.sub_string output 0 offset))
      else decode escape offset
    in
    decode escape (escape - start)

(* The character references that JSX decodes in text: a few names, and
   decimal and hexadecimal code points. Anything else, a lone [&] included,
   stays as written. *)
let markup_entities text =
  if not (String.contains text '&') then text
  else
    let output = Buffer.create (String.length text) in
    let length = String.length text in
    let reference start =
      match String.index_from_opt text start ';' with
      | Some stop when stop - start <= 10 -> (
          let name = String.sub text (start + 1) (stop - start - 1) in
          let scalar =
            match name with
            | "amp" -> Some 0x26
            | "lt" -> Some 0x3c
            | "gt" -> Some 0x3e
            | "quot" -> Some 0x22
            | "apos" -> Some 0x27
            | "nbsp" -> Some 0xa0
            | _ when String.length name >= 2 && name.[0] = '#' ->
                let digits, prefix =
                  if name.[1] = 'x' || name.[1] = 'X' then
                    (String.sub name 2 (String.length name - 2), "0x")
                  else (String.sub name 1 (String.length name - 1), "")
                in
                if
                  digits <> ""
                  && String.for_all
                       (function
                         | '0' .. '9' -> true
                         | 'a' .. 'f' | 'A' .. 'F' -> prefix = "0x"
                         | _ -> false)
                       digits
                then int_of_string_opt (prefix ^ digits)
                else None
            | _ -> None
          in
          match scalar with
          | Some scalar when Uchar.is_valid scalar && scalar <> 0 ->
              Some (Uchar.of_int scalar, stop + 1)
          | _ -> None)
      | _ -> None
    in
    let rec copy index =
      if index < length then
        if text.[index] = '&' then (
          match reference index with
          | Some (scalar, next) ->
              Buffer.add_utf_8_uchar output scalar;
              copy next
          | None ->
              Buffer.add_char output '&';
              copy (index + 1))
        else (
          Buffer.add_char output text.[index];
          copy (index + 1))
    in
    copy 0;
    Buffer.contents output

(* JSX's reading of text between tags: references first, then blanks. *)
let markup_text bytes start stop =
  let blank = function ' ' | '\t' | '\r' -> true | _ -> false in
  let lines =
    String.split_on_char '\n'
      (markup_entities (String.sub bytes start (stop - start)))
  in
  let last = List.length lines - 1 in
  let trim index line =
    let length = String.length line in
    let first = ref 0 and final = ref length in
    if index > 0 then
      while !first < length && blank line.[!first] do
        incr first
      done;
    if index < last then
      while !final > !first && blank line.[!final - 1] do
        decr final
      done;
    String.sub line !first (!final - !first)
  in
  List.mapi trim lines
  |> List.filter (fun line -> line <> "")
  |> String.concat " "

let literal tokens index =
  let bounds = token tokens index in
  if bounds.#kind = Markup_text then
    Ok
      (Text
         (markup_text tokens.bytes bounds.#start
            (bounds.#start + bounds.#length)))
  else
    let start = bounds.#start + 1 in
    let stop = bounds.#start + bounds.#length - 1 in
    let bytes = tokens.bytes in
    try
      if start > stop then raise (Literal_error "unterminated literal");
      match bounds.#kind with
      | Character when bytes.[stop] = '\'' -> decode_character bytes start stop
      | String when bytes.[stop] = '"' -> decode_string bytes start stop
      | Character | String -> Error "unterminated literal"
      | _ -> Error "expected a string or character token"
    with Literal_error message -> Error message

let source_suffixes = [ ".agda"; ".lagda"; ".lagda.md"; ".lagda.tex" ]

let source_suffix path =
  List.find_opt (fun suffix -> String.ends_with ~suffix path) source_suffixes

type layer = Prose | Code | Foreign

exception Malformed_literate

let rec skip_blanks bytes index stop =
  if index < stop && (bytes.[index] = ' ' || bytes.[index] = '\t') then
    skip_blanks bytes (index + 1) stop
  else index

(* Agda accepts a Markdown opener at the end of a prose line. The closing
   delimiter, including the one for a non-Agda block, must stand alone. *)
let markdown bytes layer start stop =
  let rec trim stop =
    if stop > start && (bytes.[stop - 1] = ' ' || bytes.[stop - 1] = '\t') then
      trim (stop - 1)
    else stop
  in
  let stop = trim stop in
  let first = skip_blanks bytes start stop in
  let begins marker = spells_at bytes stop first marker in
  let ends marker =
    let index = stop - String.length marker in
    index >= first && spells_at bytes stop index marker
  in
  let rec language index =
    index = stop
    ||
    match bytes.[index] with
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '-' -> language (index + 1)
    | _ -> false
  in
  match layer with
  | Code | Foreign -> if stop - first = 3 && begins "```" then Prose else layer
  | Prose ->
      if begins "````" then raise Malformed_literate
      else if ends "```" || ends "```agda" then
        (* Tildes are prose. Agda and Mikan disagree when a backtick
           opener follows them on the same line. *)
        if begins "~~~" then raise Malformed_literate else Code
      else if begins "```" then
        if language (first + 3) then Foreign else raise Malformed_literate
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
      else if spells_at bytes stop first "\\begin{code}" then
        raise Malformed_literate
      else Code
  | Foreign -> assert false

let scan_layers tokens classify =
  let bytes = tokens.bytes in
  let length = String.length bytes in
  let rec line_end index =
    if index = length then index
    else
      match bytes.[index] with
      | '\r' | '\n' -> index
      (* Reject uncommon whitespace and additional line separators that
         could hide a delimiter from the ordinary scanner. *)
      | '\012' | '\011' -> raise Malformed_literate
      | '\xc2' when spells_at bytes length index "\xc2\x85" ->
          raise Malformed_literate
      | '\xe2'
        when spells_at bytes length index "\xe2\x80\xa8"
             || spells_at bytes length index "\xe2\x80\xa9" ->
          raise Malformed_literate
      | _ -> line_end (index + 1)
  in
  let consume kind stop =
    let start = tokens.position
    and line = tokens.line
    and column = tokens.column in
    if start < stop then (
      while tokens.position < stop do
        advance tokens
      done;
      emit tokens kind start line column)
  in
  let reject start stop =
    report tokens Invalid_literate start (stop - start);
    consume Invalid length
  in
  let prose stop =
    (* The formatter recognizes a final newline by its token kind. *)
    let newline =
      if stop >= 2 && spells_at bytes stop (stop - 2) "\r\n" then stop - 2
      else if stop > 0 && (bytes.[stop - 1] = '\n' || bytes.[stop - 1] = '\r')
      then stop - 1
      else stop
    in
    consume Block_comment newline;
    consume Newline stop
  in
  (* Inspect complete lines first. Run the ordinary scanner once per code
     region, retaining its original byte offsets and multiline tokens. *)
  let code stop =
    while tokens.position < stop do
      if tokens.leading || tokens.markup then scan_one tokens
      else Agda.scan_agda tokens
    done
  in
  let rec lines layer opened start =
    if start = length then
      match layer with
      | Code ->
          code length;
          if significant_count tokens = 0 then reject 0 length
      | Prose ->
          if significant_count tokens = 0 then reject 0 length else prose length
      | Foreign -> reject opened length
    else
      match
        let stop = line_end start in
        let next =
          if stop = length then stop
          else if spells_at bytes length stop "\r\n" then stop + 2
          else stop + 1
        in
        #(classify bytes layer start stop, next)
      with
      | exception Malformed_literate -> reject start length
      | #(next_layer, next) -> (
          match (layer, next_layer) with
          | Prose, Code ->
              prose next;
              lines Code start next
          | Code, Prose ->
              code start;
              if tokens.position > start then reject start next
              else lines Prose start next
          | Prose, Foreign -> lines Foreign start next
          | _ -> lines next_layer opened next)
  in
  let start = if starts_with tokens "\xef\xbb\xbf" then 3 else 0 in
  lines Prose 0 start

let scan_literate ~path ?max_bytes ?max_tokens ?max_depth ?max_diagnostics
    source =
  let literate classify =
    let tokens =
      create ?max_bytes ?max_tokens ?max_depth ?max_diagnostics source
    in
    scan_layers tokens classify;
    finish tokens
  in
  match source_suffix path with
  | Some ".lagda.md" -> literate markdown
  | Some (".lagda" | ".lagda.tex") -> literate latex
  | None when String.ends_with ~suffix:".lagda" (Filename.remove_extension path)
    ->
      literate (fun _ _ _ _ -> raise Malformed_literate)
  | _ -> scan ?max_bytes ?max_tokens ?max_depth ?max_diagnostics source
