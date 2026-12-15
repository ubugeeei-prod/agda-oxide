(* The [--html-syntax] scanner chooses a mode from the innermost frame.
   Each call to [scan_one] emits one concrete token and moves forward. *)

let advance, at_end, starts_with, emit, report =
  Tokens.(advance, at_end, starts_with, emit, report)

let flag, space_flag, control_flag, word_flag, bump =
  Agda_scan.(flag, space_flag, control_flag, word_flag, bump)

let markup_option = "--html-syntax"
let markup_opening = "html\xe2\x9f\xa6"
let markup_closing = "\xe2\x9f\xa7"

(* Whether a pragma is [{-# OPTIONS … #-}] with [--html-syntax] among its
   words. *)
let enables_markup (tokens : Tokens.t) start length =
  let bytes = tokens.bytes in
  let stop =
    if length >= 6 && Agda_scan.same bytes (start + length - 3) 3 "#-}" then
      start + length - 3
    else start + length
  in
  let blank = function
    | ' ' | '\t' | '\n' | '\r' | '\012' -> true
    | _ -> false
  in
  let rec words position reversed =
    if position >= stop then List.rev reversed
    else if blank bytes.[position] then words (position + 1) reversed
    else
      let rec word_end index =
        if index < stop && not (blank bytes.[index]) then word_end (index + 1)
        else index
      in
      let last = word_end position in
      words last (String.sub bytes position (last - position) :: reversed)
  in
  match words (start + 3) [] with
  | "OPTIONS" :: options -> List.mem markup_option options
  | _ -> false

(* Leading pragmas may enable markup; any other significant token ends
   them. *)
let note_leading (tokens : Tokens.t) =
  let index = tokens.count - 1 in
  match Tokens.stored_kind tokens index with
  | Tokens.Pragma ->
      (* The next boundary is still the live scanner position. *)
      let start = Tokens.field tokens index 0 in
      if enables_markup tokens start (tokens.position - start) then
        tokens.markup <- true
  | kind -> if not (Tokens.is_trivia kind) then tokens.leading <- false

let push (tokens : Tokens.t) frame =
  if tokens.frame_count >= tokens.max_depth then
    raise (Tokens.Resource_exhausted Tokens.Nesting);
  tokens.frames <- frame :: tokens.frames;
  tokens.frame_count <- tokens.frame_count + 1

let pop (tokens : Tokens.t) =
  match tokens.frames with
  | [] -> ()
  | _ :: rest ->
      tokens.frames <- rest;
      tokens.frame_count <- tokens.frame_count - 1

(* [⟧] closes the innermost markup block and every mode it opened. *)
let rec close_block (tokens : Tokens.t) =
  match tokens.frames with
  | [] -> ()
  | Tokens.Block _ :: _ -> pop tokens
  | _ :: _ ->
      pop tokens;
      close_block tokens

let opens_markup (tokens : Tokens.t) =
  tokens.markup
  && String.unsafe_get tokens.bytes tokens.position = 'h'
  && starts_with tokens markup_opening

let open_markup (tokens : Tokens.t) =
  let start = tokens.position and line = tokens.line in
  let column = tokens.column in
  for _ = 1 to 4 do
    bump tokens
  done;
  advance tokens;
  emit tokens Tokens.Markup_open start line column;
  push tokens (Tokens.Block start)

let[@inline] ascii_letter = function
  | 'a' .. 'z' | 'A' .. 'Z' -> true
  | _ -> false

let next_byte (tokens : Tokens.t) =
  let next = tokens.position + 1 in
  if next < String.length tokens.bytes then String.unsafe_get tokens.bytes next
  else '\000'

let markup_comment (tokens : Tokens.t) start line column =
  Agda_scan.scan_nested tokens ~opening:"{-" ~closing:"-}"
    ~error:Tokens.Unterminated_comment start;
  emit tokens Tokens.Block_comment start line column

let open_splice (tokens : Tokens.t) start line column =
  bump tokens;
  emit tokens Tokens.Left_brace start line column;
  push tokens (Tokens.Splice { start; braces = 0; fresh = true })

(* Between tags: a tag, a splice, a comment, the end of the block, or a run
   of text up to one of those. *)
let scan_content (tokens : Tokens.t) =
  let bytes = tokens.bytes in
  let start = tokens.position and line = tokens.line in
  let column = tokens.column in
  match String.unsafe_get bytes start with
  | '<' ->
      let closing = next_byte tokens = '/' in
      bump tokens;
      if closing then bump tokens;
      emit tokens
        (if closing then Tokens.End_tag_open else Tokens.Tag_open)
        start line column;
      push tokens (Tokens.Tag { start; closing })
  | '{' when next_byte tokens = '-' -> markup_comment tokens start line column
  | '{' -> open_splice tokens start line column
  | '\xe2' when starts_with tokens markup_closing ->
      advance tokens;
      emit tokens Tokens.Markup_close start line column;
      close_block tokens
  | _ ->
      advance tokens;
      while
        (not (at_end tokens))
        &&
        match String.unsafe_get bytes tokens.position with
        | '<' | '{' -> false
        | '\xe2' -> not (starts_with tokens markup_closing)
        | _ -> true
      do
        advance tokens
      done;
      emit tokens Tokens.Markup_text start line column

(* A tag has closed. An element that a splice holds ends with the tag that
   closes its outermost element. *)
let tag_closed (tokens : Tokens.t) ~closing ~self =
  pop tokens;
  match tokens.frames with
  | Tokens.Element { start; depth } :: _ ->
      let depth =
        if self then depth else if closing then depth - 1 else depth + 1
      in
      pop tokens;
      if depth > 0 then push tokens (Tokens.Element { start; depth })
  | _ -> ()

let[@inline] tag_delimiter = function
  | '=' | '>' | '/' | '<' | '{' | '}' | '"' | '\'' -> true
  | _ -> false

(* Inside [<…>]: blanks, names, [=], string values, splices, and the end of
   the tag. Other delimiters are invalid on their own. *)
let scan_tag (tokens : Tokens.t) ~closing =
  let bytes = tokens.bytes in
  let start = tokens.position and line = tokens.line in
  let column = tokens.column in
  let first = String.unsafe_get bytes start in
  let space =
    if Char.code first < 0x80 then flag bytes start land space_flag <> 0
    else Utf8.is_space (Utf8.decode bytes ~offset:start).#scalar
  in
  if space || first = '\n' || first = '\r' then Agda_scan.scan_agda tokens
  else
    match first with
    | '>' ->
        bump tokens;
        emit tokens Tokens.Tag_close start line column;
        tag_closed tokens ~closing ~self:false
    | '/' when next_byte tokens = '>' ->
        bump tokens;
        bump tokens;
        emit tokens Tokens.Self_close start line column;
        tag_closed tokens ~closing ~self:true
    | '=' ->
        bump tokens;
        emit tokens Tokens.Equals start line column
    | '"' ->
        Agda_scan.scan_quoted tokens '"' start;
        emit tokens Tokens.String start line column
    | '{' when next_byte tokens = '-' -> markup_comment tokens start line column
    | '{' -> open_splice tokens start line column
    | '\xe2' when starts_with tokens markup_closing ->
        advance tokens;
        emit tokens Tokens.Markup_close start line column;
        close_block tokens
    | c when tag_delimiter c || flag bytes start land control_flag <> 0 ->
        advance tokens;
        report tokens Tokens.Invalid_markup start (tokens.position - start);
        emit tokens Tokens.Invalid start line column
    | _ ->
        advance tokens;
        while
          (not (at_end tokens))
          &&
          let byte = String.unsafe_get bytes tokens.position in
          if Char.code byte < 0x80 then
            flag bytes tokens.position land word_flag <> 0
            && not (tag_delimiter byte)
          else
            (not (starts_with tokens markup_closing))
            && not
                 (Utf8.is_space
                    (Utf8.decode bytes ~offset:tokens.position).#scalar)
        do
          advance tokens
        done;
        emit tokens Tokens.Name start line column

(* Agda between the braces of a splice. Its first token may instead start
   the one element or fragment the splice holds. *)
let scan_splice (tokens : Tokens.t) ~start ~braces ~fresh rest =
  if
    fresh
    && String.unsafe_get tokens.bytes tokens.position = '<'
    && (ascii_letter (next_byte tokens) || next_byte tokens = '>')
  then (
    tokens.frames <- Tokens.Splice { start; braces; fresh = false } :: rest;
    push tokens (Tokens.Element { start = tokens.position; depth = 0 });
    scan_content tokens)
  else if opens_markup tokens then (
    tokens.frames <- Tokens.Splice { start; braces; fresh = false } :: rest;
    open_markup tokens)
  else (
    Agda_scan.scan_agda tokens;
    match Tokens.stored_kind tokens (tokens.count - 1) with
    | Tokens.Left_brace ->
        tokens.frames <-
          Tokens.Splice { start; braces = braces + 1; fresh = false } :: rest
    | Tokens.Right_brace ->
        if braces = 0 then pop tokens
        else
          tokens.frames <-
            Tokens.Splice { start; braces = braces - 1; fresh = false } :: rest
    | kind ->
        if fresh && not (Tokens.is_trivia kind) then
          tokens.frames <-
            Tokens.Splice { start; braces; fresh = false } :: rest)

let scan_one (tokens : Tokens.t) =
  match tokens.frames with
  | [] ->
      if opens_markup tokens then open_markup tokens
      else (
        Agda_scan.scan_agda tokens;
        if tokens.leading then note_leading tokens)
  | Tokens.Splice { start; braces; fresh } :: rest ->
      scan_splice tokens ~start ~braces ~fresh rest
  | (Tokens.Block _ | Tokens.Element _) :: _ -> scan_content tokens
  | Tokens.Tag { closing; _ } :: _ -> scan_tag tokens ~closing

(* The innermost splice or block left open at the end of the source. *)
let finish_markup (tokens : Tokens.t) =
  let stop = String.length tokens.bytes in
  let rec innermost = function
    | [] -> ()
    | Tokens.Splice { start; _ } :: _ ->
        report tokens Tokens.Unterminated_splice start (stop - start)
    | Tokens.Block start :: _ ->
        report tokens Tokens.Unterminated_markup start (stop - start)
    | (Tokens.Element _ | Tokens.Tag _) :: rest -> innermost rest
  in
  innermost tokens.frames
