let advance, at_end, starts_with, report =
  Tokens.(advance, at_end, starts_with, report)

let scan_nested (tokens : Tokens.t) ~opening ~closing ~error start =
  if tokens.max_depth = 0 then raise (Tokens.Resource_exhausted Tokens.Nesting);
  let depth = ref 1 in
  for _ = 1 to String.length opening do
    advance tokens
  done;
  (* Only the first byte of a delimiter, a tab, a line end, or a byte that
     starts a longer scalar needs a closer look. *)
  let first = opening.[0] and second = closing.[0] in
  while !depth > 0 && not (at_end tokens) do
    Runs.skip_plain tokens first second;
    if not (at_end tokens) then
      if starts_with tokens opening then (
        if !depth = tokens.max_depth then
          raise (Tokens.Resource_exhausted Tokens.Nesting);
        incr depth;
        for _ = 1 to String.length opening do
          advance tokens
        done)
      else if starts_with tokens closing then (
        decr depth;
        for _ = 1 to String.length closing do
          advance tokens
        done)
      else advance tokens
  done;
  if !depth <> 0 then report tokens error start (tokens.position - start)

let scan_line_comment (tokens : Tokens.t) =
  let finished = ref false in
  while not !finished do
    Runs.skip_plain tokens '\n' '\n';
    if at_end tokens then finished := true
    else
      match String.unsafe_get tokens.bytes tokens.position with
      | '\n' | '\r' -> finished := true
      | _ -> advance tokens
  done

let scan_quoted (tokens : Tokens.t) quote start =
  advance tokens;
  let space () =
    (not (at_end tokens))
    && Unicode.is_space
         (Utf8.decode tokens.bytes ~offset:tokens.position).#scalar
  in
  let closed = ref false in
  while (not !closed) && not (at_end tokens) do
    Runs.skip_plain tokens quote '\\';
    if not (at_end tokens) then (
      let byte = tokens.bytes.[tokens.position] in
      advance tokens;
      if byte = quote then closed := true
      else if byte = '\\' && not (at_end tokens) then
        if space () then (
          while space () do
            advance tokens
          done;
          if (not (at_end tokens)) && tokens.bytes.[tokens.position] = '\\' then
            advance tokens)
        else advance tokens)
  done;
  if not !closed then
    report tokens Tokens.Unterminated_literal start (tokens.position - start)

(* One ASCII byte that is neither a tab nor a line end. *)
let[@inline] bump (tokens : Tokens.t) =
  tokens.position <- tokens.position + 1;
  tokens.column <- tokens.column + 1

(* A name cannot start with a backslash and a letter, as in Agda's lexer
   ([@start]): [\x → x] is a lambda. A backslash before any other name
   character starts a name. Agda reads every non-ASCII letter as a letter. *)
let lambda_before (tokens : Tokens.t) position =
  let bytes = tokens.bytes in
  position < String.length bytes
  &&
  match String.unsafe_get bytes position with
  | 'a' .. 'z' | 'A' .. 'Z' | '_' -> true
  | c when Char.code c >= 0x80 ->
      let decoded = Utf8.decode bytes ~offset:position in
      decoded.#scalar >= 0 && Unicode.is_alpha decoded.#scalar
  | _ -> false

let scan_ascii (tokens : Tokens.t) start first =
  let bytes = tokens.bytes in
  let next =
    if start + 1 < String.length bytes then String.unsafe_get bytes (start + 1)
    else '\000'
  in
  match first with
  | '-' when next = '-' ->
      scan_line_comment tokens;
      Tokens.Line_comment
  | '{' when next = '-' ->
      let pragma = starts_with tokens "{-#" in
      scan_nested tokens ~opening:"{-" ~closing:"-}"
        ~error:Tokens.Unterminated_comment start;
      if pragma then Tokens.Pragma else Tokens.Block_comment
  | '{' when next = '!' ->
      scan_nested tokens ~opening:"{!" ~closing:"!}"
        ~error:Tokens.Unterminated_hole start;
      Tokens.Hole
  | '(' ->
      bump tokens;
      Tokens.Left_paren
  | ')' ->
      bump tokens;
      Tokens.Right_paren
  | '{' ->
      bump tokens;
      Tokens.Left_brace
  | '}' ->
      bump tokens;
      Tokens.Right_brace
  | '.' ->
      bump tokens;
      Tokens.Dot
  | ';' ->
      bump tokens;
      Tokens.Semicolon
  | '@' ->
      bump tokens;
      Tokens.At
  | '"' ->
      scan_quoted tokens '"' start;
      Tokens.String
  | '\'' ->
      scan_quoted tokens '\'' start;
      Tokens.Character
  | '\\' when lambda_before tokens (start + 1) ->
      bump tokens;
      Tokens.Lambda
  | _ ->
      let length = Runs.word tokens ~first_width:1 in
      if length = 1 then Words.ascii_kind first
      else Words.classify tokens start length

let scan_agda (tokens : Tokens.t) =
  let bytes = tokens.bytes in
  let start = tokens.position in
  let line = tokens.line in
  let column = tokens.column in
  let first = String.unsafe_get bytes start in
  let kind =
    if Char.code first < 0x80 then
      (* An ASCII byte is its own scalar and its class is in the table. *)
      let flags = Runs.flag bytes start in
      if first = ' ' || flags land Runs.space_flag <> 0 then (
        Runs.space tokens;
        Tokens.Whitespace)
      else if first = '\n' then (
        tokens.position <- start + 1;
        tokens.line <- line + 1;
        tokens.column <- 1;
        Tokens.Newline)
      else if first = '\r' then (
        advance tokens;
        Tokens.Newline)
      else if flags land Runs.control_flag <> 0 then (
        advance tokens;
        report tokens Tokens.Control_character start (tokens.position - start);
        Tokens.Invalid)
      else scan_ascii tokens start first
    else if start = 0 && starts_with tokens "\xef\xbb\xbf" then (
      tokens.position <- 3;
      Tokens.Bom)
    else
      let decoded = Utf8.decode bytes ~offset:start in
      if decoded.#scalar < 0 then (
        advance tokens;
        Tokens.Invalid)
      else if Utf8.is_space decoded.#scalar then (
        Runs.space tokens;
        Tokens.Whitespace)
      else
        let length = Runs.word tokens ~first_width:decoded.#width in
        if length = decoded.#width then Words.unicode_kind decoded.#scalar
        else Words.classify tokens start length
  in
  Tokens.emit tokens kind start line column

let scan_remaining tokens =
  while not (at_end tokens) do
    scan_agda tokens
  done
