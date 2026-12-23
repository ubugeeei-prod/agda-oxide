let advance, at_end, starts_with, report =
  Tokens.(advance, at_end, starts_with, report)

let special = function
  | 0x2e | 0x3b | 0x7b | 0x7d | 0x28 | 0x29 | 0x40 | 0x22 -> true
  | _ -> false

let control scalar = (scalar < 32 && not (Utf8.is_space scalar)) || scalar = 127

(* What an ASCII byte is, decided once. A byte with [word_flag] continues a
   name; one with [space_flag] continues horizontal whitespace; one with
   [plain_flag] advances by one byte and one column wherever it stands, which
   is every ASCII byte but tab, line feed, and carriage return. Bytes from
   0x80 have no flag: they start a scalar that must be decoded. *)
let word_flag = 1
let space_flag = 2
let plain_flag = 4
let control_flag = 8

let flags =
  String.init 256 (fun scalar ->
      if scalar >= 0x80 then '\000'
      else
        let word =
          (not (control scalar))
          && (not (Utf8.is_space scalar))
          && not (special scalar)
        in
        let space = Utf8.is_space scalar && scalar <> 10 && scalar <> 13 in
        let plain = scalar <> 9 && scalar <> 10 && scalar <> 13 in
        Char.chr
          ((if word then word_flag else 0)
          lor (if space then space_flag else 0)
          lor (if plain then plain_flag else 0)
          lor if control scalar then control_flag else 0))

let[@inline] flag bytes position =
  Char.code
    (String.unsafe_get flags (Char.code (String.unsafe_get bytes position)))

external load64 : (string[@local_opt]) -> int -> (int64[@local_opt]) @@ portable
  = "%caml_string_get64u"

(* Whether one of the eight bytes of [word] is the byte that [repeated] holds
   eight times. *)
let[@inline always] contains_byte (word @ local) (repeated @ local) =
  let difference = Int64.logxor word repeated in
  let low = Int64.sub difference 0x0101_0101_0101_0101L in
  Int64.logand
    (Int64.logand low (Int64.logxor difference (-1L)))
    0x8080_8080_8080_8080L
  <> 0L

(* Skip bytes that are plain and are neither [first] nor [second]. Each is
   one column wide, so the column moves with the position. *)
let[@zero_alloc strict] skip_plain (tokens : Tokens.t) first second =
  let bytes = tokens.bytes in
  let size = String.length bytes in
  let start = tokens.position in
  let mutable position = start in
  let last_word = size - 8 in
  (if position <= last_word then
     let first_word =
       Int64.mul (Int64.of_int (Char.code first)) 0x0101_0101_0101_0101L
     in
     let second_word =
       Int64.mul (Int64.of_int (Char.code second)) 0x0101_0101_0101_0101L
     in
     while
       position <= last_word
       &&
       let word = load64 bytes position in
       (* A byte from 0x20 to 0x7f has bit 5 or 6 set and bit 7 clear.
         Control bytes and delimiter candidates take the scalar path. *)
       Int64.logand word 0x8080_8080_8080_8080L = 0L
       && Int64.logand
            (Int64.logor word (Int64.shift_left word 1))
            0x4040_4040_4040_4040L
          = 0x4040_4040_4040_4040L
       && (not (contains_byte word first_word))
       && (first = second || not (contains_byte word second_word))
     do
       position <- position + 8
     done);
  while
    position < size
    &&
    let byte = String.unsafe_get bytes position in
    Char.code (String.unsafe_get flags (Char.code byte)) land plain_flag <> 0
    && byte <> first && byte <> second
  do
    position <- position + 1
  done;
  tokens.column <- tokens.column + (position - start);
  tokens.position <- position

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
    skip_plain tokens first second;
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
    skip_plain tokens '\n' '\n';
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
    skip_plain tokens quote '\\';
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

(* The caller has already recognized one non-space scalar. Count it once,
   then skip ASCII word runs and decode only the following high bytes. *)
let[@zero_alloc] scan_word (tokens : Tokens.t) ~first_width =
  let bytes = tokens.bytes in
  let size = String.length bytes in
  let start = tokens.position in
  let position = ref (start + first_width) in
  let column = ref (tokens.column + 1) in
  let scanning = ref true in
  while !scanning do
    let run = !position in
    while !position < size && flag bytes !position land word_flag <> 0 do
      incr position
    done;
    column := !column + (!position - run);
    if !position < size && Char.code (String.unsafe_get bytes !position) >= 0x80
    then
      let decoded = Utf8.decode bytes ~offset:!position in
      if decoded.#scalar >= 0 && not (Utf8.is_space decoded.#scalar) then (
        position := !position + decoded.#width;
        incr column)
      else scanning := false
    else scanning := false
  done;
  tokens.position <- !position;
  tokens.column <- !column;
  !position - start

let scan_space (tokens : Tokens.t) =
  let bytes = tokens.bytes in
  let size = String.length bytes in
  let scanning = ref true in
  while !scanning do
    (* Blanks first: they are nearly all of the horizontal space there is. *)
    let start = tokens.position in
    let position = ref start in
    while !position < size && String.unsafe_get bytes !position = ' ' do
      incr position
    done;
    tokens.position <- !position;
    tokens.column <- tokens.column + (!position - start);
    if !position = size then scanning := false
    else if flag bytes !position land space_flag <> 0 then advance tokens
    else if Char.code (String.unsafe_get bytes !position) >= 0x80 then
      let decoded = Utf8.decode bytes ~offset:!position in
      if Utf8.is_space decoded.#scalar then advance tokens
      else scanning := false
    else scanning := false
  done

let[@inline] same bytes start length word =
  length = String.length word
  &&
  let rec compare index =
    index = length
    || String.unsafe_get bytes (start + index) = String.unsafe_get word index
       && compare (index + 1)
  in
  compare 0

let keyword bytes start length =
  let same word = same bytes start length word in
  match length with
  | 1 -> same "=" || same "|" || same ":" || same "?" || same "\\"
  | 2 -> same "->" || same "λ" || same ".." || same "do" || same "in"
  | 3 -> same "→" || same "∀" || same "..." || same "let"
  | 4 -> same "data" || same "open" || same "with"
  | 5 ->
      same "field" || same "infix" || same "macro" || same "quote"
      || same "using" || same "where"
  | 6 ->
      same "forall" || same "hiding" || same "import" || same "infixl"
      || same "infixr" || same "module" || same "mutual" || same "opaque"
      || same "public" || same "record" || same "syntax" || same "tactic"
  | 7 ->
      same "overlap" || same "pattern" || same "private" || same "rewrite"
      || same "unquote"
  | 8 ->
      same "abstract" || same "instance" || same "renaming" || same "variable"
  | 9 ->
      same "inductive" || same "postulate" || same "primitive"
      || same "quoteTerm" || same "unfolding"
  | 10 -> same "unquoteDef"
  | 11 ->
      same "coinductive" || same "constructor" || same "interleaved"
      || same "unquoteDecl"
  | 12 -> same "eta-equality"
  | 15 -> same "no-eta-equality"
  | _ -> false

let[@inline always] is_digit byte = byte >= '0' && byte <= '9'

let[@inline always] digit byte =
  let value = Char.code byte - Char.code '0' in
  if value >= 0 && value <= 9 then value
  else
    let letter = (Char.code byte lor 32) - Char.code 'a' in
    if letter >= 0 && letter <= 5 then letter + 10 else -1

let[@inline always] radix bytes start stop =
  if stop - start >= 2 && String.unsafe_get bytes start = '0' then
    match String.unsafe_get bytes (start + 1) with
    | 'b' -> 2
    | 'x' -> 16
    | _ -> 10
  else 10

let[@zero_alloc strict] rec decimal_end bytes position stop =
  if position < stop && is_digit (String.unsafe_get bytes position) then
    decimal_end bytes (position + 1) stop
  else position

let[@zero_alloc strict] rec digits bytes base position stop need_digit =
  if position = stop then not need_digit
  else
    let byte = String.unsafe_get bytes position in
    if byte = '_' then
      (not need_digit) && digits bytes base (position + 1) stop true
    else
      let value = digit byte in
      value >= 0 && value < base && digits bytes base (position + 1) stop false

let[@zero_alloc strict] [@inline always] natural_kind bytes start stop =
  if start = stop || not (is_digit (String.unsafe_get bytes start)) then
    Tokens.Name
  else
    let ending = decimal_end bytes (start + 1) stop in
    if ending = stop then Tokens.Decimal
    else if bytes.[ending] = 'e' || bytes.[ending] = 'E' then
      let first = ending + 1 in
      let first =
        if first < stop && (bytes.[first] = '+' || bytes.[first] = '-') then
          first + 1
        else first
      in
      if first < stop && decimal_end bytes first stop = stop then
        Tokens.Exponent
      else Tokens.Name
    else if String.unsafe_get bytes ending = '_' then
      if digits bytes 10 (ending + 1) stop true then Tokens.Natural
      else Tokens.Name
    else
      let base = radix bytes start stop in
      if base <> 10 && digits bytes base (start + 2) stop true then
        Tokens.Natural
      else Tokens.Name

let[@zero_alloc strict] rec read_natural bytes base limit last position stop
    value =
  if position = stop then value
  else
    let byte = String.unsafe_get bytes position in
    if byte = '_' then
      read_natural bytes base limit last (position + 1) stop value
    else
      let next = digit byte in
      if value > limit || (value = limit && next > last) then -1
      else
        read_natural bytes base limit last (position + 1) stop
          ((base * value) + next)

let[@zero_alloc] natural (tokens : Tokens.t) index =
  let token = Tokens.token tokens index in
  match token.#kind with
  | Tokens.Decimal | Tokens.Natural | Tokens.Negative ->
      let stop = token.#start + token.#length in
      let start =
        token.#start + if token.#kind = Tokens.Negative then 1 else 0
      in
      let base = radix tokens.bytes start stop in
      let first = if base = 10 then start else start + 2 in
      read_natural tokens.bytes base (max_int / base) (max_int mod base) first
        stop 0
  | _ -> -1

let[@zero_alloc strict] rec next_underscore bytes position stop =
  if
    position + 8 <= stop
    && not (contains_byte (load64 bytes position) 0x5f5f_5f5f_5f5f_5f5fL)
  then next_underscore bytes (position + 8) stop
  else
    let mutable index = position in
    while index < stop && String.unsafe_get bytes index <> '_' do
      index <- index + 1
    done;
    index

(* Whole numbers take precedence over mixfix names. A name can never use a
   numeral or keyword as one of its parts. *)
let[@inline always] number_kind bytes start stop =
  if start < stop && String.unsafe_get bytes start = '-' then
    match natural_kind bytes (start + 1) stop with
    | Tokens.Name -> Tokens.Name
    | Tokens.Exponent -> Tokens.Exponent
    | _ -> Tokens.Negative
  else natural_kind bytes start stop

let classify_name (tokens : Tokens.t) start length =
  let bytes = tokens.bytes in
  let stop = start + length in
  let number = number_kind bytes start stop in
  if number <> Tokens.Name then number
  else
    let reserved first last =
      number_kind bytes first last <> Tokens.Name
      || keyword bytes first (last - first)
    in
    let rec valid part =
      let index = next_underscore bytes part stop in
      if index = stop then part = start || not (reserved part index)
      else
        (index = start || (part <> index && not (reserved part index)))
        && valid (index + 1)
    in
    if valid start then Tokens.Name
    else (
      report tokens Tokens.Invalid_name start length;
      Tokens.Invalid)

(* When the first scalar fills the entire word, it determines the kind.
   Longer spellings still need keyword, number and mixfix checks. *)
let[@zero_alloc strict] ascii_word = function
  | ':' -> Tokens.Colon
  | '=' -> Tokens.Equals
  | '\\' -> Tokens.Lambda
  | '|' -> Tokens.Bar
  | '?' -> Tokens.Hole
  | '_' -> Tokens.Underscore
  | '0' .. '9' -> Tokens.Decimal
  | _ -> Tokens.Name

let[@zero_alloc strict] unicode_word = function
  | 0x03bb -> Tokens.Lambda (* λ *)
  | 0x2192 -> Tokens.Arrow (* → *)
  | 0x2200 -> Tokens.Forall (* ∀ *)
  | 0x2983 -> Tokens.Left_instance (* ⦃ *)
  | 0x2984 -> Tokens.Right_instance (* ⦄ *)
  | _ -> Tokens.Name

let classify_long_word (tokens : Tokens.t) start length =
  let bytes = tokens.bytes in
  if same bytes start length "->" then Tokens.Arrow
  else if same bytes start length "forall" then Tokens.Forall
  else if keyword bytes start length then Tokens.Keyword
  else classify_name tokens start length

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
      let length = scan_word tokens ~first_width:1 in
      if length = 1 then ascii_word first
      else classify_long_word tokens start length

let scan_agda (tokens : Tokens.t) =
  let bytes = tokens.bytes in
  let start = tokens.position in
  let line = tokens.line in
  let column = tokens.column in
  let first = String.unsafe_get bytes start in
  let kind =
    if Char.code first < 0x80 then
      (* An ASCII byte is its own scalar and its class is in the table. *)
      let flags = flag bytes start in
      if first = ' ' || flags land space_flag <> 0 then (
        scan_space tokens;
        Tokens.Whitespace)
      else if first = '\n' then (
        tokens.position <- start + 1;
        tokens.line <- line + 1;
        tokens.column <- 1;
        Tokens.Newline)
      else if first = '\r' then (
        advance tokens;
        Tokens.Newline)
      else if flags land control_flag <> 0 then (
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
        scan_space tokens;
        Tokens.Whitespace)
      else
        let length = scan_word tokens ~first_width:decoded.#width in
        if length = decoded.#width then unicode_word decoded.#scalar
        else classify_long_word tokens start length
  in
  Tokens.emit tokens kind start line column

let scan_remaining tokens =
  while not (at_end tokens) do
    scan_agda tokens
  done
