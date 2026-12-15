type kind =
  | Name
  | Keyword
  | Decimal
  | String
  | Character
  | Whitespace
  | Newline
  | Bom
  | Line_comment
  | Block_comment
  | Pragma
  | Hole
  | Underscore
  | Left_paren
  | Right_paren
  | Left_brace
  | Right_brace
  | Dot
  | Semicolon
  | At
  | Colon
  | Equals
  | Arrow
  | Lambda
  | Forall
  | Bar
  | Invalid
  | End
  | Left_instance
  | Right_instance
  | Natural
  | Negative
  | Exponent
  | Markup_open
  | Markup_close
  | Markup_text
  | Tag_open
  | End_tag_open
  | Tag_close
  | Self_close

type token = #{
  kind : kind;
  start : int;
  length : int;
  line : int;
  column : int;
}

type error =
  | Invalid_literate
  | Invalid_utf8
  | Control_character
  | Invalid_name
  | Unterminated_comment
  | Unterminated_literal
  | Unterminated_hole
  | Unterminated_markup
  | Unterminated_splice
  | Invalid_markup

type diagnostic = { error : error; start : int; length : int }
type resource = Source_bytes | Tokens | Nesting

exception Resource_exhausted of resource

(* The modes of markup, innermost first. [start] is the byte offset of the
   token that opened the mode, for diagnostics. *)
type frame =
  (* The children of [html⟦ … ⟧]. *)
  | Block of int
  (* The children of an element that a splice holds, with the number of its
     elements still open. *)
  | Element of { start : int; depth : int }
  (* The inside of [<…>] or [</…>]. *)
  | Tag of { start : int; closing : bool }
  (* Agda between [{] and [}], with the braces opened inside it. A fresh
     splice has no significant token yet. *)
  | Splice of { start : int; braces : int; fresh : bool }

type t = {
  source : Source.t;
  bytes : string;
  token_limit : int;
  max_depth : int;
  max_diagnostics : int;
  (* One kind byte and three 32-bit words per token: start, line, column.
     The next token starts where this one ends. *)
  mutable kinds : Bytes.t;
  mutable fields : Bytes.t;
  mutable capacity : int;
  mutable count : int;
  mutable position : int;
  mutable line : int;
  mutable column : int;
  mutable errors : diagnostic list;
  mutable error_count : int;
  (* Set by a leading [OPTIONS] pragma that names [--html-syntax]. Only
     significant tokens other than pragmas end the leading pragmas. *)
  mutable markup : bool;
  mutable leading : bool;
  mutable frames : frame list;
  mutable frame_count : int;
}

let source tokens = tokens.source
let markup tokens = tokens.markup
let count tokens = tokens.count
let diagnostics tokens = List.rev tokens.errors
let has_errors tokens = tokens.error_count <> 0

let omitted_diagnostics tokens =
  max 0 (tokens.error_count - tokens.max_diagnostics)

(* A kind and its byte. A table would be shared mutable state; two matches are
   not, and compile to the same lookup. *)
let[@zero_alloc] kind_of_code = function
  | 0 -> Name
  | 1 -> Keyword
  | 2 -> Decimal
  | 3 -> String
  | 4 -> Character
  | 5 -> Whitespace
  | 6 -> Newline
  | 7 -> Bom
  | 8 -> Line_comment
  | 9 -> Block_comment
  | 10 -> Pragma
  | 11 -> Hole
  | 12 -> Underscore
  | 13 -> Left_paren
  | 14 -> Right_paren
  | 15 -> Left_brace
  | 16 -> Right_brace
  | 17 -> Dot
  | 18 -> Semicolon
  | 19 -> At
  | 20 -> Colon
  | 21 -> Equals
  | 22 -> Arrow
  | 23 -> Lambda
  | 24 -> Forall
  | 25 -> Bar
  | 26 -> Invalid
  | 28 -> Left_instance
  | 29 -> Right_instance
  | 30 -> Natural
  | 31 -> Negative
  | 32 -> Exponent
  | 33 -> Markup_open
  | 34 -> Markup_close
  | 35 -> Markup_text
  | 36 -> Tag_open
  | 37 -> End_tag_open
  | 38 -> Tag_close
  | 39 -> Self_close
  | _ -> End

let[@zero_alloc] kind_code = function
  | Name -> 0
  | Keyword -> 1
  | Decimal -> 2
  | Natural -> 30
  | Negative -> 31
  | Exponent -> 32
  | String -> 3
  | Character -> 4
  | Whitespace -> 0x85
  | Newline -> 0x86
  | Bom -> 0x87
  | Line_comment -> 0x88
  | Block_comment -> 0x89
  | Pragma -> 10
  | Hole -> 11
  | Underscore -> 12
  | Left_paren -> 13
  | Right_paren -> 14
  | Left_brace -> 15
  | Right_brace -> 16
  | Dot -> 17
  | Semicolon -> 18
  | At -> 19
  | Colon -> 20
  | Equals -> 21
  | Arrow -> 22
  | Lambda -> 23
  | Forall -> 24
  | Bar -> 25
  | Invalid -> 26
  | End -> 27
  | Left_instance -> 28
  | Right_instance -> 29
  | Markup_open -> 33
  | Markup_close -> 34
  | Markup_text -> 35
  | Tag_open -> 36
  | End_tag_open -> 37
  | Tag_close -> 38
  | Self_close -> 39

external get64 : (bytes[@local_opt]) -> int -> (int64[@local_opt]) @@ portable
  = "%caml_bytes_get64u"

(* Only trivia codes have bit seven set. Move each flag to bit zero of
   its byte. Multiplication by [ones] sums the flags in the high byte
   in either byte order. No partial sum exceeds eight, so no carry can
   reach the next byte. *)
let[@zero_alloc strict] significant_count tokens =
  let kinds = tokens.kinds in
  let count = tokens.count in
  let ones = 0x0101_0101_0101_0101L in
  let mutable trivia = 0 in
  let mutable index = 0 in
  while index <= count - 8 do
    let word = get64 kinds index in
    let flags = Int64.logand (Int64.shift_right_logical word 7) ones in
    let sum = Int64.shift_right_logical (Int64.mul flags ones) 56 in
    trivia <- trivia + Int64.to_int sum;
    index <- index + 8
  done;
  for i = index to count - 1 do
    trivia <- trivia + (Char.code (Bytes.unsafe_get kinds i) lsr 7)
  done;
  count - trivia

external get32 : Bytes.t -> int -> int32 @@ portable = "%caml_bytes_get32u"

external set32 : Bytes.t -> int -> int32 -> unit @@ portable
  = "%caml_bytes_set32u"

(* Each row shares its end offset with the start of the next row. Reserve
   one final offset so even the last token can read four words at capacity. *)
let field_bytes = 12
let fields_size capacity = (capacity * field_bytes) + 4

(* Offsets below 2^31 fit a 32-bit word; [scan] refuses longer sources. *)
let[@inline] field tokens index slot =
  Int32.to_int (get32 tokens.fields ((index * field_bytes) + (slot * 4)))

let[@inline] is_end tokens index =
  if index < tokens.count && index >= 0 then false
  else if index = tokens.count then true
  else invalid_arg "Lex.token: invalid index"

let[@inline] stored_kind tokens index =
  kind_of_code (Char.code (Bytes.unsafe_get tokens.kinds index) land 0x7f)

let[@zero_alloc] kind tokens index =
  if is_end tokens index then End else stored_kind tokens index

(* Use the same high bit as [significant_count]. The caller has already
   scanned the source, so only occupied rows can reach the callback. *)
let[@inline always] iter_significant tokens (visit @ local) =
  let mutable position = 0 in
  let mutable previous_line = 0 in
  for index = 0 to tokens.count - 1 do
    if Char.code (Bytes.unsafe_get tokens.kinds index) land 0x80 = 0 then (
      let line = field tokens index 1 in
      visit ~position ~index ~begins_line:(line <> previous_line);
      previous_line <- line;
      position <- position + 1)
  done

let[@zero_alloc] line tokens index =
  if is_end tokens index then tokens.line else field tokens index 1

let[@zero_alloc] column tokens index =
  if is_end tokens index then tokens.column else field tokens index 2

let[@inline] range tokens index =
  let start = field tokens index 0 in
  let stop = field tokens index 3 in
  #(start, stop - start)

(* Read two consecutive native-endian int32 fields with one unaligned
   load. Sign-extend each half just as [field] does for a single word. *)
let[@inline always] [@zero_alloc strict] field_pair fields base =
  let pair = get64 fields base in
  let low = Int32.to_int (Int64.to_int32 pair) in
  let high = Int64.to_int (Int64.shift_right pair 32) in
  if Sys.big_endian then #(high, low) else #(low, high)

let[@zero_alloc] token tokens index =
  if is_end tokens index then
    #{
       kind = End;
       start = tokens.position;
       length = 0;
       line = tokens.line;
       column = tokens.column;
     }
  else
    let base = index * field_bytes in
    let #(start, line) = field_pair tokens.fields base in
    let #(column, stop) = field_pair tokens.fields (base + 8) in
    #{
       kind = stored_kind tokens index;
       start;
       length = stop - start;
       line;
       column;
     }

let text tokens index =
  let token = token tokens index in
  String.sub tokens.bytes token.#start token.#length

let[@zero_alloc] equal_range tokens start length word =
  length = String.length word
  && Source.equal_slice tokens.source ~start (Source.of_string word)
       ~other_start:0 ~length

let[@zero_alloc] matches tokens index word =
  if is_end tokens index then String.length word = 0
  else
    let #(start, length) = range tokens index in
    equal_range tokens start length word

let[@zero_alloc] is_trivia = function
  | Whitespace | Newline | Bom | Line_comment | Block_comment -> true
  | _ -> false

let kind_name = function
  | Name -> "name"
  | Keyword -> "keyword"
  | Decimal -> "decimal"
  | Natural -> "natural"
  | Negative -> "negative"
  | Exponent -> "exponent"
  | String -> "string"
  | Character -> "character"
  | Whitespace -> "whitespace"
  | Newline -> "newline"
  | Bom -> "bom"
  | Line_comment -> "line_comment"
  | Block_comment -> "block_comment"
  | Pragma -> "pragma"
  | Hole -> "hole"
  | Underscore -> "underscore"
  | Left_paren -> "left_paren"
  | Right_paren -> "right_paren"
  | Left_brace -> "left_brace"
  | Right_brace -> "right_brace"
  | Dot -> "dot"
  | Semicolon -> "semicolon"
  | At -> "at"
  | Colon -> "colon"
  | Equals -> "equals"
  | Arrow -> "arrow"
  | Lambda -> "lambda"
  | Forall -> "forall"
  | Bar -> "bar"
  | Invalid -> "invalid"
  | End -> "end"
  | Left_instance -> "left_instance"
  | Right_instance -> "right_instance"
  | Markup_open -> "markup_open"
  | Markup_close -> "markup_close"
  | Markup_text -> "markup_text"
  | Tag_open -> "tag_open"
  | End_tag_open -> "end_tag_open"
  | Tag_close -> "tag_close"
  | Self_close -> "self_close"

let report tokens error start length =
  if tokens.error_count < tokens.max_diagnostics then
    tokens.errors <- { error; start; length } :: tokens.errors;
  tokens.error_count <- tokens.error_count + 1

let at_end tokens = tokens.position = String.length tokens.bytes

let starts_with tokens word =
  String.length word <= String.length tokens.bytes - tokens.position
  && equal_range tokens tokens.position (String.length word) word

let advance tokens =
  let decoded = Utf8.decode tokens.bytes ~offset:tokens.position in
  if decoded.#scalar < 0 then report tokens Invalid_utf8 tokens.position 1;
  let width =
    if
      decoded.#scalar = 13
      && tokens.position + 1 < String.length tokens.bytes
      && tokens.bytes.[tokens.position + 1] = '\n'
    then 2
    else decoded.#width
  in
  tokens.position <- tokens.position + width;
  if decoded.#scalar = 10 || decoded.#scalar = 13 then (
    tokens.line <- tokens.line + 1;
    tokens.column <- 1)
  else if decoded.#scalar = 9 then
    tokens.column <- tokens.column + (8 - ((tokens.column - 1) land 7))
  else tokens.column <- tokens.column + 1

let grow tokens =
  let capacity = tokens.capacity in
  let limit = tokens.token_limit in
  if capacity >= limit then raise (Resource_exhausted Tokens);
  let size = min limit (2 * capacity) in
  let kinds = Bytes.create size in
  Bytes.blit tokens.kinds 0 kinds 0 capacity;
  let fields = Bytes.create (fields_size size) in
  Bytes.blit tokens.fields 0 fields 0 (capacity * field_bytes);
  tokens.kinds <- kinds;
  tokens.fields <- fields;
  tokens.capacity <- size

let[@inline] emit tokens kind start line column =
  let index = tokens.count in
  if index = tokens.capacity then grow tokens;
  Bytes.unsafe_set tokens.kinds index (Char.unsafe_chr (kind_code kind));
  let base = index * field_bytes in
  let fields = tokens.fields in
  set32 fields base (Int32.of_int start);
  set32 fields (base + 4) (Int32.of_int line);
  set32 fields (base + 8) (Int32.of_int column);
  tokens.count <- index + 1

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

let[@inline always] contains_byte (word @ local) (repeated @ local) =
  let difference = Int64.logxor word repeated in
  let low = Int64.sub difference 0x0101_0101_0101_0101L in
  Int64.logand
    (Int64.logand low (Int64.logxor difference (-1L)))
    0x8080_8080_8080_8080L
  <> 0L

(* Skip bytes that are plain and are neither [first] nor [second]. Each is
   one column wide, so the column moves with the position. *)
let[@zero_alloc strict] skip_plain tokens first second =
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

let scan_nested tokens ~opening ~closing ~error start =
  if tokens.max_depth = 0 then raise (Resource_exhausted Nesting);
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
        if !depth = tokens.max_depth then raise (Resource_exhausted Nesting);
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

let scan_line_comment tokens =
  let finished = ref false in
  while not !finished do
    skip_plain tokens '\n' '\n';
    if at_end tokens then finished := true
    else
      match String.unsafe_get tokens.bytes tokens.position with
      | '\n' | '\r' -> finished := true
      | _ -> advance tokens
  done

let literal_space = Unicode.is_space

let scan_quoted tokens quote start =
  advance tokens;
  let space () =
    (not (at_end tokens))
    && literal_space (Utf8.decode tokens.bytes ~offset:tokens.position).#scalar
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
    report tokens Unterminated_literal start (tokens.position - start)

(* The caller has already recognized one non-space scalar. Count it once,
   then skip ASCII word runs and decode only the following high bytes. *)
let[@zero_alloc] scan_word tokens ~first_width =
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

let scan_space tokens =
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
  if start = stop || not (is_digit (String.unsafe_get bytes start)) then Name
  else
    let ending = decimal_end bytes (start + 1) stop in
    if ending = stop then Decimal
    else if bytes.[ending] = 'e' || bytes.[ending] = 'E' then
      let first = ending + 1 in
      let first =
        if first < stop && (bytes.[first] = '+' || bytes.[first] = '-') then
          first + 1
        else first
      in
      if first < stop && decimal_end bytes first stop = stop then Exponent
      else Name
    else if String.unsafe_get bytes ending = '_' then
      if digits bytes 10 (ending + 1) stop true then Natural else Name
    else
      let base = radix bytes start stop in
      if base <> 10 && digits bytes base (start + 2) stop true then Natural
      else Name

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

let[@zero_alloc] natural tokens index =
  let token = token tokens index in
  match token.#kind with
  | Decimal | Natural | Negative ->
      let stop = token.#start + token.#length in
      let start = token.#start + if token.#kind = Negative then 1 else 0 in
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
    | Name -> Name
    | Exponent -> Exponent
    | _ -> Negative
  else natural_kind bytes start stop

let classify_name tokens start length =
  let bytes = tokens.bytes in
  let stop = start + length in
  let number = number_kind bytes start stop in
  if number <> Name then number
  else
    let reserved first last =
      number_kind bytes first last <> Name || keyword bytes first (last - first)
    in
    let rec valid part =
      let index = next_underscore bytes part stop in
      if index = stop then part = start || not (reserved part index)
      else
        (index = start || (part <> index && not (reserved part index)))
        && valid (index + 1)
    in
    if valid start then Name
    else (
      report tokens Invalid_name start length;
      Invalid)

(* When the first scalar fills the entire word, it determines the kind.
   Longer spellings still need keyword, number and mixfix checks. *)
let[@zero_alloc strict] ascii_word = function
  | ':' -> Colon
  | '=' -> Equals
  | '\\' -> Lambda
  | '|' -> Bar
  | '?' -> Hole
  | '_' -> Underscore
  | '0' .. '9' -> Decimal
  | _ -> Name

let[@zero_alloc strict] unicode_word = function
  | 0x03bb -> Lambda (* λ *)
  | 0x2192 -> Arrow (* → *)
  | 0x2200 -> Forall (* ∀ *)
  | 0x2983 -> Left_instance (* ⦃ *)
  | 0x2984 -> Right_instance (* ⦄ *)
  | _ -> Name

let classify_long_word tokens start length =
  let bytes = tokens.bytes in
  if same bytes start length "->" then Arrow
  else if same bytes start length "forall" then Forall
  else if keyword bytes start length then Keyword
  else classify_name tokens start length

(* One ASCII byte that is neither a tab nor a line end. *)
let[@inline] bump tokens =
  tokens.position <- tokens.position + 1;
  tokens.column <- tokens.column + 1

(* A name cannot start with a backslash and a letter, as in Agda's lexer
   ([@start]): [\x → x] is a lambda. A backslash before any other name
   character starts a name. Agda reads every non-ASCII letter as a letter. *)
let lambda_before tokens position =
  let bytes = tokens.bytes in
  position < String.length bytes
  &&
  match String.unsafe_get bytes position with
  | 'a' .. 'z' | 'A' .. 'Z' | '_' -> true
  | c when Char.code c >= 0x80 ->
      let decoded = Utf8.decode bytes ~offset:position in
      decoded.#scalar >= 0 && Unicode.is_alpha decoded.#scalar
  | _ -> false

let scan_ascii tokens start first =
  let bytes = tokens.bytes in
  let next =
    if start + 1 < String.length bytes then String.unsafe_get bytes (start + 1)
    else '\000'
  in
  match first with
  | '-' when next = '-' ->
      scan_line_comment tokens;
      Line_comment
  | '{' when next = '-' ->
      let pragma = starts_with tokens "{-#" in
      scan_nested tokens ~opening:"{-" ~closing:"-}" ~error:Unterminated_comment
        start;
      if pragma then Pragma else Block_comment
  | '{' when next = '!' ->
      scan_nested tokens ~opening:"{!" ~closing:"!}" ~error:Unterminated_hole
        start;
      Hole
  | '(' ->
      bump tokens;
      Left_paren
  | ')' ->
      bump tokens;
      Right_paren
  | '{' ->
      bump tokens;
      Left_brace
  | '}' ->
      bump tokens;
      Right_brace
  | '.' ->
      bump tokens;
      Dot
  | ';' ->
      bump tokens;
      Semicolon
  | '@' ->
      bump tokens;
      At
  | '"' ->
      scan_quoted tokens '"' start;
      String
  | '\'' ->
      scan_quoted tokens '\'' start;
      Character
  | '\\' when lambda_before tokens (start + 1) ->
      bump tokens;
      Lambda
  | _ ->
      let length = scan_word tokens ~first_width:1 in
      if length = 1 then ascii_word first
      else classify_long_word tokens start length

let scan_agda tokens =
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
        Whitespace)
      else if first = '\n' then (
        tokens.position <- start + 1;
        tokens.line <- line + 1;
        tokens.column <- 1;
        Newline)
      else if first = '\r' then (
        advance tokens;
        Newline)
      else if flags land control_flag <> 0 then (
        advance tokens;
        report tokens Control_character start (tokens.position - start);
        Invalid)
      else scan_ascii tokens start first
    else if start = 0 && starts_with tokens "\xef\xbb\xbf" then (
      tokens.position <- 3;
      Bom)
    else
      let decoded = Utf8.decode bytes ~offset:start in
      if decoded.#scalar < 0 then (
        advance tokens;
        Invalid)
      else if Utf8.is_space decoded.#scalar then (
        scan_space tokens;
        Whitespace)
      else
        let length = scan_word tokens ~first_width:decoded.#width in
        if length = decoded.#width then unicode_word decoded.#scalar
        else classify_long_word tokens start length
  in
  emit tokens kind start line column

(* Markup: the Ag2O [--html-syntax] extension. Every function below emits
   exactly one token that starts at the current position and moves past at
   least one byte, as [scan_agda] does. *)

let markup_option = "--html-syntax"
let markup_opening = "html\xe2\x9f\xa6"
let markup_closing = "\xe2\x9f\xa7"

(* Whether a pragma is [{-# OPTIONS … #-}] with [--html-syntax] among its
   words. *)
let enables_markup tokens start length =
  let bytes = tokens.bytes in
  let stop =
    if length >= 6 && same bytes (start + length - 3) 3 "#-}" then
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
let note_leading tokens =
  let index = tokens.count - 1 in
  match stored_kind tokens index with
  | Pragma ->
      (* The next boundary is still the live scanner position. *)
      let start = field tokens index 0 in
      if enables_markup tokens start (tokens.position - start) then
        tokens.markup <- true
  | kind -> if not (is_trivia kind) then tokens.leading <- false

let push tokens frame =
  if tokens.frame_count >= tokens.max_depth then
    raise (Resource_exhausted Nesting);
  tokens.frames <- frame :: tokens.frames;
  tokens.frame_count <- tokens.frame_count + 1

let pop tokens =
  match tokens.frames with
  | [] -> ()
  | _ :: rest ->
      tokens.frames <- rest;
      tokens.frame_count <- tokens.frame_count - 1

(* [⟧] closes the innermost markup block and every mode it opened. *)
let rec close_block tokens =
  match tokens.frames with
  | [] -> ()
  | Block _ :: _ -> pop tokens
  | _ :: _ ->
      pop tokens;
      close_block tokens

let opens_markup tokens =
  tokens.markup
  && String.unsafe_get tokens.bytes tokens.position = 'h'
  && starts_with tokens markup_opening

let open_markup tokens =
  let start = tokens.position and line = tokens.line in
  let column = tokens.column in
  for _ = 1 to 4 do
    bump tokens
  done;
  advance tokens;
  emit tokens Markup_open start line column;
  push tokens (Block start)

let[@inline] ascii_letter = function
  | 'a' .. 'z' | 'A' .. 'Z' -> true
  | _ -> false

let next_byte tokens =
  let next = tokens.position + 1 in
  if next < String.length tokens.bytes then String.unsafe_get tokens.bytes next
  else '\000'

let markup_comment tokens start line column =
  scan_nested tokens ~opening:"{-" ~closing:"-}" ~error:Unterminated_comment
    start;
  emit tokens Block_comment start line column

let open_splice tokens start line column =
  bump tokens;
  emit tokens Left_brace start line column;
  push tokens (Splice { start; braces = 0; fresh = true })

(* Between tags: a tag, a splice, a comment, the end of the block, or a run
   of text up to one of those. *)
let scan_content tokens =
  let bytes = tokens.bytes in
  let start = tokens.position and line = tokens.line in
  let column = tokens.column in
  match String.unsafe_get bytes start with
  | '<' ->
      let closing = next_byte tokens = '/' in
      bump tokens;
      if closing then bump tokens;
      emit tokens (if closing then End_tag_open else Tag_open) start line column;
      push tokens (Tag { start; closing })
  | '{' when next_byte tokens = '-' -> markup_comment tokens start line column
  | '{' -> open_splice tokens start line column
  | '\xe2' when starts_with tokens markup_closing ->
      advance tokens;
      emit tokens Markup_close start line column;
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
      emit tokens Markup_text start line column

(* A tag has closed. An element that a splice holds ends with the tag that
   closes its outermost element. *)
let tag_closed tokens ~closing ~self =
  pop tokens;
  match tokens.frames with
  | Element { start; depth } :: _ ->
      let depth =
        if self then depth else if closing then depth - 1 else depth + 1
      in
      pop tokens;
      if depth > 0 then push tokens (Element { start; depth })
  | _ -> ()

let[@inline] tag_delimiter = function
  | '=' | '>' | '/' | '<' | '{' | '}' | '"' | '\'' -> true
  | _ -> false

(* Inside [<…>]: blanks, names, [=], string values, splices, and the end of
   the tag. Other delimiters are invalid on their own. *)
let scan_tag tokens ~closing =
  let bytes = tokens.bytes in
  let start = tokens.position and line = tokens.line in
  let column = tokens.column in
  let first = String.unsafe_get bytes start in
  let space =
    if Char.code first < 0x80 then flag bytes start land space_flag <> 0
    else Utf8.is_space (Utf8.decode bytes ~offset:start).#scalar
  in
  if space || first = '\n' || first = '\r' then scan_agda tokens
  else
    match first with
    | '>' ->
        bump tokens;
        emit tokens Tag_close start line column;
        tag_closed tokens ~closing ~self:false
    | '/' when next_byte tokens = '>' ->
        bump tokens;
        bump tokens;
        emit tokens Self_close start line column;
        tag_closed tokens ~closing ~self:true
    | '=' ->
        bump tokens;
        emit tokens Equals start line column
    | '"' ->
        scan_quoted tokens '"' start;
        emit tokens String start line column
    | '{' when next_byte tokens = '-' -> markup_comment tokens start line column
    | '{' -> open_splice tokens start line column
    | '\xe2' when starts_with tokens markup_closing ->
        advance tokens;
        emit tokens Markup_close start line column;
        close_block tokens
    | c when tag_delimiter c || flag bytes start land control_flag <> 0 ->
        advance tokens;
        report tokens Invalid_markup start (tokens.position - start);
        emit tokens Invalid start line column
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
        emit tokens Name start line column

(* Agda between the braces of a splice. Its first token may instead start
   the one element or fragment the splice holds. *)
let scan_splice tokens ~start ~braces ~fresh rest =
  if
    fresh
    && String.unsafe_get tokens.bytes tokens.position = '<'
    && (ascii_letter (next_byte tokens) || next_byte tokens = '>')
  then (
    tokens.frames <- Splice { start; braces; fresh = false } :: rest;
    push tokens (Element { start = tokens.position; depth = 0 });
    scan_content tokens)
  else if opens_markup tokens then (
    tokens.frames <- Splice { start; braces; fresh = false } :: rest;
    open_markup tokens)
  else (
    scan_agda tokens;
    match stored_kind tokens (tokens.count - 1) with
    | Left_brace ->
        tokens.frames <-
          Splice { start; braces = braces + 1; fresh = false } :: rest
    | Right_brace ->
        if braces = 0 then pop tokens
        else
          tokens.frames <-
            Splice { start; braces = braces - 1; fresh = false } :: rest
    | kind ->
        if fresh && not (is_trivia kind) then
          tokens.frames <- Splice { start; braces; fresh = false } :: rest)

let scan_one tokens =
  match tokens.frames with
  | [] ->
      if opens_markup tokens then open_markup tokens
      else (
        scan_agda tokens;
        if tokens.leading then note_leading tokens)
  | Splice { start; braces; fresh } :: rest ->
      scan_splice tokens ~start ~braces ~fresh rest
  | (Block _ | Element _) :: _ -> scan_content tokens
  | Tag { closing; _ } :: _ -> scan_tag tokens ~closing

(* The innermost splice or block left open at the end of the source. *)
let finish_markup tokens =
  let stop = String.length tokens.bytes in
  let rec innermost = function
    | [] -> ()
    | Splice { start; _ } :: _ ->
        report tokens Unterminated_splice start (stop - start)
    | Block start :: _ -> report tokens Unterminated_markup start (stop - start)
    | (Element _ | Tag _) :: rest -> innermost rest
  in
  innermost tokens.frames

let create ?(max_bytes = 16 * 1024 * 1024) ?(max_tokens = 1_000_000)
    ?(max_depth = 256) ?(max_diagnostics = 64) source =
  if max_bytes < 0 || max_tokens < 0 || max_depth < 0 || max_diagnostics < 0
  then invalid_arg "Lex.scan: negative limit";
  (* Positions are stored in 32-bit words. *)
  let length = Source.length source in
  if length > max_bytes || length > 0x7fff_ffff then
    raise (Resource_exhausted Source_bytes);
  (* Every concrete token consumes a byte. Allow four extra bytes for
     the end offset, even when all the slots are occupied. *)
  let token_limit =
    min max_tokens (min length ((Sys.max_string_length - 4) / field_bytes))
  in
  let capacity = min 64 token_limit in
  {
    source;
    bytes = Source.bytes source;
    token_limit;
    max_depth;
    max_diagnostics;
    kinds = Bytes.create capacity;
    fields = Bytes.create (fields_size capacity);
    capacity;
    count = 0;
    position = 0;
    line = 1;
    column = 1;
    errors = [];
    error_count = 0;
    markup = false;
    leading = true;
    frames = [];
    frame_count = 0;
  }

let finish tokens =
  finish_markup tokens;
  (* Publish the final boundary only after all tokens have been emitted. *)
  set32 tokens.fields
    (tokens.count * field_bytes)
    (Int32.of_int tokens.position);
  tokens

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
  else
    while not (at_end tokens) do
      scan_agda tokens
    done;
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
        let word = load64 bytes position in
        if
          Int64.logand word 0x8080_8080_8080_8080L = 0L
          && not (contains_byte word 0x5c5c_5c5c_5c5c_5c5cL)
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
      if begins "````" || begins "~~~" then raise Malformed_literate
      else if ends "```" || ends "```agda" then Code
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
      else scan_agda tokens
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

let tree store tokens =
  let children =
    Array.init tokens.count (fun index ->
        let token = token tokens index in
        let kind =
          match token.#kind with
          | Whitespace | Newline | Bom -> Tree.Space
          | Line_comment | Block_comment | Pragma -> Tree.Comment
          | Invalid -> Tree.Error
          | _ -> Tree.Text
        in
        Tree.token store kind tokens.source ~start:token.#start
          ~length:token.#length)
  in
  Tree.node store Tree.Root children
