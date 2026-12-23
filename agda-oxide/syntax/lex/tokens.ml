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

(* Whether [word] occurs at [start] and ends at or before [stop]. *)
let spells_at bytes stop start word =
  let length = String.length word in
  let rec matches index =
    index = length
    || (bytes.[start + index] = word.[index] && matches (index + 1))
  in
  stop - start >= length && matches 0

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

(* A caller that admits a longer source also admits its tokens. *)
let create ?(max_bytes = 16 * 1024 * 1024)
    ?(max_tokens = max 1_000_000 (max_bytes / 4)) ?(max_depth = 256)
    ?(max_diagnostics = 64) source =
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

let close_ranges tokens =
  (* Publish the final boundary only after all tokens have been emitted. *)
  set32 tokens.fields
    (tokens.count * field_bytes)
    (Int32.of_int tokens.position);
  tokens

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
