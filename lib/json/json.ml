type t =
  | Null
  | Bool of bool
  | Number of string
  | String of string
  | Array of t list
  | Object of (string * t) list

type error = { offset : int; message : string }

exception Error of error
exception Resource_exhausted
exception Duplicate_member of string

let null = Null
let bool value = Bool value
let int value = Number (string_of_int value)
let string value = String value
let array values = Array values
let object_ fields = Object fields

let limits max_bytes max_nodes max_depth =
  if max_bytes < 0 || max_nodes < 0 || max_depth < 0 then
    invalid_arg "Json: negative limit"

type reader = {
  text : string @@ global;
  length : int;
  mutable offset : int;
  mutable remaining : int;
}

let fail (reader @ local) message =
  raise (Error { offset = reader.offset; message })

let peek (reader @ local) =
  if reader.offset = reader.length then '\000' else reader.text.[reader.offset]

let rec skip_space (reader @ local) byte =
  match byte with
  | ' ' | '\t' | '\n' | '\r' ->
      reader.offset <- reader.offset + 1;
      skip_space reader (peek reader)
  | byte -> byte

let[@inline always] peek_nonspace (reader @ local) =
  let byte = peek reader in
  if byte > ' ' then byte else skip_space reader byte

let expect (reader @ local) byte =
  if reader.offset = reader.length || peek reader <> byte then
    fail reader "unexpected JSON byte";
  reader.offset <- reader.offset + 1

let spend (reader @ local) =
  if reader.remaining = 0 then raise Resource_exhausted;
  reader.remaining <- reader.remaining - 1

let[@inline always] hex_value = function
  | '0' .. '9' as byte -> Char.code byte - 48
  | 'a' .. 'f' as byte -> Char.code byte - 87
  | 'A' .. 'F' as byte -> Char.code byte - 55
  | _ -> -1

let hex (reader @ local) =
  if reader.offset = reader.length then fail reader "truncated Unicode escape";
  let value = hex_value (String.unsafe_get reader.text reader.offset) in
  if value < 0 then fail reader "invalid Unicode escape";
  reader.offset <- reader.offset + 1;
  value

let utf16_slow (reader @ local) =
  let value = ref 0 in
  for _ = 1 to 4 do
    value := (!value lsl 4) lor hex reader
  done;
  !value

let utf16 (reader @ local) =
  let start = reader.offset in
  if reader.length - start < 4 then utf16_slow reader
  else
    let text = reader.text in
    let first = hex_value (String.unsafe_get text start) in
    let second = hex_value (String.unsafe_get text (start + 1)) in
    let third = hex_value (String.unsafe_get text (start + 2)) in
    let fourth = hex_value (String.unsafe_get text (start + 3)) in
    if first lor second lor third lor fourth < 0 then utf16_slow reader
    else (
      reader.offset <- start + 4;
      (first lsl 12) lor (second lsl 8) lor (third lsl 4) lor fourth)

let escaped_scalar (reader @ local) =
  if reader.offset = reader.length then fail reader "truncated string escape";
  let byte = reader.text.[reader.offset] in
  reader.offset <- reader.offset + 1;
  match byte with
  | '"' -> 34
  | '\\' -> 92
  | '/' -> 47
  | 'b' -> 8
  | 'f' -> 12
  | 'n' -> 10
  | 'r' -> 13
  | 't' -> 9
  | 'u' ->
      let first = utf16 reader in
      if first >= 0xd800 && first <= 0xdbff then (
        expect reader '\\';
        expect reader 'u';
        let second = utf16 reader in
        if second < 0xdc00 || second > 0xdfff then
          fail reader "expected low surrogate";
        0x10000 + ((first - 0xd800) lsl 10) + second - 0xdc00)
      else if first >= 0xdc00 && first <= 0xdfff then
        fail reader "unpaired low surrogate"
      else first
  | _ -> fail reader "invalid string escape"

external load64 : (string[@local_opt]) -> int -> (int64[@local_opt]) @@ portable
  = "%caml_string_get64u"

let[@inline always] contains_byte (word @ local) (repeated @ local) =
  let difference = Int64.logxor word repeated in
  Int64.logand
    (Int64.logand
       (Int64.sub difference 0x0101_0101_0101_0101L)
       (Int64.logxor difference (-1L)))
    0x8080_8080_8080_8080L
  <> 0L

let[@zero_alloc strict] plain_end (text @ local) offset length =
  let mutable position = offset in
  (* An ordinary ASCII byte has bit 5 or 6 set and bit 7 clear. Check only
     complete words; refine candidates one byte at a time in source order. *)
  while
    position <= length - 8
    &&
    let word = load64 text position in
    Int64.logand word 0x8080_8080_8080_8080L = 0L
    && Int64.logand
         (Int64.logor word (Int64.shift_left word 1))
         0x4040_4040_4040_4040L
       = 0x4040_4040_4040_4040L
    && (not (contains_byte word 0x2222_2222_2222_2222L))
    && not (contains_byte word 0x5c5c_5c5c_5c5c_5c5cL)
  do
    position <- position + 8
  done;
  while
    position < length
    &&
    let byte = String.unsafe_get text position in
    Char.code byte >= 32 && Char.code byte < 128 && byte <> '"' && byte <> '\\'
  do
    position <- position + 1
  done;
  position

let[@zero_alloc] rec string_span (reader @ local) =
  let offset = reader.offset in
  if offset = reader.length then fail reader "unterminated string";
  match String.unsafe_get reader.text offset with
  | ('"' | '\\') as delimiter -> delimiter
  | byte when Char.code byte < 32 -> fail reader "unescaped control byte"
  | byte when Char.code byte < 128 ->
      reader.offset <- plain_end reader.text (offset + 1) reader.length;
      string_span reader
  | _ ->
      let decoded = Utf8.decode reader.text ~offset in
      if decoded.#scalar < 0 then fail reader "invalid UTF-8 string";
      reader.offset <- offset + decoded.#width;
      string_span reader

let[@zero_alloc] scan_escapes (reader @ local) prefix (output : bytes or_null) =
  let mutable used = prefix in
  let mutable delimiter = '\\' in
  while delimiter = '\\' do
    reader.offset <- reader.offset + 1;
    let scalar = escaped_scalar reader in
    let width =
      match output with
      | Null -> Uchar.utf_8_byte_length (Uchar.unsafe_of_int scalar)
      | This bytes when scalar < 0x80 ->
          Bytes.unsafe_set bytes used (Char.unsafe_chr scalar);
          1
      | This bytes -> Utf8.encode_into bytes ~offset:used scalar
    in
    used <- used + width;
    let start = reader.offset in
    delimiter <- string_span reader;
    let length = reader.offset - start in
    (match output with
    | Null -> ()
    | This bytes ->
        if length <> 0 then
          Bytes.blit_string reader.text start bytes used length);
    used <- used + length
  done;
  used

let read_string (reader @ local) =
  expect reader '"';
  let first = reader.offset in
  let delimiter = string_span reader in
  let prefix = reader.offset - first in
  let text =
    if delimiter = '"' then String.sub reader.text first prefix
    else
      (* Validate and size the escaped string before allocating its exact
         output. Replay against the same immutable input to fill it. *)
      let length = scan_escapes reader prefix Null in
      let output = Bytes.create length in
      Bytes.blit_string reader.text first output 0 prefix;
      reader.offset <- first + prefix;
      ignore (scan_escapes reader prefix (This output));
      Bytes.unsafe_to_string output
  in
  reader.offset <- reader.offset + 1;
  text

let digit = function '0' .. '9' -> true | _ -> false

let[@inline always] scan_digits (reader @ local) start =
  let mutable stop = start in
  while stop < reader.length && digit (String.unsafe_get reader.text stop) do
    stop <- stop + 1
  done;
  reader.offset <- stop

let required_digits (reader @ local) =
  let start = reader.offset in
  scan_digits reader start;
  if reader.offset = start then fail reader "expected decimal digit"

let single_digits = Iarray.init 10 int

let number (reader @ local) initial =
  let first = reader.offset in
  let first_digit =
    if initial <> '-' then initial
    else (
      reader.offset <- first + 1;
      peek reader)
  in
  (match first_digit with
  | '0' -> reader.offset <- reader.offset + 1
  | '1' .. '9' -> scan_digits reader (reader.offset + 1)
  | _ -> fail reader "expected number");
  let suffix =
    match peek reader with
    | '.' ->
        reader.offset <- reader.offset + 1;
        required_digits reader;
        peek reader
    | byte -> byte
  in
  if suffix = 'e' || suffix = 'E' then (
    reader.offset <- reader.offset + 1;
    (match peek reader with
    | '+' | '-' -> reader.offset <- reader.offset + 1
    | _ -> ());
    required_digits reader);
  let length = reader.offset - first in
  if length = 1 then Iarray.get single_digits (Char.code initial - Char.code '0')
  else Number (String.sub reader.text first length)

let[@inline always] literal (reader @ local) text value =
  (* Dispatch has matched the first byte. Publish the end of the literal or
     the offset of the first mismatch, including a truncated suffix. *)
  let first = reader.offset in
  let length = String.length text in
  for index = 1 to length - 1 do
    let offset = first + index in
    if offset = reader.length || reader.text.[offset] <> text.[index] then (
      reader.offset <- offset;
      fail reader "unexpected JSON byte")
  done;
  reader.offset <- first + length;
  value

let[@inline always] more_elements (reader @ local) =
  let more =
    match peek_nonspace reader with
    | ']' -> false
    | ',' -> true
    | _ -> fail reader "expected array separator"
  in
  reader.offset <- reader.offset + 1;
  more

let rec read_value (reader @ local) ~max_depth depth =
  if depth > max_depth then raise Resource_exhausted;
  spend reader;
  match peek_nonspace reader with
  | 'n' -> literal reader "null" Null
  | 't' -> literal reader "true" (Bool true)
  | 'f' -> literal reader "false" (Bool false)
  | '"' -> String (read_string reader)
  | ('-' | '0' .. '9') as initial -> number reader initial
  | '[' ->
      reader.offset <- reader.offset + 1;
      (* Link two cells per tail call on long arrays. Each sibling still
         spends its own node and checks its own separator. *)
      let[@tail_mod_cons] rec elements (reader @ local) =
        let first = read_value reader ~max_depth (depth + 1) in
        if not (more_elements reader) then [ first ]
        else
          let second = read_value reader ~max_depth (depth + 1) in
          if more_elements reader then first :: second :: elements reader
          else [ first; second ]
      in
      if peek_nonspace reader = ']' then (
        reader.offset <- reader.offset + 1;
        Array [])
      else Array (elements reader)
  | '{' ->
      reader.offset <- reader.offset + 1;
      let[@tail_mod_cons] rec fields (reader @ local) =
        spend reader;
        let name = read_string reader in
        if peek_nonspace reader <> ':' then fail reader "unexpected JSON byte";
        reader.offset <- reader.offset + 1;
        let field = read_value reader ~max_depth (depth + 1) in
        match peek_nonspace reader with
        | '}' ->
            reader.offset <- reader.offset + 1;
            [ (name, field) ]
        | ',' ->
            reader.offset <- reader.offset + 1;
            ignore (peek_nonspace reader);
            (name, field) :: fields reader
        | _ -> (fail [@tailcall false]) reader "expected object separator"
      in
      if peek_nonspace reader = '}' then (
        reader.offset <- reader.offset + 1;
        Object [])
      else Object (fields reader)
  | _ -> fail reader "expected JSON value"

let parse ?(max_bytes = 16 * 1024 * 1024) ?(max_nodes = 100_000)
    ?(max_depth = 128) text =
  limits max_bytes max_nodes max_depth;
  if String.length text > max_bytes then raise Resource_exhausted;
  (* The cursor lives for this parse. Only values and diagnostics escape. *)
  let reader =
    stack_
      { text; length = String.length text; offset = 0; remaining = max_nodes }
  in
  let result = read_value reader ~max_depth 0 in
  ignore (peek_nonspace reader);
  if reader.offset <> reader.length then fail reader "trailing JSON bytes";
  result

(* Once UTF-8 has been validated, every byte with its high bit set can
   pass through unchanged. Test for bytes below 32 by moving bits 5 and
   7 into bit 6 of the same lane. Refine candidate words byte by byte. *)
let[@zero_alloc strict] unescaped_end (text @ local) offset length =
  let mutable position = offset in
  while
    position <= length - 8
    &&
    let word = load64 text position in
    let printable =
      Int64.logor word
        (Int64.logor (Int64.shift_left word 1)
           (Int64.shift_right_logical word 1))
    in
    Int64.logand printable 0x4040_4040_4040_4040L = 0x4040_4040_4040_4040L
    && (not (contains_byte word 0x2222_2222_2222_2222L))
    && not (contains_byte word 0x5c5c_5c5c_5c5c_5c5cL)
  do
    position <- position + 8
  done;
  while
    position < length
    &&
    let byte = String.unsafe_get text position in
    Char.code byte >= 32 && byte <> '"' && byte <> '\\'
  do
    position <- position + 1
  done;
  position

let control_escapes =
  Iarray.init 32 (function
    | 8 -> "\\b"
    | 9 -> "\\t"
    | 10 -> "\\n"
    | 12 -> "\\f"
    | 13 -> "\\r"
    | code -> Printf.sprintf "\\u%04x" code)

(* Count and write with the same traversal. The first pass also validates
   each string before charging its opening quote, preserving error order. *)
let render_pass ~max_bytes ~max_nodes ~max_depth (output : bytes or_null) root =
  let remaining = ref max_nodes in
  let used = ref 0 in
  let spend () =
    if !remaining = 0 then raise Resource_exhausted;
    decr remaining
  in
  let byte c =
    if !used = max_bytes then raise Resource_exhausted;
    (match output with Null -> () | This bytes -> Bytes.set bytes !used c);
    incr used
  in
  let copy text start bytes offset length =
    (* A matching native-endian load and store preserves the bytes even
       at unaligned positions inside a quoted string. *)
    match length with
    | 1 -> Bytes.set bytes offset text.[start]
    | 2 -> Bytes.set_uint16_ne bytes offset (String.get_uint16_ne text start)
    | 4 -> Bytes.set_int32_ne bytes offset (String.get_int32_ne text start)
    | 8 -> Bytes.set_int64_ne bytes offset (String.get_int64_ne text start)
    | _ -> Bytes.blit_string text start bytes offset length
  in
  let slice text start length =
    if length > max_bytes - !used then raise Resource_exhausted;
    (match output with
    | Null -> ()
    | This bytes -> copy text start bytes !used length);
    used := !used + length
  in
  let append text = slice text 0 (String.length text) in
  let escaped text prefix length =
    (* The size pass validates the entire string before the opening quote.
       The write pass sees the same immutable bytes. *)
    (match output with
    | Null ->
        let offset = Utf8.valid_prefix_length text in
        if offset <> length then
          raise (Error { offset; message = "invalid UTF-8 string" })
    | This _ -> ());
    byte '"';
    let mutable segment = 0 in
    let mutable offset = prefix in
    while offset < length do
      let c = String.unsafe_get text offset in
      if c = '"' || c = '\\' || Char.code c < 32 then (
        if offset > segment then slice text segment (offset - segment);
        (match c with
        | '"' -> append "\\\""
        | '\\' -> append "\\\\"
        | _ -> append (Iarray.get control_escapes (Char.code c)));
        offset <- offset + 1;
        segment <- offset)
      else offset <- unescaped_end text (offset + 1) length
    done;
    if segment < length then slice text segment (length - segment);
    byte '"'
  in
  let quoted text =
    let length = String.length text in
    let prefix = plain_end text 0 length in
    if prefix < length then escaped text prefix length
    else (
      if length > max_bytes - !used - 2 then raise Resource_exhausted;
      (match output with
      | Null -> ()
      | This bytes ->
          Bytes.set bytes !used '"';
          copy text 0 bytes (!used + 1) length;
          Bytes.set bytes (!used + length + 1) '"');
      used := !used + length + 2)
  in
  let rec emit depth value =
    if depth > max_depth then raise Resource_exhausted;
    spend ();
    match value with
    | Null -> append "null"
    | Bool value -> append (if value then "true" else "false")
    | Number text -> append text
    | String text -> quoted text
    | Array values ->
        byte '[';
        elements (depth + 1) true values
    | Object fields ->
        byte '{';
        members (depth + 1) true fields
  and elements depth first = function
    | [] -> byte ']'
    | value :: rest ->
        if not first then byte ',';
        emit depth value;
        elements depth false rest
  and members depth first = function
    | [] -> byte '}'
    | (name, value) :: rest ->
        spend ();
        if not first then byte ',';
        quoted name;
        byte ':';
        emit depth value;
        members depth false rest
  in
  emit 0 root;
  !used

let render ?(max_bytes = 16 * 1024 * 1024) ?(max_nodes = 100_000)
    ?(max_depth = 128) root =
  limits max_bytes max_nodes max_depth;
  (* Preserve the former buffer's diagnostic for an impossible capacity. *)
  if max_bytes > Sys.max_string_length then
    invalid_arg "Build.create: capacity or limit";
  let length = render_pass ~max_bytes ~max_nodes ~max_depth Null root in
  let output = Bytes.create length in
  ignore
    (render_pass ~max_bytes:length ~max_nodes ~max_depth (This output) root);
  (* Only the finished string escapes. No writer retains the buffer. *)
  Bytes.unsafe_to_string output

let rec find_field name remaining found = function
  | [] -> found
  | (key, value) :: rest ->
      if remaining = 0 then raise Resource_exhausted;
      let found =
        if key <> name then found
        else
          match found with
          | None -> Some value
          | Some _ -> raise (Duplicate_member name)
      in
      find_field name (remaining - 1) found rest

let object_member ?(max_fields = 100_000) fields name =
  if max_fields < 0 then invalid_arg "Json.member: negative limit";
  find_field name max_fields None fields

let member ?max_fields value name =
  let fields = match value with Object fields -> fields | _ -> [] in
  object_member ?max_fields fields name

let integer = function
  | Number text when String.length text <= 20 ->
      if
        String.contains text '.' || String.contains text 'e'
        || String.contains text 'E'
      then None
      else int_of_string_opt text
  | _ -> None
