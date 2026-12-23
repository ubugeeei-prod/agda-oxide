(* The values of string and character literals. The scanner only finds where a
   literal ends. Decoding reads its body back on request. *)

let spells_at = Tokens.spells_at

type literal = Text of string | Scalar of int

(* A scalar and the position after its spelling. A zero-width escape decodes
   to a negative scalar. *)
type decoded = #{ scalar : int; next : int }

exception Malformed of string

let malformed message = #{ scalar = raise (Malformed message); next = 0 }

(* {2 Escapes} *)

let digit = function
  | '0' .. '9' as c -> Char.code c - Char.code '0'
  | 'a' .. 'f' as c -> Char.code c - Char.code 'a' + 10
  | 'A' .. 'F' as c -> Char.code c - Char.code 'A' + 10
  | _ -> 16

(* [\x3bb], [\o101], or [\955] from its first digit. *)
let character_code bytes stop radix first =
  let rec read position value =
    if position = stop then #{ scalar = value; next = position }
    else
      let next = digit bytes.[position] in
      if next >= radix then #{ scalar = value; next = position }
      else if value > (0x10ffff - next) / radix then
        malformed "character code out of bounds"
      else read (position + 1) ((radix * value) + next)
  in
  if first = stop || digit bytes.[first] >= radix then
    raise (Malformed "missing digit in character escape");
  read first 0

(* The blanks of a string gap, up to the backslash that ends it. *)
let rec gap bytes stop position =
  if position = stop then malformed "unterminated string gap"
  else if bytes.[position] = '\\' then #{ scalar = -1; next = position + 1 }
  else
    let decoded = Utf8.decode bytes ~offset:position in
    if Unicode.is_space decoded.#scalar then
      gap bytes stop (position + decoded.#width)
    else malformed "expected whitespace in string gap"

(* [\SOH], [\SP], or [\DEL] from its first letter. *)
let control_name bytes stop position =
  let rec find code =
    if code = Iarray.length Unicode.ascii_control_names then
      malformed "unrecognized escape"
    else
      let name = Iarray.get Unicode.ascii_control_names code in
      if spells_at bytes stop position name then
        #{ scalar = code; next = position + String.length name }
      else find (code + 1)
  in
  if spells_at bytes stop position "DEL" then
    #{ scalar = 127; next = position + 3 }
  else if spells_at bytes stop position "SP" then
    #{ scalar = 32; next = position + 2 }
  else find 0

(* The escape whose backslash is just before [position]. *)
let escape bytes stop position =
  if position = stop then raise (Malformed "incomplete escape");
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
  | 'x' -> character_code bytes stop 16 next
  | 'o' -> character_code bytes stop 8 next
  | '0' .. '9' -> character_code bytes stop 10 position
  | _ ->
      let decoded = Utf8.decode bytes ~offset:position in
      if Unicode.is_space decoded.#scalar then
        gap bytes stop (position + decoded.#width)
      else control_name bytes stop position

(* One scalar of a literal body that ends before [stop]: an escape or a
   UTF-8 sequence. *)
let scalar bytes stop position =
  if bytes.[position] = '\\' then escape bytes stop (position + 1)
  else
    let decoded = Utf8.decode bytes ~offset:position in
    if decoded.#scalar < 0 || position + decoded.#width > stop then
      raise (Malformed "invalid UTF-8 in literal");
    #{ scalar = decoded.#scalar; next = position + decoded.#width }

(* {2 Bodies} *)

(* A character literal holds exactly one scalar; zero-width escapes such as
   [\&] do not count. *)
let character bytes start stop =
  let rec read position found =
    if position = stop then
      if found >= 0 then Ok (Scalar found) else Error "expected one character"
    else
      let decoded = scalar bytes stop position in
      if decoded.#scalar < 0 then read decoded.#next found
      else if found >= 0 then Error "expected one character"
      else read decoded.#next decoded.#scalar
  in
  read start (-1)

(* Whether the eight bytes at [position] are ASCII and none is a backslash. *)
let[@inline] eight_plain bytes position =
  let word = Agda_scan.load64 bytes position in
  Int64.logand word 0x8080_8080_8080_8080L = 0L
  && not (Agda_scan.contains_byte word 0x5c5c_5c5c_5c5c_5c5cL)

(* The next backslash of a string body at or after [position], or [stop]. The
   bytes before it are checked to be UTF-8. *)
let rec next_escape bytes stop position =
  if position = stop || bytes.[position] = '\\' then position
  else if Char.code bytes.[position] >= 0x80 then
    next_escape bytes stop (scalar bytes stop position).#next
  else
    let skips_word = position <= stop - 8 && eight_plain bytes position in
    next_escape bytes stop (position + if skips_word then 8 else 1)

(* A string without escapes is one copy of its body. Otherwise the decoded
   text is never longer than the body, so one buffer of that size holds it.
   An escaped surrogate becomes U+FFFD. *)
let string bytes start stop =
  let first_escape = next_escape bytes stop start in
  if first_escape = stop then Ok (Text (String.sub bytes start (stop - start)))
  else
    let output = Bytes.create (stop - start) in
    Bytes.blit_string bytes start output 0 (first_escape - start);
    let write offset scalar =
      if scalar < 0 then offset
      else
        let is_surrogate = scalar >= 0xd800 && scalar <= 0xdfff in
        let scalar = if is_surrogate then 0xfffd else scalar in
        offset + Utf8.encode_into output ~offset scalar
    in
    let rec decode backslash offset =
      let value = escape bytes stop (backslash + 1) in
      let offset = write offset value.#scalar in
      let plain = value.#next in
      let backslash = next_escape bytes stop plain in
      let count = backslash - plain in
      if count <> 0 then Bytes.blit_string bytes plain output offset count;
      let offset = offset + count in
      if backslash = stop then Ok (Text (Bytes.sub_string output 0 offset))
      else decode backslash offset
    in
    decode first_escape (first_escape - start)

let quoted (tokens : Tokens.t) (token : Tokens.token) =
  let bytes = tokens.bytes in
  let start = token.#start + 1 in
  let stop = token.#start + token.#length - 1 in
  try
    if start > stop then raise (Malformed "unterminated literal");
    match token.#kind with
    | Character when bytes.[stop] = '\'' -> character bytes start stop
    | String when bytes.[stop] = '"' -> string bytes start stop
    | Character | String -> Error "unterminated literal"
    | _ -> Error "expected a string or character token"
  with Malformed message -> Error message

let literal tokens index =
  let token = Tokens.token tokens index in
  match token.#kind with
  | Markup_text ->
      let written = String.sub tokens.bytes token.#start token.#length in
      Ok (Text (Markup_text.read written))
  | _ -> quoted tokens token
