(* Integer literals and the parts of floating-point ones: which spellings are
   numerals, and the magnitude of an integer. *)

let[@inline always] is_digit byte = byte >= '0' && byte <= '9'

(* The value of a hexadecimal digit, or [-1]. *)
let[@inline always] digit byte =
  let value = Char.code byte - Char.code '0' in
  if value >= 0 && value <= 9 then value
  else
    let letter = (Char.code byte lor 32) - Char.code 'a' in
    if letter >= 0 && letter <= 5 then letter + 10 else -1

(* The radix that [0b] or [0x] selects. *)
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

(* Digits of a radix with single underscores between them. *)
let[@zero_alloc strict] rec digits bytes base position stop need_digit =
  if position = stop then not need_digit
  else
    let byte = String.unsafe_get bytes position in
    if byte = '_' then
      (not need_digit) && digits bytes base (position + 1) stop true
    else
      let value = digit byte in
      value >= 0 && value < base && digits bytes base (position + 1) stop false

(* [Name] when the word is no numeral. *)
let[@zero_alloc strict] [@inline always] unsigned_kind bytes start stop =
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

let[@zero_alloc strict] kind bytes start stop =
  if start < stop && String.unsafe_get bytes start = '-' then
    match unsigned_kind bytes (start + 1) stop with
    | Tokens.Name -> Tokens.Name
    | Tokens.Exponent -> Tokens.Exponent
    | _ -> Tokens.Negative
  else unsigned_kind bytes start stop

(* The value of the digits, or [-1] when it exceeds [base * limit + last]. *)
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

(* The magnitude of an integer token, or [-1]. *)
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
