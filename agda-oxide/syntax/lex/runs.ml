(* Runs of bytes that the scanner passes over at once. Everything an inner
   loop needs is in this module, where the compiler can inline it. *)

(* {2 Classes of bytes} *)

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

(* {2 Eight bytes at once} *)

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

(* The next underscore at or after [position], or [stop]. *)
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

(* {2 Words and spaces} *)

(* The bytes of a word. The caller has already recognized one non-space
   scalar. Count it once, then skip ASCII word runs and decode only the
   following high bytes. *)
let[@zero_alloc] word (tokens : Tokens.t) ~first_width =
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

(* Horizontal whitespace. The caller has recognized its first scalar. *)
let space (tokens : Tokens.t) =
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
    else if flag bytes !position land space_flag <> 0 then Tokens.advance tokens
    else if Char.code (String.unsafe_get bytes !position) >= 0x80 then
      let decoded = Utf8.decode bytes ~offset:!position in
      if Utf8.is_space decoded.#scalar then Tokens.advance tokens
      else scanning := false
    else scanning := false
  done
