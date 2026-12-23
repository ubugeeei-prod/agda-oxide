let[@zero_alloc] check (source @ local) start length =
  if
    start < 0 || length < 0
    || start > String.length source
    || length > String.length source - start
  then invalid_arg "Scan: invalid byte range"

let[@inline always] find_byte (source @ local) needle start stop =
  let mutable position = start in
  while position < stop && String.unsafe_get source position <> needle do
    position <- position + 1
  done;
  position

let[@zero_alloc] scalar (source @ local) needle ~start ~length =
  check source start length;
  find_byte source needle start (start + length)

external load64 : (string[@local_opt]) -> int -> (int64[@local_opt]) @@ portable
  = "%caml_string_get64u"

let[@inline always] contains_byte (word @ local) (repeated @ local) =
  let difference = Int64.logxor word repeated in
  let low = Int64.sub difference 0x0101_0101_0101_0101L in
  let markers = Int64.logand low (Int64.logxor difference (-1L)) in
  Int64.logand markers 0x8080_8080_8080_8080L <> 0L

let[@inline always] repeated_byte byte = exclave_
  Int64.mul (Int64.of_int (Char.code byte)) 0x0101_0101_0101_0101L

let[@zero_alloc] swar (source @ local) needle ~start ~length =
  check source start length;
  let stop = start + length in
  let last_word = stop - 8 in
  let mutable position = start in
  (if position <= last_word then
     let repeated = repeated_byte needle in
     while
       position <= last_word
       && not (contains_byte (load64 source position) repeated)
     do
       position <- position + 8
     done);
  (* The word mask tests for a candidate in either byte order. Scalar
     refinement finds the exact lane and also covers the partial word. *)
  find_byte source needle position stop

let[@zero_alloc] either (source @ local) first second ~start ~length =
  check source start length;
  let stop = start + length in
  let last_word = stop - 8 in
  let mutable position = start in
  (if position <= last_word then
     let first_word = repeated_byte first in
     let second_word = repeated_byte second in
     while
       position <= last_word
       &&
       let word = load64 source position in
       (not (contains_byte word first_word))
       && not (contains_byte word second_word)
     do
       position <- position + 8
     done);
  while
    position < stop
    &&
    let byte = String.unsafe_get source position in
    byte <> first && byte <> second
  do
    position <- position + 1
  done;
  position

let[@inline always] printable_word (word @ local) =
  (* ASCII lanes below DEL can be incremented together without carry.
     A DEL lane gains its high bit, and a non-ASCII lane already has it. *)
  let incremented = Int64.add word 0x0101_0101_0101_0101L in
  let high =
    Int64.logand (Int64.logor word incremented) 0x8080_8080_8080_8080L
  in
  let above_control = Int64.logor word (Int64.shift_left word 1) in
  let controls =
    Int64.logand (Int64.logxor above_control (-1L)) 0x4040_4040_4040_4040L
  in
  Int64.logor high controls = 0L

let[@zero_alloc] printable_ascii (source @ local) ~start ~stop ~first ~second =
  if start < 0 || stop < start || stop > String.length source then
    invalid_arg "Scan: invalid byte range";
  let mutable position = start in
  let last_word = stop - 8 in
  (if position <= last_word then
     let first_word = repeated_byte first in
     let second_word = repeated_byte second in
     while
       position <= last_word
       &&
       let word = load64 source position in
       printable_word word
       && (not (contains_byte word first_word))
       && not (contains_byte word second_word)
     do
       position <- position + 8
     done);
  while
    position < stop
    &&
    let byte = String.unsafe_get source position in
    byte >= ' ' && byte < '\x7f' && byte <> first && byte <> second
  do
    position <- position + 1
  done;
  position

let[@zero_alloc] rec matches (text @ local) fragment start offset =
  offset = String.length fragment
  || String.get text (start + offset) = String.get fragment offset
     && matches text fragment start (offset + 1)

(* Compare the fragment only where its first byte occurs. *)
let[@zero_alloc] rec search (text @ local) fragment start last =
  start <= last
  &&
  let start =
    swar text (String.get fragment 0) ~start ~length:(last - start + 1)
  in
  start <= last
  && (matches text fragment start 1 || search text fragment (start + 1) last)

let[@zero_alloc] contains (text @ local) fragment =
  let length = String.length fragment in
  length = 0 || search text fragment 0 (String.length text - length)
