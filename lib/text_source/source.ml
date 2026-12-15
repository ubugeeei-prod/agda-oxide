type t = string
type error = Invalid_range | Too_large

let[@zero_alloc strict] of_string text = text
let[@zero_alloc strict] bytes source = source
let[@zero_alloc strict] length source = String.length source
let[@zero_alloc] byte source index = String.get source index

(* Subtraction after the lower-bound checks avoids overflow in [start + length]. *)
let[@zero_alloc strict] contains (source @ local) ~start ~length =
  start >= 0 && length >= 0
  && start <= String.length source
  && length <= String.length source - start

let slice source ~start ~length =
  if not (contains source ~start ~length) then None
  else
    (* String.sub can reuse the whole input. Bytes.sub_string only reads the
       temporary alias and always copies the selected bytes. *)
    Some (Bytes.sub_string (Bytes.unsafe_of_string source) start length)

external load64 : (string[@local_opt]) -> int -> (int64[@local_opt]) @@ portable
  = "%caml_string_get64u"

let[@zero_alloc strict] equal_slice (source @ local) ~start (other @ local)
    ~other_start ~length =
  if
    (not (contains source ~start ~length))
    || not (contains other ~start:other_start ~length)
  then false
  else
    (* Both ranges fit. Native-endian loads compare the same bytes in both
       operands, and the tail consumes exactly the remaining bytes. *)
    let mutable offset = 0 in
    let last_word = length - 8 in
    while
      offset <= last_word
      && load64 source (start + offset) = load64 other (other_start + offset)
    do
      offset <- offset + 8
    done;
    if offset <= last_word then false
    else (
      while
        offset < length
        && String.unsafe_get source (start + offset)
           = String.unsafe_get other (other_start + offset)
      do
        offset <- offset + 1
      done;
      offset = length)

let[@zero_alloc strict] common_prefix (source @ local) ~start (other @ local)
    ~other_start ~length =
  if
    (not (contains source ~start ~length))
    || not (contains other ~start:other_start ~length)
  then -1
  else
    let mutable offset = 0 in
    let last_word = length - 8 in
    while
      offset <= last_word
      && load64 source (start + offset) = load64 other (other_start + offset)
    do
      offset <- offset + 8
    done;
    while
      offset < length
      && String.unsafe_get source (start + offset)
         = String.unsafe_get other (other_start + offset)
    do
      offset <- offset + 1
    done;
    offset

let replace source ~start ~removed ~inserted =
  if not (contains source ~start ~length:removed) then Error Invalid_range
  else
    let retained = String.length source - removed in
    let added = String.length inserted in
    if added > Sys.max_string_length - retained then Error Too_large
    else if
      removed = added
      && equal_slice source ~start inserted ~other_start:0 ~length:added
    then Ok source
    else
      let result = Bytes.create (retained + added) in
      Bytes.blit_string source 0 result 0 start;
      Bytes.blit_string inserted 0 result start added;
      let suffix = start + removed in
      Bytes.blit_string source suffix result (start + added)
        (String.length source - suffix);
      (* [result] has one owner and is never mutated after publication. *)
      Ok (Bytes.unsafe_to_string result)
