type t = string

exception Invalid_utf8 of int

let empty = ""

let[@zero_alloc] of_string input =
  let offset = Utf8.valid_prefix_length input in
  if offset <> String.length input then raise (Invalid_utf8 offset);
  input

let of_bytes input = of_string (Bytes.to_string input)
let[@zero_alloc] to_string text = text
let[@zero_alloc] byte_length text = String.length text
let[@zero_alloc] equal left right = String.equal left right

let[@zero_alloc] scalar_length text =
  let offset = ref 0 in
  let count = ref 0 in
  while !offset < String.length text do
    let decoded = Utf8.decode text ~offset:!offset in
    offset := !offset + decoded.#width;
    incr count
  done;
  !count

type slice = #{ text : t; byte_start : int; byte_length : int }

let[@zero_alloc] boundary text offset =
  offset = String.length text || Char.code text.[offset] land 0xc0 <> 0x80

let[@zero_alloc] slice text ~byte_start ~byte_length =
  if
    byte_start < 0 || byte_length < 0
    || byte_start > String.length text
    || byte_length > String.length text - byte_start
    || (not (boundary text byte_start))
    || not (boundary text (byte_start + byte_length))
  then invalid_arg "Text.slice: range must end on scalar boundaries";
  #{ text; byte_start; byte_length }

let[@zero_alloc] subslice view ~byte_start ~byte_length =
  if
    byte_start < 0 || byte_length < 0
    || byte_start > view.#byte_length
    || byte_length > view.#byte_length - byte_start
  then invalid_arg "Text.subslice: invalid byte range";
  slice view.#text ~byte_start:(view.#byte_start + byte_start) ~byte_length

let detach view =
  if view.#byte_start = 0 && view.#byte_length = String.length view.#text then
    view.#text
  else String.sub view.#text view.#byte_start view.#byte_length

type step = #{ scalar : Uchar.t; next_byte_offset : int }

let[@zero_alloc] next view ~byte_offset =
  if byte_offset < 0 || byte_offset >= view.#byte_length then
    invalid_arg "Text.next: cursor is outside the view";
  let offset = view.#byte_start + byte_offset in
  if not (boundary view.#text offset) then
    invalid_arg "Text.next: cursor splits a scalar";
  let decoded = Utf8.decode view.#text ~offset in
  #{
     scalar = Uchar.of_int decoded.#scalar;
     next_byte_offset = byte_offset + decoded.#width;
   }

let fold_slice action initial view =
  let offset = ref 0 in
  let result = ref initial in
  while !offset < view.#byte_length do
    let step = next view ~byte_offset:!offset in
    result := action !result step.#scalar;
    offset := step.#next_byte_offset
  done;
  !result

let fold_scalars action initial text =
  fold_slice action initial
    (slice text ~byte_start:0 ~byte_length:(byte_length text))

type buffer = Build.t

let build = Build.create
let[@zero_alloc] clear buffer = Build.clear buffer
let append buffer text = Build.append buffer text

let append_slice buffer view =
  Build.append_slice buffer view.#text ~start:view.#byte_start
    ~length:view.#byte_length

let append_scalar = Build.append_scalar
let contents = Build.contents
