type decoded = #{ scalar : int; width : int }

let[@inline always] byte text index = Char.code (String.unsafe_get text index)
let[@inline always] continuation byte = byte land 0xc0 = 0x80

let[@zero_alloc strict] decode_at (text @ local) ~offset ~length =
  let first = byte text offset in
  if first < 0x80 then #{ scalar = first; width = 1 }
  else if first >= 0xc2 && first <= 0xdf && length - offset >= 2 then
    let second = byte text (offset + 1) in
    if continuation second then
      #{ scalar = ((first land 0x1f) lsl 6) lor (second land 0x3f); width = 2 }
    else #{ scalar = -1; width = 1 }
  else if first >= 0xe0 && first <= 0xef && length - offset >= 3 then
    let second = byte text (offset + 1) in
    let third = byte text (offset + 2) in
    if
      continuation second && continuation third
      && (first <> 0xe0 || second >= 0xa0)
      && (first <> 0xed || second < 0xa0)
    then
      #{
         scalar =
           ((first land 0xf) lsl 12)
           lor ((second land 0x3f) lsl 6)
           lor (third land 0x3f);
         width = 3;
       }
    else #{ scalar = -1; width = 1 }
  else if first >= 0xf0 && first <= 0xf4 && length - offset >= 4 then
    let second = byte text (offset + 1) in
    let third = byte text (offset + 2) in
    let fourth = byte text (offset + 3) in
    if
      continuation second && continuation third && continuation fourth
      && (first <> 0xf0 || second >= 0x90)
      && (first <> 0xf4 || second < 0x90)
    then
      #{
         scalar =
           ((first land 7) lsl 18)
           lor ((second land 0x3f) lsl 12)
           lor ((third land 0x3f) lsl 6)
           lor (fourth land 0x3f);
         width = 4;
       }
    else #{ scalar = -1; width = 1 }
  else #{ scalar = -1; width = 1 }

let[@zero_alloc] decode (text @ local) ~offset =
  let length = String.length text in
  if offset < 0 || offset >= length then
    invalid_arg "Utf8.decode: offset outside input";
  decode_at text ~offset ~length

let[@zero_alloc] decode_prefix (text @ local) ~offset ~limit =
  let length = String.length text in
  if offset < 0 || offset >= limit || limit > length then
    invalid_arg "Utf8.decode_prefix: invalid offset or limit";
  let available = limit - offset in
  let first = byte text offset in
  let needed =
    if first >= 0xc2 && first <= 0xdf then 2
    else if first >= 0xe0 && first <= 0xef then 3
    else if first >= 0xf0 && first <= 0xf4 then 4
    else 1
  in
  if needed <= available || needed > length - offset then
    decode_at text ~offset ~length:limit
  else
    (* A short prefix may already rule out every completion. In that case
       report its malformed lead without looking at any unseen bytes. *)
    let invalid_second =
      if available = 1 then false
      else
        let second = byte text (offset + 1) in
        (not (continuation second))
        || (first = 0xe0 && second < 0xa0)
        || (first = 0xed && second >= 0xa0)
        || (first = 0xf0 && second < 0x90)
        || (first = 0xf4 && second >= 0x90)
    in
    let invalid_third =
      available = 3 && not (continuation (byte text (offset + 2)))
    in
    if invalid_second || invalid_third then #{ scalar = -1; width = 1 }
    else #{ scalar = -1; width = 0 }

let[@zero_alloc] is_space = function
  | 0x09 | 0x0a | 0x0b | 0x0c | 0x0d | 0x20 | 0x85 | 0xa0 | 0x1680 | 0x2000
  | 0x2001 | 0x2002 | 0x2003 | 0x2004 | 0x2005 | 0x2006 | 0x2007 | 0x2008
  | 0x2009 | 0x200a | 0x2028 | 0x2029 | 0x202f | 0x205f | 0x3000 ->
      true
  | _ -> false

external load64 : (string[@local_opt]) -> int -> (int64[@local_opt]) @@ portable
  = "%caml_string_get64u"

(* Back up over continuation bytes from the limit. A prefix of valid UTF-8
   then ends on a scalar boundary; malformed input is cut no later. *)
let[@zero_alloc strict] prefix_length (text @ local) ~limit =
  let length = String.length text in
  if limit >= length then length
  else
    let mutable cut = if limit < 0 then 0 else limit in
    while cut > 0 && continuation (byte text cut) do
      cut <- cut - 1
    done;
    cut

let[@zero_alloc strict] rec valid_from (text @ local) offset length =
  if offset = length then length
  else if byte text offset >= 0x80 then
    (* A valid non-ASCII scalar needs at least two bytes. Malformed input
       consumes one, so validation can discard the scalar payload. *)
    let scalar = (decode_at [@inlined always]) text ~offset ~length in
    if scalar.#width > 1 then valid_from text (offset + scalar.#width) length
    else offset
  else
    (* Skip full ASCII words, then the ASCII tail up to the next high bit.
       The high-bit mask works in either byte order. *)
    let mutable offset = offset in
    while
      offset <= length - 32
      &&
      let lo = Int64.logor (load64 text offset) (load64 text (offset + 8)) in
      let hi =
        Int64.logor (load64 text (offset + 16)) (load64 text (offset + 24))
      in
      Int64.logand (Int64.logor lo hi) 0x8080_8080_8080_8080L = 0L
    do
      offset <- offset + 32
    done;
    while
      offset <= length - 8
      && Int64.logand (load64 text offset) 0x8080_8080_8080_8080L = 0L
    do
      offset <- offset + 8
    done;
    while offset < length && byte text offset < 0x80 do
      offset <- offset + 1
    done;
    valid_from text offset length

let[@zero_alloc strict] valid_prefix_length (text @ local) =
  valid_from text 0 (String.length text)

let[@zero_alloc strict] valid (text @ local) =
  valid_prefix_length text = String.length text

let[@zero_alloc] encode_into output ~offset scalar =
  if scalar < 0 || scalar > 0x10ffff || (scalar >= 0xd800 && scalar <= 0xdfff)
  then invalid_arg "Utf8.encode_into: invalid scalar";
  let width =
    if scalar < 0x80 then 1
    else if scalar < 0x800 then 2
    else if scalar < 0x10000 then 3
    else 4
  in
  if
    offset < 0
    || offset > Bytes.length output
    || width > Bytes.length output - offset
  then invalid_arg "Utf8.encode_into: output range";
  (if width = 1 then Bytes.unsafe_set output offset (Char.unsafe_chr scalar)
   else
     let leading =
       if width = 2 then 0xc0 lor (scalar lsr 6)
       else if width = 3 then 0xe0 lor (scalar lsr 12)
       else 0xf0 lor (scalar lsr 18)
     in
     Bytes.unsafe_set output offset (Char.unsafe_chr leading);
     for index = 1 to width - 1 do
       let shift = (width - index - 1) * 6 in
       Bytes.unsafe_set output (offset + index)
         (Char.unsafe_chr (0x80 lor ((scalar lsr shift) land 0x3f)))
     done);
  width
