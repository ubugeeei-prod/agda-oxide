let ascii_digit scalar = scalar >= 0x30 && scalar <= 0x39

let character_property property scalar =
  match property with
  | Term.Lower -> Unicode.is_lower scalar
  | Term.Digit -> ascii_digit scalar
  | Term.Alpha -> Unicode.is_alpha scalar
  | Term.Space -> Unicode.is_space scalar
  | Term.Ascii -> scalar < 0x80
  | Term.Latin1 -> scalar < 0x100
  | Term.Print -> Unicode.is_print scalar
  | Term.Hex_digit ->
      let lowered = scalar lor 0x20 in
      ascii_digit scalar || (lowered >= 0x61 && lowered <= 0x66)

let character_escape scalar =
  match scalar with
  | 7 -> Some "\\a"
  | 8 -> Some "\\b"
  | 9 -> Some "\\t"
  | 10 -> Some "\\n"
  | 11 -> Some "\\v"
  | 12 -> Some "\\f"
  | 13 -> Some "\\r"
  | 34 -> Some "\\\""
  | 92 -> Some "\\\\"
  | 127 -> Some "\\DEL"
  | scalar when scalar < 32 ->
      Some ("\\" ^ Iarray.get Unicode.ascii_control_names scalar)
  | scalar when scalar > 127 && not (Unicode.is_print scalar) ->
      Some ("\\" ^ string_of_int scalar)
  | _ -> None

let display_character scalar =
  match character_escape scalar with
  | Some escaped -> "'" ^ escaped ^ "'"
  | None ->
      let width =
        if scalar < 0x80 then 1
        else if scalar < 0x800 then 2
        else if scalar < 0x10000 then 3
        else 4
      in
      let output = Bytes.make (width + 2) '\'' in
      ignore (Utf8.encode_into output ~offset:1 scalar);
      Bytes.unsafe_to_string output

(* The first position from [position] whose character may need an escape. *)
let skip_plain bytes ~stop position =
  if position >= stop then position
  else
    let byte = String.unsafe_get bytes position in
    if byte >= ' ' && byte < '\x7f' && byte <> '"' && byte <> '\\' then
      Scan.printable_ascii bytes ~start:position ~stop ~first:'"' ~second:'\\'
    else position

(* Whether the character at [next] would extend the escape of [scalar]. The
   empty escape [\&] then separates them. *)
let needs_separator bytes ~stop scalar next =
  next < stop
  &&
  let following = String.unsafe_get bytes next in
  if scalar = 14 then following = 'H'
  else scalar > 127 && ascii_digit (Char.code following)

(* The bytes that escapes add to those of the string. *)
let rec escaped_growth st bytes ~stop position extra =
  let position = skip_plain bytes ~stop position in
  if position = stop then extra
  else
    let decoded = Utf8.decode bytes ~offset:position in
    let next = position + decoded.#width in
    match character_escape decoded.#scalar with
    | None -> escaped_growth st bytes ~stop next extra
    | Some escape ->
        let added =
          String.length escape - decoded.#width
          + if needs_separator bytes ~stop decoded.#scalar next then 2 else 0
        in
        Term.charge st added;
        escaped_growth st bytes ~stop next (extra + added)

(* Write the string from [start] at [target], with its closing quote. The
   characters from [start] to [position] need no escape. *)
let rec write_escaped bytes ~stop output position start target =
  let position = skip_plain bytes ~stop position in
  if position = stop then (
    Bytes.blit_string bytes start output target (position - start);
    Bytes.unsafe_set output (target + position - start) '"')
  else
    let decoded = Utf8.decode bytes ~offset:position in
    let next = position + decoded.#width in
    match character_escape decoded.#scalar with
    | None -> write_escaped bytes ~stop output next start target
    | Some escape ->
        let span = position - start and width = String.length escape in
        Bytes.blit_string bytes start output target span;
        Bytes.blit_string escape 0 output (target + span) width;
        let target = target + span + width in
        let target =
          if needs_separator bytes ~stop decoded.#scalar next then (
            Bytes.unsafe_set output target '\\';
            Bytes.unsafe_set output (target + 1) '&';
            target + 2)
          else target
        in
        write_escaped bytes ~stop output next next target

let display_string st bytes ~start =
  let stop = String.length bytes in
  let length = stop - start in
  Term.charge st 2;
  Term.charge st length;
  let extra = escaped_growth st bytes ~stop start 0 in
  if length > Sys.max_string_length - extra - 2 then
    raise (Term.Resource_exhausted Term.Literal);
  let output = Bytes.create (length + extra + 2) in
  Bytes.unsafe_set output 0 '"';
  if extra = 0 then (
    Bytes.blit_string bytes start output 1 length;
    Bytes.unsafe_set output (length + 1) '"')
  else write_escaped bytes ~stop output start start 1;
  Bytes.unsafe_to_string output

let string_to_list st { Term.nil; Term.cons } bytes ~start =
  let length = String.length bytes in
  Term.charge st (length - start);
  let rec first_byte position =
    if
      position > start
      && Char.code (String.unsafe_get bytes position) land 0xc0 = 0x80
    then first_byte (position - 1)
    else position
  in
  let rec prepend stop tail =
    if stop = start then tail
    else (
      (* Each scalar retains a kernel literal, a constructor and its fields. *)
      Term.charge st 16;
      let position = first_byte (stop - 1) in
      let decoded = Utf8.decode bytes ~offset:position in
      if decoded.#scalar < 0 || position + decoded.#width <> stop then
        raise (Term.Internal "invalid UTF-8 in a checked string");
      prepend position
        (Term.VCon
           ( cons,
             [
               { Term.operand_raw = tail };
               { Term.operand_raw = Term.VLit (Term.Character decoded.#scalar) };
             ] )))
  in
  prepend length (Term.VCon (nil, []))

let rec literal_branch st cases fallback literal lower upper =
  if lower >= upper then fallback
  else (
    Term.tick st;
    let middle = lower + ((upper - lower) / 2) in
    let key, branch = Iarray.unsafe_get cases middle in
    (match (literal, key) with
    | Term.Text (left, start), Term.Text (right, other_start) ->
        let length = String.length left - start in
        if length >= 64 && length = String.length right - other_start then
          Term.charge st (length lsr 6)
    | _ -> ());
    let order = Term.compare_literals literal key in
    if order = 0 then branch
    else if order < 0 then literal_branch st cases fallback literal lower middle
    else literal_branch st cases fallback literal (middle + 1) upper)

(* Integer conversion first computes the exact magnitude. In particular,
   adding one after converting a negsuc payload can double-round. *)
let natural_float = function
  | Term.Nat n -> float_of_int n
  | Term.Wide_nat n -> float_of_string (Term.Wide.to_string n)
  | _ -> raise (Term.Internal "expected a natural number")

let integer_float negative magnitude =
  if not negative then natural_float magnitude
  else
    match magnitude with
    | Term.Wide_nat n -> (
        match Term.Wide.add n Term.one with
        | None -> -0x1p128
        | Some n -> -.float_of_string (Term.Wide.to_string n))
    | _ -> -.natural_float (Term.natural_add magnitude (Term.Nat 1))

let integer_value ids n =
  if n < 0 then
    Term.VCon
      (ids.Term.negsuc, [ { Term.operand_raw = Term.VLit (Term.Nat (-1 - n)) } ])
  else Term.VCon (ids.pos, [ { Term.operand_raw = Term.VLit (Term.Nat n) } ])

let integral_float ids x =
  if abs_float x < 0x1p62 then integer_value ids (int_of_float x)
  else if x = -0x1p128 then
    Term.VCon
      ( ids.Term.negsuc,
        [
          {
            Term.operand_raw =
              Term.VLit
                (Term.natural_result
                   (Term.Wide.of_digits ~radix:16 (String.make 32 'f')));
          };
        ] )
  else if abs_float x >= 0x1p128 then
    raise (Term.Resource_exhausted Term.Literal)
  else
    let n =
      Term.natural_result
        (Term.Wide.of_digits ~radix:10 (Printf.sprintf "%.0f" (abs_float x)))
    in
    if x < 0. then
      Term.VCon
        (ids.negsuc, [ { Term.operand_raw = Term.VLit (Term.natural_pred n) } ])
    else Term.VCon (ids.pos, [ { Term.operand_raw = Term.VLit n } ])

(* [primFloatATan2 y x] is GHC's class default for [atan2] on Double, which
   reaches [atan] through these cases rather than libm's [atan2]. *)
let rec haskell_atan2 y x =
  let negative_zero v = v = 0. && Float.sign_bit v in
  if x > 0. then Float.atan (y /. x)
  else if x = 0. && y > 0. then Float.pi /. 2.
  else if x < 0. && y > 0. then Float.pi +. Float.atan (y /. x)
  else if
    (x <= 0. && y < 0.)
    || (x < 0. && negative_zero y)
    || (negative_zero x && negative_zero y)
  then -.(haskell_atan2 (-.y) x)
  else if y = 0. && (x < 0. || negative_zero x) then Float.pi
  else if x = 0. && y = 0. then y
  else x +. y

let rounded_float mode x =
  match mode with
  | Term.Floor -> floor x
  | Term.Ceiling -> ceil x
  | Term.Nearest_even ->
      let lower = floor x in
      let fraction = x -. lower in
      if fraction < 0.5 || (fraction = 0.5 && mod_float lower 2. = 0.) then
        lower
      else lower +. 1.

(* For finite nonzero inputs, frexp exposes at most 53 significant bits.
   Remove powers of two so the signed mantissa is odd. *)
let decode_float x =
  let fraction, exponent = frexp x in
  let rec normalize n e =
    if n land 1 = 1 then (n, e) else normalize (n asr 1) (e + 1)
  in
  normalize (int_of_float (ldexp fraction 53)) (exponent - 53)

let float_ratio ids pair x =
  let ratio numerator denominator =
    Term.VCon
      ( pair,
        [ { Term.operand_raw = denominator }; { Term.operand_raw = numerator } ]
      )
  in
  let small = integer_value ids in
  if Float.is_nan x then ratio (small 0) (small 0)
  else if Float.is_infinite x then
    ratio (small (if x < 0. then -1 else 1)) (small 0)
  else if x = 0. then ratio (small 0) (small 1)
  else
    let n, e = decode_float x in
    if e >= 0 then ratio (integral_float ids x) (small 1)
    else ratio (small n) (integral_float ids (ldexp 1. (-e)))
