(* Big-endian bytes without a leading zero byte; zero is the empty string.
   Ordering compares lengths first, then bytes. Arithmetic uses base 256 so
   every product, carry and digit fits in a native integer. *)
type t = string

let max_bytes = 1 lsl 12
let zero = ""

let[@zero_alloc strict] (compare @ portable) a b =
  let la = String.length a and lb = String.length b in
  if la <> lb then Int.compare la lb else String.compare a b

let get b i = Char.code (Bytes.get b i)
let put b i n = Bytes.set b i (Char.chr (n land 255))

(* The canonical string of a big-endian buffer. Intermediate values inside
   division may exceed the bound by one byte. *)
let trim buffer =
  let length = Bytes.length buffer in
  let rec first i =
    if i < length && Bytes.get buffer i = '\000' then first (i + 1) else i
  in
  let start = first 0 in
  Bytes.sub_string buffer start (length - start)

(* A public result, or [None] past the bound. *)
let canonical buffer =
  let value = trim buffer in
  if String.length value > max_bytes then None else Some value

let of_word_bytes ~high ~low =
  let out = Bytes.make 8 '\000' in
  Bytes.set_int32_be out 0 (Int32.of_int high);
  Bytes.set_int32_be out 4 (Int32.of_int low);
  trim out

let of_int n =
  if n < 0 then invalid_arg "Natural.of_int";
  let out = Bytes.make 8 '\000' in
  let mutable rest = n in
  for i = 7 downto 0 do
    put out i rest;
    rest <- rest lsr 8
  done;
  trim out

let to_int x =
  let length = String.length x in
  if length > 8 then None
  else
    let rec read i n =
      if i = length then Some n
      else if n > max_int lsr 8 then None
      else read (i + 1) ((n lsl 8) lor Char.code x.[i])
    in
    read 0 0

let of_word ~high ~low =
  if high < 0 || low < 0 || high > 0xffff_ffff || low > 0xffff_ffff then
    invalid_arg "Natural.of_word";
  of_word_bytes ~high ~low

let low_word x =
  let length = String.length x in
  let byte i = if i < 0 then 0 else Char.code x.[i] in
  let half last =
    (byte (last - 3) lsl 24)
    lor (byte (last - 2) lsl 16)
    lor (byte (last - 1) lsl 8)
    lor byte last
  in
  (half (length - 5), half (length - 1))

let digit x i = if i < 0 then 0 else Char.code (String.unsafe_get x i)

let add x y =
  let lx = String.length x and ly = String.length y in
  let length = 1 + max lx ly in
  let out = Bytes.make length '\000' in
  let mutable carry = 0 in
  for k = 1 to length do
    let v = digit x (lx - k) + digit y (ly - k) + carry in
    put out (length - k) v;
    carry <- v lsr 8
  done;
  canonical out

let sub x y =
  if compare x y <= 0 then zero
  else
    let lx = String.length x and ly = String.length y in
    let out = Bytes.of_string x in
    let mutable borrow = 0 in
    for k = 1 to lx do
      let v = Char.code x.[lx - k] - digit y (ly - k) - borrow in
      put out (lx - k) v;
      borrow <- Bool.to_int (v < 0)
    done;
    trim out

let mul x y =
  let lx = String.length x and ly = String.length y in
  if lx = 0 || ly = 0 then Some zero
  else if lx + ly - 1 > max_bytes then None
  else
    let length = lx + ly in
    let out = Bytes.make length '\000' in
    (* Row i writes positions i + 1 .. i + ly and finally position i, which
       no earlier row has reached. *)
    for i = lx - 1 downto 0 do
      let factor = Char.code x.[i] in
      let mutable carry = 0 in
      for j = ly - 1 downto 0 do
        let v = get out (i + j + 1) + (factor * Char.code y.[j]) + carry in
        put out (i + j + 1) v;
        carry <- v lsr 8
      done;
      put out i carry
    done;
    canonical out

(* [x * d] for a byte [d], canonical. *)
let scale x d =
  if d = 0 then zero
  else
    let lx = String.length x in
    let out = Bytes.make (lx + 1) '\000' in
    let mutable carry = 0 in
    for k = 1 to lx do
      let v = (Char.code x.[lx - k] * d) + carry in
      put out (lx + 1 - k) v;
      carry <- v lsr 8
    done;
    put out 0 carry;
    trim out

(* [256 * x + byte], canonical. The result has at most one more byte. *)
let shift_in x byte =
  if x = zero then if byte = 0 then zero else String.make 1 (Char.chr byte)
  else x ^ String.make 1 (Char.chr byte)

let div_mod x y =
  if y = zero then None
  else if compare x y < 0 then Some (zero, x)
  else
    let lx = String.length x in
    let quotient = Bytes.make lx '\000' in
    let mutable remainder = zero in
    for i = 0 to lx - 1 do
      remainder <- shift_in remainder (Char.code x.[i]);
      (* The largest byte q with y * q <= remainder; the remainder is
         below 256 * y, so q exists in 0 .. 255. *)
      let current = remainder in
      let rec search low high =
        if low >= high then low
        else
          let middle = (low + high + 1) / 2 in
          if compare (scale y middle) current <= 0 then search middle high
          else search low (middle - 1)
      in
      let q = search 0 255 in
      put quotient i q;
      remainder <- sub remainder (scale y q)
    done;
    Some (trim quotient, remainder)

let of_digits ~radix digits =
  let small = of_int radix in
  let rec loop i after_digit value =
    if i = String.length digits then if after_digit then Some value else None
    else
      match digits.[i] with
      | '_' when after_digit -> loop (i + 1) false value
      | c -> (
          let n =
            match c with
            | '0' .. '9' -> Char.code c - 48
            | 'A' .. 'F' -> Char.code c - 55
            | 'a' .. 'f' -> Char.code c - 87
            | _ -> 16
          in
          if n >= radix then None
          else
            match mul value small with
            | None -> None
            | Some scaled -> (
                match add scaled (of_int n) with
                | None -> None
                | Some next -> loop (i + 1) true next))
  in
  if radix < 2 || radix > 16 then None else loop 0 false zero

let to_string x =
  if x = zero then "0"
  else
    let chunk = of_int 1_000_000_000 in
    let rec go value parts =
      if value = zero then parts
      else
        match div_mod value chunk with
        | Some (q, r) -> go q (Option.get (to_int r) :: parts)
        | None -> assert false
    in
    match go x [] with
    | [] -> "0"
    | first :: rest ->
        String.concat ""
          (string_of_int first :: List.map (Printf.sprintf "%09d") rest)
