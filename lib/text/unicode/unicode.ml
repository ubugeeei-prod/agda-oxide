let limit = 0x110000

let ascii_control_names =
  Iarray.of_array
    [|
      "NUL";
      "SOH";
      "STX";
      "ETX";
      "EOT";
      "ENQ";
      "ACK";
      "BEL";
      "BS";
      "HT";
      "LF";
      "VT";
      "FF";
      "CR";
      "SO";
      "SI";
      "DLE";
      "DC1";
      "DC2";
      "DC3";
      "DC4";
      "NAK";
      "SYN";
      "ETB";
      "CAN";
      "EM";
      "SUB";
      "ESC";
      "FS";
      "GS";
      "RS";
      "US";
    |]

let[@inline always] byte table index = Char.code (String.unsafe_get table index)

(* A descriptor chooses a shared page of 256 code points. *)
let[@inline always] lookup pages data scalar =
  let page = byte pages (scalar lsr 8) in
  byte data ((page lsl 8) + (scalar land 0xff))

let[@zero_alloc strict] properties scalar =
  if scalar < 0 || scalar >= limit then 0
  else
    lookup Unicode_tables.properties_pages Unicode_tables.properties_data scalar

let[@zero_alloc strict] is_lower scalar = properties scalar land 1 <> 0
let[@zero_alloc strict] is_alpha scalar = properties scalar land 2 <> 0
let[@zero_alloc strict] is_print scalar = properties scalar land 4 <> 0
let[@zero_alloc strict] is_space scalar = properties scalar land 8 <> 0

(* A case page entry indexes a shared three-byte biased delta. *)
let[@zero_alloc strict] convert pages data deltas scalar =
  if scalar < 0 || scalar >= limit then scalar
  else
    let offset = 3 * lookup pages data scalar in
    let delta =
      byte deltas offset
      lor (byte deltas (offset + 1) lsl 8)
      lor (byte deltas (offset + 2) lsl 16)
    in
    scalar + delta - limit

let[@zero_alloc strict] to_upper scalar =
  convert Unicode_tables.uppercase_pages Unicode_tables.uppercase_data
    Unicode_tables.uppercase_deltas scalar

let[@zero_alloc strict] to_lower scalar =
  convert Unicode_tables.lowercase_pages Unicode_tables.lowercase_data
    Unicode_tables.lowercase_deltas scalar
