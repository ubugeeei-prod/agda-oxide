(* {1 Binary encoding} *)

(* An unsigned LEB128 number: seven bits per byte, low group first. *)

let unsigned buffer n =
  let rec go n =
    let byte = n land 0x7f and rest = n lsr 7 in
    if rest = 0 then Buffer.add_char buffer (Char.chr byte)
    else (
      Buffer.add_char buffer (Char.chr (byte lor 0x80));
      go rest)
  in
  go n

(* A signed LEB128 number, which ends when its bit 6 gives the sign. *)
let signed64 buffer (n : int64) =
  let rec go n =
    let byte = Int64.to_int (Int64.logand n 0x7fL) in
    let rest = Int64.shift_right n 7 in
    let finished =
      (rest = 0L && byte land 0x40 = 0) || (rest = -1L && byte land 0x40 <> 0)
    in
    if finished then Buffer.add_char buffer (Char.chr byte)
    else (
      Buffer.add_char buffer (Char.chr (byte lor 0x80));
      go rest)
  in
  go n

(* An [i32] immediate: [n] wraps to 32 bits, as [i32.const] reads it. *)
let signed32 buffer n = signed64 buffer (Int64.of_int32 (Int32.of_int n))
let byte buffer n = Buffer.add_char buffer (Char.chr n)

(* Text or bytes after their length. *)
let sized buffer text =
  unsigned buffer (String.length text);
  Buffer.add_string buffer text

let section output id body =
  byte output id;
  unsigned output (Buffer.length body);
  Buffer.add_buffer output body

let vector buffer items write =
  unsigned buffer (List.length items);
  List.iter (write buffer) items

(* {1 The start of a module}

   A module that the CLI writes carries a custom section that [ag2o clean]
   recognizes, straight before the type section. *)

let module_header = "\x00asm\x01\x00\x00\x00"

let cli_artifact_header =
  let marker = Buffer.create 12 in
  sized marker "ag2o.cli";
  let output = Buffer.create 24 in
  Buffer.add_string output module_header;
  section output 0 marker;
  Buffer.contents output

let has_cli_artifact_header bytes =
  let length = String.length cli_artifact_header in
  String.length bytes > length
  && bytes.[length] = '\x01'
  && String.starts_with ~prefix:cli_artifact_header bytes
