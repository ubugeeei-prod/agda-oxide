(* The rows of a dump: one line per node, indented by its depth. *)

type resource = Output_bytes | Nesting

exception Resource_exhausted of resource

type output = {
  buffer : Build.t;
  tokens : Lex.t;
  max_bytes : int;
  max_depth : int;
  spaces : string;
  hex_byte : bytes;
}

(* Where the next rows go: an output and their depth in it. *)
type t = { output : output; depth : int }

let create ~max_bytes ~max_depth tokens =
  let initial_capacity = min max_bytes 256 in
  {
    output =
      {
        buffer = Build.create ~initial_capacity ~limit:max_bytes;
        tokens;
        max_bytes;
        max_depth;
        spaces = String.make 64 ' ';
        hex_byte = Bytes.of_string "\\x00";
      };
    depth = 0;
  }

let contents rows = Build.contents rows.output.buffer
let nested rows = { rows with depth = rows.depth + 1 }

(* {2 Text} *)

let room { output; _ } = output.max_bytes - Build.length output.buffer

let reserve rows length =
  if length > room rows then raise (Resource_exhausted Output_bytes)

let append rows text =
  reserve rows (String.length text);
  Build.append rows.output.buffer text

let append_slice rows text first length =
  reserve rows length;
  Build.append_slice rows.output.buffer text ~start:first ~length

let append_hex_escape rows byte =
  let { hex_byte; buffer; _ } = rows.output in
  let hex = "0123456789abcdef" in
  let code = Char.code byte in
  Bytes.set hex_byte 2 hex.[code lsr 4];
  Bytes.set hex_byte 3 hex.[code land 15];
  reserve rows 4;
  Build.append_bytes_slice buffer hex_byte ~start:0 ~length:4

(* The bytes from [first] to [stop], readable and in ASCII. *)
let quoted rows text first stop =
  let mutable run = first in
  append rows "\"";
  for index = first to stop - 1 do
    let byte = text.[index] in
    if byte < ' ' || byte > '~' || byte = '"' || byte = '\\' then (
      append_slice rows text run (index - run);
      (match byte with
      | '"' -> append rows "\\\""
      | '\\' -> append rows "\\\\"
      | '\r' -> append rows "\\r"
      | '\n' -> append rows "\\n"
      | '\t' -> append rows "\\t"
      | _ -> append_hex_escape rows byte);
      run <- index + 1)
  done;
  append_slice rows text run (stop - run);
  append rows "\""

let range rows first stop = append rows (Printf.sprintf " %d..%d" first stop)

let token_range rows index =
  let token = Lex.token rows.output.tokens index in
  range rows token.#start (token.#start + token.#length)

(* {2 Rows} *)

(* The indentation and the name. The caller ends the row. *)
let start_row rows name =
  let { output = { spaces; max_depth; _ }; depth } = rows in
  if depth > max_depth then raise (Resource_exhausted Nesting);
  if depth > room rows / 2 then raise (Resource_exhausted Output_bytes);
  let count = depth * 2 in
  for _ = 1 to count / String.length spaces do
    append rows spaces
  done;
  append_slice rows spaces 0 (count mod String.length spaces);
  append rows name

let row rows name =
  start_row rows name;
  append rows "\n"

(* A token in a named role. *)
let token_ref rows role index =
  start_row rows role;
  token_range rows index;
  append rows "\n"

(* A declaration, located by one of its tokens. *)
let anchored_row rows kind token = token_ref rows (kind ^ " anchor") token

(* A node that spans the tokens from [first] to [last]. *)
let spanning_row rows role kind first last =
  let { tokens; _ } = rows.output in
  let first = Lex.token tokens first in
  let last = Lex.token tokens last in
  start_row rows role;
  append rows "/";
  append rows kind;
  range rows first.#start (last.#start + last.#length);
  append rows "\n"
