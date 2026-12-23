(* JSX's reading of the text between tags. *)

(* {2 Character references} *)

(* The code point of [&#N;] or [&#xH;], from the name between its [&] and
   semicolon. *)
let numbered_scalar name =
  let is_hexadecimal = name.[1] = 'x' || name.[1] = 'X' in
  let start = if is_hexadecimal then 2 else 1 in
  let digits = String.sub name start (String.length name - start) in
  let is_digit = function
    | '0' .. '9' -> true
    | 'a' .. 'f' | 'A' .. 'F' -> is_hexadecimal
    | _ -> false
  in
  if digits <> "" && String.for_all is_digit digits then
    int_of_string_opt ((if is_hexadecimal then "0x" else "") ^ digits)
  else None

let referenced_scalar = function
  | "amp" -> Some 0x26
  | "lt" -> Some 0x3c
  | "gt" -> Some 0x3e
  | "quot" -> Some 0x22
  | "apos" -> Some 0x27
  | "nbsp" -> Some 0xa0
  | name when String.length name >= 2 && name.[0] = '#' -> numbered_scalar name
  | _ -> None

(* The scalar of the reference at the [&] at [start], and the offset after
   its semicolon. *)
let reference text start =
  match String.index_from_opt text start ';' with
  | Some stop when stop - start <= 10 -> (
      let name = String.sub text (start + 1) (stop - start - 1) in
      match referenced_scalar name with
      | Some scalar when Uchar.is_valid scalar && scalar <> 0 ->
          Some (Uchar.of_int scalar, stop + 1)
      | _ -> None)
  | _ -> None

(* Anything that is no reference, a lone [&] included, stays as written. *)
let decode_references text =
  if not (String.contains text '&') then text
  else
    let output = Buffer.create (String.length text) in
    let rec copy index =
      if index < String.length text then
        match if text.[index] = '&' then reference text index else None with
        | Some (scalar, next) ->
            Buffer.add_utf_8_uchar output scalar;
            copy next
        | None ->
            Buffer.add_char output text.[index];
            copy (index + 1)
    in
    copy 0;
    Buffer.contents output

(* {2 Blanks} *)

let is_blank = function ' ' | '\t' | '\r' -> true | _ -> false

let trim ~leading ~trailing line =
  let length = String.length line in
  let rec first index =
    if index < length && is_blank line.[index] then first (index + 1) else index
  in
  let start = if leading then first 0 else 0 in
  let rec last index =
    if index > start && is_blank line.[index - 1] then last (index - 1)
    else index
  in
  let stop = if trailing then last length else length in
  String.sub line start (stop - start)

(* Decode the references first. Then drop the blanks around every line break
   and join the lines that are left by single spaces. *)
let read written =
  let lines = String.split_on_char '\n' (decode_references written) in
  let final = List.length lines - 1 in
  List.mapi
    (fun index -> trim ~leading:(index > 0) ~trailing:(index < final))
    lines
  |> List.filter (fun line -> line <> "")
  |> String.concat " "
