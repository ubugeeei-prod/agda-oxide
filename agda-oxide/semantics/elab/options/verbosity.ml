(* The levels of [--verbose] by key prefix, newest first. *)
type t = (string * int64) list

(* Agda's parseVerboseKey splits on either punctuation mark and ignores
   empty components. A query only needs the longest admitted key plus its
   following separator, even for a very large reflected string. *)
let max_bytes = 1024

let key raw =
  let limit = min max_bytes (String.length raw) in
  let bytes = Bytes.create limit in
  let rec copy i n =
    if i = String.length raw || n = limit then
      let stop = if n > 0 && Bytes.get bytes (n - 1) = '.' then n - 1 else n in
      Bytes.sub_string bytes 0 stop
    else
      match raw.[i] with
      | ('.' | ':') when n = 0 || Bytes.get bytes (n - 1) = '.' ->
          copy (i + 1) n
      | c ->
          Bytes.set bytes n (if c = ':' then '.' else c);
          copy (i + 1) (n + 1)
  in
  copy 0 0

(* The longest prefix of the key decides. Without any setting, only level 1
   is shown. *)
let enabled levels namespace level =
  if levels = [] then level <= 1
  else
    let key = key namespace in
    let rec lookup best threshold = function
      | [] -> Int64.of_int level <= threshold
      | (prefix, value) :: rest ->
          let n = String.length prefix in
          if
            n > best
            && String.starts_with ~prefix key
            && (n = 0 || n = String.length key || key.[n] = '.')
          then lookup n value rest
          else lookup best threshold rest
    in
    lookup (-1) 1L levels

(* The upstream Int reader accepts signed decimal, octal and hexadecimal
   levels in parentheses, but no plus sign, digit separators or binary. *)
let level text =
  let rec unwrap i j =
    if i < j && text.[i] = '(' && text.[j - 1] = ')' then unwrap (i + 1) (j - 1)
    else
      let value = String.sub text i (j - i) in
      let first = if String.starts_with ~prefix:"-" value then 1 else 0 in
      if
        first = String.length value
        || value.[first] = '+'
        || String.contains value '_'
        || String.length value > first + 1
           && value.[first] = '0'
           && String.contains "bBuU" value.[first + 1]
      then None
      else Int64.of_string_opt value
  in
  unwrap 0 (String.length text)

type update = Set of t | Too_large | Malformed

(* Read [x.y.z:N] or [N]. *)
let set argument levels =
  if String.length argument > max_bytes then Too_large
  else
    let argument = key argument in
    let prefix, text =
      match String.rindex_opt argument '.' with
      | None -> ("", argument)
      | Some i ->
          ( String.sub argument 0 i,
            String.sub argument (i + 1) (String.length argument - i - 1) )
    in
    match level text with
    | None -> Malformed
    | Some level ->
        let rest = List.remove_assoc prefix levels in
        if List.length rest >= 64 then Too_large
        else Set ((prefix, level) :: rest)
