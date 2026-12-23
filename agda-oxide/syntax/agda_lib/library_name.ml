(* Agda's [LibName]: a base and the version after its last dash, as in
   [foo-1.2]. A missing version compares above every version. *)
type t = { base : string; version : int list }

let of_string text =
  let length = String.length text in
  let rec version_start index =
    if index > 0 then
      match text.[index - 1] with
      | '0' .. '9' | '.' -> version_start (index - 1)
      | _ -> index
    else index
  in
  let start = version_start length in
  if start = length || start < 2 || text.[start - 1] <> '-' then
    { base = text; version = [] }
  else
    let parts =
      String.split_on_char '.' (String.sub text start (length - start))
    in
    let numbers = List.map int_of_string_opt parts in
    if List.exists (fun part -> part = "") parts || List.mem None numbers then
      { base = text; version = [] }
    else
      {
        base = String.sub text 0 (start - 1);
        version = List.filter_map Fun.id numbers;
      }

let compare x y =
  Stdlib.compare
    (x.base, x.version = [], x.version)
    (y.base, y.version = [], y.version)

(* Whether [known] can stand for [wanted], which may leave the version open. *)
let matches ~wanted known =
  String.equal wanted.base known.base
  && (wanted.version = known.version || wanted.version = [])
