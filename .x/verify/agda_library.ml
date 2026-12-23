type t = {
  directory : string;
  file : string;
  name : string;
  depends : string list;
  foreign : bool;
}

let foreign_prefix = "ffi_"
let root = "lib/agda"

let file_of directory =
  Filename.concat directory (Filename.basename directory ^ ".agda-lib")

let parse ~directory text =
  let file = file_of directory in
  let fail message = Error (file ^ ": " ^ message) in
  match Agda_lib.parse text with
  | Error error -> Error (Agda_lib.error_message ~file error)
  | Ok library -> (
      let expected = "ag2o-" ^ Filename.basename directory in
      match library.name with
      | None -> fail ("missing name; expected " ^ expected)
      | Some name when name <> expected ->
          fail (Printf.sprintf "name %s; expected %s" name expected)
      | Some name ->
          let foreign =
            String.starts_with ~prefix:foreign_prefix
              (Filename.basename directory)
          in
          let safe = List.mem "--safe" library.flags in
          if library.includes <> [ "." ] then fail "the only include must be ."
          else if foreign && safe then
            fail "a foreign library must not claim --safe"
          else if (not foreign) && not safe then
            fail "flags must contain --safe"
          else if library.unknown_fields <> [] then
            fail ("unknown fields: " ^ String.concat ", " library.unknown_fields)
          else Ok { directory; file; name; depends = library.depends; foreign })

let ( let* ) = Result.bind
let has_name name library = library.name = name

let rec require_distinct = function
  | [] -> Ok ()
  | library :: rest ->
      if List.exists (has_name library.name) rest then
        Error ("duplicate library name: " ^ library.name)
      else require_distinct rest

(* Add the library [name] and what it depends on to [visited], dependencies
   first. [path] holds the libraries being visited, so a name already on it
   closes a cycle, and its length never exceeds the number of libraries. *)
let rec visit libraries path visited name =
  if List.mem name path then
    Error ("dependency cycle: " ^ String.concat " -> " (List.rev (name :: path)))
  else if List.exists (has_name name) visited then Ok visited
  else
    match List.find_opt (has_name name) libraries with
    | None ->
        let owner = match path with [] -> "" | owner :: _ -> " in " ^ owner in
        Error (Printf.sprintf "unknown library %s%s" name owner)
    | Some library ->
        let visit_dependency visited dependency =
          let* visited = visited in
          visit libraries (name :: path) visited dependency
        in
        let* visited =
          List.fold_left visit_dependency (Ok visited) library.depends
        in
        (* Only a cycle through [name] could have added it, and a cycle
           is an error, but the check keeps the result duplicate-free by
           construction, as the model's [add] does. *)
        if List.exists (has_name name) visited then Ok visited
        else Ok (visited @ [ library ])

(* A safe library's dependencies must all be safe: Agda would reject the
   import anyway, and the inventory says so before any module is read. *)
let require_safe (library, dependencies) =
  match List.find_opt (fun dependency -> dependency.foreign) dependencies with
  | Some dependency when not library.foreign ->
      Error
        (Printf.sprintf "safe library %s depends on foreign library %s"
           library.name dependency.name)
  | _ -> Ok ()

let rec all_ok check = function
  | [] -> Ok []
  | item :: rest ->
      let* checked = check item in
      let* rest = all_ok check rest in
      Ok (checked :: rest)

(* Every library with its dependencies in the order to load them. *)
let closure libraries =
  let resolve library =
    let* order = visit libraries [] [] library.name in
    let is_dependency other = not (has_name library.name other) in
    Ok (library, List.filter is_dependency order)
  in
  let* () = require_distinct libraries in
  let* resolved = all_ok resolve libraries in
  let* _ = all_ok require_safe resolved in
  Ok resolved

let libraries_file libraries =
  String.concat "" (List.map (fun library -> library.file ^ "\n") libraries)
