type t = {
  directory : string;
  file : string;
  name : string;
  depends : string list;
}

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
          if library.includes <> [ "." ] then fail "the only include must be ."
          else if not (List.mem "--safe" library.flags) then
            fail "flags must contain --safe"
          else if library.unknown_fields <> [] then
            fail ("unknown fields: " ^ String.concat ", " library.unknown_fields)
          else Ok { directory; file; name; depends = library.depends })

let ( let* ) = Result.bind

(* Depth-first, post-order. [path] holds the libraries being visited, so a
   name already on it closes a cycle, and its length never exceeds the number
   of libraries. *)
let closure libraries =
  let find name =
    List.find_opt (fun library -> library.name = name) libraries
  in
  let rec visit path visited name =
    if List.mem name path then
      Error
        ("dependency cycle: " ^ String.concat " -> " (List.rev (name :: path)))
    else if List.exists (fun library -> library.name = name) visited then
      Ok visited
    else
      match find name with
      | None ->
          Error
            (Printf.sprintf "unknown library %s%s" name
               (match path with [] -> "" | owner :: _ -> " in " ^ owner))
      | Some library ->
          let* visited =
            List.fold_left
              (fun visited dependency ->
                let* visited = visited in
                visit (name :: path) visited dependency)
              (Ok visited) library.depends
          in
          (* Only a cycle through [name] could have added it, and a cycle
             is an error, but the check keeps the result duplicate-free by
             construction, as the model's [add] does. *)
          if List.exists (fun other -> other.name = name) visited then
            Ok visited
          else Ok (visited @ [ library ])
  in
  let rec distinct = function
    | [] -> Ok ()
    | library :: rest ->
        if List.exists (fun other -> other.name = library.name) rest then
          Error ("duplicate library name: " ^ library.name)
        else distinct rest
  in
  let rec resolve = function
    | [] -> Ok []
    | library :: rest ->
        let* order = visit [] [] library.name in
        let dependencies =
          List.filter (fun other -> other.name <> library.name) order
        in
        let* rest = resolve rest in
        Ok ((library, dependencies) :: rest)
  in
  let* () = distinct libraries in
  resolve libraries

let libraries_file libraries =
  String.concat "" (List.map (fun library -> library.file ^ "\n") libraries)
