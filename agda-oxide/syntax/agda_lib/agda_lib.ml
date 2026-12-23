(* The libraries that a library depends on, found by name among the known ones. *)

include Library_format
include Library_owner

type resolve_error =
  | Library_not_found of string
  | Ambiguous_library of string * string list

(* As Agda's [findLib']: the greatest matching names, all equal. *)
let find_library known dependency =
  let wanted = Library_name.of_string dependency in
  let candidate ((_, library) as entry) =
    match Option.map Library_name.of_string library.name with
    | Some name when Library_name.matches ~wanted name -> Some (name, entry)
    | _ -> None
  in
  let named = List.filter_map candidate known in
  match
    List.stable_sort (fun (x, _) (y, _) -> Library_name.compare y x) named
  with
  | [] -> Error (Library_not_found dependency)
  | (best, entry) :: rest -> (
      match
        List.filter (fun (other, _) -> Library_name.compare best other = 0) rest
      with
      | [] -> Ok entry
      | others ->
          Error
            (Ambiguous_library
               ( dependency,
                 List.map (fun (_, (file, _)) -> file) ((best, entry) :: others)
               )))

let dependencies ~known library =
  let rec find visited found missing = function
    | [] -> Ok (List.rev found, List.rev missing)
    | dependency :: rest -> (
        if List.mem dependency visited then find visited found missing rest
        else
          let visited = dependency :: visited in
          match find_library known dependency with
          | Error (Library_not_found name) ->
              find visited found (name :: missing) rest
          | Error _ as error -> error
          | Ok ((file, library) as entry) ->
              let found =
                if List.exists (fun (other, _) -> String.equal other file) found
                then found
                else entry :: found
              in
              find visited found missing (library.depends @ rest))
  in
  find [] [] [] library.depends

let resolve_error_message = function
  | Library_not_found name ->
      Printf.sprintf
        "[LibraryError] Library '%s' not found.\n\
         Ag2O looks for it in the library files beside the importing library."
        name
  | Ambiguous_library (name, files) ->
      String.concat "\n"
        (Printf.sprintf "[LibraryError] Ambiguous library '%s'." name
        :: "Could refer to any one of"
        :: List.map (fun file -> "  " ^ file) files)
