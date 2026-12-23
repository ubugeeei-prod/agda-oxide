(* The library file that owns the modules of a directory. *)

type directory = {
  path : string;
  parent : string option;
  library_files : string list;
}

type owner = { file : string; above : int }

type locate_error =
  | Several_library_files of string * string list
  | Unreadable of string

let (locate @ portable) ~(list @ local) start =
  let rec search directory above =
    match list directory with
    | Error message -> Error (Unreadable message)
    | Ok None -> Ok None
    | Ok (Some { path; parent; library_files }) -> (
        match library_files with
        | [] -> (
            match parent with
            | Some parent -> search parent (above + 1)
            | None -> Ok None)
        | [ file ] -> Ok (Some { file = Filename.concat path file; above })
        | files ->
            Error (Several_library_files (path, List.sort String.compare files))
        )
  in
  search start 0 [@nontail]

let locate_error_message = function
  | Several_library_files (root, files) ->
      String.concat "\n"
        (("The project root " ^ root)
        :: "may contain only one .agda-lib file, but I found several:"
        :: List.map (fun file -> "- " ^ file) files)
  | Unreadable message -> message

let too_far_down { file; above } ~module_name =
  let size = List.length (String.split_on_char '.' module_name) in
  if above < size - 1 then
    Some
      (Printf.sprintf
         "[LibTooFarDown] An .agda-lib file for %s\n\
          must not be located in the directory %s"
         module_name (Filename.dirname file))
  else None
