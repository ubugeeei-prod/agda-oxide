(* The library file that owns a module, for [ag2o check] and the language
   server alike. As in Agda, the library file that owns a module gives it its
   flags, and the one that owns the checked file also gives the include
   directories. *)

module AgdaLib = Agda_lib

type files = {
  list_directory : string -> (AgdaLib.directory option, string) result;
  read_library : string -> limit:int -> (Source.t, string) result;
  list_subdirectories : string -> (string list, string) result;
}

let library_byte_limit = 1024 * 1024

(* The library files met while checking one source, by starting directory
   and by file. *)
type t = {
  files : files;
  directories : (string * AgdaLib.directory) option array;
  mutable owners : (string * (AgdaLib.owner option, string) result) list;
  mutable parsed : (string * (AgdaLib.t, string) result) list;
  mutable known : (string * (string * AgdaLib.t) list) list;
}

let create files =
  {
    files;
    directories = Array.make 128 None;
    owners = [];
    parsed = [];
    known = [];
  }

(* Sibling modules share the walk from their parent to the nearest
   library. Keep only successful listings for this check. A collision
   costs a fresh read, and each lookup still counts its own depth. *)
let list_directory libraries path =
  let entries = libraries.directories in
  let slot = Hashtbl.hash path mod Array.length entries in
  match entries.(slot) with
  | Some (key, entry) when String.equal key path -> Ok (Some entry)
  | _ -> (
      match libraries.files.list_directory path with
      | Ok (Some entry) as result ->
          entries.(slot) <- Some (path, entry);
          result
      | (Ok None | Error _) as result -> result)

(* A check meets few directories and library files, so the memo is a list. *)
let memo entries key compute =
  match List.assoc_opt key entries with
  | Some value -> (value, entries)
  | None ->
      let value = compute () in
      (value, (key, value) :: entries)

let library_owner libraries directory =
  let owner, owners =
    memo libraries.owners directory (fun () ->
        AgdaLib.locate ~list:(list_directory libraries) directory
        |> Result.map_error AgdaLib.locate_error_message)
  in
  libraries.owners <- owners;
  owner

let library_file libraries file =
  let parsed, files =
    memo libraries.parsed file (fun () ->
        match libraries.files.read_library file ~limit:library_byte_limit with
        | Error reason ->
            Error
              (Printf.sprintf "Failed to read library file %s.\nReason: %s" file
                 reason)
        | Ok text ->
            AgdaLib.parse (Source.bytes text)
            |> Result.map_error (AgdaLib.error_message ~file))
  in
  libraries.parsed <- files;
  parsed

(* The only library file in [directory] and what it declares, if it can be
   read and parsed. *)
let library_in libraries directory =
  match libraries.files.list_directory directory with
  | Ok (Some { path; library_files = [ file ]; _ }) ->
      let file = Filename.concat path file in
      Result.to_option (library_file libraries file)
      |> Option.map (fun library -> (file, library))
  | _ -> None

(* The libraries that a library in [directory] can depend on: those whose
   directories are beside it, each with one library file. Agda reads them
   from its libraries file instead. Files that cannot be read or parsed are
   left out. *)
let known_libraries libraries directory =
  let root = Filename.dirname directory in
  let known, entries =
    memo libraries.known root (fun () ->
        match libraries.files.list_subdirectories root with
        | Error _ -> []
        | Ok names ->
            List.filter_map
              (fun name -> library_in libraries (Filename.concat root name))
              names)
  in
  libraries.known <- entries;
  known

let includes (file, (library : AgdaLib.t)) =
  List.map (Filename.concat (Filename.dirname file)) library.includes

(* The include directories of the libraries that [parsed], the contents of
   [owner], depends on. The catalogue holds only the libraries beside the
   owner. Agda may find the others in its libraries file, so they are left to
   [--include]. *)
let dependency_includes libraries (owner : AgdaLib.owner) (parsed : AgdaLib.t) =
  match parsed.depends with
  | [] -> Ok []
  | _ -> (
      let known = known_libraries libraries (Filename.dirname owner.file) in
      match AgdaLib.dependencies ~known parsed with
      | Ok (found, _missing) -> Ok (List.concat_map includes found)
      | Error error -> Error (AgdaLib.resolve_error_message error))

let resolve_owned libraries ~module_name (owner : AgdaLib.owner) =
  let ( let* ) = Result.bind in
  let* () =
    match AgdaLib.too_far_down owner ~module_name with
    | Some message -> Error message
    | None -> Ok ()
  in
  let* parsed =
    Result.map_error (( ^ ) "[LibraryError] ")
      (library_file libraries owner.file)
  in
  let* inherited = dependency_includes libraries owner parsed in
  Ok
    ( Check.Library { file = owner.file; flags = parsed.flags },
      includes (owner.file, parsed) @ inherited )

let resolve libraries ~module_name path : Check.library * string list =
  match library_owner libraries (Filename.dirname path) with
  | Error message -> (Library_error ("[LibraryError] " ^ message), [])
  | Ok None -> (No_library, [])
  | Ok (Some owner) -> (
      match resolve_owned libraries ~module_name owner with
      | Ok resolved -> resolved
      | Error message -> (Library_error message, []))
