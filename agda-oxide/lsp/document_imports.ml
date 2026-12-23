module Paths = Set.Make (String)

type files = {
  includes : string list @@ global;
  read : string -> limit:int -> (Source.t option, Check.import_error) result
  @@ global;
  libraries : Owning_library.files option @@ global;
}

type dependencies = Paths of Paths.t | Exhausted

let empty = Paths Paths.empty

let is_empty = function
  | Paths paths -> Paths.is_empty paths
  | Exhausted -> false

let affected dependencies changed =
  match dependencies with
  | Paths paths -> not (Paths.disjoint changed paths)
  | Exhausted -> not (Paths.is_empty changed)

let normalize path =
  let rec components reversed = function
    | [] -> "/" ^ String.concat "/" (List.rev reversed)
    | ("" | ".") :: rest -> components reversed rest
    | ".." :: rest ->
        components (match reversed with [] -> [] | _ :: tail -> tail) rest
    | part :: rest -> components (part :: reversed) rest
  in
  components [] (String.split_on_char '/' path)

(* The offset of the absolute path in a local file URI, or the URI length for
   any other URI. *)
let path_start uri =
  if String.starts_with ~prefix:"file:///" uri then 7
  else if String.starts_with ~prefix:"file://localhost/" uri then 16
  else String.length uri

let hex = function
  | '0' .. '9' as digit -> Char.code digit - Char.code '0'
  | 'a' .. 'f' as digit -> Char.code digit - Char.code 'a' + 10
  | 'A' .. 'F' as digit -> Char.code digit - Char.code 'A' + 10
  | _ -> -1

(* A document path ends in a file name. A final empty or dot segment, as in
   [file:///] or [file:///p/..], names a directory. *)
let names_file path =
  let name =
    match String.rindex_opt path '/' with
    | Some slash -> String.sub path (slash + 1) (String.length path - slash - 1)
    | None -> path
  in
  name <> "" && name <> "." && name <> ".."

(* Percent-decode a local file URI into a normalized absolute path. Queries,
   fragments, NUL bytes, invalid UTF-8, and directory paths are refused. *)
let file_path uri =
  let start = path_start uri in
  let length = String.length uri in
  if start = length || length > 8192 then None
  else
    let path = Buffer.create (length - start) in
    let rec decode index =
      if index = length then
        let path = Buffer.contents path in
        if Utf8.valid path && names_file path then Some (normalize path)
        else None
      else
        match uri.[index] with
        | '\000' | '?' | '#' -> None
        | '%' when index + 2 < length ->
            let high = hex uri.[index + 1] and low = hex uri.[index + 2] in
            if high < 0 || low < 0 || (high = 0 && low = 0) then None
            else (
              Buffer.add_char path (Char.chr ((high lsl 4) lor low));
              decode (index + 3))
        | '%' -> None
        | ch ->
            Buffer.add_char path ch;
            decode (index + 1)
    in
    decode start

(* The local file URI of an absolute path, percent-encoding every byte other
   than unreserved characters and slashes, so [file_path] reads it back. *)
let file_uri path =
  if String.length path = 0 || path.[0] <> '/' || not (names_file path) then
    None
  else
    let uri = Buffer.create (String.length path + 8) in
    Buffer.add_string uri "file://";
    String.iter
      (fun byte ->
        match byte with
        | 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '-' | '.' | '_' | '~' | '/' ->
            Buffer.add_char uri byte
        | byte ->
            Buffer.add_string uri (Printf.sprintf "%%%02X" (Char.code byte)))
      path;
    Some (Buffer.contents uri)

(* What the lookups of one check may still use, and the paths they named. *)
type allowance = {
  attempts : int;
  path_bytes : int;
  source_bytes : int;
  paths : Paths.t;
  exhausted : bool;
}

(* Charge one lookup, and the spelling of a path not seen before. *)
let admit allowance path =
  let new_path = not (Paths.mem path allowance.paths) in
  let bytes = String.length path in
  if allowance.attempts = 0 || (new_path && bytes > allowance.path_bytes) then
    None
  else
    let allowance = { allowance with attempts = allowance.attempts - 1 } in
    if new_path then
      Some
        {
          allowance with
          path_bytes = allowance.path_bytes - bytes;
          paths = Paths.add path allowance.paths;
        }
    else Some allowance

let with_loader ~(files @ local) ~overlay ~path ~source_bytes syntax check =
  let allowance =
    ref
      {
        attempts = 4096;
        path_bytes = 128 * 1024;
        source_bytes = max 0 ((64 * 1024 * 1024) - source_bytes);
        paths = Paths.empty;
        exhausted = false;
      }
  in
  (* The library files of one check are read once, as [ag2o check] reads
     them. *)
  let library =
    match files.libraries with
    | None -> fun ~module_name:_ _ -> (Check.No_library, [])
    | Some libraries ->
        let owners = Owning_library.create libraries in
        fun ~module_name path -> Owning_library.resolve owners ~module_name path
  in
  let root_library, library_includes =
    library ~module_name:(Check.module_name ~path syntax) path
  in
  let roots =
    Check.import_roots ~path
      ~includes:(library_includes @ files.includes)
      syntax
  in
  let read = files.read in
  (* An open editor snapshot takes precedence over the file on disk. *)
  let source path =
    let limit = min (16 * 1024 * 1024) !allowance.source_bytes in
    match overlay path with
    | Some source when Source.length source <= limit -> Ok (Some source)
    | Some _ -> Error (Check.Import_limit path)
    | None -> read path ~limit
  in
  let resolve =
    Check.resolve_import ~roots ~read:(fun candidate ->
        let path = normalize candidate in
        match admit !allowance path with
        | None ->
            allowance := { !allowance with exhausted = true };
            Check.Refused (Import_limit path)
        | Some charged -> (
            allowance := charged;
            match source path with
            | Ok None -> Check.Missing
            | Ok (Some source) ->
                allowance :=
                  {
                    charged with
                    source_bytes = charged.source_bytes - Source.length source;
                  };
                Check.Loaded (path, source, Check.No_library)
            | Error error -> Check.Refused error))
  in
  let load name =
    match resolve name with
    | Check.Loaded (path, source, _) ->
        Check.Loaded (path, source, fst (library ~module_name:name path))
    | (Check.Missing | Check.Conflicting_sources _ | Check.Refused _) as reply
      ->
        reply
  in
  (* A restored check validates its imports through the same accounting. A
     rejected restoration rewinds it, so checking from scratch is charged as
     if nothing had been validated. *)
  let speculate () =
    let saved = !allowance in
    let rewind () =
      allowance := saved;
      load
    in
    (load, rewind)
  in
  let result = check ~library:root_library ~load ~speculate syntax in
  let { paths; exhausted; _ } = !allowance in
  (result, if exhausted then Exhausted else Paths paths)
