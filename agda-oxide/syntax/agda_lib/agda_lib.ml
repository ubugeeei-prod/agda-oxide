type t = {
  name : string option;
  includes : string list;
  depends : string list;
  flags : string list;
  unknown_fields : string list;
}

type error =
  | Bad_library_name of string
  | Duplicate_fields of string list
  | Missing_field_name of int
  | Bad_field_name of int * string
  | Missing_colon_for_field of int * string
  | Content_without_field of int

(* Haskell's [isSpace] on the ASCII range, which is all the format uses. *)
let is_space = function
  | ' ' | '\t' | '\n' | '\r' | '\011' | '\012' -> true
  | _ -> false

(* Haskell's [words]: the maximal runs of non-space bytes. *)
let words text =
  let word start stop acc =
    if stop > start then String.sub text start (stop - start) :: acc else acc
  in
  let rec go start index acc =
    if index = String.length text then List.rev (word start index acc)
    else if is_space text.[index] then
      go (index + 1) (index + 1) (word start index acc)
    else go start (index + 1) acc
  in
  go 0 0 []

let rtrim text =
  let rec last index =
    if index > 0 && is_space text.[index - 1] then last (index - 1) else index
  in
  String.sub text 0 (last (String.length text))

let ltrim text =
  let length = String.length text in
  let rec first index =
    if index < length && is_space text.[index] then first (index + 1) else index
  in
  let start = first 0 in
  String.sub text start (length - start)

(* A line comment starts at [--] followed by white space. Trailing white space
   goes too. *)
let strip_comment line =
  let length = String.length line in
  let rec cut index =
    if index + 2 >= length then length
    else if
      line.[index] = '-' && line.[index + 1] = '-' && is_space line.[index + 2]
    then index
    else cut (index + 1)
  in
  rtrim (String.sub line 0 (cut 0))

type line = Header of int * string | Content of int * string

let parse_line number line =
  if line = "" then Ok []
  else if is_space line.[0] then Ok [ Content (number, ltrim line) ]
  else
    match String.index_opt line ':' with
    | None -> Error (Missing_colon_for_field (number, ltrim line))
    | Some colon -> (
        let header = String.sub line 0 colon in
        let rest =
          ltrim (String.sub line (colon + 1) (String.length line - colon - 1))
        in
        match words header with
        | [ field ] ->
            Ok
              (Header (number, field)
              :: (if rest = "" then [] else [ Content (number, rest) ]))
        | [] -> Error (Missing_field_name number)
        | _ -> Error (Bad_field_name (number, header)))

let rec group = function
  | [] -> Ok []
  | Content (number, _) :: _ -> Error (Content_without_field number)
  | Header (_, field) :: rest ->
      let rec contents acc = function
        | Content (_, text) :: rest -> contents (text :: acc) rest
        | rest -> (List.rev acc, rest)
      in
      let lines, rest = contents [] rest in
      Result.map (fun entries -> (field, lines) :: entries) (group rest)

(* The generic layer of the format: each field name with its content lines. *)
let field_entries text =
  let rec lines number acc = function
    | [] -> group (List.concat (List.rev acc))
    | line :: rest -> (
        match parse_line number (strip_comment line) with
        | Ok parsed -> lines (number + 1) (parsed :: acc) rest
        | Error _ as error -> error)
  in
  (* Haskell's [lines] drops the empty line after a final newline, which the
     format ignores anyway. *)
  lines 1 [] (String.split_on_char '\n' text)

(* Paths are separated by spaces. A backslash escapes a space or a
   backslash. *)
let paths text =
  let buffer = Buffer.create 16 in
  let finish_path acc =
    let path = Buffer.contents buffer in
    Buffer.clear buffer;
    if path = "" then acc else path :: acc
  in
  let length = String.length text in
  let rec go index acc =
    if index = length then List.rev (finish_path acc)
    else
      match text.[index] with
      | '\\'
        when index + 1 < length
             && (text.[index + 1] = ' ' || text.[index + 1] = '\\') ->
          Buffer.add_char buffer text.[index + 1];
          go (index + 2) acc
      | ' ' -> go (index + 1) (finish_path acc)
      | char ->
          Buffer.add_char buffer char;
          go (index + 1) acc
  in
  go 0 []

let split_commas text =
  words (String.map (fun char -> if char = ',' then ' ' else char) text)

let duplicates fields =
  List.sort_uniq String.compare fields
  |> List.filter (fun field ->
         List.length (List.filter (String.equal field) fields) > 1)

let empty =
  { name = None; includes = []; depends = []; flags = []; unknown_fields = [] }

let field library (header, lines) =
  match header with
  | "name" -> (
      match List.map words lines with
      | [ [ name ] ] -> Ok { library with name = Some name }
      | _ -> Error (Bad_library_name (String.concat " " lines)))
  | "include" -> Ok { library with includes = List.concat_map paths lines }
  | "depend" -> Ok { library with depends = List.concat_map split_commas lines }
  | "flags" -> Ok { library with flags = List.concat_map words lines }
  | unknown ->
      Ok { library with unknown_fields = library.unknown_fields @ [ unknown ] }

let parse text =
  Result.bind (field_entries text) (fun entries ->
      match duplicates (List.map fst entries) with
      | _ :: _ as fields -> Error (Duplicate_fields fields)
      | [] ->
          List.fold_left
            (fun library entry -> Result.bind library (fun l -> field l entry))
            (Ok empty) entries)

let error_message ~file error =
  let at line message = Printf.sprintf "%s:%d: %s" file line message in
  let show text = "\"" ^ String.escaped text ^ "\"" in
  match error with
  | Bad_library_name name ->
      Printf.sprintf "%s: Bad library name: '%s'" file name
  | Duplicate_fields fields ->
      Printf.sprintf "%s: Duplicate %s %s" file
        (if List.length fields = 1 then "field:" else "fields:")
        (String.concat ", " (List.map (fun field -> "'" ^ field ^ "'") fields))
  | Missing_field_name line -> at line "Missing field name"
  | Bad_field_name (line, field) -> at line ("Bad field name " ^ show field)
  | Missing_colon_for_field (line, field) ->
      at line ("Missing ':' for field  " ^ show field)
  | Content_without_field line -> at line "Missing field"

type directory = {
  path : string;
  parent : string option;
  library_files : string list;
}

type owner = { file : string; above : int }

type locate_error =
  | Several_library_files of string * string list
  | Unreadable of string

let locate ~list start =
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

(* Agda's [LibName]: a base and the version after its last dash, as in
   [foo-1.2]. A missing version compares above every version. *)
type name = { base : string; version : int list }

let name_of text =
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

let compare_names x y =
  compare (x.base, x.version = [], x.version) (y.base, y.version = [], y.version)

let has_match x y =
  String.equal x.base y.base && (x.version = y.version || x.version = [])

type resolve_error =
  | Library_not_found of string
  | Ambiguous_library of string * string list

(* As Agda's [findLib']: the greatest matching names, all equal. *)
let find_library known dependency =
  let wanted = name_of dependency in
  let named =
    List.filter_map
      (fun ((_, library) as entry) ->
        match library.name with
        | Some name when has_match wanted (name_of name) ->
            Some (name_of name, entry)
        | _ -> None)
      known
  in
  match List.stable_sort (fun (x, _) (y, _) -> compare_names y x) named with
  | [] -> Error (Library_not_found dependency)
  | (best, entry) :: rest -> (
      match
        List.filter (fun (other, _) -> compare_names best other = 0) rest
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
