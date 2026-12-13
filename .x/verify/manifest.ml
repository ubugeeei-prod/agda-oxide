type fixture = {
  name : string;
  path : string;
  release : string;
  revision : string;
  oracle_version : string;
  notices : (string * string) list;
  entrypoints : string list;
  includes : string list;
  flags : string list;
  coverage_roots : string list;
  coverage_extensions : string list;
  coverage_includes : string list;
}

let path = ".x/fixtures/manifest.json"
let max_bytes = 262144

let read () =
  In_channel.with_open_bin path (fun channel ->
      let size = In_channel.length channel in
      if size > Int64.of_int max_bytes then
        failwith "fixture manifest exceeds size limit";
      In_channel.really_input_string channel (Int64.to_int size) |> Option.get)

let relative_path path =
  List.for_all
    (function "" | "." | ".." | ".git" -> false | _ -> true)
    (String.split_on_char '/' path)
  && not (String.exists (fun byte -> Char.code byte < 32 || byte = '\\') path)

let object_id digest =
  List.mem (String.length digest) [ 40; 64 ]
  && String.for_all
       (function '0' .. '9' | 'a' .. 'f' -> true | _ -> false)
       digest

let valid_name name =
  name <> ""
  && String.for_all
       (function 'a' .. 'z' | '0' .. '9' | '_' -> true | _ -> false)
       name
  && name <> "results"

exception Invalid of string

let invalid name = raise (Invalid ("invalid fixture manifest field: " ^ name))

let field object_ name =
  match Json.member object_ name with
  | Some value -> value
  | None -> invalid name

let string name = function Json.String value -> value | _ -> invalid name

let strings name = function
  | Json.Array values -> List.map (string name) values
  | _ -> invalid name

let notices = function
  | Json.Object (_ :: _ as notices) ->
      List.map (fun (path, digest) -> (path, string path digest)) notices
  | _ -> invalid "notices"

let source_extensions = [ ".agda"; ".lagda"; ".lagda.md"; ".lagda.tex" ]

let coverage_extensions entry =
  match Json.member entry "coverage_extensions" with
  | None -> Some [ ".agda" ]
  | Some (Json.Array (_ :: _ as values)) ->
      let rec collect acc = function
        | [] -> Some (List.rev acc)
        | Json.String ext :: rest
          when List.mem ext source_extensions && not (List.mem ext acc) ->
            collect (ext :: acc) rest
        | _ -> None
      in
      collect [] values
  | _ -> None

let fixture entry =
  let text name = string name (field entry name) in
  let list name = strings name (field entry name) in
  let name = text "name" in
  let path = text "path" in
  let revision = text "revision" in
  let includes = list "include" in
  let coverage_roots = list "coverage_roots" in
  let coverage_includes =
    match Json.member entry "coverage_include" with
    | Some value -> strings "coverage_include" value
    | None -> includes
  in
  if not (valid_name name) then invalid "name";
  if
    (not (relative_path path))
    || not (String.starts_with ~prefix:".x/fixtures/git/" path)
  then invalid "path";
  if not (object_id revision) then invalid "revision";
  if
    coverage_roots <> [ "." ]
    && (coverage_roots = [] || not (List.for_all relative_path coverage_roots))
  then invalid "coverage_roots";
  let coverage_extensions =
    match coverage_extensions entry with
    | Some extensions -> extensions
    | None -> invalid "coverage_extensions"
  in
  if not (List.for_all relative_path coverage_includes) then
    invalid "coverage_include";
  {
    name;
    path;
    release = text "release";
    revision;
    oracle_version = text "oracle_version";
    notices = notices (field entry "notices");
    entrypoints = list "entrypoints";
    includes;
    flags = list "flags";
    coverage_roots;
    coverage_extensions;
    coverage_includes;
  }

let unique key fixtures =
  let keys = List.map key fixtures in
  List.length (List.sort_uniq String.compare keys) = List.length keys

let fixtures text =
  let root = Json.parse ~max_bytes text in
  if Json.integer (field root "schema") <> Some 1 then invalid "schema";
  let fixtures =
    match field root "fixtures" with
    | Json.Array (_ :: _ as entries) -> List.map fixture entries
    | _ -> invalid "fixtures"
  in
  if not (unique (fun fixture -> fixture.name) fixtures) then
    invalid "duplicate name";
  if not (unique (fun fixture -> fixture.path) fixtures) then
    invalid "duplicate path";
  fixtures

let parse text =
  match fixtures text with
  | fixtures -> Ok fixtures
  | exception Invalid message -> Error message
  | exception Json.Error { offset; message } ->
      Error (Printf.sprintf "%s at byte %d: %s" path offset message)
  | exception Json.Duplicate_member name ->
      Error ("duplicate fixture field: " ^ name)
  | exception Json.Resource_exhausted ->
      Error ("manifest exceeds JSON limits: " ^ path)
