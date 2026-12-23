type 'a t = {
  source : string;
  expected : 'a;
  dependencies : string list;
  flags : string option;
}

type agda_rejection = { unlocated : string list; located : string option }
type rejection = { agda : agda_rejection; agx_reason : string }

let valid_component component =
  component <> "" && component <> "." && component <> ".."
  && String.for_all
       (function
         | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '-' | '.' -> true
         | _ -> false)
       component

let parse_dependencies ~source fields =
  let valid_path path =
    Filename.check_suffix path ".agda"
    && List.for_all valid_component (String.split_on_char '/' path)
  in
  match fields with
  | [] -> Ok []
  | [ paths ] ->
      let paths = String.split_on_char ',' paths in
      if not (List.for_all valid_path paths) then
        Error "expected relative Agda paths in the dependency column"
      else if
        List.mem source paths
        || List.length paths
           <> List.length (List.sort_uniq String.compare paths)
      then Error "duplicate source or dependency"
      else Ok paths
  | _ -> Error "expected at most one dependency column"

(* Resolve all paths relative to Agda's test root once, so the Dune rules
   and the oracle cannot disagree about which suite owns a case. *)
let parse ~directory ~inventory ~has_flags text ~expectation_description
    expectation =
  let seen = Hashtbl.create 32 in
  let row line =
    let ( let* ) = Result.bind in
    match String.split_on_char '\t' line with
    | file :: fields
      when valid_component file && Filename.check_suffix file ".agda" ->
        let source = directory ^ "/" ^ file in
        let* expected, rest =
          Option.to_result ~none:expectation_description (expectation fields)
        in
        let* dependencies = parse_dependencies ~source rest in
        if Hashtbl.mem seen file then Error ("duplicate case " ^ file)
        else (
          Hashtbl.add seen file ();
          let flag_file = Filename.remove_extension source ^ ".flags" in
          let flags = if has_flags flag_file then Some flag_file else None in
          Ok { source; expected; dependencies; flags })
    | _ -> Error "expected an upstream Agda filename"
  in
  let rec rows index acc = function
    | [] when acc = [] -> Error (inventory ^ " has no cases")
    | [] -> Ok (List.rev acc)
    | line :: lines
      when String.trim line = "" || String.starts_with ~prefix:"#" line ->
        rows (index + 1) acc lines
    | line :: lines -> (
        match row line with
        | Error message ->
            Error (Printf.sprintf "%s:%d: %s" inventory index message)
        | Ok case -> rows (index + 1) (case :: acc) lines)
  in
  rows 1 [] (String.split_on_char '\n' text)

type warning = { code : string; point : (int * int) option }

let valid_agda_code ~allow_dots code =
  code <> ""
  && String.for_all
       (function
         | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' -> true
         | '.' -> allow_dots
         | _ -> false)
       code

let warning expected =
  let warning code point =
    if valid_agda_code ~allow_dots:false code then Some { code; point }
    else None
  in
  match String.split_on_char '@' expected with
  | [ code ] -> warning code None
  | [ code; position ] -> (
      match String.split_on_char ':' position with
      | [ line; column ] -> (
          match (int_of_string_opt line, int_of_string_opt column) with
          | Some line, Some column when line > 0 && column > 0 ->
              warning code (Some (line, column))
          | _ -> None)
      | _ -> None)
  | _ -> None

let show_warning warning =
  match warning.point with
  | None -> warning.code
  | Some (line, column) -> Printf.sprintf "%s@%d:%d" warning.code line column

let acceptances ~inventory ~has_flags text =
  let rec warnings acc = function
    | [] -> Some (List.rev acc)
    | field :: rest -> (
        match warning field with
        | None -> None
        | Some warning -> warnings (warning :: acc) rest)
  in
  parse ~directory:"Succeed" ~inventory ~has_flags text
    ~expectation_description:
      "expected optional dependencies and comma-separated Code or \
       Code@line:column warnings" (function
    | [] -> Some ([], [])
    | [ dependencies ] -> Some ([], [ dependencies ])
    | [ dependencies; expected ] ->
        let paths = if dependencies = "" then [] else [ dependencies ] in
        Option.map
          (fun warnings -> (warnings, paths))
          (warnings [] (String.split_on_char ',' expected))
    | _ -> None)

let agda_rejection codes =
  let valid_code = valid_agda_code ~allow_dots:true in
  let marker = "@unlocated" in
  let only_unlocated = String.ends_with ~suffix:marker codes in
  let codes =
    if only_unlocated then
      String.sub codes 0 (String.length codes - String.length marker)
    else codes
  in
  match String.split_on_char ',' codes |> List.rev with
  | last :: earlier when valid_code last && List.for_all valid_code earlier ->
      if only_unlocated then
        Some { located = None; unlocated = List.rev (last :: earlier) }
      else Some { located = Some last; unlocated = List.rev earlier }
  | _ -> None

let rejections ~inventory ~has_flags text =
  parse ~directory:"Fail" ~inventory ~has_flags text
    ~expectation_description:
      "expected an Agda error code and an agx diagnostic fragment" (function
    | codes :: agx_reason :: dependencies when String.trim agx_reason <> "" ->
        Option.map
          (fun agda -> ({ agda; agx_reason }, dependencies))
          (agda_rejection codes)
    | _ -> None)

let agda_warnings ~source output =
  let prefix = source ^ ":" in
  let start = String.length prefix in
  let parse line =
    if not (String.starts_with ~prefix line) then None
    else
      let header = String.sub line start (String.length line - start) in
      match String.split_on_char ':' header with
      | [ range; " warning"; code ] ->
          let stop =
            Option.value
              (String.index_opt range '-')
              ~default:(String.length range)
          in
          Some (String.sub range 0 stop, String.trim code)
      | _ -> None
  in
  String.split_on_char '\n' output |> List.filter_map parse

let matches_agda_warning warnings expected =
  let code = "-W[no]" ^ expected.code in
  let point =
    Option.map
      (fun (line, column) -> Printf.sprintf "%d.%d" line column)
      expected.point
  in
  List.exists
    (fun (start, actual) ->
      actual = code && Option.fold ~none:true ~some:(String.equal start) point)
    warnings

let missing_warning ~source ~output expected =
  let warnings = agda_warnings ~source output in
  List.find_opt
    (fun warning -> not (matches_agda_warning warnings warning))
    expected

let agda_error code = "error: [" ^ code ^ "]"
let agx_reason expected = expected.agx_reason

let show_rejection expected =
  let headers = List.map agda_error expected.agda.unlocated in
  let headers =
    match expected.agda.located with
    | Some code -> headers @ [ agda_error code ^ " in the selected source" ]
    | None -> headers
  in
  String.concat " followed by " headers

let error_header line = Scan.contains line "error: ["

let matches_errors ~source ~output expected =
  let headers = String.split_on_char '\n' output |> List.filter error_header in
  let rec matches unlocated headers =
    match (unlocated, headers) with
    | code :: rest, line :: headers ->
        String.equal (String.trim line) (agda_error code)
        && matches rest headers
    | [], remaining -> (
        match (expected.located, remaining) with
        | None, [] -> true
        | Some code, line :: _ ->
            String.starts_with ~prefix:(source ^ ":") line
            && String.ends_with
                 ~suffix:(": " ^ agda_error code)
                 (String.trim line)
        | _ -> false)
    | _, [] -> false
  in
  matches expected.unlocated headers

let matches_rejection ~source ~output rejection =
  matches_errors ~source ~output rejection.agda

let first_error ~source ~output code =
  matches_errors ~source ~output { unlocated = []; located = Some code }
