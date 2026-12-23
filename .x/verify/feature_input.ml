let root = ".x/fixtures/owned/features"

type chapter = { number : int; name : string; word : string; title : string }

let chapters =
  List.mapi
    (fun index (name, word, title) -> { number = index + 1; name; word; title })
    [
      ("lexical_structure", "lexical_structure", "Lexical Structure");
      ("core_language", "core_language", "Core language");
      ("function_types", "function_types", "Function Types");
      ("lambda_abstraction", "lambda_abstraction", "Lambda Abstraction");
      ("implicit_arguments", "implicit_arguments", "Implicit Arguments");
      ("telescopes", "telescopes", "Telescopes");
      ("function_definitions", "function_definitions", "Function Definitions");
      ("data_types", "datatypes", "Data Types");
      ("record_types", "recordtypes", "Record Types");
      ("let_and_where", "letandwhere", "Local Definitions: let and where");
      ("mutual_recursion", "mutualrecursion", "Mutual Recursion");
      ("postulates", "postulates", "Postulates");
      ("module_system", "modulesystem", "Module System");
      ("mixfix_operators", "mixfix_operators", "Mixfix Operators");
      ("syntax_declarations", "syntaxdeclarations", "Syntax Declarations");
      ("syntactic_sugar", "syntactic_sugar", "Syntactic Sugar");
      ("pattern_synonyms", "patternsynonyms", "Pattern Synonyms");
      ("literal_overloading", "literal_overloading", "Literal Overloading");
      ("built_ins", "built_ins", "Built-ins");
      ("abstract_definitions", "abstractdefinitions", "Abstract definitions");
      ("opaque_definitions", "opaquedefinitions", "Opaque definitions");
      ( "generalization_of_declared_variables",
        "generalization_of_declared_variables",
        "Generalization of Declared Variables" );
      ("with_abstraction", "withabstraction", "With-Abstraction");
      ("copatterns", "copatterns", "Copatterns");
      ("coverage_checking", "coverage_checking", "Coverage Checking");
      ("termination_checking", "termination_checking", "Termination Checking");
      ("positivity_checking", "positivity_checking", "Positivity Checking");
      ("universe_levels", "universe_levels", "Universe Levels");
      ("sort_system", "sort_system", "Sort System");
      ("cumulativity", "cumulativity", "Cumulativity");
      ("prop", "prop", "Prop");
      ("without_k", "without_k", "Without K");
      ("safe_agda", "safe_agda", "Safe Agda");
      ("irrelevance", "irrelevance", "Irrelevance");
      ("runtime_irrelevance", "runtime_irrelevance", "Run-time Irrelevance");
      ("modalities", "modalities", "Modalities");
      ("polarity", "polarity", "Polarity Annotations");
      ("instance_arguments", "instancearguments", "Instance Arguments");
      ("lossy_unification", "lossy_unification", "Lossy Unification");
      ("rewriting", "rewriting", "Rewriting");
      ("pragmas", "pragmas", "Pragmas");
      ("coinduction", "coinduction", "Coinduction");
      ("sized_types", "sized_types", "Sized Types");
      ("guarded", "guarded", "Guarded Type Theory");
      ("cubical", "cubical", "Cubical");
      ("cubical_compatible", "cubical_compatible", "Cubical compatible");
      ("two_level", "two_level", "Two-Level Type Theory");
      ("flat", "flat", "Flat Modality");
      ("reflection", "reflection", "Reflection");
      ( "foreign_function_interface",
        "foreign_function_interface",
        "Foreign Function Interface" );
    ]

let label chapter = Printf.sprintf "ch%02d" chapter.number
let directory chapter = label chapter ^ "_" ^ chapter.word

let selects filter chapter =
  List.mem filter
    [
      label chapter;
      directory chapter;
      chapter.word;
      chapter.name;
      label chapter ^ "_" ^ chapter.name;
    ]

type expectation = Accept | Reject of string

type case = {
  chapter : chapter;
  path : string;
  name : string;
  module_name : string;
  topic : string;
  expectation : expectation;
  notes : string list;
  description : string;
  imports : string list;
}

let ( let* ) = Result.bind

(* A [snake_case] word: lowercase letters, digits, and single inner
   underscores, starting with a letter. *)
let word text =
  text <> ""
  && (match text.[0] with 'a' .. 'z' -> true | _ -> false)
  && String.for_all
       (function 'a' .. 'z' | '0' .. '9' | '_' -> true | _ -> false)
       text
  && (not (String.ends_with ~suffix:"_" text))
  &&
  let rec single position =
    position + 1 >= String.length text
    || (text.[position] <> '_' || text.[position + 1] <> '_')
       && single (position + 1)
  in
  single 0

(* [<prefix>NN_<word>]: two decimal digits and a word. *)
let numbered prefix text =
  let length = String.length prefix in
  if
    String.length text > length + 3
    && String.starts_with ~prefix text
    && String.for_all
         (function '0' .. '9' -> true | _ -> false)
         (String.sub text length 2)
    && text.[length + 2] = '_'
  then
    let rest = String.sub text (length + 3) (String.length text - length - 3) in
    let number = int_of_string (String.sub text length 2) in
    if number > 0 && word rest then Some (number, rest) else None
  else None

let parse_path path =
  let invalid rule = Error (Printf.sprintf "%s: %s" path rule) in
  match String.split_on_char '/' path with
  | [ chapter_part; file ] -> (
      match numbered "ch" chapter_part with
      | None -> invalid "expected a chNN_<chapter> directory"
      | Some (number, page) -> (
          match
            List.find_opt (fun chapter -> chapter.number = number) chapters
          with
          | None ->
              invalid (Printf.sprintf "no chapter is numbered %02d" number)
          | Some chapter when chapter.word <> page ->
              invalid
                (Printf.sprintf "chapter %02d is %s, not %s" number
                   (directory chapter) chapter_part)
          | Some chapter -> (
              let name = Filename.remove_extension file in
              if not (Filename.check_suffix file ".agda") then
                invalid "expected an .agda file"
              else
                match numbered "ex" name with
                | None -> invalid "expected an exNN_<case>.agda file name"
                | Some _ -> Ok (chapter, name))))
  | _ -> invalid "expected chNN_<chapter>/exNN_<case>.agda"

let blank line = String.trim line = ""

let pragma line =
  let line = String.trim line in
  String.starts_with ~prefix:"{-#" line && String.ends_with ~suffix:"#-}" line

let comment line = String.starts_with ~prefix:"--" line

type header_line = Field of string * string | Free | Malformed

let keys = [ "feature"; "expect"; "agda-error"; "note" ]

(* [-- key: value], where the key is one of [keys] or a lowercase compound
   with a hyphen or an underscore, such as a misspelled [agda_error]. Other
   comment lines, including wrapped prose that starts with [word:], are free
   text such as an explanation of the case. *)
let header_field line =
  let body = String.sub line 2 (String.length line - 2) in
  let text = String.trim body in
  match String.index_opt text ':' with
  | None -> Free
  | Some colon ->
      let key = String.sub text 0 colon in
      let value =
        String.trim
          (String.sub text (colon + 1) (String.length text - colon - 1))
      in
      let compound =
        key <> ""
        && String.for_all
             (function 'a' .. 'z' | '-' | '_' -> true | _ -> false)
             key
        && (String.contains key '-' || String.contains key '_')
      in
      if not (List.mem key keys || compound) then Free
      else if value = "" || not (String.starts_with ~prefix:" " body) then
        Malformed
      else Field (key, value)

(* The first token after [import] on a line that opens or imports a module. *)
let imported line =
  match
    String.split_on_char ' ' (String.trim line)
    |> List.filter (fun token -> token <> "")
  with
  | "import" :: name :: _ | "open" :: "import" :: name :: _ -> Some name
  | _ -> None

let sibling_imports chapter lines =
  let own = directory chapter ^ "." in
  let rec collect found = function
    | [] -> Ok (List.rev found)
    | line :: rest -> (
        match imported line with
        | Some name when String.starts_with ~prefix:own name ->
            let base =
              String.sub name (String.length own)
                (String.length name - String.length own)
            in
            (* A name that is not a case cannot be a sibling: Agda reports it. *)
            if String.contains base '.' || numbered "ex" base = None then
              collect found rest
            else
              let path = directory chapter ^ "/" ^ base ^ ".agda" in
              collect
                (if List.mem path found then found else path :: found)
                rest
        | Some name
          when numbered "ch" (List.hd (String.split_on_char '.' name)) <> None
          ->
            Error ("import of another chapter's case " ^ name)
        | _ -> collect found rest)
  in
  collect [] lines

(* The explanation of a case: free comments in or after its header, or else
   the first comment paragraph after the module line, joined into one line. *)
let describe before body =
  let text line = String.trim (String.sub line 2 (String.length line - 2)) in
  let rec paragraph found = function
    | line :: rest when blank line && found = [] -> paragraph found rest
    | line :: rest when comment line -> paragraph (line :: found) rest
    | _ -> List.rev found
  in
  let lines = if before <> [] then before else paragraph [] body in
  List.map text lines
  |> List.filter (fun line ->
         line <> "" && String.exists (fun c -> c <> '-') line)
  |> String.concat " "

(* The header fields, the header's other comments, and the lines after it. *)
let parse_header lines =
  let rec after_pragmas = function
    | line :: rest when blank line || pragma line -> after_pragmas rest
    | lines -> lines
  in
  let rec header fields free = function
    | line :: rest when comment line -> (
        match header_field line with
        | Field (key, value) -> header ((key, value) :: fields) free rest
        | Free -> header fields (line :: free) rest
        | Malformed -> Error ("malformed header line: " ^ line))
    | rest -> Ok (List.rev fields, List.rev free, rest)
  in
  header [] [] (after_pragmas lines)

(* The comments before the module line, and the lines after it. *)
let split_at_module module_name lines =
  let prefix = "module " ^ module_name in
  let rec split comments = function
    | line :: rest when blank line -> split comments rest
    | line :: rest when comment line -> split (line :: comments) rest
    | line :: rest
      when String.starts_with ~prefix line
           && (String.length line = String.length prefix
              || line.[String.length prefix] = ' ') ->
        Some (List.rev comments, rest)
    | _ -> None
  in
  split [] lines

let header_values fields key =
  List.filter_map
    (fun (field, value) -> if field = key then Some value else None)
    fields

let required_field fields key =
  match header_values fields key with
  | [ value ] -> Ok value
  | [] -> Error (Printf.sprintf "missing the -- %s: header" key)
  | _ -> Error (Printf.sprintf "more than one -- %s: header" key)

let parse_expectation expect errors =
  match (expect, errors) with
  | "accept", [] -> Ok Accept
  | "accept", _ -> Error "an accepted case has no -- agda-error:"
  | "reject", [ error ] -> Ok (Reject error)
  | "reject", [] -> Error "a rejected case needs -- agda-error:"
  | "reject", _ -> Error "more than one -- agda-error: header"
  | _ -> Error "expect must be accept or reject"

(* The topic of a feature below its chapter: the manual page name, its file
   name with hyphens, or the directory's spelling of it. *)
let parse_topic (chapter : chapter) feature =
  let hyphenated =
    String.map (function '_' -> '-' | byte -> byte) chapter.name
  in
  let prefix =
    List.find_opt
      (fun spelling -> String.starts_with ~prefix:(spelling ^ "/") feature)
      [ chapter.name; hyphenated; chapter.word ]
    |> Option.value ~default:chapter.name
    |> fun spelling -> spelling ^ "/"
  in
  let start = String.length prefix in
  if not (String.starts_with ~prefix feature) then
    Error ("the feature must start with " ^ prefix)
  else if String.length feature = start then
    Error "the feature needs a topic after the chapter"
  else Ok (String.sub feature start (String.length feature - start))

let parse ~path text =
  let* chapter, name = parse_path path in
  let module_name = directory chapter ^ "." ^ name in
  (* A byte order mark may precede the first line. *)
  let text =
    if String.starts_with ~prefix:"\xef\xbb\xbf" text then
      String.sub text 3 (String.length text - 3)
    else text
  in
  let lines = String.split_on_char '\n' text in
  Result.map_error (fun rule -> Printf.sprintf "%s: %s" path rule)
  @@
  let* fields, free, rest = parse_header lines in
  let* () =
    match List.find_opt (fun (key, _) -> not (List.mem key keys)) fields with
    | Some (key, _) -> Error ("unknown header key " ^ key)
    | None -> Ok ()
  in
  let* feature = required_field fields "feature" in
  let* expect = required_field fields "expect" in
  let* expectation =
    parse_expectation expect (header_values fields "agda-error")
  in
  let* topic = parse_topic chapter feature in
  let* comments, body =
    Option.to_result
      ~none:("expected module " ^ module_name ^ " after the header")
      (split_at_module module_name rest)
  in
  let* imports = sibling_imports chapter lines in
  if List.mem path imports then Error "the case imports itself"
  else
    Ok
      {
        chapter;
        path;
        name;
        module_name;
        topic;
        expectation;
        notes = header_values fields "note";
        description = describe (free @ comments) body;
        imports;
      }

let dependencies cases case =
  let rec visit seen = function
    | [] -> Ok seen
    | path :: rest when List.mem path seen -> visit seen rest
    | path :: rest -> (
        match List.find_opt (fun other -> other.path = path) cases with
        | None when path <> case.path -> visit seen rest
        | None -> Error (case.path ^ ": not among the cases")
        | Some other -> visit (path :: seen) (other.imports @ rest))
  in
  Result.map (List.sort String.compare) (visit [] [ case.path ])
