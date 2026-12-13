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

let parse ~path text =
  let* chapter, name = parse_path path in
  let invalid rule = Error (Printf.sprintf "%s: %s" path rule) in
  let module_name = directory chapter ^ "." ^ name in
  (* A byte order mark may precede the first line. *)
  let text =
    if String.starts_with ~prefix:"\xef\xbb\xbf" text then
      String.sub text 3 (String.length text - 3)
    else text
  in
  let lines = String.split_on_char '\n' text in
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
  (* The comments before the module line, and the lines after it. *)
  let rec module_line comments = function
    | line :: rest when blank line -> module_line comments rest
    | line :: rest when comment line -> module_line (line :: comments) rest
    | line :: rest ->
        let prefix = "module " ^ module_name in
        if
          String.starts_with ~prefix line
          && (String.length line = String.length prefix
             || line.[String.length prefix] = ' ')
        then Some (List.rev comments, rest)
        else None
    | [] -> None
  in
  match header [] [] (after_pragmas lines) with
  | Error rule -> invalid rule
  | Ok (fields, free, rest) -> (
      let values key =
        List.filter_map
          (fun (field, value) -> if field = key then Some value else None)
          fields
      in
      let unknown =
        List.find_opt (fun (key, _) -> not (List.mem key keys)) fields
      in
      match
        (unknown, values "feature", values "expect", values "agda-error")
      with
      | Some (key, _), _, _, _ -> invalid ("unknown header key " ^ key)
      | None, [], _, _ -> invalid "missing the -- feature: header"
      | None, _ :: _ :: _, _, _ -> invalid "more than one -- feature: header"
      | None, _, [], _ -> invalid "missing the -- expect: header"
      | None, _, _ :: _ :: _, _ -> invalid "more than one -- expect: header"
      | None, [ feature ], [ expect ], errors -> (
          (* The manual page name, its file name with hyphens, or the
             directory's spelling of it. *)
          let spellings =
            [
              chapter.name;
              String.map (function '_' -> '-' | byte -> byte) chapter.name;
              chapter.word;
            ]
          in
          let topic_prefix =
            List.find_opt
              (fun spelling ->
                String.starts_with ~prefix:(spelling ^ "/") feature)
              spellings
            |> Option.value ~default:chapter.name
            |> fun spelling -> spelling ^ "/"
          in
          let* expectation =
            match (expect, errors) with
            | "accept", [] -> Ok Accept
            | "accept", _ -> invalid "an accepted case has no -- agda-error:"
            | "reject", [ error ] -> Ok (Reject error)
            | "reject", [] -> invalid "a rejected case needs -- agda-error:"
            | "reject", _ -> invalid "more than one -- agda-error: header"
            | _ -> invalid "expect must be accept or reject"
          in
          if not (String.starts_with ~prefix:topic_prefix feature) then
            invalid ("the feature must start with " ^ topic_prefix)
          else if String.length feature = String.length topic_prefix then
            invalid "the feature needs a topic after the chapter"
          else
            match (module_line [] rest, sibling_imports chapter lines) with
            | None, _ ->
                invalid ("expected module " ^ module_name ^ " after the header")
            | _, Error rule -> invalid rule
            | Some (comments, body), Ok imports ->
                if List.mem path imports then invalid "the case imports itself"
                else
                  Ok
                    {
                      chapter;
                      path;
                      name;
                      module_name;
                      topic =
                        String.sub feature
                          (String.length topic_prefix)
                          (String.length feature - String.length topic_prefix);
                      expectation;
                      notes = values "note";
                      description = describe (free @ comments) body;
                      imports;
                    }))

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

type outcome = Accepted | Rejected | Unsupported | Exhausted

let contains text fragment =
  let length = String.length fragment in
  let rec search position =
    position + length <= String.length text
    && (String.sub text position length = fragment || search (position + 1))
  in
  search 0

let classify ~exit ~diagnostics =
  match exit with
  | 0 -> Some Accepted
  | 1 when contains diagnostics ": unsupported" -> Some Unsupported
  | 1 -> Some Rejected
  | 3 -> Some Exhausted
  | _ -> None

let sound expectation outcome =
  match (expectation, outcome) with Reject _, Accepted -> false | _ -> true

let replace_all text ~pattern ~by =
  if pattern = "" then text
  else
    let buffer = Buffer.create (String.length text) in
    let length = String.length pattern in
    let rec copy position =
      if position >= String.length text then ()
      else if
        position + length <= String.length text
        && String.sub text position length = pattern
      then (
        Buffer.add_string buffer by;
        copy (position + length))
      else (
        Buffer.add_char buffer text.[position];
        copy (position + 1))
    in
    copy 0;
    Buffer.contents buffer

let identifier = function
  | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' -> true
  | _ -> false

(* [_123] becomes [_] unless it continues an identifier. *)
let forget_metas text =
  let buffer = Buffer.create (String.length text) in
  let length = String.length text in
  let digit position =
    position < length
    && match text.[position] with '0' .. '9' -> true | _ -> false
  in
  let rec copy position =
    if position < length then
      if
        text.[position] = '_'
        && digit (position + 1)
        && (position = 0 || not (identifier text.[position - 1]))
      then (
        Buffer.add_char buffer '_';
        let rec skip position =
          if digit position then skip (position + 1) else position
        in
        copy (skip (position + 1)))
      else (
        Buffer.add_char buffer text.[position];
        copy (position + 1))
  in
  copy 0;
  Buffer.contents buffer

(* Cut at [limit] bytes, backing off over UTF-8 continuation bytes. *)
let clip limit text =
  if String.length text <= limit then text
  else
    let rec boundary position =
      if position > 0 && Char.code text.[position] land 0xc0 = 0x80 then
        boundary (position - 1)
      else position
    in
    String.sub text 0 (boundary limit)

let first_line ~prefix diagnostics =
  String.split_on_char '\n' diagnostics
  |> List.find_opt (fun line -> not (blank line))
  |> Option.value ~default:""
  |> replace_all ~pattern:prefix ~by:""
  |> String.map (function '\t' | '\r' -> ' ' | byte -> byte)
  |> forget_metas |> String.trim |> clip 200

type record = {
  case_name : string;
  expected : [ `Accept | `Reject ];
  outcome : outcome;
  diagnostic : string;
}

let outcome_names =
  [
    (Accepted, "accepted");
    (Rejected, "rejected");
    (Unsupported, "unsupported");
    (Exhausted, "exhausted");
  ]

let render record =
  let expected =
    match record.expected with `Accept -> "accept" | `Reject -> "reject"
  in
  let fields =
    [ record.case_name; expected; List.assoc record.outcome outcome_names ]
    @ if record.diagnostic = "" then [] else [ record.diagnostic ]
  in
  String.concat "\t" fields ^ "\n"

let parse_record line =
  let invalid () = Error ("invalid feature outcome record: " ^ line) in
  let outcome name =
    List.find_map
      (fun (outcome, label) -> if label = name then Some outcome else None)
      outcome_names
  in
  let expected = function
    | "accept" -> Some `Accept
    | "reject" -> Some `Reject
    | _ -> None
  in
  match String.split_on_char '\t' line with
  | case_name :: expectation :: result :: rest -> (
      match (expected expectation, outcome result, rest) with
      | Some expected, Some outcome, ([] | [ _ ])
        when numbered "ex" case_name <> None ->
          let diagnostic = match rest with [ text ] -> text | _ -> "" in
          if outcome = Accepted <> (diagnostic = "") then invalid ()
          else Ok { case_name; expected; outcome; diagnostic }
      | _ -> invalid ())
  | _ -> invalid ()

let parse_records text =
  String.split_on_char '\n' text
  |> List.filter (fun line -> line <> "")
  |> List.fold_left
       (fun records line ->
         let* records = records in
         let* record = parse_record line in
         Ok (record :: records))
       (Ok [])
  |> Result.map List.rev

type known = { known_path : string; reason : string }

let parse_known text =
  let entry line =
    match String.index_opt line ':' with
    | Some colon ->
        let known_path = String.trim (String.sub line 0 colon) in
        let reason =
          String.trim
            (String.sub line (colon + 1) (String.length line - colon - 1))
        in
        if reason = "" then
          Error ("a known wrong acceptance needs a reason: " ^ line)
        else
          Result.map (fun _ -> { known_path; reason }) (parse_path known_path)
    | None -> Error ("expected <path>: <reason>: " ^ line)
  in
  String.split_on_char '\n' text
  |> List.filter (fun line ->
         not (blank line || String.starts_with ~prefix:"#" line))
  |> List.fold_left
       (fun entries line ->
         let* entries = entries in
         let* known = entry line in
         if
           List.exists
             (fun other -> other.known_path = known.known_path)
             entries
         then Error ("listed twice: " ^ known.known_path)
         else Ok (known :: entries))
       (Ok [])
  |> Result.map List.rev

let check_known known cases =
  List.fold_left
    (fun checked entry ->
      let* () = checked in
      match List.find_opt (fun case -> case.path = entry.known_path) cases with
      | None ->
          Error ("a known wrong acceptance names no case: " ^ entry.known_path)
      | Some { expectation = Accept; _ } ->
          Error
            ("a known wrong acceptance must expect reject: " ^ entry.known_path)
      | Some _ -> Ok ())
    (Ok ()) known

let parity chapter known records =
  let listed record =
    List.find_opt
      (fun entry ->
        entry.known_path = directory chapter ^ "/" ^ record.case_name ^ ".agda")
      known
  in
  let problems =
    List.filter_map
      (fun record ->
        let path =
          root ^ "/" ^ directory chapter ^ "/" ^ record.case_name ^ ".agda"
        in
        match (record.expected, record.outcome, listed record) with
        | `Reject, Accepted, None ->
            Some
              (Printf.sprintf
                 "%s: agx accepted a module that pinned Agda rejects \
                  (soundness or parity bug)"
                 path)
        | `Reject, Accepted, Some _ -> None
        | _, _, Some _ ->
            Some
              (Printf.sprintf
                 "%s: no longer wrongly accepted; remove it from the known \
                  wrong acceptances"
                 path)
        | _, _, None -> None)
      records
  in
  let stale =
    List.filter_map
      (fun entry ->
        if
          String.starts_with ~prefix:(directory chapter ^ "/") entry.known_path
          && not
               (List.exists
                  (fun record ->
                    entry.known_path
                    = directory chapter ^ "/" ^ record.case_name ^ ".agda")
                  records)
        then
          Some
            (entry.known_path
           ^ ": listed as a known wrong acceptance, but has no outcome")
        else None)
      known
  in
  problems @ stale

type totals = {
  cases : int;
  agda_accept : int;
  agda_reject : int;
  accepted : int;
  correctly_rejected : int;
  unsupported : int;
  exhausted : int;
  known_wrong : int;
  wrong : int;
  unrecorded : int;
}

let zero =
  {
    cases = 0;
    agda_accept = 0;
    agda_reject = 0;
    accepted = 0;
    correctly_rejected = 0;
    unsupported = 0;
    exhausted = 0;
    known_wrong = 0;
    wrong = 0;
    unrecorded = 0;
  }

let add left right =
  {
    cases = left.cases + right.cases;
    agda_accept = left.agda_accept + right.agda_accept;
    agda_reject = left.agda_reject + right.agda_reject;
    accepted = left.accepted + right.accepted;
    correctly_rejected = left.correctly_rejected + right.correctly_rejected;
    unsupported = left.unsupported + right.unsupported;
    exhausted = left.exhausted + right.exhausted;
    known_wrong = left.known_wrong + right.known_wrong;
    wrong = left.wrong + right.wrong;
    unrecorded = left.unrecorded + right.unrecorded;
  }

(* Agda's columns count the cases on disk. agx's columns count the snapshot's
   records of those cases; a case without a record is unrecorded. A listed
   wrong acceptance is never a pass. *)
let chapter_totals ~known cases records =
  List.fold_left
    (fun totals case ->
      let expected =
        match case.expectation with
        | Accept -> { zero with agda_accept = 1 }
        | Reject _ -> { zero with agda_reject = 1 }
      in
      let recorded =
        match
          List.find_opt (fun record -> record.case_name = case.name) records
        with
        | None -> { zero with unrecorded = 1 }
        | Some record -> (
            match (case.expectation, record.outcome) with
            | Accept, Accepted -> { zero with accepted = 1 }
            | Reject _, Rejected -> { zero with correctly_rejected = 1 }
            | _, Unsupported -> { zero with unsupported = 1 }
            | _, Exhausted -> { zero with exhausted = 1 }
            | Reject _, Accepted
              when List.exists (fun entry -> entry.known_path = case.path) known
              ->
                { zero with known_wrong = 1 }
            | Accept, Rejected | Reject _, Accepted -> { zero with wrong = 1 })
      in
      add totals (add { zero with cases = 1 } (add expected recorded)))
    zero cases

let update_readme ~known chapters readme =
  let totals =
    List.fold_left
      (fun acc (_, cases, records) ->
        add acc (chapter_totals ~known cases records))
      zero chapters
  in
  let matched = totals.accepted + totals.correctly_rejected in
  let percentage =
    100. *. float_of_int matched /. float_of_int (max 1 totals.cases)
  in
  let summary =
    Printf.sprintf
      "The [feature suite](.x/fixtures/owned/features/README.md) agrees with \
       Agda 2.8.0\n\
       on **%d / %d cases (%.2f%%)** across %d chapters.\n\
       Ag2O accepts %d of %d positive cases and rejects %d of %d negative cases.\n\
       There are %d unsupported cases, %d exhausted, %d other mismatches,\n\
       %d known wrong acceptances and %d unrecorded cases."
      matched totals.cases percentage (List.length chapters) totals.accepted
      totals.agda_accept totals.correctly_rejected totals.agda_reject
      totals.unsupported totals.exhausted totals.wrong totals.known_wrong
      totals.unrecorded
  in
  let start = "<!-- feature-matrix:start -->" in
  let stop = "<!-- feature-matrix:end -->" in
  let rec replace before inside done_ = function
    | [] when done_ -> Ok (String.concat "\n" (List.rev before))
    | [] -> Error "missing feature-matrix markers"
    | line :: rest when line = start ->
        if inside || done_ then Error "duplicate feature-matrix start"
        else replace (summary :: start :: before) true false rest
    | line :: rest when line = stop ->
        if not inside then Error "unexpected feature-matrix end"
        else replace (stop :: before) false true rest
    | line :: rest ->
        replace (if inside then before else line :: before) inside done_ rest
  in
  replace [] false false (String.split_on_char '\n' readme)

let row name totals =
  let cell count = if count = 0 then "" else string_of_int count in
  Printf.sprintf "| %s | %d | %s | %s | %s | %s | %s | %s | %s | %s | %s |\n"
    name totals.cases (cell totals.agda_accept) (cell totals.agda_reject)
    (cell totals.accepted)
    (cell totals.correctly_rejected)
    (cell totals.unsupported) (cell totals.exhausted) (cell totals.known_wrong)
    (cell totals.wrong) (cell totals.unrecorded)

let matrix ~known chapters =
  let buffer = Buffer.create 8192 in
  Buffer.add_string buffer
    "| Chapter | Cases | Agda accepts | Agda rejects | Ag2O accepted | Ag2O \
     rejected correctly | Ag2O unsupported | Ag2O exhausted | Ag2O wrongly \
     accepted (known) | Ag2O wrong | not recorded |\n\
     | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | \
     ---: |\n";
  let totals =
    List.fold_left
      (fun totals (chapter, cases, records) ->
        let chapter_totals = chapter_totals ~known cases records in
        Buffer.add_string buffer
          (row
             (if cases = [] then
                Printf.sprintf "`%s` — %s" (directory chapter) chapter.title
              else
                Printf.sprintf "[`%s`](%s/README.md) — %s" (directory chapter)
                  (directory chapter) chapter.title)
             chapter_totals);
        add totals chapter_totals)
      zero chapters
  in
  Buffer.add_string buffer (row "**Total**" totals);
  Buffer.add_string buffer
    "\n\
     ## Wrongly accepted (known)\n\n\
     Ag2O accepts these modules although pinned Agda rejects them. Each is a \
     soundness or parity bug with a fix in progress, and none counts as a \
     pass.\n\n";
  if known = [] then Buffer.add_string buffer "None.\n"
  else
    List.iter
      (fun entry ->
        Printf.bprintf buffer "- `%s/%s`: %s\n" root entry.known_path
          entry.reason)
      known;
  Buffer.contents buffer

(* Inline code that may itself contain backticks. *)
let code text =
  if String.contains text '`' then "`` " ^ text ^ " ``" else "`" ^ text ^ "`"

let status ~known case record =
  let diagnostic record =
    (* Positions are relative to the case's own file. *)
    let prefix = case.path ^ ":" in
    let text = record.diagnostic in
    code
      (if String.starts_with ~prefix text then
         String.sub text (String.length prefix)
           (String.length text - String.length prefix)
       else text)
  in
  let agda =
    match case.expectation with
    | Accept -> "Agda accepts"
    | Reject error -> "Agda rejects with " ^ code error
  in
  let agx =
    match record with
    | None -> "agx is not recorded"
    | Some record -> (
        match (case.expectation, record.outcome) with
        | Accept, Accepted -> "agx accepts"
        | Reject _, Rejected -> "agx rejects: " ^ diagnostic record
        | _, Unsupported -> "agx refuses as unsupported: " ^ diagnostic record
        | _, Exhausted -> "agx exhausts a resource bound: " ^ diagnostic record
        | Accept, Rejected -> "**agx wrongly rejects**: " ^ diagnostic record
        | Reject _, Accepted -> (
            match
              List.find_opt (fun entry -> entry.known_path = case.path) known
            with
            | Some entry -> "**agx wrongly accepts (known)**: " ^ entry.reason
            | None -> "**agx wrongly accepts**"))
  in
  agda ^ "; " ^ agx ^ "."

let chapter_readme ~known (chapter : chapter) cases records =
  let buffer = Buffer.create 4096 in
  let page = String.map (function '_' -> '-' | byte -> byte) chapter.name in
  Printf.bprintf buffer
    "# %s — %s\n\n\
     Owned cases for the Agda user manual page\n\
     [%s](https://agda.readthedocs.io/en/v2.8.0/language/%s.html). This file\n\
     is generated by `./x feature-matrix` from the case headers and comments,\n\
     the outcome snapshot `.x/fixtures/.snap/feature_%s.snap`, and the known\n\
     wrong acceptances. Do not edit it by hand.\n\n"
    (directory chapter) chapter.title chapter.title page (directory chapter);
  List.iteri
    (fun index case ->
      let record =
        List.find_opt (fun record -> record.case_name = case.name) records
      in
      let sentence text =
        match text.[String.length text - 1] with
        | '.' | '!' | '?' -> text ^ " "
        | _ -> text ^ ". "
      in
      Printf.bprintf buffer "%d. [`%s`](%s.agda) — *%s*. %s%s\n" (index + 1)
        case.name case.name case.topic
        (if case.description = "" then "" else sentence case.description)
        (status ~known case record))
    cases;
  Buffer.contents buffer
