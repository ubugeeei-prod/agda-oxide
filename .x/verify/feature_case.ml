(* Keep a single public interface for the parsed cases and their outcomes. *)
include Feature_input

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
