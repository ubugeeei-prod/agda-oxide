include Corpus_outcome
include Corpus_checkout
include Corpus_collect

(* Compare one fixture even when the other fixtures selected in each run
   differ. Retain only the verdicts, not the captured diagnostic streams. *)
module Comparison = struct
  module Files = Map.Make (String)
  module Checkouts = Map.Make (String)
  module Fixtures = Map.Make (String)

  module Transitions = Map.Make (struct
    type t = outcome * outcome

    let compare = compare
  end)

  type snapshot = {
    settings : (string * Json.t) list;
    checkouts : string Checkouts.t;
    summary : Json.t;
    files : outcome Files.t;
  }

  let read_json ?expected directory name =
    let path = Filename.concat directory name in
    In_channel.with_open_bin path (fun channel ->
        let bound = 16 * 1024 * 1024 in
        let size = In_channel.length channel in
        if size > Int64.of_int bound then failwith ("oversized report: " ^ path);
        match In_channel.really_input_string channel (Int64.to_int size) with
        | None -> failwith ("truncated report: " ^ path)
        | Some text ->
            (* Hash the same bounded bytes that are parsed. A separate file
               read could see a different snapshot during a replacement. *)
            (match expected with
            | None -> ()
            | Some (Json.String sha) when digest ~input:text "-" = sha -> ()
            | Some _ -> failwith ("outcome digest mismatch: " ^ path));
            Json.parse ~max_bytes:bound text)

  exception Invalid of string

  let invalid detail = raise (Invalid detail)

  let field object_ key =
    match Json.member object_ key with
    | Some value -> value
    | None -> invalid ("missing " ^ key)

  let string object_ key =
    match field object_ key with
    | Json.String text -> text
    | _ -> invalid ("invalid " ^ key)

  let array = function
    | Json.Array values -> values
    | _ -> invalid "expected a JSON array"

  (* A focused comparison only needs one row file, but all package counts
     in results.json must still account for the reported run. *)
  let select report fixture =
    let add left right =
      if right > max_int - left then invalid "corpus count overflow";
      left + right
    in
    let collect (fixtures, total, accepted, incomplete) entry =
      let name = string entry "name" in
      if name = "" then invalid "empty fixture name";
      if Fixtures.mem name fixtures then
        invalid ("duplicate fixture " ^ name ^ " in fixtures");
      let count key =
        match Json.integer (field entry key) with
        | Some n when n >= 0 -> n
        | _ -> invalid ("invalid count for " ^ name ^ ": " ^ key)
      in
      let files =
        List.fold_left
          (fun sum outcome -> add sum (count (label outcome)))
          0 outcomes
      in
      if files <> count "total" then
        invalid ("inconsistent fixture total for " ^ name);
      if files = 0 then invalid ("empty fixture " ^ name);
      let passed = count "accepted" in
      (* Older snapshots omit the warned subset. For packages without a
         local row file we can still check that the subset fits. *)
      let warnings = "accepted_with_warnings" in
      if Option.is_some (Json.member entry warnings) && count warnings > passed
      then invalid ("inconsistent count for " ^ warnings ^ " in " ^ name);
      let unfinished = files - passed - count "rejected" in
      ( Fixtures.add name entry fixtures,
        add total files,
        add accepted passed,
        add incomplete unfinished )
    in
    let fixtures, total, accepted, incomplete =
      List.fold_left collect (Fixtures.empty, 0, 0, 0)
        (array (field report "fixtures"))
    in
    let summary = field report "summary" in
    let verify key expected =
      if Json.integer (field summary key) <> Some expected then
        invalid ("inconsistent summary count for " ^ key)
    in
    verify "total" total;
    verify "accepted" accepted;
    verify "incomplete" incomplete;
    match Fixtures.find_opt fixture fixtures with
    | Some entry -> entry
    | None -> invalid ("missing fixture " ^ fixture ^ " in fixtures")

  let checkout_pins report =
    let add pins entry =
      let name = string entry "name" and revision = string entry "revision" in
      if name = "" || not (Manifest.object_id revision) then
        invalid ("invalid checkout pin for " ^ name);
      if Checkouts.mem name pins then invalid ("duplicate checkout " ^ name);
      Checkouts.add name revision pins
    in
    List.fold_left add Checkouts.empty (array (field report "input_checkouts"))

  let extensions selected =
    match Manifest.coverage_extensions selected with
    | Some extensions -> extensions
    | None -> invalid "invalid coverage_extensions"

  let read_files directory fixture selected =
    let filename = fixture ^ ".json" in
    if string selected "outcomes" <> filename then
      invalid "unexpected outcomes filename";
    let counts = Counts.create () in
    let suffixes = extensions selected in
    let add files row =
      let file = string row "file" in
      if not (Manifest.relative_path file && source_file suffixes file) then
        invalid ("invalid source path " ^ file);
      if Files.mem file files then invalid ("duplicate source " ^ file);
      let name = string row "outcome" in
      let outcome =
        match List.find_opt (fun outcome -> label outcome = name) outcomes with
        | None -> invalid ("unknown outcome " ^ name)
        | Some outcome -> outcome
      in
      if field row "accepted" <> Json.bool (outcome = Accepted) then
        invalid ("inconsistent acceptance for " ^ file);
      Counts.add counts (outcome, row);
      Files.add file outcome files
    in
    let expected = Json.member selected "outcomes_sha256" in
    let rows = read_json ?expected directory filename in
    let files = List.fold_left add Files.empty (array rows) in
    let total = Files.cardinal files in
    if total = 0 then invalid "empty fixture";
    let verify key count =
      if Json.integer (field selected key) <> Some count then
        invalid ("inconsistent count for " ^ key)
    in
    verify "total" total;
    List.iter
      (fun outcome -> verify (label outcome) (Counts.get counts outcome))
      outcomes;
    if Option.is_some (Json.member selected "accepted_with_warnings") then
      verify "accepted_with_warnings" counts.with_warnings;
    (files, counts, total)

  let snapshot ~fixture directory =
    let report = read_json directory "results.json" in
    if field report "schema" <> Json.int 1 then
      invalid "unsupported corpus schema";
    let selected = select report fixture in
    let checkouts = checkout_pins report in
    (match Checkouts.find_opt fixture checkouts with
    | None -> invalid ("missing fixture " ^ fixture ^ " in input_checkouts")
    | Some revision when string selected "revision" <> revision ->
        invalid ("inconsistent checkout revision for " ^ fixture)
    | Some _ -> ());
    let files, counts, total = read_files directory fixture selected in
    let checked object_ key valid =
      let value = field object_ key in
      if not (valid value) then invalid ("invalid " ^ key);
      (key, value)
    in
    let positive value =
      match Json.integer value with Some count -> count > 0 | None -> false
    in
    let text = function Json.String s -> s <> "" | _ -> false in
    let strings = function
      | Json.Array (_ :: _ as values) -> List.for_all text values
      | _ -> false
    in
    let revision = function
      | Json.String sha -> Manifest.object_id sha
      | _ -> false
    in
    let digest = function
      | Json.String sha -> String.length sha = 64 && Manifest.object_id sha
      | _ -> false
    in
    let metadata = checked report in
    let input = checked selected in
    let settings =
      [
        metadata "manifest_sha256" digest;
        metadata "profile" text;
        metadata "timeout_ms" positive;
        metadata "max_output_bytes_per_stream" positive;
        input "revision" revision;
        input "roots" strings;
        ( "coverage_extensions",
          Json.array (List.map Json.string (extensions selected)) );
        input "arguments" strings;
      ]
    in
    let summary =
      Json.object_
        [
          metadata "compiler_revision" revision;
          metadata "working_tree" (function Json.Bool _ -> true | _ -> false);
          metadata "executable_sha256" digest;
          metadata "host" text;
          metadata "jobs" positive;
          ("total", Json.int total);
          ("accepted", Json.int (Counts.get counts Accepted));
          ("rejected", Json.int (Counts.get counts Rejected));
          ("incomplete", Json.int (Counts.incomplete counts total));
        ]
    in
    { settings; checkouts; summary; files }

  let read ~fixture directory =
    try snapshot ~fixture directory
    with Invalid detail -> failwith (directory ^ ": " ^ detail)

  (* Both runs need the same inputs. A focused run may omit unrelated
     checkouts, but shared inputs, including libraries imported by another
     fixture, must agree on their pins. *)
  let require_same_inputs before after =
    List.iter
      (fun (key, value) ->
        if List.assoc key after.settings <> value then
          failwith ("different corpus inputs: " ^ key))
      before.settings;
    Checkouts.iter
      (fun name revision ->
        match Checkouts.find_opt name after.checkouts with
        | Some other when other <> revision ->
            failwith ("different corpus checkout: " ^ name)
        | _ -> ())
      before.checkouts

  let transition (previous, current) =
    [
      ("before", Json.string (label previous));
      ("after", Json.string (label current));
    ]

  (* The outcomes of each source before and after, in path order. *)
  let paired_outcomes before after =
    Files.merge
      (fun file left right ->
        match (left, right) with
        | Some previous, Some current -> Some (previous, current)
        | _ -> failwith ("different corpus sources: " ^ file))
      before.files after.files

  let transition_totals pairs =
    let count _ pair totals =
      Transitions.update pair
        (fun n -> Some (1 + Option.value ~default:0 n))
        totals
    in
    Files.fold count pairs Transitions.empty
    |> Transitions.bindings
    |> List.map (fun (pair, count) ->
           Json.object_ (transition pair @ [ ("count", Json.int count) ]))

  let changed_files pairs =
    Files.bindings pairs
    |> List.filter (fun (_, (previous, current)) -> previous <> current)
    |> List.map (fun (file, pair) ->
           Json.object_ (("file", Json.string file) :: transition pair))

  let compare_fixture ~fixture ~before ~after =
    if
      fixture = "results"
      || (not (Manifest.relative_path fixture))
      || Filename.basename fixture <> fixture
    then raise (Arg.Bad "expected a fixture name");
    let before = read ~fixture before in
    let after = read ~fixture after in
    require_same_inputs before after;
    let pairs = paired_outcomes before after in
    Json.object_
      [
        ("schema", Json.int 1);
        ("fixture", Json.string fixture);
        ("inputs", Json.object_ before.settings);
        ("before", before.summary);
        ("after", after.summary);
        ("transitions", Json.array (transition_totals pairs));
        ("changes", Json.array (changed_files pairs));
      ]
end

let main executable = function
  | [ "compare"; fixture; before; after ] ->
      Comparison.compare_fixture ~fixture ~before ~after
      |> Json.render |> print_endline
  | "compare" :: _ ->
      raise (Arg.Bad "Usage: x corpus compare FIXTURE BEFORE AFTER")
  | arguments -> collect_main executable arguments
