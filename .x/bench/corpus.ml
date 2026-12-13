type outcome =
  | Accepted
  | Rejected
  | Resource
  | Io
  | Internal
  | Timeout
  | Output_limit
  | Process_failure

let outcomes =
  [
    Accepted;
    Rejected;
    Resource;
    Io;
    Internal;
    Timeout;
    Output_limit;
    Process_failure;
  ]

let label = function
  | Accepted -> "accepted"
  | Rejected -> "rejected"
  | Resource -> "resource"
  | Io -> "io"
  | Internal -> "internal"
  | Timeout -> "timeout"
  | Output_limit -> "output_limit"
  | Process_failure -> "process_failure"

let timeout = 30.
let max_output = 65536

let below directory path =
  path = directory || String.starts_with ~prefix:(directory ^ "/") path

let command ?input arguments =
  let result =
    Exec.run ?input ~timeout ~max_output:(4 * 1024 * 1024) arguments
  in
  if result.status <> Exec.Exited 0 then
    failwith
      (String.concat " " arguments ^ " failed: " ^ String.trim result.stderr);
  result.stdout

let git arguments = command ("git" :: arguments)

let nul_fields output =
  match List.rev (String.split_on_char '\000' output) with
  | "" :: fields when List.for_all (( <> ) "") fields -> List.rev fields
  | _ -> failwith "malformed NUL-delimited Git output"

let source_file extensions file =
  List.exists (Filename.check_suffix file) extensions

let tracked_sources (fixture : Manifest.fixture) output =
  let filename entry =
    match String.index_opt entry '\t' with
    | None -> failwith "malformed Git index entry"
    | Some delimiter -> (
        let file =
          String.sub entry (delimiter + 1) (String.length entry - delimiter - 1)
        in
        if not (source_file fixture.coverage_extensions file) then None
        else
          match String.split_on_char ' ' (String.sub entry 0 delimiter) with
          | [ ("100644" | "100755"); hash; "0" ]
            when Manifest.object_id hash
                 && Manifest.relative_path file
                 && Utf8.valid file
                 && (not (String.contains file '\127'))
                 && List.exists
                      (fun root -> root = "." || below root file)
                      fixture.coverage_roots ->
              let path = Filename.concat fixture.path file in
              if String.length path > 4096 then
                failwith ("source path too long: " ^ path);
              Some path
          | _ -> failwith ("invalid tracked source entry: " ^ file))
  in
  nul_fields output |> List.filter_map filename |> List.sort_uniq String.compare

(* Ignored files do not appear in a clean Git status. The checker can still
   import ignored sources or pick up library flags and include directories. *)
let check_ignored_inputs ~libraries query name =
  (* A selected source can import files outside the selected suffixes. *)
  let sources =
    List.map (fun extension -> "*" ^ extension) Manifest.source_extensions
  in
  let patterns = if libraries then "*.agda-lib" :: sources else sources in
  if
    query
      ([ "ls-files"; "--others"; "--ignored"; "--exclude-standard"; "--" ]
      @ patterns)
    <> ""
  then failwith ("fixture has ignored Agda inputs: " ^ name)

let checkout ~libraries (fixture : Manifest.fixture) =
  let query arguments = git ([ "-C"; fixture.path ] @ arguments) in
  let top = String.trim (query [ "rev-parse"; "--show-toplevel" ]) in
  if Unix.realpath fixture.path <> top then
    failwith ("fixture checkout missing: " ^ fixture.path ^ "; run ./x setup");
  if String.trim (query [ "rev-parse"; "HEAD" ]) <> fixture.revision then
    failwith ("fixture revision mismatch: " ^ fixture.name);
  let index = git [ "ls-files"; "--stage"; "-z"; "--"; fixture.path ] in
  let expected =
    "160000 " ^ fixture.revision ^ " 0\t" ^ fixture.path ^ "\000"
  in
  if index <> expected then
    failwith ("fixture gitlink mismatch: " ^ fixture.name);
  if query [ "status"; "--porcelain=v1"; "-z"; "--untracked-files=all" ] <> ""
  then failwith ("fixture has changes: " ^ fixture.name);
  check_ignored_inputs ~libraries query fixture.name

(* Each file is checked with the options of the library file that owns it, as
   Agda checks it, unless [libraries] is off. *)
let prepare ~libraries (fixtures : Manifest.fixture list)
    (selected : Manifest.fixture list) =
  let dependencies =
    List.concat_map
      (fun (fixture : Manifest.fixture) -> fixture.coverage_includes)
      selected
    |> List.map (fun path ->
           if not (Sys.file_exists path && Sys.is_directory path) then
             failwith ("missing corpus include directory: " ^ path);
           match
             List.find_opt
               (fun (fixture : Manifest.fixture) -> below fixture.path path)
               fixtures
           with
           | Some fixture -> fixture
           | None -> failwith ("include is outside the pinned corpus: " ^ path))
  in
  let checkouts =
    List.sort_uniq
      (fun (left : Manifest.fixture) (right : Manifest.fixture) ->
        String.compare left.path right.path)
      (selected @ dependencies)
  in
  List.iter (checkout ~libraries) checkouts;
  let plans =
    List.map
      (fun fixture ->
        let files =
          git
            ([
               "--literal-pathspecs";
               "-C";
               fixture.path;
               "ls-files";
               "--stage";
               "-z";
               "--";
             ]
            @ fixture.coverage_roots)
          |> tracked_sources fixture
        in
        if files = [] then failwith ("no tracked Agda files: " ^ fixture.name);
        let arguments =
          [ "check"; "--diagnostics"; "compact" ]
          @ (if libraries then [] else [ "--no-libraries" ])
          @ List.concat_map
              (fun path -> [ "--include"; path ])
              fixture.coverage_includes
        in
        (fixture, files, arguments))
      selected
  in
  (checkouts, plans)

let decimal ~minimum text =
  match int_of_string_opt text with
  | Some n when n >= minimum -> Int.to_string n = text
  | _ -> false

(* The warnings that an accepted check printed: one compact diagnostic per
   line, each at a position in the checked file. Any other text on standard
   error is not a warning. *)
let warnings file stderr =
  let warning line =
    String.starts_with ~prefix:(file ^ ":") line
    &&
    let rest =
      String.sub line (String.length file)
        (String.length line - String.length file)
    in
    match String.split_on_char ':' rest with
    | "" :: line :: column :: _ ->
        decimal ~minimum:1 line && decimal ~minimum:1 column
        && String.starts_with
             ~prefix:(":" ^ line ^ ":" ^ column ^ ": warning: ")
             rest
    | _ -> false
  in
  match List.rev (String.split_on_char '\n' stderr) with
  | "" :: lines when List.for_all warning lines -> Some (List.rev lines)
  | _ -> None

(* A single invocation checks one file. Require the complete line emitted by
   Cli.check_summary before counting a zero exit as a completed check. *)
let checked_summary file stdout =
  let prefix = "checked " ^ file ^ " (" and suffix = " definitions)\n" in
  let start = String.length prefix in
  let length = String.length stdout - start - String.length suffix in
  length > 0
  && String.starts_with ~prefix stdout
  && String.ends_with ~suffix stdout
  && decimal ~minimum:0 (String.sub stdout start length)

let classify file (result : Exec.result) =
  match result.status with
  | Exited 0 ->
      if
        warnings file result.stderr <> None
        && checked_summary file result.stdout
      then Accepted
      else Process_failure
  | Exited 1 -> Rejected
  | Exited 3 -> Resource
  | Exited 4 -> Io
  | Exited 70 -> Internal
  | Timed_out -> Timeout
  | Exited _ | Signaled _ -> Process_failure

let digest ?input path =
  let output = command ?input [ "sha256sum"; "--"; path ] in
  if String.length output < 64 then failwith ("invalid digest: " ^ path);
  let sha = String.sub output 0 64 in
  if not (Manifest.object_id sha) then failwith ("invalid digest: " ^ path);
  sha

let capture name text =
  if Utf8.valid text then [ (name, Json.string text) ]
  else
    let digits = "0123456789abcdef" in
    let hex =
      String.init
        (2 * String.length text)
        (fun index ->
          let byte = Char.code text.[index / 2] in
          digits.[if index mod 2 = 0 then byte lsr 4 else byte land 15])
    in
    [ (name, Json.null); (name ^ "_hex", Json.string hex) ]

(* A row records whether the file was accepted and, separately, the warnings
   that an accepted check printed, so that they can be compared with Agda's. *)
let row file outcome status stdout stderr =
  let code, signal =
    match status with
    | Some (Exec.Exited code) -> (Json.int code, Json.null)
    | Some (Exec.Signaled signal) -> (Json.null, Json.int signal)
    | Some Exec.Timed_out | None -> (Json.null, Json.null)
  in
  let accepted = outcome = Accepted in
  let warnings =
    if accepted then Option.value (warnings file stderr) ~default:[] else []
  in
  Json.object_
    ([
       ("file", Json.string file);
       ("outcome", Json.string (label outcome));
       ("accepted", Json.bool accepted);
       ("warnings", Json.array (List.map Json.string warnings));
       ("code", code);
       ("signal", signal);
     ]
    @ capture "stdout" stdout @ capture "stderr" stderr)

let collect executable arguments file =
  match
    Exec.run ~timeout ~max_output ((executable :: arguments) @ [ file ])
  with
  | result ->
      let outcome = classify file result in
      ( outcome,
        row file outcome (Some result.status) result.stdout result.stderr )
  | exception Failure message
    when String.equal message "Exec.run: capture limit exceeded" ->
      (Output_limit, row file Output_limit None "" message)
  | exception ((Unix.Unix_error _ | Sys_error _) as error) ->
      ( Process_failure,
        row file Process_failure None "" (Printexc.to_string error) )

(* Systhreads release the runtime while waiting for child processes. Join
   the whole batch before emitting in file order or starting another batch. *)
let batch collect items =
  let tasks = ref [] in
  Fun.protect
    ~finally:(fun () ->
      List.iter (fun (thread, _) -> Thread.join thread) !tasks)
    (fun () ->
      List.iter
        (fun item ->
          let result = ref None in
          let thread =
            Thread.create
              (fun () ->
                result :=
                  Some (try Ok (collect item) with error -> Error error))
              ()
          in
          tasks := (thread, result) :: !tasks)
        items);
  List.rev_map
    (fun (_, result) ->
      match Option.get !result with
      | Ok collected -> collected
      | Error error -> raise error)
    !tasks

(* Collect every file, at most [jobs] at a time, and [emit] the results in
   file order. *)
let collect_in_batches ~jobs collect emit files =
  let rec take n chosen rest =
    match rest with
    | item :: items when n > 0 -> take (n - 1) (item :: chosen) items
    | _ -> (List.rev chosen, rest)
  in
  let rec loop = function
    | [] -> ()
    | rest ->
        let items, remaining = take jobs [] rest in
        (match items with
        | [ item ] -> emit (collect item)
        | _ -> List.iter emit (batch collect items));
        loop remaining
  in
  loop files

(* A fixture's entry in [results.json] and its counts. *)
type collected = {
  summary : Json.t;
  total : int;
  accepted : int;
  incomplete : int;
}

(* Accepted files that printed warnings. *)
let warned (outcome, json) =
  outcome = Accepted
  &&
  match Json.member json "warnings" with
  | Some (Json.Array (_ :: _)) -> true
  | _ -> false

(* Both collection and snapshot comparison account for every process exit.
   A resource limit or failed execution never counts as a source rejection. *)
module Counts = struct
  type t = { outcomes : (outcome, int) Hashtbl.t; mutable with_warnings : int }

  let create () =
    { outcomes = Hashtbl.create (List.length outcomes); with_warnings = 0 }

  let get counts outcome =
    Option.value ~default:0 (Hashtbl.find_opt counts.outcomes outcome)

  let add counts ((outcome, _) as row) =
    Hashtbl.replace counts.outcomes outcome (get counts outcome + 1);
    if warned row then counts.with_warnings <- counts.with_warnings + 1

  let incomplete counts total =
    total - get counts Accepted - get counts Rejected
end

let collect_fixture ~jobs executable directory
    ((fixture : Manifest.fixture), files, arguments) =
  let output = fixture.name ^ ".json" in
  let path = Filename.concat directory output in
  let counts = Counts.create () in
  let count = Counts.get counts in
  Out_channel.with_open_bin path (fun channel ->
      output_string channel "[\n";
      let first = ref true in
      let emit ((_, json) as row) =
        Counts.add counts row;
        if !first then first := false else output_string channel ",\n";
        output_string channel "  ";
        output_string channel (Json.render json)
      in
      collect_in_batches ~jobs (collect executable arguments) emit files;
      output_string channel "\n]\n");
  let total = List.length files in
  let accepted = count Accepted and rejected = count Rejected in
  let incomplete = Counts.incomplete counts total in
  Printf.printf "%s: %d/%d accepted, %d rejected, %d incomplete\n%!"
    fixture.name accepted total rejected incomplete;
  let extensions =
    match fixture.coverage_extensions with
    | [ ".agda" ] -> []
    | suffixes ->
        [ ("coverage_extensions", Json.array (List.map Json.string suffixes)) ]
  in
  let summary =
    Json.object_
      ([
         ("name", Json.string fixture.name);
         ("release", Json.string fixture.release);
         ("revision", Json.string fixture.revision);
         ("roots", Json.array (List.map Json.string fixture.coverage_roots));
         ("arguments", Json.array (List.map Json.string arguments));
         ("total", Json.int total);
         ("outcomes", Json.string output);
         ("outcomes_sha256", Json.string (digest path));
         ("accepted_with_warnings", Json.int counts.with_warnings);
       ]
      @ extensions
      @ List.map
          (fun outcome -> (label outcome, Json.int (count outcome)))
          outcomes)
  in
  { summary; total; accepted; incomplete }

let default_output () =
  (try Unix.mkdir ".tools" 0o755
   with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  Filename.concat ".tools" (Printf.sprintf "corpus-%d" (Unix.getpid ()))

let date () =
  let tm = Unix.gmtime (Unix.gettimeofday ()) in
  Printf.sprintf "%04d-%02d-%02dT%02d:%02d:%02dZ" (tm.tm_year + 1900)
    (tm.tm_mon + 1) tm.tm_mday tm.tm_hour tm.tm_min tm.tm_sec

(* Every fixture, or the one named. *)
let select fixtures = function
  | [] -> fixtures
  | names ->
      let named name (fixture : Manifest.fixture) = fixture.name = name in
      List.iter
        (fun name ->
          if not (List.exists (named name) fixtures) then
            raise (Arg.Bad ("unknown fixture: " ^ name)))
        names;
      (* Preserve manifest order and count each source tree only once. *)
      List.filter
        (fun (fixture : Manifest.fixture) -> List.mem fixture.name names)
        fixtures

(* Replace [results.json] at once, so that a reader never sees part of it. *)
let write_results directory report =
  let temporary = Filename.concat directory "results.tmp" in
  Out_channel.with_open_bin temporary (fun channel ->
      output_string channel (Json.render report ^ "\n"));
  Unix.rename temporary (Filename.concat directory "results.json")

(* What a snapshot depends on besides the fixture checkouts. They are observed
   before the checks and must be unchanged after them. *)
type inputs = {
  manifest : string;
  compiler_revision : string;
  working_tree : bool;
  executable_sha256 : string;
  manifest_sha256 : string;
}

let compiler_revision () = String.trim (git [ "rev-parse"; "HEAD" ])

let observe_inputs ~manifest executable =
  let compiler_revision = compiler_revision () in
  let working_tree =
    git [ "status"; "--porcelain=v1"; "-z"; "--untracked-files=all" ] <> ""
  in
  let executable_sha256 = digest executable in
  {
    manifest;
    compiler_revision;
    working_tree;
    executable_sha256;
    manifest_sha256 = digest Manifest.path;
  }

let inputs_unchanged inputs executable =
  compiler_revision () = inputs.compiler_revision
  && Manifest.read () = inputs.manifest
  && digest Manifest.path = inputs.manifest_sha256
  && digest executable = inputs.executable_sha256

(* The files checked, accepted, and left incomplete across fixtures. *)
let totals results =
  List.fold_left
    (fun (total, accepted, incomplete) collected ->
      ( total + collected.total,
        accepted + collected.accepted,
        incomplete + collected.incomplete ))
    (0, 0, 0) results

let report ~jobs ~date ~host inputs (total, accepted, incomplete) results
    (checkouts : Manifest.fixture list) =
  let summary =
    Json.object_
      [
        ("date", Json.string date);
        ("total", Json.int total);
        ("accepted", Json.int accepted);
        ("incomplete", Json.int incomplete);
      ]
  in
  let checkout (fixture : Manifest.fixture) =
    Json.object_
      [
        ("name", Json.string fixture.name);
        ("revision", Json.string fixture.revision);
      ]
  in
  Json.object_
    [
      ("schema", Json.int 1);
      ("summary", summary);
      ("compiler_revision", Json.string inputs.compiler_revision);
      ("working_tree", Json.bool inputs.working_tree);
      ("executable_sha256", Json.string inputs.executable_sha256);
      ("manifest_sha256", Json.string inputs.manifest_sha256);
      ("profile", Json.string "dev");
      ("host", Json.string host);
      ("jobs", Json.int jobs);
      ("timeout_ms", Json.int (int_of_float (timeout *. 1000.)));
      ("max_output_bytes_per_stream", Json.int max_output);
      ("fixtures", Json.array (List.map (fun { summary; _ } -> summary) results));
      ("input_checkouts", Json.array (List.map checkout checkouts));
    ]

let run ?(libraries = true) ~jobs ~names ~output executable =
  if jobs < 1 || jobs > 32 then raise (Arg.Bad "--jobs must be in 1–32");
  let manifest = Manifest.read () in
  let fixtures =
    match Manifest.parse manifest with
    | Ok fixtures -> fixtures
    | Error message -> failwith message
  in
  let selected = select fixtures names in
  let checkouts, plans = prepare ~libraries fixtures selected in
  let inputs = observe_inputs ~manifest executable in
  let date = date () in
  let host = String.trim (command [ "uname"; "-smr" ]) in
  let directory =
    match output with Some path -> path | None -> default_output ()
  in
  Unix.mkdir directory 0o755;
  let results = List.map (collect_fixture ~jobs executable directory) plans in
  List.iter (checkout ~libraries) checkouts;
  if not (inputs_unchanged inputs executable) then
    failwith "snapshot inputs changed while checking";
  let ((total, accepted, incomplete) as totals) = totals results in
  write_results directory
    (report ~jobs ~date ~host inputs totals results checkouts);
  Printf.printf "corpus: %s (%d/%d accepted)\n%!" directory accepted total;
  if incomplete > 0 then
    failwith (Printf.sprintf "%d incomplete checks" incomplete)

let collect_main executable arguments =
  let jobs = ref 8 and names = ref [] and output = ref None in
  let libraries = ref true in
  let options =
    [
      ( "--fixture",
        Arg.String (fun name -> names := name :: !names),
        "NAME Select a fixture (repeatable, default all)" );
      ( "--jobs",
        Arg.Int (fun count -> jobs := count),
        "N Concurrent checks (1–32, default 8)" );
      ( "--output",
        Arg.String (fun path -> output := Some path),
        "DIR New directory for results" );
      ( "--no-libraries",
        Arg.Clear libraries,
        " Check without the options of the files' .agda-lib libraries" );
    ]
  in
  let argv = Array.of_list ("corpus" :: arguments) in
  Arg.parse_argv ~current:(ref 0) argv options
    (fun unknown -> raise (Arg.Bad ("unexpected argument: " ^ unknown)))
    "Usage: x corpus [--fixture NAME]... [--jobs N] [--output DIR] \
     [--no-libraries]\n\
    \       x corpus compare FIXTURE BEFORE AFTER";
  run ~libraries:!libraries ~jobs:!jobs ~names:(List.rev !names) ~output:!output
    executable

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

  let compare_fixture ~fixture ~before ~after =
    if
      fixture = "results"
      || (not (Manifest.relative_path fixture))
      || Filename.basename fixture <> fixture
    then raise (Arg.Bad "expected a fixture name");
    let before = read ~fixture before in
    let after = read ~fixture after in
    List.iter
      (fun (key, value) ->
        if List.assoc key after.settings <> value then
          failwith ("different corpus inputs: " ^ key))
      before.settings;
    (* A focused run may omit unrelated checkouts. Shared inputs, including
       libraries imported by another fixture, must agree on their pins. *)
    Checkouts.iter
      (fun name revision ->
        match Checkouts.find_opt name after.checkouts with
        | Some other when other <> revision ->
            failwith ("different corpus checkout: " ^ name)
        | _ -> ())
      before.checkouts;
    let transition (previous, current) =
      [
        ("before", Json.string (label previous));
        ("after", Json.string (label current));
      ]
    in
    let record file previous current (transitions, changes) =
      let pair = (previous, current) in
      let transitions =
        Transitions.update pair
          (fun n -> Some (1 + Option.value ~default:0 n))
          transitions
      in
      let changes =
        if previous = current then changes
        else
          Json.object_ (("file", Json.string file) :: transition pair)
          :: changes
      in
      (transitions, changes)
    in
    let paired =
      Files.merge
        (fun file left right ->
          match (left, right) with
          | Some previous, Some current -> Some (previous, current)
          | _ -> failwith ("different corpus sources: " ^ file))
        before.files after.files
    in
    let transitions, changes =
      Files.fold
        (fun file (previous, current) -> record file previous current)
        paired (Transitions.empty, [])
    in
    let totals =
      Transitions.bindings transitions
      |> List.map (fun (pair, count) ->
             Json.object_ (transition pair @ [ ("count", Json.int count) ]))
    in
    Json.object_
      [
        ("schema", Json.int 1);
        ("fixture", Json.string fixture);
        ("inputs", Json.object_ before.settings);
        ("before", before.summary);
        ("after", after.summary);
        ("transitions", Json.array totals);
        ("changes", Json.array (List.rev changes));
      ]
end

let main executable = function
  | [ "compare"; fixture; before; after ] ->
      Comparison.compare_fixture ~fixture ~before ~after
      |> Json.render |> print_endline
  | "compare" :: _ ->
      raise (Arg.Bad "Usage: x corpus compare FIXTURE BEFORE AFTER")
  | arguments -> collect_main executable arguments
