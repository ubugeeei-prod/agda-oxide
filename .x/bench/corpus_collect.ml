module CorpusCheckout = Corpus_checkout
module CorpusOutcome = Corpus_outcome

let timeout, command, git, digest, checkout, prepare =
  CorpusCheckout.(timeout, command, git, digest, checkout, prepare)

let label, outcomes, classify, row =
  CorpusOutcome.(label, outcomes, classify, row)

module Counts = CorpusOutcome.Counts

(* Bytes captured from each output stream of a check. *)
let max_output = 65536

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
      (CorpusOutcome.Output_limit, row file Output_limit None "" message)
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
