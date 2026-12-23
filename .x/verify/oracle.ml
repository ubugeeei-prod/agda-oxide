(* Run the pinned Agda oracle against the selected suites. *)

module Feature = Feature_case
module Inputs = Verification_inputs

let fail, make_directory, read_file, run =
  Logged_command.(fail, make_directory, read_file, run)

let log_directory, excerpt_limit = Logged_command.(log_directory, excerpt_limit)
let sorted_entries, suffix = Inventory.(sorted_entries, suffix)

let fixtures_from_manifest, upstream_test_root =
  Inputs.(fixtures_from_manifest, upstream_test_root)

(* Upstream Agda accepts each entrypoint of a fixture. *)
let check_oracle_fixture agda ~version (fixture : Manifest.fixture) =
  if version <> fixture.oracle_version then
    fail ("oracle version mismatch for " ^ fixture.name);
  let includes =
    List.concat_map (fun path -> [ "-i"; path ]) fixture.includes
  in
  List.iter
    (fun entrypoint ->
      let target = Filename.concat fixture.path entrypoint in
      ignore
        (run
           ([ agda; "--no-libraries" ] @ fixture.flags @ includes @ [ target ]));
      Printf.printf "oracle: %s accepted (not an Ag2O compatibility result)\n%!"
        target)
    fixture.entrypoints

(* Every fixture names the same pinned Agda, and [agda] must be that release. *)
let pinned_agda agda =
  let version = String.trim (run [ agda; "--numeric-version" ]) in
  match
    List.sort_uniq String.compare
      (List.map
         (fun (fixture : Manifest.fixture) -> fixture.oracle_version)
         (fixtures_from_manifest ()))
  with
  | [ pinned ] when pinned = version -> version
  | [ pinned ] ->
      fail
        (Printf.sprintf "%s is Agda %s; the oracle needs pinned Agda %s" agda
           version pinned)
  | _ -> fail "the manifest must name exactly one oracle version"

let replace_all text ~pattern ~by =
  let length = String.length pattern in
  let buffer = Buffer.create (String.length text) in
  let rec copy position =
    if position < String.length text then
      if
        length > 0
        && position + length <= String.length text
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

type oracle_selection = Invocation.oracle_selection =
  | All_cases
  | Features of string option
  | Upstream_accepted
  | Upstream_rejected
  | Proof_controls

type oracle_scope = Invocation.oracle_scope = {
  selection : oracle_selection;
  jobs : int;
}

let feature_timeout = 300.

type feature_run = {
  case : Feature.case;
  directory : string;
  pid : int;
  started : float;
}

(* Keep the declared imports at their relative paths. Each case gets a
   private include tree so Agda never shares or publishes its interfaces. *)
let copy_oracle_inputs ~root ~directory paths =
  List.iter
    (fun path ->
      let target = Filename.concat directory path in
      make_directory (Filename.dirname target);
      Out_channel.with_open_bin target (fun channel ->
          output_string channel (read_file (Filename.concat root path))))
    paths

let start_feature agda scratch cases index (case : Feature.case) =
  let directory = Printf.sprintf "%s/%04d" scratch index in
  let paths =
    match Feature.dependencies cases case with
    | Ok paths -> paths
    | Error message -> fail message
  in
  copy_oracle_inputs ~root:Feature.root ~directory paths;
  let descriptor =
    Unix.openfile
      (Filename.concat directory "agda.log")
      [ Unix.O_WRONLY; Unix.O_CREAT; Unix.O_TRUNC ]
      0o600
  in
  let arguments =
    [|
      agda;
      "--no-libraries";
      "-i";
      directory;
      Filename.concat directory case.path;
    |]
  in
  let pid =
    Fun.protect
      ~finally:(fun () -> Unix.close descriptor)
      (fun () ->
        Unix.create_process agda arguments Unix.stdin descriptor descriptor)
  in
  { case; directory; pid; started = Unix.gettimeofday () }

(* Agda's output with the private copy's paths shown at the include root. *)
let feature_output run =
  let output = read_file (Filename.concat run.directory "agda.log") in
  let root = Feature.root ^ "/" in
  (* The canonical path first: it contains the temporary one on macOS. *)
  replace_all
    (replace_all output ~pattern:(Unix.realpath run.directory ^ "/") ~by:root)
    ~pattern:(run.directory ^ "/") ~by:root

let judge_feature (run : feature_run) status =
  let output = feature_output run in
  let path = Filename.concat Feature.root run.case.path in
  let problem =
    match (status, run.case.expectation) with
    | Some (Unix.WEXITED 0), Accept -> None
    | Some (Unix.WEXITED 42), Reject error when Scan.contains output error ->
        None
    | Some (Unix.WEXITED 42), Reject error ->
        Some ("Agda rejected it without the expected error: " ^ error)
    | Some (Unix.WEXITED 0), Reject _ ->
        Some "Agda accepted it, but the header expects reject"
    | Some (Unix.WEXITED 42), Accept ->
        Some "Agda rejected it, but the header expects accept"
    | Some (Unix.WEXITED code), _ ->
        Some (Printf.sprintf "infrastructure failure: Agda exited with %d" code)
    | Some (Unix.WSIGNALED signal | Unix.WSTOPPED signal), _ ->
        Some
          (Printf.sprintf "infrastructure failure: Agda stopped by signal %d"
             signal)
    | None, _ ->
        Some
          (Printf.sprintf "infrastructure failure: timed out after %.0f s"
             feature_timeout)
  in
  Option.map
    (fun problem ->
      let log =
        Printf.sprintf "%s/feature_%s.log" (log_directory ())
          (String.map (function '/' -> '_' | byte -> byte) run.case.path)
      in
      make_directory (log_directory ());
      Out_channel.with_open_bin log (fun channel ->
          output_string channel output);
      Printf.sprintf "%s: %s; full log: %s\n%s" path problem log
        (Progress.failure_excerpt ~limit:(excerpt_limit ()) ~stdout:output
           ~stderr:""))
    problem

let stop_feature run =
  (try Unix.kill run.pid Sys.sigkill with Unix.Unix_error _ -> ());
  ignore (Unix.waitpid [] run.pid)

(* Run the selected cases with at most [jobs] Agda processes and return the
   problems in path order. *)
let run_features agda ~jobs cases selected =
  Exec.with_directory @@ fun scratch ->
  let pending = ref (List.mapi (fun index case -> (index, case)) selected) in
  let running = ref [] in
  let problems = ref [] in
  let settle run status =
    Option.iter
      (fun problem -> problems := (run.case.path, problem) :: !problems)
      (judge_feature run status);
    Exec.remove_tree run.directory
  in
  let rec loop () =
    while List.length !running < jobs && !pending <> [] do
      match !pending with
      | (index, case) :: rest ->
          pending := rest;
          running := start_feature agda scratch cases index case :: !running
      | [] -> ()
    done;
    if !running <> [] then (
      let before = List.length !running in
      running :=
        List.filter
          (fun run ->
            match Unix.waitpid [ Unix.WNOHANG ] run.pid with
            | 0, _ ->
                if Unix.gettimeofday () -. run.started < feature_timeout then
                  true
                else (
                  stop_feature run;
                  settle run None;
                  false)
            | _, status ->
                settle run (Some status);
                false)
          !running;
      if List.length !running = before then ignore (Unix.select [] [] [] 0.05);
      loop ())
  in
  Fun.protect
    ~finally:(fun () -> List.iter stop_feature !running)
    (fun () -> loop ());
  List.sort (fun (left, _) (right, _) -> String.compare left right) !problems
  |> List.map snd

let check_features agda ~version ~jobs ~filter =
  let cases = Inputs.feature_cases () in
  let chapters =
    match filter with
    | None -> Feature.chapters
    | Some filter -> (
        match List.filter (Feature.selects filter) Feature.chapters with
        | [] -> fail ("no feature chapter matches " ^ filter)
        | chapters -> chapters)
  in
  let selected =
    List.filter
      (fun (case : Feature.case) -> List.memq case.chapter chapters)
      cases
  in
  let count predicate = List.length (List.filter predicate selected) in
  let rejects =
    count (fun case ->
        match case.expectation with Reject _ -> true | Accept -> false)
  in
  let chapters_with_cases =
    List.length
      (List.filter
         (fun chapter ->
           List.exists
             (fun (case : Feature.case) -> case.chapter == chapter)
             selected)
         chapters)
  in
  match run_features agda ~jobs cases selected with
  | [] ->
      Printf.printf
        "oracle: %d feature cases in %d chapters matched pinned Agda %s (%d \
         accept, %d reject)\n\
         %!"
        (List.length selected) chapters_with_cases version
        (List.length selected - rejects)
        rejects
  | problems ->
      List.iter print_endline problems;
      fail
        (Printf.sprintf "%d of %d feature cases did not match pinned Agda %s"
           (List.length problems) (List.length selected) version)

let owned = ".x/fixtures/owned"

(* Modules at the top of the owned directory that pinned Agda accepts. *)
let owned_accepted =
  [
    "identity";
    "nat";
    "natural_limit";
    "recursive_nat";
    "sort_shadow";
    "split_order_fields";
    "trailing_hidden_bound";
    "irrelevant_definitions";
    "builtin_modules";
    "own_natural";
    "sibling_builtins";
    "index_cycles";
    "abstracted_fields";
    "scoped_helpers";
    "solvable_metas";
    "positivity_accepted";
    "positivity_occurrences";
    "inductivity_declared";
    "candidate_constructors";
    "opened_fields";
    "sized_recursion";
  ]

let check_owned_modules agda =
  let check ?expected name =
    run ?expected
      [ agda; "--no-libraries"; "-i"; owned; owned ^ "/" ^ name ^ ".agda" ]
  in
  List.iter (fun name -> ignore (check name)) owned_accepted;
  let rejected = check ~expected:42 "wrong_type" in
  if not (Scan.contains rejected "Bool !=< Nat") then
    fail "unexpected negative fixture failure";
  let stuck = check ~expected:42 "split_order_stuck" in
  if not (Scan.contains stuck "h x (checked false) != false") then
    fail "unexpected split order fixture failure";
  print_endline
    "oracle: owned identity, naturals, split order, builtin bindings, index \
     cycles, with-abstraction, where blocks on with clauses, solvable \
     metavariables, and sized recursion accepted; wrong_type and \
     split_order_stuck rejected for the expected reasons"

(* The first line of a rejected module names the error that pinned Agda
   reports. *)
let declared_error path =
  let header = In_channel.with_open_bin path input_line in
  let prefix = "-- Pinned Agda 2.8.0 rejects this module with " in
  if String.starts_with ~prefix header then
    let start = String.length prefix in
    String.sub header start (String.length header - start - 1)
  else fail ("missing the expected Agda error in " ^ path)

let check_rejected_module agda ~directory path =
  let error = declared_error path in
  let output =
    run ~expected:42 [ agda; "--no-libraries"; "-i"; directory; path ]
  in
  if not (Scan.contains output ("error: " ^ error)) then
    fail (path ^ " was not rejected with " ^ error)

let check_rejected_modules agda =
  let rejected = owned ^ "/rejected" in
  let count = ref 0 in
  List.iter
    (fun category ->
      let directory = Filename.concat rejected category in
      sorted_entries directory
      |> List.filter (suffix ".agda")
      |> List.iter (fun name ->
             check_rejected_module agda ~directory
               (Filename.concat directory name);
             incr count))
    (sorted_entries rejected);
  Printf.printf "oracle: %d owned modules rejected with the expected errors\n"
    !count

let check_owned_oracle agda ~version =
  (* Agda rebuilds shared library interfaces when typechecking options change.
     Check the entries that enable Prop after the other entries so their
     interfaces do not replace ones that the other checks can still reuse. *)
  let without_prop, with_prop =
    List.partition
      (fun (fixture : Manifest.fixture) ->
        not (List.mem "--prop" fixture.flags))
      (fixtures_from_manifest ())
  in
  List.iter (check_oracle_fixture agda ~version) (without_prop @ with_prop);
  check_owned_modules agda;
  check_rejected_modules agda

let run_upstream agda (case : _ Upstream_case.t) =
  let original = Filename.concat upstream_test_root case.source in
  let flags =
    match case.flags with
    | None -> Upstream_flags.default
    | Some path -> (
        match Upstream_flags.read (Filename.concat upstream_test_root path) with
        | Ok flags -> flags
        | Error message -> fail message)
  in
  Exec.with_directory (fun scratch ->
      copy_oracle_inputs ~root:upstream_test_root ~directory:scratch
        (case.source :: case.dependencies);
      let path = Filename.concat scratch case.source in
      let source = Unix.realpath path in
      let result =
        Exec.run ~timeout:60. ~max_output:1_048_576
          ([
             agda;
             "--no-libraries";
             "-i";
             Filename.dirname path;
             "-i";
             scratch;
             source;
           ]
          @ Upstream_flags.agda flags)
      in
      (original, source, result))

let check_upstream_acceptances agda ~version =
  let cases = Inputs.upstream_acceptances () in
  List.iter
    (fun case ->
      let path, source, result = run_upstream agda case in
      let output = result.stdout ^ "\n" ^ result.stderr in
      if result.status <> Exec.Exited 0 then
        fail (Printf.sprintf "%s: expected Agda acceptance\n%s" path output);
      match Upstream_case.missing_warning ~source ~output case.expected with
      | None -> ()
      | Some warning ->
          fail
            (Printf.sprintf
               "%s: expected Agda warning %s in the selected source\n%s" path
               (Upstream_case.show_warning warning)
               output))
    cases;
  Printf.printf "oracle: %d upstream modules accepted by Agda %s\n%!"
    (List.length cases) version

let check_upstream_rejections agda ~version =
  let cases = Inputs.upstream_rejections () in
  List.iter
    (fun case ->
      let path, source, result = run_upstream agda case in
      let output = result.stdout ^ result.stderr in
      if
        result.status <> Exec.Exited 42
        || not (Upstream_case.matches_rejection ~source ~output case.expected)
      then
        fail
          (Printf.sprintf "%s: expected Agda exit 42 with %s\n%s" path
             (Upstream_case.show_rejection case.expected)
             output))
    cases;
  Printf.printf
    "oracle: %d upstream modules rejected with the expected errors by Agda %s\n\
     %!"
    (List.length cases) version

let check_proof_controls agda ~version =
  let original file =
    read_file (Filename.concat "agda-oxide/semantics/elab" file)
  in
  let check file text expected =
    Exec.with_directory (fun scratch ->
        let write name contents =
          Out_channel.with_open_bin (Filename.concat scratch name)
            (fun channel -> output_string channel contents)
        in
        Proof_control.siblings file
        |> List.iter (fun sibling ->
               write (Filename.basename sibling) (original sibling));
        let basename = Filename.basename file in
        write basename text;
        let path = Filename.concat scratch basename in
        let source = Unix.realpath path in
        let result =
          Exec.run ~timeout:60. ~max_output:1_048_576
            (Proof_stamp.invocation ~agda source)
        in
        let output = result.stdout ^ result.stderr in
        match expected with
        | None ->
            if result.status <> Exec.Exited 0 then
              fail
                (Printf.sprintf "%s: expected Agda acceptance\n%s" file output)
        | Some (case : Proof_control.t) ->
            if
              result.status <> Exec.Exited 42
              || not (Upstream_case.first_error ~source ~output case.code)
            then
              fail
                (Printf.sprintf "%s: %s: expected Agda exit 42 with [%s]\n%s"
                   file case.title case.code output))
  in
  List.iter (fun file -> check file (original file) None) Proof_control.files;
  List.iter
    (fun (case : Proof_control.t) ->
      match Proof_control.apply case (original case.file) with
      | Error message -> fail (case.file ^ ": " ^ message)
      | Ok (text, _) -> check case.file text (Some case))
    Proof_control.cases;
  Printf.printf
    "oracle: %d original specifications accepted and %d proof controls \
     rejected by Agda %s\n\
     %!"
    (List.length Proof_control.files)
    (List.length Proof_control.cases)
    version

let check scope agda =
  let version = pinned_agda agda in
  match scope.selection with
  | All_cases ->
      check_proof_controls agda ~version;
      check_owned_oracle agda ~version;
      check_upstream_acceptances agda ~version;
      check_upstream_rejections agda ~version;
      check_features agda ~version ~jobs:scope.jobs ~filter:None
  | Features filter -> check_features agda ~version ~jobs:scope.jobs ~filter
  | Upstream_accepted -> check_upstream_acceptances agda ~version
  | Upstream_rejected -> check_upstream_rejections agda ~version
  | Proof_controls -> check_proof_controls agda ~version
