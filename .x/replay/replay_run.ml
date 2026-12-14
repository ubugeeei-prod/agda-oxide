(* Replay the seeded differential generators with fresh seeds. Each generator
   is a native test that, given AGX_<PREFIX>_DUMP, writes its cases from a
   seed and prints agx's verdict on each. Pinned Agda then checks every case,
   and the verdicts that differ are listed. A case agx accepts and Agda
   rejects is a wrong acceptance; the command fails when it finds one. *)

let usage =
  "Usage: replay [--seed N]... [--count N] [--jobs N] [--timeout SECONDS]\n\
  \              [--agda PROGRAM] [--out DIRECTORY]\n\
  \              [--generator NAME=EXECUTABLE:PREFIX]... [NAME...]\n\
  \       replay --list\n\
   Writes COUNT cases (default 1000) of each named generator, by default all\n\
   of them, from each seed (default 2), checks them with pinned Agda, and\n\
   compares the verdicts with agx's. The cases, Agda's logs, and the report\n\
   are kept under DIRECTORY (default .tools/replay). The command fails if agx\n\
   accepts a case that Agda rejects, or a generator fails. --list prints\n\
   each generator's name, executable, and variable prefix."

let pinned_agda = "2.8.0"

type generator = { name : string; executable : string; prefix : string }

(* The generators, by the area whose verdicts they compare. *)
let generators =
  let elab test = "_build/default/agda-oxide/semantics/elab/" ^ test ^ ".exe" in
  List.map
    (fun (name, test, prefix) -> { name; executable = elab test; prefix })
    [
      ("positivity", "positivity_test", "POSITIVITY");
      ("termination", "termination_test", "TERMINATION");
      ("levels", "metas_test", "LEVEL");
      ("erasure", "heads_test", "ERASURE");
      ("irrelevance", "heads_test", "IRRELEVANCE");
      ("records", "records_test", "RECORDS");
      ("with", "copatterns_test", "WITH");
      ("generalization", "generalization_test", "GENERALIZATION");
      ("pattern-lambdas", "patterns_test", "PATTERN_LAMBDA");
      ("modules", "applied_modules_test", "MODULES");
      ("mutual", "declarations_test", "MUTUAL");
      ("sealing", "declarations_test", "SEALING");
      ("implicit", "binders_test", "IMPLICIT");
      ("reflection", "metaprograms_test", "REFLECTION");
      ("sizes", "sizes_test", "SIZES");
      ("primitives", "pragmas_test", "PRIMITIVES");
      ("options", "options_test", "OPTIONS");
      ("dependent-with", "abstraction_test", "DEPENDENT_WITH");
      ("intervals", "elab_test", "INTERVAL");
      ("coverage", "clauses_test", "COVERAGE");
      ("rewriting", "rewriting_test", "REWRITING");
    ]

(* What each side decided about a case. agx decides every case; Agda's
   verdict is unknown when it stopped for a reason other than a checking
   error, or ran out of time. *)
type decision = Accept | Reject
type agda_verdict = Decided of decision | Unknown of string
type outcome = Agree | Wrong_acceptance | Refusal | Undecided

let classify ~agx ~agda =
  match (agx, agda) with
  | Accept, Decided Accept | Reject, Decided Reject -> Agree
  | Accept, Decided Reject -> Wrong_acceptance
  | Reject, Decided Accept -> Refusal
  | _, Unknown _ -> Undecided

(* Agda exits with 42 when it rejects a module. *)
let agda_verdict = function
  | Exec.Exited 0 -> Decided Accept
  | Exited 42 -> Decided Reject
  | Exited code -> Unknown (Printf.sprintf "exited with %d" code)
  | Signaled signal -> Unknown (Printf.sprintf "stopped by signal %d" signal)
  | Timed_out -> Unknown "timed out"

type case = { case_name : string; agx : decision; reason : string }

(* A generator prints "NAME A" for each case agx accepts, and "NAME R" for
   each it rejects, optionally followed by a tab and agx's diagnostic. Some
   generators name the kind of rejection with another capital letter, such
   as P for positivity, which the reason keeps. Other lines are the test
   framework's. *)
let parse_case line =
  let line, reason =
    match String.index_opt line '\t' with
    | Some tab ->
        ( String.sub line 0 tab,
          String.sub line (tab + 1) (String.length line - tab - 1) )
    | None -> (line, "")
  in
  match String.split_on_char ' ' line with
  | [ case_name; "A" ] when case_name <> "" ->
      Some { case_name; agx = Accept; reason }
  | [ case_name; "R" ] when case_name <> "" ->
      Some { case_name; agx = Reject; reason }
  | [ case_name; kind ]
    when case_name <> ""
         && String.length kind = 1
         && kind.[0] >= 'B'
         && kind.[0] <= 'Z' ->
      Some
        {
          case_name;
          agx = Reject;
          reason = (if reason = "" then kind else kind ^ " " ^ reason);
        }
  | _ -> None

let fail message = raise (Failure message)

(* Remove a previous run's tree, if there is one, without following links. *)
let rec remove_previous path =
  match (Unix.lstat path).st_kind with
  | S_DIR ->
      Array.iter
        (fun entry -> remove_previous (Filename.concat path entry))
        (Sys.readdir path);
      Unix.rmdir path
  | _ -> Sys.remove path
  | exception Unix.Unix_error (ENOENT, _, _) -> ()

let rec make_directory path =
  if not (Sys.file_exists path) then (
    make_directory (Filename.dirname path);
    Unix.mkdir path 0o755)

(* Write a generator's cases into [directory] and read agx's verdicts. *)
let dump generator ~seed ~count directory =
  let variable suffix value =
    ("AGX_" ^ generator.prefix ^ suffix, Some value)
  in
  let environment =
    Exec.environment_with
      [
        variable "_DUMP" directory;
        variable "_SEED" (string_of_int seed);
        variable "_COUNT" (string_of_int count);
      ]
  in
  let executable = Exec.absolute generator.executable in
  if not (Sys.file_exists executable) then
    fail ("missing generator executable: " ^ generator.executable);
  (* Tests read their fixtures relative to their own directory. *)
  let result =
    Exec.in_directory (Filename.dirname executable) (fun () ->
        Exec.run ~environment ~timeout:1800. [ executable ])
  in
  match result.status with
  | Exited 0 ->
      let cases =
        List.filter_map parse_case (String.split_on_char '\n' result.stdout)
      in
      if List.length cases <> count then
        fail
          (Printf.sprintf "%s printed %d verdicts for %d cases" generator.name
             (List.length cases) count);
      Ok cases
  | _ -> Error (result.stdout ^ result.stderr)

type running = { slot : int; pid : int; started : float }

(* Check each case with at most [jobs] Agda processes. Agda's output for a
   case goes to NAME.log beside it. *)
let check_cases ~agda ~jobs ~timeout cases =
  let cases = Array.of_list cases in
  let verdicts = Array.make (Array.length cases) (Unknown "not run") in
  let next = ref 0 in
  let running = ref [] in
  let start slot =
    let directory, name = cases.(slot) in
    let log =
      Unix.openfile
        (Filename.concat directory (name ^ ".log"))
        [ O_WRONLY; O_CREAT; O_TRUNC; O_CLOEXEC ]
        0o644
    in
    let arguments =
      [|
        agda;
        "--no-libraries";
        "-i";
        directory;
        Filename.concat directory (name ^ ".agda");
      |]
    in
    let pid =
      Fun.protect
        ~finally:(fun () -> Unix.close log)
        (fun () -> Unix.create_process agda arguments Unix.stdin log log)
    in
    { slot; pid; started = Unix.gettimeofday () }
  in
  let stop run =
    (try Unix.kill run.pid Sys.sigkill with Unix.Unix_error _ -> ());
    ignore (Unix.waitpid [] run.pid)
  in
  let rec loop () =
    while List.length !running < jobs && !next < Array.length cases do
      running := start !next :: !running;
      incr next
    done;
    if !running <> [] then (
      let before = List.length !running in
      running :=
        List.filter
          (fun run ->
            match Unix.waitpid [ WNOHANG ] run.pid with
            | 0, _ ->
                Unix.gettimeofday () -. run.started < timeout
                ||
                (stop run;
                 verdicts.(run.slot) <- agda_verdict Timed_out;
                 false)
            | _, status ->
                verdicts.(run.slot) <-
                  agda_verdict
                    (match status with
                    | WEXITED code -> Exited code
                    | WSIGNALED signal | WSTOPPED signal -> Signaled signal);
                false)
          !running;
      if List.length !running = before then ignore (Unix.select [] [] [] 0.02);
      loop ())
  in
  Fun.protect ~finally:(fun () -> List.iter stop !running) loop;
  verdicts

type options = {
  seeds : int list;
  count : int;
  jobs : int;
  timeout : float;
  agda : string;
  out : string;
  extra : generator list;
  selected : string list;
}

let parse_generator text =
  match String.index_opt text '=' with
  | None -> None
  | Some equals -> (
      let name = String.sub text 0 equals in
      let rest =
        String.sub text (equals + 1) (String.length text - equals - 1)
      in
      match String.rindex_opt rest ':' with
      | Some colon
        when name <> "" && colon > 0 && colon < String.length rest - 1 ->
          Some
            {
              name;
              executable = String.sub rest 0 colon;
              prefix =
                String.sub rest (colon + 1) (String.length rest - colon - 1);
            }
      | _ -> None)

let parse_options arguments =
  let positive text =
    match int_of_string_opt text with Some n when n > 0 -> Some n | _ -> None
  in
  let rec go options = function
    | [] -> Some options
    | "--seed" :: seed :: rest -> (
        match int_of_string_opt seed with
        | Some seed -> go { options with seeds = options.seeds @ [ seed ] } rest
        | None -> None)
    | "--count" :: count :: rest ->
        Option.bind (positive count) (fun count ->
            go { options with count } rest)
    | "--jobs" :: jobs :: rest ->
        Option.bind (positive jobs) (fun jobs -> go { options with jobs } rest)
    | "--timeout" :: seconds :: rest ->
        Option.bind (positive seconds) (fun seconds ->
            go { options with timeout = float_of_int seconds } rest)
    | "--agda" :: agda :: rest -> go { options with agda } rest
    | "--out" :: out :: rest -> go { options with out } rest
    | "--generator" :: text :: rest ->
        Option.bind (parse_generator text) (fun generator ->
            go { options with extra = options.extra @ [ generator ] } rest)
    | name :: rest when not (String.starts_with ~prefix:"-" name) ->
        go { options with selected = options.selected @ [ name ] } rest
    | _ -> None
  in
  go
    {
      seeds = [];
      count = 1000;
      jobs = 8;
      timeout = 300.;
      agda = "agda";
      out = ".tools/replay";
      extra = [];
      selected = [];
    }
    arguments

let select options =
  let known = generators @ options.extra in
  match options.selected with
  | [] -> if options.extra = [] then generators else options.extra
  | names ->
      List.map
        (fun name ->
          match
            List.find_opt (fun generator -> generator.name = name) known
          with
          | Some generator -> generator
          | None -> fail ("unknown generator: " ^ name))
        names

let version agda =
  match Exec.run ~timeout:60. [ agda; "--numeric-version" ] with
  | { status = Exited 0; stdout; _ } -> String.trim stdout
  | _ | (exception Unix.Unix_error _) -> fail ("cannot run " ^ agda)

let label = function
  | Agree -> "agree"
  | Wrong_acceptance -> "wrong acceptance"
  | Refusal -> "refusal"
  | Undecided -> "undecided"

let show = function Accept -> "accepts" | Reject -> "rejects"

let show_agda = function
  | Decided decision -> show decision
  | Unknown reason -> reason

(* Print a line of the report and keep it for report.txt. *)
let report_line report format =
  Printf.ksprintf
    (fun text ->
      print_endline text;
      Buffer.add_string report text;
      Buffer.add_char report '\n')
    format

(* Replay one generator from one seed into its own directory under [out].
   Report a summary line and a line for each disagreement, and return the problems found: the failed generator, or its wrong acceptances. *)
let replay_generator options ~report ~out seed generator =
  let line format = report_line report format in
  let directory =
    Filename.concat out (Printf.sprintf "%s_%d" generator.name seed)
  in
  remove_previous directory;
  make_directory directory;
  match dump generator ~seed ~count:options.count directory with
  | Error output ->
      line "%s seed %d: the generator failed\n%s" generator.name seed output;
      1
  | Ok cases ->
      let verdicts =
        check_cases ~agda:options.agda ~jobs:options.jobs
          ~timeout:options.timeout
          (List.map (fun case -> (directory, case.case_name)) cases)
      in
      let outcomes =
        List.mapi
          (fun index case ->
            ( case,
              verdicts.(index),
              classify ~agx:case.agx ~agda:verdicts.(index) ))
          cases
      in
      let count outcome =
        List.length
          (List.filter (fun (_, _, found) -> found = outcome) outcomes)
      in
      line
        "%s seed %d: %d cases, %d agree, %d wrong acceptances, %d refusals, %d \
         undecided"
        generator.name seed (List.length cases) (count Agree)
        (count Wrong_acceptance) (count Refusal) (count Undecided);
      List.iter
        (fun (case, agda, outcome) ->
          if outcome <> Agree then
            line "  %s: %s (agx %s, Agda %s)%s" (label outcome)
              (Filename.concat directory (case.case_name ^ ".agda"))
              (show case.agx) (show_agda agda)
              (if case.reason = "" then "" else ": " ^ case.reason))
        outcomes;
      count Wrong_acceptance

(* Replay every selected generator from every seed and return the number of
   wrong acceptances and failed generators. The report is printed and also
   written to DIRECTORY/report.txt. *)
let replay options =
  let found = version options.agda in
  if found <> pinned_agda then
    fail
      (Printf.sprintf "%s is Agda %s; the replay needs pinned Agda %s"
         options.agda found pinned_agda);
  let selected = select options in
  let seeds = if options.seeds = [] then [ 2 ] else options.seeds in
  let out = Exec.absolute options.out in
  make_directory out;
  let report = Buffer.create 4096 in
  let problems = ref 0 in
  List.iter
    (fun seed ->
      List.iter
        (fun generator ->
          problems :=
            !problems + replay_generator options ~report ~out seed generator)
        selected)
    seeds;
  Out_channel.with_open_bin (Filename.concat out "report.txt") (fun channel ->
      Buffer.output_buffer channel report);
  !problems

let () =
  match List.tl (Array.to_list Sys.argv) with
  | [ ("--help" | "help") ] ->
      print_endline usage;
      exit 0
  | [ "--list" ] ->
      List.iter
        (fun generator ->
          Printf.printf "%s %s %s\n" generator.name generator.executable
            generator.prefix)
        generators;
      exit 0
  | arguments -> (
      match parse_options arguments with
      | None ->
          prerr_endline usage;
          exit 2
      | Some options -> (
          match replay options with
          | 0 -> exit 0
          | _ -> exit 1
          | exception Failure message ->
              prerr_endline ("replay: " ^ message);
              exit 2))
