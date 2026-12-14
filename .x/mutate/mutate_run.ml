(* Mutation testing: build every mutant of a directory's implementations into
   its tests once, then run the tests with each mutant switched on. The build
   happens in a mirror of the repository, so the working tree and its build
   directory are never changed. *)

let usage =
  "Usage: mutate [--timeout SECONDS] DIRECTORY [TEST_DIRECTORY...]\n\
  \       mutate [--timeout SECONDS] FILE.ml [TEST...]\n\
   Mutates the implementations in DIRECTORY and runs the tests in DIRECTORY\n\
   and in each TEST_DIRECTORY. Mutants that no test notices are listed.\n\
   Given one implementation FILE.ml, mutates only that file and runs each\n\
   TEST, a directory or a FILE_test.ml, by default the tests beside FILE.ml."

let mirror = "_build_mut/oxide"
let fail message = raise (Mirror.Failed message)
let read_file = Exec.read_file

(* Allocation tests measure the compiled code, which the wrappers change; they
   are not run against mutants. *)
let modules suffix directory =
  Sys.readdir directory |> Array.to_list
  |> List.filter (fun name ->
         Filename.check_suffix name ".ml"
         && Bool.equal (Filename.check_suffix name "_test.ml") suffix
         && not (String.equal name "allocation_test.ml"))
  |> List.sort String.compare
  |> List.map (Filename.concat directory)

let snapshot_files directory =
  Sys.readdir directory |> Array.to_list
  |> List.filter (fun name -> Filename.check_suffix name ".snap")
  |> List.sort String.compare
  |> List.map (Filename.concat directory)
  |> List.filter (fun path -> not (Sys.is_directory path))

let snapshots directory =
  let baselines = Filename.concat directory ".snap" in
  let adjacent = snapshot_files directory in
  if Sys.file_exists baselines && Sys.is_directory baselines then
    adjacent @ snapshot_files baselines
  else adjacent

type target = {
  path : string;
  source : string;
  sites : Mutate.site list;
  mutable instrumented : Mutate.instrumented;
}

type outcome = Killed | Timed_out | Survived

(* Tests read their fixtures relative to their own directory. *)
let run_test ~environment ~timeout test =
  Exec.in_directory (Filename.dirname test) (fun () ->
      Exec.run ~environment ~timeout [ test ])

let run_tests ~environment ~timeout tests =
  let rec go = function
    | [] -> Survived
    | test :: rest -> (
        match (run_test ~environment ~timeout test).status with
        | Exited 0 -> go rest
        | Timed_out -> Timed_out
        | Exited _ | Signaled _ -> Killed)
  in
  go tests

let environment mutant =
  Exec.environment_with [ ("AGX_MUTANT", Option.map string_of_int mutant) ]

let is_directory path = Sys.file_exists path && Sys.is_directory path

let is_module ~test path =
  Sys.file_exists path
  && (not (Sys.is_directory path))
  && Filename.check_suffix path ".ml"
  && Bool.equal (Filename.check_suffix path "_test.ml") test

(* The implementations below a target, which is a directory or one
   implementation file. *)
let implementations target =
  if is_directory target then modules false target else [ target ]

(* The tests a test argument names: those of a directory, or one test file. *)
let test_modules argument =
  if is_directory argument then modules true argument else [ argument ]

(* The implementations of a target, their sites numbered across all of
   them. *)
let targets target =
  List.fold_left
    (fun (first, targets) path ->
      let source = read_file path in
      let sites =
        try Mutate.sites ~first source
        with Mutate.Syntax_error message -> fail (path ^ ": " ^ message)
      in
      ( first + List.length sites,
        { path; source; sites; instrumented = { text = source; regions = [] } }
        :: targets ))
    (0, []) (implementations target)
  |> snd |> List.rev

let build targets files =
  let render ~skip =
    List.map
      (fun target ->
        target.instrumented <-
          Mutate.instrument target.source
            (List.filter
               (fun (site : Mutate.site) -> not (skip target.path site.id))
               target.sites);
        {
          Mirror.path = target.path;
          text = target.instrumented.text;
          regions =
            List.map
              (fun (id, (span : Mutate.span)) ->
                { Mirror.id; start = span.start; stop = span.stop })
              target.instrumented.regions;
        })
      targets
  in
  List.length (Mirror.build ~root:mirror files render)

(* Count the mutants and list those that survived, in the order of the source. *)
let report directory targets ~not_compiled ~killed ~timed_out ~survived =
  let sites =
    List.fold_left
      (fun count target -> count + List.length target.sites)
      0 targets
  in
  let mutants = killed + timed_out + List.length survived in
  Printf.printf
    "%s: %d sites, %d left out, %d mutants: %d killed, %d timed out, %d survived\n"
    directory sites (sites - mutants) mutants killed timed_out
    (List.length survived);
  if not_compiled > 0 then
    Printf.printf "%d sites did not compile and were left out\n" not_compiled;
  List.iter
    (fun (path, (site : Mutate.site)) ->
      Printf.printf "  %s:%d:%d  %s\n" path site.line site.column
        site.description)
    survived

(* The timeout, the directory to mutate, and the directories whose tests run. *)
let parse_arguments arguments =
  let usage_error () =
    prerr_endline usage;
    exit 2
  in
  let timeout, directories =
    match arguments with
    | ("--help" | "-help" | "help") :: _ ->
        print_endline usage;
        exit 0
    | "--timeout" :: seconds :: rest -> (
        match float_of_string_opt seconds with
        | Some seconds when seconds > 0. -> (Some seconds, rest)
        | _ -> usage_error ())
    | rest -> (None, rest)
  in
  let refuse message =
    prerr_endline ("mutate: " ^ message);
    exit 2
  in
  match directories with
  | [] -> usage_error ()
  | target :: others when is_module ~test:false target ->
      List.iter
        (fun test ->
          if not (is_directory test || is_module ~test:true test) then
            refuse ("not a directory or a test file: " ^ test))
        others;
      let tests = if others = [] then [ Filename.dirname target ] else others in
      (timeout, target, tests)
  | directory :: others ->
      let test_directories = directory :: others in
      List.iter
        (fun directory ->
          if not (is_directory directory) then
            refuse ("not a directory: " ^ directory))
        test_directories;
      (timeout, directory, test_directories)

(* Each test's executable, by its path in the working tree and by where it is
   built in the mirror. *)
let tests test_directories =
  List.concat_map test_modules test_directories
  |> List.map (fun source ->
         let path = Filename.remove_extension source ^ ".exe" in
         ( path,
           Filename.concat (Sys.getcwd ())
             (Filename.concat mirror (Filename.concat "_build/default" path)) ))

(* Every test must pass with every mutant switched off. Returns how long the
   tests took. *)
let check_baseline executables =
  let started = Unix.gettimeofday () in
  (match
     run_tests ~environment:(environment None) ~timeout:600. executables
   with
  | Survived -> ()
  | Killed | Timed_out ->
      List.iter
        (fun test ->
          let result =
            run_test ~environment:(environment None) ~timeout:600. test
          in
          if result.status <> Exited 0 then
            fail
              (Printf.sprintf "%s fails with every mutant switched off:\n%s%s"
                 test result.stdout result.stderr))
        executables);
  Unix.gettimeofday () -. started

(* Run the tests with each mutant that was built switched on. *)
let run_mutants ~timeout executables targets =
  let killed = ref 0 and timed_out = ref 0 and survived = ref [] in
  List.iter
    (fun target ->
      List.iter
        (fun (site : Mutate.site) ->
          if List.mem_assoc site.id target.instrumented.regions then
            match
              run_tests
                ~environment:(environment (Some site.id))
                ~timeout executables
            with
            | Killed -> incr killed
            | Timed_out -> incr timed_out
            | Survived -> survived := (target.path, site) :: !survived)
        target.sites)
    targets;
  (!killed, !timed_out, List.rev !survived)

let main () =
  let timeout, directory, test_directories =
    parse_arguments (List.tl (Array.to_list Sys.argv))
  in
  Mirror.synchronize ~root:mirror;
  let targets = targets directory in
  let tests = tests test_directories in
  if tests = [] then fail ("no tests in " ^ String.concat " " test_directories);
  (* The executables run directly in Dune's build tree. Building an
     executable alone does not materialize the test's source snapshots. *)
  let snapshot_directories =
    List.sort_uniq String.compare
      (List.map
         (fun test -> if is_directory test then test else Filename.dirname test)
         test_directories)
  in
  let files =
    List.map fst tests @ List.concat_map snapshots snapshot_directories
  in
  let not_compiled = build targets files in
  let executables = List.map snd tests in
  let baseline = check_baseline executables in
  let timeout =
    match timeout with
    | Some seconds -> seconds
    | None -> Float.max 2. (10. *. baseline)
  in
  let killed, timed_out, survived = run_mutants ~timeout executables targets in
  report directory targets ~not_compiled ~killed ~timed_out ~survived

let () =
  try main ()
  with Mirror.Failed message ->
    prerr_endline ("mutate: " ^ message);
    exit 1
