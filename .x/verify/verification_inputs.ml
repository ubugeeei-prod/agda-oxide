(* Discover and validate the sources consumed by the verifier, the Agda
   oracle and the generated Dune rules. *)

let fail, read_file, run = Logged_command.(fail, read_file, run)

let sorted_entries, files, with_extension, suffix =
  Inventory.(sorted_entries, files, with_extension, suffix)

let implementation_roots, implementations, tested =
  Inventory.(implementation_roots, implementations, tested)

let fixtures_from_manifest () =
  match Manifest.parse (Manifest.read ()) with
  | Ok fixtures -> fixtures
  | Error message -> fail message
  | exception Failure message -> fail message

(* The checkout of a fixture is the pinned revision, unchanged, with its
   reviewed notices, entrypoints, and compatibility roots. *)
let check_fixture gitlinks (fixture : Manifest.fixture) =
  let git arguments =
    run ([ "git"; "-C"; fixture.path ] @ arguments) |> String.trim
  in
  if git [ "rev-parse"; "HEAD" ] <> fixture.revision then
    fail ("fixture revision: " ^ fixture.name);
  let gitlink =
    List.assoc_opt fixture.path (Lazy.force gitlinks)
    |> Option.value ~default:""
  in
  if
    not
      (String.starts_with ~prefix:("160000 " ^ fixture.revision ^ " ") gitlink)
  then fail ("fixture gitlink: " ^ fixture.name);
  if git [ "diff"; "HEAD"; "--" ] <> "" then
    fail ("modified fixture: " ^ fixture.name);
  if git [ "ls-files"; "--others"; "--exclude-standard" ] <> "" then
    fail ("untracked fixture input: " ^ fixture.name);
  List.iter
    (fun (notice, hash) ->
      let output = run [ "sha256sum"; Filename.concat fixture.path notice ] in
      if not (String.starts_with ~prefix:(hash ^ " ") output) then
        fail ("fixture notice changed: " ^ notice))
    fixture.notices;
  List.iter
    (fun entrypoint ->
      if not (Sys.file_exists (Filename.concat fixture.path entrypoint)) then
        fail ("missing entrypoint: " ^ entrypoint))
    fixture.entrypoints;
  List.iter
    (fun root ->
      let path = Filename.concat fixture.path root in
      if not (Sys.file_exists path && Sys.is_directory path) then
        fail ("missing compatibility root: " ^ path))
    fixture.coverage_roots;
  git [ "ls-files"; "-z"; "--"; "*.agda"; "*.lagda"; "*.lagda.*" ]
  |> String.split_on_char '\000'
  |> List.filter (fun path -> path <> "")
  |> List.iter (fun relative ->
         let source = Filename.concat fixture.path relative in
         (* A tracked editor lock can end in .agda. Never dereference it.
            Corpus enumeration independently requires regular source blobs. *)
         if
           (Unix.lstat source).st_kind = Unix.S_REG
           && Scan.contains (read_file source) "SPDX-License-Identifier:"
         then
           if not (List.mem_assoc relative fixture.notices) then
             fail ("unreviewed file-level license: " ^ source))

let check_fixtures () =
  let fixtures = fixtures_from_manifest () in
  let gitlinks =
    lazy
      (let paths =
         List.map (fun (fixture : Manifest.fixture) -> fixture.path) fixtures
       in
       Logged_command.run_stdout
         ([ "git"; "ls-files"; "--stage"; "-z"; "--" ] @ paths)
       |> String.split_on_char '\000'
       |> List.filter_map (fun entry ->
              match String.index_opt entry '\t' with
              | None -> None
              | Some separator ->
                  let path_start = separator + 1 in
                  Some
                    ( String.sub entry path_start
                        (String.length entry - path_start),
                      String.sub entry 0 separator )))
  in
  List.iter (check_fixture gitlinks) fixtures;
  List.length fixtures

(* The Agda libraries under lib/agda, in directory order. Each directory
   holds exactly the one library file that [Agda_library.file_of] names. *)
let agda_libraries () =
  let root = Agda_library.root in
  if not (Sys.file_exists root) then []
  else
    sorted_entries root
    |> List.filter_map (fun entry ->
           let directory = Filename.concat root entry in
           if entry = "README.md" then None
           else if not (Sys.is_directory directory) then
             fail ("not an Agda library directory: " ^ directory)
           else
             let file = Agda_library.file_of directory in
             match
               List.filter (suffix ".agda-lib") (sorted_entries directory)
             with
             | [ name ] when Filename.concat directory name = file -> (
                 match Agda_library.parse ~directory (read_file file) with
                 | Ok library -> Some library
                 | Error message -> fail message)
             | _ -> fail ("expected exactly one library file: " ^ file))

(* Each library with its transitive dependencies. *)
let resolved_agda_libraries () =
  match Agda_library.closure (agda_libraries ()) with
  | Ok resolved -> resolved
  | Error message -> fail message

let library_modules (library : Agda_library.t) =
  files library.directory |> List.filter (suffix ".agda")

(* Keep the required paths even in the rule generator's sandbox, where
   only the implementations and the shared prelude need to be visible. *)
let required_proofs implementations =
  (if Proof_stamp.has_prelude () then [ Proof_stamp.prelude_source ] else [])
  @ List.map (with_extension ".agda") implementations

let specifications () = required_proofs (implementations ())

(* Match the nonrecursive Agda glob in each directory of the self rule.
   Proof siblings need no corresponding implementation of their own. *)
let proof_files implementations =
  required_proofs implementations
  |> List.map Filename.dirname
  |> List.sort_uniq String.compare
  |> List.concat_map (fun directory ->
         sorted_entries directory
         |> List.filter (suffix ".agda")
         |> List.map (Filename.concat directory)
         |> List.filter (fun path -> not (Sys.is_directory path)))

let proof_targets () =
  let sources = implementations () in
  List.iter
    (fun implementation ->
      let proof = with_extension ".agda" implementation in
      if (not (Sys.file_exists proof)) || Sys.is_directory proof then
        fail ("missing colocated proof: " ^ implementation);
      if not (tested implementation) then
        fail ("missing module tests: " ^ implementation))
    sources;
  let targets = proof_files sources in
  List.iter
    (fun path ->
      if not (Scan.contains (read_file path) "--safe") then
        fail ("specification does not declare --safe: " ^ path))
    targets;
  targets

(* The Dune files of the workspace, among them those that others include. *)
let dune_files files =
  List.filter
    (fun path -> Filename.basename path = "dune" || suffix ".dune" path)
    files

let workspace_files () =
  let site = if Sys.file_exists "web" then [ "web" ] else [] in
  let root = if Sys.file_exists "dune" then [ "dune" ] else [] in
  root
  @ List.concat_map files (implementation_roots @ site)
  @ Inventory.owned_fixtures ()

(* Every test stanza of the workspace. Forms of an included file belong to the
   Dune file that includes it. *)
let test_stanzas files =
  dune_files files
  |> List.filter (fun path -> Filename.basename path = "dune")
  |> List.concat_map (fun dune ->
         match Test_modules.read ~read:read_file ~files dune with
         | Ok stanzas -> stanzas
         | Error message -> fail message)

let check_test_modules () =
  let stanzas = test_stanzas (workspace_files ()) in
  match Test_modules.check ~references:Source_audit.references stanzas with
  | Ok count -> count
  | Error message -> fail message

(* What [check_test_modules] reads, or nothing in a workspace without tests. *)
let test_module_sources () =
  let files = workspace_files () in
  match test_stanzas files with
  | [] -> []
  | stanzas ->
      dune_files files
      @ List.sort_uniq String.compare
          (List.concat_map Test_modules.sources stanzas)

let io_sources () =
  List.concat_map files [ "agda-oxide"; "lib" ]
  |> List.filter (fun path ->
         (* The executable root: agx.ml and the session I/O it delegates. *)
         (not
            (List.mem path
               [ "agda-oxide/bin/agx.ml"; "agda-oxide/bin/agx_serve.ml" ]))
         && (not (Dependency_policy.development_path path))
         && (suffix ".ml" path || suffix ".mli" path)
         && not (suffix "_test.ml" path || suffix "_test.mli" path))

let import_sources () =
  let roots =
    if Sys.file_exists "web" then "web" :: implementation_roots
    else implementation_roots
  in
  let tests =
    if Sys.file_exists ".x/fixtures" then
      List.map (Filename.concat ".x/fixtures") (sorted_entries ".x/fixtures")
    else []
  in
  let ocaml =
    List.filter
      (fun path -> suffix ".ml" path || suffix ".mli" path)
      (List.concat_map files roots @ tests)
  in
  (* Use the same colocated proof inventory as the self rule. The rule
     generator never needs to glob Agda inputs under .x/fixtures. *)
  ocaml @ specifications ()
  @ List.concat_map library_modules (agda_libraries ())

module Feature = Feature_case

let feature_file name =
  not (suffix ".agdai" name || name = "_build" || name = "README.md")

(* The parsed cases of one chapter directory, in path order. *)
let chapter_cases chapter =
  let directory = Filename.concat Feature.root chapter in
  if not (Sys.is_directory directory) then
    fail ("not a feature chapter directory: " ^ directory);
  sorted_entries directory |> List.filter feature_file
  |> List.map (fun name ->
         Feature.parse
           ~path:(chapter ^ "/" ^ name)
           (read_file (Filename.concat directory name)))

(* Owned feature cases, in path order. A file that is not a valid case fails
   discovery; chapter READMEs and Agda's ignored interface outputs are
   skipped. *)
let feature_cases () =
  let chapters =
    if Sys.file_exists Feature.root then
      List.filter (( <> ) "README.md") (sorted_entries Feature.root)
    else []
  in
  let cases, invalid =
    List.concat_map chapter_cases chapters
    |> List.partition_map (function
         | Ok case -> Either.Left case
         | Error message -> Either.Right message)
  in
  let unresolved =
    List.filter_map
      (fun case ->
        Result.fold
          (Feature.dependencies cases case)
          ~ok:(fun _ -> None)
          ~error:Option.some)
      cases
  in
  match invalid @ unresolved with
  | [] -> cases
  | errors ->
      fail
        (Printf.sprintf "%d invalid feature cases:\n%s" (List.length errors)
           (String.concat "\n" errors))

let upstream_test_directory = Fixture_rules.upstream_test_directory
let upstream_test_root = Filename.concat ".x/fixtures" upstream_test_directory

let read_upstream file parse =
  let inventory = Filename.concat ".x/fixtures" file in
  let has_flags path =
    Sys.file_exists (Filename.concat upstream_test_root path)
  in
  match parse ~inventory ~has_flags (read_file inventory) with
  | Ok cases -> cases
  | Error message -> fail message

let upstream_acceptances () =
  read_upstream "upstream_accepted.tsv" Upstream_case.acceptances

let upstream_rejections () =
  read_upstream "upstream_rejected.tsv" Upstream_case.rejections

let known_wrong_acceptances = ".x/fixtures/feature_known_wrong_acceptances.txt"

let known_wrong cases =
  let known =
    match Feature.parse_known (read_file known_wrong_acceptances) with
    | Ok known -> known
    | Error message -> fail (known_wrong_acceptances ^ ": " ^ message)
  in
  (match Feature.check_known known cases with
  | Ok () -> ()
  | Error message -> fail (known_wrong_acceptances ^ ": " ^ message));
  known

(* Print generated rules, or fail on an inconsistent inventory. *)
let print_rules = function
  | Ok rules -> print_string rules
  | Error message -> fail message

(* Rules for .x/fixtures/features: one ag2o run per case, depending on the case
   and the siblings it imports, and one parity and snapshot check per chapter. *)
let feature_rules () =
  let cases = feature_cases () in
  ignore (known_wrong cases);
  print_rules (Fixture_rules.feature cases)

(* Rules for .x/fixtures/dumps: the lossless, semantic and AOT dumps of every
   owned fixture, one ag2o run and one snapshot per fixture and kind, below
   ../.snap/<kind>/<group>/, where a group is a feature chapter or an owned
   directory. A feature case depends on the siblings it imports; any other
   fixture on the sources of its directory, which it may import. *)
let dump_rules () =
  let features = feature_cases () in
  let owned = ".x/fixtures/owned" in
  let others =
    files owned
    |> List.filter (fun path ->
           suffix ".agda" path
           && not (String.starts_with ~prefix:(owned ^ "/features/") path))
    |> List.map (fun path ->
           String.sub path
             (String.length owned + 1)
             (String.length path - String.length owned - 1))
  in
  print_rules (Fixture_rules.dump ~features ~owned:others)

(* The modules the JavaScript backend's conformance runs cover: every
   playground example and every owned fixture at the top of the owned
   directory, in path order. *)
let javascript_cases () =
  let examples = "web/playground/examples" in
  let owned = ".x/fixtures/owned" in
  (files examples |> List.filter (suffix ".agda"))
  @ (files owned
    |> List.filter (fun path ->
           suffix ".agda" path && Filename.dirname path = owned))
  |> List.sort String.compare

(* The feature matrix and the chapter READMEs in the case directory, derived
   from the case headers and comments, the chapters' outcome snapshots, and
   the known wrong acceptances. *)
let feature_inputs () =
  let cases = feature_cases () in
  let known = known_wrong cases in
  let chapters =
    List.map
      (fun chapter ->
        let snapshot =
          Printf.sprintf ".x/fixtures/.snap/feature_%s.snap"
            (Feature.directory chapter)
        in
        let records =
          if not (Sys.file_exists snapshot) then []
          else
            match Feature.parse_records (read_file snapshot) with
            | Ok records -> records
            | Error message -> fail (snapshot ^ ": " ^ message)
        in
        ( chapter,
          List.filter
            (fun (case : Feature.case) -> case.chapter == chapter)
            cases,
          records ))
      Feature.chapters
  in
  let readme = read_file "README.md" in
  let updated =
    match Feature.update_readme ~known chapters readme with
    | Ok updated -> updated
    | Error reason -> fail ("README.md: " ^ reason)
  in
  (cases, known, chapters, readme, updated)

let check_feature_summary () =
  let _, _, _, readme, updated = feature_inputs () in
  if updated <> readme then
    fail "README.md language coverage is stale. Run ./x feature-matrix."

let feature_matrix () =
  let cases, known, chapters, readme, updated = feature_inputs () in
  List.iter
    (fun (chapter, cases, records) ->
      if cases <> [] then
        Out_channel.with_open_bin
          (Filename.concat
             (Filename.concat Feature.root (Feature.directory chapter))
             "README.md")
          (fun channel ->
            output_string channel
              (Feature.chapter_readme ~known chapter cases records)))
    chapters;
  let path = Filename.concat Feature.root "README.md" in
  Out_channel.with_open_bin path (fun channel ->
      output_string channel
        "# Owned feature cases\n\n\
         Each chapter directory transcribes one page of the Agda user manual's\n\
         language reference as owned conformance cases. The case format, the \
         oracle,\n\
         and the parity gate are described in [the fixtures \
         README](../../README.md).\n\n\
         This file is generated by `./x feature-matrix` from the case headers, \
         the\n\
         outcome snapshots in `.x/fixtures/.snap/feature_*.snap`, and\n\
         `.x/fixtures/feature_known_wrong_acceptances.txt`. Do not edit it by \
         hand.\n\n\
         Agda's columns are pinned Agda 2.8.0's expected results, which `./x \
         oracle`\n\
         confirms. Ag2O's columns are the recorded outcomes of `ag2o check`. \
         Rejected\n\
         correctly means that Ag2O rejected a case that Agda rejects; wrong \
         means that\n\
         Ag2O rejected with an ordinary diagnostic a case that Agda accepts. An\n\
         unlisted wrong acceptance fails the parity gate, so it never appears \
         here.\n\n";
      output_string channel (Feature.matrix ~known chapters));
  if updated <> readme then
    Out_channel.with_open_bin "README.md" (fun channel ->
        output_string channel updated);
  Printf.printf
    "feature matrix: %d cases written to %s, chapter READMEs and README.md\n"
    (List.length cases) path
