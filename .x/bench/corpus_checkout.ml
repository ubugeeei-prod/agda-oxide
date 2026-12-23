(* The pinned library trees that a collection reads: which of their files are
   checked, and whether a tree still is the one that the manifest pins. *)

(* Seconds that every child has, whether it queries a tree or checks a file. *)
let timeout = 30.

let command ?input arguments =
  let result =
    Exec.run ?input ~timeout ~max_output:(4 * 1024 * 1024) arguments
  in
  if result.status <> Exec.Exited 0 then
    failwith
      (String.concat " " arguments ^ " failed: " ^ String.trim result.stderr);
  result.stdout

let git arguments = command ("git" :: arguments)

let digest ?input path =
  let output = command ?input [ "sha256sum"; "--"; path ] in
  if String.length output < 64 then failwith ("invalid digest: " ^ path);
  let sha = String.sub output 0 64 in
  if not (Manifest.object_id sha) then failwith ("invalid digest: " ^ path);
  sha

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
                      (fun root ->
                        root = "." || Exec.within ~directory:root file)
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

(* Rewriting is infective. The root importing a library that enables it
   must opt in too, including when library discovery is disabled. Do not
   forward arbitrary Agda options to the Ag2O command line. *)
let checker_arguments ~libraries (fixture : Manifest.fixture) =
  [ "check"; "--diagnostics"; "compact" ]
  @ (if libraries then [] else [ "--no-libraries" ])
  @ (if List.mem "--rewriting" fixture.flags then [ "--rewriting" ] else [])
  @ List.concat_map
      (fun path -> [ "--include"; path ])
      fixture.coverage_includes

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
               (fun (fixture : Manifest.fixture) ->
                 Exec.within ~directory:fixture.path path)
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
        (fixture, files, checker_arguments ~libraries fixture))
      selected
  in
  (checkouts, plans)
