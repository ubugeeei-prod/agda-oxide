(* Dune rules for the fixture checks under .x/fixtures, generated from the
   case inventories. Each generator writes into a buffer, so a rejected
   inventory publishes no partial rules. *)

let ( let* ) = Result.bind

(* Map over a list until the first error. *)
let rec all = function
  | [] -> Ok []
  | Ok value :: rest ->
      let* rest = all rest in
      Ok (value :: rest)
  | (Error _ as error) :: _ -> error

let feature_outcome (case : Feature_case.case) =
  Filename.remove_extension
    (String.map (function '/' -> '.' | c -> c) case.path)
  ^ ".outcome"

let feature_case_rule buffer root (case : Feature_case.case) paths =
  Printf.bprintf buffer "(rule\n (targets %s)\n (deps\n  (sandbox always)"
    (feature_outcome case);
  List.iter (fun path -> Printf.bprintf buffer "\n  %s/%s" root path) paths;
  Printf.bprintf buffer
    ")\n\
    \ (action\n\
    \  (with-stdout-to\n\
    \   %%{null}\n\
    \   (run\n\
    \    %%{exe:../feature_test.exe}\n\
    \    case\n\
    \    %%{dep:../../../agda-oxide/bin/ag2o.exe}\n\
    \    %s\n\
    \    %s\n\
    \    %%{targets}))))\n\n"
    root case.path

let feature_chapter_rule buffer chapter chapter_cases =
  let directory = Feature_case.directory chapter in
  Printf.bprintf buffer
    "(rule\n\
    \ (alias %s)\n\
    \ (deps\n\
    \  (sandbox always)\n\
    \  (glob_files ../.snap/feature_%s.snap))\n\
    \ (action\n\
    \  (run\n\
    \   %%{exe:../feature_test.exe}\n\
    \   chapter\n\
    \   %s\n\
    \   %%{dep:../feature_known_wrong_acceptances.txt}"
    directory directory directory;
  List.iter
    (fun case -> Printf.bprintf buffer "\n   %%{dep:%s}" (feature_outcome case))
    chapter_cases;
  Printf.bprintf buffer
    ")))\n\n(rule\n (alias runtest)\n (deps (alias %s))\n (action (progn)))\n\n"
    directory

let feature cases =
  let root = "../owned/features" in
  let* dependencies =
    all (List.map (fun case -> Feature_case.dependencies cases case) cases)
  in
  let buffer = Buffer.create 65536 in
  List.iter2 (feature_case_rule buffer root) cases dependencies;
  List.iter
    (fun chapter ->
      match
        List.filter
          (fun (case : Feature_case.case) -> case.chapter == chapter)
          cases
      with
      | [] -> ()
      | chapter_cases -> feature_chapter_rule buffer chapter chapter_cases)
    Feature_case.chapters;
  Ok (Buffer.contents buffer)

let dump_kinds =
  [ ("lossless", "lossless"); ("semantic", "hir"); ("aot", "clif") ]

(* One fixture to dump: its snapshot group, its path below the owned
   fixtures, its include directories, and the sources it may import. *)
type dumped = {
  group : string;
  relative : string;
  includes : string list;
  dependencies : [ `Flat | `Below of string | `Files of string list ];
}

let feature_dumped cases (case : Feature_case.case) =
  let* paths = Feature_case.dependencies cases case in
  Ok
    {
      group = Feature_case.directory case.chapter;
      relative = "features/" ^ case.path;
      includes = [ "features" ];
      dependencies = `Files (List.map (fun path -> "features/" ^ path) paths);
    }

let owned_dumped relative =
  let directory = Filename.dirname relative in
  {
    group =
      (if directory = "." then "owned"
       else String.map (function '/' -> '_' | c -> c) directory);
    relative;
    includes = [ directory; "." ];
    dependencies = (if directory = "." then `Flat else `Below directory);
  }

let dump_rule buffer ~from_dumps fixture =
  let name = Filename.remove_extension (Filename.basename fixture.relative) in
  let snapshots =
    List.map
      (fun (kind, dump) ->
        (dump, Printf.sprintf "%s/%s/%s.snap" kind fixture.group name))
      dump_kinds
  in
  Printf.bprintf buffer "(rule\n (alias runtest)\n (deps\n  (sandbox always)";
  (match fixture.dependencies with
  | `Flat -> Printf.bprintf buffer "\n  (glob_files %s/*.agda)" from_dumps
  | `Below directory ->
      Printf.bprintf buffer "\n  (glob_files_rec %s/%s/*.agda)" from_dumps
        directory
  | `Files paths ->
      List.iter
        (fun path -> Printf.bprintf buffer "\n  %s/%s" from_dumps path)
        paths);
  List.iter
    (fun (_, snapshot) ->
      Printf.bprintf buffer "\n  (glob_files ../.snap/%s)" snapshot)
    snapshots;
  Buffer.add_string buffer ")\n (action\n  (concurrent";
  List.iter
    (fun (dump, snapshot) ->
      Printf.bprintf buffer
        "\n\
        \   (run\n\
        \    %%{exe:../dump_test.exe}\n\
        \    %s\n\
        \    %%{dep:../../../agda-oxide/bin/ag2o.exe}\n\
        \    %s\n\
        \    %s\n\
        \    %s\n\
        \    %s)"
        dump from_dumps fixture.relative
        (String.concat ":" fixture.includes)
        snapshot)
    snapshots;
  Buffer.add_string buffer ")))\n\n"

let dump ~features ~owned =
  let* features = all (List.map (feature_dumped features) features) in
  let buffer = Buffer.create 65536 in
  List.iter
    (dump_rule buffer ~from_dumps:"../owned")
    (features @ List.map owned_dumped owned);
  Ok (Buffer.contents buffer)

(* The snapshot group of a conformance case: the chapter of a playground
   example, or [owned]. *)
let javascript_case path =
  let name = Filename.remove_extension (Filename.basename path) in
  let directory = Filename.basename (Filename.dirname path) in
  let group =
    if String.starts_with ~prefix:".x/fixtures/owned/" path then "owned"
    else "playground_" ^ directory
  in
  (group, name)

let javascript paths =
  let buffer = Buffer.create 16384 in
  List.iter
    (fun path ->
      let group, name = javascript_case path in
      Printf.bprintf buffer
        "(rule\n\
        \ (alias runtest)\n\
        \ (deps\n\
        \  (sandbox always)\n\
        \  (glob_files ../.snap/javascript/%s/%s.snap))\n\
        \ (action\n\
        \  (run\n\
        \   %%{exe:../../../agda-oxide/js/js_emit_test.exe}\n\
        \   case\n\
        \   %%{dep:../../../%s}\n\
        \   %s/%s)))\n\n"
        group name path group name)
    paths;
  Buffer.contents buffer

let upstream_test_directory = "git/agda/test"

let upstream ~arguments cases =
  let root = "../" ^ upstream_test_directory in
  let path relative = root ^ "/" ^ relative in
  let dep relative = "%{dep:" ^ path relative ^ "}" in
  let buffer = Buffer.create 65536 in
  List.iter
    (fun (case : _ Upstream_case.t) ->
      let dependencies = String.concat " " (List.map path case.dependencies) in
      let flags = Option.fold ~none:"-" ~some:dep case.flags in
      Printf.bprintf buffer
        "(rule\n\
        \ (alias runtest)\n\
        \ (deps (sandbox always) %s)\n\
        \ (action\n\
        \  (run %%{exe:../check_outcome_test.exe} \
         %%{exe:../../../agda-oxide/bin/ag2o.exe}\n\
        \   %s\n\
        \   %s\n\
        \   %s%s)))\n\n"
        dependencies root (dep case.source) flags (arguments case.expected))
    cases;
  Buffer.contents buffer
