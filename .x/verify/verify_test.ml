let describe, require, equal_string = Test.(describe, require, equal_string)
let fail, contains = Test.(fail, contains)
let self = Exec.absolute Sys.executable_name

let meet_other_proof trace =
  let name = Filename.basename Sys.argv.(Array.length Sys.argv - 1) in
  let marker file = trace ^ "." ^ file in
  let peer = if name = "x.agda" then "lex.agda" else "x.agda" in
  Out_channel.with_open_bin (marker name) (fun _ -> ());
  let deadline = Unix.gettimeofday () +. 5. in
  while not (Sys.file_exists (marker peer)) do
    if Unix.gettimeofday () >= deadline then (
      prerr_endline "the other proof did not start";
      exit 9);
    Unix.sleepf 0.01
  done

let oracle_source () =
  if Sys.argv.(1) = "--numeric-version" then (
    print_endline "2.8.0";
    exit 0);
  Array.find_opt (fun arg -> Filename.check_suffix arg ".agda") Sys.argv
  |> Option.get

let mock_child () =
  match (Sys.getenv_opt "AGX_VERIFY_MOCK", Filename.basename Sys.argv.(0)) with
  | Some mode, "cargo" ->
      prerr_endline
        (if mode = "cargo_error" then "package download failed"
         else "Downloading crates ...");
      print_endline "{\"packages\":[]}";
      exit (if mode = "cargo_error" then 9 else 0)
  | Some "imports", "agda" ->
      let source = oracle_source () in
      let root = Filename.dirname (Filename.dirname source) in
      let read relative =
        In_channel.with_open_bin
          (Filename.concat root relative)
          In_channel.input_all
      in
      equal_string ~expected:"module Subject where\n"
        (read "Succeed/Subject.agda");
      equal_string ~expected:"module Base where\r\n" (read "Common/Base.agda");
      require
        (not (Sys.file_exists (Filename.concat root "Common/Other.agda")))
        "copied an undeclared import";
      exit 0
  | ( Some
        (("grouped" | "wrong_summary" | "wrong_subject" | "missing_subject") as
         mode),
      "agda" ) ->
      let source = oracle_source () in
      let code =
        if mode = "wrong_summary" then "UnequalTerms" else "UnsolvedConstraints"
      in
      Printf.printf "error: [%s]\nUnsolved constraints.\n\n" code;
      let subject =
        if mode = "wrong_subject" then
          Filename.concat (Filename.dirname source) "Helper.agda"
        else source
      in
      if mode <> "missing_subject" then
        Printf.printf "%s:14.7-18: error: [UnsolvedMetaVariables]\n" subject;
      exit 42
  | ( Some
        (( "warnings" | "missing_warning" | "import_warning" | "wrong_warning"
         | "wrong_position" ) as mode),
      "agda" ) ->
      let source = oracle_source () in
      Printf.printf "%s:1.1-4: warning: -W[no]EmptyField\n" source;
      (match mode with
      | "warnings" ->
          Printf.eprintf "%s:2.1-4: warning: -W[no]EmptyGeneralize\n" source
      | "import_warning" ->
          Printf.printf "%s:2.1-4: warning: -W[no]EmptyGeneralize\n"
            (Filename.concat (Filename.dirname source) "Helper.agda")
      | "wrong_warning" ->
          Printf.printf "%s:2.1-4: warning: -W[no]EmptyGeneralizeExtra\n" source
      | "wrong_position" ->
          Printf.printf "%s:2.10-14: warning: -W[no]EmptyGeneralize\n" source
      | _ -> ());
      exit 0
  | Some mode, "agda" ->
      (match Sys.getenv_opt "AGX_VERIFY_TRACE" with
      | None -> ()
      | Some path ->
          if mode = "proof_parallel" then meet_other_proof path;
          let channel =
            open_out_gen [ Open_creat; Open_append; Open_text ] 0o600 path
          in
          Fun.protect
            ~finally:(fun () -> close_out channel)
            (fun () ->
              Array.iter
                (fun arg -> output_string channel (arg ^ "\n"))
                Sys.argv));
      Array.iter print_endline Sys.argv;
      exit 0
  | Some mode, "dune" ->
      print_endline
        (match mode with
        | "allowed" ->
            "(default ((external_deps ((unix required) (runtime_events \
             required) (agx-text-source required) (agx-syntax.lex \
             required)))))"
        | "malformed" -> "(default (external_deps ("
        | "layer" -> "(default ((external_deps ((agx-specific required)))))"
        | "test_only" ->
            "(default ((tests ((names (t)) (external_deps ((qcheck-core \
             required)))))))"
        | "test_only_in_library" ->
            "(default ((library ((name l) (external_deps ((qcheck-core \
             required)))))))"
        | _ -> (
            match String.split_on_char ':' mode with
            | [ "compiler"; directory ] ->
                Printf.sprintf
                  "(default ((library ((source_dir %s) (external_deps \
                   ((compiler-libs.common required)))))))"
                  directory
            | [ (("executables" | "tests") as stanza); directory; library ] ->
                Printf.sprintf
                  "(default ((%s ((source_dir %s) (external_deps ()) \
                   (internal_deps ((%s required)))))))"
                  stanza directory library
            | _ -> "(default ((external_deps ((third_party required)))))"));
      exit 0
  | _ -> ()

let checker = ref ""

let run_with_exit ?environment code arguments =
  let result = Exec.run ?environment (!checker :: arguments) in
  require
    (result.status = Exec.Exited code)
    (Printf.sprintf "expected exit %d: %s%s" code result.stdout result.stderr);
  result

let environment ?(proof_jobs = 2) directory mode =
  Exec.environment_with
    [
      ("PATH", Some directory);
      ("AGX_VERIFY_MOCK", Some mode);
      ("AGX_VERIFY_TRACE", Some (Filename.concat directory "trace.log"));
      ("AGX_PROOF_JOBS", Some (string_of_int proof_jobs));
    ]

let with_upstream_oracle ~suite ~inventory row action =
  Exec.with_directory (fun directory ->
      let agda = Filename.concat directory "agda" in
      Unix.symlink self agda;
      Exec.in_directory directory (fun () ->
          let root = ".x/fixtures" in
          let source = "test/" ^ suite ^ "/Subject.agda" in
          let checkout = root ^ "/git/agda" in
          List.iter
            (fun path -> Unix.mkdir path 0o700)
            [
              ".x";
              root;
              root ^ "/git";
              checkout;
              checkout ^ "/test";
              Filename.dirname (checkout ^ "/" ^ source);
            ];
          let write path body =
            Out_channel.with_open_bin path (fun channel ->
                output_string channel body)
          in
          write (checkout ^ "/" ^ source) "module Subject where\n";
          write (root ^ "/manifest.json")
            (Printf.sprintf
               {|{"schema":1,"fixtures":[{"name":"agda","path":".x/fixtures/git/agda","release":"v2.8.0","revision":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","oracle_version":"2.8.0","notices":{"LICENSE":"digest"},"entrypoints":[%S],"include":[],"flags":[],"coverage_roots":["test"]}]}|}
               source);
          write (root ^ "/upstream_" ^ inventory ^ ".tsv") row;
          action (fun mode code ->
              run_with_exit
                ~environment:(environment directory mode)
                code
                [ "oracle"; "--upstream-" ^ inventory; "--agda"; agda ])))

let with_dependency_reports action =
  Exec.with_directory (fun directory ->
      Unix.symlink self (Filename.concat directory "dune");
      Exec.in_directory directory (fun () ->
          Unix.mkdir "lib" 0o700;
          Unix.mkdir "agda-oxide" 0o700;
          action (fun mode code ->
              run_with_exit
                ~environment:(environment directory mode)
                code [ "dependencies" ])))

let library ?dependency path name =
  let libraries =
    match dependency with
    | Some name -> " (libraries " ^ name ^ ")"
    | None -> ""
  in
  Out_channel.with_open_bin path (fun channel ->
      Printf.fprintf channel "(library (name example) (public_name %s)%s)\n"
        name libraries)

let with_specifications ?(additional = []) action =
  Exec.with_directory (fun directory ->
      Exec.in_directory directory (fun () ->
          List.iter
            (fun path -> Unix.mkdir path 0o700)
            [ "agda-oxide"; "agda-oxide/syntax"; "agda-oxide/syntax/lex"; ".x" ];
          let write path text =
            Out_channel.with_open_bin path (fun channel ->
                output_string channel text)
          in
          List.iter
            (fun base ->
              write (base ^ ".ml") "";
              write (base ^ "_test.ml") "";
              write (base ^ ".agda") "{-# OPTIONS --safe --without-K #-}\n")
            ([ "agda-oxide/syntax/lex/lex"; ".x/x" ] @ additional);
          action directory))

let () =
  mock_child ();
  match Array.to_list Sys.argv with
  | [ _; executable ] ->
      checker := Exec.absolute executable;
      describe "verify" @@ fun it ->
      it "should ensure that CLI failures remain distinct" (fun () ->
          ignore (run_with_exit 0 [ "--help" ]);
          ignore (run_with_exit 2 [ "unknown_action" ]);
          with_specifications (fun _ ->
              ignore
                (run_with_exit 1
                   [ "proofs"; "--agda"; "/nonexistent/agx_test_agda" ])));
      it "should declare each upstream case dependency as a Dune input"
        (fun () ->
          Exec.with_directory (fun directory ->
              Exec.in_directory directory (fun () ->
                  Unix.mkdir ".x" 0o700;
                  Unix.mkdir ".x/fixtures" 0o700;
                  let write dependencies =
                    Out_channel.with_open_bin
                      ".x/fixtures/upstream_rejected.tsv" (fun channel ->
                        Printf.fprintf channel
                          "Subject.agda\tUnequalTerms\ttyping: mismatch\t%s\n"
                          dependencies)
                  in
                  let generate code =
                    run_with_exit code [ "upstream-rejected-rules" ]
                  in
                  write "Common/Base.agda,Fail/Imports/Helper.agda";
                  let result = generate 0 in
                  require
                    (contains result.stdout
                       "(deps (sandbox always) \
                        ../git/agda/test/Common/Base.agda \
                        ../git/agda/test/Fail/Imports/Helper.agda)"
                    && contains result.stdout
                         "%{dep:../git/agda/test/Fail/Subject.agda}"
                    && contains result.stdout {|reject "typing: mismatch"|})
                    result.stdout;
                  Out_channel.with_open_bin ".x/fixtures/upstream_accepted.tsv"
                    (fun channel ->
                      output_string channel
                        "Subject.agda\tCommon/Base.agda,Succeed/Helper.agda\tEmptyField,EmptyGeneralize@2:1\n");
                  List.iter
                    (fun path -> Unix.mkdir (".x/fixtures/" ^ path) 0o700)
                    [
                      "git";
                      "git/agda";
                      "git/agda/test";
                      "git/agda/test/Succeed";
                    ];
                  Out_channel.with_open_bin
                    ".x/fixtures/git/agda/test/Succeed/Subject.flags"
                    (fun channel -> output_string channel "--safe\n");
                  let result = run_with_exit 0 [ "upstream-accepted-rules" ] in
                  require
                    (contains result.stdout
                       "(deps (sandbox always) \
                        ../git/agda/test/Common/Base.agda \
                        ../git/agda/test/Succeed/Helper.agda)"
                    && contains result.stdout
                         "%{dep:../git/agda/test/Succeed/Subject.agda}"
                    && contains result.stdout
                         "%{dep:../git/agda/test/Succeed/Subject.flags}"
                    && contains result.stdout
                         {|accept "EmptyField" "EmptyGeneralize@2:1"|})
                    result.stdout;
                  List.iter
                    (fun (dependencies, expected) ->
                      write dependencies;
                      let result = generate 1 in
                      require (contains result.stderr expected) result.stderr)
                    [
                      ("../Other.agda", "expected relative Agda paths");
                      ( "Common/Base.agda\tExtra.agda",
                        "expected at most one dependency column" );
                      ("Fail/Subject.agda", "duplicate source or dependency");
                      ( "Common/Base.agda,Common/Base.agda",
                        "duplicate source or dependency" );
                    ])));
      it "should identify the inventory line of a repeated source" (fun () ->
          with_upstream_oracle ~suite:"Succeed" ~inventory:"accepted"
            "# An inventory\nSubject.agda\n\nSubject.agda\tCommon/Base.agda\n"
            (fun verify ->
              let result = verify "imports" 1 in
              require
                (contains result.stderr
                   "upstream_accepted.tsv:4: duplicate case Subject.agda")
                result.stderr));
      it "should copy only declared oracle inputs at their relative paths"
        (fun () ->
          with_upstream_oracle ~suite:"Succeed" ~inventory:"accepted"
            "Subject.agda\tCommon/Base.agda\n" (fun verify ->
              let common = ".x/fixtures/git/agda/test/Common" in
              Unix.mkdir common 0o700;
              Out_channel.with_open_bin (common ^ "/Base.agda") (fun channel ->
                  output_string channel "module Base where\r\n");
              Out_channel.with_open_bin (common ^ "/Other.agda") (fun _ -> ());
              ignore (verify "imports" 0)));
      it "should require a grouped error to end in the selected source"
        (fun () ->
          with_upstream_oracle ~suite:"Fail" ~inventory:"rejected"
            "Subject.agda\tUnsolvedConstraints,UnsolvedMetaVariables\t@14:7: \
             typing: unsolved metavariable\n" (fun verify ->
              ignore (verify "grouped" 0);
              List.iter
                (fun mode ->
                  let result = verify mode 1 in
                  require
                    (contains result.stderr
                       "error: [UnsolvedConstraints] followed by error: \
                        [UnsolvedMetaVariables] in the selected source")
                    result.stderr)
                [ "wrong_summary"; "wrong_subject"; "missing_subject" ]));
      it "should match a rejection consisting only of unlocated errors"
        (fun () ->
          with_upstream_oracle ~suite:"Fail" ~inventory:"rejected"
            "Subject.agda\tUnsolvedConstraints@unlocated\ttyping: Cannot solve \
             size constraints\n" (fun verify ->
              ignore (verify "missing_subject" 0);
              let result = verify "grouped" 1 in
              require
                (contains result.stderr
                   "expected Agda exit 42 with error: [UnsolvedConstraints]")
                result.stderr));
      it "should reject a malformed warning among valid expectations" (fun () ->
          List.iter
            (fun invalid ->
              let row =
                Printf.sprintf
                  "Subject.agda\t\tEmptyField,%s,EmptyGeneralize@2:1\n" invalid
              in
              with_upstream_oracle ~suite:"Succeed" ~inventory:"accepted" row
                (fun verify ->
                  let result = verify "warnings" 1 in
                  require
                    (contains result.stderr
                       "upstream_accepted.tsv:1: expected optional dependencies")
                    result.stderr))
            [ ""; "A.B"; "EmptyField@0:1"; "EmptyField@1:0"; "EmptyField@2" ]);
      it "should require each selected warning in the accepted source"
        (fun () ->
          with_upstream_oracle ~suite:"Succeed" ~inventory:"accepted"
            "Subject.agda\t\tEmptyField,EmptyGeneralize@2:1\n" (fun verify ->
              ignore (verify "warnings" 0);
              List.iter
                (fun mode ->
                  let result = verify mode 1 in
                  require
                    (contains result.stderr
                       "expected Agda warning EmptyGeneralize@2:1 in the \
                        selected source")
                    result.stderr)
                [
                  "missing_warning";
                  "import_warning";
                  "wrong_warning";
                  "wrong_position";
                ]));
      it "should distinguish namespace opens from qualified OxCaml selections"
        (fun () ->
          with_specifications (fun _ ->
              let audit path source code =
                Out_channel.with_open_bin path (fun channel ->
                    output_string channel source);
                let result = run_with_exit code [ "import-audit"; path ] in
                if code = 1 then
                  require
                    (contains result.stderr (path ^ ":2:")
                    && contains result.stderr "qualify names")
                    result.stderr
              in
              audit ".x/x_test.ml"
                {|(* open Unsafe *)
let a, b = A.B.(a, b)
let f x = (A.(f x))
let example = "let open M in example"
let agda = {agda|open import Agda.Builtin.Nat|agda}
|}
                0;
              audit ".x/x.mli" "val x : M.(t * u)" 0;
              List.iter
                (fun text -> audit ".x/x.ml" ("\n" ^ text) 1)
                [
                  "open A";
                  "module X = struct open! B end";
                  "let f x = let open (* selected *) M in g x";
                  "let a = M.(let open! B in x)";
                  "let x = let open F(M) in v";
                ];
              audit ".x/x.mli"
                "(* a signature *)\nmodule type S = sig open A end" 1));
      it "should require using on each Agda open even in a telescope" (fun () ->
          with_specifications (fun _ ->
              let path = ".x/x.agda" in
              let audit text code =
                Out_channel.with_open_bin path (fun channel ->
                    output_string channel ("module x where\n" ^ text ^ "\n"));
                let result = run_with_exit code [ "import-audit"; path ] in
                if code = 1 then
                  require
                    (contains result.stderr (path ^ ":2:")
                    && contains result.stderr "explicit using")
                    result.stderr
              in
              audit
                {|import A
open import B public
  using (x; module M)
open C 256 renaming (a to b) using ()
open module D = E using (y)
module T (let open F using (value)) where
  text = "open G"
  -- open import A
  {- open B {- open D -} -}|}
                0;
              List.iter
                (fun text -> audit text 1)
                [
                  "open M";
                  "open import A public";
                  "open B renaming (x to y)";
                  "open C hiding (x)";
                  "open D -- using ()\nopen E using (x)";
                  "open M\nimport N using (x)";
                  "open module Alias = M";
                  "module T (let open F) where";
                  "open M (let open N using (x) in x)";
                  "open M (let open N in x) using ()";
                ]));
      it "should lint authored tests, tooling and proofs outside fixture inputs"
        (fun () ->
          with_specifications (fun _ ->
              List.iter
                (fun path -> Unix.mkdir path 0o700)
                [ "lib"; "web"; ".x/fixtures"; ".x/fixtures/git" ];
              List.iter
                (fun path -> Out_channel.with_open_bin path ignore)
                [
                  ".x/x.mli";
                  "web/worker.ml";
                  ".x/fixtures/check_test.ml";
                  ".x/fixtures/git/example.ml";
                  ".x/fixtures/git/example.agda";
                ];
              let rules = (run_with_exit 0 [ "check-rules" ]).stdout in
              List.iter
                (fun source -> require (contains rules source) rules)
                [
                  "import-audit";
                  "web/worker.ml";
                  ".x/x_test.ml";
                  ".x/x.mli";
                  ".x/fixtures/check_test.ml";
                  ".x/x.agda";
                ];
              require (not (contains rules ".x/fixtures/git/")) rules));
      it "should allow process handles only at the production root" (fun () ->
          with_specifications (fun _ ->
              Unix.mkdir "lib" 0o700;
              Unix.mkdir "agda-oxide/bin" 0o700;
              let leaf = "agda-oxide/syntax/lex/lex.ml" in
              let write path text =
                Out_channel.with_open_bin path (fun channel ->
                    output_string channel text)
              in
              let effect_definition =
                "type _ Effect.t += Read : string Effect.t\n"
              in
              write "agda-oxide/bin/agx.ml" "let read () = input_char stdin\n";
              write "agda-oxide/bin/cli_io.ml" effect_definition;
              write "agda-oxide/syntax/lex/lex_test.ml"
                "let mock () = Unix.getenv \"test\"\n";
              write leaf
                ("let name path = Printf.sprintf \"%s\" (Filename.basename path)\n"
               ^ "let literal = \"Unix.getcwd\"\n"
               ^ "let sample state = Random.State.bits state\n");
              ignore (run_with_exit 0 [ "io-boundaries" ]);
              let refuses path source operation =
                write path source;
                let result = run_with_exit 1 [ "io-boundaries" ] in
                require
                  (contains result.stderr (path ^ ":1:"))
                  ("missing source location: " ^ result.stderr);
                require
                  (contains result.stderr
                     (operation ^ " belongs at the production I/O boundary"))
                  ("missing rejected operation: " ^ result.stderr);
                write path ""
              in
              List.iter
                (fun (source, operation) -> refuses leaf source operation)
                [
                  ("let get = Stdlib.Sys.getenv", "Stdlib.Sys.getenv");
                  ("module OS = Unix", "Unix");
                  ( "let f () = In_channel.input_all stdin",
                    "In_channel.input_all" );
                  ("let f () = print_endline \"text\"", "print_endline");
                  ("let f channel = flush channel", "flush");
                  ("let f = Random.bits", "Random.bits");
                  ( "let fresh = Random.State.make_self_init",
                    "Random.State.make_self_init" );
                  (effect_definition, "Effect.t");
                  ( "external f : unit -> unit = \"%perform\"",
                    "external %perform" );
                ];
              refuses "agda-oxide/syntax/lex/lex.mli"
                "val read : in_channel -> unit" "in_channel";
              refuses "agda-oxide/bin/ag2o.ml" "let p = Unix.getcwd ()"
                "Unix.getcwd";
              refuses "agda-oxide/bin/cli_io.ml" "let p = Unix.getcwd ()"
                "Unix.getcwd"));
      it "should scope the unary entry operations to the Cranelift bridge"
        (fun () ->
          with_specifications (fun _ ->
              Unix.mkdir "lib" 0o700;
              Unix.mkdir "lib/cranelift" 0o700;
              let bridge = "lib/cranelift/cranelift.ml" in
              let write path names =
                Out_channel.with_open_bin path (fun channel ->
                    List.iteri
                      (fun i name ->
                        Printf.fprintf channel
                          "external f%d : int -> int = %S\n" i name)
                      names)
              in
              let names =
                [
                  "agx_cranelift_unary";
                  "agx_cranelift_unary_call";
                  "agx_cranelift_unary_size";
                ]
              in
              write bridge names;
              ignore (run_with_exit 0 [ "io-boundaries" ]);
              let refuses path name =
                write path [ name ];
                let result = run_with_exit 1 [ "io-boundaries" ] in
                require
                  (contains result.stderr
                     ("external " ^ name
                    ^ " belongs at the production I/O boundary"))
                  result.stderr
              in
              refuses bridge "agx_cranelift_unary_other";
              write bridge names;
              List.iter (refuses "lib/cranelift/other.ml") names));
      it "should keep framing at the root and callbacks out of retained state"
        (fun () ->
          with_specifications (fun _ ->
              Unix.mkdir "lib" 0o700;
              List.iter
                (fun path -> Unix.mkdir path 0o700)
                [
                  "agda-oxide/bin";
                  "agda-oxide/lsp";
                  "agda-oxide/semantics";
                  "agda-oxide/semantics/elab";
                ];
              let root = "agda-oxide/bin/agx.ml" in
              let lsp = "agda-oxide/lsp/lsp.ml" in
              let elab = "agda-oxide/semantics/elab/session.ml" in
              let lsp_state =
                "type t = { pending : string list }\n\
                 let run next = next ()\n\
                 let reply = Json_rpc.response\n"
              in
              let elab_state =
                "type session = { modules : int list }\n\
                 type invocation = { load : string -> int }\n"
              in
              let write path text =
                Out_channel.with_open_bin path (fun channel ->
                    output_string channel text)
              in
              let check path text problem =
                write path text;
                let result = run_with_exit 1 [ "io-boundaries" ] in
                require
                  (contains result.stderr (path ^ ":"))
                  ("missing source location: " ^ result.stderr);
                require
                  (contains result.stderr problem)
                  ("missing boundary diagnostic: " ^ result.stderr);
                write path (if path = lsp then lsp_state else elab_state)
              in
              write root
                "let header = Json_rpc.frame_header\n\
                 let read = Json_rpc.read_length\n";
              write lsp lsp_state;
              write elab elab_state;
              ignore (run_with_exit 0 [ "io-boundaries" ]);
              check lsp "let read = Json_rpc.read_length"
                "Json_rpc.read_length belongs at the production I/O boundary";
              check lsp "module Rpc = Json_rpc"
                "Json_rpc belongs at the production I/O boundary";
              check lsp "type t = { send : (string -> unit) option }"
                "retained state t cannot store a callback";
              check elab "type session = { load : Check.loader }"
                "retained state session cannot store a callback";
              check elab
                "type callback = string -> unit\n\
                 type holder = { read : callback option }\n\
                 type session = { retained : holder }"
                "retained state session cannot store a callback"));
      it "should ensure that dependency reports fail closed" (fun () ->
          with_dependency_reports (fun report ->
              library "lib/dune" "agx-text-source";
              library "agda-oxide/dune" "agx-syntax.lex";
              List.iter
                (fun (mode, code) -> ignore (report mode code))
                [
                  ("third_party", 1);
                  ("allowed", 0);
                  ("malformed", 1);
                  ("test_only", 0);
                  ("test_only_in_library", 1);
                ]));
      it "should allow compiler libraries only in development directories"
        (fun () ->
          with_dependency_reports (fun report ->
              let check code path = ignore (report ("compiler:" ^ path) code) in
              List.iter (check 0)
                [
                  ".x";
                  ".x/mutate";
                  "lib/test";
                  "lib/mutate";
                  "lib/bench";
                  "lib/exec/child";
                ];
              List.iter (check 1)
                [
                  ".xample";
                  "vendor/.x";
                  "lib/testament";
                  "lib/mutate_more";
                  "lib/benchmarks";
                  "lib/executable";
                  "lib/test/../text";
                ]));
      it "should keep development libraries out of production dependencies"
        (fun () ->
          with_dependency_reports (fun report ->
              List.iter
                (fun name ->
                  let directory = "lib/" ^ name in
                  let name = "agx-" ^ name in
                  Unix.mkdir directory 0o700;
                  library (directory ^ "/dune") name;
                  ignore (report ("executables:agda-oxide/bin:" ^ name) 1);
                  ignore (report ("executables:lib/text:" ^ name) 1);
                  ignore (report ("executables:.x:" ^ name) 0);
                  ignore (report ("tests:agda-oxide/bin:" ^ name) 0);
                  library ~dependency:name "lib/dune" "agx-generic";
                  let result = report ("executables:.x:" ^ name) 1 in
                  require
                    (contains result.stderr "forbidden library direction")
                    "the authored library dependency crossed the boundary";
                  Sys.remove "lib/dune")
                [ "test"; "mutate"; "bench"; "exec" ]));
      it "should self-check safe specifications with every evaluator" (fun () ->
          with_specifications (fun _ ->
              Unix.mkdir "lib" 0o700;
              let rules = (run_with_exit 0 [ "check-rules" ]).stdout in
              List.iter
                (fun path -> require (contains rules path) ("missing " ^ path))
                [ "../.x/x.agda"; "../agda-oxide/syntax/lex/lex.agda" ];
              List.iter
                (fun mode ->
                  let check =
                    "%{exe:../agda-oxide/bin/ag2o.exe} check --safe \
                     --eval-mode " ^ mode ^ " %{sources}"
                  in
                  require (contains rules check) ("missing " ^ check))
                [ "reference"; "cached"; "native"; "projection" ]));
      it "should ensure that proof discovery includes the processor" (fun () ->
          with_specifications (fun directory ->
              let agda = Filename.concat directory "agda" in
              Unix.symlink self agda;
              ignore
                (run_with_exit
                   ~environment:(environment directory "allowed")
                   0
                   [ "proofs"; "--agda"; agda ]);
              let invoked =
                In_channel.with_open_bin
                  (Filename.concat directory "trace.log")
                  In_channel.input_all
              in
              equal_string ~expected:".x/x.agda\nagda-oxide/syntax/lex/lex.agda"
                (String.split_on_char '\n' invoked
                |> List.filter (fun path -> Filename.check_suffix path ".agda")
                |> List.sort String.compare |> String.concat "\n")));
      it "should check proof directories concurrently" (fun () ->
          with_specifications (fun directory ->
              let agda = Filename.concat directory "agda" in
              Unix.symlink self agda;
              let result =
                run_with_exit
                  ~environment:(environment directory "proof_parallel")
                  0
                  [ "proofs"; "--agda"; agda ]
              in
              require
                (contains result.stdout "2 safe specifications")
                "the summary did not report both completed proofs"));
      it "should finish a proof directory before admitting another" (fun () ->
          with_specifications
            ~additional:[ "agda-oxide/syntax/lex/lex_sibling" ]
            (fun directory ->
              let agda = Filename.concat directory "agda" in
              Unix.symlink self agda;
              ignore
                (run_with_exit
                   ~environment:(environment ~proof_jobs:1 directory "allowed")
                   0
                   [ "proofs"; "--no-cache"; "--agda"; agda ]);
              let paths =
                In_channel.with_open_bin
                  (Filename.concat directory "trace.log")
                  In_channel.input_lines
                |> List.filter (fun path -> Filename.check_suffix path ".agda")
              in
              Test.assert_eq
                ~expected:
                  [
                    "agda-oxide/syntax/lex/lex.agda";
                    "agda-oxide/syntax/lex/lex_sibling.agda";
                    ".x/x.agda";
                  ]
                paths));
      it "should reuse unchanged proofs and recheck an edited directory"
        (fun () ->
          with_specifications (fun directory ->
              let agda = Filename.concat directory "agda" in
              Unix.symlink self agda;
              let trace = Filename.concat directory "trace.log" in
              let checked () =
                let paths =
                  if Sys.file_exists trace then
                    In_channel.with_open_bin trace In_channel.input_all
                    |> String.split_on_char '\n'
                    |> List.filter (fun path ->
                           Filename.check_suffix path ".agda")
                  else []
                in
                if Sys.file_exists trace then Sys.remove trace;
                List.sort String.compare paths
              in
              let proofs flags =
                run_with_exit
                  ~environment:(environment directory "allowed")
                  0
                  ([ "proofs"; "--agda"; agda ] @ flags)
              in
              let both = [ ".x/x.agda"; "agda-oxide/syntax/lex/lex.agda" ] in
              ignore (proofs [ "--no-cache" ]);
              let arguments =
                In_channel.with_open_bin trace In_channel.input_lines
              in
              List.iter
                (fun flag ->
                  let flags = List.filter (String.equal flag) arguments in
                  Test.assert_eq ~expected:[ flag; flag ] flags)
                [
                  "--no-libraries";
                  "--ignore-interfaces";
                  "--safe";
                  "--without-K";
                  "--double-check";
                ];
              require (checked () = both) "uncached proofs did not run";
              ignore (proofs []);
              require
                (checked () = both)
                "the uncached run left reusable proof results";
              let result = proofs [] in
              require (checked () = []) "an unchanged proof was checked again";
              require
                (contains result.stdout "2 safe specifications · 2 unchanged")
                "the summary did not report the reused proofs";
              ignore (proofs [ "--full"; "--no-cache" ]);
              require (checked () = both) "forced proofs reused cached results";
              Out_channel.with_open_bin "agda-oxide/syntax/lex/lex.agda"
                (fun channel ->
                  output_string channel
                    "{-# OPTIONS --safe --without-K #-}\n-- edited\n");
              ignore (proofs []);
              require
                (checked () = [ "agda-oxide/syntax/lex/lex.agda" ])
                "only the edited directory should be checked again"));
      it "should check the proof prelude and cover it in every stamp" (fun () ->
          with_specifications (fun directory ->
              let prelude = "lib/proof_prelude/proof_prelude.agda" in
              let write text =
                Out_channel.with_open_bin prelude (fun channel ->
                    output_string channel text)
              in
              Unix.mkdir "lib" 0o700;
              Unix.mkdir "lib/proof_prelude" 0o700;
              write "{-# OPTIONS --safe --without-K #-}\n";
              let rules = (run_with_exit 0 [ "check-rules" ]).stdout in
              require
                (contains rules ("../" ^ prelude))
                "missing prelude source";
              require
                (contains rules
                   "check --safe --include lib/proof_prelude --eval-mode \
                    reference")
                "missing prelude include";
              let agda = Filename.concat directory "agda" in
              Unix.symlink self agda;
              let trace = Filename.concat directory "trace.log" in
              let arguments () =
                let lines =
                  In_channel.with_open_bin trace In_channel.input_lines
                in
                Sys.remove trace;
                lines
              in
              let proofs () =
                ignore
                  (run_with_exit
                     ~environment:(environment directory "allowed")
                     0
                     [ "proofs"; "--agda"; agda ])
              in
              let sources lines =
                List.filter
                  (fun line -> Filename.check_suffix line ".agda")
                  lines
                |> List.sort String.compare
              in
              let all =
                [ ".x/x.agda"; "agda-oxide/syntax/lex/lex.agda"; prelude ]
              in
              proofs ();
              let first = arguments () in
              Test.assert_eq ~expected:all (sources first);
              (* Each of the three checks reads the prelude directory. *)
              Test.equal_int ~expected:3
                (List.length
                   (List.filter (String.equal "lib/proof_prelude") first));
              proofs ();
              require
                (not (Sys.file_exists trace))
                "an unchanged proof was checked again";
              write "{-# OPTIONS --safe --without-K #-}\n-- edited\n";
              proofs ();
              Test.assert_eq ~expected:all (sources (arguments ()))));
      it "should check every Agda library module with both checkers" (fun () ->
          with_specifications (fun directory ->
              let write path text =
                Out_channel.with_open_bin path (fun channel ->
                    output_string channel text)
              in
              List.iter
                (fun path -> Unix.mkdir path 0o700)
                [
                  "lib";
                  "lib/agda";
                  "lib/agda/prelude";
                  "lib/agda/prelude/prelude";
                  "lib/agda/markdown";
                  "lib/agda/markdown/markdown";
                ];
              write "lib/agda/README.md" "";
              write "lib/agda/prelude/prelude.agda-lib"
                "name: ag2o-prelude\ninclude: .\nflags: --safe\n";
              write "lib/agda/markdown/markdown.agda-lib"
                "name: ag2o-markdown\n\
                 depend: ag2o-prelude\n\
                 include: .\n\
                 flags: --safe\n";
              let prelude = "lib/agda/prelude/prelude/list.agda" in
              let markdown = "lib/agda/markdown/markdown/block.agda" in
              write prelude "module prelude.list where\n";
              write markdown "module markdown.block where\n";
              let rules = (run_with_exit 0 [ "check-rules" ]).stdout in
              List.iter
                (fun expected ->
                  require (contains rules expected) ("missing " ^ expected))
                [
                  "\"../" ^ markdown ^ "\"";
                  "\"../lib/agda/markdown/markdown.agda-lib\"";
                  "\"../lib/agda/prelude/prelude.agda-lib\"";
                  "check --safe --include lib/agda/prelude --eval-mode \
                   projection";
                ];
              let agda = Filename.concat directory "agda" in
              Unix.symlink self agda;
              let trace = Filename.concat directory "trace.log" in
              let proofs () =
                run_with_exit
                  ~environment:(environment directory "allowed")
                  0
                  [ "proofs"; "--agda"; agda ]
              in
              let result = proofs () in
              require
                (contains result.stdout
                   "2 safe specifications · 2 library modules")
                result.stdout;
              let arguments =
                In_channel.with_open_bin trace In_channel.input_lines
              in
              Sys.remove trace;
              List.iter
                (fun expected ->
                  require (List.mem expected arguments) ("missing " ^ expected))
                [
                  markdown;
                  prelude;
                  "--library=ag2o-markdown";
                  "--library=ag2o-prelude";
                  "--library-file=.tools/check_cache/agda_libraries";
                ];
              equal_string
                ~expected:
                  "lib/agda/markdown/markdown.agda-lib\n\
                   lib/agda/prelude/prelude.agda-lib\n"
                (Exec.read_file ".tools/check_cache/agda_libraries");
              ignore (proofs ());
              require
                (not (Sys.file_exists trace))
                "an unchanged library module was checked again";
              (* Editing a dependency's library file checks its dependents
                 again. *)
              write "lib/agda/prelude/prelude.agda-lib"
                "name: ag2o-prelude\ninclude: .\nflags: --safe --without-K\n";
              ignore (proofs ());
              let checked =
                In_channel.with_open_bin trace In_channel.input_lines
                |> List.filter (fun line -> Filename.check_suffix line ".agda")
                |> List.sort String.compare
              in
              Test.assert_eq ~expected:[ markdown; prelude ] checked;
              write "lib/agda/markdown/markdown.agda-lib"
                "name: ag2o-markdown\ndepend: ag2o-missing\ninclude: .\n";
              let result = run_with_exit 1 [ "check-rules" ] in
              require
                (contains result.stderr "flags must contain --safe")
                result.stderr));
      it "should ensure that generic libraries cannot depend on the processor"
        (fun () ->
          Exec.with_directory (fun directory ->
              Unix.mkdir (Filename.concat directory "lib") 0o700;
              Unix.mkdir (Filename.concat directory "agda-oxide") 0o700;
              let write path text =
                Out_channel.with_open_bin (Filename.concat directory path)
                  (fun channel -> output_string channel text)
              in
              write "lib/dune"
                "(library (name general) (public_name agx-general) (libraries \
                 agx-specific))";
              write "agda-oxide/dune"
                "(library (name specific) (public_name agx-specific))";
              Unix.symlink self (Filename.concat directory "dune");
              let result =
                Exec.in_directory directory (fun () ->
                    run_with_exit
                      ~environment:(environment directory "layer")
                      1 [ "dependencies" ])
              in
              require
                (contains result.stderr "forbidden library direction")
                "the library boundary was not enforced"));
      it "should ensure that Cargo filenames are scoped to the backend boundary"
        (fun () ->
          Exec.with_directory (fun directory ->
              Exec.in_directory directory (fun () ->
                  List.iter
                    (fun path -> Unix.mkdir path 0o700)
                    [
                      "agda-oxide";
                      "lib";
                      "lib/cranelift";
                      ".x";
                      ".x/fixtures";
                      ".x/fixtures/owned";
                    ];
                  let write path =
                    Out_channel.with_open_bin path (fun _ -> ())
                  in
                  write "lib/cranelift/Cargo.toml";
                  write "lib/cranelift/Cargo.lock";
                  ignore (run_with_exit 0 [ "naming" ]);
                  write "lib/Cargo.toml";
                  ignore (run_with_exit 1 [ "naming" ]))));
      it "should accept snake_case Agda library files and no other hyphens"
        (fun () ->
          Exec.with_directory (fun directory ->
              Exec.in_directory directory (fun () ->
                  List.iter
                    (fun path -> Unix.mkdir path 0o700)
                    [
                      "lib";
                      "lib/agda";
                      "lib/agda/markdown";
                      ".x";
                      ".x/fixtures";
                      ".x/fixtures/owned";
                    ];
                  let write path =
                    Out_channel.with_open_bin path (fun _ -> ())
                  in
                  write "lib/agda/markdown/markdown.agda-lib";
                  ignore (run_with_exit 0 [ "naming" ]);
                  List.iter
                    (fun path ->
                      write path;
                      let result = run_with_exit 1 [ "naming" ] in
                      require
                        (contains result.stderr ("unaligned filename: " ^ path))
                        result.stderr;
                      Sys.remove path)
                    [
                      "lib/agda/markdown/Markup.agda-lib";
                      "lib/agda/markdown/mark-down.agda-lib";
                      "lib/agda/markdown/mark-down.agda";
                    ])));
      it "should require snapshot baselines directly inside .snap" (fun () ->
          Exec.with_directory (fun directory ->
              Exec.in_directory directory (fun () ->
                  List.iter
                    (fun path -> Unix.mkdir path 0o700)
                    [
                      "lib";
                      "lib/.snap";
                      "lib/.snap/nested";
                      ".x";
                      ".x/fixtures";
                      ".x/fixtures/owned";
                    ];
                  let write path =
                    Out_channel.with_open_bin path (fun _ -> ())
                  in
                  write "lib/.snap/output.snap";
                  ignore (run_with_exit 0 [ "naming" ]);
                  List.iter
                    (fun path ->
                      write path;
                      let result = run_with_exit 1 [ "naming" ] in
                      require
                        (contains result.stderr
                           ("snapshot must be in .snap/: " ^ path))
                        result.stderr;
                      Sys.remove path)
                    [ "lib/output.snap"; "lib/.snap/nested/output.snap" ])));
      it
        "should ensure that Cargo JSON excludes progress and preserves failures"
        (fun () ->
          Exec.with_directory (fun directory ->
              Unix.symlink self (Filename.concat directory "cargo");
              Exec.in_directory directory (fun () ->
                  List.iter
                    (fun path -> Unix.mkdir path 0o700)
                    [ "lib"; "lib/cranelift" ];
                  Out_channel.with_open_bin "lib/cranelift/notices.md" (fun _ ->
                      ());
                  let result =
                    run_with_exit
                      ~environment:(environment directory "cargo_progress")
                      1 [ "licenses" ]
                  in
                  require
                    (contains result.stderr "expected one owned Cargo root")
                    "progress output corrupted Cargo's JSON";
                  let result =
                    run_with_exit
                      ~environment:(environment directory "cargo_error")
                      1 [ "licenses" ]
                  in
                  require
                    (contains result.stderr "package download failed")
                    "Cargo's failure diagnostic was lost")))
  | _ -> fail "verify_test expects the verifier executable"
