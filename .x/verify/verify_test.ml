let describe, require, equal_string = Test.(describe, require, equal_string)
let fail, contains = Test.(fail, contains)

let self, environment, with_specifications =
  Verification_inputs_test.(self, environment, with_specifications)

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

let with_dependency_reports checker action =
  Exec.with_directory (fun directory ->
      Unix.symlink self (Filename.concat directory "dune");
      Exec.in_directory directory (fun () ->
          Unix.mkdir "lib" 0o700;
          Unix.mkdir "agda-oxide" 0o700;
          action (fun mode code ->
              Verification_inputs_test.run_with_exit checker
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

let () =
  mock_child ();
  match Array.to_list Sys.argv with
  | [ _; executable ] ->
      let checker = Exec.absolute executable in
      let run_with_exit = Verification_inputs_test.run_with_exit checker in
      let with_dependency_reports = with_dependency_reports checker in
      describe "verify" @@ fun it ->
      it "should ensure that CLI failures remain distinct" (fun () ->
          ignore (run_with_exit 0 [ "--help" ]);
          ignore (run_with_exit 2 [ "unknown_action" ]);
          with_specifications (fun _ ->
              ignore
                (run_with_exit 1
                   [ "proofs"; "--agda"; "/nonexistent/agx_test_agda" ])));
      Oracle_test.register checker it;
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
      it "should lint the reachability of the test modules" (fun () ->
          with_specifications (fun _ ->
              Unix.mkdir "lib" 0o700;
              require
                (not
                   (contains (run_with_exit 0 [ "check-rules" ]).stdout
                      "test-modules"))
                "a workspace without test stanzas needs no rule";
              Exec.write_file ".x/dune"
                "(test (name x_test) (modules x_test y_test))";
              Exec.write_file ".x/y_test.ml" "let register it = it\n";
              let rules = (run_with_exit 0 [ "check-rules" ]).stdout in
              List.iter
                (fun part -> require (contains rules part) rules)
                [
                  "verify.exe} test-modules";
                  "\"../.x/dune\"";
                  "\"../.x/y_test.ml\"";
                ];
              let result = run_with_exit 1 [ "test-modules" ] in
              require
                (contains result.stderr ".x/dune: test x_test never runs y_test")
                result.stderr;
              Exec.write_file ".x/x_test.ml" "let () = Y_test.register ()\n";
              ignore (run_with_exit 0 [ "test-modules" ])));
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
                  "agda-oxide/semantics/elab/scope";
                ];
              let root = "agda-oxide/bin/agx.ml" in
              let lsp = "agda-oxide/lsp/lsp.ml" in
              let elab =
                "agda-oxide/semantics/elab/scope/session_entities.ml"
              in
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
      Verification_inputs_test.register checker it;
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
