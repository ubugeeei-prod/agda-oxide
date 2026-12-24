let require, equal_string, equal_int, fail =
  Test.(require, equal_string, equal_int, fail)

let executable, fixtures, run_with_exit, containing, snapshot, write =
  Agx_process_test.
    (executable, fixtures, run_with_exit, containing, snapshot, write)

let register it =
  it "should show recoverable syntax and withhold rejected checked HIR"
    (fun () ->
      let malformed =
        run_with_exit ~input:"\255" 1
          [ "dump"; "lossless"; "--diagnostics"; "compact"; "-" ]
      in
      containing malformed.stdout "agx-ir lossless v1";
      containing malformed.stdout "concrete unavailable";
      containing malformed.stderr "lexical: invalid UTF-8";
      let incomplete =
        run_with_exit ~input:"U :" 1 [ "dump"; "lossless"; "-" ]
      in
      containing incomplete.stdout "agx-ir lossless v1";
      containing incomplete.stdout "concrete unavailable";
      containing incomplete.stderr "syntax";
      let unchecked =
        run_with_exit ~input:"bad : Set\nbad = Set\n" 1 [ "dump"; "hir"; "-" ]
      in
      equal_string ~expected:"" unchecked.stdout;
      containing unchecked.stderr "typing");
  it "should report a dump limit with no partial output" (fun () ->
      let identity = List.hd fixtures in
      List.iter
        (fun stage ->
          let bounded =
            run_with_exit 3 [ "dump"; stage; "--max-dump-bytes"; "1"; identity ]
          in
          equal_string ~expected:"" bounded.stdout;
          containing bounded.stderr "resource";
          ignore
            (run_with_exit 2
               [ "dump"; stage; "--max-dump-bytes"; "1048577"; identity ]);
          ignore (run_with_exit 2 [ "dump"; stage; identity; identity ]))
        [ "lossless"; "hir" ];
      let typing =
        run_with_exit 3 [ "dump"; "hir"; "--max-steps"; "0"; identity ]
      in
      equal_string ~expected:"" typing.stdout;
      let recovery =
        run_with_exit ~input:"\255" 3
          [ "dump"; "lossless"; "--max-dump-bytes"; "1"; "-" ]
      in
      equal_string ~expected:"" recovery.stdout;
      containing recovery.stderr "resource");
  it "should format, check formatting, and lint files" (fun () ->
      Exec.with_directory (fun directory ->
          let source = Filename.concat directory "style.agda" in
          write source "U : Set₁  \nU = Set  ";
          containing (run_with_exit 2 [ "fmt"; source; source ]).stderr
            "fmt writes one file to stdout; use --check for multiple files";
          ignore (run_with_exit 1 [ "fmt"; "--check"; source ]);
          containing (run_with_exit 1 [ "lint"; source ]).stderr
            "trailing whitespace";
          let formatted = (run_with_exit 0 [ "fmt"; source ]).stdout in
          write source formatted;
          ignore (run_with_exit 0 [ "fmt"; "--check"; source ]);
          equal_string ~expected:""
            (run_with_exit 0 [ "fmt"; "--check"; source; source ]).stdout;
          ignore (run_with_exit 0 [ "lint"; source ]);
          containing (run_with_exit 0 [ "check"; source ]).stdout
            "(1 definitions)";
          write source "\255";
          ignore (run_with_exit 1 [ "fmt"; source ]);
          write source "goal : Set\ngoal = ?\n";
          containing (run_with_exit 1 [ "lint"; source ]).stderr
            "visible unsolved goal"));
  it "should format a layout-sensitive program from standard input" (fun () ->
      let input =
        String.concat "\n"
          [
            "data Nat : Set where  ";
            "  {- The  constructor -}";
            "  zero : Nat  ";
            "";
            "δ : Nat";
            "δ = zero  ";
          ]
      in
      let formatted = run_with_exit ~input 0 [ "fmt"; "-" ] in
      equal_string ~expected:"" formatted.stderr;
      let source = formatted.stdout in
      ignore (run_with_exit ~input:source 0 [ "check"; "-" ]);
      ignore (run_with_exit ~input:source 0 [ "fmt"; "--check"; "-" ]);
      snapshot "format" source);
  it "should report an exact lint deletion and the remaining goal" (fun () ->
      let input = "δ : Set₁  \nδ = ?\n" in
      let result =
        run_with_exit ~input 1
          [ "lint"; "--diagnostics"; "rich"; "--color"; "never"; "-" ]
      in
      equal_string ~expected:"" result.stdout;
      snapshot "lint" result.stderr);
  it "should render proofs that check again" (fun () ->
      Exec.with_directory (fun directory ->
          let source = Filename.concat directory "proof.agda" in
          let signature = "id : (A : Set) → A → A\nid = " in
          write source (signature ^ "?\n");
          let proof = (run_with_exit 0 [ "prove"; source ]).stdout in
          (match String.split_on_char '\n' proof with
          | header :: candidate :: _ ->
              require
                (String.starts_with ~prefix:"proof " header)
                "missing proof header";
              write source (signature ^ candidate ^ "\n")
          | _ -> fail "missing rendered proof");
          containing (run_with_exit 0 [ "check"; source ]).stdout
            "(1 definitions)";
          write source (signature ^ "?\n");
          ignore (run_with_exit 3 [ "prove"; "--max-search"; "0"; source ]);
          write source "goal : Set\ngoal = ?\n";
          ignore (run_with_exit 1 [ "prove"; source ])));
  it "should print the same report for any number of domains" (fun () ->
      Exec.with_directory (fun directory ->
          let file name text =
            let path = Filename.concat directory name in
            write path text;
            path
          in
          let good =
            List.init 24 (fun index ->
                file
                  (Printf.sprintf "good%02d.agda" index)
                  (String.concat ""
                     (List.init (index + 1) (fun level ->
                          Printf.sprintf "U%d : Set₁\nU%d = Set\n" level level))))
          in
          (* What is printed does not depend on the number of domains. *)
          let in_turn = run_with_exit 0 ([ "check"; "--jobs"; "1" ] @ good) in
          let together = run_with_exit 0 ([ "check"; "--jobs"; "8" ] @ good) in
          let default = run_with_exit 0 ("check" :: good) in
          equal_string ~expected:in_turn.stdout together.stdout;
          equal_string ~expected:in_turn.stdout default.stdout;
          equal_int ~expected:24
            (List.length
               (List.filter
                  (fun line -> line <> "")
                  (String.split_on_char '\n' together.stdout)));
          containing together.stdout "good23.agda (24 definitions)";
          (* The first failing file ends the output where it would in turn: the
         files before it are reported, the ones after it are not. *)
          let bad = file "bad.agda" "bad : Set\nbad = Set\n" in
          let worse = file "worse.agda" "worse : Set\nworse = ?\n" in
          let mixed =
            List.filteri (fun index _ -> index < 3) good
            @ [ bad ]
            @ List.filteri (fun index _ -> index >= 3 && index < 6) good
            @ [ worse ]
          in
          List.iter
            (fun jobs ->
              let result =
                run_with_exit 1 ([ "check"; "--jobs"; jobs ] @ mixed)
              in
              containing result.stdout "good02.agda";
              require
                (not (Test.contains result.stdout "good03.agda"))
                "a file after the failure was reported";
              containing result.stderr "bad.agda:2:7";
              containing result.stderr "typing: Set₁ !=< Set";
              require
                (not (Test.contains result.stderr "worse.agda"))
                "a later failure was reported")
            [ "1"; "4" ];
          (* A missing file is an I/O failure for that file only. *)
          let missing = Filename.concat directory "missing.agda" in
          let result =
            run_with_exit 4
              ([ "check"; "--jobs"; "4" ] @ [ List.hd good; missing; bad ])
          in
          containing result.stdout "good00.agda";
          containing result.stderr "missing.agda: io:";
          (* With several domains every file has the whole step budget. *)
          ignore
            (run_with_exit 3
               ([ "check"; "--jobs"; "4"; "--max-steps"; "0" ] @ good));
          List.iter
            (fun arguments -> ignore (run_with_exit 2 arguments))
            [
              [ "check"; "--jobs"; "0"; List.hd good ];
              [ "check"; "--jobs"; "-2"; List.hd good ];
              [ "lint"; "--jobs"; "2"; List.hd good ];
            ]);
      (* Standard input is read by the calling domain, so it is checked in turn
     with the files around it. *)
      let identity = List.hd fixtures in
      let result =
        run_with_exit ~input:"U : Set₁\nU = Set\n" 0
          [ "check"; "--jobs"; "4"; identity; "-"; identity ]
      in
      containing result.stdout "<stdin> (1 definitions)");
  it "should give each serial file and each import its own step budget"
    (fun () ->
      Exec.with_directory (fun directory ->
          let file name source =
            let path = Filename.concat directory (name ^ ".agda") in
            write path ("module " ^ name ^ " where\n" ^ source);
            path
          in
          let identity index =
            Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" index index
          in
          (* Keep the import above the minimum work for a checked snapshot
             and far above the work of each importer. *)
          let shared =
            file "Shared" (String.concat "" (List.init 384 identity))
          in
          let root name = file name "open import Shared\nU : Set₁\nU = Set\n" in
          let roots = List.map root [ "First"; "Second"; "Third"; "Fourth" ] in
          let arguments steps inputs =
            let options = [ "--jobs"; "1"; "--diagnostics"; "compact" ] in
            [ "check"; "--max-steps"; string_of_int steps ] @ options @ inputs
          in
          let rec least_steps inputs exhausted sufficient =
            if sufficient - exhausted = 1 then sufficient
            else
              let steps = exhausted + ((sufficient - exhausted) / 2) in
              let result = Exec.run (executable :: arguments steps inputs) in
              match result.status with
              | Exec.Exited 0 -> least_steps inputs exhausted steps
              | Exec.Exited 3 -> least_steps inputs steps sufficient
              | _ -> fail (result.stdout ^ result.stderr)
          in
          let per_root = least_steps [ List.hd roots ] 0 32_768 in
          (* Neither the import nor an earlier file spends a later file's
             steps, whether the import is checked again or reused. *)
          let checked = run_with_exit 0 (arguments per_root roots) in
          let summary path = "checked " ^ path ^ " (1 definitions)\n" in
          equal_string
            ~expected:(String.concat "" (List.map summary roots))
            checked.stdout;
          (* An import that exceeds the budget alone fails its importer and is
             named in the report. *)
          let limited =
            run_with_exit 3 (arguments (per_root - 1) [ List.hd roots ])
          in
          containing limited.stderr (shared ^ ":");
          containing limited.stderr "resource: checking resource budget";
          (* A root that exceeds the budget alone is reported where its check
             stopped, here among the later declarations. *)
          let alone = run_with_exit 3 (arguments (per_root / 2) [ shared ]) in
          let line =
            match String.split_on_char ':' alone.stderr with
            | path :: line :: _ when String.equal path shared ->
                int_of_string line
            | _ -> fail alone.stderr
          in
          require (line > 100) alone.stderr;
          containing alone.stderr "resource: checking resource budget"));
  it "should check ordinary and literate modules in one import chain" (fun () ->
      Exec.with_directory (fun directory ->
          let path name = Filename.concat directory name in
          write (path "Leaf.lagda.tex")
            "\\section{Leaf}\n\
             \\begin{code}\n\
             {-# OPTIONS --safe #-}\n\
             module _ where\n\
             U : Set₁\n\
             U = Set\n\
             \\end{code}\n";
          write (path "Root.lagda.md")
            "Introduction\n\
             ```agda\n\
             {-# OPTIONS --safe #-}\n\
             module Root where\n\
             open import Leaf\n\
             ```\n\
             The result uses the imported type.\n\
             ```agda\n\
             T : Set₁\n\
             T = U\n\
             ```\n";
          write (path "RootTex.lagda")
            "\\begin{code}\n\
             module RootTex where\n\
             open import Root\n\
             T′ : Set₁\n\
             T′ = T\n\
             \\end{code}\n";
          write (path "Plain.agda")
            "module Plain where\nopen import RootTex\nZ : Set₁\nZ = T′\n";
          let inputs =
            List.map path
              [
                "Plain.agda"; "RootTex.lagda"; "Root.lagda.md"; "Leaf.lagda.tex";
              ]
          in
          let expected =
            String.concat ""
              (List.map
                 (fun file -> "checked " ^ file ^ " (1 definitions)\n")
                 inputs)
          in
          List.iter
            (fun jobs ->
              equal_string ~expected
                (run_with_exit 0
                   ([ "check"; "--safe"; "--jobs"; jobs ] @ inputs))
                  .stdout)
            [ "1"; "2" ];
          write (path "Leaf.lagda.tex")
            "\\begin{code}\n\
             module Leaf where\n\
             postulate U : Set₁\n\
             \\end{code}\n";
          containing
            (run_with_exit 1 [ "check"; "--safe"; path "Plain.agda" ]).stderr
            "postulates are not allowed with --safe";
          write (path "Leaf.lagda.tex") "Only prose\n";
          ignore (run_with_exit 0 [ "check"; path "Leaf.lagda.tex" ]);
          write (path "Leaf.lagda.tex") "\\begin{code}\n\\begin{code}\n";
          containing (run_with_exit 1 [ "check"; path "Plain.agda" ]).stderr
            "invalid literate Agda code block"));
  it "should charge alternate formats and reject conflicting imports" (fun () ->
      Exec.with_directory (fun directory ->
          let path name = Filename.concat directory name in
          let root = path "Main.agda" in
          let alternate = path "Leaf.lagda.md" in
          write root "module Main where\nimport Leaf\n";
          write (path "Leaf.agda") "module Leaf where\n";
          write alternate "```agda\nmodule Leaf where\n```\n";
          let conflict = run_with_exit 1 [ "check"; root ] in
          containing conflict.stderr "[AmbiguousTopLevelModuleName]";
          containing conflict.stderr "Leaf.agda";
          containing conflict.stderr "Leaf.lagda.md";
          write alternate (String.make 100 'x');
          let exhausted =
            run_with_exit 3 [ "check"; "--max-bytes"; "64"; root ]
          in
          containing exhausted.stderr
            "Leaf.lagda.md: resource: source byte budget exhausted";
          Sys.remove alternate;
          let total =
            run_with_exit 3 [ "check"; "--max-total-bytes"; "40"; root ]
          in
          containing total.stderr
            "Leaf.agda: resource: source byte budget exhausted";
          ignore
            (run_with_exit 0 [ "check"; "--max-total-bytes"; "4096"; root ])));
  it "should resolve imports from a parsed qualified module header" (fun () ->
      Exec.with_directory (fun directory ->
          let nested = Filename.concat directory "Nested" in
          Unix.mkdir nested 0o700;
          let root = Filename.concat nested "Root.agda" in
          write
            (Filename.concat directory "Dependency.agda")
            "module Dependency where\nU : Set₁\nU = Set\n";
          write root
            "module Nested.Root where\n\
             open import Dependency\n\
             V : Set₁\n\
             V = U\n";
          equal_string
            ~expected:(Printf.sprintf "checked %s (1 definitions)\n" root)
            (run_with_exit 0 [ "check"; root ]).stdout;
          containing (run_with_exit 0 [ "dump"; "hir"; root ]).stdout
            "agx-ir hir v2";
          equal_string
            ~expected:(Printf.sprintf "no goals %s\n" root)
            (run_with_exit 0 [ "prove"; root ]).stdout));
  it "should check the module root under explicit includes without libraries"
    (fun () ->
      Exec.with_directory (fun directory ->
          Exec.in_directory directory (fun () ->
              List.iter
                (fun path -> Unix.mkdir path 0o700)
                [ "root"; "root/M"; "root-extra" ];
              write "root/M/N.agda" "module M.N where\n";
              write "root/M/Leaf.agda" "module Leaf where\n";
              write "root-extra/Other.agda" "module Other where\n";
              let run code flags =
                run_with_exit code
                  ([ "check"; "--no-libraries"; "--diagnostics"; "compact" ]
                  @ flags)
              in
              let check roots file =
                let args =
                  List.concat_map (fun dir -> [ "--include"; dir ]) roots
                in
                ignore (run 0 (args @ [ file ]))
              in
              check [ "./root" ] "root/M/N.agda";
              check [ "root/" ] "./root/M/N.agda";
              check [ "root"; "root/M" ] "root/M/Leaf.agda";
              check [ "root" ] "root-extra/Other.agda";
              check [] "root/M/Leaf.agda";
              ignore
                (run_with_exit 0
                   [ "check"; "--include"; "root"; "root/M/Leaf.agda" ]);
              let reject path =
                let failed = run 1 [ "--include"; "./root/"; path ] in
                equal_string ~expected:"" failed.stdout;
                containing failed.stderr "[ModuleNameDoesntMatchFileName]"
              in
              reject "root/M/Leaf.agda";
              write "root/M/Leaf.agda" "module _ where\n";
              reject "root/M/Leaf.agda";
              write "root/M/Leaf.agda" "A : Set₁\nA = Set\n";
              reject "root/M/Leaf.agda")));
  it "should use the file name for anonymous top-level modules" (fun () ->
      Exec.with_directory (fun directory ->
          let path file = Filename.concat directory file in
          write (path "Leaf.agda")
            "module _ where\n\
             open import Agda.Builtin.Nat\n\
             value : Nat\n\
             value = 42\n";
          let root = path "Main.agda" in
          write root
            "module _ where\n\
             open import Agda.Builtin.Nat\n\
             open import Leaf\n\
             main : Nat\n\
             main = value\n";
          equal_string
            ~expected:(Printf.sprintf "checked %s (1 definitions)\n" root)
            (run_with_exit 0 [ "check"; root ]).stdout;
          equal_string ~expected:"42\n" (run_with_exit 0 [ "run"; root ]).stdout));
  it "should require a declared name for an imported qualified module"
    (fun () ->
      Exec.with_directory (fun directory ->
          let nested = Filename.concat directory "Nested" in
          Unix.mkdir nested 0o700;
          let leaf = Filename.concat nested "Leaf.agda" in
          let root = Filename.concat directory "Root.agda" in
          write root "module Root where\nopen import Nested.Leaf\n";
          List.iter
            (fun header ->
              write leaf (header ^ "postulate A : Set\n");
              let result = run_with_exit 1 [ "check"; root ] in
              containing result.stderr
                "has the inferred module name Leaf instead of Nested.Leaf")
            [ ""; "module _ where\n" ];
          write leaf "module Nested.Leaf where\npostulate A : Set\n";
          ignore (run_with_exit 0 [ "check"; root ])));
  it "should reject a file name that cannot be an inferred module name"
    (fun () ->
      Exec.with_directory (fun directory ->
          List.iter
            (fun name ->
              let path = Filename.concat directory (name ^ ".agda") in
              write path "module _ where\npostulate A : Set\n";
              containing (run_with_exit 1 [ "check"; path ]).stderr
                "the file name cannot be used as an inferred module name")
            [ "Foo.Bar"; "123"; "Bad Name"; "_" ]));
  it "should infer names from a basename with leading and trailing trivia"
    (fun () ->
      Exec.with_directory (fun directory ->
          let root = Filename.concat directory " Main .agda" in
          write root
            "module _ where\n\
             open import Agda.Builtin.Nat\n\
             main : Nat\n\
             main = 42\n";
          equal_string ~expected:"42\n" (run_with_exit 0 [ "run"; root ]).stdout));
  it "should report import read failures in input order on every domain"
    (fun () ->
      Exec.with_directory (fun directory ->
          let good = Filename.concat directory "Good.agda" in
          let root = Filename.concat directory "Root.agda" in
          let fallback = Filename.concat directory "fallback" in
          write good "module Good where\n";
          write root "module Root where\nopen import Broken\n";
          Unix.mkdir (Filename.concat directory "Broken.agda") 0o700;
          Unix.mkdir fallback 0o700;
          write (Filename.concat fallback "Broken.agda") "module Broken where\n";
          let paths = [ "--include"; fallback; good; root; good ] in
          let serial = run_with_exit 4 ([ "check"; "--jobs"; "1" ] @ paths) in
          let parallel = run_with_exit 4 ([ "check"; "--jobs"; "2" ] @ paths) in
          equal_string
            ~expected:(Printf.sprintf "checked %s (0 definitions)\n" good)
            parallel.stdout;
          equal_string ~expected:serial.stdout parallel.stdout;
          containing serial.stderr "ag2o: io:";
          equal_string ~expected:serial.stderr parallel.stderr;
          List.iter
            (fun command ->
              let result =
                run_with_exit 4 (command @ [ "--include"; fallback; root ])
              in
              equal_string ~expected:"" result.stdout;
              equal_string ~expected:serial.stderr result.stderr)
            [ [ "prove" ]; [ "dump"; "hir" ] ]))
