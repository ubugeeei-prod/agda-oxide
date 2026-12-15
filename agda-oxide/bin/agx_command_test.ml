let require, equal_string, equal_int, fail =
  Test.(require, equal_string, equal_int, fail)

let ( executable,
      fixtures,
      run_with_exit,
      containing,
      snapshot,
      write,
      without_path ) =
  Agx_process_test.
    ( executable,
      fixtures,
      run_with_exit,
      containing,
      snapshot,
      write,
      without_path )

let register it =
  it "should apply rewriting before module options across import caches"
    (fun () ->
      Exec.with_directory (fun directory ->
          let file name = Filename.concat directory (name ^ ".agda") in
          let root = file "Root" and leaf = file "Leaf" in
          let rules =
            {|module Leaf where
data Bit : Set where
  old fresh : Bit
data _==_ (x : Bit) : Bit → Set where
  refl : x == x
{-# BUILTIN REWRITE _==_ #-}
postulate update : old == fresh
{-# REWRITE update #-}
|}
          in
          let source =
            {|module Root where
open import Leaf using (old; fresh; _==_; refl)
converted : old == fresh
converted = refl
|}
          in
          write leaf rules;
          write root source;
          let check args = [ "check"; "--diagnostics"; "compact" ] @ args in
          let rewriting args = check ("--rewriting" :: args) in
          containing (run_with_exit 1 (check [ root ])).stderr
            "[NeedOptionRewriting]";
          ignore (run_with_exit 0 (rewriting [ root ]));
          List.iter
            (fun jobs ->
              let args = [ "--jobs"; jobs; root; root; root ] in
              ignore (run_with_exit 0 (rewriting args));
              containing (run_with_exit 1 (rewriting ("--safe" :: args))).stderr
                "[SafeFlagPragma]")
            [ "1"; "2" ];
          write root ("{-# OPTIONS --no-rewriting #-}\n" ^ source);
          containing (run_with_exit 1 (rewriting [ root ])).stderr
            "[InfectiveImport]";
          write root source;
          write leaf ("{-# OPTIONS --safe #-}\n" ^ rules);
          containing (run_with_exit 1 (rewriting [ root ])).stderr
            "[SafeFlagPragma]";
          write leaf ("{-# OPTIONS --no-rewriting #-}\n" ^ rules);
          containing (run_with_exit 1 (rewriting [ root ])).stderr
            "[NeedOptionRewriting]"));
  it "should apply command-line safe mode to every checked module" (fun () ->
      Exec.with_directory (fun directory ->
          let file name = Filename.concat directory (name ^ ".agda") in
          let root = file "Root" and leaf = file "Leaf" in
          write root "module Root where\nopen import Leaf\n";
          write leaf "module Leaf where\ndata Unit : Set where\n  unit : Unit\n";
          let check jobs =
            [ "check"; "--safe"; "--jobs"; jobs; "--diagnostics"; "compact" ]
          in
          List.iter
            (fun jobs ->
              ignore (run_with_exit 0 (check jobs @ [ root; root; root ])))
            [ "1"; "2" ];
          write leaf "module Leaf where\npostulate\n  X : Set\n";
          ignore (run_with_exit 0 [ "check"; root ]);
          List.iter
            (fun jobs ->
              let result =
                run_with_exit 1 (check jobs @ [ root; root; root ])
              in
              containing result.stderr
                (leaf ^ ":2:1: typing: postulates are not allowed with --safe"))
            [ "1"; "2" ];
          write root
            "{-# OPTIONS --no-termination-check #-}\nmodule Root where\n";
          containing (run_with_exit 1 (check "1" @ [ root ])).stderr
            "[SafeFlagPragma]"));
  it "should widen the major heap for a check unless the runtime chooses it"
    (fun () ->
      (* This runtime reports each change of GC parameters under 0x2000. *)
      let runtime parameters =
        Exec.environment_with
          [ ("OCAMLRUNPARAM", Some parameters); ("CAMLRUNPARAM", None) ]
      in
      let identity = List.hd fixtures in
      let checked parameters =
        (run_with_exit ~environment:(runtime parameters) 0 [ "check"; identity ])
          .stderr
      in
      containing (checked "v=0x2000") "New space overhead: 320%";
      require
        (not (Test.contains (checked "v=0x2000,o=90") "New space overhead"))
        "an explicit space overhead was replaced");
  it "should check the same while major cycles watch the heap" (fun () ->
      (* With a small minor heap, major cycles finish during a modest check,
         so the alarm that may lower the space overhead runs. *)
      let environment =
        Exec.environment_with
          [ ("OCAMLRUNPARAM", Some "s=4k"); ("CAMLRUNPARAM", None) ]
      in
      Exec.with_directory (fun directory ->
          let path = Filename.concat directory "many.agda" in
          let count = 2000 in
          write path
            (String.concat ""
               ("module many where\n"
               :: List.init count (fun index ->
                      Printf.sprintf "d%d : Set₁\nd%d = Set\n" index index)));
          containing (run_with_exit ~environment 0 [ "check"; path ]).stdout
            (Printf.sprintf "(%d definitions)" count)));
  it "should report diagnostics and input limits through exit statuses"
    (fun () ->
      Exec.with_directory (fun directory ->
          let file name text =
            let path = Filename.concat directory name in
            write path text;
            path
          in
          let bad = file "bad.agda" "bad : Set\nbad = Set\n" in
          containing (run_with_exit 1 [ "check"; bad ]).stderr
            "typing: Set₁ !=< Set";
          let goal = file "goal.agda" "goal : Set\ngoal = ?\n" in
          containing (run_with_exit 1 [ "check"; goal ]).stderr "unsolved goal";
          let invalid = file "invalid.agda" "\255" in
          containing (run_with_exit 1 [ "check"; invalid ]).stderr
            "lexical: invalid UTF-8";
          let identity = List.hd fixtures in
          List.iter
            (fun arguments -> ignore (run_with_exit 2 arguments))
            [
              [ "check" ];
              [ "unknown" ];
              [ "check"; "--max-steps"; "-1"; identity ];
            ];
          ignore (run_with_exit 3 [ "check"; "--max-steps"; "0"; identity ]);
          ignore (run_with_exit 3 [ "check"; "--max-bytes"; "1"; identity ]);
          let exact = file "M.agda" "module M where" in
          ignore (run_with_exit 0 [ "check"; "--max-bytes"; "14"; exact ]);
          write exact "module M where ";
          ignore (run_with_exit 3 [ "check"; "--max-bytes"; "14"; exact ]);
          ignore
            (run_with_exit 4
               [ "check"; Filename.concat directory "missing.agda" ]));
      containing
        (run_with_exit ~input:"" 0 [ "check"; "--max-bytes"; "0"; "-" ]).stdout
        "(0 definitions)";
      containing
        (run_with_exit ~input:"U : Set₁\nU = Set\n" 0 [ "check"; "-" ]).stdout
        "(1 definitions)");
  it "should render the same type mismatch in rich and compact modes" (fun () ->
      let input = "data Nat : Set where\n  zero : Nat\n\nδ : Nat\nδ = Set\n" in
      let check mode =
        let result =
          run_with_exit ~input 1
            [ "check"; "--diagnostics"; mode; "--color"; "never"; "-" ]
        in
        equal_string ~expected:"" result.stdout;
        result.stderr
      in
      let rich = check "rich" in
      let compact = check "compact" in
      snapshot "check_diagnostics" ("Rich\n" ^ rich ^ "\nCompact\n" ^ compact));
  it "should honor projection notation in a source diagnostic" (fun () ->
      let check option =
        let input =
          "{-# OPTIONS " ^ option ^ " #-}\n"
          ^ {|record Pack : Set₁ where
  field
    Carrier : Set
    value : Carrier

open Pack

bad : Pack → Set
bad p = value p
|}
        in
        let result =
          run_with_exit ~input 1 [ "check"; "--color"; "never"; "-" ]
        in
        equal_string ~expected:"" result.stdout;
        result.stderr
      in
      let prefix = check "--no-postfix-projections" in
      let postfix = check "--postfix-projections" in
      snapshot "projection_diagnostics"
        ("Prefix\n" ^ prefix ^ "\nPostfix\n" ^ postfix));
  it "should preserve file and streamed input across the first buffer boundary"
    (fun () ->
      let suffix = "\nU : Set₁\nU = Set\n" in
      Exec.with_directory (fun directory ->
          let path = Filename.concat directory "buffered.agda" in
          List.iter
            (fun length ->
              let source =
                "--"
                ^ String.make (length - String.length suffix - 2) 'x'
                ^ suffix
              in
              write path source;
              let check limit path =
                [ "check"; "--max-bytes"; string_of_int limit; path ]
              in
              containing (run_with_exit ~input:source 0 [ "check"; "-" ]).stdout
                "(1 definitions)";
              containing
                (run_with_exit ~input:source 0 (check length "-")).stdout
                "(1 definitions)";
              containing (run_with_exit 0 (check length path)).stdout
                "(1 definitions)";
              ignore (run_with_exit ~input:source 3 (check (length - 1) "-"));
              ignore (run_with_exit 3 (check (length - 1) path)))
            [ 65535; 65536; 65537 ]));
  it "should describe dumps as human-readable inspection output" (fun () ->
      List.iter
        (fun arguments ->
          containing (run_with_exit 0 arguments).stdout "human-readable dump")
        [
          [ "dump"; "--help" ];
          [ "dump"; "hir"; "--help" ];
          [ "dump"; "clif"; "--help" ];
        ]);
  it "should dump the same IR from a file and from standard input" (fun () ->
      let identity = List.hd fixtures in
      let input = In_channel.with_open_bin identity In_channel.input_all in
      List.iter
        (fun (stage, heading, fragments) ->
          let file = run_with_exit 0 [ "dump"; stage; identity ] in
          let piped = run_with_exit ~input 0 [ "dump"; stage; "-" ] in
          require
            (String.starts_with ~prefix:heading file.stdout)
            "missing versioned IR header";
          List.iter (containing file.stdout) fragments;
          equal_string ~expected:file.stdout piped.stdout;
          equal_string ~expected:"" file.stderr;
          equal_string ~expected:"" piped.stderr)
        [
          ("lossless", "agx-ir lossless v1\n", [ "\nconcrete\n" ]);
          ( "hir",
            "agx-ir hir v2\n",
            [ "\nfn @identity.identity :"; " → "; "return %0" ] );
        ]);
  it "should dump checked Boolean and natural main definitions as official CLIF"
    (fun () ->
      let boolean =
        Exec.with_directory (fun directory ->
            let path = Filename.concat directory "Program.agda" in
            write path
              {|module Program where
open import Agda.Builtin.Bool

flip : Bool → Bool
flip false = true
flip true = false

main : Bool
main = flip false
|};
            run_with_exit ~environment:without_path 0 [ "dump"; "clif"; path ])
      in
      let natural =
        run_with_exit ~environment:without_path
          ~input:
            {|open import Agda.Builtin.Nat

main : Nat
main = (8 + 9) * 3 - 9
|}
          0 [ "dump"; "clif"; "-" ]
      in
      equal_string ~expected:"" boolean.stderr;
      equal_string ~expected:"" natural.stderr;
      containing boolean.stdout "brif";
      containing natural.stdout "imul";
      let host = Exec.run [ "uname"; "-sm" ] in
      require (host.status = Exec.Exited 0) host.stderr;
      let name =
        match String.trim host.stdout with
        | "Darwin arm64" | "Darwin aarch64" -> "clif_apple_aarch64"
        | "Darwin x86_64" | "Linux x86_64" | "Linux aarch64" | "Linux arm64" ->
            "clif_system_v"
        | host -> fail ("unsupported CLIF snapshot host " ^ host)
      in
      snapshot name
        ("Boolean\n" ^ boolean.stdout ^ "\nNatural\n" ^ natural.stdout));
  it "should select only the checked source module's top-level main" (fun () ->
      Exec.with_directory (fun directory ->
          let imported = Filename.concat directory "Support.agda" in
          let root = Filename.concat directory "Root.agda" in
          write imported
            "module Support where\n\
             open import Agda.Builtin.Nat\n\
             main : Nat\n\
             main = 42\n";
          write root "module Root where\nopen import Support\n";
          List.iter
            (fun command ->
              let missing =
                run_with_exit 1 (command @ [ "--diagnostics"; "compact"; root ])
              in
              equal_string ~expected:"" missing.stdout;
              containing missing.stderr "native: expected a top-level main")
            [ [ "dump"; "clif" ]; [ "run" ] ];
          write root
            {|module Root where
open import Agda.Builtin.Nat

module Hidden where
  main : Nat
  main = 99

main : Nat
main = 7
|};
          let local = run_with_exit 0 [ "dump"; "clif"; root ] in
          containing local.stdout "iconst.i64 7";
          equal_string ~expected:"7\n" (run_with_exit 0 [ "run"; root ]).stdout));
  it
    "should withhold native output for unchecked source and unsupported entries"
    (fun () ->
      let reject command source =
        let result =
          run_with_exit ~input:source 1
            (command @ [ "--diagnostics"; "compact"; "-" ])
        in
        equal_string ~expected:"" result.stdout;
        result.stderr
      in
      let reject_both source message =
        let dump = reject [ "dump"; "clif" ] source in
        let run = reject [ "run" ] source in
        containing dump message;
        equal_string ~expected:dump run
      in
      let base = "open import Agda.Builtin.Nat\nmain : Nat\nmain = 42\n" in
      reject_both (base ^ "bad : Nat\nbad = ?\n") "unsolved goal";
      reject_both "open import Agda.Builtin.Nat\npostulate main : Nat\n"
        "native: cannot lower main";
      reject_both "main : Set₁\nmain = Set\n" "native: cannot lower main";
      reject_both
        "open import Agda.Primitive using (Level; lzero)\n\
         main : Level\n\
         main = lzero\n"
        "entry must be a zero-argument Bool or Nat definition";
      reject_both
        "open import Agda.Builtin.Bool\n\
         postulate input : Bool\n\
         main : Bool\n\
         main = input\n"
        "expected a closed Boolean definition";
      let copy argument =
        {|open import Agda.Builtin.Nat using (Nat; zero; suc)

copy : Nat → Nat
copy zero = zero
copy (suc n) = suc (copy n)

main : Nat
main = copy |}
        ^ argument ^ "\n"
      in
      let input = copy "3" in
      containing (run_with_exit ~input 0 [ "dump"; "clif"; "-" ]).stdout
        "call fn";
      require
        (String.length
           (run_with_exit ~input 0 [ "build"; "object"; "-" ]).stdout
        > 0)
        "expected a native object for a decreasing call";
      equal_string ~expected:"3\n"
        (run_with_exit ~input 0 [ "run"; "-" ]).stdout;
      let limited =
        run_with_exit ~input:(copy "1024") 3 [ "dump"; "clif"; "-" ]
      in
      equal_string ~expected:"" limited.stdout;
      containing limited.stderr "native lowering visit budget exhausted";
      let overflow =
        Printf.sprintf
          "open import Agda.Builtin.Nat\nmain : Nat\nmain = %d + 1\n" max_int
      in
      reject_both overflow
        "natural intermediate exceeds the native representation");
  it
    "should print checked Boolean and natural run results with successful \
     status" (fun () ->
      let run source expected =
        let result =
          run_with_exit ~environment:without_path ~input:source 0 [ "run"; "-" ]
        in
        equal_string ~expected result.stdout;
        equal_string ~expected:"" result.stderr
      in
      let boolean = "open import Agda.Builtin.Bool\nmain : Bool\nmain = " in
      run (boolean ^ "true\n") "true\n";
      run (boolean ^ "false\n") "false\n";
      let natural = "open import Agda.Builtin.Nat\nmain : Nat\nmain = " in
      run (natural ^ "4 - 9\n") "0\n";
      run (natural ^ "(8 + 9) * 3 - 9\n") "42\n";
      run (natural ^ string_of_int max_int ^ "\n") (string_of_int max_int ^ "\n");
      containing (run_with_exit 0 [ "run"; "--help" ]).stdout "Usage: ag2o run");
  it "should run random checked programs to the value the checker evaluates"
    (fun () ->
      (* Each program carries [main ≡ value] by [refl] for a value computed
         here, so the checker's evaluator, the native run, and this
         reference must all agree. `lower_test.ml` enumerates the subset in
         process; this samples it through the command line. *)
      let random = Random.State.make [| 0xa9; 11 |] in
      let rec natural depth =
        match if depth = 0 then 0 else Random.State.int random 5 with
        | 0 ->
            let n = Random.State.int random 9 in
            (string_of_int n, n)
        | 1 ->
            let text, value = natural (depth - 1) in
            ("suc (" ^ text ^ ")", value + 1)
        | choice ->
            let a, x = natural (depth - 1) and b, y = natural (depth - 1) in
            let op, value =
              match choice with
              | 2 -> ("+", x + y)
              | 3 -> ("-", max 0 (x - y))
              | _ -> ("*", x * y)
            in
            (Printf.sprintf "(%s) %s (%s)" a op b, value)
      in
      let rec boolean depth =
        match if depth = 0 then 0 else Random.State.int random 3 with
        | 0 ->
            let value = Random.State.bool random in
            (string_of_bool value, value)
        | 1 ->
            let text, value = boolean (depth - 1) in
            ("not (" ^ text ^ ")", not value)
        | _ ->
            let a, x = boolean (depth - 1) and b, y = boolean (depth - 1) in
            (Printf.sprintf "implies (%s) (%s)" a b, (not x) || y)
      in
      let header =
        "open import Agda.Builtin.Bool\n\
         open import Agda.Builtin.Nat\n\
         open import Agda.Builtin.Equality\n\
         not : Bool → Bool\n\
         not false = true\n\
         not true = false\n\
         implies : Bool → Bool → Bool\n\
         implies false y = true\n\
         implies true y = y\n\
         alias : Nat\n\
         alias = 3 * 4\n"
      in
      let program typ (text, value) =
        let source =
          Printf.sprintf "%smain : %s\nmain = %s\nw : main ≡ %s\nw = refl\n"
            header typ text value
        in
        let result = run_with_exit ~input:source 0 [ "run"; "-" ] in
        equal_string ~expected:(value ^ "\n") result.stdout
      in
      for _ = 1 to 24 do
        let text, value = natural 3 in
        program "Nat" (text, string_of_int value);
        let text, value = natural 2 in
        program "Nat" ("alias + (" ^ text ^ ")", string_of_int (12 + value));
        let text, value = boolean 3 in
        program "Bool" (text, string_of_bool value)
      done);
  it "should build standalone programs that agree with run" (fun () ->
      Exec.with_directory (fun directory ->
          List.iter
            (fun (name, source) ->
              let output = Filename.concat directory name in
              let args = [ "build"; "-o"; output; "-" ] in
              let expected =
                (run_with_exit ~input:source 0 [ "run"; "-" ]).stdout
              in
              let built = run_with_exit ~input:source 0 args in
              equal_string ~expected:"" built.stdout;
              let run = Exec.run ~environment:without_path [ output ] in
              require (run.status = Exec.Exited 0) run.stderr;
              equal_string ~expected run.stdout;
              ignore (run_with_exit ~input:source 4 args);
              equal_string ~expected (Exec.run [ output ]).stdout)
            [
              ( "yes",
                "open import Agda.Builtin.Bool\nmain : Bool\nmain = true\n" );
              ( "no",
                "open import Agda.Builtin.Bool\nmain : Bool\nmain = false\n" );
              ( "answer",
                "open import Agda.Builtin.Nat\nmain : Nat\nmain = 6 * 7\n" );
            ];
          let output = Filename.concat directory "failed" in
          let args = [ "build"; "-o"; output; "-" ] in
          ignore (run_with_exit ~input:"main : Set₁\nmain = Set\n" 1 args);
          require
            (not (Sys.file_exists output))
            "unsupported output was published";
          let good = "open import Agda.Builtin.Nat\nmain : Nat\nmain = 42\n" in
          ignore (run_with_exit ~environment:without_path ~input:good 4 args);
          require (not (Sys.file_exists output)) "failed link was published";
          equal_int ~expected:3 (Array.length (Sys.readdir directory))));
  it "should publish exactly one executable when two builds share a destination"
    (fun () ->
      Exec.with_directory (fun directory ->
          let output = Filename.concat directory "program" in
          let build value =
            let input =
              Printf.sprintf
                "open import Agda.Builtin.Nat\nmain : Nat\nmain = %d\n" value
            in
            let result =
              Exec.run ~input [ executable; "build"; "-o"; output; "-" ]
            in
            (value, result.status, result.stderr)
          in
          let first = ref None in
          let build_first () =
            first := Some (try Ok (build 7) with error -> Error error)
          in
          let worker = Thread.create build_first () in
          let second =
            Fun.protect
              ~finally:(fun () -> Thread.join worker)
              (fun () -> build 42)
          in
          let value =
            match (!first, second) with
            | Some (Ok (value, Exec.Exited 0, _)), (_, Exec.Exited 4, _)
            | Some (Ok (_, Exec.Exited 4, _)), (value, Exec.Exited 0, _) ->
                value
            | Some (Ok (_, _, first_error)), (_, _, second_error) ->
                fail
                  ("expected one publication error\n" ^ first_error
                 ^ second_error)
            | Some (Error error), _ -> raise error
            | None, _ -> fail "first build did not finish"
          in
          let run = Exec.run [ output ] in
          require (run.status = Exec.Exited 0) run.stderr;
          equal_string ~expected:(Printf.sprintf "%d\n" value) run.stdout;
          equal_int ~expected:1 (Array.length (Sys.readdir directory))));
  it "should enforce run input counts and source and typing budgets" (fun () ->
      let input = "open import Agda.Builtin.Nat\nmain : Nat\nmain = 42\n" in
      let bytes = String.length input in
      let bound limit = [ "run"; "--max-bytes"; string_of_int limit; "-" ] in
      equal_string ~expected:"42\n"
        (run_with_exit ~input 0 (bound bytes)).stdout;
      let over = run_with_exit ~input 3 (bound (bytes - 1)) in
      equal_string ~expected:"" over.stdout;
      containing over.stderr "source byte budget exhausted";
      let exhausted =
        run_with_exit ~input 3 [ "run"; "--max-steps"; "0"; "-" ]
      in
      equal_string ~expected:"" exhausted.stdout;
      containing exhausted.stderr "resource";
      ignore (run_with_exit 2 [ "run" ]);
      ignore (run_with_exit 2 [ "run"; "-"; "-" ]);
      Exec.with_directory (fun directory ->
          ignore
            (run_with_exit 4
               [ "run"; Filename.concat directory "missing.agda" ])))
