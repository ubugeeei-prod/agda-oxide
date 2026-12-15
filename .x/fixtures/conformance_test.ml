let describe, equal_string, require = Test.(describe, equal_string, require)
let failf = Test.failf

let syntax_sources =
  [
    ("module M", "<stdin>:1:9: syntax: expected module where\n");
    ("infixr 4. _⊗_", "<stdin>:1:9: syntax: expected an operator name\n");
    ("f : ∀ (let X = A) (let Y = X) → Set", "");
    ("f : A → .", "<stdin>:1:10: syntax: expected a dotted term\n");
    ( "A : Set\nmodule Q where\n  A : Set\n}",
      "<stdin>:4:1: syntax: unexpected token after the module\n" );
    ( "module _ = M",
      "<stdin>:1:12: syntax: a module alias needs an unqualified name\n" );
    ( "data D",
      "<stdin>:1:7: syntax: expected a datatype signature or definition\n" );
    ( "record R",
      "<stdin>:1:9: syntax: expected a record signature or definition\n" );
    ("A : Set\nmodule", "<stdin>:2:7: syntax: expected a module name\n");
    ( "A : Set\nopen module M",
      "<stdin>:2:14: syntax: expected a module application\n" );
    ("infixl", "<stdin>:1:7: syntax: expected a fixity level\n");
    ("infixl nope _+_", "<stdin>:1:1: syntax: invalid fixity level\n");
    ("infixl 4 .5 _+_", "<stdin>:1:10: syntax: expected an operator name\n");
    ( "A : Set\nf = record { M.x = a }",
      "<stdin>:2:14: syntax: expected an unqualified field name\n" );
    ( "f = record { 1 }",
      "<stdin>:1:14: syntax: expected a record field or module name\n" );
    ("f = λ where", "<stdin>:1:12: syntax: expected lambda clauses\n");
    ("f = λ { → x }", "<stdin>:1:9: syntax: expected a lambda clause pattern\n");
    ("f = λ { (x → y) → x }", "");
    ("f i (i = i0) = λ { (j ∨ ~ i = i1) → x }", "");
    ( "f : ∀ (open module M = Q) → Set",
      "<stdin>:1:8: syntax: expected a module opening in the telescope\n" );
    ( "f : ∀ (let X = A in X) → Set",
      "<stdin>:1:7: syntax: expected a telescope binding\n" );
    ("f : ∀ .1 → Set", "<stdin>:1:8: syntax: expected an irrelevant binder\n");
    ("f = let x = x", "<stdin>:1:14: syntax: expected in\n");
    ("f = g { M.x = x }", "<stdin>:1:13: syntax: expected a named argument\n");
    ( "f x using y = y",
      "<stdin>:1:11: syntax: a using binding needs a left arrow\n" );
    ("f = .. a", "");
    ("open _", "<stdin>:1:6: syntax: expected a module name\n");
    ("module _ where\nA : Set", "");
    ( "postulate F : (A : Set) → Set\nf = λ { (",
      "<stdin>:2:10: syntax: expected an expression\n" );
    ( "open import Agda.Builtin.Nat using (zero; suc; _+_; _-_; _*_; _=",
      "<stdin>:1:63: lexical: invalid Agda name\n" );
    ("module", "<stdin>:1:7: syntax: expected a module name\n");
    ( "f : {A : Set} → A → A\nf a with p a in eq\n..",
      "<stdin>:3:3: syntax: expected a dotted term\n" );
    ("module M", "<stdin>:1:9: syntax: expected module where\n");
    ( "module M (",
      "<stdin>:1:10: syntax: unsupported syntax: pattern-matching binder\n" );
    ( "record R",
      "<stdin>:1:9: syntax: expected a record signature or definition\n" );
    ( "record R (A : Set) : Set where\n  constructor mk\n  in",
      "<stdin>:3:3: syntax: unexpected token after the module\n" );
    ("open", "<stdin>:1:5: syntax: expected a module name\n");
    ("open import", "<stdin>:1:12: syntax: expected a module name\n");
    ( "open import A using (x; module N) hiding (y) renaming (f to g) public\n\
       module N (A : Set) =",
      "<stdin>:2:21: syntax: expected an expression\n" );
    ( "f : {A : Set} → A → A\nf a with p a in eq\n... | x rewrite eq = let",
      "<stdin>:3:25: syntax: expected in\n" );
    ( "data B",
      "<stdin>:1:7: syntax: expected a datatype signature or definition\n" );
    ( "postulate F : (A : Set) → Set\nf = λ { (suc n) → n ;",
      "<stdin>:2:22: syntax: expected a lambda clause pattern\n" );
    ( "postulate F : (A : Set) → Set\n\
       f = λ { (suc n) → n ; zero → zero }\n\
       g = record {",
      "<stdin>:3:13: syntax: expected a record field or module name\n" );
    ("unquoteDecl f g = m (quote h) quoteTerm unquote\nmacro\n  m = n", "");
    ("unquoteDecl data D constructor c = m", "");
    ("unquoteDecl data = m", "<stdin>:1:18: syntax: expected a datatype name\n");
    ( "{-# OPTIONS --safe --without-K #-",
      "<stdin>:1:1: lexical: unterminated block comment\n" );
  ]

let () =
  let executable, shard, shards =
    match Array.to_list Sys.argv with
    | [ _; executable ] -> (executable, 1, 1)
    | [ _; executable; shard; shards ] -> (
        match (int_of_string_opt shard, int_of_string_opt shards) with
        | Some shard, Some shards when shard >= 1 && shard <= shards ->
            (executable, shard, shards)
        | _ -> failf "expected a shard index between 1 and the shard count")
    | _ -> failf "expected the checker executable and optional SHARD COUNT"
  in
  let executable = Filename.concat (Sys.getcwd ()) executable in
  let suite =
    if shards = 1 then "pinned source conformance"
    else Printf.sprintf "pinned source conformance %d/%d" shard shards
  in
  let select offset entries =
    List.filteri
      (fun index _ -> (offset + index) mod shards = shard - 1)
      entries
  in
  describe suite @@ fun it ->
  let root =
    match
      (Sys.getenv_opt "AGX_CONFORMANCE_ROOT", Sys.getenv_opt "DUNE_SOURCEROOT")
    with
    | Some root, _ | None, Some root -> root
    | None, None ->
        failf "expected a conformance workspace root from the test action"
  in
  Unix.chdir root;
  let tree_bytes dump =
    let rows = String.split_on_char '\n' dump in
    let output = Buffer.create 1024 in
    let rec leaves = function
      | row :: rest when String.starts_with ~prefix:"    " row ->
          let first = String.index row '"' + 1 in
          let payload = String.sub row first (String.length row - first - 1) in
          Buffer.add_string output (Scanf.unescaped payload);
          leaves rest
      | _ -> Buffer.contents output
    in
    match rows with
    | "agx-ir lossless v1" :: "tree" :: root :: rest
      when String.starts_with ~prefix:"  root " root ->
        leaves rest
    | _ -> failf "expected a lossless tree"
  in
  List.iter
    (fun (file, includes, expectation) ->
      let action, arguments, status =
        match expectation with
        | Conformance_inventory.Check (Ok _) -> ("check", [ "check" ], 0)
        | Conformance_inventory.Check (Error _)
        | Conformance_inventory.Rejected_snapshot _ ->
            ("check", [ "check" ], 1)
        | Conformance_inventory.Exhausted _ -> ("check", [ "check" ], 3)
        | Conformance_inventory.Hir _ -> ("dump HIR", [ "dump"; "hir" ], 0)
        | Conformance_inventory.Lossless error ->
            ("dump syntax", [ "dump"; "lossless" ], if error = "" then 0 else 1)
      in
      it
        ("should " ^ action ^ " for " ^ file)
        (fun () ->
          let includes =
            List.concat_map
              (fun directory -> [ "--include"; directory ])
              includes
          in
          let result =
            (* The bound is for runaway checks. Pinned categories modules
               take about five CPU seconds, and a loaded machine can stretch
               that past fifteen seconds of wall time. *)
            Exec.run ~timeout:60.
              ~max_output:(2 * 1024 * 1024)
              ((executable :: arguments)
              @ [ "--diagnostics"; "compact"; "--color"; "never" ]
              @ includes @ [ file ])
          in
          require
            (result.status = Exec.Exited status)
            (Printf.sprintf "expected exit %d, got %s with diagnostics %S"
               status
               (match result.status with
               | Exec.Exited code -> "exit " ^ string_of_int code
               | Exec.Signaled signal -> "signal " ^ string_of_int signal
               | Exec.Timed_out -> "a timeout")
               result.stderr);
          match expectation with
          | Conformance_inventory.Check (Ok count) ->
              let expected =
                Printf.sprintf "checked %s (%d definitions)\n" file count
              in
              equal_string ~expected result.stdout;
              equal_string ~expected:"" result.stderr
          | Conformance_inventory.Rejected_snapshot name ->
              let path = ".x/fixtures/.snap/" ^ name ^ ".snap" in
              Snap.check ~file:path ~path result.stderr;
              equal_string ~expected:"" result.stdout
          | Conformance_inventory.Check (Error message)
          | Conformance_inventory.Exhausted message ->
              equal_string ~expected:message result.stderr;
              equal_string ~expected:"" result.stdout
          | Conformance_inventory.Hir fragments ->
              equal_string ~expected:"" result.stderr;
              require
                (String.starts_with ~prefix:"agx-ir hir v2\n" result.stdout)
                "expected versioned HIR";
              List.iter
                (fun fragment ->
                  require
                    (Test.contains result.stdout fragment)
                    (Printf.sprintf "missing HIR fragment %S" fragment))
                fragments
          | Conformance_inventory.Lossless error ->
              equal_string ~expected:error result.stderr;
              let expected =
                In_channel.with_open_bin file In_channel.input_all
              in
              equal_string ~expected (tree_bytes result.stdout)))
    (select 0 Conformance_inventory.cases);
  List.iter
    (fun (source, error) ->
      it
        (Printf.sprintf "should preserve the source %S in the syntax dump"
           source) (fun () ->
          let result =
            Exec.run ~input:source
              [
                executable;
                "dump";
                "lossless";
                "--diagnostics";
                "compact";
                "--color";
                "never";
                "-";
              ]
          in
          let status = if error = "" then 0 else 1 in
          require
            (result.status = Exec.Exited status)
            "unexpected syntax dump status";
          equal_string ~expected:error result.stderr;
          equal_string ~expected:source (tree_bytes result.stdout)))
    (select (List.length Conformance_inventory.cases) syntax_sources)
