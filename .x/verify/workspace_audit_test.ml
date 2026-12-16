let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "workspace audit" @@ fun it ->
  let problem = Workspace_audit.filename_problem in
  it "should accept aligned and standard names" (fun () ->
      List.iter
        (fun path -> assert_eq ~expected:None (problem path))
        [
          "lib/text_scan/scan.ml";
          "lib/diag/.snap/rich.snap";
          "lib/diag/README.md";
          "lib/diag/dune";
          "lib/agda/prelude/prelude.agda-lib";
          "lib/cranelift/Cargo.toml";
          "agda-oxide/editors/zed/Cargo.toml";
          ".x/fixtures/git/agda/test/Succeed/Issue760.agda";
          "web/pnpm-lock.yaml";
          "web/pnpm-workspace.yaml";
          "web/brand/public/design/agda-oxide/ASSET-SOURCES.md";
          "web/playground/vite.config.ts";
        ]);
  it "should reject a stray snapshot and an unaligned name" (fun () ->
      assert_eq
        ~expected:(Some "snapshot must be in .snap/: lib/diag/rich.snap")
        (problem "lib/diag/rich.snap");
      assert_eq ~expected:(Some "unaligned filename: lib/diag/Rich.ml")
        (problem "lib/diag/Rich.ml");
      assert_eq
        ~expected:(Some "unaligned filename: lib/agda/x/My-Lib.agda-lib")
        (problem "lib/agda/x/My-Lib.agda-lib");
      assert_eq ~expected:(Some "unaligned filename: lib/text/Cargo.toml")
        (problem "lib/text/Cargo.toml");
      assert_eq
        ~expected:(Some "unaligned filename: agda-oxide/editors/zed/Cargo.lock")
        (problem "agda-oxide/editors/zed/Cargo.lock");
      assert_eq ~expected:(Some "unaligned filename: web/docs/pnpm-lock.yaml")
        (problem "web/docs/pnpm-lock.yaml");
      assert_eq ~expected:(Some "unaligned filename: web/brand/public/Logo.svg")
        (problem "web/brand/public/Logo.svg"));
  it "should count a final partial line and count CRLF only once" (fun () ->
      List.iter
        (fun (text, n) ->
          assert_eq ~expected:n (Workspace_audit.physical_lines text))
        [ ("", 0); ("\n", 1); ("\r\n", 1); ("a\n\nb", 3); ("λ\r\nβ\r\n", 2) ]);
  it "should allow exactly 666 lines and reject each longer source" (fun () ->
      let paths = [ "lib/old.ml"; "lib/new_test.ml"; "lib/ok.agda" ] in
      let read = function
        | "lib/old.ml" -> String.make 668 '\n'
        | "lib/new_test.ml" -> String.make 666 '\n' ^ "x"
        | _ -> String.make 666 '\n'
      in
      let old = "lib/old.ml: 668 lines (limit 666)" in
      let fresh = "lib/new_test.ml: 667 lines (limit 666)" in
      assert_eq ~expected:[ old; fresh ]
        (Workspace_audit.line_violations ~read paths));
  it "should rank the largest files first and break ties by path" (fun () ->
      let read path =
        String.make (if path = "eval.ml" then 8234 else 720) '\n'
      in
      assert_eq
        ~expected:
          [
            "eval.ml: 8234 lines (limit 666)";
            "a.ml: 720 lines (limit 666)";
            "z.ml: 720 lines (limit 666)";
          ]
        (Workspace_audit.line_violations ~read [ "z.ml"; "eval.ml"; "a.ml" ]));
  it "should include owned fixtures, proofs, examples and build code" (fun () ->
      let paths =
        [
          ".x/fixtures/owned/x.agda";
          ".x/fixtures/dump_test.ml";
          "web/playground/examples/lesson.agda";
          "web/editor/src/view.ts";
          "lib/cranelift/bridge.rs";
          "x";
          "x.ps1";
          "dune";
          "tests.inc";
          "tests.dune";
          "lib/text/scan.agda";
          ".github/workflows/ci.yml";
        ]
      in
      let ignored =
        [
          ".x/fixtures/git/agda/a.agda";
          "web/docs/generated/site.ts";
          "web/editor/generated/worker.js";
          "web/pnpm-lock.yaml";
          "lib/doc.md";
          "lib/data.csv";
          "lib/.snap/foo.snap";
        ]
      in
      let violations =
        Workspace_audit.line_violations
          ~read:(fun path ->
            assert_eq ~expected:true (List.mem path paths);
            String.make 667 '\n')
          (paths @ ignored)
      in
      assert_eq ~expected:(List.length paths) (List.length violations))
