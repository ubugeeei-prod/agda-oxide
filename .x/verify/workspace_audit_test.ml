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
          ".x/fixtures/git/agda/test/Succeed/Issue760.agda";
          "apps/pnpm-lock.yaml";
          "apps/pnpm-workspace.yaml";
          "apps/brand/public/design/agda-oxide/ASSET-SOURCES.md";
          "apps/playground/vite.config.ts";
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
      assert_eq ~expected:(Some "unaligned filename: apps/docs/pnpm-lock.yaml")
        (problem "apps/docs/pnpm-lock.yaml");
      assert_eq
        ~expected:(Some "unaligned filename: apps/brand/public/Logo.svg")
        (problem "apps/brand/public/Logo.svg"))
