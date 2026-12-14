let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "source audit" @@ fun it ->
  (* Audit [text] written to [name] in a private directory and return the
     violation, if any, without its directory prefix. *)
  let audit check name text =
    Exec.with_directory (fun directory ->
        let path = Filename.concat directory name in
        Exec.write_file path text;
        match check path with
        | () -> None
        | exception Source_audit.Rejected message ->
            let prefix = directory ^ "/" in
            Some
              (if String.starts_with ~prefix message then
                 String.sub message (String.length prefix)
                   (String.length message - String.length prefix)
               else message))
  in
  let io name text =
    audit (fun path -> Source_audit.check_io_boundaries [ path ]) name text
  in
  let imports = audit Source_audit.check_imports in
  it "should reject a host module and a standard channel in a library"
    (fun () ->
      assert_eq
        ~expected:
          (Some
             "host.ml:1:14: Unix.getpid belongs at the production I/O boundary")
        (io "host.ml" "let pid () = Unix.getpid ()\n");
      assert_eq
        ~expected:
          (Some "channel.ml:1:9: stdout belongs at the production I/O boundary")
        (io "channel.ml" "let x = stdout\n"));
  it "should accept pure code and an interface without host types" (fun () ->
      assert_eq ~expected:None (io "pure.ml" "let twice x = x + x\n");
      assert_eq ~expected:None (io "pure.mli" "val twice : int -> int\n"));
  it "should reject file-wide and local opens but allow qualified scopes"
    (fun () ->
      assert_eq
        ~expected:
          (Some "opened.ml:1:1: qualify names instead of opening a module")
        (imports "opened.ml" "open List\nlet x = 1\n");
      assert_eq
        ~expected:
          (Some "local.ml:1:15: qualify names instead of opening a module")
        (imports "local.ml" "let f x = let open List in map succ x\n");
      assert_eq ~expected:None
        (imports "scoped.ml" "let f x = List.(map succ x)\n"));
  it "should require an explicit using list on every Agda open" (fun () ->
      assert_eq
        ~expected:
          (Some "spec.agda:2:1: Agda open requires an explicit using list")
        (imports "spec.agda" "module spec where\nopen import Agda.Builtin.Nat\n");
      assert_eq ~expected:None
        (imports "spec.agda"
           "module spec where\nopen import Agda.Builtin.Nat using (Nat)\n"))
