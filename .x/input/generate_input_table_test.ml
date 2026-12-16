let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  let executable = Unix.realpath Sys.argv.(1) in
  let generate source =
    Exec.with_directory (fun directory ->
        let input = Filename.concat directory "agda-input.el" in
        Out_channel.with_open_bin input (fun out ->
            Out_channel.output_string out source);
        Exec.run [ executable; input ])
  in
  describe "generate_input_table" @@ fun it ->
  it "should merge repeated keys and drop keys without candidates" (fun () ->
      let source =
        {|;; comment
(defcustom agda-input-translations
  (let ((max-lisp-eval-depth 2800)) `(
  ("eq" . ,(agda-input-to-string-list "=∼ ≈"))
  ("\\" . ("\\"))  ("q\"" . ("“"))
  ("none" . ,(agda-input-to-string-list "   "))
  ("eq" . ("≈" "≡"))
  ))
  "Documentation." :group 'agda-input)|}
      in
      let result = generate source in
      assert_eq ~expected:(Exec.Exited 0) result.status;
      require
        (Test.contains result.stdout "let count = 3")
        "the empty key must be dropped";
      require
        (Test.contains result.stdout
           "eq\\031=\\031∼\\031≈\\031≡\\030\\\\\\031\\\\\\030q\\\"\\031“\\030")
        "records must merge candidates in order and escape the literal";
      assert_eq ~expected:result.stdout (generate source).stdout);
  it "should reject a missing table" (fun () ->
      let result = generate "(defcustom other nil)" in
      assert_eq ~expected:(Exec.Exited 2) result.status;
      require
        (Test.contains result.stderr "agda-input-translations not found")
        "the failure must name the missing form")
