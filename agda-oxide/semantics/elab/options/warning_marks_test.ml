let assert_eq = Test.assert_eq

let register it refusal =
  it "should find each mark in the source" (fun () ->
      assert_eq
        ~expected:(Some ("InvalidConstructorBlock", "data"))
        (refusal "InvalidConstructorBlock" "module M where\ndata _ where\n");
      assert_eq ~expected:None
        (refusal "InvalidConstructorBlock" "module M where\ndata D : Set\n");
      assert_eq
        ~expected:(Some ("MisplacedAttributes", "@"))
        (refusal "MisplacedAttributes" "module M where\nf : @0 Set → Set\n");
      assert_eq
        ~expected:(Some ("WithClauseProjectionFixityMismatch", "."))
        (refusal "WithClauseProjectionFixityMismatch"
           "module M where\nf (.x) rewrite p = x\n");
      (* Only the clauses of a with-function can raise it. *)
      assert_eq ~expected:None
        (refusal "WithClauseProjectionFixityMismatch"
           "module M where\nf (.x) = x\n");
      (* A dot inside a qualified name is not a mark. *)
      assert_eq ~expected:None
        (refusal "WithClauseProjectionFixityMismatch" "module M.N where\n");
      assert_eq
        ~expected:(Some ("AbsurdPatternRequiresAbsentRHS", "("))
        (refusal "AbsurdPatternRequiresAbsentRHS" "module M where\nf ( ) = x\n");
      assert_eq ~expected:None
        (refusal "AbsurdPatternRequiresAbsentRHS" "module M where\nf (x) = x\n");
      assert_eq
        ~expected:
          (Some ("InvalidTerminationCheckPragma", "{-# TERMINATING\n  #-}"))
        (refusal "InvalidTerminationCheckPragma"
           "module M where\n{-# TERMINATING\n  #-}\n"))
