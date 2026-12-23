module Support = Erase_support_test

let describe = Test.describe
let assert_eq = Test.assert_eq

let run () =
  describe "string folds" @@ fun it ->
  let lower, definition, header = Support.(lower, definition, header) in
  it "should find folds that consume a list of characters front to back"
    (fun () ->
      let program =
        lower
          (header
         ^ "open import Agda.Builtin.Char using (Char; primCharToNat)\n\
            open import Agda.Builtin.List using (List; []; _∷_)\n\
            total : List Char → Nat → Nat\n\
            total [] n = n\n\
            total (c ∷ cs) n = total cs (primCharToNat c + n)\n\
            len : List Char → Nat\n\
            len [] = 0\n\
            len (c ∷ cs) = suc (len cs)\n\
            twice : List Char → Nat → Nat\n\
            twice [] n = n\n\
            twice (c ∷ cs) n = twice cs (total cs n)\n")
      in
      let fold name =
        Option.is_some
          (Erase.string_fold ~nil:0 ~cons:1 (definition program name))
      in
      assert_eq ~expected:true (fold "total");
      (* Not a tail call, and the rest used twice. *)
      assert_eq ~expected:false (fold "len");
      assert_eq ~expected:false (fold "twice");
      (* Other constructor tags are another datatype. *)
      assert_eq ~expected:false
        (Option.is_some
           (Erase.string_fold ~nil:1 ~cons:0 (definition program "total"))))
