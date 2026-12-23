module Support = Erase_support_test

let describe = Test.describe
let assert_eq = Test.assert_eq

let run () =
  describe "Erase" @@ fun it ->
  let checked, lower, refused, header =
    Support.(checked, lower, refused, header)
  in
  it "should refuse a postulate without a binding and accept one with it"
    (fun () ->
      let source =
        header ^ "postulate shout : Nat → Nat\nloud : Nat\nloud = shout 1\n"
      in
      assert_eq
        ~expected:"the postulate sample.shout has no {-# COMPILE JS #-} binding"
        (refused source);
      let foreign : Erase.foreign =
        {
          bindings = [ { agda_name = "sample.shout"; code = "n => n" } ];
          blocks = [];
        }
      in
      assert_eq ~expected:[ "sample.shout" ]
        (Erase.trusted (lower ~foreign source)));
  it "should refuse a binding that would replace a checked definition"
    (fun () ->
      let foreign : Erase.foreign =
        {
          bindings = [ { agda_name = "sample.one"; code = "2n" } ];
          blocks = [];
        }
      in
      assert_eq ~expected:"COMPILE JS may bind only a postulate, not sample.one"
        (refused ~foreign (header ^ "one : Nat\none = 1\n")));
  it "should export top-level definitions but not with-functions" (fun () ->
      let source =
        header
        ^ "open import Agda.Builtin.Bool using (Bool; true; false)\n\
           f : Bool → Nat\n\
           f b with b\n\
           ... | true = 1\n\
           ... | false = 0\n"
      in
      assert_eq ~expected:[ "f" ]
        (Erase.top_level_names (checked source) ~module_name:"sample"))

let () =
  run ();
  Erase_context_test.run ();
  Erase_relevance_test.run ();
  Erase_primitives_test.run ();
  Erase_classify_test.run ();
  Erase_ir_test.run ();
  Erase_lift_test.run ();
  Erase_folds_test.run ();
  Erase_terms_test.run ();
  Erase_types_test.run ();
  Erase_pragmas_test.run ()
