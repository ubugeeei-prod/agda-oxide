module Support = Erase_support_test

let describe = Test.describe
let assert_eq, fail = Test.(assert_eq, fail)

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
  it "should read JavaScript pragmas and ignore other backends" (fun () ->
      match
        Erase.foreign_pragmas ~module_name:"m" ~path:"m.agda"
          (Source.of_string
             "module m where\n\
              {-# FOREIGN JS import { x } from \"y\"; #-}\n\
              {-# COMPILE GHC f = id #-}\n\
              {-# COMPILE JS f = a => a #-}\n\
              {-# COMPILE JS _>>=_ = m => k => k(m) #-}\n")
      with
      | Ok foreign ->
          assert_eq
            ~expected:[ ("m.f", "a => a"); ("m._>>=_", "m => k => k(m)") ]
            (List.map
               (fun (b : Erase.binding) -> (b.agda_name, b.code))
               foreign.bindings);
          assert_eq ~expected:[ "import { x } from \"y\";" ] foreign.blocks
      | Error message -> fail message);
  it "should read the pragmas of the backend it is asked for" (fun () ->
      match
        Erase.foreign_pragmas ~backend:"WASM" ~module_name:"m" ~path:"m.agda"
          (Source.of_string
             "module m where\n\
              {-# COMPILE JS f = a => a #-}\n\
              {-# COMPILE WASM f = identity #-}\n")
      with
      | Ok foreign ->
          assert_eq
            ~expected:[ ("m.f", "identity") ]
            (List.map
               (fun (b : Erase.binding) -> (b.agda_name, b.code))
               foreign.bindings)
      | Error message -> fail message);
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
  Erase_terms_test.run ()
