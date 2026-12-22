let raises, assert_eq = Test.(raises, assert_eq)
let set, add = Eval_fixture_test.(set, add)
let engine = Eval.engine
let applied id values = Term.VDef (id, Term.spine_of values)

let register it =
  it "should return the matched value at the abstracted locals" (fun () ->
      let st = Term.create () in
      let f = add st "f" set Term.Axiom in
      let x = Term.VRigid (101, []) and y = Term.VRigid (100, []) in
      let outer = Term.VRigid (3, []) in
      let value = applied f [ x; outer; y; outer ] in
      let locals = [ 100; 101 ] in
      match
        Eval.Abstractions.over engine st ~locals ~arguments:[ 101; 100 ] value
      with
      | Null -> Test.fail "expected an abstraction"
      | This solution ->
          let at a b =
            Eval.force st (Eval.apply st (Eval.apply st solution a) b)
          in
          assert_eq ~expected:value (at x y);
          assert_eq ~expected:(applied f [ y; outer; x; outer ]) (at y x));
  it "should refuse a local outside the arguments" (fun () ->
      let st = Term.create () in
      let f = add st "f" set Term.Axiom in
      let value = applied f [ Term.VRigid (100, []) ] in
      let over arguments =
        Eval.Abstractions.over engine st ~locals:[ 100; 101 ] ~arguments value
      in
      let missing = function Null -> true | This _ -> false in
      let depth = Term.depth st in
      assert_eq ~expected:true (missing (over []));
      assert_eq ~expected:true (missing (over [ 101 ]));
      assert_eq ~expected:false (missing (over [ 100 ]));
      assert_eq ~expected:depth (Term.depth st));
  it "should charge a readback to the step budget" (fun () ->
      let st = Term.create ~max_steps:1 () in
      let f = add st "f" set Term.Axiom in
      let x = Term.VRigid (100, []) in
      raises ~expected:"step exhaustion"
        ~matches:(fun error -> error = Term.Resource_exhausted Term.Steps)
        (fun () ->
          ignore
            (Eval.Abstractions.over engine st ~locals:[ 100 ] ~arguments:[ 100 ]
               (applied f [ x; x; x ]))))
