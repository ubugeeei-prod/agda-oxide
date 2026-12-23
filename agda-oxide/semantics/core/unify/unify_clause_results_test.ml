let assert_eq = Test.assert_eq

module Results = Unify.ClauseResults

let register it =
  let clause ~arity result =
    { Unify.patterns = []; variables = 0; result; arity }
  in
  it "should read the head of a neutral value but not of a waiting one"
    (fun () ->
      let st = Term.create () in
      let nat, zero, _ = Unify_fixture_test.naturals st in
      let head value = Results.value_head st value in
      assert_eq ~expected:(Some (Unify.Head_constant nat))
        (head (Term.VDef (nat, [])));
      assert_eq ~expected:(Some (Unify.Head_constant zero))
        (head (Term.VCon (zero, [])));
      assert_eq ~expected:(Some (Unify.Head_rigid 3))
        (head (Term.VRigid (3, [])));
      assert_eq ~expected:(Some Unify.Head_sort) (head Term.set_zero);
      assert_eq ~expected:None (head (Term.VFlex (Term.fresh_meta st, []))));
  it "should apply a clause only to enough arguments with a known head"
    (fun () ->
      let st = Term.create () in
      let nat, zero, _ = Unify_fixture_test.naturals st in
      let waiting = Term.VFlex (Term.fresh_meta st, []) in
      let head arguments clause =
        match
          Results.applied_head st (List.length arguments) arguments clause
        with
        | head, _ -> Some head
        | exception Exit -> None
      in
      let constant id = Unify.Head_constant id in
      let zero_value = Term.VCon (zero, []) in
      assert_eq
        ~expected:(Some (constant nat))
        (head [ zero_value ] (clause ~arity:1 (constant nat)));
      assert_eq ~expected:None (head [] (clause ~arity:1 (constant nat)));
      let first = clause ~arity:1 (Unify.Head_argument 0) in
      assert_eq ~expected:(Some (constant zero)) (head [ zero_value ] first);
      assert_eq ~expected:None (head [ waiting ] first);
      (* Another argument can eliminate a function but not a datatype. *)
      let fn =
        Unify_fixture_test.function_of st "constant" Unify_fixture_test.set
          (Term.Body (Term.Con zero))
      in
      let extra = [ zero_value; zero_value ] in
      assert_eq ~expected:(Some Unify.Head_unknown)
        (head extra (clause ~arity:1 (constant fn)));
      assert_eq
        ~expected:(Some (constant nat))
        (head extra (clause ~arity:1 (constant nat))));
  it "should separate an ordinary constructor from saturated eta results"
    (fun () ->
      let st = Term.create () in
      let nat, zero, suc = Unify_fixture_test.naturals st in
      let _, unit_ = Unify_fixture_test.unit_record st in
      let result id =
        let head = Unify.Head_constant id in
        (head, clause ~arity:1 head)
      in
      assert_eq ~expected:(true, false)
        ( Results.eta_result st (result unit_),
          Results.eta_result st (result zero) );
      let disjoint ?(count = 1) results =
        Results.disjoint_result st nat count results (Term.VCon (zero, []))
      in
      assert_eq ~expected:true (disjoint [ result unit_; result zero ]);
      assert_eq ~expected:false (disjoint [ result unit_; result suc ]);
      assert_eq ~expected:false
        (disjoint ~count:2 [ result unit_; result zero ]);
      (Term.global st unit_).sealed <- true;
      assert_eq ~expected:false (disjoint [ result unit_; result zero ]))
