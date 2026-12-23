module Specialization = Eval.Specialization

let assert_eq = Test.assert_eq
let add, set, transport_fixture = Eval_fixture_test.(add, set, transport_fixture)

let register it =
  it "should restrict both the domain and the captures of a dependent function"
    (fun () ->
      let st = Term.create () in
      let names, _ = transport_fixture st in
      let i = Term.VRigid (1, []) and j = Term.VRigid (0, []) in
      let p = Term.explicit "x" and interval = Term.Def names.interval in
      let a = add st "A" (Term.Pi (p, interval, set)) Term.Axiom in
      let b =
        add st "B"
          (Term.Pi
             (p, interval, Term.Pi (p, Term.App (Term.Def a, Term.Var 0), set)))
          Term.Axiom
      in
      let body = Term.App (Term.App (Term.Def b, Term.Var 1), Term.Var 0) in
      let original = { Term.body; env = Eval_fixture_test.cells [ i ] } in
      let section = Term.VPi (p, Eval.apply_global st a [ i ], original) in
      let point = Term.VDef (names.endpoints.one, []) in
      match Specialization.specialize Eval.engine st 1 point section with
      | Some (Term.VPi (_, domain, c)) ->
          assert_eq ~expected:(Eval.apply_global st a [ point ]) domain;
          assert_eq
            ~expected:(Eval.apply_global st b [ point; j ])
            (Eval.instantiate st c j);
          assert_eq
            ~expected:(Eval.apply_global st b [ i; j ])
            (Eval.instantiate st original j)
      | _ -> Test.fail "expected a specialized function");
  it "should read a literal wall without normalizing the other branch"
    (fun () ->
      let st = Term.create () in
      let names, _ = transport_fixture st in
      let union =
        add st "union" set (Term.Primitive (Term.Partial_union names.endpoints))
      in
      st.faces <- { st.faces with endpoints = names.endpoints; union };
      let i = Term.VRigid (0, []) in
      let neg = Eval.apply_global st names.negation [ i ] in
      let side body = Term.VLam (Term.explicit "o", { Term.body; env = [] }) in
      let id = Term.Lam (Term.explicit "x", Term.Var 0) in
      let rec work n =
        if n = 0 then Term.Lit (Term.Nat 2) else Term.App (id, work (n - 1))
      in
      let branches =
        Eval.apply_global st union
          [
            Term.zero_level;
            i;
            neg;
            Term.set_zero;
            side (Term.Lit (Term.Nat 1));
            side (work 256);
          ]
      in
      let walls =
        Term.VLam
          ( Term.explicit "j",
            {
              Term.body = Term.Var 1;
              env = Eval_fixture_test.cells [ branches ];
            } )
      in
      assert_eq ~expected:None
        (Specialization.specialize ~limit:1 Eval.engine st 0
           (Term.VDef (names.endpoints.one, []))
           walls);
      let check fuel face value =
        let st = Term.fork st ~fuel in
        Specialization.literal_walls Eval.engine st 1 face walls
          (Some (Term.Nat value))
      in
      assert_eq ~expected:true (check 128 i 1);
      assert_eq ~expected:false (check 128 i 2);
      assert_eq ~expected:true (check 10000 neg 2));
  it "should specialize the live captures of a universe side" (fun () ->
      let st = Term.create () in
      let names, _ = transport_fixture st in
      let i = Term.VRigid (1, []) and j = Term.VRigid (0, []) in
      let neg = Eval.apply_global st names.negation [ i ] in
      let side body =
        Term.VLam
          ( Term.explicit "o",
            { Term.body; env = Eval_fixture_test.cells [ neg; j ] } )
      in
      let check endpoint expected =
        let point = Term.VDef (endpoint, []) in
        let apply system =
          match Specialization.specialize Eval.engine st 1 point system with
          | None -> Test.fail "expected a specialized side"
          | Some f -> Eval.apply st f (Term.VDef (Term.erased, []))
        in
        assert_eq
          ~expected:(Term.VDef (expected, []))
          (apply (side (Term.Var 1)));
        assert_eq ~expected:j (apply (side (Term.Var 2)))
      in
      check names.endpoints.zero names.endpoints.one;
      check names.endpoints.one names.endpoints.zero)
