let require, fail, assert_eq = Test.(require, fail, assert_eq)
let set, eval, variable = Unify_fixture_test.(set, eval, variable)
let mismatch = Unify_fixture_test.mismatch
let interval = Unify_fixture_test.interval

let register it =
  it "should compare partial elements only where their face holds" (fun () ->
      let st = Term.create () in
      let zero, one, _, join, negate = interval st in
      let axiom name type_ =
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          Term.Axiom
      in
      let interval_type = axiom "I" set in
      let is_one =
        axiom "IsOne" (Term.Pi (Term.explicit "_", Term.Def interval_type, set))
      in
      let carrier = axiom "A" set in
      let proof = { (Term.explicit "o") with Term.irrelevant = true } in
      (* [Partial φ A] and [Sub : (φ : I) → Partial φ A → Set]. *)
      let partial face =
        Term.VPi
          ( proof,
            Term.VDef (is_one, [ Term.EApp { Term.operand_raw = face } ]),
            { Term.env = []; Term.body = Term.Def carrier } )
      in
      let sub =
        axiom "Sub"
          (Term.Pi
             ( Term.explicit "φ",
               Term.Def interval_type,
               Term.Pi
                 ( Term.explicit "u",
                   Term.Pi
                     ( proof,
                       Term.App (Term.Def is_one, Term.Var 0),
                       Term.Def carrier ),
                   set ) ))
      in
      (* [λ _ → f r] in a context [i, f]. *)
      let i = variable 0 and f = variable 1 in
      let constant point =
        Term.VLam
          ( proof,
            {
              Term.env =
                [ { Term.operand_raw = point }; { Term.operand_raw = f } ];
              Term.body = Term.App (Term.Var 2, Term.Var 1);
            } )
      in
      let at_i = constant i and at_one = constant one in
      let at_zero = constant zero in
      (* [i : I], [f : I → A], and the variables of function eta in [A]. *)
      let variable_type = function
        | 0 -> Term.VDef (interval_type, [])
        | 1 ->
            Term.VPi
              ( Term.explicit "_",
                Term.VDef (interval_type, []),
                { Term.env = []; Term.body = Term.Def carrier } )
        | _ -> Term.VDef (carrier, [])
      in
      let equal face left right =
        Unify.equate_argument st ~variable_type 2 (partial face) left right
      in
      let sub_of face element =
        Term.VDef
          ( sub,
            [
              Term.EApp { Term.operand_raw = element };
              Term.EApp { Term.operand_raw = face };
            ] )
      in
      (* Before [IsOne] is bound, partial elements are ordinary functions. *)
      mismatch (fun () -> equal i at_i at_one);
      mismatch (fun () ->
          Unify.equate_types st ~variable_type 2 (sub_of i at_i)
            (sub_of i at_one));
      st.Term.faces <-
        {
          Term.is_one;
          Term.path = -1;
          Term.path_elim = -1;
          Term.union = -1;
          Term.transport = -1;
          Term.hcomp = -1;
          Term.endpoints =
            {
              Term.zero = (match zero with Term.VDef (id, _) -> id | _ -> -1);
              Term.one = (match one with Term.VDef (id, _) -> id | _ -> -1);
              Term.min = -1;
              Term.max = -1;
            };
        };
      (* [f i] and [f i1] agree where [i = i1], and [f i0] does not. *)
      equal i at_i at_one;
      mismatch (fun () -> equal i at_i at_zero);
      equal (negate i) at_i at_zero;
      mismatch (fun () -> equal (join i (negate i)) at_i at_one);
      (* Nothing is compared on the empty face. *)
      equal zero at_one at_zero;
      Unify.equate_types st ~variable_type 2 (sub_of i at_i) (sub_of i at_one);
      mismatch (fun () ->
          Unify.equate_types st ~variable_type 2 (sub_of i at_i)
            (sub_of i at_zero));
      (* A face that waits for a metavariable compares nothing yet. *)
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      mismatch (fun () -> equal hole at_i at_one);
      (* An irrelevant domain other than [IsOne φ] is an ordinary function. *)
      mismatch (fun () ->
          Unify.equate_argument st ~variable_type 2
            (Term.VPi
               ( proof,
                 Term.VDef (carrier, []),
                 { Term.env = []; Term.body = Term.Def carrier } ))
            at_i at_one));
  it "should place the interval universe below the strict universes only"
    (fun () ->
      let st = Term.create () in
      let leq left right = Unify.sort_leq st 0 left right in
      assert_eq ~expected:false
        (leq Term.VInterval_universe (Term.VUniverse Term.zero_level));
      assert_eq ~expected:true
        (leq Term.VInterval_universe (Term.VStrict Term.zero_level));
      assert_eq ~expected:true
        (leq (Term.VUniverse Term.zero_level) (Term.VStrict Term.zero_level));
      assert_eq ~expected:false
        (leq (Term.VStrict Term.zero_level) (Term.VUniverse Term.zero_level));
      assert_eq ~expected:false (leq (Term.VStrict_omega 0) (Term.VOmega 0));
      assert_eq ~expected:true (leq (Term.VOmega 0) (Term.VStrict_omega 0)));
  it "should give functions out of the interval the sort of their codomain"
    (fun () ->
      let st = Term.create () in
      let pi domain codomain = Unify.pi_sort st 0 domain codomain in
      assert_eq ~expected:(Term.VUniverse Term.zero_level)
        (pi Term.VInterval_universe (Term.VUniverse Term.zero_level));
      assert_eq ~expected:(Term.VStrict Term.zero_level)
        (pi Term.VInterval_universe Term.VInterval_universe);
      assert_eq ~expected:(Term.VStrict Term.zero_level)
        (pi (Term.VUniverse Term.zero_level) Term.VInterval_universe);
      assert_eq ~expected:(Term.VStrict_omega 0)
        (pi Term.VInterval_universe (Term.VUniverse (variable 0)));
      assert_eq ~expected:(Term.VProposition Term.zero_level)
        (pi Term.VInterval_universe (Term.VProposition Term.zero_level));
      assert_eq ~expected:(Term.VStrict Term.zero_level)
        (pi Term.VInterval_universe (Term.VStrict Term.zero_level));
      (* An omega on either side makes the function type a strict omega. *)
      assert_eq ~expected:(Term.VStrict_omega 1)
        (pi Term.VInterval_universe (Term.VOmega 1));
      assert_eq ~expected:(Term.VStrict_omega 2)
        (pi (Term.VOmega 2) Term.VInterval_universe));
  it "should follow funSort for sizes, strict sorts, and omegas" (fun () ->
      let st = Term.create () in
      let pi domain codomain = Unify.pi_sort st 0 domain codomain in
      let one = Eval.level_successor st Term.zero_level in
      let level_of = function
        | Term.VUniverse level | Term.VProposition level | Term.VStrict level ->
            level
        | _ -> fail "expected a sort with a level"
      in
      assert_eq ~expected:(Term.VOmega 2)
        (pi Term.VSize_universe (Term.VOmega 2));
      assert_eq ~expected:(Term.VOmega 1)
        (pi (Term.VOmega 1) Term.VSize_universe);
      assert_eq ~expected:(Term.VStrict_omega 0)
        (pi (Term.VStrict_omega 0) (Term.VUniverse Term.zero_level));
      assert_eq ~expected:(Term.VStrict_omega 1)
        (pi (Term.VUniverse Term.zero_level) (Term.VStrict_omega 1));
      (match pi (Term.VStrict Term.zero_level) (Term.VUniverse one) with
      | Term.VStrict level -> require (Unify.convertible st 0 level one) "SSet₁"
      | _ -> fail "a function from a strict sort left the strict sorts");
      let successor sort = Unify.successor_sort st sort in
      (match successor (Term.VStrict Term.zero_level) with
      | Term.VStrict level -> require (Unify.convertible st 0 level one) "SSet₁"
      | _ -> fail "the sort of SSet is SSet₁");
      assert_eq ~expected:(Term.VStrict_omega 4)
        (successor (Term.VStrict_omega 3));
      assert_eq ~expected:true
        (Unify.convertible st 0 one
           (level_of (successor Term.VInterval_universe)));
      (match successor Term.VInterval_universe with
      | Term.VStrict _ -> ()
      | _ -> fail "the sort of IUniv is SSet₁");
      (match successor Term.VLevel_universe with
      | Term.VUniverse level ->
          require (Unify.convertible st 0 level one) "Set₁"
      | _ -> fail "the sort of LevelUniv is Set₁");
      assert_eq ~expected:(Term.VOmega 0) (successor Term.VSize_universe));
  it "should relate the remaining sorts only to themselves and strict omegas"
    (fun () ->
      let st = Term.create () in
      let leq left right = Unify.sort_leq st 0 left right in
      assert_eq ~expected:true
        (leq (Term.VUniverse Term.zero_level) (Term.VStrict_omega 0));
      assert_eq ~expected:true (leq Term.VLevel_universe Term.VLevel_universe);
      assert_eq ~expected:true (leq Term.VSize_universe Term.VSize_universe);
      assert_eq ~expected:false
        (leq Term.VSize_universe (Term.VUniverse Term.zero_level));
      assert_eq ~expected:false
        (leq Term.VLevel_universe (Term.VUniverse Term.zero_level)))
