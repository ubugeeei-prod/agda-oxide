let equal_int, raises, assert_eq = Test.(equal_int, raises, assert_eq)

let set, set_value, eval, variable =
  Unify_fixture_test.(set, set_value, eval, variable)

let no_variable_type, mismatch, record_fixture, unit_record =
  Unify_fixture_test.(no_variable_type, mismatch, record_fixture, unit_record)

let naturals = Unify_fixture_test.naturals

let register it =
  it "should take proofs of a proposition as equal" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let prop = Term.Sort (Term.Proposition (Term.Def Term.level_zero)) in
      let axiom name type_ =
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          Term.Axiom
      in
      (* [P : Set → Prop], [Q : Set → Set], and slot 0 is [R : Prop]. *)
      let p = axiom "P" (Term.Pi (Term.explicit "A", set, prop)) in
      let q = axiom "Q" (Term.Pi (Term.explicit "A", set, set)) in
      let variable_type _ = Term.VSort (Term.VProposition Term.zero_level) in
      let compare type_ left right =
        Unify.equate_argument st ~variable_type 3 type_ left right
      in
      let at head =
        Term.VDef (head, [ Term.EApp { Term.operand_raw = set_value } ])
      in
      compare (at p) (variable 1) (variable 2);
      compare (Term.VRigid (0, [])) (variable 1) (variable 2);
      mismatch (fun () -> compare (at q) (variable 1) (variable 2));
      mismatch (fun () ->
          compare
            (Term.VDef
               ( p,
                 [
                   Term.EApp { Term.operand_raw = set_value };
                   Term.EApp { Term.operand_raw = set_value };
                 ] ))
            (variable 1) (variable 2));
      (* A metavariable among the proofs is solved, also inside the
         evidence wrapper. *)
      let meta = Term.fresh_meta st in
      let proof = at q in
      compare (at p)
        (Term.VDef
           ( Term.erased,
             [ Term.EApp { Term.operand_raw = Term.VFlex (meta, []) } ] ))
        proof;
      assert_eq ~expected:true
        (Unify.convertible st 3 (Term.VFlex (meta, [])) proof));
  it "should synthesize singleton sections with relevant and erased fields"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let unit, inhabitant = unit_record st in
      let nat, _, _ = naturals st in
      let binder =
        { (Term.explicit "n") with Term.visibility = Term.Implicit }
      in
      let section = Term.Pi (binder, Term.Def nat, Term.Def unit) in
      let discarded =
        { (Term.explicit "discarded") with Term.irrelevant = true }
      in
      let record, make =
        record_fixture st ~name:"Sections" ~parameters:0 set
          (fun id ->
            Term.Pi
              ( discarded,
                set,
                Term.Pi (Term.explicit "section", section, Term.Def id) ))
          [
            ( "discarded",
              true,
              fun id -> Term.Pi (Term.explicit "self", Term.Def id, set) );
            ( "section",
              false,
              fun id -> Term.Pi (Term.explicit "self", Term.Def id, section) );
          ]
      in
      let carrier = Term.VDef (record, []) in
      let expected =
        Term.App
          ( Term.App (Term.Con make, Term.Def Term.erased),
            Term.Lam (binder, Term.Con inhabitant) )
      in
      assert_eq ~expected:(Some expected) (Unify.singleton_term st 0 carrier);
      let outer = Term.explicit "index" in
      let function_type =
        eval st [] (Term.Pi (outer, Term.Def nat, Term.Def record))
      in
      assert_eq
        ~expected:(Some (Term.Lam (outer, expected)))
        (Unify.singleton_term st 0 function_type);
      Unify.equate_argument st ~variable_type:no_variable_type 2 carrier
        (variable 0) (variable 1);
      Unify.equate_argument st ~variable_type:no_variable_type 2 carrier
        (variable 1) (variable 0);
      equal_int ~expected:0 (Term.depth st);
      mismatch (fun () ->
          Unify.equate_argument st ~variable_type:no_variable_type 2 carrier
            (variable 2) (variable 1));
      mismatch (fun () ->
          Unify.equate_argument st ~variable_type:no_variable_type 2 carrier
            (variable 0) (variable 2)));
  it "should use the supplied parameter when constructing a singleton record"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let unit, inhabitant = unit_record st in
      let nat, _, _ = naturals st in
      let a = Term.explicit "A" in
      let box id parameter = Term.App (Term.Def id, parameter) in
      let record, make =
        record_fixture st ~name:"Box" ~parameters:1
          (Term.Pi (a, set, set))
          (fun id ->
            Term.Pi
              ( a,
                set,
                Term.Pi
                  (Term.explicit "contents", Term.Var 0, box id (Term.Var 1)) ))
          [
            ( "contents",
              false,
              fun id ->
                Term.Pi
                  ( a,
                    set,
                    Term.Pi
                      (Term.explicit "self", box id (Term.Var 0), Term.Var 1) )
            );
          ]
      in
      let carrier type_ = eval st [] (box record (Term.Def type_)) in
      assert_eq
        ~expected:(Some (Term.App (Term.Con make, Term.Con inhabitant)))
        (Unify.singleton_term st 0 (carrier unit));
      assert_eq ~expected:None (Unify.singleton_term st 0 (carrier nat));
      assert_eq ~expected:None
        (Unify.singleton_term st 0 (Term.VDef (record, []))));
  it "should stop singleton synthesis at recursive record fields" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let node, _ =
        record_fixture st ~name:"Node" ~parameters:0 set
          (fun id -> Term.Pi (Term.explicit "next", Term.Def id, Term.Def id))
          [
            ( "next",
              false,
              fun id -> Term.Pi (Term.explicit "self", Term.Def id, Term.Def id)
            );
          ]
      in
      let carrier = Term.VDef (node, []) in
      assert_eq ~expected:None (Unify.singleton_term st 0 carrier);
      mismatch (fun () ->
          Unify.equate_argument st ~variable_type:no_variable_type 2 carrier
            (variable 0) (variable 1)));
  it "should report exhausted budgets while searching for singleton terms"
    (fun () ->
      let no_steps = Term.create ~max_steps:0 () in
      let unit, _ = unit_record no_steps in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () ->
          ignore (Unify.singleton_term no_steps 0 (Term.VDef (unit, []))));
      let no_steps = Term.create ~max_steps:0 () in
      let unit, _ = unit_record no_steps in
      let into_unit =
        Term.VPi
          ( Term.explicit "x",
            set_value,
            { Term.env = []; Term.body = Term.Def unit } )
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Unify.singleton_term no_steps 0 into_unit));
      let shallow = Term.create ~max_depth:1 () in
      let unit, _ = unit_record shallow in
      let into_unit =
        Term.VPi
          ( Term.explicit "x",
            set_value,
            { Term.env = []; Term.body = Term.Def unit } )
      in
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (Unify.singleton_term shallow 0 into_unit)))
