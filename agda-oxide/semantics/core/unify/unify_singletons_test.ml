let equal_int, raises, fail, assert_eq =
  Test.(equal_int, raises, fail, assert_eq)

let set, set_value, eval, variable =
  Unify_fixture_test.(set, set_value, eval, variable)

let no_variable_type, mismatch, record_fixture, unit_record =
  Unify_fixture_test.(no_variable_type, mismatch, record_fixture, unit_record)

let datatype_family, naturals, pair =
  Unify_fixture_test.(datatype_family, naturals, pair)

let register it =
  it "should undo a run that raises and keep one that returns" (fun () ->
      let st = Term.create () in
      let kept = Term.fresh_meta st and undone = Term.fresh_meta st in
      let count = Term.meta_count st in
      let run () =
        Unify.equate st 0 (Term.VFlex (undone, [])) set_value;
        ignore (Term.fresh_meta st);
        raise Exit
      in
      (match Unify.undo_on_error st run with
      | () -> fail "the run returned"
      | exception Exit -> ());
      assert_eq ~expected:false (Term.meta_solved st undone);
      equal_int ~expected:count (Term.meta_count st);
      (* Inside a trial, what a returning run solves is undone with it. *)
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () ->
             Unify.undo_on_error st (fun () ->
                 Unify.equate st 0 (Term.VFlex (kept, [])) set_value)));
      assert_eq ~expected:false (Term.meta_solved st kept);
      Unify.undo_on_error st (fun () ->
          Unify.equate st 0 (Term.VFlex (kept, [])) set_value);
      assert_eq ~expected:true (Term.meta_solved st kept));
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
        (fun () -> ignore (Unify.singleton_term shallow 0 into_unit)));
  it "should require saturated constructor terms and carrier types" (fun () ->
      let st = Term.create () in
      let add name type_ definition =
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          definition
      in
      let hidden, _, _ = pair st ~irrelevant:true in
      let hidden = (Term.constructor_info st hidden).Term.datatype in
      (Term.datatype_info st hidden).Term.irrelevant <- [| true; true |];
      let outcome = datatype_family st in
      let constructor_type =
        Term.Pi
          ( Term.explicit "A",
            set,
            Term.Pi
              ( Term.explicit "B",
                set,
                Term.Pi
                  ( Term.explicit "f",
                    Term.Pi (Term.explicit "_", Term.Var 1, Term.Def hidden),
                    Term.App
                      (Term.App (Term.Def outcome, Term.Var 2), Term.Var 1) ) )
          )
      in
      let answer =
        add "answer" constructor_type
          (Term.Constructor
             {
               Term.datatype = outcome;
               Term.ordinal = 0;
               Term.parameters = 2;
               Term.fields = 1;
               Term.index_fields = None;
             })
      in
      (Term.datatype_info st outcome).Term.constructors <- [| answer |];
      let compare carrier left right =
        let info =
          { (Term.datatype_info st outcome) with Term.parameters = 1 }
        in
        let predicate =
          add "Predicate"
            (Term.Pi (Term.explicit "x", carrier, set))
            (Term.Datatype info)
        in
        let at value =
          Term.VDef (predicate, [ Term.EApp { Term.operand_raw = value } ])
        in
        Unify.equate_types st ~variable_type:no_variable_type 2 (at left)
          (at right)
      in
      let partial = Term.App (Term.Def outcome, Term.Def hidden) in
      let carrier = Term.App (partial, Term.Def hidden) in
      let left = Term.VCon (answer, [ { Term.operand_raw = variable 0 } ]) in
      let right = Term.VCon (answer, [ { Term.operand_raw = variable 1 } ]) in
      compare carrier left right;
      mismatch (fun () -> compare partial left right);
      mismatch (fun () -> compare carrier left (Term.VCon (answer, [])));
      mismatch (fun () ->
          compare carrier left
            (Term.VCon
               ( answer,
                 [
                   { Term.operand_raw = variable 1 };
                   { Term.operand_raw = variable 1 };
                 ] ))));
  it "should compare dependent constructor fields at the computed index type"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let nat, _, _ = naturals st in
      let unit, _ = unit_record st in
      let add name type_ definition =
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          definition
      in
      let family_type = Term.Pi (Term.explicit "index", Term.Def nat, set) in
      let payload_type =
        let tree =
          Term.Bind
            (Term.Split_literal
               {
                 slot = 0;
                 cases = [: (Term.Nat 0, Term.Body (Term.Def unit)) :];
                 fallback = Term.Body (Term.Def nat);
               })
        in
        add "Payload" family_type
          (Term.Function
             {
               Term.tree = Some tree;
               Term.constant = None;
               Term.builtin = None;
             })
      in
      let info =
        {
          Term.parameters = 0;
          Term.indices = 1;
          Term.constructors = [||];
          Term.record = false;
          Term.eta = false;
          Term.projections = [||];
          Term.transport_parameters = [||];
          Term.irrelevant = [||];
          Term.positive = [||];
          Term.defined = true;
        }
      in
      let packet = add "Packet" family_type (Term.Datatype info) in
      let make_type =
        Term.Pi
          ( Term.explicit "index",
            Term.Def nat,
            Term.Pi
              ( Term.explicit "payload",
                Term.App (Term.Def payload_type, Term.Var 0),
                Term.App (Term.Def packet, Term.Var 1) ) )
      in
      let make =
        add "packet" make_type
          (Term.Constructor
             {
               Term.datatype = packet;
               Term.ordinal = 0;
               Term.parameters = 0;
               Term.fields = 2;
               Term.index_fields = Some [| true; false |];
             })
      in
      info.Term.constructors <- [| make |];
      let compare ~carrier ~index =
        let carrier =
          Term.VDef
            ( packet,
              [ Term.EApp { Term.operand_raw = Term.VLit (Term.Nat carrier) } ]
            )
        in
        let instance value =
          Term.VCon
            ( make,
              [
                { Term.operand_raw = value };
                { Term.operand_raw = Term.VLit (Term.Nat index) };
              ] )
        in
        Unify.equate_argument st ~variable_type:no_variable_type 2 carrier
          (instance (variable 0))
          (instance (variable 1))
      in
      compare ~carrier:0 ~index:0;
      equal_int ~expected:0 (Term.depth st);
      mismatch (fun () -> compare ~carrier:1 ~index:1);
      mismatch (fun () -> compare ~carrier:1 ~index:0));
  it "should retract the literal syntax of a trial predecessor" (fun () ->
      let st = Term.create () in
      let _, _, suc = naturals st in
      let id = Term.fresh_meta st in
      let hole = Term.VFlex (id, []) in
      let successor = Term.VCon (suc, [ { Term.operand_raw = hole } ]) in
      let two = Term.VLit (Term.Nat 2) in
      let remembered () = st.metas.(id).literal_predecessor in
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () ->
             Unify.equate st 0 successor two;
             assert_eq ~expected:true (remembered ())));
      assert_eq ~expected:false (remembered ());
      assert_eq ~expected:false (Term.meta_solved st id);
      Unify.equate st 0 two successor;
      assert_eq ~expected:true (remembered ()));
  it "should compare natural literals with zero and successor constructors"
    (fun () ->
      let st = Term.create () in
      let _, zero, suc = naturals st in
      let zero = Term.VCon (zero, [])
      and suc n = Term.VCon (suc, [ { Term.operand_raw = n } ]) in
      let check value n expected =
        let literal = Term.VLit (Term.Nat n) in
        assert_eq ~expected (Unify.convertible st 0 value literal);
        assert_eq ~expected (Unify.convertible st 0 literal value)
      in
      check zero 0 true;
      check zero 1 false;
      check (suc zero) 1 true;
      check (suc zero) 0 false;
      check (suc (Term.VLit (Term.Nat 2))) 3 true;
      check (suc (Term.VLit (Term.Nat 2))) 2 false)
