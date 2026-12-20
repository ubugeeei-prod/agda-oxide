let require, fail, assert_eq = Test.(require, fail, assert_eq)

let set, set_value, eval, variable =
  Unify_fixture_test.(set, set_value, eval, variable)

let mismatch = Unify_fixture_test.mismatch
let datatype_family = Unify_fixture_test.datatype_family

let register it =
  let blocked_pair ?(index = `Same) ?(wrong_constructor = false)
      ?(last = Term.explicit "") () =
    let st = Term.create () in
    let data, zero, suc = Unify_fixture_test.naturals st in
    let function_of = Unify_fixture_test.function_of st in
    let nat = Term.Def data in
    let binder = Term.explicit "" in
    let zero = Term.Con zero in
    let one = Term.App (Term.Con suc, zero) in
    let add name type_ =
      Term.add_global st ~name ~type_ ~type_value:(eval st [] type_) Term.Axiom
    in
    let family = add "family" (Term.Pi (binder, nat, set)) in
    let at index = Term.App (Term.Def family, index) in
    let indexed = at zero in
    let signature ?(final = binder) domain =
      Term.Pi (binder, nat, Term.Pi (final, domain, nat))
    in
    let builder =
      function_of "builder" (signature indexed)
        (Unify_fixture_test.on_nat data (Term.Bind (Term.Body zero))
           (Term.Bind (Term.Body one)))
    in
    let hole = Term.fresh_meta st in
    let wrapper_domain =
      match index with
      | `Same -> indexed
      | `Different -> at one
      | `Infer -> at (Term.Meta hole)
    in
    let supplied =
      if index = `Different then Term.Def (add "at_zero" indexed)
      else Term.Var 0
    in
    let body =
      if wrong_constructor then one
      else Term.App (Term.App (Term.Def builder, Term.Var 1), supplied)
    in
    let wrapper =
      function_of "wrapper"
        (signature ~final:last wrapper_domain)
        (Term.Bind (Term.Bind (Term.Body body)))
    in
    let gate = Term.fresh_meta st in
    let input = Term.Meta gate in
    let call head = eval st [] (Term.App (Term.Def head, input)) in
    let left = call builder and right = call wrapper in
    (match left with
    | Term.VBlocked (id, _, blocker) when id = builder && blocker = gate -> ()
    | _ -> fail "the partial builder did not wait on its first argument");
    (st, gate, left, right, hole)
  in
  it "should only try eta on a call blocked by a frozen meta" (fun () ->
      let st, gate, left, right, _ = blocked_pair () in
      assert_eq ~expected:Unify.Waits (Unify.probe_equate st 0 left right);
      assert_eq ~expected:false (Term.meta_solved st gate);
      Term.freeze_meta st gate;
      assert_eq ~expected:false (Unify.convertible st 0 left right);
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 0 left right);
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 0 right left);
      assert_eq ~expected:false (Term.meta_solved st gate));
  it "should retain blocked equations with different types or results"
    (fun () ->
      let last = Term.explicit "" in
      List.iter
        (fun (st, gate, left, right, _) ->
          Term.freeze_meta st gate;
          assert_eq ~expected:Unify.Waits (Unify.probe_equate st 0 left right);
          assert_eq ~expected:Unify.Waits (Unify.probe_equate st 0 right left);
          assert_eq ~expected:false (Term.meta_solved st gate))
        [
          blocked_pair ~index:`Different ();
          blocked_pair ~wrong_constructor:true ();
          blocked_pair ~last:{ last with visibility = Term.Implicit } ();
          blocked_pair ~last:{ last with erased = true } ();
          blocked_pair ~last:{ last with irrelevant = true } ();
        ]);
  it "should roll back an inferred domain if the application still waits"
    (fun () ->
      List.iter
        (fun wrong_constructor ->
          let st, gate, left, right, hole =
            blocked_pair ~index:`Infer ~wrong_constructor ()
          in
          Term.freeze_meta st gate;
          Unify.equate st 0 left right;
          assert_eq ~expected:(not wrong_constructor) (Term.meta_solved st hole);
          assert_eq
            ~expected:(if wrong_constructor then 1 else 0)
            (List.length (Term.postponed st));
          assert_eq ~expected:false (Term.meta_solved st gate))
        [ false; true ]);
  it "should charge eta work to the enclosing checking budget" (fun () ->
      let st, gate, left, right, _ = blocked_pair () in
      Term.freeze_meta st gate;
      let fuel = st.fuel in
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 0 left right);
      let spent = fuel - st.fuel in
      let limited, gate, left, right, _ = blocked_pair () in
      Term.freeze_meta limited gate;
      limited.fuel <- spent - 1;
      Test.raises ~expected:"checking step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Unify.probe_equate limited 0 left right));
      assert_eq ~expected:false (Term.meta_solved limited gate);
      assert_eq ~expected:[] (Term.postponed limited);
      assert_eq ~expected:0 (Term.depth limited);
      limited.fuel <- spent;
      assert_eq ~expected:Unify.Fits (Unify.probe_equate limited 0 left right));
  it "should compare partial functions using their checked telescopes"
    (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "" in
      let partial ?(last = binder) ?(result = set) name domain body =
        let type_ = Term.Pi (binder, set, Term.Pi (last, domain, result)) in
        let id =
          Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
            (Term.Function
               {
                 Term.tree = Some (Term.Bind (Term.Bind (Term.Body body)));
                 Term.constant = None;
                 Term.builtin = None;
               })
        in
        Eval.apply st (Term.VDef (id, [])) (variable 0)
      in
      let left = partial "left" set (Term.Var 1) in
      let same = partial "same" set (Term.Var 1) in
      let different = partial "different" set (Term.Var 0) in
      let other_domain = partial "other_domain" (Term.Var 0) (Term.Var 1) in
      let irrelevant =
        partial
          ~last:{ binder with Term.irrelevant = true }
          "irrelevant" set (Term.Var 1)
      in
      assert_eq ~expected:true (Unify.convertible st 1 left same);
      assert_eq ~expected:false (Unify.convertible st 1 left different);
      assert_eq ~expected:false (Unify.convertible st 1 left other_domain);
      assert_eq ~expected:false (Unify.convertible st 1 left irrelevant);
      assert_eq ~expected:false (Unify.convertible st 1 irrelevant left);
      let result = Term.Pi (binder, set, set) in
      let captured =
        partial ~result "captured" set (Term.Lam (binder, Term.Var 2))
      in
      let bound = partial ~result "bound" set (Term.Lam (binder, Term.Var 0)) in
      assert_eq ~expected:false (Unify.convertible st 1 captured bound));
  it "should solve partial function universes without leaking trial assignments"
    (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "level"
      and domain = Term.Def Term.level_type in
      let family name =
        let type_ =
          Term.Pi (binder, domain, Term.Sort (Term.Universe (Term.Var 0)))
        in
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          Term.Axiom
      in
      let carrier = family "carrier" and other = family "other" in
      let partial name family level =
        let type_ = Term.Pi (binder, domain, Term.Sort (Term.Universe level)) in
        let id =
          Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
            (Term.Function
               {
                 Term.tree =
                   Some
                     (Term.Bind (Term.Body (Term.App (Term.Def family, level))));
                 Term.constant = None;
                 Term.builtin = None;
               })
        in
        Term.VDef (id, [])
      in
      let universe = Term.fresh_meta st in
      let inferred = partial "inferred" carrier (Term.Meta universe) in
      let expected = partial "expected" carrier (Term.Def Term.level_zero) in
      let different = partial "different" other (Term.Def Term.level_zero) in
      assert_eq ~expected:false (Unify.convertible st 0 inferred expected);
      assert_eq ~expected:Unify.Different
        (Unify.probe_equate st 0 inferred different);
      assert_eq ~expected:false (Term.meta_solved st universe);
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 0 inferred expected);
      assert_eq ~expected:false (Term.meta_solved st universe);
      assert_eq ~expected:true (Unify.try_equate st 0 inferred expected);
      assert_eq ~expected:true (Term.meta_solved st universe));
  it "should compare a partial datatype with its eta-expanded alias" (fun () ->
      let st = Term.create () in
      let data = datatype_family st and other = datatype_family st in
      let binder = Term.explicit "" in
      let type_ = Term.Pi (binder, set, Term.Pi (binder, set, set)) in
      let alias name first second =
        let body =
          Term.App (Term.App (Term.Def data, Term.Var first), Term.Var second)
        in
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (Term.Function
             {
               Term.tree = Some (Term.Bind (Term.Bind (Term.Body body)));
               Term.constant = None;
               Term.builtin = None;
             })
      in
      let applied id = Eval.apply st (Term.VDef (id, [])) (variable 0) in
      let family = applied data in
      let equivalent = applied (alias "forward" 1 0) in
      let changed = applied (alias "swap" 0 1) in
      assert_eq ~expected:true (Unify.convertible st 1 family equivalent);
      assert_eq ~expected:true (Unify.convertible st 1 equivalent family);
      assert_eq ~expected:false (Unify.convertible st 1 family changed);
      assert_eq ~expected:false (Unify.convertible st 1 family (applied other)));
  it
    "should ensure that a repeated variable is an argument the solution ignores"
    (fun () ->
      (* ?m x x =?= y is solved by λ a b c. c when y is another argument … *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let x = variable 0 and y = variable 1 in
      Unify.equate st 2
        (Term.VFlex
           ( meta,
             [
               Term.EApp { Term.operand_raw = y };
               Term.EApp { Term.operand_raw = x };
               Term.EApp { Term.operand_raw = x };
             ] ))
        y;
      require (Term.meta_solved st meta)
        "a repeated variable blocked the solution";
      require
        (Eval.quote st 0 (eval st [] (Term.Meta meta))
        = Term.Lam
            ( Term.explicit "x",
              Term.Lam
                (Term.explicit "x", Term.Lam (Term.explicit "x", Term.Var 0)) )
        )
        "the wrong solution was recorded";
      (* … and by a constant when the other side has no variable at all. *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VFlex
           ( meta,
             [
               Term.EApp { Term.operand_raw = x };
               Term.EApp { Term.operand_raw = x };
             ] ))
        set_value;
      require (Term.meta_solved st meta) "a constant was not a solution";
      (* A solution that needs the repeated variable is not chosen: it could
     mean either position. *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VFlex
           ( meta,
             [
               Term.EApp { Term.operand_raw = x };
               Term.EApp { Term.operand_raw = x };
             ] ))
        x;
      require
        (not (Term.meta_solved st meta))
        "a position was chosen for a repetition";
      require (Term.postponed st <> []) "the equation was dropped");
  it
    "should ensure that a repetition restricts the metavariable to what is \
     mentioned" (fun () ->
      (* ?g f x y x =?= f x cannot be solved, but it shows that y is of no use;
     ?g f x y y =?= f y is then ?n f x y =?= f y, a pattern. *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let f = variable 0 and x = variable 1 and y = variable 2 in
      let applied argument =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = argument } ])
      in
      let spine last =
        [
          Term.EApp { Term.operand_raw = last };
          Term.EApp { Term.operand_raw = y };
          Term.EApp { Term.operand_raw = x };
          Term.EApp { Term.operand_raw = f };
        ]
      in
      Unify.equate st 3 (Term.VFlex (meta, spine x)) (applied x);
      require (Term.meta_solved st meta) "the metavariable was not restricted";
      (match Eval.force st (Term.VFlex (meta, spine x)) with
      | Term.VFlex (restricted, [ Term.EApp _; Term.EApp _; Term.EApp _ ]) ->
          require (restricted <> meta) "the same metavariable"
      | _ ->
          fail "the restricted metavariable keeps f, x, and the last argument");
      Unify.equate st 3 (Term.VFlex (meta, spine y)) (applied y);
      require
        (Eval.quote st 3 (Eval.force st (Term.VFlex (meta, spine y)))
        = Term.App (Term.Var 2, Term.Var 0))
        "the second equation did not solve it";
      (* Both equations hold of the solution. *)
      require
        (Eval.quote st 3 (Eval.force st (Term.VFlex (meta, spine x)))
        = Term.App (Term.Var 2, Term.Var 1))
        "the first equation fails for the solution";
      (* With nothing to drop, nothing is restricted. *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 2
        (Term.VFlex
           ( meta,
             [
               Term.EApp { Term.operand_raw = x };
               Term.EApp { Term.operand_raw = x };
               Term.EApp { Term.operand_raw = f };
             ] ))
        (applied x);
      require
        (not (Term.meta_solved st meta))
        "a metavariable was restricted for nothing");
  it "should postpone narrowing until a written operand can use its scope"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let f = variable 0 and x = variable 1 in
      let fn =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = f };
            ] )
      in
      let application =
        Eval.apply st fn
          (Term.VRigid (0, [ Term.EApp { Term.operand_raw = x } ]))
      in
      Term.preserve_meta_scope st meta (fun () ->
          Unify.equate st 2 application x;
          assert_eq ~expected:false (Term.meta_solved st meta);
          let checked =
            eval st [ x; f ] (Term.Lam (Term.explicit "u", Term.Var 1))
          in
          Unify.equate st 2 fn checked;
          assert_eq ~expected:true (Term.meta_solved st meta);
          assert_eq ~expected:None (Unify.retry st));
      assert_eq ~expected:[] (Term.postponed st));
  it "should release a preserved scope when checking raises" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let f = variable 0 and x = variable 1 in
      let application =
        Term.VFlex
          ( meta,
            [
              Term.EApp
                {
                  Term.operand_raw =
                    Term.VRigid (0, [ Term.EApp { Term.operand_raw = x } ]);
                };
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = f };
            ] )
      in
      mismatch (fun () ->
          Term.preserve_meta_scope st meta (fun () ->
              Unify.equate st 2 application x;
              raise Term.Mismatch));
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:true (Term.meta_solved st meta));
  it "should immediately retry an intersection of distinct pattern heads"
    (fun () ->
      let check ?(both = false) ?(duplicate = false) ?(frozen = false)
          ?(ordinary = false) ?(protected = false) reverse =
        let st = Term.create () in
        let family = Term.fresh_meta st and hole = Term.fresh_meta st in
        if not ordinary then Term.keep_meta st family;
        if frozen then Term.freeze_meta st family;
        if both then Term.keep_meta st hole;
        let apply i = Term.EApp { Term.operand_raw = variable i } in
        let left = Term.VFlex (family, [ apply 2; apply 0 ]) in
        let right =
          Term.VFlex
            ( hole,
              if duplicate then [ apply 1; apply 1; apply 0 ]
              else [ apply 1; apply 0 ] )
        in
        let solve () =
          if reverse then Unify.equate st 3 right left
          else Unify.equate st 3 left right
        in
        if protected then
          Term.preserve_meta_scope st (if reverse then family else hole) solve
        else solve ();
        let narrowed = not (both || duplicate || frozen || protected) in
        assert_eq ~expected:narrowed (Term.meta_solved st hole);
        assert_eq ~expected:narrowed (Term.meta_solved st family);
        if narrowed then (
          require (Term.postponed st = []) "scope equation still blocked";
          require
            (Unify.convertible st 3 left right)
            "original equation changed")
      in
      check false;
      check true;
      check ~ordinary:true false;
      check ~ordinary:true true;
      check ~both:true false;
      check ~duplicate:true false;
      check ~frozen:true false;
      check ~protected:true false;
      check ~ordinary:true ~protected:true false;
      check ~ordinary:true ~protected:true true);
  it
    "should skip solution readback for a projection or constructor after \
     applications" (fun () ->
      let st = Term.create ~max_depth:32 () in
      let _, zero, _ = Unify_fixture_test.naturals st in
      let b = Term.explicit "x" in
      let record, _ =
        Unify_fixture_test.record_fixture st ~name:"Box" ~parameters:0 set
          (fun id -> Term.Pi (b, set, Term.Def id))
          [ ("value", false, fun id -> Term.Pi (b, Term.Def id, set)) ]
      in
      let field = (Term.datatype_info st record).Term.projections.(0) in
      let rec body n =
        if n = 0 then Term.Var 0 else Term.Lam (b, body (n - 1))
      in
      let value = eval st [] (body 64) in
      let app operand_raw = Term.EApp { Term.operand_raw } in
      let check elimination =
        let meta = Term.fresh_meta st in
        let spine =
          [ app (variable 2); app (variable 1); elimination; app (variable 0) ]
        in
        Unify.Metavariables.prune st 3 meta spine value;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected:0 (Term.depth st)
      in
      check (Term.EProj (0, field));
      check (app (Term.VCon (zero, [])));
      Test.raises ~expected:"readback depth"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (Eval.quote st 3 value)));
  it "should prune an applied field only when a rigid input is absent"
    (fun () ->
      let st = Term.create () in
      let b = Term.explicit "x" in
      let fn = Term.Pi (b, set, set) in
      let record, _ =
        Unify_fixture_test.record_fixture st ~name:"Maps" ~parameters:0 set
          (fun id -> Term.Pi (b, fn, Term.Def id))
          [ ("map", false, fun id -> Term.Pi (b, Term.Def id, fn)) ]
      in
      let field = (Term.datatype_info st record).Term.projections.(0) in
      let app value = Term.EApp { Term.operand_raw = value } in
      let map x =
        Term.VRigid (0, [ app x; Term.EProj (0, field); app (variable 2) ])
      in
      let x = variable 1 and y = variable 2 in
      let meta = Term.fresh_meta st in
      let spine = [ app (map x); app y; app (variable 0) ] in
      Unify.Metavariables.prune st 3 meta spine (map x);
      assert_eq ~expected:false (Term.meta_solved st meta);
      let hole = Term.VFlex (meta, spine) in
      Unify.equate st 3 hole (map y);
      require (Unify.retry st = None) "the projected input remained blocked";
      assert_eq ~expected:[] (Term.postponed st);
      require
        (Unify.convertible st 3 hole (map y))
        "the solution lost its receiver");
  it "should prune beside a rigid application and solve the remaining equations"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let from = variable 0 and y = variable 1 and x = variable 2 in
      let to_x = Term.VRigid (3, [ Term.EApp { Term.operand_raw = x } ]) in
      let inverse argument =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = argument } ])
      in
      let unknown argument =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = argument };
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = from };
            ] )
      in
      Unify.equate st 4 (unknown y) (inverse y);
      require
        (not (Term.meta_solved st meta))
        "the duplicate position was chosen";
      Unify.equate st 4 (unknown to_x) (inverse to_x);
      require (Term.meta_solved st meta) "the unused argument was kept";
      require (Unify.retry st = None) "the pruned equations did not solve";
      require (Term.postponed st = []) "the pruned equations remained postponed";
      require
        (Unify.convertible st 4 (unknown y) (inverse y))
        "the solution does not satisfy the first equation";
      require
        (Unify.convertible st 4 (unknown to_x) (inverse to_x))
        "the solution does not satisfy the second equation");
  it "should ensure that a kept metavariable is the one left unsolved"
    (fun () ->
      let x = variable 0 in
      let either order =
        let st = Term.create () in
        let kept = Term.fresh_meta st in
        let other = Term.fresh_meta st in
        Term.keep_meta st kept;
        let kept_value =
          Term.VFlex (kept, [ Term.EApp { Term.operand_raw = x } ])
        in
        let other_value =
          Term.VFlex (other, [ Term.EApp { Term.operand_raw = x } ])
        in
        if order then Unify.equate st 1 kept_value other_value
        else Unify.equate st 1 other_value kept_value;
        require
          (Term.meta_solved st other)
          "the other metavariable was not solved";
        require
          (not (Term.meta_solved st kept))
          "the kept metavariable was solved"
      in
      either true;
      either false;
      (* Of two that are kept, the older is left. *)
      let both order =
        let st = Term.create () in
        let older = Term.fresh_meta st in
        let younger = Term.fresh_meta st in
        Term.keep_meta st older;
        Term.keep_meta st younger;
        let older_value =
          Term.VFlex (older, [ Term.EApp { Term.operand_raw = x } ])
        in
        let younger_value =
          Term.VFlex (younger, [ Term.EApp { Term.operand_raw = x } ])
        in
        if order then Unify.equate st 1 older_value younger_value
        else Unify.equate st 1 younger_value older_value;
        require
          (Term.meta_solved st younger)
          "the younger metavariable was not solved";
        require
          (not (Term.meta_solved st older))
          "the older metavariable was solved"
      in
      both true;
      both false;
      (* Kept is not frozen: against a value it is solved. *)
      let st = Term.create () in
      let kept = Term.fresh_meta st in
      Term.keep_meta st kept;
      Unify.equate st 1
        (Term.VFlex (kept, [ Term.EApp { Term.operand_raw = x } ]))
        set_value;
      require (Term.meta_solved st kept)
        "a kept metavariable was not solved to a value")
