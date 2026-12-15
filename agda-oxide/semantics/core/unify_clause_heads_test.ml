let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let set, set_value, eval, variable =
  Unify_fixture_test.(set, set_value, eval, variable)

let selection, datatype_family, naturals, pair =
  Unify_fixture_test.(selection, datatype_family, naturals, pair)

let enumeration, function_of, on_nat =
  Unify_fixture_test.(enumeration, function_of, on_nat)

let register it =
  it "should solve, fail, or postpone a blocked call by its candidate clauses"
    (fun () ->
      let st = Term.create ~max_steps:8192 () in
      let nat, zero, suc = naturals st in
      let three, constructors = enumeration st in
      let a = constructors.(0)
      and b = constructors.(1)
      and c = constructors.(2) in
      let arrow = Term.Pi (Term.explicit "n", Term.Def nat, Term.Def three) in
      let call name tree =
        let id = function_of st name arrow tree in
        fun argument ->
          eval st [ argument ] (Term.App (Term.Def id, Term.Var 0))
      in
      let f =
        call "f" (on_nat nat (Term.Body (Term.Con a)) (Term.Body (Term.Con b)))
      in
      let g =
        call "g" (on_nat nat (Term.Body (Term.Con a)) (Term.Body (Term.Con a)))
      in
      let hole () =
        let meta = Term.fresh_meta st in
        (meta, Term.VFlex (meta, []))
      in
      let constant id = Term.VCon (id, []) in
      let probe expected left right =
        assert_eq ~expected (Unify.probe_equate st 0 left right)
      in
      (* The zero clause alone returns [a]. *)
      let meta, input = hole () in
      Unify.equate st 0 (f input) (constant a);
      require (Term.meta_solved st meta) "the zero clause was not inverted";
      require
        (Unify.convertible st 0 (Term.VFlex (meta, [])) (Term.VCon (zero, [])))
        "expected zero";
      probe Unify.Fits (snd (hole ()) |> f) (constant b);
      probe Unify.Different (snd (hole ()) |> f) (constant c);
      probe Unify.Different (constant c) (snd (hole ()) |> f);
      probe Unify.Waits (snd (hole ()) |> g) (constant a);
      (* Another call of [f] stuck for good: [f] cannot reduce to itself, so
         the arguments are compared. *)
      let k =
        Term.add_global st ~name:"k" ~type_:(Term.Def nat)
          ~type_value:(eval st [] (Term.Def nat))
          Term.Axiom
      in
      let stuck = f (Term.VDef (k, [])) in
      let meta, input = hole () in
      Unify.equate st 0 (f input) stuck;
      require
        (Unify.convertible st 0 (Term.VFlex (meta, [])) (Term.VDef (k, [])))
        "expected the arguments to be compared";
      (* A value with no head, such as a literal without a constructor
         form, waits. *)
      probe Unify.Waits (snd (hole ()) |> f) (Term.VLit (Term.Character 0));
      (* A clause that waits for another argument does not reduce, so the
         inversion is undone. *)
      let two =
        function_of st "two"
          (Term.Pi
             ( Term.explicit "n",
               Term.Def nat,
               Term.Pi (Term.explicit "m", Term.Def nat, Term.Def three) ))
          (Term.Bind
             (Term.Bind
                (Term.Split
                   {
                     slot = 0;
                     data = nat;
                     branches =
                       [:
                         Some
                           ( 0,
                             Term.Split
                               {
                                 slot = 1;
                                 data = nat;
                                 branches =
                                   [:
                                     Some (0, Term.Body (Term.Con a));
                                     Some (1, Term.Body (Term.Con c));
                                   :];
                                 index_refinements = None;
                               } );
                         Some (1, Term.Body (Term.Con b));
                       :];
                     index_refinements = None;
                   })))
      in
      let both left right =
        eval st [ right; left ]
          (Term.App (Term.App (Term.Def two, Term.Var 1), Term.Var 0))
      in
      let first, left = hole () in
      let second_meta = Term.fresh_meta st in
      let select, _ = selection ~result_type:(fun _ -> Term.Def nat) st in
      let blocked_second =
        select
          (Term.VFlex (second_meta, []))
          (Term.VFlex (Term.fresh_meta st, []))
      in
      probe Unify.Waits (both left blocked_second) (constant a);
      assert_eq ~expected:false (Term.meta_solved st first);
      (* A literal pattern is compared as the literal. *)
      let literal =
        function_of st "literal" arrow
          (Term.Bind
             (Term.Split_literal
                {
                  slot = 0;
                  cases = [: (Term.Nat 3, Term.Body (Term.Con a)) :];
                  fallback = Term.Body (Term.Con b);
                }))
      in
      let literal_meta, input = hole () in
      Unify.equate st 0
        (eval st [ input ] (Term.App (Term.Def literal, Term.Var 0)))
        (constant a);
      require
        (Unify.convertible st 0
           (Term.VFlex (literal_meta, []))
           (Term.VLit (Term.Nat 3)))
        "expected the literal";
      let axiom =
        Term.add_global st ~name:"ax" ~type_:(Term.Def three)
          ~type_value:(eval st [] (Term.Def three))
          Term.Axiom
      in
      (* A clause that needs more arguments than the call has is not used. *)
      let lazy_ =
        function_of st "lazy"
          (Term.Pi
             ( Term.explicit "n",
               Term.Def nat,
               Term.Pi (Term.explicit "m", Term.Def nat, Term.Def three) ))
          (on_nat nat (Term.Bind (Term.Body (Term.Con a)))
             (Term.Bind (Term.Body (Term.Con b))))
      in
      probe Unify.Waits
        (eval st [ snd (hole ()) ] (Term.App (Term.Def lazy_, Term.Var 0)))
        (Term.VDef (axiom, []));
      (* Applied to more arguments than its patterns, a clause keeps a head
         only if no argument can eliminate it: the record constructor of a
         pair can be projected. *)
      let mk, _, _ = pair st ~irrelevant:false in
      let over =
        function_of st "over"
          (Term.Pi
             ( Term.explicit "n",
               Term.Def nat,
               Term.Pi (Term.explicit "r", set, set) ))
          (Term.Bind
             (Term.Bind
                (Term.Split
                   {
                     slot = 0;
                     data = nat;
                     branches =
                       [:
                         Some (0, Term.Body (Term.Def axiom));
                         Some (1, Term.Body (Term.Var 1));
                       :];
                     index_refinements = None;
                   })))
      in
      let pair_value =
        Term.VCon
          ( mk,
            [
              { Term.operand_raw = set_value }; { Term.operand_raw = set_value };
            ] )
      in
      probe Unify.Waits
        (eval st
           [ Term.VLit (Term.Nat 1); pair_value; snd (hole ()) ]
           (Term.App
              ( Term.App (Term.App (Term.Def over, Term.Var 2), Term.Var 1),
                Term.Var 0 )))
        (Term.VDef
           (axiom, [ Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 1) } ]));
      (* A dot pattern is compared after the patterns it uses. *)
      let forced =
        function_of st "forced"
          (Term.Pi
             ( Term.explicit "n",
               Term.Def nat,
               Term.Pi (Term.explicit "m", Term.Def nat, Term.Def three) ))
          (Term.Bind
             (Term.Bind
                (Term.Split
                   {
                     slot = 1;
                     data = nat;
                     branches =
                       [:
                         Some (0, Term.Body (Term.Con a));
                         Some (1, Term.Body (Term.Con b));
                       :];
                     index_refinements =
                       Some
                         [:
                           [ (1, Term.Lit (Term.Nat 0)) ];
                           [ (2, Term.App (Term.Con suc, Term.Var 0)) ];
                         :];
                   })))
      in
      let index_meta, index = hole () and _, value = hole () in
      Unify.equate st 0
        (eval st [ value; index ]
           (Term.App (Term.App (Term.Def forced, Term.Var 1), Term.Var 0)))
        (constant b);
      match Eval.force st (Term.VFlex (index_meta, [])) with
      | Term.VCon (head, [ _ ]) -> assert_eq ~expected:suc head
      | _ -> fail "expected the index to be a successor");
  it "should compare partial applications of a function by eta" (fun () ->
      (* Upstream's [equalFun]: [f ?m] and [f x] are applied to a fresh
         variable and unfold, so their arguments are not compared. *)
      let st = Term.create ~max_steps:4096 () in
      let nat, _, _ = naturals st in
      let unknown = Term.Body (Term.Lam (Term.explicit "y", Term.Var 0)) in
      let f =
        function_of st "f"
          (Term.Pi
             ( Term.explicit "n",
               Term.Def nat,
               Term.Pi (Term.explicit "m", Term.Def nat, Term.Def nat) ))
          (Term.Bind (on_nat nat unknown unknown))
      in
      let partial argument =
        Term.VDef (f, [ Term.EApp { Term.operand_raw = argument } ])
      in
      let meta = Term.fresh_meta st in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 1
           (partial (Term.VFlex (meta, [])))
           (partial (variable 0)));
      assert_eq ~expected:Unify.Fits
        (Unify.probe_equate st 1 (partial (variable 0)) (partial (variable 0)));
      (* A datatype does not reduce, so its arguments are compared. *)
      let pair = datatype_family st in
      assert_eq ~expected:Unify.Different
        (Unify.probe_equate st 2
           (Term.VDef (pair, [ Term.EApp { Term.operand_raw = variable 1 } ]))
           (Term.VDef (pair, [ Term.EApp { Term.operand_raw = variable 0 } ]))));
  it "should compare nested partial applications once at each depth" (fun () ->
      let compare eval_mode solve ~max_steps ~max_depth =
        let st = Term.create ~eval_mode ~max_steps ~max_depth () in
        let binder = Term.explicit "_" in
        let arrow = Term.Pi (binder, set, set) in
        let wrap =
          function_of st "wrap"
            (Term.Pi (binder, arrow, arrow))
            (Term.Bind
               (Term.Bind (Term.Body (Term.App (Term.Var 1, Term.Var 0)))))
        in
        let leaf = variable 0 in
        let rec nest n =
          if n = 0 then leaf
          else
            Term.VDef (wrap, [ Term.EApp { Term.operand_raw = nest (n - 1) } ])
        in
        let left = nest 32 and right = nest 32 in
        if solve then Unify.equate st 1 left right
        else assert_eq ~expected:true (Unify.convertible st 1 left right);
        equal_int ~expected:0 (Term.remaining_steps st);
        equal_int ~expected:0 (Term.depth st)
      in
      let once eval_mode solve =
        let check = compare eval_mode solve in
        check ~max_steps:32 ~max_depth:32;
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> check ~max_steps:31 ~max_depth:32);
        raises ~expected:"depth budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Depth -> true | _ -> false)
          (fun () -> check ~max_steps:32 ~max_depth:31)
      in
      List.iter
        (fun mode ->
          once mode false;
          once mode true)
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should inspect empty erased tokens once through nested partial calls"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:33 () in
        let binder = Term.explicit "_" in
        let arrow = Term.Pi (binder, set, set) in
        let wrap =
          function_of st "wrap"
            (Term.Pi (binder, arrow, arrow))
            (Term.Bind
               (Term.Bind (Term.Body (Term.App (Term.Var 1, Term.Var 0)))))
        in
        let rec nest n =
          if n = 0 then Term.VDef (Sys.opaque_identity Term.erased, [])
          else
            Term.VDef (wrap, [ Term.EApp { Term.operand_raw = nest (n - 1) } ])
        in
        Unify.equate st 0 (nest 32) (nest 32);
        equal_int ~expected:0 (Term.remaining_steps st);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ])
