let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, add, datatype, complete =
  Eval_fixture_test.(cells, set, add, datatype, complete)

let naturals, transport_fixture = Eval_fixture_test.(naturals, transport_fixture)

let register it =
  it "should track both endpoints through joins and meets" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, _ = transport_fixture st in
        let point = Term.VRigid (1, []) and other = Term.VRigid (0, []) in
        let join x y = Eval.apply_global st names.endpoints.max [ x; y ] in
        let meet x y = Eval.apply_global st names.endpoints.min [ x; y ] in
        let neg x = Eval.apply_global st names.negation [ x ] in
        let opposite = neg point in
        let both = join point opposite in
        let check expected face =
          assert_eq ~expected (Eval.endpoint_faces st 1 face)
        in
        check true both;
        check true (join opposite point);
        check true (join point (join opposite both));
        check true (join both both);
        check true (join both (meet opposite point));
        check false (meet both point);
        check false (meet point opposite);
        check false (join point point);
        check false (join opposite opposite);
        check false (join both other);
        check false (join (neg other) both);
        check false (join both (meet point other));
        let rec share n face =
          if n = 0 then face else share (n - 1) (join face face)
        in
        check true (share 4 both);
        check false (share 5 both)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should share transported domains and codomains at their own binder levels"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, _ = transport_fixture st in
        (* Keep the transport neutral so both abstracted lines are observable. *)
        let observe = add st "observe" set Term.Axiom in
        let rec graph n =
          if n = 0 then Term.VRigid (0, [])
          else
            let child = graph (n - 1) in
            Term.VDef
              ( observe,
                [
                  Term.EApp { Term.operand_raw = child };
                  Term.EApp { Term.operand_raw = child };
                  Term.EApp { Term.operand_raw = Term.VLit (Term.Nat n) };
                ] )
        in
        let value = graph 14 in
        let codomain =
          {
            Term.env = [ { Term.operand_raw = value } ];
            Term.body = Term.App (Term.Var 1, Term.Var 0);
          }
        in
        let identity =
          Eval.eval st [] (Term.Lam (Term.explicit "f", Term.Var 0))
        in
        let face = Term.VDef (names.Term.endpoints.zero, []) in
        let read st =
          Eval.transport_function st observe names 0 Term.zero_level
            Term.Unknown_levels face identity (`Fibrant value) codomain face
        in
        let line shared level = function
          | Term.App (Term.App (_, l), r) as body ->
              assert_eq ~expected:shared (l == r);
              assert_eq ~expected:(Eval.quote st level value) body
          | _ -> fail "missing repeated argument"
        in
        let check_lines shared = function
          | Term.VDef
              ( _,
                [
                  _;
                  _;
                  Term.EApp { Term.operand_raw = Term.VLam (_, family) };
                  _;
                ] ) -> (
              match (family.Term.env, family.body) with
              | ( [
                    {
                      Term.operand_raw =
                        Term.VLam
                          ( _,
                            {
                              Term.env =
                                [
                                  { Term.operand_raw = Term.VLam (_, domain) };
                                  _;
                                  _;
                                  _;
                                ];
                              _;
                            } );
                    };
                  ],
                  Term.App (Term.Lam (_, Term.App (body, Term.Var 0)), _) ) ->
                  line shared 1 domain.Term.body;
                  line shared 2 body
              | _ -> fail "missing transport filler")
          | _ -> fail "lost the transport"
        in
        check_lines true (read st);
        check_lines false
          (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
             (fun () -> read st));
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it
    "should replay a transported function when forcing or projecting its result"
    (fun () ->
      let check pair eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let record = add st "R" set (datatype ~record:true ()) in
        let field = add st "run" set Term.Axiom in
        complete st record [||] [| field |];
        let binder = Term.explicit "i" in
        let result = add st "Pair" set (datatype ~record:true ~eta:true ()) in
        let fst = add st "fst" set Term.Axiom
        and snd = add st "snd" set Term.Axiom in
        let mk =
          add st "mk" set
            (Term.Constructor
               {
                 Term.datatype = result;
                 Term.ordinal = 0;
                 Term.parameters = 0;
                 Term.fields = 2;
                 Term.index_fields = None;
               })
        in
        complete st result [| mk |] [| fst; snd |];
        let codomain = if pair then Term.Def result else set in
        let domain =
          Term.Pi
            ( binder,
              Term.Def names.Term.interval,
              Term.Pi (binder, Term.Def names.interval, codomain) )
        in
        let plan =
          Term.Copattern_field { level = Term.Def Term.level_zero; domain }
        in
        (match (Term.global st record).Term.definition with
        | Term.Datatype info -> info.Term.transport_parameters <- [| plan |]
        | _ -> fail "missing record");
        let constant term = Eval.eval st [] (Term.Lam (binder, term)) in
        let base = Term.VRigid (0, [])
        and i = Term.VRigid (1, [])
        and j = Term.VRigid (2, []) in
        let args =
          [
            constant (Term.Def Term.level_zero);
            constant (Term.Def record);
            Term.VDef (names.endpoints.zero, []);
            base;
          ]
        in
        let moved = Eval.apply_global st transp args in
        let fn = Eval.project st moved 0 field in
        let before = Term.remaining_steps st in
        let applied = Eval.apply st (Eval.apply st fn i) j in
        equal_int ~expected:0 (before - Term.remaining_steps st);
        let suffix =
          [
            Term.EApp { Term.operand_raw = j };
            Term.EApp { Term.operand_raw = i };
            Term.EProj (0, field);
          ]
        in
        let spine = suffix @ Term.spine_of args in
        assert_eq ~expected:(Term.VField_transport (transp, spine)) applied;
        assert_eq
          ~expected:(Eval.quote st 3 (Term.VDef (transp, spine)))
          (Eval.quote st 3 applied);
        equal_int ~expected:3 (Eval.rigid_bound st applied);
        let forced = Eval.force st applied in
        if not pair then assert_eq ~expected:(Term.VRigid (0, suffix)) forced
        else
          List.iteri
            (fun index projection ->
              let expected = Eval.project st forced index projection in
              let before = Term.remaining_steps st in
              let observed = Eval.project st applied index projection in
              equal_int ~expected:0 (before - Term.remaining_steps st);
              assert_eq
                ~expected:
                  (Term.VField_transport
                     (transp, Term.EProj (index, projection) :: spine))
                observed;
              assert_eq ~expected (Eval.force st observed);
              let second = Eval.project st observed 0 fst in
              assert_eq
                ~expected:(Eval.project st expected 0 fst)
                (Eval.force st second);
              assert_eq ~expected:(Eval.quote st 3 expected)
                (Eval.quote st 3 observed);
              let next = Eval.apply st observed j in
              assert_eq
                ~expected:(Eval.quote st 3 (Eval.apply st expected j))
                (Eval.quote st 3 next))
            [ fst; snd ];
        let wrap value =
          Term.VDef
            ( transp,
              Term.EApp { Term.operand_raw = value }
              :: List.tl (Term.spine_of args) )
        in
        let rec chain n arg = if n = 0 then arg else chain (n - 1) (wrap arg) in
        let ready arg =
          Eval.constructor_argument st transp
            (Term.EApp { Term.operand_raw = arg } :: spine)
        in
        let pair_value =
          Term.VCon (mk, [ { Term.operand_raw = i }; { Term.operand_raw = j } ])
        in
        assert_eq ~expected:true (ready pair_value);
        assert_eq ~expected:true (ready (chain 8 pair_value));
        assert_eq ~expected:false (ready (chain 9 pair_value));
        assert_eq ~expected:false
          (ready (wrap (Term.VFlex (Term.fresh_meta st, []))));
        let exhausted = Term.fork st ~fuel:0 in
        raises ~expected:"projection step limit"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () ->
            ignore
              (Eval.constructor_argument exhausted transp
                 (Term.EApp { Term.operand_raw = wrap pair_value } :: spine)));
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter
        (fun mode ->
          check false mode;
          check true mode)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it
    "should keep both projections if the field type or its level needs the \
     parent" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let record name n =
          add st name set (datatype ~record:true ~eta:true ~parameters:n ())
        in
        let outer = record "Outer" 0 and inner = record "Inner" 1 in
        let b = Term.explicit "x" in
        let fst =
          add st "first"
            (Term.Pi (b, Term.Def outer, Term.App (Term.Def inner, Term.Var 0)))
            Term.Axiom
        in
        let snd = add st "second" set Term.Axiom in
        let field id projection plan =
          complete st id [||] [| projection |];
          match (Term.global st id).Term.definition with
          | Term.Datatype info -> info.Term.transport_parameters <- [| plan |]
          | _ -> fail "missing record"
        in
        field outer fst Term.Needs_filler;
        let const body = Eval.eval st [] (Term.Lam (b, body)) in
        let base = Term.VRigid (0, []) in
        let spine =
          [
            Term.EProj (0, fst);
            Term.EApp { Term.operand_raw = base };
            Term.EApp
              { Term.operand_raw = Term.VDef (names.Term.endpoints.zero, []) };
            Term.EApp { Term.operand_raw = const (Term.Def outer) };
            Term.EApp { Term.operand_raw = const (Term.Def Term.level_zero) };
          ]
        in
        let run level domain =
          field inner snd (Term.Independent_field { level; domain });
          Eval.project st (Term.VDef (transp, spine)) 0 snd
        in
        let expected = Term.VDef (transp, Term.EProj (0, snd) :: spine) in
        assert_eq ~expected (run (Term.Var 1) set);
        assert_eq ~expected (run (Term.Def Term.level_zero) (Term.Var 1));
        assert_eq
          ~expected:
            (Term.VRigid (0, [ Term.EProj (0, snd); Term.EProj (0, fst) ]))
          (run (Term.Def Term.level_zero) set);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it
    "should leave path transport and composition under the eliminator until \
     conversion" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let path = add st "PathP" set Term.Axiom in
        let path_elim = add st "apply" set (Term.Primitive Term.Path_apply) in
        let union =
          add st "por" set
            (Term.Primitive (Term.Partial_union names.Term.endpoints))
        in
        let hcomp =
          add st "hcomp" set
            (Term.Primitive (Term.Kan (Term.Homogeneous_composition, names)))
        in
        st.Term.faces <-
          {
            st.faces with
            Term.path;
            Term.path_elim;
            Term.union;
            Term.hcomp;
            Term.endpoints = names.endpoints;
          };
        let level = Term.VLevel (0, []) in
        let constant v =
          Term.VLam
            ( Term.explicit "i",
              {
                Term.env = [ { Term.operand_raw = v } ];
                Term.body = Term.Var 1;
              } )
        in
        let family = constant (Term.VRigid (0, [])) in
        let x = Term.VRigid (1, []) and y = Term.VRigid (2, []) in
        let line =
          constant
            (Term.VDef
               ( path,
                 [
                   Term.EApp { Term.operand_raw = y };
                   Term.EApp { Term.operand_raw = x };
                   Term.EApp { Term.operand_raw = family };
                   Term.EApp { Term.operand_raw = level };
                 ] ))
        in
        let moved =
          Eval.apply_global st transp
            [
              constant level;
              line;
              Term.VDef (names.endpoints.zero, []);
              Term.VRigid (3, []);
            ]
        in
        let at = Term.VRigid (4, []) in
        let field = add st "fst" set Term.Axiom in
        let carrier = Eval.apply st line at in
        let composed =
          Eval.apply_global st hcomp
            [
              level;
              carrier;
              Term.VRigid (5, []);
              Term.VRigid (6, []);
              Term.VRigid (7, []);
            ]
        in
        let observe path point =
          Eval.apply_global st path_elim [ level; family; x; y; path; point ]
        in
        List.iter
          (fun path ->
            let before = Term.remaining_steps st in
            let result = observe path at in
            equal_int ~expected:1 (before - Term.remaining_steps st);
            let spine = Term.spine_of [ level; family; x; y; path; at ] in
            assert_eq ~expected:(Term.VDef (path_elim, spine)) result;
            let before = Term.remaining_steps st in
            let projected = Eval.project st result 0 field in
            equal_int ~expected:0 (before - Term.remaining_steps st);
            assert_eq
              ~expected:(Term.VDef (path_elim, Term.EProj (0, field) :: spine))
              projected;
            assert_eq ~expected:x
              (observe path (Term.VDef (names.endpoints.zero, [])));
            assert_eq ~expected:y
              (observe path (Term.VDef (names.endpoints.one, []))))
          [ moved; composed ];
        (* Demanding the interior still composes the walls and the base. *)
        (match Eval.apply st composed at with
        | Term.VDef
            ( op,
              [
                Term.EApp base;
                Term.EApp { Term.operand_raw = Term.VLam _ };
                _;
                Term.EApp fibre;
                _;
              ] ) ->
            let base = Eval.force_operand st base in
            let fibre = Eval.force_operand st fibre in
            equal_int ~expected:hcomp op;
            assert_eq ~expected:(Term.VRigid (0, [])) fibre;
            assert_eq ~expected:(observe (Term.VRigid (7, [])) at) base
        | _ -> fail "composition did not compute at the requested point");
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ])
