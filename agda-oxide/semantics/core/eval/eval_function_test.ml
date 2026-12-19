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
  it "should reopen a nested family with shared independent captures" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let head = add st "pair" set Term.Axiom in
        let values = Array.init 8 (fun i -> Term.VRigid (i, [])) in
        let at = Term.VRigid (8, []) in
        let body =
          Term.App (Term.App (Term.Def head, Term.Var 1), Term.Var 2)
        in
        let rec nest n =
          if n = 0 then at
          else
            let env = cells [ values.((n - 1) mod 8); nest (n - 1) ] in
            Term.VLam (Term.explicit "x", { Term.env; body })
        in
        let close = Eval.close_transport_line st 8 (fun _ -> at) in
        let family = nest 16 in
        let line = close family in
        (match line with
        | Term.VLam (_, closure) ->
            equal_int ~expected:8 (List.length closure.env)
        | _ -> fail "unexpected readback");
        let ordinary = Eval.abstract_line st 8 family in
        List.iter
          (fun point ->
            let read line = Eval.quote st 9 (Eval.apply st line point) in
            assert_eq ~expected:(read ordinary) (read line))
          [ at; values.(0); Term.VLit (Term.Nat 7) ];
        assert_eq ~expected:at (close (nest 17))
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should capture only independent parts of an open universe line" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let head = add st "pair" set Term.Axiom in
        let point = Term.VRigid (1, []) and fixed = Term.VRigid (0, []) in
        let binder = Term.explicit "x" in
        let pair x y = Term.App (Term.App (Term.Def head, x), y) in
        let wall =
          Term.VLam
            ( binder,
              {
                Term.env = cells [ point; fixed ];
                body = pair (Term.Var 1) (Term.Var 2);
              } )
        in
        let value = Eval.apply_global st head [ wall; point ] in
        let ordinary = Eval.abstract_line st 1 in
        let fast value =
          Eval.close_transport_line st 1
            (fun _ -> fail "unexpected readback")
            value
        in
        let line = fast value in
        List.iter
          (fun at ->
            let read line = Eval.quote st 2 (Eval.apply st line at) in
            assert_eq ~expected:(read (ordinary value)) (read line))
          [ fixed; point; Term.VLit (Term.Nat 1) ];
        require (Eval.apply st (fast wall) fixed <> wall) "lost the point";
        let fallback value =
          Eval.close_transport_line st 1 (fun _ -> fixed) value
        in
        let nested =
          Term.VLam
            (binder, { Term.env = cells [ fixed; point ]; body = Term.Var 2 })
        in
        assert_eq ~expected:fixed
          (Eval.apply st (Eval.apply st (fast nested) fixed) point);
        assert_eq ~expected:fixed (fallback (Term.VRigid (2, [])));
        assert_eq ~expected:fixed
          (Eval.with_operand_capture st ~quotation:head ~return:None (fun () ->
               fallback value));
        st.call_inference <- Term.Lossy;
        assert_eq ~expected:fixed (fallback value)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it
    "should preserve dependent domains, annotations and constructor fields \
     while closing a line" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let _, _, suc, _ = naturals st in
        let point = Term.VRigid (1, []) and fixed = Term.VRigid (0, []) in
        let binder =
          {
            (Term.explicit "x") with
            Term.tactic = Some (Term.Var 1);
            transport_levels = Term.Open_levels (Term.Var 0, Term.Var 1);
          }
        in
        let env = cells [ fixed; point ] in
        let domain = Term.VCon (suc, [ { Term.operand_raw = point } ]) in
        let value =
          Term.VPi (binder, domain, { Term.env; body = Term.Var 2 })
        in
        let ordinary = Eval.abstract_line st 1 value in
        let line =
          Eval.close_transport_line st 1
            (fun _ -> fail "unexpected readback")
            value
        in
        List.iter
          (fun at ->
            let read line = Eval.quote st 2 (Eval.apply st line at) in
            assert_eq ~expected:(read ordinary) (read line))
          [ fixed; point; Term.VLit (Term.Nat 7) ];
        let long =
          Term.VLam
            ( Term.explicit "x",
              {
                Term.env = cells (List.init 41 (fun _ -> point));
                body = Term.Var 41;
              } )
        in
        assert_eq ~expected:fixed
          (Eval.close_transport_line st 1 (fun _ -> fixed) long)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should preserve independent captures when transporting a Glue field"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, transp = transport_fixture st in
        let a, pair, kit = Eval_fixture_test.glue_fixture st in
        let tree = Eval_fixture_test.shared_tree st pair in
        let glue =
          add st "Glue" set
            (Term.Primitive (Term.Kan (Term.Glue_type kit, names)))
        in
        let base = Term.VRigid (0, []) and extent = Term.VRigid (1, []) in
        let point = Term.VRigid (2, []) in
        let binder = Term.explicit "x" in
        let split height =
          let equiv =
            Term.VLam (binder, { Term.env = cells [ base ]; body = tree height })
          in
          let side =
            Term.VLam (binder, { Term.env = cells [ point ]; body = Term.Var 1 })
          in
          Eval.apply_global st glue
            [
              Term.zero_level;
              Term.zero_level;
              Term.VDef (a, []);
              point;
              side;
              equiv;
            ]
        in
        let move st arg =
          let start = Term.remaining_steps st in
          let value =
            Eval.transport_field st transp 2 extent Term.zero_level arg
              { Term.operand_raw = base }
          in
          let cost = start - Term.remaining_steps st in
          equal_int ~expected:0 (Term.depth st);
          match value with
          | Term.VDef
              ( id,
                [ Term.EApp b; Term.EApp f; Term.EApp line; Term.EApp levels ]
              ) ->
              equal_int ~expected:transp id;
              assert_eq ~expected:base (Eval.force_operand st b);
              assert_eq ~expected:extent (Eval.force_operand st f);
              (cost, Eval.force_operand st line, Eval.force_operand st levels)
          | _ -> fail "expected a neutral field transport"
        in
        let arg = split 8 in
        let cost, line, levels = move st arg in
        let small, _, _ = move st (split 0) in
        equal_int ~expected:small cost;
        (Term.global st glue).sealed <- true;
        let ordinary, expected, _ = move st arg in
        (Term.global st glue).sealed <- false;
        require (cost < ordinary) "expanded the independent equivalence";
        st.call_inference <- Term.Marked Term.Inference_ids.empty;
        let _, marked, _ = move st arg in
        st.call_inference <- Term.Unique;
        assert_eq ~expected marked;
        List.iter
          (fun p ->
            assert_eq ~expected:Term.zero_level (Eval.apply st levels p);
            let read f = Eval.quote st 3 (Eval.apply st f p) in
            assert_eq ~expected:(read expected) (read line))
          [
            Term.VDef (names.endpoints.zero, []);
            Term.VDef (names.endpoints.one, []);
            point;
          ];
        let limited = Term.fork st ~fuel:(cost - 1) in
        raises ~expected:"Glue field step limit"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (move limited arg))
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should close a long Pi environment through the last body or level read"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let point = Term.VRigid (1, []) and fixed = Term.VRigid (0, []) in
        let env =
          cells (List.init 63 (function 1 | 39 -> point | _ -> fixed))
        in
        let binder = Term.explicit "x" in
        let pi d k body =
          Term.VPi
            ( {
                binder with
                Term.transport_levels = Term.Open_levels (Term.Var d, Term.Var k);
              },
              point,
              { Term.env; body } )
        in
        let close = Eval.close_transport_line st 1 (fun _ -> fixed) in
        let compare value =
          let line = close value in
          let ordinary = Eval.abstract_line st 1 value in
          List.iter
            (fun at ->
              let read line = Eval.quote st 2 (Eval.apply st line at) in
              assert_eq ~expected:(read ordinary) (read line))
            [ fixed; point; Term.VLit (Term.Nat 7) ]
        in
        compare (Term.VLam (binder, { Term.env; body = Term.Var 40 }));
        compare (pi 1 0 (Term.Var 40));
        compare (pi 39 1 (Term.Var 1));
        compare (pi 0 39 (Term.Var 2));
        compare (Term.VPi (binder, point, { Term.env; body = Term.Var 0 }));
        let fallback v = assert_eq ~expected:fixed (close v) in
        fallback (pi 1 0 (Term.Var 41));
        fallback (pi 40 0 (Term.Var 2));
        fallback (pi 1 40 (Term.Var 2));
        fallback (pi 0 1 (Term.Var 63));
        fallback
          (Term.VPi
             ( { binder with tactic = Some (Term.Var 41) },
               point,
               { Term.env; body = Term.Var 1 } ));
        let rec long n body =
          if n = 0 then body else long (n - 1) (Term.Lam (binder, body))
        in
        fallback (pi 1 0 (long 65 (Term.Var 0)))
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
