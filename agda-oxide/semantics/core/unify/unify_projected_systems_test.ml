let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, set_value, eval, variable =
  Unify_fixture_test.(cells, set, set_value, eval, variable)

let mismatch = Unify_fixture_test.mismatch
let pair = Unify_fixture_test.pair
let interval = Unify_fixture_test.interval

let register it =
  let partial_pair st =
    let add name primitive =
      Term.add_global st ~name ~type_:set ~type_value:set_value
        (Term.Primitive primitive)
    in
    let zero = add "i0" Term.Interval_zero
    and one = add "i1" Term.Interval_one in
    let names = { Term.zero; one; min = -1; max = -1 } in
    let union = add "or" (Term.Partial_union names) in
    let neg = add "neg" (Term.Interval_negation names) in
    st.Term.faces <- { st.faces with union; endpoints = names };
    let mk, first, second = pair st ~irrelevant:false in
    (names, union, neg, mk, first, second)
  in
  let projected_system st =
    let names, union, neg, mk, first, second = partial_pair st in
    let binder = Term.explicit "o" in
    let side x y =
      Term.VLam
        ( binder,
          {
            Term.env = [ { Term.operand_raw = x }; { Term.operand_raw = y } ];
            body = Term.App (Term.App (Term.Con mk, Term.Var 1), Term.Var 2);
          } )
    in
    let system ?(invert = false) left right =
      let i = variable 0 in
      let face =
        if invert then Term.VDef (neg, [ Term.EApp { Term.operand_raw = i } ])
        else i
      in
      Term.VDef
        ( union,
          Term.spine_of [ set_value; face; variable 1; set_value; left; right ]
        )
    in
    let project ?(proof = Term.erased) field value =
      let call = Term.App (Term.Var 1, Term.App (Term.Def proof, Term.Var 0)) in
      Term.VLam
        ( binder,
          {
            Term.env = [ { Term.operand_raw = value } ];
            body = Term.Proj (call, field, if field = 0 then first else second);
          } )
    in
    (names, side, system, project)
  in
  it "should restrict both projections after choosing a partial element"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:200_000 () in
        let names, side, system, project = projected_system st in
        let left = side (variable 0) (variable 1)
        and right = side (variable 1) (variable 0) in
        let observe map v =
          Eval.apply st
            (Unify.substitute_faces st names 2 map v)
            (Term.VDef (Term.erased, []))
        in
        let test invert endpoint field =
          let map = [ (0, endpoint) ] in
          let v = project field (system ~invert left right) in
          let expected = observe map v in
          let fixed =
            Term.VDef ((if endpoint then names.one else names.zero), [])
          in
          assert_eq
            ~expected:
              (if field = 0 = (endpoint <> invert) then fixed else variable 1)
            expected;
          Eval.with_record_lines st (fun () ->
              Term.charge st 12_288;
              assert_eq ~expected (observe map v))
        in
        List.iter
          (fun invert ->
            List.iter
              (fun endpoint ->
                test invert endpoint 0;
                test invert endpoint 1)
              [ true; false ])
          [ true; false ];
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should quote only the selected branch of a projected system" (fun () ->
      let st = Term.create ~max_depth:32 () in
      let names, side, system, project = projected_system st in
      let rec deep n =
        if n = 0 then variable 1
        else Term.VRigid (1, [ Term.EApp { Term.operand_raw = deep (n - 1) } ])
      in
      let v =
        project 0
          (system
             (side (variable 0) (variable 1))
             (side (deep 200) (variable 0)))
      in
      Eval.with_record_lines st (fun () ->
          Term.charge st 12_288;
          let observe point =
            Eval.apply st
              (Unify.substitute_faces st names 2 [ (0, point) ] v)
              set_value
          in
          assert_eq ~expected:(Term.VDef (names.one, [])) (observe true);
          equal_int ~expected:0 (Term.depth st);
          raises ~expected:"depth budget"
            ~matches:(function
              | Term.Resource_exhausted Term.Depth -> true | _ -> false)
            (fun () -> ignore (observe false))));
  it
    "should select a projected branch before scanning captures and after \
     solving" (fun () ->
      let st = Term.create ~max_depth:32 () in
      let names, side, system, project = projected_system st in
      let id = Term.fresh_meta st in
      let pending = Term.VFlex (id, []) in
      let rec deep n =
        if n = 0 then variable 1
        else Term.VRigid (1, Term.spine_of [ deep (n - 1) ])
      in
      let left = side pending (variable 0) in
      let value = project 0 (system left (side (deep 64) (variable 0))) in
      let map = [ (0, true) ] in
      let observe v =
        Eval.apply st (Unify.substitute_faces st names 2 map v) set_value
      in
      Eval.with_record_lines st (fun () ->
          let start = Term.remaining_steps st in
          assert_eq ~expected:pending (observe (project 0 (system left left)));
          let zero = Term.VDef (names.zero, []) in
          Unify.set_solution st id zero;
          assert_eq ~expected:false (Eval.can_reuse_opening st);
          Term.charge st (2048 - (start - Term.remaining_steps st));
          assert_eq ~expected:zero (observe value);
          Term.charge st 12_288;
          assert_eq ~expected:zero (observe value);
          assert_eq ~expected:false (Eval.can_reuse_opening st);
          let declined () =
            match Unify.projected_face st names 2 map value with
            | Null -> ()
            | This _ ->
                fail "selected a branch while observing the original call"
          in
          Eval.with_operand_capture st ~quotation:Term.erased ~return:None
            declined;
          st.scope.reading_line <- true;
          declined ();
          st.scope.reading_line <- false);
      equal_int ~expected:0 (Term.depth st);
      (* One step earlier ordinary readback still visits both branches. *)
      Eval.with_record_lines st (fun () ->
          Unify.set_solution st (Term.fresh_meta st) set_value;
          Term.charge st 2047;
          raises ~expected:"depth budget"
            ~matches:(function
              | Term.Resource_exhausted Term.Depth -> true | _ -> false)
            (fun () -> ignore (observe value))));
  it "should pass the same erased evidence to a selected neutral branch"
    (fun () ->
      let st = Term.create () in
      let names, _, system, project = projected_system st in
      let v = project 1 (system (variable 2) (variable 3)) in
      let observe () =
        Eval.apply st
          (Unify.substitute_faces st names 4 [ (0, true) ] v)
          (variable 1)
      in
      let expected = observe () in
      Eval.with_record_lines st (fun () ->
          Term.charge st 12_288;
          assert_eq ~expected (observe ())));
  it "should decline undecided, hidden and noncanonical projected systems"
    (fun () ->
      let st = Term.create () in
      let names, side, system, project = projected_system st in
      let branch = side (variable 1) (variable 0) in
      let union = system branch branch in
      let value = project 0 union and map = [ (0, true) ] in
      let selected m v =
        match Unify.projected_face st names 2 m v with
        | Null -> false
        | This _ -> true
      in
      assert_eq ~expected:false (selected map value);
      Eval.with_record_lines st (fun () ->
          assert_eq ~expected:true (selected map value);
          assert_eq ~expected:false (selected [ (1, true) ] value);
          assert_eq ~expected:false (selected [ (0, true); (1, false) ] value);
          assert_eq ~expected:false
            (selected map (project ~proof:names.zero 0 union));
          assert_eq ~expected:false
            (selected map (project 0 (Eval.apply st union set_value)));
          let head = Term.global st st.faces.union in
          head.sealed <- true;
          assert_eq ~expected:false (selected map value);
          head.sealed <- false;
          st.call_inference <- Term.Lossy;
          assert_eq ~expected:false (selected map value);
          st.call_inference <- Term.Unique;
          st.fuel <- 0;
          raises ~expected:"step budget"
            ~matches:(function
              | Term.Resource_exhausted Term.Steps -> true | _ -> false)
            (fun () -> ignore (selected map value))));
  let glue_field st names level map v =
    match Unify.glue_field st names level map v with
    | Null -> None
    | This x -> Some x
  in
  let quoted_system st =
    let names, union, neg, mk, first, second = partial_pair st in
    let binder = Term.explicit "o" in
    let branch (x, y) =
      Term.Lam (binder, Term.App (Term.App (Term.Con mk, x), y))
    in
    let wall ?(extent = Term.Var 1) ?(proof = Term.erased) ?(swap = false) field
        tail left right =
      let call =
        List.fold_left
          (fun f x -> Term.App (f, x))
          (Term.Def union)
          [
            Term.Def Term.erased;
            Term.App (Term.Def neg, Term.Var 1);
            extent;
            set;
            branch left;
            branch right;
            Term.Def proof;
          ]
      in
      let projection = if field = 0 <> swap then first else second in
      Term.VLam
        ( binder,
          {
            Term.env = { Term.operand_raw = variable 2 } :: cells tail;
            body = Term.Proj (call, field, projection);
          } )
    in
    (names, neg, mk, wall)
  in
  it
    "should agree with ordinary substitution on both fields and both proof \
     slots" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let names, _, _, wall = quoted_system st in
        let proof = Term.VDef (Term.erased, []) in
        let check left right point field expected =
          let v = wall field [ variable 0; variable 1 ] left right in
          let map = [ (2, point) ] in
          let ordinary =
            Eval.apply st (Unify.substitute_faces st names 3 map v) proof
          in
          assert_eq ~expected ordinary;
          assert_eq ~expected:None (glue_field st names 3 map v);
          Eval.with_record_lines st (fun () ->
              Term.charge st 12_288;
              assert_eq ~expected:(Some ordinary) (glue_field st names 3 map v))
        in
        let test = check (Term.Var 2, Term.Var 3) (Term.Var 4, Term.Var 2) in
        test false 0 (Term.VDef (names.zero, []));
        test false 1 (variable 0);
        test true 0 (variable 1);
        test true 1 (Term.VDef (names.one, []));
        let evidence = (Term.Var 0, Term.Var 1) in
        check evidence evidence false 0 proof;
        check evidence evidence true 1 proof;
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should ignore only captures outside the selected field under binders"
    (fun () ->
      let st = Term.create () in
      let names, _, _, wall = quoted_system st in
      let meta = Term.fresh_meta st in
      let tail =
        [
          Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 2 } ]);
          variable 1;
        ]
      in
      let lam slot = Term.Lam (Term.explicit "x", Term.Var slot) in
      let pair = (lam 5, lam 4) in
      let select point field =
        glue_field st names 3
          [ (2, point) ]
          (wall field tail pair (Term.Var 3, Term.Var 2))
      in
      Eval.with_record_lines st (fun () ->
          Term.charge st 12_288;
          (match select false 0 with
          | Some f ->
              assert_eq ~expected:(variable 1) (Eval.apply st f set_value)
          | None -> fail "lost an independent field");
          assert_eq ~expected:None (select false 1);
          assert_eq ~expected:None (select true 0);
          assert_eq ~expected:(Some (Term.VDef (names.one, []))) (select true 1);
          let repeated =
            wall 0
              [ variable 2 ]
              (Term.Var 3, Term.Var 2) (Term.Var 2, Term.Var 3)
          in
          assert_eq ~expected:None
            (glue_field st names 3 [ (2, false) ] repeated);
          let fallback =
            Unify.substitute_faces st names 3 [ (2, false) ] repeated
          in
          assert_eq
            ~expected:(Term.VDef (names.zero, []))
            (Eval.apply st fallback (Term.VDef (Term.erased, []))));
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:[] (Term.postponed st));
  it "should still solve and reject different images on the active Glue face"
    (fun () ->
      let st = Term.create () in
      let names, _, _, wall = quoted_system st in
      let m = Term.fresh_meta st in
      let lit n = Term.Lit (Term.Nat n) in
      let args inactive active result =
        let at field =
          wall field [] (lit inactive, lit inactive) (active, result)
        in
        Term.spine_of
          [
            Term.zero_level; Term.zero_level; set_value; variable 2; at 0; at 1;
          ]
      in
      let compare left right =
        Eval.with_record_lines st (fun () ->
            Term.charge st 12_288;
            Unify.unify_glue st Solve 3 names left right)
      in
      let left = args 0 (Term.Meta m) (lit 8) in
      compare left (args 1 (lit 4) (lit 8));
      assert_eq ~expected:(Term.VLit (Term.Nat 4))
        (Eval.force st (Term.VFlex (m, [])));
      assert_eq ~expected:[] (Term.postponed st);
      equal_int ~expected:0 (Term.depth st);
      mismatch (fun () -> compare left (args 0 (lit 4) (lit 9))));
  it "should decline a changed split, projection or hidden primitive" (fun () ->
      let st = Term.create () in
      let names, neg, mk, wall = quoted_system st in
      let pair = (Term.Var 2, Term.Var 3) in
      let v = wall 0 [ variable 1 ] pair pair in
      Eval.with_record_lines st (fun () ->
          Term.charge st 12_288;
          let get map v = glue_field st names 3 map v in
          let miss v = assert_eq ~expected:None (get [ (2, true) ] v) in
          assert_eq ~expected:None (get [ (2, true); (1, false) ] v);
          assert_eq ~expected:None (get [ (1, true) ] v);
          miss (wall ~extent:(Term.Var 2) 0 [ variable 1 ] pair pair);
          miss (wall ~proof:names.one 0 [ variable 1 ] pair pair);
          miss (wall ~swap:true 0 [ variable 1 ] pair pair);
          List.iter
            (fun id ->
              let head = Term.global st id in
              head.sealed <- true;
              miss v;
              head.sealed <- false)
            [ st.faces.union; neg; mk; (Term.constructor_info st mk).datatype ];
          st.call_inference <- Term.Lossy;
          miss v;
          st.call_inference <- Term.Unique;
          assert_eq
            ~expected:(Some (Term.VDef (names.one, [])))
            (get [ (2, true) ] v);
          Unify.set_solution st (Term.fresh_meta st) set_value;
          miss v));
  it "should bound the slot and syntax walks and charge every checked cell"
    (fun () ->
      let st = Term.create () in
      let names, _, _, wall = quoted_system st in
      let limit = min 48 (Sys.int_size - 1) in
      let pair = (Term.Var 2, Term.Var 2) in
      let get tail p = glue_field st names 3 [ (2, true) ] (wall 0 tail p p) in
      let rec deep n =
        if n = 0 then Term.Var 2 else Term.Lam (Term.explicit "x", deep (n - 1))
      in
      Eval.with_record_lines st (fun () ->
          Term.charge st 12_288;
          assert_eq ~expected:None (get [ variable 2 ] (deep 64, Term.Var 2));
          let tail = List.init (limit - 1) (fun _ -> variable 0) in
          assert_eq ~expected:None (get (variable 1 :: tail) pair);
          let before = Term.remaining_steps st in
          assert_eq ~expected:(Some (Term.VDef (names.one, []))) (get tail pair);
          equal_int ~expected:(limit + 1) (before - Term.remaining_steps st);
          Term.charge st (Term.remaining_steps st - limit);
          raises ~expected:"step budget"
            ~matches:(function
              | Term.Resource_exhausted Term.Steps -> true | _ -> false)
            (fun () -> ignore (get tail pair))));
  it "should share readback only between sibling faces with unchanged solutions"
    (fun () ->
      let run eval_mode solve =
        let st = Term.create ~eval_mode () in
        let zero, one, _, _, _ = interval st in
        let id = function
          | Term.VDef (id, []) -> id
          | _ -> fail "expected endpoint"
        in
        let names =
          {
            Term.zero = id zero;
            Term.one = id one;
            Term.min = -1;
            Term.max = -1;
          }
        in
        let meta = Term.fresh_meta st in
        let meet =
          Term.add_global st ~name:"meet" ~type_:set ~type_value:set_value
            (Term.Primitive Term.Interval_min)
        in
        let value =
          Term.VLam
            ( Term.explicit "o",
              {
                Term.env = [ { Term.operand_raw = variable 0 } ];
                Term.body =
                  Term.App
                    ( Term.App (Term.Def meet, Term.Var 1),
                      Term.Def names.Term.one );
              } )
        in
        let maps = [ [ (0, false) ]; [ (0, true) ] ] in
        let seen = ref [] in
        Unify.compare_faces st names 1 maps value value (fun _ a b ->
            assert_eq ~expected:a b;
            if solve && !seen = [] then Unify.set_solution st meta one;
            seen := a :: !seen);
        assert_eq ~expected:[ one; zero ] !seen;
        equal_int ~expected:0 (Term.depth st);
        Term.remaining_steps st
      in
      List.iter
        (fun mode ->
          let invalidated = run mode true in
          equal_int ~expected:(invalidated + 2) (run mode false))
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should restrict a local composition to its variable face" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let zero, one, _, join, negate = interval st in
        let endpoint = function
          | Term.VDef (id, []) -> id
          | _ -> fail "expected endpoint"
        in
        let names =
          { Term.zero = endpoint zero; one = endpoint one; min = -1; max = -1 }
        in
        let carrier = variable 0 and i = variable 1 in
        let side point =
          let proof = { (Term.explicit "o") with Term.irrelevant = true } in
          Term.VLam
            ( Term.explicit "j",
              {
                Term.env =
                  [
                    { Term.operand_raw = variable 2 };
                    { Term.operand_raw = point };
                  ];
                body =
                  Term.Lam
                    ( proof,
                      Term.App (Term.App (Term.Var 2, Term.Var 1), Term.Var 3)
                    );
              } )
        in
        let spine ?(target = carrier) ?(face = i) ?(base = variable 3) point =
          Term.spine_of [ Term.zero_level; target; face; side point; base ]
        in
        let kan = { Term.interval = -1; endpoints = names; negation = -1 } in
        let hcomp =
          Term.add_global st ~name:"hcomp" ~type_:set ~type_value:set_value
            (Term.Primitive (Term.Kan (Term.Homogeneous_composition, kan)))
        in
        st.faces <- { st.faces with hcomp; endpoints = names };
        let compare a b =
          Unify.equate st 5 (Term.VDef (hcomp, a)) (Term.VDef (hcomp, b))
        in
        let left = spine i and right = spine one in
        compare left right;
        compare right left;
        assert_eq ~expected:[] (Term.postponed st);
        let reject other = mismatch (fun () -> compare left other) in
        reject (spine zero);
        reject (spine ~base:(variable 4) one);
        reject (spine ~target:(variable 4) one);
        reject (spine ~face:(variable 4) one);
        let face = join i (negate i) in
        mismatch (fun () -> compare (spine ~face i) (spine ~face one));
        let swapped = join (negate i) i in
        (* [i ∨ ~ i] agrees with one on both boundary faces only. *)
        mismatch (fun () -> Unify.equate st 5 face one);
        let wall = spine ~face face and reversed = spine ~face:swapped one in
        compare wall reversed;
        compare reversed wall;
        assert_eq ~expected:[] (Term.postponed st);
        let reject other = mismatch (fun () -> compare wall other) in
        reject (spine ~face:swapped i);
        reject (spine ~face:swapped (negate i));
        reject (spine ~face:swapped ~base:(variable 4) one);
        reject (spine ~face:swapped ~target:(variable 4) one);
        reject (spine ~face:(join (negate (variable 4)) i) one);
        let j = variable 4 in
        let face = join i j in
        let both = spine ~face face in
        compare both (spine ~face one);
        compare (spine ~face:(join j i) one) both;
        mismatch (fun () -> compare both (spine ~face i));
        mismatch (fun () -> compare both (spine ~face j));
        mismatch (fun () -> compare both (spine ~face ~base:j one));
        assert_eq ~expected:[] (Term.postponed st);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should compare systems over applied carriers at ordinary spine cost"
    (fun () ->
      let st = Term.create () in
      let zero, one, _, join, negate = interval st in
      let id = function
        | Term.VDef (id, []) -> id
        | _ -> fail "expected endpoint"
      in
      let names =
        { Term.zero = id zero; Term.one = id one; Term.min = -1; Term.max = -1 }
      in
      let family =
        Term.add_global st ~name:"F"
          ~type_:(Term.Pi (Term.explicit "_", set, set))
          ~type_value:(eval st [] (Term.Pi (Term.explicit "_", set, set)))
          Term.Axiom
      in
      let target =
        Term.VDef (family, [ Term.EApp { Term.operand_raw = variable 0 } ])
      in
      let extent = join (variable 1) (negate (variable 1)) in
      let spine base =
        let proof = { (Term.explicit "o") with Term.irrelevant = true } in
        let sides =
          Term.VLam
            ( Term.explicit "i",
              {
                Term.env = [ { Term.operand_raw = base } ];
                Term.body = Term.Lam (proof, Term.Var 2);
              } )
        in
        Term.spine_of [ Term.zero_level; target; extent; sides; base ]
      in
      let left = spine (variable 2) and right = spine (variable 2) in
      let cost compare =
        let before = Term.remaining_steps st in
        compare left right;
        before - Term.remaining_steps st
      in
      let compare a b = Unify.unify_composition st Read 3 names a b in
      let expected = cost (fun a b -> Unify.unify_spine st Read 3 a b) in
      equal_int ~expected (cost compare);
      mismatch (fun () -> compare left (spine (variable 0))));
  it "should inspect Glue lambdas once and still replay evidence on a face"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let zero, one, _, _, _ = interval st in
        let names =
          {
            Term.interval = -1;
            Term.endpoints = st.Term.faces.endpoints;
            Term.negation = -1;
          }
        in
        let kit =
          {
            Term.equiv_fun = -1;
            Term.fst = -1;
            Term.snd = -1;
            Term.proof = -1;
            centre = -1;
            uniform_paths = Some (-1);
          }
        in
        let glue =
          Term.add_global st ~name:"Glue" ~type_:set ~type_value:set_value
            (Term.Primitive (Term.Kan (Term.Glue_type kit, names)))
        in
        let proof = { (Term.explicit "o") with Term.irrelevant = true } in
        let constant value =
          Term.VLam
            ( proof,
              {
                Term.body = Term.Var 1;
                Term.env = [ { Term.operand_raw = value } ];
              } )
        in
        let argument face side equiv =
          let args =
            [ Term.zero_level; Term.zero_level; set_value; face; side; equiv ]
          in
          [
            Term.EApp
              { Term.operand_raw = Term.VDef (glue, Term.spine_of args) };
          ]
        in
        let inspect mode l r =
          let before = Term.remaining_steps st in
          require (Unify.compare_partial_spine st mode 1 l r) "Glue comparison";
          before - Term.remaining_steps st
        in
        let on_face value =
          argument one (constant set_value) (constant value)
        in
        let token () =
          on_face (Term.VDef (Sys.opaque_identity Term.erased, []))
        in
        let left = token () and right = token () in
        let once = inspect Read left right in
        equal_int ~expected:once (inspect Solve left right);
        let meta = Term.fresh_meta st in
        Term.mark_irrelevant_goal st meta;
        let x = variable 0 in
        let hole = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]) in
        let witness value =
          on_face
            (Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ]))
        in
        ignore (inspect Read (witness hole) (witness x));
        assert_eq ~expected:false (Term.meta_solved st meta);
        ignore (inspect Solve (witness hole) (witness x));
        assert_eq ~expected:x (Eval.force st hole);
        (* An empty face cannot determine the body of a missing function.
           Compare that argument whole in solving mode. *)
        let missing = Term.fresh_meta st in
        let side = Term.VFlex (missing, []) in
        let constant_side =
          Term.VLam (proof, { Term.env = []; Term.body = set })
        in
        let empty side = argument zero side constant_side in
        ignore (inspect Solve (empty side) (empty constant_side));
        assert_eq ~expected:true (Term.meta_solved st missing);
        assert_eq ~expected:[] (Term.postponed st)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ])
