let register it =
  let modes = [ Term.Reference; Term.Cached; Term.Projection; Term.Native ] in
  it "should certify blocked fields only with settled dependencies" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let add name =
          Term.add_global st ~name ~type_:(Term.Sort Term.Level_universe)
            ~type_value:Term.set_zero Term.Axiom
        in
        let f = add "f" in
        let g = add "g" in
        let hole = Term.fresh_meta st in
        let field id x =
          let operand_raw =
            Term.VBlocked (id, Term.spine_of [ x ], Term.rigid)
          in
          { Term.operand_raw }
        in
        let x = Term.VRigid (0, []) in
        let closed ?(other = g) tail =
          Metas.Dependencies.closed_record st ~block:(-1) (( = ) hole)
            (Term.VCon (0, [ field f x; field other tail ]))
        in
        Test.assert_eq ~expected:false (closed x);
        st.scope.completed_globals <- g + 1;
        Test.assert_eq ~expected:false (closed ~other:f x);
        Test.assert_eq ~expected:true (closed x);
        let goal = Term.VFlex (hole, []) in
        Test.assert_eq ~expected:false (closed goal);
        st.metas.(hole).solution <- Some x;
        Test.assert_eq ~expected:true (closed goal);
        st.solution_trail <- Some [];
        Test.assert_eq ~expected:false (closed x)
      in
      List.iter check modes);
  it "should bound a blocked field beside a unary witness only" (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Unique;
        core.retain_calls <- true;
        let x = Term.VRigid (0, []) in
        let blocked args =
          Term.VBlocked (Term.erased, Term.spine_of args, Term.rigid)
        in
        let witness value = Term.VCon (1, [ { Term.operand_raw = value } ]) in
        let test make =
          let hole = Term.fresh_meta core in
          let goal = Term.VFlex (hole, []) in
          let scan ?(block = -1) count tail =
            let first = blocked (List.init count (fun _ -> x)) in
            let fields =
              [ { Term.operand_raw = first }; { Term.operand_raw = make tail } ]
            in
            Metas.retry_readback core ~block (( = ) hole) 1
              (Term.VCon (0, fields))
          in
          (* The pair, two field heads and last operand cost four visits. *)
          Test.assert_eq ~expected:false (scan 1020 x);
          Test.assert_eq ~expected:true (scan 1021 x);
          Test.assert_eq ~expected:false (scan ~block:0 1021 x);
          Test.assert_eq ~expected:true (scan ~block:0 1021 goal);
          Test.assert_eq ~expected:true (scan 1 goal);
          core.metas.(hole).Term.solution <- Some x;
          Test.assert_eq ~expected:false (scan 1 goal);
          Test.assert_eq ~expected:0 (Term.depth core)
        in
        test witness;
        (* A closed pair of blocked fields settles beyond the bound. *)
        let hole = Term.fresh_meta core in
        let scan tail =
          let first = blocked (List.init 1021 (fun _ -> x)) in
          Metas.retry_readback core ~block:(-1) (( = ) hole) 1
            (Term.VCon
               ( 0,
                 [
                   { Term.operand_raw = first };
                   { Term.operand_raw = blocked [ tail ] };
                 ] ))
        in
        Test.assert_eq ~expected:false (scan x);
        Test.assert_eq ~expected:true (scan (Term.VFlex (hole, [])))
      in
      List.iter check modes);
  it "should keep a blocked field pending beside a point or a paired result"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Unique;
        core.retain_calls <- true;
        let hole = Term.fresh_meta core in
        let x = Term.VRigid (0, []) and goal = Term.VFlex (hole, []) in
        let pair a b =
          Term.VCon (0, [ { Term.operand_raw = a }; { Term.operand_raw = b } ])
        in
        let scan ?(block = -1) ?(reverse = false) ?(point = false) count tail =
          let args =
            Term.spine_of
              (List.init count (fun i -> if point && i = 0 then tail else x))
          in
          let stuck = Term.VBlocked (Term.erased, args, Term.rigid) in
          let result =
            if point then x else Term.VCall (1, Term.spine_of [ x ], pair x tail)
          in
          let value =
            if reverse then pair result stuck else pair stuck result
          in
          Metas.retry_readback core ~block (( = ) hole) 1 value
        in
        Test.assert_eq ~expected:false (scan 1019 x);
        Test.assert_eq ~expected:true (scan 1020 x);
        Test.assert_eq ~expected:false (scan ~reverse:true 1020 x);
        Test.assert_eq ~expected:false (scan ~block:0 1020 x);
        Test.assert_eq ~expected:true (scan ~block:0 1020 goal);
        Test.assert_eq ~expected:true (scan 1 goal);
        let point = scan ~point:true in
        Test.assert_eq ~expected:false (point 1021 x);
        Test.assert_eq ~expected:true (point 1022 x);
        Test.assert_eq ~expected:false (point ~reverse:true 1022 x);
        Test.assert_eq ~expected:false (point ~block:0 1022 x);
        Test.assert_eq ~expected:true (point ~block:0 1022 goal);
        Test.assert_eq ~expected:true (point 1 goal);
        core.metas.(hole).Term.solution <- Some x;
        Test.assert_eq ~expected:false (scan 1 goal);
        Test.assert_eq ~expected:false (point 1 goal);
        Test.assert_eq ~expected:0 (Term.depth core)
      in
      List.iter check modes);
  it "should bound a map with paired proofs inside its enclosing pair"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Unique;
        core.retain_calls <- true;
        let hole = Term.fresh_meta core in
        let x = Term.VRigid (0, []) and goal = Term.VFlex (hole, []) in
        let pair a b =
          Term.VCon (0, [ { Term.operand_raw = a }; { Term.operand_raw = b } ])
        in
        let identity =
          Term.VLam (Term.explicit "x", { env = []; body = Term.Var 0 })
        in
        let pending ?(block = -1) value =
          Metas.retry_readback core ~block (( = ) hole) 1 value
        in
        let test map =
          let proof count tail =
            let args = Term.spine_of (List.init count (fun _ -> x)) in
            pair (map args) (pair x tail)
          in
          let whole n tail = pair (proof n tail) identity in
          (* Two constructors, the head and two proof fields cost five
             visits. The outer pair, lambda and body add three more. *)
          Test.assert_eq ~expected:false (pending (proof 1019 x));
          Test.assert_eq ~expected:true (pending (proof 1020 x));
          Test.assert_eq ~expected:false (pending (whole 1016 x));
          Test.assert_eq ~expected:true (pending (whole 1017 x));
          Test.assert_eq ~expected:false (pending ~block:0 (whole 1017 x));
          Test.assert_eq ~expected:true (pending ~block:0 (whole 1017 goal));
          Test.assert_eq ~expected:false
            (pending (pair identity (proof 1020 x)));
          Test.assert_eq ~expected:true (pending (whole 1 goal));
          whole 1 goal
        in
        let rigid = test (fun args -> Term.VRigid (0, args)) in
        let blocked =
          test (fun args -> Term.VBlocked (Term.erased, args, Term.rigid))
        in
        core.metas.(hole).Term.solution <- Some x;
        Test.assert_eq ~expected:false (pending rigid);
        Test.assert_eq ~expected:false (pending blocked);
        Test.assert_eq ~expected:0 (Term.depth core)
      in
      List.iter check modes);
  it "should observe a pending level before opening a record family" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let hole = Term.fresh_meta st in
        let x = Term.VRigid (0, []) in
        let level = Eval.level_maximum st x (Term.VFlex (hole, [])) in
        let binder = Term.explicit "x" in
        let rec nested n =
          if n = 0 then Term.Var 0 else Term.Lam (binder, nested (n - 1))
        in
        let family = Term.VLam (binder, { Term.env = []; body = nested 32 }) in
        let record = Term.VDef (0, Term.spine_of [ x; level; x; family ]) in
        let pending id = id = hole in
        let early = Metas.Dependencies.open_record_level st 1 pending in
        let before = st.fuel in
        Test.assert_eq ~expected:true (early record);
        Test.require
          (before - st.fuel < 16)
          "opened the family before reading the level";
        Test.assert_eq ~expected:true
          (Eval.readback_has_meta st 1 pending record);
        Test.assert_eq ~expected:false
          (Metas.Dependencies.open_record_level st 1 (fun _ -> false) record);
        st.metas.(hole).solution <- Some x;
        Test.assert_eq ~expected:false (early record);
        Term.retract st [ (hole, None) ] ~count:(Term.meta_count st);
        Test.assert_eq ~expected:true (early record);
        st.call_inference <- Term.Unique;
        Test.assert_eq ~expected:false (early record)
      in
      List.iter check modes);
  it "should check a record domain's captures before opening its family"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let data =
          Term.add_global st ~name:"Pair"
            ~type_:(Term.Sort (Term.Universe (Term.Def Term.level_zero)))
            ~type_value:Term.set_zero Term.Axiom
        in
        let identity =
          let level = Term.Def Term.level_type in
          let type_ = Term.Pi (Term.explicit "x", level, level) in
          let tree = Term.Bind (Term.Body (Term.Var 0)) in
          Term.add_global st ~name:"id" ~type_
            ~type_value:(Eval.eval st [] type_)
            (Term.Function { tree = Some tree; constant = None; builtin = None })
        in
        st.scope.completed_globals <- Term.global_count st;
        let m = Term.fresh_meta st in
        let x = Term.VRigid (0, []) in
        let binder = Term.explicit "x" in
        let rec nested n body =
          if n = 0 then body
          else Term.App (Term.Def identity, nested (n - 1) body)
        in
        let family operand_raw body =
          Term.VLam (binder, { Term.env = [ { Term.operand_raw } ]; body })
        in
        let domain value = Term.VDef (data, Term.spine_of [ x; value ]) in
        let record =
          domain (family (Term.VFlex (m, [])) (nested 48 (Term.Var 1)))
        in
        let pending id = id = m in
        let closed ?(block = -1) value =
          Metas.Dependencies.closed_record_domain st ~block pending value
        in
        Test.assert_eq ~expected:false (closed record);
        Test.assert_eq ~expected:false
          (closed (domain (family x (Term.Meta m))));
        st.metas.(m).solution <- Some x;
        let before = st.fuel in
        Test.assert_eq ~expected:true (closed record);
        let fast = before - st.fuel in
        let before = st.fuel in
        Test.assert_eq ~expected:false
          (Eval.readback_has_meta st 1 pending record);
        Test.require
          (fast < 8 && fast < before - st.fuel)
          "opened a closed family";
        Test.assert_eq ~expected:false (closed ~block:0 record);
        Test.assert_eq ~expected:false
          (closed (Term.VDef (data, Term.spine_of (List.init 9 (fun _ -> x)))));
        st.call_inference <- Term.Unique;
        Test.assert_eq ~expected:false (closed record);
        st.call_inference <- Term.Lossy;
        st.solution_trail <- Some [];
        Test.assert_eq ~expected:false (closed record);
        st.solution_trail <- None;
        Term.retract st [ (m, None) ] ~count:(Term.meta_count st);
        Test.assert_eq ~expected:false (closed record)
      in
      List.iter check modes);
  it "should require stable captures and arguments for solved nested pairs"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let id = Term.fresh_meta st and hole = Term.fresh_meta st in
        let cell operand_raw = { Term.operand_raw } in
        let pair a b = Term.VCon (0, [ cell a; cell b ]) in
        let x = Term.VRigid (0, []) and arg = Term.VFlex (hole, []) in
        let nested = pair (pair x x) x in
        let applied v = Term.VFlex (id, Term.spine_of [ v ]) in
        let closed ?(block = -1) v =
          Metas.Dependencies.closed_pair st ~block (( = ) hole) (applied v)
            nested
        in
        let capture v =
          st.metas.(id).solution <-
            Some
              (Term.VLam
                 ( Term.explicit "x",
                   { Term.env = [ cell v ]; body = Term.Var 1 } ))
        in
        Test.assert_eq ~expected:false (closed x);
        capture (pair (pair x arg) x);
        Test.assert_eq ~expected:false (closed x);
        capture (applied x);
        Test.assert_eq ~expected:false (closed x);
        capture nested;
        Test.assert_eq ~expected:true (closed x);
        Test.assert_eq ~expected:false (closed arg);
        st.metas.(hole).solution <- Some x;
        Test.assert_eq ~expected:true (closed arg);
        Term.retract st [ (hole, None) ] ~count:(Term.meta_count st);
        Test.assert_eq ~expected:false (closed arg);
        Test.assert_eq ~expected:false (closed ~block:0 x);
        st.solution_trail <- Some [];
        Test.assert_eq ~expected:false (closed x);
        st.solution_trail <- None;
        st.faces <- { Term.no_faces with path = 0 };
        Test.assert_eq ~expected:false (closed x)
      in
      List.iter check modes);
  it "should carry completed sibling fields across ordinary retries" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:4000000 () in
        st.call_inference <- Term.Lossy;
        let pi =
          Term.VPi
            ( Term.explicit "x",
              Term.set_zero,
              { Term.env = []; body = Term.Var 0 } )
        in
        let expected = Term.VCall (0, [], pi) in
        let parent () =
          {
            Session.obligation_ctx = Context.empty ();
            obligation_meta = Term.VFlex (0, []);
            obligation_type = Term.set_zero;
            obligation_token = 0;
            obligation_mode = Session.Compile_time;
            obligation_irrelevant = false;
            obligation_binder = false;
            obligation_unused_sort = false;
            obligation_field = Null;
          }
        in
        let calls = ref 0 and owner = parent () in
        let a = Metas.field_path 1 0 and b = Metas.field_path 1 1 in
        let run ?(core = st) ?(who = owner) ?(cost = 65536) ?(ty = expected)
            ?(action = fun () -> true) path =
          let visit =
            Metas.Dependencies.check_field core (fun _ () _ ->
                incr calls;
                Term.charge core cost;
                action ())
          in
          visit who path () ty
        in
        run a;
        run a;
        Test.assert_eq ~expected:1 !calls;
        run ~who:(parent ()) a;
        run ~ty:pi a;
        run 0;
        run 0;
        run b;
        run a;
        run b;
        Test.assert_eq ~expected:6 !calls;
        run (Metas.field_path 1 2);
        Test.assert_eq ~expected:7 !calls;
        let fork = Term.fork st ~fuel:1000000 in
        run ~core:fork a;
        Term.withhold_definitions st;
        run a;
        st.solution_trail <- Some [];
        run a;
        st.solution_trail <- None;
        Test.assert_eq ~expected:10 !calls;
        let retry action =
          Term.withhold_definitions st;
          let before = !calls in
          run ~action a;
          run a;
          Test.assert_eq ~expected:(before + 2) !calls
        in
        retry (fun () -> false);
        retry (fun () ->
            Term.withhold_definitions st;
            true);
        retry (fun () ->
            st.solved <- st.solved + 1;
            true);
        retry (fun () ->
            ignore (Term.fresh_meta st);
            true);
        retry (fun () ->
            st.scope.argument_reads <- st.scope.argument_reads + 1;
            true);
        Term.withhold_definitions st;
        run ~cost:65535 a;
        run a;
        Test.assert_eq ~expected:22 !calls;
        st.depth <- 1;
        run a;
        st.depth <- 0;
        run a;
        ignore
          (Term.add_global st ~name:"opaque"
             ~type_:(Term.Sort Term.Level_universe) ~type_value:Term.set_zero
             Term.Axiom);
        run a;
        Test.assert_eq ~expected:24 !calls;
        st.scope.completed_globals <- Term.global_count st;
        run a;
        run a;
        Test.assert_eq ~expected:25 !calls;
        run b;
        Term.withhold_definitions st;
        run b;
        run a;
        run b;
        run a;
        Test.assert_eq ~expected:28 !calls;
        let other = Metas.field_path b 0 in
        run other;
        run ~action:(fun () -> false) (Metas.field_path b 1);
        run (Metas.field_path b 1);
        run other;
        Test.assert_eq ~expected:31 !calls;
        retry (fun () ->
            st.postponed <-
              {
                Term.level = 0;
                left = pi;
                right = expected;
                origin = 0;
                inversion = 0;
                arguments = 0;
                guarded = false;
              }
              :: st.postponed;
            true)
      in
      List.iter check modes);
  it "should certify only complete dependency trees of local record fields"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        let hole = Term.fresh_meta st in
        let binder = Term.explicit "x" in
        let lambda env body = Term.VLam (binder, { env; body }) in
        let cell operand_raw = { Term.operand_raw } in
        let variable = cell (Term.VRigid (0, [])) in
        let field body = cell (lambda [ variable ] body) in
        let record body = Term.VCon (0, [ field body; field body ]) in
        let closed ?(block = -1) v =
          Metas.Dependencies.closed_record st ~block (( = ) hole) v
        in
        let global body =
          Term.add_global st ~name:"helper"
            ~type_:(Term.Sort Term.Level_universe) ~type_value:Term.set_zero
            (Term.Function
               { tree = Some (Term.Body body); constant = None; builtin = None })
        in
        let helper = global (Term.Meta hole) in
        let dependent = record (Term.Def helper) in
        Test.assert_eq ~expected:true (closed (record (Term.Var 1)));
        Test.assert_eq ~expected:false (closed dependent);
        let captured =
          Term.VCon
            ( 0,
              [
                field (Term.Var 0);
                cell (lambda [ cell (Term.VFlex (hole, [])) ] (Term.Var 1));
              ] )
        in
        Test.assert_eq ~expected:false (closed captured);
        st.scope.completed_metas <- Term.meta_count st;
        Test.assert_eq ~expected:false (closed (record (Term.Var 0)));
        st.scope.completed_metas <- 0;
        st.metas.(hole).solution <- Some (lambda [] (Term.Var 0));
        Test.assert_eq ~expected:true (closed dependent);
        Test.assert_eq ~expected:false (closed ~block:1 dependent);
        st.solution_trail <- Some [];
        Test.assert_eq ~expected:false (closed dependent);
        st.solution_trail <- None;
        (Term.global st helper).sealed <- true;
        Test.assert_eq ~expected:false (closed dependent);
        (Term.global st helper).sealed <- false;
        st.faces <- { Term.no_faces with path = 0 };
        Test.assert_eq ~expected:false (closed dependent);
        st.faces <- Term.no_faces;
        let recursive = Term.global_count st in
        let cycle = global (Term.Def recursive) in
        Test.assert_eq ~expected:false (closed (record (Term.Def cycle)));
        let deep =
          List.fold_left
            (fun t _ -> Term.App (Term.Var 0, t))
            (Term.Var 0) (List.init 257 Fun.id)
        in
        Test.assert_eq ~expected:false (closed (record deep));
        Term.retract st [ (hole, None) ] ~count:(Term.meta_count st);
        Test.assert_eq ~expected:false (closed dependent);
        Test.assert_eq ~expected:0 (Term.depth st);
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        let older = Term.fresh_meta st in
        Term.keep_meta st older;
        st.scope.completed_metas <- Term.meta_count st;
        let fresh = Term.fresh_meta st in
        let check_alias () =
          Metas.Dependencies.closed_record st ~block:(-1) (( = ) fresh)
            (record (Term.Meta older))
        in
        Test.assert_eq ~expected:false (check_alias ());
        Term.freeze_meta st older;
        Test.assert_eq ~expected:true (check_alias ());
        st.metas.(older).solution <- Some (Term.VFlex (fresh, []));
        Test.assert_eq ~expected:false (check_alias ())
      in
      List.iter check modes);
  it "should verify every solution before skipping an applied pair" (fun () ->
      let check image eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let m = Term.fresh_meta st in
        let x = { Term.operand_raw = Term.VFlex (m, []) } in
        let map v = { Term.operand_raw = Term.VCall (0, [ Term.EApp x ], v) } in
        let left = map (Term.VDef (Term.erased, [])) in
        let right = map (image x) in
        let pair = Term.VCon (1, [ left; right ]) in
        let closed = Metas.closed_store st (( = ) m) in
        let scan () = closed ~block:(-1) pair in
        st.solved <- 1;
        Test.assert_eq ~expected:false (scan ());
        st.metas.(m).solution <- Some Term.set_zero;
        Test.assert_eq ~expected:true (scan ());
        let after = st.fuel in
        Test.assert_eq ~expected:true (scan ());
        Test.assert_eq ~expected:after st.fuel;
        Test.assert_eq ~expected:false (closed ~block:0 pair);
        Test.assert_eq ~expected:false (closed ~block:(-1) left.operand_raw);
        let partial = Term.VCon (1, [ left; left ]) in
        Test.assert_eq ~expected:false (closed ~block:(-1) partial);
        st.call_inference <- Term.Lossy;
        Test.assert_eq ~expected:false (scan ());
        st.call_inference <- Term.Unique;
        st.faces <- { Term.no_faces with path = 0 };
        Test.assert_eq ~expected:false (scan ());
        st.faces <- Term.no_faces;
        Term.retract st [ (m, None) ] ~count:1;
        Test.assert_eq ~expected:false (scan ());
        st.metas.(m).solution <- Some Term.set_zero;
        Test.assert_eq ~expected:true (scan ());
        ignore (Term.fresh_meta st);
        Test.assert_eq ~expected:false (scan ())
      in
      List.iter
        (fun mode ->
          check (fun x -> Term.VCon (1, [ x ])) mode;
          check (fun x -> Term.VDef (Term.erased, [ Term.EApp x ])) mode)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should certify only a solved map with its preceding input pruned"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        let m = Term.fresh_meta st and other = Term.fresh_meta st in
        let binder = Term.explicit "x" in
        let variable i = { Term.operand_raw = Term.VRigid (i, []) } in
        let image size indices =
          let env = List.init size variable in
          let body =
            List.fold_left
              (fun f i -> Term.App (f, Term.Var i))
              (Term.Meta m) indices
          in
          Term.VLam (binder, { env; body })
        in
        let closed = Metas.closed_store st (( = ) other) ~block:(-1) in
        let valid = image 3 [ 3; 2; 0 ] in
        Test.assert_eq ~expected:false (closed valid);
        let lam body = Term.Lam (binder, body) in
        Unify.set_solution st m (Eval.eval st [] (lam (lam (lam (Term.Var 0)))));
        st.solved <- 2;
        Test.assert_eq ~expected:false (closed valid);
        st.metas.(other).solution <- Some Term.set_zero;
        Test.assert_eq ~expected:true (closed valid);
        List.iter
          (fun args -> Test.assert_eq ~expected:false (closed (image 3 args)))
          [
            [ 2; 3; 0 ]; [ 3; 2; 1 ]; [ 3; 2; 1; 0 ]; [ 2; 0 ]; [ 3; 0 ]; [ 0 ];
          ];
        let partial = Term.App (Term.Meta m, Term.Var 3) in
        let test slot =
          let body = Term.App (Term.App (partial, slot), Term.Var 0) in
          Term.VLam (binder, { env = List.init 3 variable; body })
        in
        Test.assert_eq ~expected:false (closed (test (Term.Lit (Term.Nat 0))));
        Test.assert_eq ~expected:false (closed (test (Term.Meta other)));
        let long = List.init 64 (fun i -> 65 - i) @ [ 0 ] in
        Test.assert_eq ~expected:false (closed (image 65 long));
        st.scope.completed_metas <- 2;
        Test.assert_eq ~expected:false (closed valid);
        st.scope.completed_metas <- 0;
        Term.retract st [ (other, None) ] ~count:2;
        Test.assert_eq ~expected:false (closed valid);
        st.metas.(other).solution <- Some Term.set_zero;
        Test.assert_eq ~expected:true (closed valid);
        Term.retract st [ (m, None) ] ~count:2;
        Test.assert_eq ~expected:false (closed valid)
      in
      List.iter check modes);
  it "should bound a deferred record index without hiding unsolved terms"
    (fun () ->
      let source rhs =
        Source.of_string
          (Printf.sprintf
             {|{-# OPTIONS --without-K --safe #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  branch : (Nat → Tree) → Tree

grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = branch (λ _ → fork (grow n x) (grow n (suc x)))

record Bundle : Set where
  constructor pack
  field
    other : Nat → Tree
    build : Nat → Tree

data Witness (t : Bundle) (n : Nat) : Set where
  witness : Witness t n

take : {t : Bundle} → Witness t 10 → Nat
take w = zero

proof : {n : Nat} → Witness (pack (λ x → grow n x) (λ x → grow n (suc x))) n
proof = witness

example : Nat
example = value where
  value : Nat
  value = %s
|}
             rhs)
      in
      List.iter
        (fun eval_mode ->
          let check max_steps rhs =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda" (source rhs)
          in
          Test.require
            (Result.is_ok (check 6500 "take proof"))
            "expanded the solved record's deferred index";
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 100 "take proof")).kind;
          let reject rhs expected =
            let error = Result.get_error (check 6500 rhs) in
            Test.assert_eq ~expected:Check.Typing error.kind;
            Test.require (Test.contains error.message expected) error.message
          in
          reject "_" "unsolved metavariable";
          reject "proof" "!=<")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ])
