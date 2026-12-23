let require, equal_int, assert_eq, raises =
  Test.(require, equal_int, assert_eq, raises)

let cells, variable, eval, set_value =
  Unify_fixture_test.(cells, variable, eval, set_value)

let modes = [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]
let close body values = { Term.body; env = cells values }

let rec apply_many n head =
  if n = 0 then head else apply_many (n - 1) (Term.App (head, Term.Var 0))

let rec abstract n term =
  if n = 0 then term else abstract (n - 1) (Term.Lam (Term.explicit "x", term))

let forward st n target =
  let rec apply n term =
    if n = 0 then term else apply (n - 1) (Term.App (term, Term.Var (n - 1)))
  in
  eval st [] (abstract n (apply n (Term.Meta target)))

let register it =
  it "should compare copied code and every argument after a local solve"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Unique;
        let hole = Term.fresh_meta st in
        let binder = Term.explicit "x" in
        let call n slot index =
          let body = apply_many 12 (Term.Var index) in
          let fn = Term.VLam (binder, close body [ variable slot ]) in
          let args =
            List.init n (fun i -> if i = 0 then fn else variable (i land 1))
          in
          Term.VCall (1, Term.spine_of args, variable slot)
        in
        let probe n slot index =
          Unify.same_call st (call n 0 1) (call n slot index)
        in
        Eval.with_record_lines st (fun () ->
            assert_eq ~expected:false (probe 2 0 1);
            Unify.set_solution st hole set_value;
            assert_eq ~expected:true (probe 300 0 1);
            assert_eq ~expected:false (probe 300 1 1);
            assert_eq ~expected:false (probe 300 0 0);
            let left = call 1025 0 1 and right = call 1025 0 1 in
            let before = st.fuel in
            assert_eq ~expected:false (Unify.same_call st left right);
            equal_int ~expected:1024 (before - st.fuel));
        assert_eq ~expected:false (probe 2 0 1);
        equal_int ~expected:0 st.depth
      in
      List.iter check modes);
  it "should skip a solved argument only when its reads are already counted"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let set, define = Unify_fixture_test.(set, function_of) in
        let arrow a b = Term.Pi (Term.explicit "x", a, b) in
        let binary = arrow set (arrow set set) in
        let both =
          define st "both" binary
            (Term.Bind (Term.Bind (Term.Body (arrow (Term.Var 1) (Term.Var 1)))))
        in
        let ident =
          define st "ident" (arrow set set) (Term.Bind (Term.Body (Term.Var 0)))
        in
        let rec large n =
          if n = 0 then Term.Var 128
          else
            arrow
              (Term.App (Term.Def ident, Term.Var (128 - n)))
              (large (n - 1))
        in
        let expand =
          define st "expand" (arrow set set) (Term.Bind (Term.Body (large 128)))
        in
        let verify read first second expected =
          let m = Term.fresh_meta st in
          let value = Term.App (Term.Def expand, Term.Var read) in
          Unify.set_solution st m (eval st [] (abstract 2 value));
          let arg =
            Term.App (Term.App (Term.Meta m, Term.Var first), Term.Var second)
          in
          let body = Term.App (Term.App (Term.Def both, Term.Var 1), arg) in
          let owner =
            define st "owner" binary (Term.Bind (Term.Bind (Term.Body body)))
          in
          let before = st.fuel in
          equal_int ~expected (Unify.nonvariant_arguments st owner);
          if expected = 2 then
            require (before - st.fuel < 100) "expanded a covered operand"
        in
        verify 1 1 0 2;
        verify 0 1 0 0;
        verify 1 0 1 0
      in
      List.iter check modes);
  it "should count a solved family's index without expanding its image"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let set, define = Unify_fixture_test.(set, function_of) in
        let arrow a b = Term.Pi (Term.explicit "x", a, b) in
        let family_type = arrow (arrow set set) (arrow set set) in
        let ident =
          define st "ident" (arrow set set) (Term.Bind (Term.Body (Term.Var 0)))
        in
        let rec large n =
          if n = 0 then Term.Var 128
          else
            arrow
              (Term.App (Term.Def ident, Term.Var (128 - n)))
              (large (n - 1))
        in
        let family =
          define st "family" family_type
            (Term.Bind
               (Term.Bind (Term.Body (Term.App (Term.Var 1, large 128)))))
        in
        let apply head = Term.App (Term.App (head, Term.Var 1), Term.Var 0) in
        let meta = Term.fresh_meta st in
        Unify.set_solution st meta
          (eval st [] (abstract 2 (apply (Term.Def family))));
        let arg = apply (Term.Meta meta) in
        let rec image n =
          if n = 0 then Term.Var 128
          else arrow (Term.Var (128 - n)) (image (n - 1))
        in
        let expanded = Term.App (Term.Var 1, image 128) in
        st.scope.completed_globals <- Term.global_count st;
        assert_eq ~expected:expanded (Unify.instantiate_solved st 2 arg);
        let body = Term.App (Term.Var 1, arg) in
        let owner =
          define st "owner" family_type (Term.Bind (Term.Bind (Term.Body body)))
        in
        let before = st.fuel in
        equal_int ~expected:0 (Unify.nonvariant_arguments st owner);
        require (before - st.fuel < 128) "expanded the solved family";
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check modes);
  it "should discharge copied bodies inside a captured lambda after a solve"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let meta = Term.fresh_meta st in
        let binder = Term.explicit "x" in
        let id =
          Unify_fixture_test.function_of st "id"
            (Term.Pi (binder, Unify_fixture_test.set, Unify_fixture_test.set))
            (Term.Bind (Term.Body (Term.Var 0)))
        in
        let rec copies n body =
          if n = 0 then body else copies (n - 1) (Term.App (Term.Def id, body))
        in
        let make slot =
          let code = copies 32 (Term.Var 1) in
          let inner = close code [ variable slot ] in
          let body = apply_many 1 (Term.Var 1) in
          close body [ Term.VLam (binder, inner) ]
        in
        let left = make 0 and right = make 0 and other = make 1 in
        require (left.body != right.body) "expected separate readbacks";
        let compare r =
          Unify.convertible st 2
            (Term.VLam (binder, left))
            (Term.VLam (binder, r))
        in
        Eval.with_record_lines st (fun () ->
            Term.charge st 4096;
            require (not (Unify.same_captures st left right)) "no solve yet";
            let before = st.fuel in
            require (compare right) "ordinary opening differed";
            let ordinary = before - st.fuel in
            Unify.set_solution st meta set_value;
            Term.charge st 256;
            let before = st.fuel in
            require (compare right) "copied code differed";
            require (before - st.fuel < ordinary) "opened nested bodies";
            require (not (compare other)) "ignored a live capture";
            require
              (not (Unify.matching_captures st 512 left right))
              "weakened the stored read key");
        require (not (Unify.same_captures st left right)) "escaped the scope";
        equal_int ~expected:0 st.depth
      in
      List.iter check modes);
  it "should keep only expensive syntax and recheck both objects and captures"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let meta = Term.fresh_meta st in
        let make n slot = close (apply_many n (Term.Var slot)) [] in
        let left = make 256 1 and right = make 256 1 in
        let cost expected a b =
          let before = st.fuel in
          require (Unify.same_captures st a b) "equal copies differed";
          equal_int ~expected (before - st.fuel)
        in
        Eval.with_record_lines st (fun () ->
            Unify.set_solution st meta set_value;
            cost 63 (make 252 0) (make 252 0);
            assert_eq ~expected:[||] st.scope.body_pairs;
            let other = make 256 0 in
            require (not (Unify.same_captures st left other)) "different head";
            assert_eq ~expected:[||] st.scope.body_pairs;
            cost 64 left right;
            cost 1 left right;
            cost 64 left (make 256 1);
            cost 64 (make 256 1) right;
            require (not (Unify.same_captures st other right)) "changed left";
            require (not (Unify.same_captures st left other)) "changed right";
            require
              (not
                 (Unify.same_captures st
                    (close left.body [ variable 0 ])
                    (close right.body [ variable 1 ])))
              "reused an environment";
            require
              (not (Unify.matching_captures st 512 left right))
              "reused syntax in a saved read";
            st.scope.reading_endpoint <- true;
            require (not (Unify.same_captures st left right)) "endpoint read";
            st.scope.reading_endpoint <- false;
            cost 1 left right);
        assert_eq ~expected:[||] st.scope.body_pairs
      in
      List.iter check modes);
  it "should evict old body pairs and release the table on exhaustion"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let body () = close (apply_many 256 (Term.Var 0)) [] in
      let compare a b =
        let before = st.fuel in
        require (Unify.same_captures st a b) "equal syntax declined";
        before - st.fuel
      in
      raises ~expected:"steps"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () ->
          Eval.with_record_lines st (fun () ->
              Unify.set_solution st meta set_value;
              let left = body () and right = body () in
              equal_int ~expected:64 (compare left right);
              for _ = 1 to 15 do
                equal_int ~expected:64 (compare (body ()) (body ()))
              done;
              equal_int ~expected:1 (compare left right);
              equal_int ~expected:64 (compare (body ()) (body ()));
              equal_int ~expected:64 (compare left right);
              equal_int ~expected:32 (Array.length st.scope.body_pairs);
              st.fuel <- 0;
              ignore (compare left right)));
      assert_eq ~expected:[||] st.scope.body_pairs);
  it "should shorten only the minimum delay after a costly syntax match"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let body n slot = close (apply_many n (Term.Var slot)) [] in
      let miss n delay =
        let before = st.fuel in
        require
          (not (Unify.same_captures st (body n 0) (body n 1)))
          "accepted different variables";
        equal_int ~expected:(n / 4) (before - st.fuel);
        equal_int ~expected:(st.fuel - delay) st.scope.capture_after
      in
      Eval.with_record_lines st (fun () ->
          Unify.set_solution st meta set_value;
          miss 4 256;
          require
            (Unify.same_captures st (body 256 0) (body 256 0))
            "missed copied syntax";
          miss 4 32;
          miss 256 64;
          st.scope.reading_endpoint <- true;
          require
            (not (Unify.same_captures st (body 4 0) (body 4 1)))
            "endpoint read";
          equal_int ~expected:(st.fuel - 256) st.scope.capture_after;
          st.scope.reading_endpoint <- false));
  it "should compare the projection, binder and level annotations in copies"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let p = Term.explicit "x" in
      let binder i =
        {
          p with
          Term.tactic = Some (Term.Var 0);
          transport_levels = Term.Open_levels (Term.Var 0, Term.Var i);
        }
      in
      let code b i projection =
        close
          (Term.Pi (b, Term.Var 0, Term.Proj (Term.Var 0, i, projection)))
          []
      in
      Eval.with_record_lines st (fun () ->
          Unify.set_solution st meta set_value;
          let base = binder 0 in
          let left = code base 1 3 in
          let compare right = Unify.same_captures st left right in
          require (compare (code (binder 0) 1 3)) "missed equal annotations";
          let decline right = require (not (compare right)) "ignored syntax" in
          decline (code base 0 3);
          decline (code base 1 4);
          List.iter
            (fun b -> decline (code b 1 3))
            [
              binder 1;
              { base with visibility = Term.Implicit };
              { base with irrelevant = true };
              { base with erased = true };
              { base with tactic = None };
              { base with tactic = Some (Term.Def 0) };
              { base with transport_levels = Term.Unknown_levels };
              { base with transport_levels = Term.Closed_levels (0, 0) };
            ];
          let applied n id = close (apply_many n (Term.Def id)) [] in
          List.iter
            (fun n ->
              require
                (not (Unify.same_captures st (applied n 1) (applied n 2)))
                "ignored the head of an application")
            [ 1; 2; 3; 4; 5; 8 ]));
  it "should keep copied syntax out of capture, rewriting and dependent reads"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let body () = close (apply_many 4 (Term.Var 0)) [] in
      let left = body () and right = body () in
      let compare () = Unify.same_captures st left right in
      let decline () = require (not (compare ())) "unexpected shortcut" in
      Eval.with_record_lines st (fun () ->
          Unify.set_solution st meta set_value;
          require (compare ()) "missing direct comparison";
          st.scope.reading_line <- true;
          decline ();
          st.scope.reading_line <- false;
          st.scope.reading_endpoint <- true;
          decline ();
          st.scope.reading_endpoint <- false;
          st.scope.flexible_scrutinee <- This (variable 0);
          decline ();
          st.scope.flexible_scrutinee <- Null;
          Eval.with_operand_capture st ~quotation:Term.erased ~return:None
            decline;
          st.call_inference <- Term.Lossy;
          decline ();
          st.call_inference <- Term.Marked Term.Inference_ids.empty;
          decline ();
          st.call_inference <- Term.Unique;
          st.rewriting <-
            { Term.no_rewriting with heads = [: 0 :]; rules = [: [] :] };
          decline ()));
  it "should accept a copied lambda over the same captures in a lossy session"
    (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Lossy;
      st.faces <- { st.faces with path = 0 };
      let env = cells [ variable 0; variable 1 ] in
      let closed n i = { Term.body = apply_many n (Term.Var i); env } in
      let compare = Unify.Bodies.copied_closure st in
      let decline l r = require (not (compare l r)) "unexpected shortcut" in
      decline (closed 4 1) (closed 4 1);
      Eval.with_record_lines st (fun () ->
          Term.charge st 8192;
          require (compare (closed 4 1) (closed 4 1)) "missed a copy";
          let moved = { (closed 4 1) with env = cells [ variable 1 ] } in
          decline (closed 4 1) moved;
          (* A failed attempt waits for as much ordinary work. *)
          decline (closed 4 1) (closed 4 0);
          decline (closed 4 1) (closed 4 1);
          Term.charge st 256;
          require (compare (closed 4 1) (closed 4 1)) "never tried again";
          st.scope.reading_line <- true;
          decline (closed 4 1) (closed 4 1);
          st.scope.reading_line <- false;
          st.call_inference <- Term.Unique;
          decline (closed 4 1) (closed 4 1)));
  it "should solve a different capture through the ordinary conversion"
    (fun () ->
      let st = Term.create () in
      let gate = Term.fresh_meta st and unknown = Term.fresh_meta st in
      let p = Term.explicit "x" in
      let wrap v =
        Term.VLam (p, close (Term.Var (Sys.opaque_identity 1)) [ v ])
      in
      Eval.with_record_lines st (fun () ->
          Term.charge st 4096;
          Unify.set_solution st gate set_value;
          Unify.equate st 0 (wrap (Term.VFlex (unknown, []))) (wrap set_value);
          assert_eq ~expected:(Some set_value) st.metas.(unknown).solution;
          assert_eq ~expected:[] st.postponed));
  it
    "should compare the actual arguments of an exactly saturated forwarding \
     solution" (fun () ->
      let check eval_mode n =
        let st = Term.create ~eval_mode () in
        let source = Term.fresh_meta st and target = Term.fresh_meta st in
        let args () = Term.spine_of (List.init n variable) in
        let left = Term.VFlex (source, args ()) in
        let right = Term.VFlex (target, args ()) in
        let binder = Term.explicit "x" and body = Term.Var 1 in
        let capture value = close body [ value ] in
        let l = capture left and r = capture right in
        Eval.with_record_lines st (fun () ->
            require (not (Unify.same_captures st l r)) "unsolved heads";
            Unify.set_solution st source (forward st n target);
            assert_eq ~expected:right (Eval.force st left);
            Term.charge st 4096;
            require (Unify.same_captures st l r) "missed forwarding";
            require (Unify.same_captures st r l) "missed reverse forwarding";
            require
              (Unify.convertible st n
                 (Term.VLam (binder, l))
                 (Term.VLam (binder, r)))
              "different conversion";
            require
              (not (Unify.matching_captures st 4096 l r))
              "weakened an exact key";
            require
              (not
                 (Unify.matching_spines st (Term.spine_of [ left ])
                    (Term.spine_of [ right ])))
              "weakened a spine key";
            List.iter
              (fun position ->
                let args =
                  List.init n (fun i ->
                      variable (if i = position then n else i))
                in
                let other = capture (Term.VFlex (target, Term.spine_of args)) in
                require
                  (not (Unify.same_captures st l other))
                  "ignored an actual argument")
              [ 0; n / 2; n - 1 ];
            assert_eq ~expected:None st.metas.(target).solution;
            assert_eq ~expected:[] st.postponed)
      in
      List.iter (fun mode -> List.iter (check mode) [ 1; 4; 32 ]) modes);
  it "should decline reordered, partial and non-variable forwarding" (fun () ->
      let st = Term.create () in
      let target = Term.fresh_meta st and other = Term.fresh_meta st in
      let head = Term.Meta target and body = Term.Var 1 in
      let apply x y = Term.App (Term.App (head, x), y) in
      let x = Term.Var 1 and y = Term.Var 0 in
      let args n = Term.spine_of (List.init n variable) in
      let decline solution spine =
        let source = Term.fresh_meta st in
        Unify.set_solution st source solution;
        let wrap id = close body [ Term.VFlex (id, spine) ] in
        require
          (not (Unify.same_captures st (wrap source) (wrap target)))
          "invalid forwarding"
      in
      Eval.with_record_lines st (fun () ->
          let alias = forward st 2 target in
          List.iter (decline alias)
            [ []; args 1; args 3; Term.EProj (0, 1) :: args 1 ];
          decline (forward st 33 target) (args 33);
          decline (forward st 2 other) (args 2);
          decline (eval st [ variable 0 ] (abstract 2 (apply x y))) (args 2);
          List.iter
            (fun term -> decline (eval st [] (abstract 2 term)) (args 2))
            [
              apply y x;
              apply y y;
              apply x (Term.Meta other);
              Term.App (head, y);
              Term.App (apply x y, y);
              Term.App (Term.App (Term.Def target, x), y);
            ]));
  it
    "should propagate solution dependence through a cached child and its \
     parents" (fun () ->
      let st = Term.create () in
      let source = Term.fresh_meta st and target = Term.fresh_meta st in
      let other = Term.fresh_meta st in
      let rec nest n v =
        if n = 0 then v else nest (n - 1) (Term.VRigid (0, Term.spine_of [ v ]))
      in
      let child id = nest 96 (Term.VFlex (id, Term.spine_of [ variable 1 ])) in
      let a = child source and b = child target and body = Term.Var 1 in
      let wrap v = close body [ v ] in
      let l = wrap a and r = wrap b in
      let outer = wrap (nest 8 a) and inner = wrap (nest 8 b) in
      let compare x y = Unify.same_captures st x y in
      Eval.with_record_lines st (fun () ->
          let trial dest run =
            assert_eq ~expected:Unify.Fits
              (Unify.trial ~commit:false st (fun () ->
                   Unify.set_solution st source (forward st 1 dest);
                   run ()))
          in
          trial target (fun () ->
              require (compare l r) "cold child";
              require (compare l r) "repeated child";
              let before = st.fuel in
              require (compare outer inner) "nested hit";
              require (before - st.fuel < 32) "walked the child again";
              require
                (not (Unify.matching_captures st 4096 outer inner))
                "published a stable parent";
              let decline () =
                require
                  (not (compare outer inner))
                  "read outside direct conversion"
              in
              st.scope.reading_endpoint <- true;
              decline ();
              st.scope.reading_endpoint <- false;
              st.scope.reading_line <- true;
              decline ();
              st.scope.reading_line <- false;
              st.scope.flexible_scrutinee <- This (variable 0);
              decline ();
              st.scope.flexible_scrutinee <- Null;
              Eval.with_operand_capture st ~quotation:Term.erased ~return:None
                decline;
              st.call_inference <- Term.Lossy;
              decline ();
              st.call_inference <- Term.Marked Term.Inference_ids.empty;
              decline ();
              st.call_inference <- Term.Unique;
              st.rewriting <-
                { Term.no_rewriting with heads = [: 0 :]; rules = [: [] :] };
              decline ();
              st.rewriting <- Term.no_rewriting;
              require (compare outer inner) "lost valid entry";
              Unify.set_solution st other set_value;
              let before = st.fuel in
              require (compare outer inner) "lost forward after solving";
              require (before - st.fuel > 96) "reused across assignments");
          require (not (compare l r)) "reused after rollback";
          trial other (fun () ->
              require
                (not (compare l r))
                "reused the old solution at the same count";
              require
                (not (compare outer inner))
                "reused its parent after rollback"));
      assert_eq ~expected:[||] st.scope.captures);
  it "should charge both the lambdas and the forwarded applications" (fun () ->
      let st = Term.create () in
      let source = Term.fresh_meta st and target = Term.fresh_meta st in
      let body = Term.Var 1
      and args = Term.spine_of [ variable 0; variable 1 ] in
      let wrap id = close body [ Term.VFlex (id, args) ] in
      let left = wrap source and right = wrap target in
      Unify.set_solution st source (forward st 2 target);
      Eval.with_record_lines st (fun () ->
          require
            (not (Unify.same_captures st left right))
            "no solve in this scope";
          Unify.set_solution st (Term.fresh_meta st) set_value;
          let before = st.fuel in
          require (Unify.same_captures st left right) "missing forward";
          equal_int ~expected:7 (before - st.fuel);
          st.fuel <- 6;
          raises ~expected:"steps"
            ~matches:(function
              | Term.Resource_exhausted Term.Steps -> true | _ -> false)
            (fun () -> ignore (Unify.same_captures st left right))));
  it "should discard a solved projection inside copied code on rollback"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let p = Term.explicit "x" in
      let wrap v =
        let rec nest n value =
          if n = 0 then value
          else nest (n - 1) (Term.VRigid (0, Term.spine_of [ value ]))
        in
        close (apply_many 256 (Term.Var 1)) [ nest 64 v ]
      in
      let flex =
        wrap (Term.VFlex (meta, Term.spine_of [ variable 1; variable 2 ]))
      in
      let x = wrap (variable 1) and y = wrap (variable 2) in
      Eval.with_record_lines st (fun () ->
          let run i equal different =
            let trial =
              Unify.trial ~commit:false st (fun () ->
                  let solution =
                    eval st [] (Term.Lam (p, Term.Lam (p, Term.Var i)))
                  in
                  Unify.set_solution st meta solution;
                  require
                    (Unify.same_captures st flex equal)
                    "missing projection";
                  require
                    (not (Unify.same_captures st flex different))
                    "wrong projection")
            in
            assert_eq ~expected:Unify.Fits trial;
            assert_eq ~expected:None st.metas.(meta).solution;
            require (not (Unify.same_captures st flex equal)) "escaped rollback"
          in
          run 1 x y;
          run 0 y x));
  it
    "should stop at the shared depth and syntax budgets and propagate \
     exhaustion" (fun () ->
      let st = Term.create ~max_depth:32 () in
      let meta = Term.fresh_meta st in
      let rec tree n =
        if n = 0 then Term.Var 0
        else
          let child = tree (n - 1) in
          Term.App (child, child)
      in
      let pair n = (close (tree n) [], close (tree n) []) in
      let compare (a, b) = Unify.same_captures st a b in
      Eval.with_record_lines st (fun () ->
          Unify.set_solution st meta set_value;
          let deep = pair 20 in
          let before = st.fuel in
          require (not (compare deep)) "exceeded the syntax limit";
          equal_int ~expected:4096 (before - st.fuel);
          equal_int ~expected:(st.fuel - 4096) st.scope.capture_after;
          let small = pair 6 in
          require (compare small) "small syntax declined";
          st.depth <- 31;
          require (not (compare small)) "examined a deep child";
          equal_int ~expected:(st.fuel - 256) st.scope.capture_after;
          st.depth <- 0;
          st.fuel <- 1;
          raises ~expected:"steps"
            ~matches:(function
              | Term.Resource_exhausted Term.Steps -> true | _ -> false)
            (fun () -> ignore (compare small)));
      equal_int ~expected:0 st.depth;
      assert_eq ~expected:[||] st.scope.captures)
