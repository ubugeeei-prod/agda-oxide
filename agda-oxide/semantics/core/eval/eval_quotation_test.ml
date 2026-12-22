let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, add, booleans = Eval_fixture_test.(cells, set, add, booleans)

let register it =
  it "should keep exactly applied closed solutions only in let types" (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Unique;
      st.retain_calls <- true;
      let x = Term.explicit "x" in
      let identity = Term.Lam (x, Term.Var 0) in
      let module F = Eval_fixture_test in
      let early = add st "id" (Term.Pi (x, set, set)) (F.function_ ()) in
      F.install st early (Term.Body identity);
      st.scope.completed_globals <- Term.global_count st;
      let applied body args =
        let id = Term.fresh_meta st in
        st.metas.(id).solution <-
          Some (Eval.eval st [] (Term.Lam (x, Term.Lam (x, body))));
        Term.VFlex (id, Term.spine_of args)
      in
      let v = Term.VRigid (0, []) in
      let read = Eval.quote_let st 1 in
      let solved = applied (Term.Def early) [ v; v ] in
      assert_eq ~expected:(Term.Def early) (read solved);
      assert_eq ~expected:identity (Eval.quote st 1 solved);
      assert_eq ~expected:(Term.Var 0)
        (read (applied (Term.Def early) [ v; v; v ]));
      assert_eq ~expected:(Term.Var 0) (read (applied (Term.Var 1) [ v; v ])));
  it "should keep only in-scope completed calls in inferred let signatures"
    (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Unique;
      st.retain_calls <- true;
      let p = Term.explicit "x" in
      let identity = Term.Lam (p, Term.Var 0) in
      let constant name =
        add st name
          (Term.Pi (p, set, Term.Pi (p, set, set)))
          (Term.Function
             {
               tree = Some (Term.Bind (Term.Body identity));
               constant = None;
               builtin = None;
             })
      in
      let early = constant "early" in
      st.scope.completed_globals <- Term.global_count st;
      let late = constant "late" in
      let call id level =
        Term.VCall
          ( id,
            Term.spine_of [ Term.VRigid (level, []) ],
            Eval.eval st [] identity )
      in
      let read = Eval.quote_let st 1 in
      assert_eq
        ~expected:(Term.App (Term.Def early, Term.Var 0))
        (read (call early 0));
      assert_eq ~expected:identity (read (call early 1));
      assert_eq ~expected:identity (read (call late 0));
      assert_eq ~expected:identity (Eval.quote st 1 (call early 0));
      assert_eq ~expected:identity (Eval.quote_signature st 1 (call early 0));
      assert_eq ~expected:identity
        (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
           (fun () -> read (call early 0)));
      Test.equal_int ~expected:0 st.depth);
  it "should share a blocked solution without skipping its final argument"
    (fun () ->
      let st = Term.create () in
      st.faces <- { st.faces with path = Term.erased };
      let meta = Term.fresh_meta st in
      let blocked args =
        Term.VBlocked (Term.erased, Term.spine_of args, Term.rigid)
      in
      let v = Term.VRigid (0, []) in
      let rec tree = function
        | 0 -> v
        | n ->
            let child = tree (n - 1) in
            blocked [ child; child ]
      in
      let shared = tree 14 in
      let read last =
        Eval.quote_full_solution st meta 1 (blocked [ shared; shared; last ])
      in
      (match read v with
      | This (Term.App (Term.App (Term.App (_, left), right), Term.Var 0)) ->
          require (left == right) "duplicated a blocked argument"
      | _ -> fail "missing application");
      let reject v =
        match read v with
        | Null -> ()
        | This _ -> fail "missed a scope or occurrence check"
      in
      reject (Term.VFlex (meta, []));
      reject (Term.VRigid (1, []));
      equal_int ~expected:0 (Term.depth st));
  it "should keep two path handlers inside a full solution without opening them"
    (fun () ->
      let st = Term.create () in
      let old = Term.fresh_meta st in
      st.faces <- { st.faces with path = Term.erased };
      st.scope.completed_globals <- Term.global_count st;
      st.scope.completed_metas <- Term.meta_count st;
      let meta = Term.fresh_meta st in
      let p = Term.explicit "x" in
      let id = Term.Lam (p, Term.Var 0) in
      let wrap t = Term.Lam (p, Term.Lam (p, Term.Lam (p, t))) in
      let code t = Term.Lam (p, wrap t) in
      let apply t = Term.App (id, t) in
      let handler value =
        Term.VLam
          (p, { env = cells [ value ]; body = wrap (apply (Term.Var 4)) })
      in
      let v i = Term.VRigid (i, []) in
      let left = handler (v 0) and right = handler (v 1) in
      let input blocker prefix x y =
        let call =
          Term.VBlocked (Term.erased, Term.spine_of [ prefix; x; y ], blocker)
        in
        Term.VCon (Term.erased, cells [ call ])
      in
      let pair = input Term.rigid (v 1) left right in
      let read target value =
        match Eval.quote_full_solution st target 2 value with
        | This result -> result
        | Null -> fail "expected a full solution"
      in
      let expected x y =
        let head = Term.App (Term.Def Term.erased, Term.Var 0) in
        Term.App
          (Term.Con Term.erased, Term.App (Term.App (head, code x), code y))
      in
      let ordinary = expected (Term.Var 5) (Term.Var 4) in
      let folded = expected (apply (Term.Var 5)) (apply (Term.Var 4)) in
      assert_eq ~expected:ordinary (Eval.quote st 2 pair);
      assert_eq ~expected:ordinary (read old pair);
      assert_eq ~expected:ordinary (read meta (input old (v 1) left right));
      st.call_inference <- Term.Marked Term.Inference_ids.empty;
      assert_eq ~expected:ordinary (read meta pair);
      st.call_inference <- Term.Unique;
      let before = Term.remaining_steps st in
      assert_eq ~expected:folded (read meta pair);
      equal_int ~expected:16 (before - Term.remaining_steps st);
      (* Only the right handler needs the ordinary reader. *)
      let literal = handler (Term.VLit (Term.Nat 3)) in
      assert_eq
        ~expected:(expected (apply (Term.Var 5)) (Term.Lit (Term.Nat 3)))
        (read meta (input Term.rigid (v 1) left literal));
      let reject value =
        match Eval.quote_full_solution st meta 2 value with
        | Null -> equal_int ~expected:0 (Term.depth st)
        | This _ -> fail "missed an escaping level or a self occurrence"
      in
      let self = Term.VFlex (meta, []) in
      reject (input Term.rigid self left right);
      (* Levels two through five belong to the four opened binders. *)
      reject (input Term.rigid (v 1) (handler (v 6)) right);
      reject (input Term.rigid (v 1) left (handler self)));
  it "should check reopened cubical applications in both quotation tables"
    (fun () ->
      let binder = Term.explicit "x" in
      let code = Term.App (Term.Var 1, Term.Var 0) in
      let close value =
        Term.VLam (binder, { Term.env = cells [ value ]; body = code })
      in
      let line i = close (Term.VRigid (i, [])) in
      let saved = Term.Lam (binder, code) in
      let check fill =
        let table = Eval.Quoted.create ~policy:Faces () in
        for i = 1 to fill do
          Eval.Quoted.add table ~hash:0 (Term.VLit (Term.Nat i)) 2 (Term.Var i)
        done;
        Eval.Quoted.add table ~hash:0 (line 1) 2 saved;
        let hit level value =
          match Eval.Quoted.find table ~hash:0 value level with
          | This term -> term == saved
          | Null -> false
        in
        assert_eq ~expected:true (hit 2 (line 1));
        assert_eq ~expected:false (hit 3 (line 1));
        assert_eq ~expected:false (hit 2 (line 0));
        assert_eq ~expected:false (hit 2 (close (Term.VFlex (1, []))));
        assert_eq ~expected:false
          (hit 2 (close (Term.VRigid (1, [ Term.EProj (0, 4) ]))))
      in
      check 0;
      check Eval.Quoted.max_probes);
  it "should stop matching rebuilt environments after eight bare levels"
    (fun () ->
      let binder = Term.explicit "x" in
      let body = Term.App (Term.Var 1, Term.Var 0) in
      let table = Eval.Quoted.create ~policy:Faces () in
      let close n =
        let env = cells (List.init n (fun i -> Term.VRigid (8 - i, []))) in
        Term.VLam (binder, { Term.env; body })
      in
      let shared n =
        Eval.Quoted.add table ~hash:n (close n) 9 (Term.Lam (binder, body));
        match Eval.Quoted.find table ~hash:n (close n) 9 with
        | This _ -> true
        | Null -> false
      in
      assert_eq ~expected:true (shared 8);
      assert_eq ~expected:false (shared 9));
  it "should keep pending metas visible after a negative cubical read"
    (fun () ->
      let st = Term.create () in
      let fn = add st "family" set Term.Axiom in
      st.Term.faces <- { st.faces with Term.path = fn };
      let hole = Term.fresh_meta st in
      let binder = Term.explicit "x" in
      let body = Term.App (Term.Var 1, Term.Var 0) in
      let close x = Term.VLam (binder, { Term.env = cells [ x ]; body }) in
      let apply xs =
        Term.VDef (fn, List.map (fun x -> Term.EApp x) (cells xs))
      in
      let rec tree = function
        | 0 -> Term.VRigid (0, [])
        | n ->
            let child = tree (n - 1) in
            apply [ child; child ]
      in
      (* Predicates visit the newest operand first. Start sharing before
         inspecting any of the three independent environments. *)
      let input =
        apply
          [
            tree 14;
            close (Term.VRigid (0, []));
            close (Term.VRigid (0, []));
            close (Term.VFlex (hole, []));
          ]
      in
      let pending () = Eval.readback_has_meta st 1 (( = ) hole) input in
      assert_eq ~expected:true (pending ());
      st.metas.(hole).Term.solution <- Some (Term.VRigid (0, []));
      assert_eq ~expected:false (pending ());
      st.metas.(hole).Term.solution <- None;
      assert_eq ~expected:true (pending ());
      equal_int ~expected:0 st.depth);
  it "should reuse a repeated binary operand only within its application"
    (fun () ->
      let st = Term.create () in
      let fn = add st "binary" set Term.Axiom in
      let arg = Term.App (Term.Def fn, Term.Var 0) in
      let check point arg' shared =
        let result =
          Eval.eval st
            (cells [ Term.VLit (Term.Nat point) ])
            (Term.App (Term.App (Term.Def fn, arg), arg'))
        in
        match result with
        | Term.VDef (id, [ Term.EApp last; Term.EApp first ]) ->
            let last = Eval.force_operand st last in
            let first = Eval.force_operand st first in
            equal_int ~expected:fn id;
            assert_eq ~expected:shared (first == last);
            assert_eq
              ~expected:
                (Term.VDef
                   ( fn,
                     [
                       Term.EApp
                         { Term.operand_raw = Term.VLit (Term.Nat point) };
                     ] ))
              first;
            assert_eq
              ~expected:
                (Eval.eval st (cells [ Term.VLit (Term.Nat point) ]) arg')
              last
        | _ -> fail "missing operands"
      in
      check 3 arg true;
      check 7 arg true;
      check 7 (Term.App (Term.Def fn, Term.Lit (Term.Nat 9))) false;
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None
        (fun () -> check 7 arg false);
      let _, source, target = booleans st in
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            Term.head = source;
            Term.uninvertible = true;
            Term.patterns = [];
            Term.arity = 0;
            Term.variables = 0;
            Term.rhs = Term.Con target;
          }
      in
      Term.activate_rewrite_rules st [ rule ];
      check 7 arg false);
  it "should finish colliding negative reads before visiting another branch"
    (fun () ->
      let st = Term.create () in
      let fn = add st "binary" set Term.Axiom in
      st.Term.faces <- { st.faces with Term.path = fn };
      let rec grow n child =
        if n = 0 then child
        else
          grow (n - 1)
            (Term.VDef
               ( fn,
                 [
                   Term.EApp { Term.operand_raw = child };
                   Term.EApp { Term.operand_raw = child };
                 ] ))
      in
      let shared = grow 18 (Term.VRigid (0, [])) in
      let count = ref 0 in
      let member _ =
        incr count;
        false
      in
      assert_eq ~expected:false (Eval.readback_may_call st 1 member shared);
      require (!count < 20000) "revisited colliding children";
      let before = Gc.allocated_bytes () in
      let body = Eval.quote st 1 shared in
      require (Gc.allocated_bytes () -. before < 8_000_000.) "rebuilt the tree";
      (match body with
      | Term.App (Term.App (_, a), b) ->
          require (a == b) "lost the shared subtree"
      | _ -> fail "missing applications");
      let hole = Term.fresh_meta st in
      let both =
        Term.VDef
          ( fn,
            [
              Term.EApp { Term.operand_raw = shared };
              Term.EApp { Term.operand_raw = Term.VFlex (hole, []) };
            ] )
      in
      assert_eq ~expected:true (Eval.readback_has_meta st 1 (( = ) hole) both);
      st.metas.(hole).Term.solution <- Some (Term.VLit (Term.Nat 0));
      assert_eq ~expected:false (Eval.readback_has_meta st 1 (( = ) hole) both);
      equal_int ~expected:0 st.depth);
  it "should read a repeated value back once as a shared subterm" (fun () ->
      let st = Term.create () in
      let pair = add st "pair" set Term.Axiom in
      (* Each value holds its predecessor twice: the tree doubles per step,
         the graph grows by one node. The step's literal sets apart values
         whose shapes the structural hash would otherwise see as equal. *)
      let rec graph step =
        if step = 0 then Term.VLit (Term.Nat 0)
        else
          let inner = graph (step - 1) in
          Term.VDef
            ( pair,
              [
                Term.EApp { Term.operand_raw = inner };
                Term.EApp { Term.operand_raw = inner };
                Term.EApp { Term.operand_raw = Term.VLit (Term.Nat step) };
              ] )
      in
      let rec tree step =
        if step = 0 then Term.Lit (Term.Nat 0)
        else
          let inner = tree (step - 1) in
          Term.App
            ( Term.App
                (Term.App (Term.Def pair, Term.Lit (Term.Nat step)), inner),
              inner )
      in
      assert_eq ~expected:(tree 14) (Eval.quote st 0 (graph 14));
      match Eval.quote st 0 (graph 48) with
      | Term.App (Term.App (_, left), right) ->
          require (left == right) "a repeated value was read back twice"
      | _ -> fail "expected an application of the pair");
  it "should share completed projected reads only within one binder level"
    (fun () ->
      let binder = Term.explicit "i" in
      let rec graph n =
        if n = 0 then Term.VRigid (0, [])
        else
          let child = graph (n - 1) in
          Term.VDef
            ( Term.erased,
              [
                Term.EApp { Term.operand_raw = child };
                Term.EApp { Term.operand_raw = child };
                Term.EApp { Term.operand_raw = Term.VLit (Term.Nat n) };
              ] )
      in
      let value = graph 14 in
      let under =
        Term.VLam
          ( binder,
            {
              Term.env = [ { Term.operand_raw = value } ];
              Term.body = Term.Var 1;
            } )
      in
      let input =
        Term.VDef
          ( Term.erased,
            [
              Term.EApp { Term.operand_raw = under };
              Term.EApp { Term.operand_raw = value };
              Term.EApp { Term.operand_raw = value };
            ] )
      in
      let expected = Eval.quote_line (Term.create ()) 1 input in
      let shared = function
        | Term.App (Term.App (Term.App (_, first), second), Term.Lam (_, third))
          ->
            require (first != third) "reused a quotation under another binder";
            first == second
        | _ -> fail "missing projected fields"
      in
      List.iter
        (fun eval_mode ->
          let st = Term.create ~eval_mode () in
          let result = Eval.quote_line st 1 input in
          assert_eq ~expected result;
          assert_eq ~expected:true (shared result);
          equal_int ~expected:0 (Term.depth st);
          let captured =
            Eval.with_operand_capture st ~quotation:Term.erased ~return:None
              (fun () -> Eval.quote_line st 1 input)
          in
          require (not (shared captured)) "shared a captured operand")
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ];
      let limited = Term.create ~eval_mode:Term.Native ~max_depth:8 () in
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (Eval.quote_line limited 1 input)));
  it "should share a reopened application only on a lossy transport line"
    (fun () ->
      let binder = Term.explicit "i" in
      let body = Term.App (Term.Var 1, Term.Var 0) in
      let close level =
        let env = cells [ Term.VRigid (level, []) ] in
        Term.VLam (binder, { Term.env; body })
      in
      let apply values =
        Term.VDef
          (Term.erased, List.rev_map (fun cell -> Term.EApp cell) (cells values))
      in
      (* Start the recent table before either copy is opened. *)
      let rec tree n =
        if n = 0 then Term.VRigid (0, [])
        else
          let child = tree (n - 1) in
          apply [ child; child ]
      in
      let input = apply [ tree 14; close 1; close 1; close 0 ] in
      List.iter
        (fun eval_mode ->
          let st = Term.create ~eval_mode () in
          let check shared =
            match Eval.quote_line st 2 input with
            | Term.App (Term.App (Term.App (_, first), second), other) ->
                assert_eq ~expected:shared (first == second);
                assert_eq ~expected:(Term.Lam (binder, body)) first;
                assert_eq ~expected:first second;
                assert_eq
                  ~expected:
                    (Term.Lam (binder, Term.App (Term.Var 2, Term.Var 0)))
                  other
            | _ -> fail "missing reopened applications"
          in
          check false;
          st.call_inference <- Term.Lossy;
          check true;
          require (not st.scope.reading_line) "left a line read active")
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should guard rebuilt variables even at a forced bucket collision"
    (fun () ->
      let table = Eval.Recent.create () in
      Eval.Recent.start table;
      let binder = Term.explicit "i" in
      let code = Term.App (Term.Var 1, Term.Var 0) in
      let close binder body value =
        Term.VLam (binder, { Term.env = [ { Term.operand_raw = value } ]; body })
      in
      let line i = close binder code (Term.VRigid (i, [])) in
      let first = line 2 and second = line 2 in
      let saved = Term.Lam (binder, code) in
      Eval.Recent.remember table 0 3 first saved;
      let lookup =
        Eval.Recent.find_matching Eval.Recent.Reopened_variables table 0
      in
      let result = function Null -> None | This term -> Some term in
      assert_eq ~expected:None (result (Eval.Recent.find table 0 3 second));
      assert_eq ~expected:(Some saved) (result (lookup 3 second));
      assert_eq ~expected:None (result (lookup 4 second));
      let miss x = assert_eq ~expected:None (result (lookup 3 x)) in
      miss (line 1);
      miss (close (Term.explicit "j") code (Term.VRigid (2, [])));
      miss
        (close binder (Term.App (Term.Var 0, Term.Var 1)) (Term.VRigid (2, [])));
      miss (close binder code (Term.VRigid (2, [ Term.EProj (0, 4) ])));
      miss (close binder code (Term.VFlex (2, []))));
  it "should reuse rebuilt lambdas only with the same captures and code"
    (fun () ->
      let binder = Term.explicit "i" and body = Term.Var 1 in
      let rec graph n =
        if n = 0 then Term.VRigid (0, [])
        else
          let child = graph (n - 1) in
          Term.VDef
            ( Term.erased,
              [
                Term.EApp { Term.operand_raw = child };
                Term.EApp { Term.operand_raw = child };
              ] )
      in
      let env = [ { Term.operand_raw = graph 14 } ] in
      let close env = Term.VLam (binder, { Term.env; Term.body }) in
      let first = close env and second = close (Sys.opaque_identity env) in
      require (first != second) "expected independent wrappers";
      let pair v =
        Term.VDef
          ( Term.erased,
            [
              Term.EApp { Term.operand_raw = v };
              Term.EApp { Term.operand_raw = first };
            ] )
      in
      let shared = function
        | Term.App (Term.App (_, a), b) -> a == b
        | _ -> fail "missing lambda pair"
      in
      let st = Term.create () in
      let read = Eval.quote_line st 1 in
      let both = pair second in
      assert_eq ~expected:(Eval.quote st 1 both) (read both);
      require (shared (read both)) "opened a rebuilt lambda twice";
      require (shared (Eval.quote_signature st 1 both)) "reopened a signature";
      assert_eq ~expected:(Eval.quote st 1 both) (Eval.quote_let st 1 both);
      let table = Eval.Recent.create () in
      Eval.Recent.start table;
      Eval.Recent.remember table 0 1 first body;
      let miss v =
        match Eval.Recent.find table 0 1 v with
        | This _ -> fail "reused a different lambda at the same hash"
        | Null -> ()
      in
      miss (close [ { Term.operand_raw = Term.VRigid (1, []) } ]);
      miss (Term.VLam (Term.explicit "j", { Term.env; Term.body }));
      miss (Term.VLam (binder, { Term.env; Term.body = Term.Var 0 }));
      st.Term.faces <- { st.faces with Term.path = 0 };
      require (shared (Eval.quote st 1 both)) "reopened a shared cubical lambda";
      let same_at policy =
        let table = Eval.Quoted.create ~policy () in
        Eval.Quoted.add table ~hash:0 first 1 body;
        fun level value ->
          match Eval.Quoted.find table ~hash:0 value level with
          | This term -> term == body
          | Null -> false
      in
      assert_eq ~expected:false (same_at Eval.Quoted.Primary 1 second);
      List.iter
        (fun policy ->
          let found = same_at policy in
          assert_eq ~expected:true (found 1 second);
          assert_eq ~expected:false (found 2 second);
          assert_eq ~expected:false
            (found 1 (close [ { Term.operand_raw = Term.VRigid (1, []) } ]));
          assert_eq ~expected:false
            (found 1 (Term.VLam (Term.explicit "j", { Term.env; Term.body })));
          assert_eq ~expected:false
            (found 1 (Term.VLam (binder, { Term.env; Term.body = Term.Var 0 }))))
        [ Eval.Quoted.Siblings; Eval.Quoted.Faces ];
      let meta = Term.fresh_meta st in
      let solution v = Eval.quote_full_solution st meta 1 (pair v) in
      (match solution second with
      | This term -> require (shared term) "duplicated a checked solution"
      | Null -> fail "missing solution");
      let blocked v =
        match solution (close [ { Term.operand_raw = v } ]) with
        | Null -> ()
        | This _ -> fail "skipped a scope or occurrence check"
      in
      blocked (Term.VFlex (meta, []));
      blocked (Term.VRigid (2, []));
      equal_int ~expected:0 (Term.depth st));
  it "should replace colliding recent reads without trusting their hash"
    (fun () ->
      let table = Eval.Recent.create () in
      Eval.Recent.start table;
      let values =
        Array.init (Eval.Recent.ways + 1) (fun i -> Term.VLit (Term.Nat i))
      in
      Array.iteri
        (fun i value -> Eval.Recent.remember table 0 1 value (Term.Var i))
        values;
      let found i level =
        match Eval.Recent.find table 0 level values.(i) with
        | This term ->
            assert_eq ~expected:(Term.Var i) term;
            true
        | Null -> false
      in
      require (not (found 0 1)) "retained an evicted value";
      require (not (found 1 2)) "ignored the binder level";
      require (found 1 1 && found Eval.Recent.ways 1) "lost a recent value")

let register_growth it =
  it "should keep a quotation table's entries as it grows" (fun () ->
      let table = Eval.Quoted.create () in
      let count = 3 * Eval.Quoted.initial_capacity in
      let values = Array.init count (fun step -> Term.VLit (Term.Nat step)) in
      let terms = Array.init count (fun step -> Term.Lit (Term.Nat step)) in
      let hash value = Eval.Quoted.hash_key value 0 in
      Array.iteri
        (fun step value ->
          Eval.Quoted.add table ~hash:(hash value) value 0 terms.(step))
        values;
      require
        (Array.length table.Eval.Quoted.levels > Eval.Quoted.initial_capacity)
        "the table did not grow";
      (* Probing stops after eight slots, so a value can go unrecorded, but a
         recorded value keeps its own term through each doubling. *)
      let found = ref 0 in
      Array.iteri
        (fun step value ->
          match Eval.Quoted.find table ~hash:(hash value) value 0 with
          | This term ->
              require (term == terms.(step)) "a value found another term";
              incr found
          | Null -> ())
        values;
      require (2 * !found > count) "most recorded values were lost";
      (* Identity, not structure, finds an entry. *)
      let copy = Term.VLit (Term.Nat 0) in
      match Eval.Quoted.find table ~hash:(hash copy) copy 0 with
      | This _ -> fail "a structurally equal value found an entry"
      | Null -> ());
  it "should read a chain deeper than the sharing threshold back whole"
    (fun () ->
      let st = Term.create () in
      let pair = add st "pair" set Term.Axiom in
      (* The table starts partway down the chain, so most levels are looked up
         in it, and a missed lookup reads the level back again. *)
      let depth = 6000 in
      let rec graph step inner =
        if step > depth then inner
        else
          graph (step + 1)
            (Term.VDef
               ( pair,
                 [
                   Term.EApp { Term.operand_raw = inner };
                   Term.EApp { Term.operand_raw = inner };
                   Term.EApp { Term.operand_raw = Term.VLit (Term.Nat step) };
                 ] ))
      in
      let rec check step term =
        match term with
        | Term.Lit (Term.Nat 0) -> equal_int ~expected:0 step
        | Term.App
            ( Term.App
                (Term.App (Term.Def head, Term.Lit (Term.Nat found)), left),
              _ ) ->
            require
              (head = pair && found = step)
              "a level of the chain was read back wrongly";
            check (step - 1) left
        | _ -> fail "expected an application of the pair"
      in
      check depth (Eval.quote st 0 (graph 1 (Term.VLit (Term.Nat 0)))))
