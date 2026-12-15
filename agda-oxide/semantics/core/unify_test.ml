let describe, require, equal_int = Test.(describe, require, equal_int)
let raises, fail, assert_eq = Test.(raises, fail, assert_eq)
let cells values = List.map (fun value -> { Term.operand_raw = value }) values

let () =
  describe "unify" @@ fun it ->
  let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in

  let set_value = Term.VSort (Term.VUniverse Term.zero_level) in

  let eval st env = Eval.eval st (cells env) in

  let variable level = Term.VRigid (level, []) in
  (* The variable types of a comparison that never reaches a variable head. *)
  let no_variable_type _ = fail "unexpected variable head" in

  let mismatch action =
    raises ~expected:"Term.Mismatch"
      ~matches:(function Term.Mismatch -> true | _ -> false)
      action
  in

  let record_fixture st ~name ~parameters type_ constructor_type fields =
    let add name type_ definition =
      Term.add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
    in
    let info =
      {
        Term.parameters;
        Term.indices = 0;
        Term.constructors = [||];
        Term.record = true;
        Term.eta = true;
        Term.projections = [||];
        Term.transport_parameters = [||];
        Term.irrelevant = [||];
        Term.positive = [||];
        Term.defined = false;
      }
    in
    let record = add name type_ (Term.Datatype info) in
    let constructor =
      add (name ^ ".make") (constructor_type record)
        (Term.Constructor
           {
             Term.datatype = record;
             Term.ordinal = 0;
             Term.parameters;
             Term.fields = List.length fields;
             Term.index_fields = None;
           })
    in
    info.Term.constructors <- [| constructor |];
    info.projections <-
      Array.of_list
        (List.map
           (fun (name, _, type_) -> add name (type_ record) Term.Axiom)
           fields);
    info.irrelevant <-
      Array.of_list (List.map (fun (_, irrelevant, _) -> irrelevant) fields);
    info.defined <- true;
    (record, constructor)
  in

  let unit_record st =
    record_fixture st ~name:"Unit" ~parameters:0 set (fun id -> Term.Def id) []
  in

  it
    "should reuse open record lines only at the entry solutions of one \
     comparison" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let binder = Term.explicit "_" in
      let record, _ =
        record_fixture st ~name:"R" ~parameters:1
          (Term.Pi (binder, set, set))
          (fun id -> Term.Pi (binder, set, Term.App (Term.Def id, Term.Var 0)))
          []
      in
      st.Term.faces <- { st.faces with Term.path = record };
      let meta = Term.fresh_meta st in
      let family =
        Term.VLam
          ( binder,
            {
              Term.env = [];
              Term.body = Term.App (Term.Def record, Term.Meta meta);
            } )
      in
      let read st =
        let #(size, line) = Eval.open_record_line st family in
        equal_int ~expected:0 size;
        line
      in
      let empty st =
        let cache = st.Term.scope in
        equal_int ~expected:(-1) cache.Term.opening_at;
        equal_int ~expected:(-1) cache.bounds_at;
        equal_int ~expected:0 cache.line_count;
        require
          (Array.for_all Option.is_none cache.lines)
          "retained a record line"
      in
      Eval.with_record_lines st (fun () ->
          let first = read st in
          require (read st == first) "reopened the same family";
          Eval.with_operand_capture st ~quotation:Term.erased ~return:None
            (fun () ->
              let fresh = read st in
              assert_eq ~expected:first fresh;
              require (fresh != first) "reused an opening while capturing";
              equal_int ~expected:1 st.scope.line_count);
          empty (Term.fork st ~fuel:100);
          assert_eq ~expected:Unify.Fits
            (Unify.trial ~commit:false st (fun () ->
                 Unify.set_solution st meta set_value;
                 assert_eq
                   ~expected:
                     (Term.VDef
                        (record, [ Term.EApp { Term.operand_raw = set_value } ]))
                   (read st)));
          require (read st == first) "lost the entry state after rollback";
          assert_eq
            ~expected:
              (Term.VDef
                 ( record,
                   [ Term.EApp { Term.operand_raw = Term.VFlex (meta, []) } ] ))
            first;
          for n = 1 to 4 do
            let other =
              Term.VLam
                ( binder,
                  {
                    Term.env = [];
                    Term.body = Term.App (Term.Def record, Term.Lit (Term.Nat n));
                  } )
            in
            let #(_, opened) = Eval.open_record_line st other in
            assert_eq
              ~expected:
                (Term.VDef
                   ( record,
                     [ Term.EApp { Term.operand_raw = Term.VLit (Term.Nat n) } ]
                   ))
              opened
          done;
          let reopened = read st in
          require (reopened != first) "failed to evict an older opening";
          assert_eq ~expected:first reopened);
      empty st;
      mismatch (fun () ->
          Eval.with_record_lines st (fun () ->
              ignore (read st);
              raise Term.Mismatch));
      empty st;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () ->
          Eval.with_record_lines st (fun () ->
              ignore (read st);
              st.fuel <- 0;
              ignore (read st)));
      empty st);

  it "should isolate a cached subtree bound from earlier siblings and solves"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      st.Term.faces <- { st.faces with Term.path = Term.erased };
      let meta = Term.fresh_meta st in
      let shared =
        Term.VCon
          ( Term.erased,
            [
              { Term.operand_raw = variable 5 };
              { Term.operand_raw = Term.VFlex (meta, []) };
            ] )
      in
      let family level =
        Term.VCon
          ( Term.erased,
            { Term.operand_raw = variable level }
            :: (List.init 254 (fun i ->
                    { Term.operand_raw = Term.VLit (Term.Nat i) })
               @ [ { Term.operand_raw = shared } ]) )
      in
      let empty st =
        require (Option.is_none st.Term.scope.bounds) "retained a bound"
      in
      let read expected =
        let before = st.fuel in
        equal_int ~expected (Eval.transport_bound st shared);
        before - st.fuel
      in
      let first = read 6 in
      let next =
        Eval.with_record_lines st (fun () ->
            equal_int ~expected:21 (Eval.transport_bound st (family 20));
            let next = read 6 in
            empty (Term.fork st ~fuel:1000);
            let outer = st.scope.bounds in
            let trial level fail =
              Unify.trial ~commit:false st (fun () ->
                  Unify.set_solution st meta (variable level);
                  require (read (level + 1) > next) "used a stale bound";
                  Eval.with_transport_bounds st (fun () ->
                      assert_eq ~expected:false (Eval.can_reuse_opening st);
                      empty st;
                      equal_int ~expected:(level + 1)
                        (Eval.transport_bound st (family 20));
                      equal_int ~expected:1 (read (level + 1));
                      if fail then raise Term.Mismatch);
                  require (st.scope.bounds == outer) "lost the outer bounds")
            in
            assert_eq ~expected:Unify.Different (trial 31 true);
            require (st.scope.bounds == outer) "retained a speculative bound";
            equal_int ~expected:next (read 6);
            assert_eq ~expected:Unify.Fits (trial 41 false);
            equal_int ~expected:next (read 6);
            next)
      in
      equal_int ~expected:1 next;
      require (next < first) "revisited the shared subtree";
      empty st;
      mismatch (fun () ->
          Eval.with_record_lines st (fun () ->
              ignore (Eval.transport_bound st (family 1));
              raise Term.Mismatch));
      empty st;
      Unify.set_solution st meta (variable 41);
      ignore (read 42));

  it "should share only completed bounds within a single transport" (fun () ->
      let st = Term.create () in
      let tree =
        Term.VCon
          ( Term.erased,
            List.init 512 (fun i -> { Term.operand_raw = variable i }) )
      in
      let empty () =
        equal_int ~expected:(-1) st.scope.bounds_at;
        require (Option.is_none st.scope.bounds) "retained a line bound"
      in
      let read () = equal_int ~expected:512 (Eval.transport_bound st tree) in
      let shared () =
        assert_eq ~expected:false (Eval.can_reuse_opening st);
        read ();
        read ();
        let before = st.fuel in
        for _ = 1 to 512 do
          Eval.with_line_bounds st read
        done;
        equal_int ~expected:512 (before - st.fuel)
      in
      Eval.with_line_bounds st shared;
      empty ();
      let disabled () =
        Eval.with_line_bounds st (fun () ->
            read ();
            require (Option.is_none st.scope.bounds) "unexpected cache")
      in
      st.call_inference <- Term.Lossy;
      disabled ();
      st.call_inference <- Term.Unique;
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None disabled;
      let meta = Term.fresh_meta st in
      Eval.with_record_lines st (fun () ->
          Unify.set_solution st meta (variable 8);
          disabled ());
      empty ();
      let before = st.fuel in
      read ();
      equal_int ~expected:513 (before - st.fuel);
      st.fuel <- 300;
      Test.raises ~expected:"steps"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> Eval.with_line_bounds st read);
      empty ());

  it "should keep four exact bounds for colliding transport subtrees" (fun () ->
      let st = Term.create () in
      let shared =
        List.init 32 (fun i -> { Term.operand_raw = Term.VLit (Term.Nat i) })
      in
      let tree i =
        Term.VCon (Term.erased, shared @ [ { Term.operand_raw = variable i } ])
      in
      let trees = Array.init 5 tree in
      Array.iter
        (fun t -> equal_int ~expected:(Hashtbl.hash trees.(0)) (Hashtbl.hash t))
        trees;
      let read i =
        let before = Term.remaining_steps st in
        equal_int ~expected:(i + 1) (Eval.transport_bound st trees.(i));
        before - Term.remaining_steps st
      in
      Eval.with_record_lines st (fun () ->
          let warm =
            Term.VCon
              ( Term.erased,
                List.init 256 (fun i -> { Term.operand_raw = variable i }) )
          in
          equal_int ~expected:256 (Eval.transport_bound st warm);
          for i = 0 to 3 do
            require (read i > 1) "accepted a hash match without identity"
          done;
          for i = 0 to 3 do
            equal_int ~expected:1 (read i)
          done;
          require (read 4 > 1) "reused a different subtree bound";
          equal_int ~expected:1 (read 1);
          require (read 0 > 1) "kept the oldest subtree beyond capacity");
      require (read 4 > 1) "reused a bound outside its scope");

  it "should compare copies of shared captures only inside one conversion"
    (fun () ->
      List.iter
        (fun eval_mode ->
          let st = Term.create ~eval_mode ~max_steps:200_000 () in
          st.Term.faces <- { st.faces with Term.path = Term.erased };
          let binder = Term.explicit "x" and body = Term.Var 1 in
          let rec copy n leaf =
            if n = 0 then leaf
            else
              let child = copy (n - 1) leaf in
              Term.VRigid
                ( 0,
                  [
                    Term.EApp { Term.operand_raw = child };
                    Term.EApp { Term.operand_raw = child };
                  ] )
          in
          let close v =
            Term.VLam
              (binder, { Term.body; Term.env = [ { Term.operand_raw = v } ] })
          in
          let make slot = close (copy 22 (variable slot)) in
          let left = make 1 and right = make 1 in
          let different = make 2 in
          let meta = Term.fresh_meta st in
          let captured () = close (copy 22 (Term.VFlex (meta, []))) in
          let empty st =
            equal_int ~expected:0 (Array.length st.Term.scope.captures);
            equal_int ~expected:(-1) st.scope.capture_after
          in
          Eval.with_record_lines st (fun () ->
              Term.charge st 8192;
              let x = captured () and y = captured () in
              let check_assignment slot other =
                assert_eq ~expected:Unify.Fits
                  (Unify.trial ~commit:false st (fun () ->
                       Unify.set_solution st meta (variable slot);
                       let before = st.fuel in
                       Unify.equate st 3 x y;
                       require
                         (before - st.fuel < 2048)
                         "opened identical captures";
                       require
                         (not (Unify.convertible st 3 x other))
                         "reused a rolled-back solution"));
                assert_eq ~expected:None st.metas.(meta).Term.solution
              in
              check_assignment 1 different;
              (* Each mismatch defers the next graph comparison. *)
              Term.charge st 256;
              check_assignment 2 left);
          empty st;
          Eval.with_record_lines st (fun () ->
              Term.charge st 8192;
              let start = st.fuel in
              require
                (Unify.convertible st 3 left right)
                "equal copies differed";
              require (start - st.fuel < 2048) "opened the repeated tree";
              require (Array.length st.scope.captures > 0) "no shared subgraphs";
              empty (Term.fork st ~fuel:100);
              require
                (not (Unify.convertible st 3 left different))
                "ignored a different leaf");
          empty st;
          mismatch (fun () ->
              Eval.with_record_lines st (fun () ->
                  Term.charge st 8192;
                  Unify.equate st 3 left right;
                  Unify.equate st 3 left different));
          empty st)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should compare a solved projection without caching a trial's result"
    (fun () ->
      let st = Term.create ~max_steps:50_000 () in
      let binder = Term.explicit "x" and body = Term.Var 1 in
      let meta = Term.fresh_meta st in
      let args = Term.spine_of [ variable 1; variable 2 ] in
      let close v =
        let rec nest remaining v =
          if remaining = 0 then v
          else nest (remaining - 1) (Term.VRigid (0, Term.spine_of [ v ]))
        in
        { Term.body; env = cells [ nest 64 v ] }
      in
      let flexible = close (Term.VFlex (meta, args)) in
      let left = close (variable 1) and right = close (variable 2) in
      Eval.with_record_lines st (fun () ->
          Term.charge st 8192;
          let check index selected other =
            let trial =
              Unify.trial ~commit:false st (fun () ->
                  let solution =
                    eval st []
                      (Term.Lam (binder, Term.Lam (binder, Term.Var index)))
                  in
                  Unify.set_solution st meta solution;
                  require
                    (Unify.same_captures st flexible selected)
                    "missed solved projection";
                  require
                    (Unify.same_captures st selected flexible)
                    "missed reversed projection";
                  require
                    (not (Unify.same_captures st flexible other))
                    "accepted the wrong slot";
                  require
                    (not (Unify.matching_captures st 1024 flexible selected))
                    "stored a solution-dependent witness";
                  let wrap c = Term.VLam (binder, c) in
                  require
                    (not (Unify.convertible st 3 (wrap flexible) (wrap other)))
                    "compared a different argument")
            in
            assert_eq ~expected:Unify.Fits trial;
            assert_eq ~expected:None st.metas.(meta).solution;
            require
              (not (Unify.same_captures st flexible selected))
              "reused a rolled-back projection"
          in
          check 1 left right;
          check 0 right left));
  it "should require an exactly saturated projection of a plain argument"
    (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "x" and body = Term.Var 1 in
      let meta = Term.fresh_meta st in
      Unify.set_solution st meta
        (eval st [] (Term.Lam (binder, Term.Lam (binder, Term.Var 1))));
      let close v = { Term.body; env = cells [ v ] } in
      let x = variable 0 and y = variable 1 in
      let compare args =
        Unify.same_captures st (close (Term.VFlex (meta, args))) (close x)
      in
      Eval.with_record_lines st (fun () ->
          require
            (compare (Term.spine_of [ x; y ]))
            "missed the oldest argument";
          require (not (compare (Term.spine_of [ x ]))) "partial projection";
          require (not (compare (Term.spine_of [ x; x; y ]))) "extra argument";
          require
            (not (compare (Term.EProj (0, 1) :: Term.spine_of [ x ])))
            "projection elimination";
          require
            (not
               (compare
                  (Term.spine_of [ Term.VRigid (0, Term.spine_of [ y ]); y ])))
            "applied variable";
          require
            (not
               (Unify.matching_spines st
                  (Term.spine_of [ Term.VFlex (meta, Term.spine_of [ x; y ]) ])
                  (Term.spine_of [ x ])))
            "used a solution for spine comparison";
          let at_arity n =
            let rec wrap count result =
              if count = 0 then result
              else wrap (count - 1) (Term.Lam (binder, result))
            in
            let id = Term.fresh_meta st in
            Unify.set_solution st id (eval st [] (wrap n (Term.Var (n - 1))));
            let spine = Term.spine_of (List.init n variable) in
            Unify.same_captures st (close (Term.VFlex (id, spine))) (close x)
          in
          require (at_arity 32) "missed the last supported binder";
          require (not (at_arity 33)) "exceeded the projection scan bound";
          st.call_inference <- Term.Lossy;
          require (not (compare (Term.spine_of [ x; y ]))) "lossy comparison"));
  it "should retain new completed captures after saturating a bucket" (fun () ->
      let st = Term.create ~max_steps:30_000 () in
      let body = Term.Var 1 in
      let close leaf =
        let rec copy n value =
          if n = 0 then value
          else
            copy (n - 1)
              (Term.VRigid (n, [ Term.EApp { Term.operand_raw = value } ]))
        in
        { Term.body; env = [ { Term.operand_raw = copy 64 (variable leaf) } ] }
      in
      Eval.with_record_lines st (fun () ->
          let check a b =
            require (Unify.matching_captures st 256 a b) "lost equal copies"
          in
          for _ = 1 to 17 do
            check
              (close (Sys.opaque_identity 0))
              (close (Sys.opaque_identity 0))
          done;
          let a = close 0 and b = close 0 in
          check a b;
          require (Unify.matching_captures st 2 a b) "revisited a recent pair";
          require
            (not (Unify.matching_captures st 256 a (close 1)))
            "accepted a different leaf"));
  it "should compare both the call and its result in a captured environment"
    (fun () ->
      let st = Term.create () in
      st.Term.call_inference <- Term.Lossy;
      let body = Term.Var 1 in
      let close f arg result =
        {
          Term.body;
          Term.env =
            [
              {
                Term.operand_raw =
                  Term.VCall
                    ( f,
                      [ Term.EApp { Term.operand_raw = variable arg } ],
                      variable result );
              };
            ];
        }
      in
      Eval.with_record_lines st (fun () ->
          let check expected v =
            assert_eq ~expected (Unify.matching_captures st 128 (close 3 0 1) v)
          in
          check true (close 3 0 1);
          check false (close 4 0 1);
          check false (close 3 2 1);
          check false (close 3 0 2);
          assert_eq ~expected:false
            (Unify.matching_captures st 1 (close 3 0 1)
               (close (Sys.opaque_identity 3) 0 1))));
  it "should preserve solving and exhaustion when inspecting captures"
    (fun () ->
      let st = Term.create ~max_steps:40_000 () in
      st.Term.faces <- { st.faces with Term.path = Term.erased };
      let binder = Term.explicit "x" and body = Term.Var 1 in
      let close v =
        Term.VLam
          (binder, { Term.body; Term.env = [ { Term.operand_raw = v } ] })
      in
      let m = Term.fresh_meta st in
      let x = close (Term.VFlex (m, [])) and y = close (variable 0) in
      Eval.with_record_lines st (fun () ->
          Term.charge st 8192;
          assert_eq ~expected:Unify.Fits
            (Unify.trial ~commit:false st (fun () ->
                 Unify.equate st 1 x (close (Term.VLit (Term.Nat 3)))));
          assert_eq ~expected:None st.metas.(m).Term.solution;
          require (not (Unify.convertible st 1 x y)) "stale solution";
          Term.charge st 8192;
          Unify.equate st 1 x (close (Term.VLit (Term.Nat 4)));
          assert_eq ~expected:(Some (Term.VLit (Term.Nat 4)))
            st.metas.(m).Term.solution);
      raises ~expected:"step limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () ->
          Eval.with_record_lines st (fun () ->
              Term.charge st (st.fuel - 1);
              Unify.equate st 1 (close (variable 0)) (close (variable 0))));
      equal_int ~expected:(-1) st.scope.capture_after;
      equal_int ~expected:0 (Array.length st.scope.captures));

  (* A case function with one constructor case, [select chosen x = x]. *)
  let selection ?(result_type = fun _ -> set) st =
    let add name type_ definition =
      Term.add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
    in
    let info =
      {
        Term.parameters = 0;
        Term.indices = 0;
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
    let data = add "Choice" set (Term.Datatype info) in
    let chosen =
      add "chosen" (Term.Def data)
        (Term.Constructor
           {
             Term.datatype = data;
             Term.ordinal = 0;
             Term.parameters = 0;
             Term.fields = 0;
             Term.index_fields = None;
           })
    in
    info.Term.constructors <- [| chosen |];
    let tree =
      Term.Bind
        (Term.Bind
           (Term.Split
              {
                slot = 0;
                data;
                branches = [: Some (0, Term.Body (Term.Var 0)) :];
                index_refinements = None;
              }))
    in
    let result = result_type data in
    let type_ =
      Term.Pi
        ( Term.explicit "choice",
          Term.Def data,
          Term.Pi (Term.explicit "x", result, result) )
    in
    let select =
      add "select" type_
        (Term.Function
           { Term.tree = Some tree; Term.constant = None; Term.builtin = None })
    in
    let call choice argument =
      eval st [ argument; choice ]
        (Term.App (Term.App (Term.Def select, Term.Var 1), Term.Var 0))
    in
    (call, Term.VCon (chosen, []))
  in

  let datatype_family st =
    let type_ =
      Term.Pi (Term.explicit "A", set, Term.Pi (Term.explicit "B", set, set))
    in
    Term.add_global st ~name:"Pair" ~type_ ~type_value:(eval st [] type_)
      (Term.Datatype
         {
           Term.parameters = 2;
           Term.indices = 0;
           Term.constructors = [||];
           Term.record = false;
           Term.eta = false;
           Term.projections = [||];
           Term.transport_parameters = [||];
           Term.irrelevant = [||];
           Term.positive = [||];
           Term.defined = true;
         })
  in

  let naturals st =
    let add name type_ definition =
      Term.add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
    in
    let info =
      {
        Term.parameters = 0;
        Term.indices = 0;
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
    let datatype = add "Nat" set (Term.Datatype info) in
    let nat = Term.Def datatype in
    let constructor name ordinal fields type_ =
      add name type_
        (Term.Constructor
           {
             Term.datatype;
             Term.ordinal;
             Term.parameters = 0;
             Term.fields;
             Term.index_fields = None;
           })
    in
    let zero = constructor "zero" 0 0 nat in
    let suc = constructor "suc" 1 1 (Term.Pi (Term.explicit "n", nat, nat)) in
    info.Term.constructors <- [| zero; suc |];
    Term.bind_naturals st ~zero ~suc;
    (datatype, zero, suc)
  in

  let addition st ~name ~builtin datatype suc =
    let nat = Term.Def datatype in
    let type_ =
      Term.Pi (Term.explicit "n", nat, Term.Pi (Term.explicit "m", nat, nat))
    in
    let fn = { Term.tree = None; Term.constant = None; Term.builtin } in
    let id =
      Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
        (Term.Function fn)
    in
    let recursive_call =
      Term.App (Term.App (Term.Def id, Term.Var 0), Term.Var 1)
    in
    fn.Term.tree <-
      Some
        (Term.Bind
           (Term.Bind
              (Term.Split
                 {
                   slot = 0;
                   data = datatype;
                   branches =
                     [:
                       Some (0, Term.Body (Term.Var 0));
                       Some
                         (1, Term.Body (Term.App (Term.Con suc, recursive_call)));
                     :];
                   index_refinements = None;
                 })));
    fun left right ->
      eval st [ right; left ]
        (Term.App (Term.App (Term.Def id, Term.Var 1), Term.Var 0))
  in

  let literal_cases st datatype cases fallback =
    let nat = Term.Def datatype in
    let type_ =
      Term.Pi
        (Term.explicit "choice", nat, Term.Pi (Term.explicit "input", nat, nat))
    in
    let tree =
      Term.Bind (Term.Bind (Term.Split_literal { slot = 0; cases; fallback }))
    in
    let id =
      Term.add_global st ~name:"literalCases" ~type_
        ~type_value:(eval st [] type_)
        (Term.Function
           { Term.tree = Some tree; Term.constant = None; Term.builtin = None })
    in
    fun choice input ->
      eval st [ input; choice ]
        (Term.App (Term.App (Term.Def id, Term.Var 1), Term.Var 0))
  in

  (* A record with eta and two fields; the second is irrelevant when asked. *)
  let pair st ~irrelevant =
    let add name type_ definition =
      Term.add_global st ~name ~type_ ~type_value:(Eval.eval st [] type_)
        definition
    in
    let record =
      add "Pair" set
        (Term.Datatype
           {
             Term.parameters = 0;
             Term.indices = 0;
             Term.constructors = [||];
             Term.record = true;
             Term.eta = true;
             Term.projections = [||];
             Term.transport_parameters = [||];
             Term.irrelevant = [||];
             Term.positive = [||];
             Term.defined = false;
           })
    in
    let constructor =
      add "_,_"
        (Term.Pi
           ( Term.explicit "a",
             set,
             Term.Pi (Term.explicit "b", set, Term.Def record) ))
        (Term.Constructor
           {
             Term.datatype = record;
             Term.ordinal = 0;
             Term.parameters = 0;
             Term.fields = 2;
             Term.index_fields = None;
           })
    in
    let projection name =
      add name
        (Term.Pi (Term.explicit "p", Term.Def record, set))
        (Term.Function
           { Term.tree = None; Term.constant = None; Term.builtin = None })
    in
    let first = projection "fst" in
    let second = projection "snd" in
    (match (Term.global st record).Term.definition with
    | Term.Datatype info ->
        info.Term.constructors <- [| constructor |];
        info.projections <- [| first; second |];
        if irrelevant then info.irrelevant <- [| false; true |];
        info.defined <- true
    | _ -> fail "not a datatype");
    (constructor, first, second)
  in
  it "should distinguish a successful probe from mismatch and blocking"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let hole = Term.VFlex (meta, []) in
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 0 hole set_value);
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 1 hole (variable 0));
      assert_eq ~expected:Unify.Different
        (Unify.probe_equate st 0 set_value (Term.VDef (Term.level_type, [])));
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:[] (Term.postponed st));
  it "should restore assignments and constraints after a failed trial"
    (fun () ->
      let st = Term.create () in
      let stalled = Term.fresh_meta st in
      Unify.equate st 1 (Term.VFlex (stalled, [])) (variable 0);
      let saved = Term.postponed st in
      let hole = Term.fresh_meta st in
      let function_type domain body =
        Term.VPi (Term.explicit "_", domain, { Term.env = []; Term.body })
      in
      let left = function_type (Term.VFlex (hole, [])) set in
      let right = function_type set_value (Term.Def Term.level_type) in
      let fuel = Term.remaining_steps st in
      require
        (not (Unify.try_equate st 1 left right))
        "mismatched result committed";
      require
        (not (Term.meta_solved st hole))
        "a failed trial assigned the domain";
      equal_int ~expected:0 (Term.solved_count st);
      require (Term.postponed st == saved) "a prior constraint changed";
      require (Term.remaining_steps st < fuel) "the trial refunded its work";
      require
        (Unify.try_equate st 1 left (function_type set_value set))
        "a matching result was rejected";
      require (Term.meta_solved st hole)
        "a successful trial lost its assignment";
      require
        (Term.postponed st == saved)
        "success discarded a prior constraint");
  it "should reclaim pruned metavariables after an undecided trial" (fun () ->
      let st = Term.create () in
      let hole = Term.fresh_meta st in
      let x = variable 0 and y = variable 1 in
      let repeated =
        Term.VFlex
          ( hole,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = x };
            ] )
      in
      require
        (not (Unify.try_equate st 2 repeated x))
        "an undecided trial committed";
      equal_int ~expected:1 (Term.meta_count st);
      equal_int ~expected:0 (Term.solved_count st);
      require (not (Term.meta_solved st hole)) "pruning survived the rollback";
      require (Term.postponed st = []) "the speculative equation survived";
      equal_int ~expected:1 (Term.fresh_meta st));
  it "should let an outer trial undo what a nested trial committed" (fun () ->
      let st = Term.create () in
      let hole = Term.fresh_meta st and other = Term.fresh_meta st in
      let x = variable 0 and y = variable 1 in
      let repeated =
        Term.VFlex
          ( hole,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = x };
            ] )
      in
      let outer =
        Unify.trial ~commit:false st (fun () ->
            (* The inner trial waits on the pruned equation and is undone. *)
            require
              (Unify.trial ~commit:true st (fun () ->
                   Unify.equate st 2 repeated x)
              = Unify.Waits)
              "the pruned equation did not wait";
            equal_int ~expected:2 (Term.meta_count st);
            require (Term.postponed st = []) "the inner equation survived";
            (* This one commits into the outer trial. *)
            require
              (Unify.trial ~commit:true st (fun () ->
                   Unify.equate st 2 (Term.VFlex (other, [])) set_value)
              = Unify.Fits)
              "a solvable equation did not fit";
            require (Term.meta_solved st other) "the inner commit was lost")
      in
      require (outer = Unify.Fits) "the outer trial did not fit";
      require
        (not (Term.meta_solved st other))
        "the outer rollback kept a solution";
      equal_int ~expected:2 (Term.meta_count st);
      equal_int ~expected:0 (Term.solved_count st);
      require (Term.postponed st = []) "a speculative equation survived");
  it "should roll back a probe that exhausts the metavariable budget" (fun () ->
      let st = Term.create ~max_metas:2 () in
      let hole = Term.fresh_meta st and family = Term.fresh_meta st in
      let x = variable 0 and y = variable 1 in
      let repeated =
        Term.VFlex
          ( family,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = x };
            ] )
      in
      let pi domain codomain =
        Term.VPi
          ( Term.explicit "_",
            domain,
            {
              Term.env = [ { Term.operand_raw = codomain } ];
              Term.body = Term.Var 1;
            } )
      in
      let hole = Term.VFlex (hole, []) in
      Term.set_origin st 19;
      raises ~expected:"metavariable budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Metas -> true | _ -> false)
        (fun () ->
          ignore (Unify.probe_equate st 2 (pi hole repeated) (pi set_value x)));
      equal_int ~expected:19 (Term.origin st);
      equal_int ~expected:0 (Term.depth st);
      equal_int ~expected:0 (Term.solved_count st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:false (Unify.convertible st 2 hole set_value);
      assert_eq ~expected:true (Unify.try_equate st 2 hole set_value));
  it "should ensure that pattern equations are solved by renaming" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let x = variable 0 in
      (* ?m x =?= x → x gives ?m := λ x. x → x *)
      Unify.equate st 1
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]))
        (eval st [ x ] (Term.Pi (Term.explicit "_", Term.Var 0, Term.Var 1)));
      require (Term.meta_solved st meta) "a pattern equation was not solved";
      require
        (Eval.quote st 0 (eval st [] (Term.Meta meta))
        = Term.Lam
            ( Term.explicit "x",
              Term.Pi (Term.explicit "_", Term.Var 0, Term.Var 1) ))
        "the wrong solution was recorded");
  it "should ensure that projections of a variable are pattern arguments"
    (fun () ->
      let projected field =
        Term.VRigid (0, [ Term.EProj (field, 100 + field) ])
      in
      (* ?m (fst p) (snd p) =?= snd p → fst p gives ?m := λ a b. b → a *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VFlex
           ( meta,
             [
               Term.EApp { Term.operand_raw = projected 1 };
               Term.EApp { Term.operand_raw = projected 0 };
             ] ))
        (Term.VPi
           ( Term.explicit "_",
             projected 1,
             {
               Term.env = [ { Term.operand_raw = variable 0 } ];
               Term.body = Term.Proj (Term.Var 1, 0, 100);
             } ));
      require (Term.meta_solved st meta)
        "projections were not taken as arguments";
      require
        (Eval.quote st 0 (eval st [] (Term.Meta meta))
        = Term.Lam
            ( Term.explicit "x",
              Term.Lam
                ( Term.explicit "x",
                  Term.Pi (Term.explicit "_", Term.Var 0, Term.Var 2) ) ))
        "the wrong solution was recorded";
      (* A projection that is not an argument cannot be mentioned. *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = projected 0 } ]))
        (projected 1);
      require (not (Term.meta_solved st meta)) "an absent projection escaped";
      (* Nor can the variable itself: it is more than the projections given. *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = projected 0 } ]))
        (variable 0);
      require (not (Term.meta_solved st meta)) "the whole variable escaped";
      (* The same projection twice, or the variable beside its projection, is
     no pattern. *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VFlex
           ( meta,
             [
               Term.EApp { Term.operand_raw = projected 0 };
               Term.EApp { Term.operand_raw = projected 0 };
             ] ))
        (projected 0);
      require
        (not (Term.meta_solved st meta))
        "a repeated projection was a pattern";
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VFlex
           ( meta,
             [
               Term.EApp { Term.operand_raw = projected 0 };
               Term.EApp { Term.operand_raw = variable 0 };
             ] ))
        (projected 0);
      require
        (not (Term.meta_solved st meta))
        "a variable beside its projection was a pattern");
  it "should assemble an eta pair from matching postponed projections"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(frozen = false)
          ?(other = false) ?(guarded = false) ?(level = 3) ?(args = [ 0; 1 ])
          ?source ?(result = 1) ?(wrong_field = false) ?(reverse = false)
          expected =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let projection id =
          if id = first then Some (data, 0)
          else if id = second then Some (data, 1)
          else None
        in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let head = if other then Term.fresh_meta st else meta in
        let applied id args =
          List.rev_map
            (fun i -> Term.EApp { Term.operand_raw = variable i })
            args
          |> fun spine -> Term.VFlex (id, spine)
        in
        let left = applied meta [ 0; 1 ] in
        let observe level guarded left right =
          let left, right = if reverse then (right, left) else (left, right) in
          {
            Term.level;
            Term.left;
            Term.right;
            Term.origin = 0;
            Term.inversion = 0;
            Term.arguments = 0;
            Term.guarded;
          }
        in
        let x, y, solution =
          match source with
          | None ->
              ( variable 0,
                variable result,
                Term.VCon
                  ( constructor,
                    [
                      { Term.operand_raw = variable 1 };
                      { Term.operand_raw = variable 0 };
                    ] ) )
          | Some source ->
              ( Eval.apply_elim st (variable source) (Term.EProj (0, first)),
                Eval.apply_elim st (variable result) (Term.EProj (1, second)),
                variable source )
        in
        let one =
          observe 3 false (Eval.apply_elim st left (Term.EProj (0, first))) x
        in
        let two =
          observe level guarded y
            (Eval.apply_elim st (applied head args)
               (Term.EProj (1, if wrong_field then first else second)))
        in
        st.Term.postponed <- [ two; one ];
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 3 left solution));
        equal_int ~expected:0 (Term.depth st)
      in
      check true;
      check ~reverse:true true;
      check ~guarded:true ~reverse:true false;
      check ~source:1 true;
      check ~source:0 ~result:0 ~reverse:true true;
      check ~source:0 false;
      check ~source:2 ~result:2 false;
      check ~source:1 ~eta:false false;
      check ~source:1 ~irrelevant:true false;
      check ~source:1 ~wrong_field:true false;
      check ~source:1 ~guarded:true ~reverse:true false;
      check ~source:1 ~args:[ 1; 0 ] false;
      check ~other:true false;
      check ~args:[ 1; 0 ] false;
      check ~result:2 false;
      check ~level:4 false;
      check ~wrong_field:true false;
      check ~frozen:true false;
      check ~eta:false false;
      check ~irrelevant:true false);
  it "should reconstruct a wrapped eta pair from exactly its two fields"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(frozen = false)
          ?(other = 0) fields expected =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let _, wrap =
          record_fixture st ~name:"Wrapped" ~parameters:0 set
            (fun record ->
              Term.Pi (Term.explicit "x", Term.Def data, Term.Def record))
            [
              ( "unwrap",
                false,
                fun record ->
                  Term.Pi (Term.explicit "w", Term.Def record, Term.Def data) );
            ]
        in
        let projection id =
          if id = first then Some (data, 0)
          else if id = second then Some (data, 1)
          else None
        in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let argument field =
          let source, id = if field = 0 then (0, first) else (other, second) in
          Term.EApp
            {
              Term.operand_raw = Term.VRigid (source, [ Term.EProj (field, id) ]);
            }
        in
        let left = Term.VFlex (meta, List.rev_map argument fields) in
        let right = Term.VCon (wrap, [ { Term.operand_raw = variable 0 } ]) in
        (* Test the postponed equation before ordinary pruning can
           replace a mixed-source spine by a narrower metavariable. *)
        st.Term.postponed <-
          [
            {
              Term.level = 2;
              Term.left;
              Term.right;
              Term.origin = 0;
              Term.inversion = 0;
              Term.arguments = 0;
              Term.guarded = false;
            };
          ];
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Unify.convertible st 2 left right);
        equal_int ~expected:0 (Term.depth st)
      in
      check [ 0; 1 ] true;
      check [ 1; 0 ] true;
      check [ 0 ] false;
      check [ 0; 0 ] false;
      check [ 1; 0; 1 ] false;
      check ~other:1 [ 0; 1 ] false;
      check ~eta:false [ 0; 1 ] false;
      check ~irrelevant:true [ 0; 1 ] false;
      check ~frozen:true [ 0; 1 ] false);
  it "should recover an eta pair inside a blocked projection" (fun () ->
      let check ?(swapped = false) ?(escape = false) ?(blocked = true)
          ?(other = false) ?(retained = false) expected =
        let st = Term.create ~max_steps:4096 () in
        if retained then st.Term.call_inference <- Term.Lossy;
        let constructor, first, second = pair st ~irrelevant:false in
        let data = (Term.constructor_info st constructor).Term.datatype in
        let projection id =
          if id = first then Some (data, 0)
          else if id = second then Some (data, 1)
          else None
        in
        let meta = Term.fresh_meta st in
        let field = Term.VRigid (0, [ Term.EProj (0, first) ]) in
        let fst =
          Term.EApp
            {
              Term.operand_raw =
                (if retained then
                   Term.VCall
                     ( first,
                       [ Term.EApp { Term.operand_raw = variable 0 } ],
                       field )
                 else field);
            }
        in
        let snd =
          Term.EApp
            {
              Term.operand_raw =
                Term.VRigid
                  ((if other then 1 else 0), [ Term.EProj (1, second) ]);
            }
        in
        let left =
          Term.VFlex (meta, if swapped then [ fst; snd ] else [ snd; fst ])
        in
        let source = variable (if escape then 2 else 0) in
        let right =
          if not blocked then source
          else
            let ty =
              Term.Pi (Term.explicit "p", Term.Def data, Term.Def data)
            in
            let f =
              Term.add_global st ~name:"observe" ~type_:ty
                ~type_value:(eval st [] ty)
                (Term.Function
                   {
                     Term.tree = None;
                     Term.constant = None;
                     Term.builtin = None;
                   })
            in
            (* A retained call mentions a discarded parameter. Its computed
               result must still fit the inverse. *)
            let argument =
              if retained then
                Term.VCall
                  (f, [ Term.EApp { Term.operand_raw = variable 1 } ], source)
              else source
            in
            Term.VBlocked
              ( f,
                [
                  Term.EProj (0, first);
                  Term.EApp { Term.operand_raw = argument };
                ],
                Term.undefined f )
        in
        st.Term.postponed <-
          [
            {
              Term.level = 3;
              Term.left;
              Term.right;
              Term.origin = 0;
              Term.inversion = 0;
              Term.arguments = 0;
              Term.guarded = false;
            };
          ];
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 3 left right));
        equal_int ~expected:0 (Term.depth st)
      in
      check true;
      check ~blocked:false true;
      check ~swapped:true true;
      check ~other:true false;
      check ~retained:true true;
      check ~retained:true ~swapped:true true;
      check ~retained:true ~other:true false;
      check ~retained:true ~escape:true false;
      check ~escape:true false);
  it "should restrict arguments applied to a known relevant projection"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(wrong = false)
          ?(inside = false) ?(hidden = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let projection id = if id = second then Some (data, 1) else None in
        let f = variable 0 and later = variable 1 in
        let meta = Term.fresh_meta st in
        let argument =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = later };
                Term.EApp { Term.operand_raw = f };
              ] )
        in
        let left =
          Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = f } ])
        in
        let field = Term.EProj (1, if wrong then first else second) in
        let args =
          if inside then
            [
              Term.EApp { Term.operand_raw = f };
              field;
              Term.EApp { Term.operand_raw = argument };
            ]
          else [ Term.EApp { Term.operand_raw = argument }; field ]
        in
        let right = Term.VRigid ((if hidden then 1 else 0), args) in
        Unify.equate st 2 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:false (Unify.try_equate st 2 argument later);
          assert_eq ~expected:true (Unify.try_equate st 2 argument f);
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 2 left right))
      in
      check true;
      check ~hidden:true false;
      check ~wrong:true false;
      check ~inside:true false;
      check ~eta:false false;
      check ~irrelevant:true false);
  it "should restrict a fully applied family field without record eta"
    (fun () ->
      let check ?(irrelevant = false) ?(sealed = false) ?(partial = false)
          ?(wrong = false) ?(wrapped = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let binder = { (Term.explicit "x") with Term.irrelevant } in
        let family =
          Term.Pi (Term.explicit "a", set, Term.Pi (binder, set, set))
        in
        let data, _ =
          record_fixture st ~name:"R" ~parameters:0 set
            (fun id -> Term.Pi (Term.explicit "F", family, Term.Def id))
            [
              ( "F",
                false,
                fun id -> Term.Pi (Term.explicit "r", Term.Def id, family) );
            ]
        in
        let info = Term.datatype_info st data in
        info.Term.eta <- false;
        let id = info.projections.(0) in
        (Term.global st id).Term.sealed <- sealed;
        let projection name =
          if name = id then Some (data, if wrong then 1 else 0) else None
        in
        let receiver = variable 0 and x = variable 1 and later = variable 2 in
        let meta = Term.fresh_meta st in
        let argument =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = later };
                Term.EApp { Term.operand_raw = x };
                Term.EApp { Term.operand_raw = receiver };
              ] )
        in
        let left =
          Term.VFlex
            ( Term.fresh_meta st,
              [
                Term.EApp { Term.operand_raw = x };
                Term.EApp { Term.operand_raw = receiver };
              ] )
        in
        let rest = [ Term.EProj (0, id) ] in
        let right =
          Term.VRigid
            ( 0,
              Term.EApp { Term.operand_raw = argument }
              ::
              (if partial then rest
               else Term.EApp { Term.operand_raw = x } :: rest) )
        in
        let right =
          if not wrapped then right
          else
            let type_ = Term.Pi (Term.explicit "A", set, set) in
            let wrap =
              Term.add_global st ~name:"Wrap" ~type_
                ~type_value:(eval st [] type_) Term.Axiom
            in
            Term.VDef (wrap, [ Term.EApp { Term.operand_raw = right } ])
        in
        Unify.equate st 3 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:false (Unify.try_equate st 3 argument later);
          assert_eq ~expected:true (Unify.try_equate st 3 argument x);
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 3 left right))
      in
      List.iter
        (fun wrapped ->
          check ~wrapped true;
          check ~wrapped ~irrelevant:true false;
          check ~wrapped ~partial:true false;
          check ~wrapped ~sealed:true false;
          check ~wrapped ~wrong:true false)
        [ false; true ]);
  it "should prune an applied eta field only when its sibling suffices"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(whole = true)
          ?(same = false) ?(capture = false) ?(nested = false) ~expected () =
        let st = Term.create () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let projection id = if id = first then Some (data, 0) else None in
        let meta = Term.fresh_meta st in
        let parent = if nested then [ Term.EProj (0, first) ] else [] in
        let argument =
          Term.VRigid
            ( 0,
              Term.EApp { Term.operand_raw = variable 1 }
              :: Term.EProj (0, first)
              :: parent )
        in
        let inputs =
          if whole then [ Term.EApp { Term.operand_raw = variable 0 } ] else []
        in
        let left =
          Term.VFlex
            ( meta,
              Term.EApp { Term.operand_raw = variable 1 }
              :: Term.EApp { Term.operand_raw = argument }
              :: inputs )
        in
        let field =
          if same then Term.EProj (0, first) else Term.EProj (1, second)
        in
        let extra =
          if capture then
            [
              Term.EApp
                {
                  Term.operand_raw =
                    eval st
                      [ variable 0 ]
                      (Term.Lam
                         (Term.explicit "x", Term.Proj (Term.Var 1, 0, first)));
                };
            ]
          else []
        in
        let right =
          Term.VRigid
            ( 0,
              (Term.EApp { Term.operand_raw = variable 1 } :: extra)
              @ (field :: parent) )
        in
        Unify.equate st 2 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Unify.convertible st 2 left right);
        assert_eq ~expected (Term.meta_solved st meta);
        equal_int ~expected:0 (Term.depth st)
      in
      check ~expected:true ();
      check ~eta:false ~expected:false ();
      check ~irrelevant:true ~expected:false ();
      check ~whole:false ~expected:false ();
      check ~same:true ~expected:false ();
      check ~capture:true ~expected:false ();
      check ~nested:true ~expected:true ();
      check ~nested:true ~same:true ~expected:false ();
      (* The lambda mentions the parent field, including both children. *)
      check ~nested:true ~capture:true ~expected:false ());
  it "should separate a bare field from its sibling under a rigid function"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(frozen = false)
          ?(whole = true) ?(reverse = false) argument ~expected =
        let st = Term.create () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let projection id = if id = second then Some (data, 1) else None in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let fst = Term.VRigid (0, [ Term.EProj (0, first) ]) in
        let snd = Term.VRigid (0, [ Term.EProj (1, second) ]) in
        let inputs =
          if whole then [ Term.EApp { Term.operand_raw = variable 0 } ] else []
        in
        let left =
          Term.VFlex
            ( meta,
              Term.EApp { Term.operand_raw = snd }
              :: Term.EApp { Term.operand_raw = variable 1 }
              :: inputs )
        in
        let arg =
          match argument with
          | `First -> fst
          | `Second -> snd
          | `Whole -> variable 0
        in
        let right = Term.VRigid (1, [ Term.EApp { Term.operand_raw = arg } ]) in
        if reverse then Unify.equate st 2 right left
        else Unify.equate st 2 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Unify.convertible st 2 left right);
        equal_int ~expected:0 (Term.depth st)
      in
      check `First ~expected:true;
      check ~reverse:true `First ~expected:true;
      check ~eta:false `First ~expected:false;
      check ~irrelevant:true `First ~expected:false;
      check ~frozen:true `First ~expected:false;
      check ~whole:false `First ~expected:false;
      check `Second ~expected:false;
      check `Whole ~expected:false);
  it "should invert a unique projected input beside independent observations"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(source = 1)
          ?(duplicate = false) ?(freeze = false) ~expected () =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        (Term.datatype_info st data).Term.eta <- eta;
        let projection id = if id = first then Some (data, 0) else None in
        let meta = Term.fresh_meta st in
        if freeze then Term.freeze_meta st meta;
        let observe field =
          let arg = Term.VRigid (source, [ field ]) in
          Term.VRigid
            (2, [ Term.EApp { Term.operand_raw = arg }; Term.EProj (0, first) ])
        in
        let fields =
          [
            { Term.operand_raw = observe (Term.EProj (1, second)) };
            { Term.operand_raw = observe (Term.EProj (0, first)) };
          ]
        in
        let inputs =
          if duplicate then [ Term.EApp { Term.operand_raw = variable 0 } ]
          else []
        in
        let left =
          Term.VFlex
            ( meta,
              Term.EApp { Term.operand_raw = Term.VCon (constructor, fields) }
              :: Term.EApp { Term.operand_raw = variable 0 }
              :: inputs )
        in
        let right = Term.VRigid (0, [ Term.EProj (0, first) ]) in
        Unify.equate st 3 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Unify.convertible st 3 left right);
        assert_eq ~expected (Term.meta_solved st meta);
        equal_int ~expected:0 (Term.depth st)
      in
      check ~expected:true ();
      check ~freeze:true ~expected:false ();
      check ~source:0 ~expected:false ();
      check ~duplicate:true ~expected:false ();
      check ~eta:false ~expected:false ();
      check ~irrelevant:true ~expected:false ());
  it "should check a projected call's companion equation before assignment"
    (fun () ->
      let check ?(irrelevant = false) ?(freeze = false) ?(preserve = false)
          ?(escape = false) ?(wrong = false) ?(swapped = false) expected =
        let st = Term.create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (Term.constructor_info st constructor).Term.datatype in
        let projection id = if id = first then Some (data, 0) else None in
        let nat, _, suc = naturals st in
        let add = addition st ~name:"plus" ~builtin:None nat suc in
        let meta = Term.fresh_meta st in
        if freeze then Term.freeze_meta st meta;
        let type_ = Term.Pi (Term.explicit "k", Term.Def nat, Term.Def data) in
        let f =
          Term.add_global st ~name:"f" ~type_ ~type_value:(eval st [] type_)
            (Term.Function
               { Term.tree = None; Term.constant = None; Term.builtin = None })
        in
        let k = variable 0 and x = variable 2 and y = variable 3 in
        let field index id =
          Term.VBlocked
            (f, Term.EProj (index, id) :: Term.spine_of [ k ], Term.undefined f)
        in
        let fst = field 0 first and snd = field 1 second in
        let at a b = Term.VFlex (meta, Term.spine_of [ k; a; b; x ]) in
        let observe level left right =
          {
            Term.level;
            left;
            right;
            origin = 0;
            inversion = 0;
            arguments = 0;
            guarded = false;
          }
        in
        let call = if swapped then at snd fst else at fst snd in
        st.Term.postponed <-
          [
            observe 3 call (add x (if escape then variable 1 else x));
            observe 4 (at x y) (add x (if wrong then k else x));
          ];
        let solve () = Unify.try_stuck_family ~projection st in
        let solved =
          if preserve then Term.preserve_meta_scope st meta solve else solve ()
        in
        assert_eq ~expected solved;
        assert_eq ~expected (Term.meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:[] st.postponed);
        equal_int ~expected:0 (Term.depth st)
      in
      check true;
      check ~irrelevant:true false;
      check ~freeze:true false;
      check ~preserve:true false;
      check ~escape:true false;
      check ~wrong:true false;
      check ~swapped:true false);
  it "should keep the common positions of two linear variable spines" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let meta = Term.fresh_meta st in
      let x = variable 0 and y = variable 1 and z = variable 2 in
      let call a b =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = b };
              Term.EApp { Term.operand_raw = a };
            ] )
      in
      Unify.equate st 3 (call x y) (call x z);
      Unify.equate st 3 (call x x) x;
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:true (Unify.try_stuck_family st);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:true (Unify.convertible st 3 (call y z) y);
      assert_eq ~expected:false (Unify.convertible st 3 (call y z) z));
  it "should leave repeated and preserved spines alone" (fun () ->
      let x = variable 0 and y = variable 1 and z = variable 2 in
      let check ~preserved second =
        let st = Term.create ~max_steps:4096 () in
        let meta = Term.fresh_meta st in
        let call arg =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = arg };
                Term.EApp { Term.operand_raw = x };
              ] )
        in
        Unify.equate st 3 (call second) (call z);
        let solve () = Unify.try_stuck_family st in
        let solved =
          if preserved then Term.preserve_meta_scope st meta solve else solve ()
        in
        assert_eq ~expected:false solved;
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:1 (Term.meta_count st)
      in
      check ~preserved:false x;
      check ~preserved:true y);
  it "should choose the explicit field for a postponed result family" (fun () ->
      let record = variable 0 in
      let field = Term.VRigid (0, [ Term.EProj (0, 100) ]) in
      let run ?(extra = []) domain =
        let st = Term.create () in
        let meta = Term.fresh_meta st in
        let left =
          Term.VFlex
            ( meta,
              (Term.EApp { Term.operand_raw = field } :: extra)
              @ [ Term.EApp { Term.operand_raw = record } ] )
        in
        let right =
          Term.VPi
            ( Term.explicit "_",
              domain,
              {
                Term.env = [ { Term.operand_raw = record } ];
                Term.body = Term.Proj (Term.Var 1, 0, 100);
              } )
        in
        Unify.equate st 1 left right;
        assert_eq ~expected:false (Term.meta_solved st meta);
        (st, meta, left, right)
      in
      let st, meta, left, right = run field in
      assert_eq ~expected:true (Unify.try_stuck_family st);
      assert_eq
        ~expected:
          (Term.Lam
             ( Term.explicit "x",
               Term.Lam
                 ( Term.explicit "x",
                   Term.Pi (Term.explicit "_", Term.Var 0, Term.Var 1) ) ))
        (Eval.quote st 0 (eval st [] (Term.Meta meta)));
      assert_eq ~expected:true (Unify.convertible st 1 left right);
      let st, meta, _, _ = run record in
      assert_eq ~expected:false (Unify.try_stuck_family st);
      assert_eq ~expected:false (Term.meta_solved st meta);
      let st, meta, _, _ =
        run ~extra:[ Term.EApp { Term.operand_raw = set_value } ] field
      in
      assert_eq ~expected:false (Unify.try_stuck_family st);
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should exclude duplicated record fields from a postponed family solution"
    (fun () ->
      (* In ?F x z (x , y), only z has a unique parameter outside the pair. *)
      let x = variable 0 and y = variable 1 and z = variable 2 in
      let check argument expected =
        let st = Term.create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let carrier = datatype_family st in
        let meta = Term.fresh_meta st in
        let record =
          Term.VCon
            (constructor, [ { Term.operand_raw = y }; { Term.operand_raw = x } ])
        in
        let family =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = record };
                Term.EApp { Term.operand_raw = z };
                Term.EApp { Term.operand_raw = x };
              ] )
        in
        let result =
          Term.VDef
            ( carrier,
              [
                Term.EApp { Term.operand_raw = z };
                Term.EApp { Term.operand_raw = argument };
              ] )
        in
        Unify.equate st 3 family result;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected (Unify.convertible st 3 family result);
        assert_eq ~expected:0 (Term.depth st)
      in
      check z true;
      check x false);
  it "should infer an independent family parameter beside a repeated eta pair"
    (fun () ->
      (* In [B A x y (x , y) = A], neither field can supply A.
         A duplicated field or a repeated A has no unique inverse. *)
      let x = variable 0 and y = variable 1 and a = variable 2 in
      let check ?(extra = []) ?(frozen = false) result expected =
        let st = Term.create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let record =
          Term.VCon
            (constructor, [ { Term.operand_raw = y }; { Term.operand_raw = x } ])
        in
        let family =
          Term.VFlex
            ( meta,
              Term.EApp { Term.operand_raw = record }
              :: Term.EApp { Term.operand_raw = y }
              :: Term.EApp { Term.operand_raw = x }
              :: Term.EApp { Term.operand_raw = a }
              :: extra )
        in
        Unify.equate st 4 family result;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected (Unify.convertible st 4 family result);
        assert_eq ~expected:0 (Term.depth st)
      in
      check a true;
      check x false;
      check y false;
      check (variable 3) false;
      check ~extra:[ Term.EApp { Term.operand_raw = a } ] a false;
      check ~frozen:true a false);
  it "should infer an independent parameter before a pair and a final variable"
    (fun () ->
      (* [F A x y (x , y) z = A] uses the original slot for A. *)
      let x = variable 0
      and y = variable 1
      and a = variable 2
      and z = variable 3 in
      let check ?(extra = []) ?(last = z) ?(irrelevant = false)
          ?(frozen = false) result expected =
        let st = Term.create () in
        let constructor, _, _ = pair st ~irrelevant in
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let record =
          Term.VCon
            (constructor, [ { Term.operand_raw = y }; { Term.operand_raw = x } ])
        in
        let family =
          Term.VFlex
            ( meta,
              Term.EApp { Term.operand_raw = last }
              :: Term.EApp { Term.operand_raw = record }
              :: Term.EApp { Term.operand_raw = y }
              :: Term.EApp { Term.operand_raw = x }
              :: Term.EApp { Term.operand_raw = a }
              :: extra )
        in
        Unify.equate st 5 family result;
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected (Unify.convertible st 5 family result);
        assert_eq ~expected:0 (Term.depth st)
      in
      check a true;
      check ~extra:[ Term.EApp { Term.operand_raw = y } ] a true;
      check x false;
      check y false;
      check (variable 4) false;
      check ~last:a a false;
      check ~extra:[ Term.EApp { Term.operand_raw = a } ] a false;
      check ~irrelevant:true a false;
      check ~frozen:true a false);
  it "should invert both levels of a nested eta pair" (fun () ->
      let st = Term.create () in
      let constructor, _, _ = pair st ~irrelevant:false in
      let pack a b =
        Term.VCon
          (constructor, [ { Term.operand_raw = b }; { Term.operand_raw = a } ])
      in
      let x, y, z, w = (variable 0, variable 1, variable 2, variable 3) in
      let argument = pack (pack x y) (pack z w) in
      let solve ?(frozen = false) arg value =
        let meta = Term.fresh_meta st in
        if frozen then Term.freeze_meta st meta;
        let left =
          Term.VFlex (meta, [ Term.EApp { Term.operand_raw = arg } ])
        in
        Unify.equate st 5 left value;
        (Term.meta_solved st meta, Unify.convertible st 5 left value)
      in
      List.iter
        (fun value -> assert_eq ~expected:(true, true) (solve argument value))
        [ x; y; z; w ];
      let blocked = assert_eq ~expected:(false, false) in
      blocked (solve argument (variable 4));
      blocked (solve ~frozen:true argument x);
      blocked (solve (pack (pack x x) y) x);
      blocked (solve (pack x (pack x y)) x);
      blocked (solve (pack (pack x y) (pack z x)) x);
      blocked (solve (pack x (pack y (pack z w))) w);
      blocked
        (solve (Term.VCon (constructor, [ { Term.operand_raw = pack x y } ])) x);
      blocked
        (solve
           (Term.VCon
              ( constructor,
                [
                  { Term.operand_raw = x };
                  { Term.operand_raw = y };
                  { Term.operand_raw = z };
                ] ))
           x);
      let other, _, _ = pair st ~irrelevant:false in
      blocked
        (solve
           (pack x
              (Term.VCon
                 (other, [ { Term.operand_raw = z }; { Term.operand_raw = y } ])))
           y);
      let data = (Term.constructor_info st constructor).Term.datatype in
      let info = Term.datatype_info st data in
      info.Term.eta <- false;
      blocked (solve argument x);
      info.eta <- true;
      info.irrelevant <- [| false; true |];
      blocked (solve argument w));
  it "should invert an eta record constructor of variables in a family"
    (fun () ->
      (* Agda 2.8.0's [inverseSubst] maps the fields of [?F (x , y) z] to
         the projections of the parameter, so the equation is solved at
         once. *)
      let check ?(fields = fun _ -> [ variable 2; variable 1 ]) protect ~carrier
          ~expected =
        let st = Term.create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let data = (Term.constructor_info st constructor).Term.datatype in
        let argument =
          Term.VCon
            ( constructor,
              List.map (fun field -> { Term.operand_raw = field }) (fields st)
            )
        in
        let meta = Term.fresh_meta st in
        protect st meta;
        let family =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = argument };
                Term.EApp { Term.operand_raw = variable 0 };
              ] )
        in
        let result = Term.VDef (carrier data, []) in
        Unify.equate st 3 family result;
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected:false (Unify.try_stuck_family st);
        assert_eq ~expected (Unify.convertible st 3 family result)
      in
      let assignable _ _ = () and datatype id = id in
      check assignable ~carrier:datatype ~expected:true;
      check Term.freeze_meta ~carrier:datatype ~expected:false;
      check Term.keep_meta ~carrier:datatype ~expected:true;
      check assignable ~carrier:(fun _ -> Term.level_type) ~expected:true;
      (* Agda 2.8.0 inverts only constructors of variables. *)
      check assignable ~carrier:datatype ~expected:false ~fields:(fun st ->
          let _, chosen = selection st in
          [ chosen; variable 1 ]));
  it "should project the fields of an inverted record argument" (fun () ->
      (* [?F (x , y) = x] solves [?F] to the first projection, also when
         a field is itself a projection or a projection of a projection of
         a variable. A repeated field variable leaves the equation open. *)
      let solve fields value =
        let st = Term.create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let meta = Term.fresh_meta st in
        let family =
          Term.VFlex
            ( meta,
              [
                Term.EApp
                  {
                    Term.operand_raw =
                      Term.VCon
                        ( constructor,
                          List.map
                            (fun field -> { Term.operand_raw = field })
                            fields );
                  };
              ] )
        in
        Unify.equate st 3 family value;
        (Term.meta_solved st meta, Unify.convertible st 3 family value)
      in
      assert_eq ~expected:(true, true)
        (solve [ variable 2; variable 1 ] (variable 1));
      assert_eq ~expected:(true, true)
        (solve
           [ variable 2; Term.VRigid (0, [ Term.EProj (0, 100) ]) ]
           (Term.VRigid (0, [ Term.EProj (0, 100) ])));
      assert_eq ~expected:(true, true)
        (solve
           [
             Term.VRigid (0, [ Term.EProj (1, 101); Term.EProj (0, 100) ]);
             variable 1;
           ]
           (Term.VRigid (0, [ Term.EProj (1, 101); Term.EProj (0, 100) ])));
      assert_eq ~expected:(false, false)
        (solve [ variable 1; variable 1 ] (variable 1));
      let first = Term.VRigid (0, [ Term.EProj (0, 100) ])
      and nested =
        Term.VRigid (0, [ Term.EProj (1, 101); Term.EProj (0, 100) ])
      in
      assert_eq ~expected:(false, false) (solve [ first; first ] first);
      assert_eq ~expected:(false, false) (solve [ nested; nested ] nested);
      assert_eq ~expected:(false, false) (solve [ nested; first ] nested);
      List.iter
        (fun field ->
          assert_eq ~expected:(false, false) (solve [ field; variable 1 ] field))
        [
          Term.VRigid (0, [ Term.EProj (4096, 100) ]);
          Term.VRigid (0, [ Term.EProj (4096, 101); Term.EProj (0, 100) ]);
          Term.VRigid (0, [ Term.EProj (0, 101); Term.EProj (4096, 100) ]);
        ];
      (* A field index must fit the code of its position. *)
      assert_eq ~expected:(false, false)
        (solve
           (List.init 4096 (fun index -> variable (index + 3)))
           (variable 3));
      (* An irrelevant field is not inverted. *)
      let st = Term.create () in
      let constructor, _, _ = pair st ~irrelevant:true in
      let meta = Term.fresh_meta st in
      let family =
        Term.VFlex
          ( meta,
            [
              Term.EApp
                {
                  Term.operand_raw =
                    Term.VCon
                      ( constructor,
                        [
                          { Term.operand_raw = variable 2 };
                          { Term.operand_raw = variable 1 };
                        ] );
                };
            ] )
      in
      Unify.equate st 3 family (variable 1);
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should read a field determined by an earlier argument there" (fun () ->
      (* A match on [refl : fst x ≡ fst y] refines [y] to [(fst x , snd y)].
         In [?F x (fst x , snd y)], the field [fst x] is read through [x]
         and [snd y] through the pair. Over a repeated [x] it is not. *)
      let first = Term.VRigid (0, [ Term.EProj (0, 100) ])
      and second = Term.VRigid (1, [ Term.EProj (1, 101) ]) in
      let solve arguments value =
        let st = Term.create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let pair =
          Term.VCon
            ( constructor,
              [ { Term.operand_raw = second }; { Term.operand_raw = first } ] )
        in
        let meta = Term.fresh_meta st in
        let family =
          Term.VFlex
            ( meta,
              Term.EApp { Term.operand_raw = pair }
              :: List.map
                   (fun value -> Term.EApp { Term.operand_raw = value })
                   arguments )
        in
        Unify.equate st 2 family value;
        (Term.meta_solved st meta, Unify.convertible st 2 family value)
      in
      assert_eq ~expected:(true, true) (solve [ variable 0 ] second);
      assert_eq ~expected:(true, true) (solve [ variable 0 ] first);
      assert_eq ~expected:(false, false)
        (solve [ variable 0; variable 0 ] second));
  it "should keep a family over a data constructor postponed" (fun () ->
      (* [?F (suc x) = Nat] has other solutions that inspect the argument. *)
      let st = Term.create () in
      let _, chosen = selection st in
      let data =
        match chosen with
        | Term.VCon (id, []) -> (Term.constructor_info st id).Term.datatype
        | _ -> fail "expected the choice constructor"
      in
      let meta = Term.fresh_meta st in
      let family =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = chosen };
              Term.EApp { Term.operand_raw = variable 0 };
            ] )
      in
      Unify.equate st 1 family (Term.VDef (data, []));
      assert_eq ~expected:false (Unify.try_stuck_family st);
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:1 (List.length (Term.postponed st)));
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
        "a kept metavariable was not solved to a value");
  it "should recover a uniquely supplied generalizable parameter" (fun () ->
      let st = Term.create () in
      let parameter = Term.fresh_meta st in
      Term.keep_meta st parameter;
      let expected = Term.VFlex (parameter, []) in
      let literal = Term.VLit (Term.Nat 1) in
      let fresh = Term.fresh_meta st in
      let term =
        Term.VFlex
          ( fresh,
            [
              Term.EApp { Term.operand_raw = literal };
              Term.EApp { Term.operand_raw = expected };
            ] )
      in
      Unify.equate st 0 term expected;
      require
        (Term.meta_solved st fresh)
        "the family did not return its parameter";
      require
        (not (Term.meta_solved st parameter))
        "the parameter was specialized";
      let first_argument = Term.VLit (Term.Nat 4) in
      let applied =
        Term.VFlex
          ( fresh,
            [
              Term.EApp { Term.operand_raw = literal };
              Term.EApp { Term.operand_raw = first_argument };
            ] )
      in
      require
        (Unify.convertible st 0 applied first_argument)
        "the solution did not project the supplied argument";
      let duplicate = Term.fresh_meta st in
      let term =
        Term.VFlex
          ( duplicate,
            [
              Term.EApp { Term.operand_raw = expected };
              Term.EApp { Term.operand_raw = literal };
              Term.EApp { Term.operand_raw = expected };
            ] )
      in
      (* The parameter occurs under the other metavariable, so the
         equation waits instead of failing the occurs check. *)
      Unify.equate st 0 term expected;
      require (Term.postponed st <> []) "the ambiguous equation did not wait";
      require
        (not (Term.meta_solved st duplicate))
        "ambiguous projection was chosen");
  it "should recover fields of a frozen generalizable parameter in either order"
    (fun () ->
      let check reverse =
        let st = Term.create () in
        let record, constructor =
          record_fixture st ~name:"Box" ~parameters:0 set
            (fun id -> Term.Pi (Term.explicit "x", set, Term.Def id))
            [
              ( "value",
                false,
                fun id -> Term.Pi (Term.explicit "b", Term.Def id, set) );
            ]
        in
        let projection = (Term.datatype_info st record).Term.projections.(0) in
        let p = Term.fresh_meta st and family = Term.fresh_meta st in
        Term.keep_meta st p;
        Term.freeze_meta st p;
        let parameter = Term.VFlex (p, []) in
        let call arg =
          Term.VFlex
            ( family,
              [
                Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 2) };
                Term.EApp { Term.operand_raw = arg };
              ] )
        in
        let box =
          Term.VCon (constructor, [ { Term.operand_raw = call parameter } ])
        in
        let left, right =
          if reverse then (box, parameter) else (parameter, box)
        in
        assert_eq ~expected:Unify.Fits (Unify.probe_equate st 0 left right);
        assert_eq ~expected:0 (Term.solved_count st);
        Unify.equate st 0 left right;
        assert_eq ~expected:false (Term.meta_solved st p);
        assert_eq ~expected:true (Term.meta_solved st family);
        assert_eq ~expected:[] (Term.postponed st);
        assert_eq
          ~expected:(Term.VRigid (0, [ Term.EProj (0, projection) ]))
          (Eval.force st (call (variable 0)))
      in
      check true;
      check false);
  it "should preserve the order of nested fields and reject ambiguous slots"
    (fun () ->
      let st = Term.create () in
      let p = Term.fresh_meta st and family = Term.fresh_meta st in
      Term.keep_meta st p;
      let parameter = Term.VFlex (p, []) in
      let call x =
        Term.VFlex
          ( family,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = parameter };
            ] )
      in
      let literal = Term.VLit (Term.Nat 0) in
      let fields = [ Term.EProj (1, 20); Term.EProj (0, 10) ] in
      let target = Term.VFlex (p, fields) in
      let waits term rhs =
        assert_eq ~expected:Unify.Waits (Unify.probe_equate st 0 term rhs);
        assert_eq ~expected:0 (Term.solved_count st)
      in
      waits (call literal) target;
      Term.freeze_meta st p;
      waits (call parameter) target;
      waits (call literal)
        (Term.VFlex
           ( p,
             Term.EProj (1, 20)
             :: Term.EApp { Term.operand_raw = literal }
             :: fields ));
      Unify.equate st 0 (call literal) target;
      assert_eq
        ~expected:(Term.VRigid (0, fields))
        (Eval.force st
           (Term.VFlex
              ( family,
                [
                  Term.EApp { Term.operand_raw = literal };
                  Term.EApp { Term.operand_raw = variable 0 };
                ] ))));
  it "should bound field selection before installing a solution" (fun () ->
      let check st limit =
        let p = Term.fresh_meta st and family = Term.fresh_meta st in
        Term.keep_meta st p;
        Term.freeze_meta st p;
        let spine =
          [
            Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 2) };
            Term.EApp { Term.operand_raw = Term.VFlex (p, []) };
          ]
        in
        let fields = List.init 32 (fun _ -> Term.EProj (0, 10)) in
        raises ~expected:"projection budget"
          ~matches:(function
            | Term.Resource_exhausted actual -> actual = limit | _ -> false)
          (fun () ->
            ignore (Unify.assign st 0 family spine (Term.VFlex (p, fields))));
        assert_eq ~expected:0 (Term.solved_count st)
      in
      check (Term.create ~max_steps:12 ()) Term.Steps;
      check (Term.create ~max_depth:8 ()) Term.Depth);
  it "should postpone projection of a kept parameter outside its allowed scope"
    (fun () ->
      let check ~older ~kept_result ~supplied =
        let st = Term.create ~max_steps:1024 () in
        let first = Term.fresh_meta st and second = Term.fresh_meta st in
        let parameter, family =
          if older then (first, second) else (second, first)
        in
        Term.keep_meta st parameter;
        Term.freeze_meta st parameter;
        if kept_result then Term.keep_meta st family;
        let parameter = Term.VFlex (parameter, []) in
        let literal = Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 1) } in
        let arguments =
          if supplied then
            [ literal; Term.EApp { Term.operand_raw = parameter } ]
          else [ literal ]
        in
        let call = Term.VFlex (family, arguments) in
        let expected =
          if older && (not kept_result) && supplied then Unify.Fits
          else Unify.Waits
        in
        assert_eq ~expected (Unify.probe_equate st 0 call parameter)
      in
      check ~older:true ~kept_result:false ~supplied:true;
      check ~older:false ~kept_result:false ~supplied:true;
      check ~older:true ~kept_result:true ~supplied:true;
      check ~older:true ~kept_result:false ~supplied:false);
  it "should ensure that a frozen metavariable is not solved" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let other = Term.fresh_meta st in
      Term.freeze_meta st meta;
      let x = variable 0 in
      Unify.equate st 1
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]))
        x;
      require
        (not (Term.meta_solved st meta))
        "a frozen metavariable was solved";
      require (Term.postponed st <> []) "the equation was dropped";
      (* It is equal to itself, and another metavariable may be solved to it. *)
      Unify.equate st 1
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]))
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]));
      Unify.equate st 1
        (Term.VFlex (other, [ Term.EApp { Term.operand_raw = x } ]))
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]));
      require
        (Term.meta_solved st other)
        "nothing may be solved to a frozen one";
      require
        (not (Term.meta_solved st meta))
        "a frozen metavariable was solved";
      (* As an argument it is as good as a variable:
     ?n (?frozen x) x =?= ?frozen x is solved by the first projection. *)
      let st = Term.create () in
      let frozen = Term.fresh_meta st in
      let solvable = Term.fresh_meta st in
      Term.freeze_meta st frozen;
      let fixed = Term.VFlex (frozen, [ Term.EApp { Term.operand_raw = x } ]) in
      Unify.equate st 1
        (Term.VFlex
           ( solvable,
             [
               Term.EApp { Term.operand_raw = x };
               Term.EApp { Term.operand_raw = fixed };
             ] ))
        fixed;
      require (Term.meta_solved st solvable) "a frozen argument was no pattern";
      require
        (Eval.quote st 0 (eval st [] (Term.Meta solvable))
        = Term.Lam (Term.explicit "x", Term.Lam (Term.explicit "x", Term.Var 1))
        )
        "the wrong solution was recorded");
  it "should solve an argument equation once its common head is frozen"
    (fun () ->
      let st = Term.create () in
      let family = Term.fresh_meta st and index = Term.fresh_meta st in
      let variable = variable 0 in
      let hole =
        Term.VFlex (index, [ Term.EApp { Term.operand_raw = variable } ])
      in
      let apply argument =
        Term.VFlex (family, [ Term.EApp { Term.operand_raw = argument } ])
      in
      Unify.equate st 1 (apply hole) (apply variable);
      assert_eq ~expected:false (Term.meta_solved st index);
      Term.freeze_meta st family;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:true (Unify.convertible st 1 hole variable);
      assert_eq ~expected:false (Term.meta_solved st family));
  it
    "should keep applied definitions shared across full solutions and \
     evaluation" (fun () ->
      let run eval_mode =
        let st = Term.create ~eval_mode () in
        let head =
          Term.add_global st ~name:"R" ~type_:set ~type_value:set_value
            Term.Axiom
        in
        st.Term.faces <- { st.faces with Term.path = head };
        let rec tower n v =
          if n = 0 then v
          else
            tower (n - 1)
              (Term.VDef
                 ( head,
                   [
                     Term.EApp { Term.operand_raw = v };
                     Term.EApp { Term.operand_raw = v };
                   ] ))
        in
        let rhs = tower 18 (variable 0) in
        let meta = Term.fresh_meta st in
        let before = Gc.allocated_bytes () in
        Unify.equate st 1
          (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 0 } ]))
          rhs;
        let value =
          Eval.apply st (Option.get st.metas.(meta).Term.solution) (variable 2)
        in
        require
          (Gc.allocated_bytes () -. before < 12_000_000.)
          "expanded a shared application";
        let rec check n = function
          | Term.VDef (id, [ Term.EApp x; Term.EApp y ]) when id = head && n > 0
            ->
              let x = Eval.force_operand st x in
              let y = Eval.force_operand st y in
              if n = 18 then
                require (x == y) "evaluated the shared argument twice";
              check (n - 1) x
          | v ->
              equal_int ~expected:0 n;
              assert_eq ~expected:(variable 2) v
        in
        check 18 value;
        equal_int ~expected:0 st.depth
      in
      List.iter run
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should leave invalid neutral solutions to the ordinary occurrence checks"
    (fun () ->
      let st = Term.create () in
      let head =
        Term.add_global st ~name:"R" ~type_:set ~type_value:set_value Term.Axiom
      in
      st.Term.faces <- { st.faces with Term.path = head };
      let meta = Term.fresh_meta st
      and spine = [ Term.EApp { Term.operand_raw = variable 0 } ] in
      let test arg =
        Unify.probe_equate st 1
          (Term.VFlex (meta, spine))
          (Term.VDef (head, [ Term.EApp { Term.operand_raw = arg } ]))
      in
      assert_eq ~expected:Unify.Different (test (Term.VFlex (meta, spine)));
      assert_eq ~expected:Unify.Waits (test (variable 1));
      assert_eq ~expected:Unify.Waits (test (variable (-1)));
      assert_eq ~expected:Unify.Fits (test (variable 0));
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:[] st.postponed;
      equal_int ~expected:0 st.depth);
  it "should share large constructor solutions only under the same binders"
    (fun () ->
      let check level eval_mode ~capture ~rewrite =
        let st = Term.create ~eval_mode () in
        let constructor, first, _ = pair st ~irrelevant:false in
        st.Term.faces <- { st.faces with Term.path = constructor };
        (if rewrite then
           let rule =
             Term.add_rewrite_rule st
               {
                 Term.proof = Term.erased;
                 Term.head = first;
                 Term.uninvertible = true;
                 Term.patterns = [ Term.Rewrite_variable 0 ];
                 Term.arity = 1;
                 Term.variables = 1;
                 Term.rhs = Term.Var 0;
               }
           in
           Term.activate_rewrite_rules st [ rule ]);
        let rec graph n =
          if n = 0 then variable 0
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
        let shared = graph 14 in
        let under =
          Term.VLam
            ( Term.explicit "i",
              {
                Term.env = [ { Term.operand_raw = shared } ];
                Term.body = Term.Var 1;
              } )
        in
        let rhs =
          Term.VCon
            ( constructor,
              [
                { Term.operand_raw = under };
                {
                  Term.operand_raw =
                    Term.VCon
                      ( constructor,
                        [
                          { Term.operand_raw = shared };
                          { Term.operand_raw = shared };
                        ] );
                };
              ] )
        in
        let expected = Rename.rename_full st (-1) 1 rhs in
        let meta = Term.fresh_meta st in
        let solve () =
          Unify.equate st level
            (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 0 } ]))
            rhs
        in
        if capture then
          Eval.with_operand_capture st ~quotation:Term.erased ~return:None solve
        else solve ();
        match st.metas.(meta).Term.solution with
        | Some
            (Term.VLam
              ( _,
                {
                  Term.body =
                    Term.App
                      ( Term.App (_, Term.App (Term.App (_, first), second)),
                        Term.Lam (_, inner) ) as body;
                  _;
                } )) ->
            assert_eq ~expected body;
            assert_eq ~expected:(not (capture || rewrite)) (first == second);
            require (first != inner) "reused a term under a different binder"
        | _ -> fail "expected a solution over one variable"
      in
      (* The same one-parameter solution comes from an identity inverse
         at level one and a sparse inverse under an extra variable. *)
      List.iter
        (fun level ->
          List.iter
            (fun mode -> check level mode ~capture:false ~rewrite:false)
            [ Term.Reference; Term.Projection; Term.Cached; Term.Native ];
          check level Term.Native ~capture:true ~rewrite:false;
          check level Term.Native ~capture:false ~rewrite:true)
        [ 1; 2 ]);
  it
    "should preserve occurrence, projection and scope checks in constructor \
     solutions" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let constructor, first, _ = pair st ~irrelevant:false in
        st.Term.faces <- { st.faces with Term.path = constructor };
        let meta = Term.fresh_meta st in
        let spine = [ Term.EApp { Term.operand_raw = variable 0 } ] in
        let try_field field =
          Unify.probe_equate st 1
            (Term.VFlex (meta, spine))
            (Term.VCon
               ( constructor,
                 [
                   { Term.operand_raw = field };
                   { Term.operand_raw = variable 0 };
                 ] ))
        in
        assert_eq ~expected:Unify.Different
          (try_field (Term.VFlex (meta, spine)));
        assert_eq ~expected:Unify.Waits
          (try_field (Term.VFlex (meta, Term.EProj (0, first) :: spine)));
        assert_eq ~expected:Unify.Waits (try_field (variable 1));
        assert_eq ~expected:Unify.Waits (try_field (variable (-1)));
        assert_eq ~expected:Unify.Fits (try_field (variable 0));
        equal_int ~expected:0 st.depth;
        assert_eq ~expected:[] st.postponed;
        assert_eq ~expected:false (Term.meta_solved st meta)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it
    "should discard an unrepresentable transport level without losing the \
     constructor solution" (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let constructor, _, _ = pair st ~irrelevant:false in
      st.Term.faces <- { st.faces with Term.path = constructor };
      let meta = Term.fresh_meta st in
      let b =
        {
          (Term.explicit "x") with
          Term.transport_levels =
            Term.Open_levels (Term.Meta meta, Term.Def Term.level_zero);
        }
      in
      let family =
        Term.VPi (b, set_value, { Term.env = []; Term.body = set })
      in
      Unify.equate st 0
        (Term.VFlex (meta, []))
        (Term.VCon
           ( constructor,
             [ { Term.operand_raw = family }; { Term.operand_raw = set_value } ]
           ));
      match Eval.force st (Term.VFlex (meta, [])) with
      | Term.VCon (_, { Term.operand_raw = Term.VPi (binder, _, _) } :: _) ->
          assert_eq ~expected:Term.Unknown_levels binder.Term.transport_levels
      | _ -> fail "missing function field");
  it "should propagate depth exhaustion during a constructor assignment"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native ~max_depth:32 () in
      let constructor, _, _ = pair st ~irrelevant:false in
      st.Term.faces <- { st.faces with Term.path = constructor };
      let meta = Term.fresh_meta st in
      let rec nest n =
        if n = 0 then set_value
        else
          Term.VCon
            ( constructor,
              [
                { Term.operand_raw = nest (n - 1) };
                { Term.operand_raw = set_value };
              ] )
      in
      let rhs = nest (st.max_depth + 1) in
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> Unify.equate st 0 (Term.VFlex (meta, [])) rhs);
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should leave a constructor assignment uninstalled on fuel exhaustion"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let constructor, _, _ = pair st ~irrelevant:false in
      st.Term.faces <- { st.faces with Term.path = constructor };
      let meta = Term.fresh_meta st in
      let b = Term.explicit "x" in
      let id =
        Term.add_global st ~name:"identity"
          ~type_:(Term.Pi (b, set, set))
          ~type_value:(eval st [] (Term.Pi (b, set, set)))
          (Term.Function
             {
               Term.tree = Some (Term.Bind (Term.Body (Term.Var 0)));
               Term.constant = None;
               Term.builtin = None;
             })
      in
      let body = Term.App (Term.Def id, Term.Var 0) in
      let rhs =
        Term.VCon
          ( constructor,
            [
              { Term.operand_raw = Term.VLam (b, { Term.env = []; Term.body }) };
              { Term.operand_raw = set_value };
            ] )
      in
      st.fuel <- 1;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> Unify.equate st 0 (Term.VFlex (meta, [])) rhs);
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should ensure that solutions stay in scope and acyclic" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      (* ?m =?= x: the variable is not an argument of ?m, so it would escape. *)
      Unify.equate st 1 (Term.VFlex (meta, [])) (variable 0);
      require (not (Term.meta_solved st meta)) "a variable escaped its scope";
      equal_int ~expected:1 (List.length (Term.postponed st));
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let x = variable 0 in
      (* ?m x =?= ?m x → Set mentions ?m itself. *)
      mismatch (fun () ->
          Unify.equate st 1
            (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]))
            (Term.VPi
               ( Term.explicit "_",
                 Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]),
                 { Term.env = []; Term.body = set } ))));
  it "should ensure that undecided equations are postponed, not guessed"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      (* ?m Set =?= Set: both λ _. Set and λ x. x are solutions. *)
      Unify.equate st 0
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = set_value } ]))
        set_value;
      require
        (not (Term.meta_solved st meta))
        "a non-pattern equation was guessed";
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 0
        (Term.VFlex (meta, []))
        (eval st [] (Term.Lam (Term.explicit "x", Term.Var 0)));
      require (Unify.retry st = None) "the postponed equation failed";
      equal_int ~expected:0 (List.length (Term.postponed st));
      (* A postponed equation that turns out false is reported by retry. *)
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Unify.equate st 0
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = set_value } ]))
        set_value;
      Unify.equate st 0
        (Term.VFlex (meta, []))
        (eval st [] (Term.Lam (Term.explicit "x", Term.Def Term.level_type)));
      require (Unify.retry st <> None) "a false postponed equation was accepted");
  let expensive_retry () =
    let rec tree n =
      if n = 0 then variable 0
      else
        let child = tree (n - 1) in
        Term.VRigid
          ( 0,
            [
              Term.EApp { Term.operand_raw = child };
              Term.EApp { Term.operand_raw = child };
            ] )
    in
    {
      Term.left = tree 13;
      right = tree 13;
      level = 1;
      origin = 17;
      inversion = 0;
      arguments = 0;
      guarded = false;
    }
  in
  let retry_steps st equations =
    st.Term.postponed <- List.rev equations;
    let before = st.fuel in
    assert_eq ~expected:None (Unify.retry st);
    before - st.fuel
  in
  it "should reuse only completed retries with identical operands and context"
    (fun () ->
      let st = Term.create () in
      let eq = expensive_retry () in
      let one = retry_steps st [ eq ] in
      require (one > 4096) "expected an expensive comparison";
      let cheap = { eq with left = set_value; right = set_value } in
      equal_int ~expected:(one + 1) (retry_steps st [ eq; cheap; eq ]);
      List.iter
        (fun other ->
          equal_int ~expected:(2 * one) (retry_steps st [ eq; other ]))
        [
          { eq with level = 2 };
          { eq with origin = 18 };
          { eq with inversion = 1 };
          { eq with arguments = 1 };
          { eq with guarded = true };
          { eq with left = (expensive_retry ()).left };
          { eq with right = (expensive_retry ()).right };
        ];
      let fill n =
        (eq :: List.init n (fun i -> { eq with origin = i })) @ [ eq ]
      in
      equal_int ~expected:((8 * one) + 1) (retry_steps st (fill 7));
      equal_int ~expected:(10 * one) (retry_steps st (fill 8));
      Eval.with_operand_capture st ~quotation:Term.erased ~return:None
        (fun () -> equal_int ~expected:(2 * one) (retry_steps st [ eq; eq ]));
      let mismatch = { eq with right = variable 1; level = 2 } in
      st.postponed <- [ eq; mismatch; eq ];
      require (Option.get (Unify.retry st) == mismatch) "lost the failure");
  it "should forget completed retries on solving, postponement and rollback"
    (fun () ->
      let st = Term.create () in
      let eq = expensive_retry () in
      let one = retry_steps st [ eq ] in
      let m = Term.fresh_meta st in
      let solve = { eq with left = Term.VFlex (m, []); right = set_value } in
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () ->
             require
               (retry_steps st [ eq; solve; eq ] >= 2 * one)
               "reused across a solve";
             assert_eq ~expected:true (Term.meta_solved st m)));
      assert_eq ~expected:false (Term.meta_solved st m);
      equal_int ~expected:one (retry_steps st [ eq ]);
      let wait =
        {
          solve with
          left = Term.VFlex (m, [ Term.EApp { Term.operand_raw = set_value } ]);
        }
      in
      require
        (retry_steps st [ eq; wait; eq; wait ] >= 2 * one)
        "reused across a changed queue";
      equal_int ~expected:2 (List.length st.postponed);
      st.postponed <- [ eq; eq ];
      st.fuel <- one;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () ->
          ignore
            (Unify.trial ~commit:false st (fun () -> ignore (Unify.retry st))));
      equal_int ~expected:2 (List.length st.postponed);
      st.fuel <- one + 1;
      assert_eq ~expected:None (Unify.retry st);
      equal_int ~expected:0 st.fuel;
      assert_eq ~expected:[] st.postponed);
  it "should retry earlier equations after a later one solves their blocker"
    (fun () ->
      let st = Term.create () in
      let select, chosen = selection ~result_type:(fun id -> Term.Def id) st in
      let x = variable 0 in
      let driver = Term.VFlex (Term.fresh_meta st, []) in
      let family = Term.fresh_meta st and result = Term.fresh_meta st in
      let applied meta argument =
        Term.VFlex (meta, [ Term.EApp { Term.operand_raw = argument } ])
      in
      let first = applied result (select (applied family x) x) in
      Unify.equate st 1 first x;
      Unify.equate st 1 (applied family (select driver x)) chosen;
      equal_int ~expected:2 (List.length (Term.postponed st));
      Unify.equate st 1 driver chosen;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:true
        (Unify.convertible st 1 (applied family x) chosen);
      assert_eq ~expected:true (Unify.convertible st 1 (applied result x) x));
  it "should return the original equation when a postponed call mismatches"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let left =
        Term.VFlex (meta, [ Term.EApp { Term.operand_raw = set_value } ])
      in
      Term.set_origin st 17;
      Unify.equate st 0 left set_value;
      Term.set_origin st 29;
      Unify.equate st 0
        (Term.VFlex (meta, []))
        (eval st [] (Term.Lam (Term.explicit "x", Term.Def Term.level_type)));
      assert_eq
        ~expected:
          (Some
             {
               Term.level = 0;
               Term.left;
               Term.right = set_value;
               Term.origin = 17;
               Term.inversion = 0;
               Term.arguments = 0;
               Term.guarded = false;
             })
        (Unify.retry st);
      equal_int ~expected:29 (Term.origin st));
  it "should compare a blocked call when its reduction returns a rigid argument"
    (fun () ->
      let st = Term.create () in
      let select, _ = selection st in
      let choice = variable 0 in
      let result =
        Term.VRigid (1, [ Term.EApp { Term.operand_raw = choice } ])
      in
      let hole =
        Term.VFlex
          (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = choice } ])
      in
      let blocked = select hole result and stuck = select choice result in
      require
        (Unify.try_equate st 2 blocked stuck)
        "the spines were not compared";
      require
        (Unify.convertible st 2 hole choice)
        "the wrong choice was inferred");
  it
    "should wait for both blocked literal matches before comparing their \
     results" (fun () ->
      let st = Term.create ~max_steps:1024 () in
      let nat, _, _ = naturals st in
      let choose =
        literal_cases st nat
          [: (Term.Nat 0, Term.Body (Term.Var 0)) :]
          (Term.Body (Term.Lit (Term.Nat 9)))
      in
      let left = Term.VFlex (Term.fresh_meta st, [])
      and right = Term.VFlex (Term.fresh_meta st, []) in
      Unify.equate st 0
        (choose left (Term.VLit (Term.Nat 1)))
        (choose right (Term.VLit (Term.Nat 2)));
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 0 left (Term.VLit (Term.Nat 1));
      assert_eq ~expected:None (Unify.retry st);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 0 right (Term.VLit (Term.Nat 1));
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should postpone when reduction can return the same blocked call"
    (fun () ->
      let st = Term.create () in
      let select, chosen = selection st in
      let choice = variable 0 and result = variable 1 in
      let meta = Term.fresh_meta st in
      let hole = Term.VFlex (meta, []) in
      let stuck = select choice result in
      Unify.equate st 2 (select hole stuck) stuck;
      require
        (not (Term.meta_solved st meta))
        "a choice was committed prematurely";
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 2 hole chosen;
      require (Unify.retry st = None) "a valid reducing choice was rejected";
      require (Term.postponed st = []) "the equation did not resume");
  it
    "should infer a blocked argument when both calls pass the same fixed result"
    (fun () ->
      let check reverse =
        let st = Term.create () in
        let datatype, _, _ = naturals st in
        let select, chosen =
          selection ~result_type:(fun _ -> Term.Def datatype) st
        in
        let other, _ = selection ~result_type:(fun _ -> Term.Def datatype) st in
        let choice = variable 0 and input = variable 1 in
        let hole =
          Term.VFlex
            (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = choice } ])
        in
        let flexible = select hole (other input (Term.VLit (Term.Nat 0))) in
        let rigid = select choice (other input (Term.VLit (Term.Nat 0))) in
        if reverse then Unify.equate st 2 rigid flexible
        else Unify.equate st 2 flexible rigid;
        assert_eq ~expected:[] (Term.postponed st);
        assert_eq ~expected:true (Unify.convertible st 2 hole choice);
        assert_eq ~expected:false (Unify.convertible st 2 hole chosen)
      in
      check false;
      check true);
  it
    "should keep a reducing solution available when the forwarded argument is \
     free" (fun () ->
      let st = Term.create () in
      let datatype, _, _ = naturals st in
      let select, chosen =
        selection ~result_type:(fun _ -> Term.Def datatype) st
      in
      let other, _ = selection ~result_type:(fun _ -> Term.Def datatype) st in
      let choice = variable 0 and input = variable 1 in
      let prefix = Term.fresh_meta st and suffix = Term.fresh_meta st in
      let goal = select choice (other input (Term.VLit (Term.Nat 0))) in
      let prefix_hole = Term.VFlex (prefix, []) in
      let suffix_hole =
        Term.VFlex
          ( suffix,
            [
              Term.EApp { Term.operand_raw = input };
              Term.EApp { Term.operand_raw = choice };
            ] )
      in
      Unify.equate st 2 (select prefix_hole suffix_hole) goal;
      assert_eq ~expected:false (Term.meta_solved st prefix);
      assert_eq ~expected:false (Term.meta_solved st suffix);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 2 prefix_hole chosen;
      Unify.equate st 2 suffix_hole goal;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should infer a blocked argument when reduction returns a constructor"
    (fun () ->
      let check reversed =
        let st = Term.create () in
        let select, chosen =
          selection ~result_type:(fun id -> Term.Def id) st
        in
        let choice = variable 0 in
        let hole =
          Term.VFlex
            (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = choice } ])
        in
        let blocked = select hole chosen and stuck = select choice chosen in
        if reversed then Unify.equate st 1 stuck blocked
        else Unify.equate st 1 blocked stuck;
        require (Unify.convertible st 1 hole choice) "expected the rigid choice";
        require (Term.postponed st = []) "the equation remained postponed"
      in
      check false;
      check true);
  it "should compare a function awaiting an argument with a variable by eta"
    (fun () ->
      let st = Term.create () in
      let select, chosen = selection st in
      let id =
        match select (variable 0) set_value with
        | Term.VBlocked (id, _, _) -> id
        | _ -> fail "expected a stuck call"
      in
      (* [select chosen] is the identity, which no variable [g] equals:
         [select chosen x = x] differs from [g x]. *)
      let partial =
        Term.VDef (id, [ Term.EApp { Term.operand_raw = chosen } ])
      in
      mismatch (fun () -> Unify.equate st 1 partial (variable 0));
      mismatch (fun () -> Unify.equate st 1 (variable 0) partial));
  it "should keep a reducing choice possible for an eta record result"
    (fun () ->
      let st = Term.create () in
      let constructor, _, _ = pair st ~irrelevant:true in
      let data = (Term.constructor_info st constructor).Term.datatype in
      (Term.datatype_info st data).Term.irrelevant <- [| true; true |];
      let select, chosen = selection ~result_type:(fun _ -> Term.Def data) st in
      let choice = variable 0 and meta = Term.fresh_meta st in
      let result =
        Term.VCon
          ( constructor,
            [
              { Term.operand_raw = set_value }; { Term.operand_raw = set_value };
            ] )
      in
      let hole = Term.VFlex (meta, []) in
      Unify.equate st 1 (select hole result) (select choice result);
      require (not (Term.meta_solved st meta)) "the choice was guessed";
      Unify.equate st 1 hole chosen;
      require (Unify.retry st = None) "the eta-equal reduction was rejected";
      require (Term.postponed st = []) "the equality did not resume");
  it
    "should infer blocked arguments when all literal clauses return known heads"
    (fun () ->
      let st = Term.create ~max_steps:2048 () in
      let datatype, _, _ = naturals st in
      let fixed n =
        Term.Bound (Term.Lit (Term.Nat n), Term.Body (Term.Var 0))
      in
      let call =
        literal_cases st datatype
          [:
            (Term.Nat 0, fixed 10);
            (Term.Nat 7, fixed 20);
            (Term.Nat 11, fixed 30);
          :]
          (fixed 40)
      in
      let argument = Term.VLit (Term.Nat 2) in
      List.iter
        (fun (choice, expected) ->
          assert_eq ~expected:(Term.VLit (Term.Nat expected))
            (call (Term.VLit (Term.Nat choice)) argument))
        [ (0, 10); (1, 40); (7, 20); (10, 40); (11, 30); (12, 40) ];
      let x = variable 0 in
      let hole =
        Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = x } ])
      in
      assert_eq ~expected:true
        (Unify.try_equate st 1 (call hole argument) (call x argument));
      assert_eq ~expected:x (Eval.force st hole);
      assert_eq ~expected:[] (Term.postponed st));
  it "should postpone literal clauses that can return the same blocked call"
    (fun () ->
      let check ~case_returns_argument =
        let st = Term.create ~max_steps:2048 () in
        let datatype, _, _ = naturals st in
        let constant = Term.Body (Term.Lit (Term.Nat 5))
        and argument = Term.Body (Term.Var 0) in
        let zero_case, fallback, choice =
          if case_returns_argument then (argument, constant, 0)
          else (constant, argument, 1)
        in
        let call =
          literal_cases st datatype [: (Term.Nat 0, zero_case) :] fallback
        in
        let meta = Term.fresh_meta st in
        let hole = Term.VFlex (meta, []) in
        let stuck = call (variable 0) (Term.VLit (Term.Nat 3)) in
        Unify.equate st 1 (call hole stuck) stuck;
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:1 (List.length (Term.postponed st));
        Unify.equate st 1 hole (Term.VLit (Term.Nat choice));
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected:[] (Term.postponed st)
      in
      check ~case_returns_argument:true;
      check ~case_returns_argument:false);
  it "should cancel literal prefixes without dropping the open addends"
    (fun () ->
      let st = Term.create ~max_depth:32 ~max_steps:1024 () in
      let datatype, _, suc = naturals st in
      let add =
        addition st ~name:"_+_" ~builtin:(Some Term.Nat_plus) datatype suc
      in
      let sum n x = add (Term.VLit n) (variable x) in
      let equal = Unify.convertible st 2 in
      let successor x = Eval.apply st (Term.VCon (suc, [])) x in
      List.iter
        (fun n ->
          let previous = Term.natural_pred n in
          assert_eq ~expected:true (equal (sum n 0) (sum n 0));
          assert_eq ~expected:true
            (equal (sum n 0) (successor (sum previous 0)));
          assert_eq ~expected:false (equal (sum n 0) (sum previous 0));
          assert_eq ~expected:false (equal (sum n 0) (sum n 1));
          assert_eq ~expected:false (equal (sum n 0) (Term.VLit n));
          assert_eq ~expected:false (equal (Term.VLit n) (sum n 0));
          let type_ = Term.VDef (datatype, []) in
          mismatch (fun () ->
              Unify.equate_argument st ~variable_type:no_variable_type 2 type_
                (sum n 0) (sum n 1)))
        [
          Term.Nat 1_000_000_000;
          Term.natural_result
            (Term.Wide.of_digits ~radix:16 (String.make 32 'f'));
        ];
      assert_eq ~expected:[] (Term.postponed st));
  it "should infer a natural addend from successors of the same neutral"
    (fun () ->
      let st = Term.create ~max_steps:2048 () in
      let datatype, _, suc = naturals st in
      let add =
        addition st ~name:"_+_" ~builtin:(Some Term.Nat_plus) datatype suc
      in
      let successor n = Eval.apply st (Term.VCon (suc, [])) n in
      let right = variable 0 in
      let goal () = Term.VFlex (Term.fresh_meta st, []) in
      let input = goal () in
      let expected = Term.VLit (Term.Nat 2) in
      let known = successor (successor right) in
      let blocked = add input right in
      assert_eq ~expected:false (Unify.convertible st 1 blocked known);
      Unify.equate st 1 blocked known;
      assert_eq ~expected (Eval.force st input);
      let input = goal () in
      Unify.equate st 1 known (add input right);
      assert_eq ~expected (Eval.force st input);
      assert_eq ~expected:[] (Term.postponed st));
  it "should keep a neutral tail when recovering an addend from a blocked sum"
    (fun () ->
      let st = Term.create ~max_steps:2048 () in
      let datatype, _, suc = naturals st in
      let add =
        addition st ~name:"_+_" ~builtin:(Some Term.Nat_plus) datatype suc
      in
      let select, _ = selection ~result_type:(fun _ -> Term.Def datatype) st in
      let tail = variable 1 in
      let right = select (variable 0) tail in
      let input =
        Term.VFlex
          (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = tail } ])
      in
      let successor n = Eval.apply st (Term.VCon (suc, [])) n in
      let expected = successor (successor tail) in
      Unify.equate st 2 (add input right)
        (successor (successor (add tail right)));
      assert_eq ~expected (Eval.force st input);
      assert_eq ~expected:[] (Term.postponed st));
  it "should compare blocked sums when the second addend has a distinct head"
    (fun () ->
      let st = Term.create ~max_steps:2048 () in
      let datatype, _, suc = naturals st in
      let add =
        addition st ~name:"_+_" ~builtin:(Some Term.Nat_plus) datatype suc
      in
      let select, _ = selection ~result_type:(fun _ -> Term.Def datatype) st in
      let x = variable 1 in
      let right = select (variable 0) x in
      let input =
        Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = x } ])
      in
      assert_eq ~expected:true
        (Unify.try_equate st 2 (add input right) (add x right));
      assert_eq ~expected:x (Eval.force st input);
      let meta = Term.fresh_meta st in
      let input = Term.VFlex (meta, []) and right = add x x in
      Unify.equate st 2 (add input right) right;
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 2 input (Term.VLit (Term.Nat 0));
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should invert addition only through a head its clauses can return"
    (fun () ->
      (* Upstream [useInjectivity]: [_+_] returns its second argument or a
         successor. [?g + r = suc l] needs [?n + r = l] after [?g := suc ?n],
         which no clause can give for distinct [l] and [r]. *)
      let st = Term.create ~max_steps:2048 () in
      let datatype, _, suc = naturals st in
      let add =
        addition st ~name:"_+_" ~builtin:(Some Term.Nat_plus) datatype suc
      in
      let other = addition st ~name:"plus" ~builtin:None datatype suc in
      let successor n = Eval.apply st (Term.VCon (suc, [])) n in
      let left = variable 0 and right = variable 1 in
      let goal () = Term.VFlex (Term.fresh_meta st, []) in
      let probe expected left right =
        assert_eq ~expected (Unify.probe_equate st 2 left right)
      in
      let waits = probe Unify.Waits and differs = probe Unify.Different in
      differs (add (goal ()) right) (successor left);
      differs (add (goal ()) right) (successor (add left left));
      differs (add (goal ()) right) (successor (other left right));
      probe Unify.Fits (other (goal ()) right) (successor right);
      (* An addend blocked on a metavariable has no head yet. *)
      let flexible_right = goal () in
      waits (add (goal ()) flexible_right) (successor flexible_right);
      let select, _ = selection ~result_type:(fun _ -> Term.Def datatype) st in
      let blocked_right = select (goal ()) right in
      waits (add (goal ()) blocked_right) (successor blocked_right);
      differs (add (select (goal ()) left) right) (successor right));
  (* Upstream [checkInjectivity] and [useInjectivity] on case trees: a
     function over naturals into an enumeration [a | b | c]. *)
  let enumeration st =
    let add name type_ definition =
      Term.add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
    in
    let info =
      {
        Term.parameters = 0;
        Term.indices = 0;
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
    let data = add "Three" set (Term.Datatype info) in
    let constructor ordinal name =
      add name (Term.Def data)
        (Term.Constructor
           {
             Term.datatype = data;
             Term.ordinal;
             Term.parameters = 0;
             Term.fields = 0;
             Term.index_fields = None;
           })
    in
    info.Term.constructors <-
      [| constructor 0 "a"; constructor 1 "b"; constructor 2 "c" |];
    (data, info.constructors)
  in
  let function_of st name type_ tree =
    Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
      (Term.Function
         { Term.tree = Some tree; Term.constant = None; Term.builtin = None })
  in
  it
    "should defer an expensive prefix when a later split still needs a solution"
    (fun () ->
      let check eval_mode reverse =
        let st = Term.create ~eval_mode () in
        let select, chosen =
          selection ~result_type:(fun data -> Term.Def data) st
        in
        let data =
          match chosen with
          | Term.VCon (id, _) -> (Term.constructor_info st id).Term.datatype
          | _ -> fail "missing choice constructor"
        in
        (* [pick A chosen x = x]. Inversion cannot pick a clause when
           the result could be another application of [pick]. *)
        let arrow a b = Term.Pi (Term.explicit "_", a, b) in
        let split =
          Term.Split
            {
              slot = 1;
              data;
              branches = [: Some (0, Term.Body (Term.Var 0)) :];
              index_refinements = None;
            }
        in
        let pick =
          function_of st "pick"
            (arrow set (arrow (Term.Def data) (arrow set set)))
            (Term.Bind (Term.Bind (Term.Bind split)))
        in
        let call x y =
          let args =
            List.init 128 (fun i ->
                Term.EApp { Term.operand_raw = Term.VLit (Term.Nat i) })
          in
          Eval.apply_global st pick [ Term.VRigid (0, args); x; y ]
        in
        let alias = Term.fresh_meta st and m = Term.fresh_meta st in
        let stuck = call (select (variable 1) chosen) (variable 2) in
        let blocked = call (Term.VFlex (alias, [])) stuck in
        Unify.set_solution st alias (Term.VFlex (m, []));
        let left, right =
          if reverse then (stuck, blocked) else (blocked, stuck)
        in
        Term.set_origin st 17;
        let before = st.Term.fuel in
        Unify.equate st 3 left right;
        require (before - st.fuel < 64) "read the prefix before postponing";
        require
          (match st.scope.flexible_scrutinee with
          | Null -> true
          | This _ -> false)
          "retained a split after postponement";
        assert_eq ~expected:false (Term.meta_solved st m);
        equal_int ~expected:1 (List.length st.postponed);
        let q = List.hd st.postponed in
        require (q.left == left && q.right == right) "lost a postponed operand";
        equal_int ~expected:17 q.origin;
        assert_eq ~expected:Unify.Fits
          (Unify.trial ~commit:false st (fun () ->
               Unify.set_solution st m chosen;
               Unify.wake st));
        assert_eq ~expected:false (Term.meta_solved st m);
        assert_eq ~expected:None (Unify.retry st);
        equal_int ~expected:1 (List.length st.postponed);
        Unify.set_solution st m chosen;
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected:[] st.postponed
      in
      List.iter
        (fun mode ->
          check mode false;
          check mode true)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should bound the read probe and discard its split observation" (fun () ->
      let st = Term.create () in
      let select, chosen = selection st in
      let alias = Term.fresh_meta st and m = Term.fresh_meta st in
      let hole = Term.VFlex (m, []) in
      let apply x =
        Term.VFlex (alias, [ Term.EApp { Term.operand_raw = x } ])
      in
      let input = apply hole in
      Unify.set_solution st alias
        (eval st [] (Term.Lam (Term.explicit "x", Term.Var 0)));
      let probe x n =
        let args y =
          List.init n (fun _ -> Term.EApp { Term.operand_raw = chosen })
          @ [ Term.EApp { Term.operand_raw = y } ]
        in
        Unify.blocked_read st (args x) (args (variable 0))
      in
      let check () =
        assert_eq ~expected:false (probe input 0);
        ignore (select input set_value);
        assert_eq ~expected:true (probe input 7);
        assert_eq ~expected:false (probe input 8);
        assert_eq ~expected:false (probe (apply (variable 0)) 0);
        assert_eq ~expected:true (probe hole 0);
        assert_eq ~expected:false
          (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
             (fun () -> probe input 0));
        assert_eq ~expected:Unify.Fits
          (Unify.trial ~commit:false st (fun () ->
               Unify.set_solution st m chosen;
               assert_eq ~expected:false (probe input 0)));
        assert_eq ~expected:true (probe input 0);
        st.fuel <- 0;
        ignore (probe input 0)
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> Eval.with_record_lines st check);
      require
        (match st.scope.flexible_scrutinee with
        | Null -> true
        | This _ -> false)
        "retained a split after exhaustion";
      st.fuel <- 100;
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            Term.head = Term.level_zero;
            Term.uninvertible = true;
            Term.patterns = [ Term.Rewrite_variable 0 ];
            Term.arity = 1;
            Term.variables = 1;
            Term.rhs = Term.Var 0;
          }
      in
      Eval.with_record_lines st (fun () ->
          Term.activate_rewrite_rules st [ rule ];
          assert_eq ~expected:false (probe hole 0)));
  let on_nat nat ?(index_refinements = None) zero successor =
    Term.Bind
      (Term.Split
         {
           slot = 0;
           data = nat;
           branches = [: Some (0, zero); Some (1, successor) :];
           index_refinements;
         })
  in
  it "should require an active absurd helper on both sides" (fun () ->
      let st = Term.create () in
      let arrow = Term.Pi (Term.explicit "x", set, set) in
      let helper name =
        function_of st name arrow (Term.Bind Term.Unreachable)
      in
      let a = helper "λ-1" and b = helper "λ-2" in
      let left =
        Term.VBlocked
          (a, [ Term.EApp { Term.operand_raw = variable 0 } ], Term.rigid)
      and right =
        Term.VBlocked
          (b, [ Term.EApp { Term.operand_raw = variable 1 } ], Term.rigid)
      in
      let compare expected =
        assert_eq ~expected (Unify.convertible st 2 left right)
      in
      compare false;
      (Term.global st a).Term.absurd_lambda <- true;
      compare false;
      (Term.global st b).Term.absurd_lambda <- true;
      compare true;
      (Term.global st a).Term.sealed <- true;
      compare false);
  it "should group the clauses of a function by the head each returns"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let nat, zero, suc = naturals st in
      let three, constructors = enumeration st in
      let a = constructors.(0) and b = constructors.(1) in
      let arrow = Term.Pi (Term.explicit "n", Term.Def nat, Term.Def three) in
      let inverse tree =
        Unify.clause_inverse st (function_of st "f" arrow tree)
      in
      let heads tree =
        Option.map
          (List.map (fun (clause : Unify.clause) -> clause.result))
          (inverse tree)
      in
      assert_eq
        ~expected:
          (Some
             [
               {
                 Unify.patterns = [ Unify.Constructor (zero, []) ];
                 variables = 0;
                 result = Unify.Head_constant a;
                 arity = 1;
               };
               {
                 patterns = [ Unify.Constructor (suc, [ Unify.Any 0 ]) ];
                 variables = 1;
                 result = Unify.Head_constant b;
                 arity = 1;
               };
             ])
        (inverse (on_nat nat (Term.Body (Term.Con a)) (Term.Body (Term.Con b))));
      (* Without a proper match there is nothing to invert. *)
      assert_eq ~expected:None (heads (Term.Bind (Term.Body (Term.Con a))));
      (* Two clauses with unknown heads make it not injective. *)
      let unknown = Term.Body (Term.Lam (Term.explicit "x", Term.Var 0)) in
      assert_eq ~expected:None (heads (on_nat nat unknown unknown));
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads (on_nat nat unknown (Term.Body (Term.Con b))));
      (* A variable bound inside a constructor pattern is not an argument. *)
      assert_eq ~expected:None
        (heads (on_nat nat (Term.Body (Term.Con a)) (Term.Body (Term.Var 0))));
      (* A literal with the natural builtins bound has a constructor head. *)
      assert_eq
        ~expected:(Some [ Unify.Head_constant zero; Unify.Head_constant suc ])
        (heads
           (on_nat nat (Term.Body (Term.Lit (Term.Nat 0)))
              (Term.Body (Term.Lit (Term.Nat 2)))));
      (* Sorts, function types, datatypes, and postulates are rigid heads;
         an argument returned unchanged is a head at its position. *)
      let postulate = function_of st "p" set (Term.Body (Term.Def three)) in
      let axiom =
        Term.add_global st ~name:"q" ~type_:(Term.Def nat)
          ~type_value:(eval st [] (Term.Def nat))
          Term.Axiom
      in
      assert_eq
        ~expected:(Some [ Unify.Head_sort; Unify.Head_pi ])
        (heads
           (on_nat nat (Term.Body set)
              (Term.Body (Term.Pi (Term.explicit "x", set, set)))));
      assert_eq
        ~expected:
          (Some [ Unify.Head_constant three; Unify.Head_constant axiom ])
        (heads
           (on_nat nat (Term.Body (Term.Def postulate))
              (Term.Body (Term.Def axiom))));
      assert_eq
        ~expected:(Some [ Unify.Head_constant a; Unify.Head_argument 0 ])
        (Option.map
           (List.map (fun (clause : Unify.clause) -> clause.result))
           (Unify.clause_inverse st
              (function_of st "g"
                 (Term.Pi
                    ( Term.explicit "n",
                      Term.Def nat,
                      Term.Pi (Term.explicit "m", Term.Def nat, Term.Def nat) ))
                 (Term.Bind
                    (Term.Bind
                       (Term.Split
                          {
                            slot = 1;
                            data = nat;
                            branches =
                              [:
                                Some (0, Term.Body (Term.Con a));
                                Some (1, Term.Body (Term.Var 2));
                              :];
                            index_refinements = None;
                          }))))));
      (* An applied variable has no head, and an impossible clause none at
         all. A single-clause function is unfolded through its argument. *)
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads
           (on_nat nat
              (Term.Body (Term.App (Term.Var 0, Term.Lit (Term.Nat 1))))
              (Term.Body (Term.Con b))));
      assert_eq ~expected:(Some [ Unify.Head_constant b ])
        (heads (on_nat nat Term.Unreachable (Term.Body (Term.Con b))));
      let identity =
        function_of st "identity"
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
          (Term.Bind (Term.Body (Term.Var 0)))
      in
      assert_eq
        ~expected:(Some [ Unify.Head_constant a; Unify.Head_constant b ])
        (heads
           (on_nat nat
              (Term.Body (Term.App (Term.Def identity, Term.Con a)))
              (Term.Body (Term.Con b))));
      (* A literal split on a computed value has an unknown head, and a
         variable matched against a literal has the literal's head. *)
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads
           (on_nat nat
              (Term.Bound
                 ( Term.Lit (Term.Nat 0),
                   Term.Split_literal
                     {
                       slot = 1;
                       cases = [::];
                       fallback = Term.Body (Term.Con a);
                     } ))
              (Term.Body (Term.Con b))));
      assert_eq
        ~expected:(Some [ Unify.Head_constant suc; Unify.Head_constant b ])
        (heads
           (Term.Bind
              (Term.Split_literal
                 {
                   slot = 0;
                   cases = [: (Term.Nat 3, Term.Body (Term.Var 0)) :];
                   fallback = Term.Body (Term.Con b);
                 })));
      (* Literal cases and their fallback are clauses of their own. *)
      let literal =
        Term.Bind
          (Term.Split_literal
             {
               slot = 0;
               cases = [: (Term.Nat 3, Term.Body (Term.Con a)) :];
               fallback = Term.Body (Term.Con b);
             })
      in
      assert_eq
        ~expected:
          (Some
             [
               ([ Unify.Literal (Term.Nat 3) ], Unify.Head_constant a);
               ([ Unify.Any 0 ], Unify.Head_constant b);
             ])
        (Option.map
           (List.map (fun (clause : Unify.clause) ->
                (clause.patterns, clause.result)))
           (inverse literal));
      (* A split on a computed value, as with-abstraction makes, and a
         copattern clause have unknown heads. *)
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads
           (on_nat nat
              (Term.Bound
                 ( Term.Lit (Term.Nat 0),
                   Term.Split
                     {
                       slot = 1;
                       data = nat;
                       branches = [: Some (0, Term.Body (Term.Con a)) :];
                       index_refinements = None;
                     } ))
              (Term.Body (Term.Con b))));
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads
           (on_nat nat
              (Term.Copattern { record = three; fields = [::] })
              (Term.Body (Term.Con b))));
      (* An index refinement makes an earlier variable a dot pattern. *)
      let forced =
        Term.Bind
          (Term.Bind
             (Term.Split
                {
                  slot = 1;
                  data = nat;
                  branches =
                    [:
                      Some (0, Term.Body (Term.Var 1));
                      Some (1, Term.Body (Term.Con b));
                    :];
                  index_refinements =
                    Some
                      [:
                        [ (1, Term.Lit (Term.Nat 0)) ];
                        [ (2, Term.App (Term.Con suc, Term.Var 0)) ];
                      :];
                }))
      in
      assert_eq
        ~expected:
          (Some
             [
               ( [
                   Unify.Dot
                     (Term.Lit (Term.Nat 0), [ Unify.Unused; Unify.Unused ]);
                   Unify.Constructor (zero, []);
                 ],
                 Unify.Head_constant zero );
               ( [
                   Unify.Dot
                     ( Term.App (Term.Con suc, Term.Var 0),
                       [
                         Unify.Pattern (Unify.Any 0); Unify.Unused; Unify.Unused;
                       ] );
                   Unify.Constructor (suc, [ Unify.Any 0 ]);
                 ],
                 Unify.Head_constant b );
             ])
        (Option.map
           (List.map (fun (clause : Unify.clause) ->
                (clause.patterns, clause.result)))
           (Unify.clause_inverse st
              (function_of st "forced"
                 (Term.Pi
                    ( Term.explicit "n",
                      Term.Def nat,
                      Term.Pi (Term.explicit "m", Term.Def nat, Term.Def nat) ))
                 forced))));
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
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  (* The lifted relation selects the same two fields as the direct one.
     Its getter supplies the field parameters before receiving the record. *)
  let relations st =
    let field name index =
      let p =
        Term.add_global st ~name ~type_:set ~type_value:set_value Term.Axiom
      in
      let tree =
        Term.Bind (Term.Bind (Term.Body (Term.Proj (Term.Var 0, index, p))))
      in
      let id = function_of st name set tree in
      (Term.global st id).call_plan <- Term.compile_call tree;
      (id, p)
    in
    let inner, p = field "structure" 1 and outer, q = field "relation" 0 in
    let param id = Term.App (Term.Def id, Term.Var 0) in
    let getter =
      function_of st "get" set (Term.Bind (Term.Body (param inner)))
    in
    let image = Term.App (param outer, Term.App (param getter, Term.Var 1)) in
    let alias =
      function_of st "rel" set (Term.Bind (Term.Bind (Term.Body image)))
    in
    let body fn = Term.App (Term.App (fn, Term.Var 0), Term.Var 1) in
    let direct ?(slot = 3) ?(field = 1) () =
      let fn = Term.Proj (Term.Proj (Term.Var slot, field, p), 0, q) in
      {
        Term.env =
          cells (variable 1 :: List.init (slot - 1) (fun _ -> variable 0));
        body = body fn;
      }
    in
    let lifted ?(receiver = variable 0) ?(argument = variable 1) ?(slot = 2) ()
        =
      let fn =
        Term.App (Term.App (Term.Def alias, Term.Var slot), Term.Var 1)
      in
      {
        Term.env =
          [ { Term.operand_raw = argument }; { Term.operand_raw = receiver } ];
        body = body fn;
      }
    in
    (direct, lifted, inner, getter)
  in
  let inspect_relations st left right =
    let argument c =
      [ Term.EApp { Term.operand_raw = Term.VLam (Term.explicit "x", c) } ]
    in
    Eval.with_record_lines st (fun () ->
        Unify.compare_partial_spine st Solve 3 (argument left) (argument right))
  in
  it "should inspect projected relations without opening either lambda"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:3 () in
        let direct, lifted, _, _ = relations st in
        assert_eq ~expected:true
          (inspect_relations st (direct ()) (direct ~slot:2 ()));
        assert_eq ~expected:true
          (inspect_relations st (direct ~slot:32 ()) (lifted ()));
        assert_eq ~expected:true (inspect_relations st (lifted ()) (direct ()));
        equal_int ~expected:0 (Term.remaining_steps st);
        equal_int ~expected:0 (Term.depth st);
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (inspect_relations st (direct ()) (lifted ())))
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  let inspect_family st data l r xs ys =
    let args c prefix =
      let spine =
        Term.EApp { Term.operand_raw = Term.VLam (Term.explicit "x", c) }
        :: prefix
      in
      [ Term.EApp { Term.operand_raw = Term.VDef (data, spine) } ]
    in
    Eval.with_record_lines st (fun () ->
        Unify.compare_partial_spine st Solve 3 (args l xs) (args r ys))
  in
  it
    "should inspect a projected family with up to eight rigid parameters in \
     one step" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:2 () in
        let direct, lifted, _, _ = relations st in
        let mk, field, _ = pair st ~irrelevant:false in
        let data = (Term.constructor_info st mk).Term.datatype in
        let prefix n =
          List.init n (fun i ->
              Term.EApp
                {
                  Term.operand_raw =
                    (if i mod 2 = 0 then variable 2
                     else Term.VRigid (0, [ Term.EProj (0, field) ]));
                })
        in
        let compare n =
          inspect_family st data (direct ()) (lifted ()) (prefix n) (prefix n)
        in
        assert_eq ~expected:true (compare 8);
        equal_int ~expected:1 (Term.remaining_steps st);
        equal_int ~expected:0 (Term.depth st);
        raises ~expected:"ordinary comparison of a longer prefix"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (compare 9))
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it
    "should check changed indices and replay evidence inside a projected family"
    (fun () ->
      let st = Term.create () in
      let direct, lifted, _, _ = relations st in
      let mk, field, other = pair st ~irrelevant:false in
      let data = (Term.constructor_info st mk).Term.datatype in
      let compare x y =
        inspect_family st data (direct ()) (lifted ())
          [ Term.EApp { Term.operand_raw = x } ]
          [ Term.EApp { Term.operand_raw = y } ]
      in
      let at i k name = Term.VRigid (i, [ Term.EProj (k, name) ]) in
      let x = at 0 0 field in
      assert_eq ~expected:false (compare (variable 1) (variable 2));
      assert_eq ~expected:false (compare x (at 1 0 field));
      assert_eq ~expected:false (compare x (at 0 1 other));
      assert_eq ~expected:false
        (Unify.same_rigid_parameters 8
           [ Term.EApp { Term.operand_raw = x } ]
           [ Term.EApp { Term.operand_raw = at 0 0 other } ]);
      let m = Term.fresh_meta st in
      let hole = Term.VFlex (m, []) and value = Term.VLit (Term.Nat 4) in
      assert_eq ~expected:false (compare hole value);
      assert_eq ~expected:false (Term.meta_solved st m);
      Term.mark_irrelevant_goal st m;
      let erased v =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = v } ])
      in
      assert_eq ~expected:true (compare (erased hole) (erased value));
      assert_eq ~expected:value (Eval.force st hole);
      assert_eq ~expected:[] (Term.postponed st);
      equal_int ~expected:0 (Term.depth st));
  it "should check the receiver, field and trailing argument of a relation"
    (fun () ->
      let st = Term.create () in
      let direct, lifted, _, _ = relations st in
      let different left right =
        assert_eq ~expected:false (inspect_relations st left right);
        equal_int ~expected:0 (Term.depth st)
      in
      different (direct ()) (lifted ~receiver:(variable 2) ());
      different (lifted ~argument:(variable 2) ()) (direct ());
      different (direct ~field:0 ()) (lifted ());
      different (direct ()) (lifted ~slot:1 ());
      different (direct ~slot:2 ()) (direct ~field:0 ());
      let m = Term.fresh_meta st in
      different (direct ()) (lifted ~argument:(Term.VFlex (m, [])) ());
      assert_eq ~expected:false (Term.meta_solved st m));
  it "should decline stale or hidden relation plans and long captures"
    (fun () ->
      let st = Term.create () in
      let direct, lifted, inner, getter = relations st in
      let matches ?(slot = 3) () =
        Eval.with_record_lines st (fun () ->
            Unify.same_projected_relation st (direct ~slot ()) (lifted ()))
      in
      assert_eq ~expected:true (matches ());
      assert_eq ~expected:false (matches ~slot:33 ());
      assert_eq ~expected:false
        (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
           (fun () -> matches ()));
      let helper = Term.global st getter in
      helper.sealed <- true;
      assert_eq ~expected:false (matches ());
      helper.sealed <- false;
      let field = Term.global st inner in
      let replacement = Term.Bind (Term.Bind (Term.Body (Term.Var 0))) in
      field.definition <-
        Term.Function
          { tree = Some replacement; builtin = None; constant = None };
      assert_eq ~expected:false (matches ());
      assert_eq ~expected:false (inspect_relations st (direct ()) (lifted ())));
  it "should replay an earlier solving request before a projected relation"
    (fun () ->
      let st = Term.create () in
      let direct, lifted, _, _ = relations st in
      let m = Term.fresh_meta st in
      Term.mark_irrelevant_goal st m;
      let hole = Term.VFlex (m, []) and value = Term.VLit (Term.Nat 4) in
      let args c v =
        [
          Term.EApp { Term.operand_raw = Term.VLam (Term.explicit "x", c) };
          Term.EApp
            {
              Term.operand_raw =
                Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = v } ]);
            };
        ]
      in
      let compared =
        Eval.with_record_lines st (fun () ->
            Unify.compare_partial_spine st Solve 3
              (args (direct ()) hole)
              (args (lifted ()) value))
      in
      assert_eq ~expected:true compared;
      assert_eq ~expected:value (Eval.force st hole);
      assert_eq ~expected:[] (Term.postponed st));
  (* A partial call with a large prefix followed by two copies of a
     lambda pair. The sides have different code, and each copy has a
     newly constructed environment. *)
  let inspect_lambdas st ?(lossy = false) ?(call_arguments = fun _ -> None)
      ?(path = true) ?(first = Fun.id) ?(wrap = Fun.id) ?(height = 13)
      ?(prefix_size = 9) build =
    let rec tree n leaf =
      if n = 0 then leaf
      else
        let x = tree (n - 1) leaf in
        Term.VRigid
          ( 0,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = x };
            ] )
    in
    let prefix () =
      let root = tree height (variable (Sys.opaque_identity 1)) in
      List.init prefix_size (fun _ -> Term.EApp { Term.operand_raw = root })
    in
    let binder = Term.explicit "x" in
    let left v =
      Term.VLam
        ( binder,
          { Term.body = Term.Var 1; Term.env = [ { Term.operand_raw = v } ] } )
    in
    let right v =
      Term.VLam
        ( binder,
          {
            Term.body = Term.Var 2;
            Term.env =
              [ { Term.operand_raw = variable 1 }; { Term.operand_raw = v } ];
          } )
    in
    let x, y, z = build (tree height) in
    let arguments f a b =
      Term.EApp { Term.operand_raw = wrap (f b) }
      :: Term.EApp { Term.operand_raw = first (f a) }
      :: prefix ()
    in
    let ls = arguments left x x and rs = arguments right y z in
    if path then
      st.Term.faces <-
        {
          st.Term.faces with
          Term.path =
            Term.add_global st ~name:"Path" ~type_:set ~type_value:set_value
              Term.Axiom;
        };
    Eval.with_record_lines st (fun () ->
        if lossy then (
          st.call_inference <- Term.Lossy;
          let id =
            function_of st "observe"
              (Term.Pi (binder, set, set))
              (Term.Bind (Term.Body (Term.Var 0)))
          in
          let args = [ Term.EApp { Term.operand_raw = variable 0 } ] in
          let left_args, right_args =
            match call_arguments st with
            | Some (left, right) -> (left, right)
            | None -> (args, args)
          in
          let call args sp = Term.VCall (id, args, Term.VRigid (0, sp)) in
          Unify.lossy_compare st 3 (call left_args ls) (call right_args rs))
        else Unify.compare_partial_spine st Solve 3 ls rs)
  in
  let copies tree =
    let fresh () = tree (variable (Sys.opaque_identity 1)) in
    let right = fresh () in
    (fresh (), right, right)
  in
  (* A spine that needs a solution is checked against both images; the
     unsolved argument [?m x] meets [x]. *)
  let solving st =
    let meta = Term.fresh_meta st in
    Some
      ( [
          Term.EApp
            {
              Term.operand_raw =
                Term.VFlex
                  (meta, [ Term.EApp { Term.operand_raw = variable 0 } ]);
            };
        ],
        [ Term.EApp { Term.operand_raw = variable 0 } ] )
  in
  let changed tree =
    let x, y, _ = copies tree in
    (x, y, tree (variable 2))
  in
  it "should check both images in a lossy comparison without solving" (fun () ->
      let check build expected =
        let st = Term.create ~max_steps:400_000 () in
        assert_eq ~expected
          (inspect_lambdas st ~lossy:true ~call_arguments:solving build);
        equal_int ~expected:0 (Term.depth st)
      in
      check copies true;
      check changed false);
  it "should recognize only the original four arguments of a constant path"
    (fun () ->
      let st = Term.create () in
      let path =
        Term.add_global st ~name:"PathP" ~type_:set ~type_value:set_value
          Term.Axiom
      in
      st.faces <- { st.faces with path };
      let l, a, x, y = (variable 0, variable 1, variable 2, variable 3) in
      let arguments = Term.spine_of [ l; a; x; y ] in
      let image ?(head = path) ?(index = 1) ?(env = [ a ]) ?(level = l)
          ?(left = x) ?(right = y) () =
        let family =
          Term.VLam
            (Term.explicit "i", { Term.body = Term.Var index; env = cells env })
        in
        Term.VDef (head, Term.spine_of [ level; family; left; right ])
      in
      let accepts = Unify.forwarded_path st arguments in
      assert_eq ~expected:true (accepts (image ()));
      assert_eq ~expected:true (accepts (image ~index:3 ~env:[ y; x; a; l ] ()));
      List.iter
        (fun other -> assert_eq ~expected:false (accepts other))
        [
          image ~index:0 ();
          image ~index:2 ();
          image ~env:[ x ] ();
          image ~level:a ();
          image ~left:y ();
          image ~right:x ();
          image ~head:(path + 1) ();
        ]);
  it "should roll back a solved argument if a path image changes its endpoint"
    (fun () ->
      let check eval_mode changed =
        let st = Term.create ~eval_mode () in
        st.call_inference <- Term.Lossy;
        let path =
          Term.add_global st ~name:"PathP" ~type_:set ~type_value:set_value
            Term.Axiom
        in
        st.faces <- { st.faces with path };
        let binder = Term.explicit "i" in
        let body =
          Term.App
            (Term.App (Term.Def path, Term.Var 1), Term.Lam (binder, Term.Var 1))
        in
        let id =
          function_of st "constantPath"
            (Term.Pi (binder, set, Term.Pi (binder, set, set)))
            (Term.Bind (Term.Bind (Term.Body body)))
        in
        let m = Term.fresh_meta st in
        let hole = Term.VFlex (m, []) in
        let x = Term.VLit (Term.Nat 1) and y = Term.VLit (Term.Nat 2) in
        let call arg right =
          let arguments = [ Term.zero_level; set_value; arg; y ] in
          let family =
            Term.VLam
              (binder, { Term.body = Term.Var 1; env = cells [ set_value ] })
          in
          let image =
            Term.VDef
              (path, Term.spine_of [ Term.zero_level; family; arg; right ])
          in
          Term.VCall (id, Term.spine_of arguments, image)
        in
        let left = call hole y and right = call x (if changed then x else y) in
        assert_eq ~expected:(not changed) (Unify.lossy_compare st 0 left right);
        assert_eq ~expected:(not changed) (Term.meta_solved st m);
        assert_eq ~expected:[] (Term.postponed st);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter
        (fun mode ->
          check mode true;
          check mode false)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should accept already equal spines without reading the images" (fun () ->
      (* Agda's first-order shortcut in [compareAs] stops at equal spines.
         Images of one call on equal arguments are equal, so the deliberately
         inconsistent pair here is never read. *)
      let st = Term.create ~max_steps:170_000 () in
      let before = Term.remaining_steps st in
      assert_eq ~expected:true (inspect_lambdas st ~lossy:true changed);
      require (before - Term.remaining_steps st < 64) "read the images";
      equal_int ~expected:0 (Term.depth st));
  it "should expire a costly read after bounded protection and normal rotation"
    (fun () ->
      let st = Term.create () in
      let table = Array.make (Unify.lambda_buckets * Unify.lambda_ways) Null in
      let binder = Term.explicit "a" in
      let l = { Term.body = Term.Var 0; env = [] } in
      let r = { Term.body = Term.Var 1; env = cells [ variable 0 ] } in
      let save i cost = Unify.save_lambda st table i binder l binder r cost in
      let seen i = Unify.seen_lambda st table i binder l binder r in
      save 1 Unify.costly_read;
      for i = 1 to Unify.max_holds do
        save (1 + i) 192;
        assert_eq ~expected:true (seen 1);
        assert_eq ~expected:true (seen (1 + i))
      done;
      assert_eq ~expected:false (seen 2);
      for i = 1 to Unify.lambda_ways do
        save (i + 1000) 192;
        assert_eq ~expected:(i < Unify.lambda_ways) (seen 1)
      done);
  it "should let a tied or costlier read replace the protected front" (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "a" in
      let c = { Term.body = Term.Var 0; env = [] } in
      let test price incoming =
        let table =
          Array.make (Unify.lambda_buckets * Unify.lambda_ways) Null
        in
        let save i n = Unify.save_lambda st table i binder c binder c n in
        save 1 price;
        save 2 incoming;
        match table.(Unify.lambda_slot c) with
        | Null -> fail "empty lambda bucket"
        | This entry -> equal_int ~expected:2 entry.Unify.level_at
      in
      let limit = Unify.costly_read in
      test (limit - 1) 192;
      test limit limit;
      test limit (limit + 1));
  it "should inspect repeated lambda pairs once at a stable depth" (fun () ->
      List.iter
        (fun eval_mode ->
          List.iter
            (fun path ->
              let st = Term.create ~eval_mode ~max_steps:170_000 () in
              assert_eq ~expected:true (inspect_lambdas st ~path copies);
              equal_int ~expected:0 (Term.depth st);
              equal_int ~expected:(-1) st.Term.scope.opening_at)
            [ true; false ])
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should reuse shorter inspections and still check a changed capture"
    (fun () ->
      let build last tree =
        let capture i =
          Term.VRigid (0, [ Term.EApp { Term.operand_raw = tree (variable i) } ])
        in
        let x = capture 1 in
        (x, capture 1, if last = 1 then x else capture last)
      in
      let check ?prefix_size height max_steps equal =
        let st = Term.create ~max_steps () in
        assert_eq ~expected:true (inspect_lambdas st ~height ?prefix_size equal);
        equal_int ~expected:0 (Term.depth st);
        assert_eq ~expected:false
          (inspect_lambdas (Term.create ()) ~height ?prefix_size (build 2))
      in
      (* The prefix crosses the delay, each body has only 255 nodes. *)
      check ~prefix_size:17 7 4_750 copies;
      check 8 5_400 copies;
      check 10 22_000 (build 1));
  it "should distinguish changed captures and preserve the depth limit"
    (fun () ->
      let st = Term.create () in
      let changed tree =
        let x, y, _ = copies tree in
        (x, y, tree (variable 2))
      in
      assert_eq ~expected:false (inspect_lambdas st changed);
      assert_eq ~expected:false (inspect_lambdas st ~path:false changed);
      equal_int ~expected:0 (Term.depth st);
      let st = Term.create ~max_depth:15 () in
      let wrap arg =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = arg } ])
      in
      raises ~expected:"deeper second call"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (inspect_lambdas st ~wrap copies));
      assert_eq ~expected:(-1) st.Term.scope.opening_at);
  it "should charge a fresh read under another binder at the same depth"
    (fun () ->
      let st = Term.create ~max_steps:170_000 () in
      let first arg =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = arg } ])
      in
      let wrap arg =
        Term.VLam
          ( Term.explicit "outer",
            {
              Term.body = Term.Var 1;
              Term.env = [ { Term.operand_raw = arg } ];
            } )
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (inspect_lambdas st ~first ~wrap copies));
      assert_eq ~expected:(-1) st.Term.scope.opening_at);
  it "should keep the solving replay requested inside a reused lambda"
    (fun () ->
      let st = Term.create () in
      let m = Term.fresh_meta st in
      Term.mark_irrelevant_goal st m;
      let witness = Term.VLit (Term.Nat 4) in
      let hole = Term.VFlex (m, []) in
      let witnesses tree =
        let put graph v =
          Term.VRigid
            ( 0,
              [
                Term.EApp
                  {
                    Term.operand_raw =
                      Term.VDef
                        (Term.erased, [ Term.EApp { Term.operand_raw = v } ]);
                  };
                Term.EApp { Term.operand_raw = graph };
              ] )
        in
        let x, y, _ = copies tree in
        let expected = put y witness in
        (put x hole, expected, expected)
      in
      assert_eq ~expected:true (inspect_lambdas st witnesses);
      assert_eq ~expected:witness (Eval.force st hole);
      assert_eq ~expected:[] (Term.postponed st));
  it "should retain replay during operand capture and active rewriting"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let binder = Term.explicit "_" in
      let arrow = Term.Pi (binder, set, set) in
      let wrap =
        function_of st "wrap"
          (Term.Pi (binder, arrow, arrow))
          (Term.Bind (Term.Bind (Term.Body (Term.App (Term.Var 1, Term.Var 0)))))
      in
      let leaf = variable 0 in
      let nest () =
        Term.VDef
          ( wrap,
            [
              Term.EApp
                {
                  Term.operand_raw =
                    Term.VDef (wrap, [ Term.EApp { Term.operand_raw = leaf } ]);
                };
            ] )
      in
      let left = nest () and right = nest () in
      let cost () =
        let start = Term.remaining_steps st in
        Unify.equate st 1 left right;
        start - Term.remaining_steps st
      in
      equal_int ~expected:3
        (Eval.with_operand_capture st ~quotation:Term.erased ~return:None cost);
      equal_int ~expected:2 (cost ());
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            Term.head = wrap;
            Term.uninvertible = true;
            Term.patterns = [ Term.Rewrite_variable 0 ];
            Term.arity = 1;
            Term.variables = 1;
            Term.rhs = Term.Var 0;
          }
      in
      Term.activate_rewrite_rules st [ rule ];
      equal_int ~expected:3 (cost ()));
  it "should compare the results by eta when partial arguments disagree"
    (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "_" in
      let binary = Term.Pi (binder, set, Term.Pi (binder, set, set)) in
      let compare name body =
        let id =
          function_of st name binary (Term.Bind (Term.Bind (Term.Body body)))
        in
        let partial x =
          Term.VDef (id, [ Term.EApp { Term.operand_raw = variable x } ])
        in
        Unify.convertible st 2 (partial 0) (partial 1)
      in
      assert_eq ~expected:true (compare "second" (Term.Var 0));
      assert_eq ~expected:false (compare "first" (Term.Var 1)));
  it "should still solve erased arguments of equal partial applications"
    (fun () ->
      let st = Term.create () in
      let hidden = { (Term.explicit "A") with Term.irrelevant = true } in
      let keep =
        function_of st "keep"
          (Term.Pi (hidden, set, Term.Pi (Term.explicit "B", set, set)))
          (Term.Bind (Term.Bind (Term.Body (Term.Var 0))))
      in
      let partial value =
        Term.VDef
          ( keep,
            [
              Term.EApp
                {
                  Term.operand_raw =
                    Term.VDef
                      (Term.erased, [ Term.EApp { Term.operand_raw = value } ]);
                };
            ] )
      in
      let meta = Term.fresh_meta st in
      Term.mark_irrelevant_goal st meta;
      let x = variable 0 in
      let hole = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]) in
      let left = partial hole and right = partial x in
      assert_eq ~expected:true (Unify.convertible st 1 left right);
      assert_eq ~expected:false (Term.meta_solved st meta);
      Unify.equate st 1 left right;
      assert_eq ~expected:x (Eval.force st hole);
      assert_eq ~expected:[] (Term.postponed st));
  it "should replay nested evidence only after every argument agrees" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let binder = Term.explicit "_" in
        let hidden = { binder with Term.irrelevant = true } in
        let arrow = Term.Pi (binder, set, set) in
        let keep =
          function_of st "keep"
            (Term.Pi (hidden, set, Term.Pi (binder, set, arrow)))
            (Term.Bind (Term.Bind (Term.Bind (Term.Body (Term.Var 0)))))
        in
        let wrap =
          function_of st "wrap"
            (Term.Pi (binder, arrow, arrow))
            (Term.Bind
               (Term.Bind (Term.Body (Term.App (Term.Var 1, Term.Var 0)))))
        in
        let partial proof argument =
          let evidence =
            Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = proof } ])
          in
          let inner =
            Term.VDef
              ( keep,
                [
                  Term.EApp { Term.operand_raw = argument };
                  Term.EApp { Term.operand_raw = evidence };
                ] )
          in
          Term.VDef (wrap, [ Term.EApp { Term.operand_raw = inner } ])
        in
        let meta = Term.fresh_meta st in
        Term.mark_irrelevant_goal st meta;
        let x = variable 0 and y = variable 1 in
        let hole = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]) in
        let left = partial hole x and right = partial x x in
        (* Eta succeeds after the second argument disagrees. The first
           argument alone cannot license a speculative assignment. *)
        Unify.equate st 2 left (partial x y);
        assert_eq ~expected:false (Term.meta_solved st meta);
        (* An out-of-scope witness fails without postponing the equation. *)
        Unify.equate st 2 left (partial y x);
        assert_eq ~expected:false (Term.meta_solved st meta);
        assert_eq ~expected:Unify.Fits (Unify.probe_equate st 2 left right);
        assert_eq ~expected:false (Term.meta_solved st meta);
        Unify.equate st 2 left right;
        assert_eq ~expected:x (Eval.force st hole);
        assert_eq ~expected:[] (Term.postponed st);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should fail a trial whose assignment makes a postponed equation false"
    (fun () ->
      (* Upstream's [solveAwakeConstraints] inside [checkCandidateForMeta]. *)
      let st = Term.create ~max_steps:4096 () in
      let nat, zero, _ = naturals st in
      let three, constructors = enumeration st in
      let f =
        function_of st "f"
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def three))
          (on_nat nat
             (Term.Body (Term.Con constructors.(0)))
             (Term.Body (Term.Con constructors.(1))))
      in
      let input = Term.VFlex (Term.fresh_meta st, []) in
      Unify.equate st 0
        (eval st [ input ] (Term.App (Term.Def f, Term.Var 0)))
        (Term.VLit (Term.Character 0));
      equal_int ~expected:1 (List.length (Term.postponed st));
      let assign value () =
        Unify.equate st 0 input value;
        Unify.wake st
      in
      assert_eq ~expected:Unify.Different
        (Unify.trial ~commit:false st (assign (Term.VCon (zero, []))));
      (* An equation that still waits leaves the trial as it was. *)
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () -> Unify.wake st));
      equal_int ~expected:1 (List.length (Term.postponed st)));
  it "should reuse scoped erased evidence in either orientation" (fun () ->
      let erase value =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ])
      in
      let check reverse =
        let st = Term.create () in
        let x = variable 0 in
        let meta = Term.fresh_meta st in
        Term.mark_irrelevant_goal st meta;
        let hole = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]) in
        let left = erase (erase hole) and right = erase (erase (erase x)) in
        let left, right = if reverse then (right, left) else (left, right) in
        assert_eq ~expected:true (Unify.convertible st 1 left right);
        assert_eq ~expected:false (Term.meta_solved st meta);
        Unify.equate st 1 left right;
        assert_eq ~expected:x (Eval.force st hole);
        assert_eq ~expected:[] (Term.postponed st)
      in
      check false;
      check true);
  it "should reuse evidence only in the retained scope of a narrowed goal"
    (fun () ->
      let st = Term.create () in
      let erase value =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ])
      in
      let x = variable 0 and y = variable 1 in
      let narrow ~irrelevant =
        let meta = Term.fresh_meta st in
        if irrelevant then Term.mark_irrelevant_goal st meta;
        let hole =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = y };
                Term.EApp { Term.operand_raw = x };
              ] )
        in
        let restricted = Term.meta_count st in
        Unify.narrow st meta 2 [ true; false ] (fun keep -> keep);
        assert_eq
          ~expected:
            (Term.VFlex (restricted, [ Term.EApp { Term.operand_raw = x } ]))
          (Eval.force st hole);
        (restricted, hole)
      in
      let restricted, hole = narrow ~irrelevant:true in
      Unify.equate st 2 (erase hole) (erase y);
      assert_eq ~expected:false (Term.meta_solved st restricted);
      Unify.equate st 2 (erase hole) (erase x);
      assert_eq ~expected:x (Eval.force st hole);
      let ordinary, hole = narrow ~irrelevant:false in
      Unify.equate st 2 (erase hole) (erase x);
      assert_eq ~expected:false (Term.meta_solved st ordinary);
      assert_eq ~expected:[] (Term.postponed st));
  it "should accept erased evidence whose reuse fails the occurs check"
    (fun () ->
      (* As upstream's [compareIrrelevant]: in [Data.Rational.Unnormalised
         .Properties], an earlier argument solved one witness to the other,
         so [_m := _m] was tried, and the [_/_] applications were reported
         unequal. *)
      let st = Term.create () in
      let _, _, suc = naturals st in
      let erase value =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ])
      in
      let meta = Term.fresh_meta st in
      Term.mark_irrelevant_goal st meta;
      let hole =
        Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 0 } ])
      in
      List.iter
        (fun (left, right) ->
          assert_eq ~expected:Unify.Fits
            (Unify.trial ~commit:true st (fun () ->
                 Unify.equate st 1 left right)))
        [
          (erase (erase hole), erase hole);
          (erase hole, erase (Term.VCon (suc, [ { Term.operand_raw = hole } ])));
        ];
      assert_eq ~expected:false (Term.meta_solved st meta));
  it "should keep an erased goal open when its witness cannot be reused"
    (fun () ->
      let st = Term.create () in
      let erase value =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ])
      in
      let x = variable 0 and y = variable 1 in
      let check ~irrelevant witness =
        let meta = Term.fresh_meta st in
        if irrelevant then Term.mark_irrelevant_goal st meta;
        let hole = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = x } ]) in
        Unify.equate st 2 (erase hole) (erase witness);
        assert_eq ~expected:false (Term.meta_solved st meta)
      in
      check ~irrelevant:false x;
      check ~irrelevant:true y;
      check ~irrelevant:true (Term.VDef (Term.erased, []));
      assert_eq ~expected:[] (Term.postponed st));
  it "should preserve arguments when another argument can be matched" (fun () ->
      let st = Term.create () in
      let _, chosen = selection st in
      let x = variable 0 in
      let check argument =
        let meta = Term.fresh_meta st in
        Unify.equate st 1
          (Term.VFlex
             ( meta,
               [
                 Term.EApp { Term.operand_raw = argument };
                 Term.EApp { Term.operand_raw = x };
               ] ))
          chosen;
        require
          (not (Term.meta_solved st meta))
          "a potentially needed argument was dropped"
      in
      check chosen;
      check (Term.VFlex (Term.fresh_meta st, []));
      equal_int ~expected:2 (List.length (Term.postponed st)));
  it "should wait on a projected hole without reading an unusable result"
    (fun () ->
      let check eval_mode ~max_depth ~wrong =
        let st = Term.create ~eval_mode ~max_depth () in
        let b = Term.explicit "x" in
        let r, make =
          record_fixture st ~name:"Box" ~parameters:0 set
            (fun id -> Term.Pi (b, set, Term.Def id))
            [ ("field", false, fun id -> Term.Pi (b, Term.Def id, set)) ]
        in
        let projection = (Term.datatype_info st r).Term.projections.(0) in
        let a =
          Term.add_global st ~name:"A" ~type_:set ~type_value:set_value
            Term.Axiom
        in
        let rec nested n =
          if n = 0 then Term.Def a else Term.Pi (b, Term.Def a, nested (n - 1))
        in
        let hole = Term.fresh_meta st in
        let left = Term.VFlex (hole, [ Term.EProj (0, projection) ]) in
        let type_ = Term.Pi (b, set, set) in
        let family =
          Term.add_global st ~name:"F" ~type_ ~type_value:(eval st [] type_)
            Term.Axiom
        in
        let right =
          Term.VDef
            (family, [ Term.EApp { Term.operand_raw = eval st [] (nested 24) } ])
        in
        let attempt () = Unify.equate st 0 left right in
        assert_eq ~expected:Unify.Waits (Unify.trial ~commit:false st attempt);
        assert_eq ~expected:[] (Term.postponed st);
        attempt ();
        equal_int ~expected:1 (Term.meta_count st);
        equal_int ~expected:0 (Term.solved_count st);
        (match Term.postponed st with
        | [ eq ] ->
            require
              (eq.Term.left == left && eq.right == right)
              "changed the equation"
        | _ -> fail "missing projected equation");
        let field = if wrong then Term.VDef (a, []) else right in
        Unify.set_solution st hole
          (Term.VCon (make, [ { Term.operand_raw = field } ]));
        assert_eq ~expected:wrong (Option.is_some (Unify.retry st));
        assert_eq ~expected:[] (Term.postponed st);
        equal_int ~expected:0 (Term.depth st)
      in
      List.iter
        (fun wrong ->
          List.iter
            (fun mode -> check mode ~max_depth:8 ~wrong)
            [ Term.Reference; Term.Projection; Term.Cached; Term.Native ])
        [ false; true ]);
  it "should prune a finally stuck argument with an unused rigid head"
    (fun () ->
      let st = Term.create () in
      let select, _ = selection ~result_type:(fun id -> Term.Def id) st in
      let choice = variable 0 and input = variable 1 and result = variable 2 in
      let stuck = select choice input in
      let meta = Term.fresh_meta st in
      let left =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = stuck };
              Term.EApp { Term.operand_raw = result };
              Term.EApp { Term.operand_raw = input };
              Term.EApp { Term.operand_raw = choice };
            ] )
      in
      require
        (not (Unify.try_equate st 3 left result))
        "the speculative equation did not finish";
      equal_int ~expected:1 (Term.meta_count st);
      require
        (not (Term.meta_solved st meta))
        "the trial leaked its substitution";
      Unify.equate st 3 left result;
      require (Term.meta_solved st meta) "the unused argument was kept";
      require (Unify.retry st = None) "the restricted equation did not solve";
      require (Unify.convertible st 3 left result) "the inferred term differs");
  it "should prune a neutral argument by any definitely rigid variable"
    (fun () ->
      (* As upstream [rigidVarsNotContainedIn]: [x₁] occurs only inside a
         datatype argument of the stuck call, and the result is [x₀]. *)
      let st = Term.create () in
      let pair = datatype_family st in
      let select, _ = selection ~result_type:(fun _ -> set) st in
      let inner =
        Term.VDef
          ( pair,
            [
              Term.EApp { Term.operand_raw = variable 1 };
              Term.EApp { Term.operand_raw = variable 1 };
            ] )
      in
      let check argument =
        let meta = Term.fresh_meta st in
        let left =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = argument };
                Term.EApp { Term.operand_raw = variable 0 };
              ] )
        in
        Unify.equate st 2 left (variable 0);
        assert_eq ~expected:None (Unify.retry st);
        require (Term.meta_solved st meta) "the neutral argument was kept"
      in
      check (select (variable 0) inner);
      check inner;
      assert_eq ~expected:[] (Term.postponed st));
  it "should not count the variables of an irrelevant argument as rigid"
    (fun () ->
      (* As upstream [AnyRigid (Arg a)]: [x₁] occurs only as evidence of an
         irrelevant argument, which any value may replace. Agda 2.8.0
         leaves [?m (P x₁) x₀ = x₀] unsolved for [P : .Nat → Set]. *)
      let st = Term.create () in
      let pair = datatype_family st in
      let erase value =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ])
      in
      let inner =
        Term.VDef
          ( pair,
            [
              Term.EApp { Term.operand_raw = erase (variable 1) };
              Term.EApp { Term.operand_raw = erase (variable 1) };
            ] )
      in
      let meta = Term.fresh_meta st in
      let left =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = inner };
              Term.EApp { Term.operand_raw = variable 0 };
            ] )
      in
      Unify.equate st 2 left (variable 0);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:1 (List.length (Term.postponed st)));
  it "should stop inverting at the inversion depth and resume there" (fun () ->
      (* Upstream's [--inversion-max-depth]: past the limit an equation
         waits, and a retry resumes at the depth where it waited. *)
      let st = Term.create ~max_steps:4096 () in
      let nat, zero, _ = naturals st in
      let three, constructors = enumeration st in
      let a = Term.VCon (constructors.(0), [])
      and c = Term.VCon (constructors.(2), []) in
      let f =
        function_of st "f"
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def three))
          (on_nat nat
             (Term.Body (Term.Con constructors.(0)))
             (Term.Body (Term.Con constructors.(1))))
      in
      let call () =
        let meta = Term.fresh_meta st in
        (meta, eval st [] (Term.App (Term.Def f, Term.Meta meta)))
      in
      equal_int ~expected:Term.default_max_inversion_depth
        st.Term.max_inversion_depth;
      st.inversion_depth <- st.max_inversion_depth;
      let meta, blocked = call () in
      Unify.equate st 0 blocked a;
      assert_eq ~expected:false (Term.meta_solved st meta);
      st.inversion_depth <- 0;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:0 st.inversion_depth;
      (* A lower depth inverts it. *)
      st.max_inversion_depth <- st.max_inversion_depth + 1;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:true
        (Unify.convertible st 0 (Term.VFlex (meta, [])) (Term.VCon (zero, [])));
      assert_eq ~expected:[] (Term.postponed st);
      (* No clause returns [c], so the inversion fails and the depth is
         restored, also when a retried equation fails. *)
      mismatch (fun () -> Unify.equate st 0 (snd (call ())) c);
      equal_int ~expected:0 st.inversion_depth;
      st.max_inversion_depth <- 0;
      let _, blocked = call () in
      Unify.equate st 0 blocked c;
      st.max_inversion_depth <- 1;
      (match Unify.retry st with
      | Some equation -> equal_int ~expected:0 equation.Term.inversion
      | None -> fail "the retried inversion did not fail");
      equal_int ~expected:0 st.inversion_depth);
  it "should ignore an irrelevant argument when inverting a spine" (fun () ->
      (* Upstream [inverseSubst'] drops an irrelevant argument that is not a
         variable: [?F x₀ (erased (f x₁)) = x₀] is solved by [λ x _ → x].
         A variable bound only irrelevantly is not available to the
         solution. *)
      let erase value =
        Term.VDef (Term.erased, [ Term.EApp { Term.operand_raw = value } ])
      in
      let check argument result ~expected =
        let st = Term.create () in
        let meta = Term.fresh_meta st in
        let left =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = variable 0 };
                Term.EApp { Term.operand_raw = argument };
              ] )
        in
        Unify.equate st 2 left result;
        assert_eq ~expected (Term.meta_solved st meta)
      in
      check
        (erase
           (Term.VRigid (1, [ Term.EApp { Term.operand_raw = variable 0 } ])))
        (variable 0) ~expected:true;
      check (Term.VDef (Term.erased, [])) (variable 0) ~expected:true;
      check (erase (variable 1)) (variable 1) ~expected:false);
  it "should skip an argument that no clause uses in a stuck call" (fun () ->
      (* Upstream polarity makes such an argument [Nonvariant], and
         [compareElims] ignores it: [f x ?m = f x k] leaves [?m] open, and
         [f x y = f x z] holds. A used argument is compared. *)
      let check body ~expected =
        let st = Term.create () in
        let nat, _, _ = naturals st in
        let call =
          literal_cases st nat
            [: (Term.Nat 0, body) :]
            (Term.Body (Term.Lit (Term.Nat 9)))
        in
        let meta = Term.fresh_meta st in
        let context =
          [
            Term.EApp { Term.operand_raw = variable 2 };
            Term.EApp { Term.operand_raw = variable 1 };
            Term.EApp { Term.operand_raw = variable 0 };
          ]
        in
        Unify.equate st 3
          (call (variable 0) (Term.VFlex (meta, context)))
          (call (variable 0) (variable 1));
        assert_eq ~expected (Term.meta_solved st meta);
        Unify.equate st 3
          (call (variable 0) (variable 1))
          (call (variable 0) (variable 2))
      in
      check (Term.Body (Term.Lit (Term.Nat 1))) ~expected:false;
      mismatch (fun () -> check (Term.Body (Term.Var 0)) ~expected:true));
  it "should compare calls of a function that awaits its clauses" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let nat, _, _ = naturals st in
      let declare name =
        let type_ = Term.Pi (Term.explicit "n", Term.Def nat, set) in
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (Term.Function
             { Term.tree = None; Term.constant = None; Term.builtin = None })
      in
      let pending = declare "F" and other = declare "G" in
      let call id blocker argument =
        Term.VBlocked
          ( id,
            [ Term.EApp { Term.operand_raw = argument } ],
            Term.undefined blocker )
      in
      let meta = Term.fresh_meta st in
      (* Upstream does not block on missing clauses: it compares arguments. *)
      Unify.equate st 1
        (call pending pending
           (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 0 } ])))
        (call pending pending (variable 0));
      require
        (Unify.convertible st 1
           (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 0 } ]))
           (variable 0))
        "the argument was not compared";
      mismatch (fun () ->
          Unify.equate st 1
            (call pending pending (Term.VLit (Term.Nat 1)))
            (call pending pending (Term.VLit (Term.Nat 0))));
      (* So does a call stuck on another function's missing clauses, as
         [fresh ?x (fromList rs)] while [fromList] is being defined. *)
      let other_meta = Term.fresh_meta st in
      Unify.equate st 1
        (call pending other
           (Term.VFlex
              (other_meta, [ Term.EApp { Term.operand_raw = variable 0 } ])))
        (call pending other (variable 0));
      assert_eq ~expected:true (Term.meta_solved st other_meta);
      (* A call waiting for a metavariable is not compared by arguments. *)
      let blocker = Term.fresh_meta st and waiting = Term.fresh_meta st in
      Unify.equate st 1
        (Term.VBlocked
           ( pending,
             [
               Term.EApp
                 {
                   Term.operand_raw =
                     Term.VFlex
                       (waiting, [ Term.EApp { Term.operand_raw = variable 0 } ]);
                 };
             ],
             blocker ))
        (Term.VBlocked
           (pending, [ Term.EApp { Term.operand_raw = variable 0 } ], blocker));
      assert_eq ~expected:false (Term.meta_solved st waiting));
  it "should count neither own recursive arguments nor solved metavariables"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let nat, _, _ = naturals st in
      let n = Term.Def nat in
      let arrows =
        Term.Pi (Term.explicit "x", n, Term.Pi (Term.explicit "y", n, n))
      in
      let nonvariant ?(type_ = arrows) body =
        let id =
          Term.add_global st ~name:"f" ~type_ ~type_value:(eval st [] type_)
            (Term.Function
               { Term.tree = None; Term.constant = None; Term.builtin = None })
        in
        (match (Term.global st id).Term.definition with
        | Term.Function fn ->
            fn.Term.tree <-
              Some (Term.Bind (Term.Bind (Term.Body (body (Term.Def id)))))
        | _ -> failwith "expected a function");
        Unify.nonvariant_arguments st id
      in
      let call self first second = Term.App (Term.App (self, first), second) in
      (* Upstream's occurrence graph: an argument passed on in its own
         position by a recursive call is unused. *)
      equal_int ~expected:0b11
        (nonvariant (fun self -> call self (Term.Var 1) (Term.Var 0)));
      equal_int ~expected:0
        (nonvariant (fun self -> call self (Term.Var 0) (Term.Var 1)));
      equal_int ~expected:0b10
        (nonvariant (fun self ->
             call self (Term.App (Term.Def nat, Term.Var 1)) (Term.Var 0)));
      (* A metavariable solved after the clauses were checked is read
         through its solution, which here ignores both arguments. *)
      let solved = Term.fresh_meta st in
      Unify.equate st 2
        (Term.VFlex
           ( solved,
             [
               Term.EApp { Term.operand_raw = variable 1 };
               Term.EApp { Term.operand_raw = variable 0 };
             ] ))
        (Term.VLit (Term.Nat 0));
      let applied = call (Term.Meta solved) (Term.Var 1) (Term.Var 0) in
      equal_int ~expected:0b11 (nonvariant (fun _ -> applied));
      let constant = Term.fresh_meta st in
      Unify.equate st 0 (Term.VFlex (constant, [])) (Term.VLit (Term.Nat 0));
      equal_int ~expected:0b11 (nonvariant (fun _ -> Term.Meta constant));
      let open_meta = Term.fresh_meta st in
      equal_int ~expected:0
        (nonvariant (fun _ ->
             call (Term.Meta open_meta) (Term.Var 1) (Term.Var 0)));
      (* So is one in the type of a later argument. *)
      let typed =
        Term.Pi
          ( Term.explicit "x",
            n,
            Term.Pi
              ( Term.explicit "y",
                Term.App (Term.App (Term.Meta solved, Term.Var 0), Term.Var 0),
                n ) )
      in
      equal_int ~expected:0b1 (nonvariant ~type_:typed (fun _ -> Term.Var 0));
      (* Only solved metavariables change; every other form is kept. *)
      let kept =
        Term.Lam
          ( Term.explicit "z",
            Term.Pi
              ( Term.explicit "w",
                Term.Proj (Term.Var 0, 0, 0),
                Term.App
                  ( Term.App
                      ( Term.Sort (Term.Universe (Term.Var 1)),
                        Term.Sort (Term.Proposition (Term.Lit (Term.Nat 1))) ),
                    Term.App
                      ( Term.Sort (Term.Strict (Term.Con 0)),
                        Term.Sort Term.Size_universe ) ) ) )
      in
      assert_eq ~expected:kept (Unify.instantiate_solved st 0 kept);
      assert_eq ~expected:(Term.Lit (Term.Nat 0))
        (Unify.instantiate_solved st 2 applied));
  it "should share unchanged application prefixes when reading solutions"
    (fun () ->
      let st = Term.create () in
      let solved = Term.fresh_meta st and pending = Term.fresh_meta st in
      Unify.equate st 0 (Term.VFlex (solved, [])) (Term.VLit (Term.Nat 17));
      let rec apply n term =
        if n = 0 then term else apply (n - 1) (Term.App (term, Term.Var 0))
      in
      let prefix = apply 512 (Term.Meta pending) in
      let last = Term.App (Term.Var 0, Term.Meta solved) in
      let term = Term.App (prefix, last) in
      (match Unify.instantiate_solved st 1 term with
      | Term.App (fn, argument) ->
          require (fn == prefix) "rebuilt an unchanged application prefix";
          assert_eq
            ~expected:(Term.App (Term.Var 0, Term.Lit (Term.Nat 17)))
            argument
      | _ -> fail "lost an open application");
      assert_eq ~expected:false (Term.meta_solved st pending));
  it "should count only used arguments of a fully applied visible alias"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let binder = Term.explicit "_" in
      let binary = Term.Pi (binder, set, Term.Pi (binder, set, set)) in
      let define name type_ body =
        function_of st name type_ (Term.Bind (Term.Bind (Term.Body body)))
      in
      let second = define "second" binary (Term.Var 0) in
      let call id = Term.App (Term.App (Term.Def id, Term.Var 1), Term.Var 0) in
      let mask term =
        Unify.nonvariant_arguments st (define "caller" binary term)
      in
      equal_int ~expected:0b01 (mask (call second));
      equal_int ~expected:0b10
        (mask (Term.App (Term.App (Term.Def second, Term.Var 0), Term.Var 1)));
      equal_int ~expected:0b10 (mask (Term.App (Term.Def second, Term.Var 1)));
      equal_int ~expected:0 (mask (Term.App (call second, Term.Var 0)));
      let nested = define "nested" binary (call second) in
      equal_int ~expected:0 (mask (call nested));
      let dependent =
        Term.Pi (binder, set, Term.Pi (binder, Term.Var 0, Term.Var 1))
      in
      equal_int ~expected:0
        (mask (call (define "dependent" dependent (Term.Var 0))));
      (Term.global st second).Term.sealed <- true;
      equal_int ~expected:0 (mask (call second)));
  it "should reuse only complete polarity analyses with the same solutions"
    (fun () ->
      let run eval_mode =
        let st = Term.create ~eval_mode () in
        let binder = Term.explicit "_" in
        let binary = Term.Pi (binder, set, Term.Pi (binder, set, set)) in
        let define name body =
          function_of st name binary (Term.Bind (Term.Bind (Term.Body body)))
        in
        let first = define "first" (Term.Var 1) in
        let meta = Term.fresh_meta st in
        let caller =
          define "caller"
            (Term.App
               ( Term.App (Term.Def first, Term.App (Term.Meta meta, Term.Var 1)),
                 Term.Var 0 ))
        in
        let nested =
          define "nested"
            (Term.App (Term.App (Term.Def caller, Term.Var 1), Term.Var 0))
        in
        st.Term.faces <- { st.faces with Term.path = first };
        let read st expected =
          let before = Term.remaining_steps st in
          equal_int ~expected (Unify.nonvariant_arguments st caller);
          before - Term.remaining_steps st
        in
        let cost = read st 0b10 in
        let hit = 1 in
        require (cost > 1) "expected a nontrivial alias";
        Eval.with_record_lines st (fun () ->
            equal_int ~expected:cost (read st 0b10);
            equal_int ~expected:hit (read st 0b10);
            (* Alias analysis stops after a single hop. *)
            equal_int ~expected:0 (Unify.nonvariant_arguments st nested);
            equal_int ~expected:cost (read (Term.fork st ~fuel:1000) 0b10);
            equal_int ~expected:cost
              (Eval.with_operand_capture st ~quotation:Term.erased ~return:None
                 (fun () -> read st 0b10));
            assert_eq ~expected:Unify.Fits
              (Unify.trial ~commit:false st (fun () ->
                   Unify.set_solution st meta
                     (eval st [] (Term.Lam (binder, set)));
                   require (read st 0b11 > 1) "used a speculative mask";
                   require (read st 0b11 > 1) "published a speculative mask"));
            equal_int ~expected:hit (read st 0b10));
        equal_int ~expected:cost (read st 0b10);
        let rule =
          Term.add_rewrite_rule st
            {
              Term.proof = first;
              Term.head = first;
              Term.uninvertible = false;
              Term.patterns = [];
              Term.arity = 0;
              Term.variables = 0;
              Term.rhs = set;
            }
        in
        Term.activate_rewrite_rules st [ rule ];
        Eval.with_record_lines st (fun () ->
            ignore (read st 0);
            ignore (read st 0));
        Term.activate_rewrite_rules st [];
        (Term.global st first).Term.sealed <- true;
        Eval.with_record_lines st (fun () -> ignore (read st 0));
        (Term.global st first).Term.sealed <- false;
        Unify.set_solution st meta (eval st [] (Term.Lam (binder, set)));
        Eval.with_record_lines st (fun () -> ignore (read st 0b11))
      in
      List.iter run
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should evict colliding argument masks and drop them on exhaustion"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let binder = Term.explicit "_" in
      let binary = Term.Pi (binder, set, Term.Pi (binder, set, set)) in
      let define body =
        function_of st "f" binary (Term.Bind (Term.Bind (Term.Body body)))
      in
      let first = define (Term.Var 1) in
      let call a b =
        Term.App (Term.App (Term.Def first, Term.Var a), Term.Var b)
      in
      let left = define (call 1 0) in
      for _ = 1 to Unify.nonvariant_slots - 1 do
        ignore (define (Term.Var 1))
      done;
      let right = define (call 0 1) in
      st.Term.faces <- { st.faces with Term.path = first };
      let check id expected =
        equal_int ~expected (Unify.nonvariant_arguments st id)
      in
      let exhausted action =
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          action
      in
      exhausted (fun () ->
          Eval.with_record_lines st (fun () ->
              check left 0b10;
              check right 0b01;
              st.fuel <- 1;
              exhausted (fun () -> check left 0b10);
              st.fuel <- 1;
              check right 0b01;
              check right 0b01));
      st.fuel <- 1;
      exhausted (fun () ->
          Eval.with_record_lines st (fun () -> check right 0b01)));
  it "should count the head and all arguments of ordinary calls" (fun () ->
      let st = Term.create () in
      let binder = Term.explicit "_" in
      let binary = Term.Pi (binder, set, Term.Pi (binder, set, set)) in
      let type_ = Term.Pi (binder, binary, binary) in
      let mask name first second =
        let body = Term.App (Term.App (Term.Var 2, first), second) in
        let id =
          function_of st name type_
            (Term.Bind (Term.Bind (Term.Bind (Term.Body body))))
        in
        Unify.nonvariant_arguments st id
      in
      equal_int ~expected:0b100 (mask "left" (Term.Var 1) (Term.Var 1));
      equal_int ~expected:0b010 (mask "right" (Term.Var 0) (Term.Var 0));
      equal_int ~expected:0 (mask "both" (Term.Var 1) (Term.Var 0)));
  it "should stop polarity analysis only after every eligible slot is used"
    (fun () ->
      let st = Term.create () in
      let nat, _, _ = naturals st in
      let n = Term.Def nat in
      let binary =
        Term.Pi (Term.explicit "x", n, Term.Pi (Term.explicit "y", n, n))
      in
      let body i = Term.Body (Term.Var i) in
      let literal fallback later =
        Term.Split_literal
          { slot = 0; fallback; cases = [: (Term.Nat 0, later) :] }
      in
      let split first later =
        Term.Split
          {
            slot = 0;
            data = nat;
            branches = [: Some (0, first); Some (1, later) :];
            index_refinements = None;
          }
      in
      let read fuel tree =
        st.fuel <- 100;
        let id = function_of st "f" binary (Term.Bind (Term.Bind tree)) in
        st.fuel <- fuel;
        Unify.nonvariant_arguments st id
      in
      let exhaust tree =
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (read 1 tree))
      in
      (* The match uses x. A use of y in the first body decides the
         result in one step, even when there are more alternatives. *)
      equal_int ~expected:0 (read 1 (literal (body 0) (body 1)));
      equal_int ~expected:0 (read 1 (split (body 0) (body 0)));
      (* A later branch may still use y. The successor branch has an
         additional field, so y is now one slot further away. *)
      List.iter
        (fun tree ->
          exhaust tree;
          equal_int ~expected:0 (read 2 tree))
        [ literal (body 1) (body 0); split (body 1) (body 1) ];
      equal_int ~expected:0b10 (read 2 (literal (body 1) (body 1)));
      equal_int ~expected:0b10 (read 2 (split (body 1) (body 0)));
      equal_int ~expected:0 (read 1 (split Term.Unreachable (body 1))));
  it "should compare short stuck spines before walking their clauses" (fun () ->
      let st = Term.create () in
      let argument value = Term.EApp { Term.operand_raw = value } in
      let call head field x =
        [
          Term.EProj (field, 3);
          argument (Term.VCon (head, cells [ variable x ]));
          argument (variable 0);
        ]
      in
      let matches = Unify.matching_spines st (call 8 0 1) in
      assert_eq ~expected:true (matches (call 8 0 1));
      assert_eq ~expected:false (matches (call 7 0 1));
      assert_eq ~expected:false (matches (call 8 1 1));
      assert_eq ~expected:false (matches (call 8 0 2));
      let meta = Term.fresh_meta st in
      let goal = [ argument (Term.VFlex (meta, [])) ] in
      assert_eq ~expected:false
        (Unify.matching_spines st goal [ argument (variable 0) ]);
      assert_eq ~expected:false (Term.meta_solved st meta);
      let long () = List.init 65 (fun i -> argument (variable i)) in
      assert_eq ~expected:false (Unify.matching_spines st (long ()) (long ()));
      assert_eq ~expected:0 (Array.length st.Term.scope.captures));
  it "should space failed probes by work and reset on an exact hit" (fun () ->
      let st = Term.create () in
      let mode = Unify.inspect st in
      let call n last =
        List.init n (fun i -> Term.EProj (i, if i + 1 = n then last else 0))
      in
      let a = call 3 0 and b = call 3 1 and c = call 3 0 in
      let hit = Unify.probe_spines in
      assert_eq ~expected:false (hit st mode a b);
      let before = st.fuel in
      for _ = 1 to 2 do
        assert_eq ~expected:false (hit st mode a c)
      done;
      equal_int ~expected:before st.fuel;
      assert_eq ~expected:false (hit st mode a b);
      for _ = 1 to 4 do
        assert_eq ~expected:false (hit st mode a c)
      done;
      assert_eq ~expected:true (hit st mode a c);
      assert_eq ~expected:false (hit st mode a b);
      assert_eq ~expected:true (hit st Unify.Read a c);
      assert_eq ~expected:true (hit st Unify.Solve a c);
      assert_eq ~expected:true (hit st (Unify.inspect st) a c);
      for _ = 1 to 2 do
        assert_eq ~expected:false (hit st mode a c)
      done;
      assert_eq ~expected:true (hit st mode a c));
  it "should bound the delay and propagate exhaustion on resampling" (fun () ->
      let st = Term.create () in
      let mode = Unify.inspect st in
      let spine n = List.init n (fun i -> Term.EProj (i, 0)) in
      let a = spine 65 and b = spine 65 in
      for i = 0 to 6 do
        let before = st.fuel in
        assert_eq ~expected:false (Unify.probe_spines st mode a b);
        equal_int ~expected:64 (before - st.fuel);
        for _ = 1 to min 255 (64 lsl i) do
          assert_eq ~expected:false (Unify.probe_spines st mode a b)
        done;
        equal_int ~expected:64 (before - st.fuel)
      done;
      st.fuel <- 0;
      match Unify.probe_spines st mode a b with
      | exception Term.Resource_exhausted Term.Steps -> ()
      | _ -> fail "expected step exhaustion");
  it "should still reject different arguments during a probe delay" (fun () ->
      let st = Term.create () in
      let mode = Unify.inspect st in
      let left = Term.spine_of [ variable 0 ]
      and right = Term.spine_of [ variable 1 ] in
      let id =
        Term.add_global st ~name:"A" ~type_:set ~type_value:set_value Term.Axiom
      in
      assert_eq ~expected:false (Unify.probe_spines st mode left right);
      match Unify.unify_stuck_spines st mode 2 id left right with
      | exception Term.Mismatch -> ()
      | _ -> fail "a bypass must compare the arguments");
  it "should find the arguments that upstream polarity makes nonvariant"
    (fun () ->
      let st = Term.create () in
      let nat, _, _ = naturals st in
      let constructor, _, _ = pair st ~irrelevant:false in
      let record = (Term.constructor_info st constructor).Term.datatype in
      let n = Term.Def nat in
      let rec arrows count =
        if count = 0 then n
        else Term.Pi (Term.explicit "x", n, arrows (count - 1))
      in
      let nonvariant ?(type_ = arrows 2) tree =
        let id =
          Term.add_global st ~name:"f" ~type_ ~type_value:(eval st [] type_)
            (Term.Function
               {
                 Term.tree = Some tree;
                 Term.constant = None;
                 Term.builtin = None;
               })
        in
        Unify.nonvariant_arguments st id
      in
      let split data branches =
        Term.Split { slot = 0; data; branches; index_refinements = None }
      in
      (* Uses under binders, a projection, and a sort count; a bound
         variable does not. *)
      equal_int ~expected:0b1000
        (nonvariant ~type_:(arrows 4)
           (Term.Bind
              (Term.Bind
                 (Term.Bind
                    (Term.Bind
                       (Term.Body
                          (Term.Lam
                             ( Term.explicit "y",
                               Term.Pi
                                 ( Term.explicit "z",
                                   Term.Var 2,
                                   Term.Proj
                                     ( Term.App
                                         ( Term.App (Term.Var 0, Term.Var 4),
                                           Term.Sort
                                             (Term.Universe (Term.Var 5)) ),
                                       0,
                                       0 ) ) ))))))));
      (* A match uses its argument; a split field uses the argument it came
         from. Matching an eta record alone does not. *)
      equal_int ~expected:0b10
        (nonvariant
           (Term.Bind
              (Term.Bind
                 (split nat
                    [: None; Some (1, Term.Body (Term.Lit (Term.Nat 0))) :]))));
      equal_int ~expected:0b10
        (nonvariant
           (Term.Bind
              (Term.Bind (split record [: Some (2, Term.Body (Term.Var 0)) :]))));
      equal_int ~expected:0b11
        (nonvariant
           (Term.Bind
              (Term.Bind
                 (split record
                    [: Some (2, Term.Body (Term.Lit (Term.Nat 0))) :]))));
      equal_int ~expected:0b1
        (nonvariant
           (Term.Bind
              (Term.Bind
                 (Term.Split_literal
                    {
                      slot = 1;
                      cases = [: (Term.Nat 0, Term.Body (Term.Var 0)) :];
                      fallback = Term.Body (Term.Lit (Term.Nat 1));
                    }))));
      (* A computed value uses what it mentions when it is used. *)
      equal_int ~expected:0b10
        (nonvariant
           (Term.Bind
              (Term.Bind (Term.Bound (Term.Var 1, Term.Body (Term.Var 0))))));
      (* Copatterns use every argument, and without a reachable clause or
         past the end of the type nothing is skipped. *)
      equal_int ~expected:0
        (nonvariant (Term.Bind (Term.Copattern { record; fields = [::] })));
      equal_int ~expected:0 (nonvariant (Term.Bind Term.Unreachable));
      equal_int ~expected:0
        (nonvariant ~type_:n (Term.Bind (Term.Body (Term.Lit (Term.Nat 0)))));
      equal_int ~expected:0 (nonvariant (Term.Bind (Term.Body (Term.Var 3))));
      (* Upstream [dependentPolarity]: the result or a used argument's type
         may need an unused argument; a skipped argument's type may not. *)
      let dependent = Term.App (Term.Def nat, Term.Var 0) in
      equal_int ~expected:0
        (nonvariant
           ~type_:
             (Term.Pi
                ( Term.explicit "a",
                  n,
                  Term.Pi
                    (Term.explicit "b", n, Term.App (Term.Def nat, Term.Var 1))
                ))
           (Term.Bind (Term.Bind (Term.Body (Term.Var 0)))));
      equal_int ~expected:0
        (nonvariant
           ~type_:
             (Term.Pi
                (Term.explicit "a", n, Term.Pi (Term.explicit "b", dependent, n)))
           (Term.Bind (Term.Bind (Term.Body (Term.Var 0)))));
      equal_int ~expected:0b11
        (nonvariant
           ~type_:
             (Term.Pi
                (Term.explicit "a", n, Term.Pi (Term.explicit "b", dependent, n)))
           (Term.Bind (Term.Bind (Term.Body (Term.Lit (Term.Nat 0)))))));
  it "should expose only visible aliases when computing argument polarity"
    (fun () ->
      let st = Term.create () in
      let define name type_ tree =
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (Term.Function
             {
               Term.tree = Some tree;
               Term.constant = None;
               Term.builtin = None;
             })
      in
      let arrow =
        define "Arrow" set (Term.Body (Term.Pi (Term.explicit "X", set, set)))
      in
      let alias = define "Alias" set (Term.Body (Term.Def arrow)) in
      let id =
        define "constant"
          (Term.Pi (Term.explicit "A", set, Term.Def alias))
          (Term.Bind (Term.Bind (Term.Body (Term.Var 1))))
      in
      equal_int ~expected:0b10 (Unify.nonvariant_arguments st id);
      equal_int ~expected:0 (Term.depth st);
      let limited = Term.fork st ~fuel:2 in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Unify.nonvariant_arguments limited id));
      (Term.global st arrow).Term.sealed <- true;
      equal_int ~expected:0 (Unify.nonvariant_arguments st id));
  it "should track domain and result dependencies through applied aliases"
    (fun () ->
      let st = Term.create () in
      let define name type_ tree =
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (Term.Function
             {
               Term.tree = Some tree;
               Term.constant = None;
               Term.builtin = None;
             })
      in
      let pi name body = Term.Pi (Term.explicit name, set, body) in
      (* Arrow X Y = Y → X. Under A and B, Arrow B A therefore
         needs B for its result and A only if the last argument is used. *)
      let arrow =
        define "Arrow"
          (pi "X" (pi "Y" set))
          (Term.Bind
             (Term.Bind
                (Term.Body (Term.Pi (Term.explicit "y", Term.Var 0, Term.Var 2)))))
      in
      let mask application result =
        let id =
          define "f"
            (pi "A" (pi "B" application))
            (Term.Bind (Term.Bind (Term.Bind (Term.Body result))))
        in
        Unify.nonvariant_arguments st id
      in
      let partial = Term.App (Term.Def arrow, Term.Var 0) in
      let applied = Term.App (partial, Term.Var 1) in
      equal_int ~expected:0b101 (mask applied (Term.Lit (Term.Nat 0)));
      equal_int ~expected:0 (mask applied (Term.Var 0));
      equal_int ~expected:0b001
        (mask (Term.App (partial, Term.Var 0)) (Term.Var 0));
      let lambda =
        define "Endo" (pi "X" set)
          (Term.Body
             (Term.Lam
                ( Term.explicit "X",
                  Term.App (Term.App (Term.Def arrow, Term.Var 0), Term.Var 0)
                )))
      in
      equal_int ~expected:0b001
        (mask (Term.App (Term.Def lambda, Term.Var 0)) (Term.Var 0));
      equal_int ~expected:0 (mask partial (Term.Lit (Term.Nat 0)));
      equal_int ~expected:0
        (mask (Term.App (applied, Term.Var 0)) (Term.Lit (Term.Nat 0)));
      (Term.global st arrow).Term.sealed <- true;
      equal_int ~expected:0 (mask applied (Term.Lit (Term.Nat 0))));
  it "should compare stuck calls on a frozen metavariable by their arguments"
    (fun () ->
      (* A generalized variable becomes a bound variable, so [m + ?k] and
         [m + n] are stuck on it for good, as in Agda 2.8.0. *)
      let st = Term.create () in
      let nat, _, suc = naturals st in
      let plus = addition st ~name:"plus" ~builtin:None nat suc in
      let frozen = Term.fresh_meta st and meta = Term.fresh_meta st in
      Term.freeze_meta st frozen;
      Unify.equate st 1
        (plus
           (Term.VFlex (frozen, []))
           (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 0 } ])))
        (plus (Term.VFlex (frozen, [])) (variable 0));
      require (Term.meta_solved st meta) "the blocked calls were not compared";
      assert_eq ~expected:[] (Term.postponed st));
  it "should keep a stuck primitive argument because it can be matched"
    (fun () ->
      (* Upstream binds the natural number builtins as primitives. Agda
         2.8.0 leaves [?m (n + d) = t] unsolved instead of pruning. *)
      let check builtin ~expected =
        let st = Term.create () in
        let nat, _, suc = naturals st in
        let plus = addition st ~name:"_+_" ~builtin nat suc in
        let sum = plus (variable 0) (variable 1) and result = variable 2 in
        let meta = Term.fresh_meta st in
        let left =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = sum };
                Term.EApp { Term.operand_raw = result };
              ] )
        in
        Unify.equate st 3 left result;
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Term.meta_solved st meta);
        assert_eq ~expected (Term.postponed st = [])
      in
      check None ~expected:true;
      check (Some Term.Nat_plus) ~expected:false);
  it
    "should preserve finally stuck arguments whose heads all occur in the \
     result" (fun () ->
      let st = Term.create () in
      let select, _ = selection ~result_type:(fun id -> Term.Def id) st in
      let stuck = select (variable 0) (variable 1) in
      let meta = Term.fresh_meta st in
      Unify.equate st 2
        (Term.VFlex (meta, [ Term.EApp { Term.operand_raw = stuck } ]))
        stuck;
      require
        (not (Term.meta_solved st meta))
        "a mentioned argument was removed";
      equal_int ~expected:1 (List.length (Term.postponed st)));
  it "should preserve dependencies when a neighbour may still reduce" (fun () ->
      let st = Term.create () in
      let select, chosen = selection ~result_type:(fun id -> Term.Def id) st in
      let input = variable 0 and result = variable 1 in
      let stuck = select input input in
      let waits = select (Term.VFlex (Term.fresh_meta st, [])) input in
      let check neighbour =
        let meta = Term.fresh_meta st in
        let left =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = stuck };
                Term.EApp { Term.operand_raw = neighbour };
                Term.EApp { Term.operand_raw = result };
              ] )
        in
        Unify.equate st 2 left result;
        require
          (not (Term.meta_solved st meta))
          "a matchable neighbour was ignored"
      in
      check chosen;
      check waits;
      equal_int ~expected:2 (List.length (Term.postponed st)));
  it "should prune a projection of a finally stuck call" (fun () ->
      (* Agda 2.8.0 solves [cong _ e] for [e : value (select x y) ≡ …]. *)
      let st = Term.create () in
      let constructor, field, _ = pair st ~irrelevant:false in
      let record = (Term.constructor_info st constructor).Term.datatype in
      (Term.datatype_info st record).Term.eta <- false;
      let select, _ = selection ~result_type:(fun _ -> Term.Def record) st in
      let projected =
        Eval.project st (select (variable 0) (variable 1)) 0 field
      in
      let result = variable 2 and meta = Term.fresh_meta st in
      Unify.equate st 3
        (Term.VFlex
           ( meta,
             [
               Term.EApp { Term.operand_raw = projected };
               Term.EApp { Term.operand_raw = result };
             ] ))
        result;
      assert_eq ~expected:None (Unify.retry st);
      require (Term.meta_solved st meta) "the projected call kept its argument";
      assert_eq ~expected:[] (Term.postponed st));
  it "should infer a datatype and keep its parameter in scope" (fun () ->
      let st = Term.create () in
      let pair = datatype_family st in
      let scope = variable 0 and later = variable 1 in
      let inferred_type =
        Term.VFlex
          (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = scope } ])
      in
      let parameter =
        Term.VFlex
          ( Term.fresh_meta st,
            [
              Term.EApp { Term.operand_raw = later };
              Term.EApp { Term.operand_raw = scope };
            ] )
      in
      let found =
        Term.VDef
          ( pair,
            [
              Term.EApp { Term.operand_raw = scope };
              Term.EApp { Term.operand_raw = parameter };
            ] )
      in
      require
        (Unify.try_equate st 2 inferred_type found)
        "the type stayed blocked";
      Unify.equate st 2 parameter scope;
      require
        (Unify.convertible st 2 inferred_type
           (Term.VDef
              ( pair,
                [
                  Term.EApp { Term.operand_raw = scope };
                  Term.EApp { Term.operand_raw = scope };
                ] )))
        "the inferred type was not updated with its parameter");
  it "should restrict a successor under addition stuck on a variable" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let datatype, _, suc = naturals st in
      let add =
        addition st ~name:"_+_" ~builtin:(Some Term.Nat_plus) datatype suc
      in
      let m = variable 0 and later = variable 1 in
      let inferred =
        Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = m } ])
      in
      let argument =
        Term.VFlex
          ( Term.fresh_meta st,
            [
              Term.EApp { Term.operand_raw = later };
              Term.EApp { Term.operand_raw = m };
            ] )
      in
      let sum left value =
        add left (Term.VCon (suc, [ { Term.operand_raw = value } ]))
      in
      let prefix =
        Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = m } ])
      in
      Unify.equate st 2 inferred (sum prefix argument);
      assert_eq ~expected:3 (Term.meta_count st);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 2 prefix m;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:false (Unify.try_equate st 2 argument later);
      assert_eq ~expected:true (Unify.try_equate st 2 argument m);
      assert_eq ~expected:true (Unify.convertible st 2 inferred (sum m m)));
  it "should restrict the scope of an argument under a rigid variable"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let f = variable 0 and x = variable 1 and later = variable 2 in
      let inferred =
        Term.VFlex
          ( Term.fresh_meta st,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = f };
            ] )
      in
      let argument =
        Term.VFlex
          ( Term.fresh_meta st,
            [
              Term.EApp { Term.operand_raw = later };
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = f };
            ] )
      in
      let apply value =
        Term.VRigid
          ( 0,
            [
              Term.EApp { Term.operand_raw = value };
              Term.EApp { Term.operand_raw = x };
            ] )
      in
      assert_eq ~expected:true (Unify.try_equate st 3 inferred (apply argument));
      assert_eq ~expected:false (Unify.try_equate st 3 argument later);
      assert_eq ~expected:true (Unify.try_equate st 3 argument x);
      assert_eq ~expected:true (Unify.convertible st 3 inferred (apply x));
      assert_eq ~expected:[] (Term.postponed st));
  it "should not restrict arguments under an unavailable or projected head"
    (fun () ->
      let check head spine =
        let st = Term.create ~max_steps:4096 () in
        let f = variable 0 and later = variable 1 in
        let meta = Term.fresh_meta st in
        let argument =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = later };
                Term.EApp { Term.operand_raw = f };
              ] )
        in
        let inferred =
          Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = f } ])
        in
        Unify.equate st 2 inferred
          (Term.VRigid (head, Term.EApp { Term.operand_raw = argument } :: spine));
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:2 (Term.meta_count st);
        equal_int ~expected:1 (List.length (Term.postponed st))
      in
      check 1 [];
      check 0 [ Term.EProj (0, 0) ]);
  it "should prune a sort's level metavariable of a variable out of scope"
    (fun () ->
      (* As upstream's occurs check: [?B x = Set (?l x a)] drops [a]. *)
      let x = variable 0 and a = variable 1 in
      let check ?(frozen = false) sort =
        let st = Term.create ~max_steps:4096 () in
        let typed = Term.fresh_meta st and level = Term.fresh_meta st in
        if frozen then Term.freeze_meta st typed;
        let inner =
          Term.VFlex
            ( level,
              [
                Term.EApp { Term.operand_raw = a };
                Term.EApp { Term.operand_raw = x };
              ] )
        in
        let value = Term.VSort (sort inner) in
        let solved =
          Unify.try_equate st 2
            (Term.VFlex (typed, [ Term.EApp { Term.operand_raw = x } ]))
            value
        in
        (solved, Term.meta_count st)
      in
      let universe inner = Term.VUniverse inner in
      assert_eq ~expected:(true, 3) (check universe);
      assert_eq ~expected:(true, 3)
        (check (fun inner -> Term.VProposition inner));
      assert_eq ~expected:(true, 3)
        (check (fun inner -> Term.VUniverse (Term.VLevel (1, [ (inner, 0) ]))));
      (* A frozen metavariable stands for a variable and keeps waiting. *)
      assert_eq ~expected:(false, 2) (check ~frozen:true universe));
  it "should restrict a raised level to the context of an outer universe"
    (fun () ->
      let check ?(frozen = false) ?(rigid = 0) ?(reverse = false) ?(shift = 1)
          ~expected () =
        let st = Term.create ~max_steps:4096 () in
        let outside = Term.fresh_meta st and inside = Term.fresh_meta st in
        if frozen then Term.freeze_meta st inside;
        let a = variable 0 in
        let level =
          Term.VFlex
            ( inside,
              [
                Term.EApp { Term.operand_raw = variable 1 };
                Term.EApp { Term.operand_raw = a };
              ] )
        in
        let outer =
          Term.VFlex (outside, [ Term.EApp { Term.operand_raw = a } ])
        in
        let atoms = [ (variable rigid, 0); (level, shift) ] in
        let maximum =
          Term.VLevel (0, if reverse then List.rev atoms else atoms)
        in
        assert_eq ~expected (Unify.try_equate st 2 outer maximum);
        assert_eq ~expected (Term.meta_solved st outside);
        assert_eq ~expected (Term.meta_solved st inside);
        if expected then (
          assert_eq ~expected:true (Unify.try_equate st 2 level Term.zero_level);
          assert_eq ~expected:true
            (Unify.convertible st 2 outer
               (Eval.level_maximum st a
                  (Eval.level_successor st Term.zero_level))));
        assert_eq ~expected:[] (Term.postponed st)
      in
      check ~expected:true ();
      check ~reverse:true ~expected:true ();
      check ~frozen:true ~expected:false ();
      check ~rigid:1 ~expected:false ();
      check ~shift:0 ~expected:false ());
  it "should retain a lambda binder when restricting a datatype argument"
    (fun () ->
      let check ~frozen =
        let st = Term.create ~max_steps:4096 () in
        let pair = datatype_family st in
        let type_ =
          Term.Pi
            ( Term.explicit "A",
              set,
              Term.Pi
                ( Term.explicit "family",
                  Term.Pi (Term.explicit "B", set, set),
                  set ) )
        in
        let shape =
          Term.add_global st ~name:"Shape" ~type_ ~type_value:(eval st [] type_)
            (Term.Datatype
               { (Term.datatype_info st pair) with Term.constructors = [||] })
        in
        let x = variable 0 and outside = variable 1 in
        let inferred = Term.fresh_meta st and family = Term.fresh_meta st in
        if frozen then Term.freeze_meta st family;
        let inferred =
          Term.VFlex (inferred, [ Term.EApp { Term.operand_raw = x } ])
        in
        let binder = Term.explicit "B" in
        let lambda =
          eval st
            [ x; outside; Term.VFlex (family, []) ]
            (Term.Lam
               ( binder,
                 Term.App
                   ( Term.App (Term.App (Term.Var 3, Term.Var 1), Term.Var 2),
                     Term.Var 0 ) ))
        in
        let expected =
          Term.VDef
            ( shape,
              [
                Term.EApp { Term.operand_raw = lambda };
                Term.EApp { Term.operand_raw = x };
              ] )
        in
        if frozen then (
          Unify.equate st 2 inferred expected;
          assert_eq ~expected:false (Term.meta_solved st family);
          equal_int ~expected:2 (Term.meta_count st);
          equal_int ~expected:1 (List.length (Term.postponed st)))
        else (
          assert_eq ~expected:true (Unify.try_equate st 2 inferred expected);
          let input =
            Term.VFlex
              ( family,
                [
                  Term.EApp { Term.operand_raw = variable 2 };
                  Term.EApp { Term.operand_raw = outside };
                  Term.EApp { Term.operand_raw = x };
                ] )
          in
          assert_eq ~expected:true (Unify.try_equate st 3 input (variable 2));
          let identity = eval st [] (Term.Lam (binder, Term.Var 0)) in
          let shape_of_identity =
            Term.VDef
              ( shape,
                [
                  Term.EApp { Term.operand_raw = identity };
                  Term.EApp { Term.operand_raw = x };
                ] )
          in
          assert_eq ~expected:true
            (Unify.convertible st 2 inferred shape_of_identity);
          assert_eq ~expected:[] (Term.postponed st))
      in
      check ~frozen:false;
      check ~frozen:true);
  it "should restore a pruned datatype argument after a failed trial" (fun () ->
      let st = Term.create () in
      let pair = datatype_family st in
      let later = variable 0 in
      let inferred_type = Term.VFlex (Term.fresh_meta st, []) in
      let param = Term.fresh_meta st in
      let found =
        Term.VDef
          ( pair,
            [
              Term.EApp
                {
                  Term.operand_raw =
                    Term.VFlex
                      (param, [ Term.EApp { Term.operand_raw = later } ]);
                };
              Term.EApp { Term.operand_raw = later };
            ] )
      in
      require
        (not (Unify.try_equate st 1 inferred_type found))
        "a rigid variable escaped the scope";
      require (not (Term.meta_solved st param)) "the trial changed an argument";
      equal_int ~expected:2 (Term.meta_count st);
      require (Term.postponed st = []) "the trial left a postponed equation");
  it "should preserve a datatype argument when its spine can be matched"
    (fun () ->
      let st = Term.create () in
      let pair = datatype_family st in
      let _, chosen = selection st in
      let later = variable 0 in
      let inferred_type = Term.VFlex (Term.fresh_meta st, []) in
      let param = Term.fresh_meta st in
      let found =
        Term.VDef
          ( pair,
            [
              Term.EApp
                {
                  Term.operand_raw =
                    Term.VFlex
                      ( param,
                        [
                          Term.EApp { Term.operand_raw = chosen };
                          Term.EApp { Term.operand_raw = later };
                        ] );
                };
              Term.EApp { Term.operand_raw = set_value };
            ] )
      in
      Unify.equate st 1 inferred_type found;
      require
        (not (Term.meta_solved st param))
        "a matchable argument was pruned";
      equal_int ~expected:1 (List.length (Term.postponed st)));
  it "should ensure that two metavariables are solved from either side"
    (fun () ->
      let st = Term.create () in
      let narrow = Term.fresh_meta st in
      let wide = Term.fresh_meta st in
      let x = variable 0 in
      let y = variable 1 in
      (* ?narrow y =?= ?wide x y: only ?wide can hold the other side. *)
      Unify.equate st 2
        (Term.VFlex (narrow, [ Term.EApp { Term.operand_raw = y } ]))
        (Term.VFlex
           ( wide,
             [
               Term.EApp { Term.operand_raw = y };
               Term.EApp { Term.operand_raw = x };
             ] ));
      require (Term.meta_solved st wide) "the wider metavariable was not solved";
      require
        (not (Term.meta_solved st narrow))
        "the narrower metavariable was solved";
      let st = Term.create () in
      let narrow = Term.fresh_meta st in
      let wide = Term.fresh_meta st in
      Unify.equate st 2
        (Term.VFlex
           ( wide,
             [
               Term.EApp { Term.operand_raw = y };
               Term.EApp { Term.operand_raw = x };
             ] ))
        (Term.VFlex (narrow, [ Term.EApp { Term.operand_raw = y } ]));
      require (Term.meta_solved st wide) "the order of the sides mattered");
  it "should ensure that conversion does not solve metavariables" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      require
        (not (Unify.convertible st 0 (Term.VFlex (meta, [])) set_value))
        "an unsolved metavariable is convertible with a sort";
      require
        (not (Term.meta_solved st meta))
        "a conversion test solved a metavariable";
      require
        (Unify.convertible st 0 set_value set_value)
        "a sort differs from itself";
      mismatch (fun () ->
          Unify.equate st 0 set_value (eval st [] (Term.Def Term.level_type))));
  it "should solve a kept metavariable when only its scope admits the equation"
    (fun () ->
      let check reverse =
        let st = Term.create () in
        let wide = Term.fresh_meta st and narrow = Term.fresh_meta st in
        Term.keep_meta st wide;
        let x = variable 0 and y = variable 1 in
        let wide_call =
          Term.VFlex
            ( wide,
              [
                Term.EApp { Term.operand_raw = y };
                Term.EApp { Term.operand_raw = x };
              ] )
        in
        let narrow_call =
          Term.VFlex (narrow, [ Term.EApp { Term.operand_raw = y } ])
        in
        if reverse then Unify.equate st 2 narrow_call wide_call
        else Unify.equate st 2 wide_call narrow_call;
        assert_eq ~expected:true (Unify.convertible st 2 wide_call narrow_call);
        assert_eq ~expected:false (Term.meta_solved st narrow);
        assert_eq ~expected:[] (Term.postponed st)
      in
      check false;
      check true;
      let st = Term.create () in
      let left = Term.fresh_meta st and right = Term.fresh_meta st in
      Term.freeze_meta st left;
      Term.freeze_meta st right;
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 0
           (Term.VFlex (left, []))
           (Term.VFlex (right, []))));
  it "should ensure that functions are equal up to eta" (fun () ->
      let st = Term.create () in
      let f = variable 0 in
      let expanded =
        eval st [ f ]
          (Term.Lam (Term.explicit "x", Term.App (Term.Var 1, Term.Var 0)))
      in
      require
        (Unify.convertible st 1 expanded f)
        "eta expansion changed a function";
      require (Unify.convertible st 1 f expanded) "eta is not symmetric";
      require
        (not (Unify.convertible st 2 f (variable 1)))
        "distinct variables are equal";
      let hidden =
        { (Term.explicit "x") with Term.visibility = Term.Implicit }
      in
      mismatch (fun () ->
          Unify.equate st 0
            (eval st [] (Term.Pi (Term.explicit "x", set, set)))
            (eval st [] (Term.Pi (hidden, set, set))));
      let irrelevant = { (Term.explicit "x") with Term.irrelevant = true } in
      mismatch (fun () ->
          Unify.equate st 0
            (eval st [] (Term.Pi (Term.explicit "x", set, set)))
            (eval st [] (Term.Pi (irrelevant, set, set)))));
  it "should distinguish which variable a nested function returns" (fun () ->
      let st = Term.create () in
      let lambda index =
        eval st []
          (Term.Lam
             (Term.explicit "x", Term.Lam (Term.explicit "y", Term.Var index)))
      in
      assert_eq ~expected:true (Unify.convertible st 0 (lambda 1) (lambda 1));
      assert_eq ~expected:false (Unify.convertible st 0 (lambda 1) (lambda 0)));
  it "should ensure that records are equal up to eta and irrelevance" (fun () ->
      (* p = (fst p , snd p), and nothing else. *)
      let st = Term.create () in
      let constructor, first, second = pair st ~irrelevant:false in
      let p = variable 0 in
      let projected field projection =
        Term.VRigid (0, [ Term.EProj (field, projection) ])
      in
      Unify.equate st 1
        (Term.VCon
           ( constructor,
             [
               { Term.operand_raw = projected 1 second };
               { Term.operand_raw = projected 0 first };
             ] ))
        p;
      Unify.equate st 1 p
        (Term.VCon
           ( constructor,
             [
               { Term.operand_raw = projected 1 second };
               { Term.operand_raw = projected 0 first };
             ] ));
      mismatch (fun () ->
          Unify.equate st 1
            (Term.VCon
               ( constructor,
                 [
                   { Term.operand_raw = set_value };
                   { Term.operand_raw = projected 0 first };
                 ] ))
            p);
      (* An irrelevant field is the same whatever it holds. *)
      let st = Term.create () in
      let constructor, first, _ = pair st ~irrelevant:true in
      Unify.equate st 1
        (Term.VCon
           ( constructor,
             [
               { Term.operand_raw = set_value };
               { Term.operand_raw = projected 0 first };
             ] ))
        p;
      Unify.equate st 1 p
        (Term.VCon
           ( constructor,
             [
               { Term.operand_raw = Term.VDef (Term.erased, []) };
               { Term.operand_raw = projected 0 first };
             ] ));
      mismatch (fun () ->
          Unify.equate st 1
            (Term.VCon
               ( constructor,
                 [
                   { Term.operand_raw = Term.VDef (Term.erased, []) };
                   { Term.operand_raw = set_value };
                 ] ))
            p));
  it "should require a known argument type for unit eta" (fun () ->
      let st = Term.create () in
      let record, _ = unit_record st in
      let unit = Term.datatype_info st record in
      let family_type = Term.Pi (Term.explicit "x", Term.Def record, set) in
      let family =
        Term.add_global st ~name:"Family" ~type_:family_type
          ~type_value:(eval st [] family_type)
          (Term.Datatype
             {
               unit with
               Term.record = false;
               Term.eta = false;
               Term.constructors = [||];
               Term.indices = 1;
             })
      in
      let x = variable 0 and y = variable 1 in
      let at arg =
        Term.VDef (family, [ Term.EApp { Term.operand_raw = arg } ])
      in
      mismatch (fun () -> Unify.equate st 2 x y);
      mismatch (fun () ->
          Unify.equate_types st ~variable_type:no_variable_type 2 x y);
      mismatch (fun () -> Unify.equate st 2 (at x) (at y));
      Unify.equate_types st ~variable_type:no_variable_type 2 (at x) (at y);
      let point =
        Term.add_global st ~name:"point" ~type_:(Term.Def record)
          ~type_value:(Term.VDef (record, []))
          Term.Axiom
      in
      let neutral = Term.VDef (point, []) in
      let compare a b =
        Unify.equate_types st ~variable_type:no_variable_type 2 (at a) (at b)
      in
      compare neutral x;
      compare y neutral;
      mismatch (fun () -> Unify.equate st 2 x neutral);
      unit.Term.eta <- false;
      mismatch (fun () -> compare neutral x);
      mismatch (fun () ->
          Unify.equate_types st ~variable_type:no_variable_type 2 (at x) (at y)));
  it "should use the telescope of an in-scope local type family" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let unit, _ = unit_record st in
      let family result =
        eval st [] (Term.Pi (Term.explicit "u", Term.Def unit, result))
      in
      let at head arg =
        Term.VRigid (head, [ Term.EApp { Term.operand_raw = variable arg } ])
      in
      let compare variable_type head =
        Unify.equate_types st ~variable_type 3 (at head 1) (at head 2)
      in
      compare (fun _ -> family set) 0;
      mismatch (fun () -> compare no_variable_type 3);
      mismatch (fun () -> compare no_variable_type (-1));
      mismatch (fun () -> compare (fun _ -> family (Term.Def unit)) 0);
      equal_int ~expected:0 (Term.depth st));
  it "should compare applications of one head at its domains" (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let unit, _ = unit_record st in
      let nat, _, _ = naturals st in
      let erased = { (Term.explicit "e") with Term.irrelevant = true } in
      (* Slot 0 is [g : ⊤ → .ℕ → ℕ → ℕ]; slots 1 and 2 are of type ⊤. *)
      let head_type =
        Term.Pi
          ( Term.explicit "u",
            Term.Def unit,
            Term.Pi
              ( erased,
                Term.Def nat,
                Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat) ) )
      in
      let variable_type slot =
        if slot = 0 then eval st [] head_type else Term.VDef (unit, [])
      in
      let nat_value = Term.VDef (nat, []) in
      let compare left right =
        Unify.equate_argument st ~variable_type 3 nat_value left right
      in
      (* A spine lists the last argument first. *)
      let g u e n =
        Term.VRigid
          ( 0,
            [
              Term.EApp { Term.operand_raw = n };
              Term.EApp { Term.operand_raw = e };
              Term.EApp { Term.operand_raw = u };
            ] )
      in
      let zero = Term.VLit (Term.Nat 0) and one = Term.VLit (Term.Nat 1) in
      compare (g (variable 1) zero zero) (g (variable 2) one zero);
      equal_int ~expected:0 (Term.depth st);
      mismatch (fun () ->
          compare (g (variable 1) zero zero) (g (variable 2) zero one));
      mismatch (fun () ->
          compare
            (Term.VRigid (0, [ Term.EApp { Term.operand_raw = variable 1 } ]))
            (g (variable 2) zero one));
      mismatch (fun () ->
          Unify.equate_argument st
            ~variable_type:(fun _ -> nat_value)
            3 nat_value
            (Term.VRigid (0, [ Term.EApp { Term.operand_raw = zero } ]))
            (Term.VRigid (0, [ Term.EApp { Term.operand_raw = one } ])));
      (* A definition's arguments are compared at its own type. *)
      let p =
        Term.add_global st ~name:"p"
          ~type_:(Term.Pi (Term.explicit "u", Term.Def unit, Term.Def nat))
          ~type_value:
            (eval st []
               (Term.Pi (Term.explicit "u", Term.Def unit, Term.Def nat)))
          Term.Axiom
      in
      let call blocker argument =
        if blocker = Term.rigid then
          Term.VDef (p, [ Term.EApp { Term.operand_raw = argument } ])
        else
          Term.VBlocked
            (p, [ Term.EApp { Term.operand_raw = argument } ], blocker)
      in
      compare (call Term.rigid (variable 1)) (call Term.rigid (variable 2));
      compare
        (Term.VBlocked
           (p, [ Term.EApp { Term.operand_raw = variable 1 } ], Term.rigid))
        (Term.VBlocked
           (p, [ Term.EApp { Term.operand_raw = variable 2 } ], Term.rigid));
      (* A call blocked on a metavariable may still reduce. *)
      let blocker = Term.fresh_meta st in
      mismatch (fun () ->
          compare (call blocker (variable 1)) (call blocker (variable 2))));
  it "should retry an equation of one global head at the head's type" (fun () ->
      (* As upstream, which retries a postponed equation at its type: once
         [H _n y = H _n z] reduces to [p y = p z], the arguments are
         compared at [p]'s domain [⊤]. Slots 1 and 2 are of type [⊤]. *)
      let st = Term.create ~max_steps:4096 () in
      let unit, _ = unit_record st in
      let nat, _, _ = naturals st in
      let axiom name domain =
        let type_ = Term.Pi (Term.explicit "u", domain, Term.Def nat) in
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          Term.Axiom
      in
      let p = axiom "p" (Term.Def unit) and q = axiom "q" (Term.Def nat) in
      let postpone left right =
        st.Term.postponed <-
          [
            {
              Term.level = 3;
              Term.left;
              Term.right;
              Term.origin = 0;
              Term.inversion = 0;
              Term.arguments = 0;
              Term.guarded = false;
            };
          ]
      in
      let call head argument =
        Term.VDef (head, [ Term.EApp { Term.operand_raw = argument } ])
      in
      postpone (call p (variable 1)) (call p (variable 2));
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () -> Unify.wake st));
      assert_eq ~expected:None (Unify.retry st);
      postpone
        (Term.VBlocked
           (p, [ Term.EApp { Term.operand_raw = variable 1 } ], Term.rigid))
        (Term.VBlocked
           (p, [ Term.EApp { Term.operand_raw = variable 2 } ], Term.rigid));
      assert_eq ~expected:None (Unify.retry st);
      (* Arguments of a type with more than one value still differ. *)
      postpone
        (call q (Term.VLit (Term.Nat 0)))
        (call q (Term.VLit (Term.Nat 1)));
      assert_eq ~expected:Unify.Different
        (Unify.trial ~commit:false st (fun () -> Unify.wake st));
      require (Unify.retry st <> None) "a false retried equation was accepted";
      postpone (Term.VDef (p, [])) (Term.VLit (Term.Nat 0));
      require (Unify.retry st <> None) "a false retried equation was accepted");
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
      check (suc (Term.VLit (Term.Nat 2))) 2 false);
  it "should ensure that level equations are inverted" (fun () ->
      let st = Term.create () in
      let a = variable 0 in
      let suc = Eval.level_successor st in
      let meta = Term.fresh_meta st in
      let applied = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = a } ]) in
      Unify.equate st 1 (suc applied) (suc (suc a));
      require
        (Unify.convertible st 1 applied (suc a))
        "a successor was not inverted";
      let meta = Term.fresh_meta st in
      let applied = Term.VFlex (meta, [ Term.EApp { Term.operand_raw = a } ]) in
      (* ?m ⊔ a = lzero forces both to be lzero; a is a variable, so it fails. *)
      mismatch (fun () -> Unify.equate st 1 (suc a) Term.zero_level);
      Unify.equate st 1 applied Term.zero_level;
      require
        (Unify.convertible st 1 applied Term.zero_level)
        "a level was not solved";
      mismatch (fun () -> Unify.equate st 1 a (suc a)));
  it "should keep a level applied to a constructor argument waiting" (fun () ->
      (* A solution could match on the constructor. Agda 2.8.0 leaves
         [?ℓ true a = lsuc a] unsolved; a level under an anonymous arrow
         never takes that argument. *)
      let st = Term.create ~max_steps:4096 () in
      let _, choice = selection st in
      let a = variable 1 in
      let meta = Term.fresh_meta st in
      let goal =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = a };
              Term.EApp { Term.operand_raw = choice };
            ] )
      in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 2 goal (Eval.level_successor st a));
      equal_int ~expected:0 (Term.solved_count st));
  it "should subtract a successor only when every level component admits it"
    (fun () ->
      let st = Term.create () in
      let suc = Eval.level_successor st and join = Eval.level_maximum st in
      let a = variable 0 and b = variable 1 in
      let applied meta =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = b };
              Term.EApp { Term.operand_raw = a };
            ] )
      in
      let expected = join a (suc b) in
      let rhs = join (suc a) (suc (suc b)) in
      let left = applied (Term.fresh_meta st)
      and right = applied (Term.fresh_meta st) in
      Unify.equate st 2 (suc left) rhs;
      Unify.equate st 2 rhs (suc right);
      assert_eq ~expected:true (Unify.convertible st 2 left expected);
      assert_eq ~expected:true (Unify.convertible st 2 right expected);
      let waits lhs rhs =
        assert_eq ~expected:Unify.Waits (Unify.probe_equate st 2 lhs rhs)
      in
      waits (suc (suc (applied (Term.fresh_meta st)))) rhs;
      waits (suc (applied (Term.fresh_meta st))) Term.zero_level;
      waits
        (join (suc (suc Term.zero_level)) (suc (applied (Term.fresh_meta st))))
        rhs);
  it "should retry a shifted level after its rigid head's arguments settle"
    (fun () ->
      let check ~joined ~swapped =
        let st = Term.create () in
        let i = variable 1 and j = variable 2 in
        let meta = Term.fresh_meta st in
        let unknown =
          Term.VFlex
            ( meta,
              [
                Term.EApp { Term.operand_raw = j };
                Term.EApp { Term.operand_raw = i };
              ] )
        in
        let family x =
          let value =
            Term.VRigid
              ( 0,
                [
                  Term.EApp { Term.operand_raw = j };
                  Term.EApp { Term.operand_raw = x };
                ] )
          in
          let raised = Eval.level_successor st value in
          if joined then Eval.level_maximum st i raised else raised
        in
        let lhs = family unknown and rhs = family i in
        assert_eq ~expected:false (Unify.convertible st 3 lhs rhs);
        Unify.equate st 3 lhs rhs;
        equal_int ~expected:1 (List.length (Term.postponed st));
        assert_eq ~expected:false (Term.meta_solved st meta);
        Unify.equate st 3 unknown (if swapped then j else i);
        assert_eq ~expected:swapped (Option.is_some (Unify.retry st));
        assert_eq ~expected:(not swapped) (Unify.convertible st 3 lhs rhs)
      in
      check ~joined:false ~swapped:false;
      check ~joined:false ~swapped:true;
      check ~joined:true ~swapped:false;
      check ~joined:true ~swapped:true);
  it "should compare a maximum whose rigid operands settle to one application"
    (fun () ->
      let st = Term.create ~max_steps:4096 () in
      let i = variable 1 and j = variable 2 in
      let meta = Term.fresh_meta st in
      let hole =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = j };
              Term.EApp { Term.operand_raw = i };
            ] )
      in
      let atom x =
        Term.VRigid
          ( 0,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = i };
            ] )
      in
      let one = atom i in
      let joined = Eval.level_maximum st (atom hole) one in
      let suc = Eval.level_successor st in
      assert_eq ~expected:false (Unify.convertible st 3 joined one);
      Unify.equate st 3 joined one;
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 3 hole i;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:true (Unify.convertible st 3 one joined);
      assert_eq ~expected:true (Unify.convertible st 3 (suc joined) (suc one));
      assert_eq ~expected:false (Unify.convertible st 3 (suc joined) one);
      assert_eq ~expected:false (Unify.convertible st 3 joined (atom j)));
  it "should charge the operands of each repeated level application" (fun () ->
      let st = Term.create ~max_steps:8 () in
      let args =
        List.init 8 (fun i -> Term.EApp { Term.operand_raw = variable (i + 1) })
      in
      let atom = Term.VRigid (0, args) in
      let single = (0, [ (atom, 0) ]) in
      let repeated = (0, [ (atom, 0); (atom, 0) ]) in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Unify.level_equal st 9 single repeated)));
  it "should reject a shifted rigid application with only frozen operands"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      Term.freeze_meta st meta;
      let shifted arg =
        Eval.level_successor st
          (Term.VRigid (0, [ Term.EApp { Term.operand_raw = arg } ]))
      in
      let lhs = shifted (Term.VFlex (meta, []))
      and rhs = shifted (variable 1) in
      assert_eq ~expected:Unify.Different (Unify.probe_equate st 2 lhs rhs);
      assert_eq ~expected:[] (Term.postponed st));
  it "should share a level when opposite bounds meet across binders" (fun () ->
      let st = Term.create () in
      let older = Term.fresh_meta st and younger = Term.fresh_meta st in
      Term.keep_meta st older;
      Term.keep_meta st younger;
      let a = Term.VFlex (older, []) and b = Term.VFlex (younger, []) in
      let join = Eval.level_maximum st in
      let first = join a b and second = join b a in
      Unify.equate st 2 a first;
      equal_int ~expected:1 (List.length (Term.postponed st));
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 3 second b);
      assert_eq ~expected:false (Term.meta_solved st older);
      assert_eq ~expected:false (Term.meta_solved st younger);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 3 second b;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:false (Term.meta_solved st older);
      assert_eq ~expected:true (Term.meta_solved st younger);
      assert_eq ~expected:true (Unify.convertible st 0 a b));
  it "should meet opposite bounds at the same local level across binders"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let at x y =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = x };
            ] )
      in
      let i = variable 0 and j = variable 1 in
      let join = Eval.level_maximum st in
      Unify.equate st 2 i (join (at i j) i);
      assert_eq ~expected:false (Term.meta_solved st meta);
      Unify.equate st 3 (join i (at i j)) (at i j);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:true (Unify.convertible st 2 (at j i) j));
  it "should meet both bounds on a successor across extra binders" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let at x y =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = x };
            ] )
      in
      let i = variable 0 and j = variable 1 in
      let join = Eval.level_maximum st and suc = Eval.level_successor st in
      let m = at i j and bound = suc i in
      Unify.equate st 2 bound (join m bound);
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 3 (join bound m) m);
      assert_eq ~expected:false (Term.meta_solved st meta);
      Unify.equate st 3 (join bound m) m;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert (Unify.convertible st 2 (at j i) (suc j)));
  it "should require the exact reciprocal successor bound" (fun () ->
      let i = variable 0 and j = variable 1 in
      let waits ?(guarded = false) upper lower xs ys =
        let st = Term.create () in
        let meta = Term.fresh_meta st in
        let at args =
          Term.VFlex
            (meta, List.map (fun x -> Term.EApp { Term.operand_raw = x }) args)
        in
        let join = Eval.level_maximum st in
        let upper = upper st and lower = lower st in
        let first = join (at xs) upper in
        if guarded then Unify.postpone_guarded st 2 first upper
        else Unify.equate st 2 first upper;
        Unify.equate st 3 (at ys) (join lower (at ys));
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:2 (List.length (Term.postponed st))
      in
      let suc st = Eval.level_successor st i in
      waits suc (fun _ -> i) [ j; i ] [ j; i ];
      waits suc suc [ j; i ] [ i; j ];
      waits suc suc [ i; i ] [ i; i ];
      waits suc suc [ j ] [ j ];
      waits ~guarded:true suc suc [ j; i ] [ j; i ]);
  it "should respect the parameter position in permuted level bounds" (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let at x y z =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = x };
              Term.EApp { Term.operand_raw = y };
              Term.EApp { Term.operand_raw = z };
            ] )
      in
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let applied = at i k j in
      let join = Eval.level_maximum st in
      Unify.equate st 3 i (join applied i);
      assert_eq ~expected:false (Term.meta_solved st meta);
      Unify.equate st 4 applied (join i applied);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:j (Eval.force st (at j k i)));
  let generalized st =
    let m = Term.fresh_meta st in
    Term.keep_meta st m;
    Term.freeze_meta st m;
    Term.VFlex (m, [])
  in
  it "should project a generalized level across the written binders" (fun () ->
      let st = Term.create () in
      let x = generalized st in
      let y = generalized st in
      let meta = Term.fresh_meta st in
      let at a b =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = a };
              Term.EApp { Term.operand_raw = b };
              Term.EApp { Term.operand_raw = variable 1 };
              Term.EApp { Term.operand_raw = variable 0 };
            ] )
      in
      let applied = at y x and join = Eval.level_maximum st in
      Unify.equate st 2 x (join applied x);
      assert_eq ~expected:false (Term.meta_solved st meta);
      Unify.equate st 3 applied (join x applied);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:(variable 2)
        (Eval.force st (at (variable 3) (variable 2))));
  it "should require matching generalized parameters and distinct local slots"
    (fun () ->
      let i = variable 0 and j = variable 1 in
      let st = Term.create () in
      let x = generalized st in
      let y = generalized st in
      let z = generalized st in
      let waits ?(guarded = false) ?other args =
        let meta = Term.fresh_meta st in
        let at xs =
          Term.VFlex
            (meta, List.map (fun v -> Term.EApp { Term.operand_raw = v }) xs)
        in
        let first = at args
        and second = at (Option.value ~default:args other) in
        let join = Eval.level_maximum st in
        if guarded then Unify.postpone_guarded st 2 x (join x first)
        else Unify.equate st 2 x (join x first);
        Unify.equate st 2 second (join x second);
        assert_eq ~expected:false (Term.meta_solved st meta)
      in
      waits [ y; j; i ];
      waits [ y; y; x; j; i ];
      waits [ x; y; j; i ];
      waits [ y; x; i; i ];
      waits [ y; x; variable 2 ];
      waits ~other:[ z; x; j; i ] [ y; x; j; i ];
      waits ~guarded:true [ y; x; j; i ]);
  it "should leave unrelated or non-pattern level bounds open" (fun () ->
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let waits ~guarded xs ys =
        let st = Term.create () in
        let meta = Term.fresh_meta st in
        let at xs =
          Term.VFlex
            (meta, List.map (fun x -> Term.EApp { Term.operand_raw = x }) xs)
        in
        let join = Eval.level_maximum st in
        let first = at xs and second = at ys in
        if guarded then Unify.postpone_guarded st 3 first (join i first)
        else Unify.equate st 3 first (join i first);
        Unify.equate st 3 i (join second i);
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:2 (List.length (Term.postponed st))
      in
      waits ~guarded:false [ j; i ] [ k; i ];
      waits ~guarded:false [ i; k; j ] [ j; k; i ];
      waits ~guarded:false [ i; k; i ] [ i; k; i ];
      waits ~guarded:false [ j; i; k; j ] [ j; i; k; j ];
      waits ~guarded:false [ i; k; Term.zero_level ] [ i; k; Term.zero_level ];
      waits ~guarded:false [ j; k ] [ j; k ];
      waits ~guarded:true [ i; k; j ] [ i; k; j ];
      waits ~guarded:false [ j; i; i ] [ j; i; i ];
      waits ~guarded:false [ j ] [ j ];
      waits ~guarded:true [ j; i ] [ j; i ]);
  it "should charge the duplicate scan before using permuted bounds" (fun () ->
      let st = Term.create ~max_steps:8 () in
      let i = variable 0 in
      let args =
        List.init 16 (fun slot ->
            Term.EApp { Term.operand_raw = variable slot })
      in
      let meta = Term.fresh_meta st in
      let maximum = Term.VLevel (0, [ (i, 0); (Term.VFlex (meta, args), 0) ]) in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Unify.absorb_level_maximum st 16 i maximum));
      assert_eq ~expected:false (Term.meta_solved st meta);
      assert_eq ~expected:[] (Term.postponed st));
  it "should preserve strict level bounds without inferring equality" (fun () ->
      let st = Term.create () in
      let upper = Term.fresh_meta st and lower = Term.fresh_meta st in
      let a = Term.VFlex (upper, []) and b = Term.VFlex (lower, []) in
      let one = Eval.level_successor st Term.zero_level in
      Unify.equate st 0 a (Eval.level_maximum st a b);
      equal_int ~expected:1 (List.length (Term.postponed st));
      assert_eq ~expected:false (Term.meta_solved st upper);
      assert_eq ~expected:false (Term.meta_solved st lower);
      Unify.equate st 0 a one;
      Unify.equate st 0 b Term.zero_level;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should postpone a level that is its own maximum under arguments"
    (fun () ->
      (* [?a x = ?a x ⊔ ?b x] bounds [?b] by [?a] without solving either. *)
      let st = Term.create () in
      let upper = Term.fresh_meta st and lower = Term.fresh_meta st in
      let a = Term.VFlex (upper, [ Term.EApp { Term.operand_raw = variable 0 } ])
      and b =
        Term.VFlex (lower, [ Term.EApp { Term.operand_raw = variable 0 } ])
      in
      Unify.equate st 1 a (Eval.level_maximum st a b);
      equal_int ~expected:1 (List.length (Term.postponed st));
      assert_eq ~expected:false (Term.meta_solved st upper);
      assert_eq ~expected:false (Term.meta_solved st lower);
      (* Its own successor is still a contradiction. *)
      let impossible = Eval.level_maximum st (Eval.level_successor st a) b in
      assert_eq ~expected:Unify.Different (Unify.probe_equate st 1 a impossible));
  it "should identify only atoms equal to the same three-way maximum" (fun () ->
      let check ~guarded ~different =
        let st = Term.create () in
        let applied () =
          Term.VFlex
            (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = variable 0 } ])
        in
        let a = applied () and b = applied () and c = applied () in
        let join third = Term.VLevel (0, [ (a, 0); (b, 0); (third, 0) ]) in
        if guarded then Unify.postpone_guarded st 1 a (join c)
        else Unify.equate st 1 a (join c);
        equal_int ~expected:0 (Term.solved_count st);
        Unify.equate st 1 (join (if different then applied () else c)) b;
        equal_int
          ~expected:(if guarded || different then 0 else 1)
          (Term.solved_count st);
        if not (guarded || different) then (
          Unify.equate st 1 c Term.zero_level;
          Unify.equate st 1 a (variable 0);
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:[] (Term.postponed st);
          assert_eq ~expected:(variable 0) (Eval.force st b))
      in
      check ~guarded:false ~different:false;
      check ~guarded:true ~different:false;
      check ~guarded:false ~different:true);
  it "should share applied levels after both bounds and respect rollback"
    (fun () ->
      let st = Term.create () in
      let a = Term.fresh_meta st and b = Term.fresh_meta st in
      let at meta i j =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = j };
              Term.EApp { Term.operand_raw = i };
            ] )
      in
      let i = variable 0 and j = variable 1 in
      let l = at a i j and r = at b i j in
      let join = Eval.level_maximum st in
      Unify.equate st 2 (join l r) l;
      equal_int ~expected:1 (List.length (Term.postponed st));
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 3 r (join r l));
      equal_int ~expected:0 (Term.solved_count st);
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 3 r (join r l);
      Unify.equate st 2 (join l r) j;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st);
      assert_eq ~expected:i (Eval.force st (at a j i));
      assert_eq ~expected:i (Eval.force st (at b j i)));
  it
    "should keep applied level bounds separate without matching variable spines"
    (fun () ->
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let waits ?(guarded = false) xs ys =
        let st = Term.create () in
        let applied xs =
          Term.VFlex
            ( Term.fresh_meta st,
              List.map (fun x -> Term.EApp { Term.operand_raw = x }) xs )
        in
        let l = applied xs and r = applied ys in
        let join = Eval.level_maximum st in
        if guarded then Unify.postpone_guarded st 3 l (join l r)
        else Unify.equate st 3 l (join l r);
        Unify.equate st 3 (join r l) r;
        equal_int ~expected:0 (Term.solved_count st);
        equal_int ~expected:2 (List.length (Term.postponed st))
      in
      waits [ j; i ] [ k; i ];
      waits [ j; i ] [ j ];
      waits [ j; j ] [ j; j ];
      waits [ j; Term.zero_level ] [ j; Term.zero_level ];
      waits [ j; i ] [ i; j ];
      waits ~guarded:true [ j; i ] [ j; i ]);
  it "should decline a repeated slot before trying to solve applied bounds"
    (fun () ->
      let st = Term.create () in
      let i = variable 0 and j = variable 1 in
      let applied () =
        Term.VFlex
          ( Term.fresh_meta st,
            [
              Term.EApp { Term.operand_raw = j };
              Term.EApp { Term.operand_raw = i };
              Term.EApp { Term.operand_raw = i };
            ] )
      in
      let a = applied () and b = applied () in
      assert_eq ~expected:false
        (Unify.absorb_level_maximum st 2 a (Eval.level_maximum st a b));
      equal_int ~expected:0 (Term.solved_count st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should charge both alignment and matching of applied level arguments"
    (fun () ->
      let prefix =
        List.init 8 (fun i -> Term.EApp { Term.operand_raw = variable (9 - i) })
      in
      let exhaust xs ys =
        let st = Term.create ~max_steps:8 () in
        let a = Term.VFlex (Term.fresh_meta st, xs)
        and b = Term.VFlex (Term.fresh_meta st, ys) in
        let maximum = Term.VLevel (0, [ (a, 0); (b, 0) ]) in
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (Unify.absorb_level_maximum st 10 a maximum));
        equal_int ~expected:0 (Term.solved_count st);
        assert_eq ~expected:[] (Term.postponed st)
      in
      (* The shared prefix consumes the budget before either the last
         comparison or the separate match against the single operand. *)
      exhaust
        (prefix @ [ Term.EApp { Term.operand_raw = variable 0 } ])
        (prefix @ [ Term.EApp { Term.operand_raw = variable 1 } ]);
      exhaust prefix prefix);
  it "should distinguish the same level functions at different arguments"
    (fun () ->
      let st = Term.create () in
      let a = Term.fresh_meta st and b = Term.fresh_meta st in
      let at m x = Term.VFlex (m, [ Term.EApp { Term.operand_raw = x } ]) in
      let join x = Eval.level_maximum st (at a x) (at b x) in
      let i = variable 0 in
      Unify.equate st 1 (at a Term.zero_level) (join Term.zero_level);
      Unify.equate st 1 (at b i) (join i);
      equal_int ~expected:0 (Term.solved_count st);
      equal_int ~expected:2 (List.length (Term.postponed st));
      (* The constant zero function and the identity satisfy both bounds. *)
      Unify.equate st 1 (at a i) Term.zero_level;
      Unify.equate st 1 (at b i) i;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should allow strict level bounds that share only the middle application"
    (fun () ->
      let check reverse =
        let st = Term.create () in
        let applied () =
          Term.VFlex
            (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = variable 0 } ])
        in
        let a = applied () and b = applied () and c = applied () in
        let join = Eval.level_maximum st in
        (* c ≤ a ≤ b does not imply a = b, in either order of the join. *)
        assert_eq ~expected:false (Unify.absorb_level_maximum st 1 b (join a c));
        Unify.equate st 1 a (join a c);
        Unify.equate st 1 b (if reverse then join b a else join a b);
        equal_int ~expected:0 (Term.solved_count st);
        equal_int ~expected:2 (List.length (Term.postponed st));
        Unify.equate st 1 c Term.zero_level;
        Unify.equate st 1 a Term.zero_level;
        Unify.equate st 1 b (Eval.level_successor st Term.zero_level);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected:[] (Term.postponed st)
      in
      check false;
      check true);
  it "should search the first 32 pending equations for a reciprocal bound"
    (fun () ->
      let probe padding =
        let st = Term.create () in
        let applied () =
          Term.VFlex
            (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = variable 0 } ])
        in
        let a = applied () and b = applied () in
        let join = Eval.level_maximum st a b in
        Unify.equate st 1 a join;
        for _ = 1 to padding do
          Unify.postpone_guarded st 1 a join
        done;
        let result = Unify.probe_equate st 1 b join in
        equal_int ~expected:0 (Term.solved_count st);
        equal_int ~expected:(padding + 1) (List.length (Term.postponed st));
        result
      in
      assert_eq ~expected:Unify.Fits (probe 31);
      assert_eq ~expected:Unify.Waits (probe 32));
  it "should charge guarded equations while scanning for a reciprocal bound"
    (fun () ->
      let st = Term.create ~max_steps:8 () in
      let a = Term.VFlex (Term.fresh_meta st, [])
      and b = Term.VFlex (Term.fresh_meta st, []) in
      let join = Term.VLevel (0, [ (a, 0); (b, 0) ]) in
      for _ = 1 to 9 do
        Unify.postpone_guarded st 0 a join
      done;
      let pending = Term.postponed st in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Unify.absorb_level_maximum st 0 b join));
      equal_int ~expected:0 (Term.solved_count st);
      assert_eq ~expected:pending (Term.postponed st));
  it "should reject a level bound containing its own successor" (fun () ->
      let st = Term.create () in
      let a = Term.VFlex (Term.fresh_meta st, [])
      and b = Term.VFlex (Term.fresh_meta st, []) in
      let impossible = Eval.level_maximum st (Eval.level_successor st a) b in
      assert_eq ~expected:Unify.Different (Unify.probe_equate st 0 a impossible));
  it
    "should subtract a common successor from an open level with a constant \
     floor" (fun () ->
      let st = Term.create () in
      let suc = Eval.level_successor st and join = Eval.level_maximum st in
      let a = variable 0 in
      let hole =
        Term.VFlex (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = a } ])
      in
      let two = suc (suc Term.zero_level) in
      let target = join (suc two) (suc a) in
      assert_eq ~expected:true (Unify.try_equate st 1 (suc hole) target);
      assert_eq ~expected:true (Unify.convertible st 1 hole (join two a)));
  it "should postpone a level equation while one of its atoms can still reduce"
    (fun () ->
      let st = Term.create ~max_steps:1024 () in
      let select, chosen =
        selection ~result_type:(fun _ -> Term.Def Term.level_type) st
      in
      let suc = Eval.level_successor st in
      let a = variable 1 in
      let pending = Term.VFlex (Term.fresh_meta st, []) in
      let fixed = suc a in
      let right = suc (select pending a) in
      assert_eq ~expected:Unify.Waits (Unify.probe_equate st 2 fixed right);
      assert_eq ~expected:Unify.Different
        (Unify.probe_equate st 2 fixed (suc (select (variable 0) a)));
      Unify.equate st 2 fixed right;
      equal_int ~expected:1 (List.length (Term.postponed st));
      Unify.equate st 2 pending chosen;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (Term.postponed st));
  it "should solve only a maximum of unshifted flexible levels to zero"
    (fun () ->
      let st = Term.create () in
      let join = Eval.level_maximum st and suc = Eval.level_successor st in
      let hole () = Term.VFlex (Term.fresh_meta st, []) in
      let a = hole () and b = hole () and c = hole () and d = hole () in
      Unify.equate st 0 (join a b) Term.zero_level;
      Unify.equate st 0 Term.zero_level (join c d);
      List.iter
        (fun level ->
          assert_eq ~expected:true
            (Unify.convertible st 0 level Term.zero_level))
        [ a; b; c; d ];
      let waits level =
        assert_eq ~expected:Unify.Waits
          (Unify.probe_equate st 1 level Term.zero_level)
      in
      waits (join (suc (hole ())) (hole ()));
      waits (join (variable 0) (hole ()));
      waits (join (suc Term.zero_level) (join (hole ()) (hole ()))));
  it "should compare open levels by their constants and shifted variables"
    (fun () ->
      let st = Term.create ~max_steps:100_000 () in
      let a = variable 0 and b = variable 1 in
      let suc = Eval.level_successor st and join = Eval.level_maximum st in
      let one = suc Term.zero_level in
      (* Zero tests the constant floor. A large value for one variable
         exposes its presence and offset independently of the other. *)
      let valuations = [ (0, 0); (8, 0); (0, 8) ] in
      let cases =
        [
          (Term.zero_level, fun _ _ -> 0);
          (one, fun _ _ -> 1);
          (a, fun x _ -> x);
          (b, fun _ y -> y);
          (suc a, fun x _ -> x + 1);
          (join one a, fun x _ -> max 1 x);
          (join one (suc a), fun x _ -> x + 1);
          (join (suc one) a, fun x _ -> max 2 x);
          (join a b, max);
          (join b a, max);
          (join a (suc b), fun x y -> max x (y + 1));
          (join (suc a) b, fun x y -> max (x + 1) y);
          (suc (join a b), fun x y -> max x y + 1);
          (join (suc a) (suc b), fun x y -> max (x + 1) (y + 1));
        ]
      in
      List.iter
        (fun (level, expected) ->
          let quoted = Eval.quote st 2 level in
          List.iter
            (fun (x, y) ->
              let env =
                [
                  { Term.operand_raw = Term.VLevel (y, []) };
                  { Term.operand_raw = Term.VLevel (x, []) };
                ]
              in
              assert_eq
                ~expected:(Term.VLevel (expected x y, []))
                (Eval.eval st env quoted))
            valuations;
          List.iter
            (fun (other, other_expected) ->
              let compare relation =
                List.for_all
                  (fun (x, y) -> relation (expected x y) (other_expected x y))
                  valuations
              in
              assert_eq ~expected:(compare ( = ))
                (Unify.convertible st 2 level other);
              assert_eq ~expected:(compare ( <= ))
                (Unify.sort_leq st 2 (Term.VUniverse level)
                   (Term.VUniverse other)))
            cases)
        cases);
  it "should compare and raise proposition and omega sorts" (fun () ->
      let st = Term.create () in
      let prop = Term.VProposition Term.zero_level in
      let higher_prop =
        Term.VProposition (Eval.level_successor st Term.zero_level)
      in
      let omega = Term.VOmega 2 and higher = Term.VOmega 3 in
      List.iter
        (fun (left, right, expected) ->
          assert_eq ~expected (Unify.sort_leq st 0 left right))
        [
          (prop, prop, true);
          (prop, higher_prop, true);
          (higher_prop, prop, false);
          (prop, Term.VUniverse Term.zero_level, true);
          (Term.VUniverse Term.zero_level, prop, false);
          (omega, omega, true);
          (omega, higher, true);
          (higher, omega, false);
        ];
      assert_eq ~expected:true
        (Unify.convertible st 0 (Term.VSort omega) (Term.VSort (Term.VOmega 2)));
      assert_eq ~expected:false
        (Unify.convertible st 0 (Term.VSort omega) (Term.VSort higher));
      assert_eq ~expected:higher (Unify.pi_sort st 0 omega higher);
      assert_eq ~expected:higher (Unify.pi_sort st 0 higher omega);
      assert_eq ~expected:higher (Unify.successor_sort st omega));
  it "should order Propω below Setω and keep the codomain's kind" (fun () ->
      let st = Term.create () in
      let prop = Term.VProposition Term.zero_level
      and set = Term.VUniverse Term.zero_level in
      let prop_omega = Term.VProposition_omega 0 and omega = Term.VOmega 0 in
      List.iter
        (fun (left, right, expected) ->
          assert_eq ~expected (Unify.sort_leq st 0 left right))
        [
          (prop, prop_omega, true);
          (set, prop_omega, false);
          (prop_omega, omega, true);
          (omega, prop_omega, false);
          (prop_omega, Term.VProposition_omega 1, true);
          (Term.VProposition_omega 1, omega, false);
          (prop_omega, prop, false);
        ];
      assert_eq ~expected:false
        (Unify.convertible st 0 (Term.VSort prop_omega) (Term.VSort omega));
      assert_eq ~expected:prop_omega (Unify.pi_sort st 0 omega prop);
      assert_eq ~expected:omega (Unify.pi_sort st 0 prop_omega set);
      assert_eq ~expected:(Term.VProposition_omega 1)
        (Unify.pi_sort st 0 (Term.VOmega 1) prop_omega);
      assert_eq ~expected:(Term.VOmega 1) (Unify.successor_sort st prop_omega);
      match Unify.pi_sort st 0 set prop with
      | Term.VProposition level ->
          require (Unify.convertible st 0 level Term.zero_level) "Set → Prop"
      | _ -> fail "a function into Prop left Prop");
  it "should ensure that sorts of function types follow their levels" (fun () ->
      let st = Term.create () in
      let one = Eval.level_successor st Term.zero_level in
      (match
         Unify.pi_sort st 0 (Term.VUniverse Term.zero_level)
           (Term.VUniverse one)
       with
      | Term.VUniverse level ->
          require (Unify.convertible st 0 level one) "max of 0 and 1"
      | _ -> fail "a small function type left the hierarchy");
      (match
         Unify.pi_sort st 0 (Term.VUniverse Term.zero_level)
           (Term.VUniverse (variable 0))
       with
      | Term.VOmega 0 -> ()
      | _ -> fail "a level-polymorphic function type has a finite level");
      require
        (Unify.sort_leq st 0 (Term.VUniverse Term.zero_level)
           (Term.VUniverse one))
        "Set ≤ Set₁";
      require
        (not
           (Unify.sort_leq st 0 (Term.VUniverse one)
              (Term.VUniverse Term.zero_level)))
        "Set₁ ≤ Set";
      require
        (Unify.sort_leq st 0 (Term.VUniverse one) (Term.VOmega 0))
        "Set₁ ≤ Setω";
      require
        (not (Unify.sort_leq st 0 (Term.VOmega 0) (Term.VUniverse one)))
        "Setω ≤ Set₁";
      match Unify.successor_sort st (Term.VUniverse Term.zero_level) with
      | Term.VUniverse level ->
          require (Unify.convertible st 0 level one) "the sort of Set"
      | _ -> fail "the sort of Set is not a universe");
  it "should keep an outer maximum and detect a dependent level spine"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let outer = Eval.level_maximum st (variable 0) (Term.VFlex (meta, [])) in
      let domain = Term.VUniverse Term.zero_level in
      (match Unify.pi_sort st 1 domain (Term.VProposition outer) with
      | Term.VProposition result -> assert (Unify.convertible st 1 result outer)
      | _ -> fail "an outer level left its universe");
      let dependent =
        Term.VFlex (meta, [ Term.EApp { Term.operand_raw = variable 1 } ])
      in
      assert (
        Unify.pi_sort st 1 domain (Term.VUniverse dependent) = Term.VOmega 0));
  it "should keep outer variable applications when strengthening a codomain"
    (fun () ->
      let st = Term.create () in
      let domain = Term.VUniverse Term.zero_level in
      let outer =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = variable 1 } ])
      in
      let inner =
        Term.VRigid (0, [ Term.EApp { Term.operand_raw = variable 2 } ])
      in
      assert_eq ~expected:(Term.VUniverse outer)
        (Unify.pi_sort st 2 domain (Term.VUniverse outer));
      assert_eq ~expected:(Term.VProposition_omega 0)
        (Unify.pi_sort st 2 domain (Term.VProposition inner)));
  it "should preserve a positive floor in a level equation against zero"
    (fun () ->
      let st = Term.create () in
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      let floor = Eval.level_successor st Term.zero_level in
      let maximum = Eval.level_maximum st floor hole in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 0 maximum Term.zero_level);
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 0 Term.zero_level maximum));
  it "should detect an inner level among otherwise outer atoms" (fun () ->
      let st = Term.create () in
      let both = Eval.level_maximum st (variable 0) (variable 1) in
      assert_eq ~expected:(Term.VOmega 0)
        (Unify.pi_sort st 1 (Term.VUniverse Term.zero_level)
           (Term.VUniverse both)));
  it "should keep a constructor-refined family with unsupported arguments open"
    (fun () ->
      let st = Term.create () in
      let _, choice = selection st in
      let carrier =
        match choice with
        | Term.VCon (id, []) -> (Term.constructor_info st id).Term.datatype
        | _ -> fail "expected the choice constructor"
      in
      let meta = Term.fresh_meta st in
      let family =
        Term.VFlex
          ( meta,
            [
              Term.EApp { Term.operand_raw = choice };
              Term.EApp { Term.operand_raw = Term.VLit (Term.Nat 0) };
            ] )
      in
      Unify.equate st 0 family (Term.VDef (carrier, []));
      assert_eq ~expected:false (Unify.try_stuck_family st);
      assert_eq ~expected:false (Term.meta_solved st meta);
      equal_int ~expected:1 (List.length (Term.postponed st)));
  it "should preserve reflexive and strict ordering between omega sorts"
    (fun () ->
      let st = Term.create () in
      let smaller = Term.VOmega 0 and larger = Term.VOmega 1 in
      assert_eq ~expected:true (Unify.sort_leq st 0 smaller smaller);
      assert_eq ~expected:true (Unify.sort_leq st 0 smaller larger);
      assert_eq ~expected:false (Unify.sort_leq st 0 larger smaller));
  it "should keep a level equation with a rigid atom open against zero"
    (fun () ->
      let st = Term.create () in
      let rigid = variable 0 in
      let hole =
        Term.VFlex
          (Term.fresh_meta st, [ Term.EApp { Term.operand_raw = rigid } ])
      in
      let maximum = Eval.level_maximum st rigid hole in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 1 maximum Term.zero_level);
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 1 Term.zero_level maximum));
  (* The interval's endpoints and De Morgan operations, as
     Agda.Primitive.Cubical declares them. Conversion ignores their types. *)
  let interval st =
    let add name definition =
      Term.add_global st ~name ~type_:set ~type_value:set_value
        (Term.Primitive definition)
    in
    let zero = add "i0" Term.Interval_zero
    and one = add "i1" Term.Interval_one in
    let min = add "primIMin" Term.Interval_min in
    let max = add "primIMax" Term.Interval_max in
    let negation =
      add "primINeg"
        (Term.Interval_negation { Term.zero; Term.one; Term.min; Term.max })
    in
    let call id arguments = Eval.apply_global st id arguments in
    ( Term.VDef (zero, []),
      Term.VDef (one, []),
      (fun left right -> call min [ left; right ]),
      (fun left right -> call max [ left; right ]),
      fun operand -> call negation [ operand ] )
  in
  it "should sleep only while a projected path cannot be assigned" (fun () ->
      let check trailing =
        let st = Term.create () in
        let add name definition =
          Term.add_global st ~name ~type_:set ~type_value:set_value definition
        in
        let zero = add "i0" (Term.Primitive Term.Interval_zero)
        and one = add "i1" (Term.Primitive Term.Interval_one)
        and op = add "apply" (Term.Primitive Term.Path_apply)
        and field = add "fst" Term.Axiom in
        let endpoints = { Term.zero; Term.one; Term.min = -1; Term.max = -1 } in
        st.Term.faces <-
          {
            st.faces with
            Term.endpoints;
            Term.path_elim = op;
            Term.path = add "PathP" Term.Axiom;
          };
        let wrong = add "wrong" Term.Axiom in
        let m = Term.fresh_meta st in
        let p =
          if trailing then variable 0
          else Term.VRigid (0, [ Term.EProj (0, field) ])
        in
        let at path =
          let v =
            Eval.apply_global st op
              [
                Term.zero_level;
                set_value;
                variable 1;
                variable 2;
                path;
                variable 3;
              ]
          in
          if trailing then Eval.project st v 0 field else v
        in
        let blocked =
          at (Term.VFlex (m, [ Term.EApp { Term.operand_raw = p } ]))
        and neutral = at p in
        if trailing then Unify.equate st 4 blocked neutral
        else Unify.equate st 4 neutral blocked;
        let original = List.hd (Term.postponed st) in
        assert_eq ~expected:true (Unify.waits_on_path st original);
        (if not trailing then
           (* An argument that could become a bare variable must be
             reconsidered even when the path itself remains unsolved. *)
           let arg = Term.VFlex (Term.fresh_meta st, []) in
           let open_path =
             at (Term.VFlex (m, [ Term.EApp { Term.operand_raw = arg } ]))
           in
           assert_eq ~expected:false
             (Unify.waits_on_path st { original with Term.right = open_path }));
        let solve body =
          Unify.equate st 0
            (Term.VFlex (m, []))
            (eval st [] (Term.Lam (Term.explicit "p", body)))
        in
        assert_eq ~expected:Unify.Different
          (Unify.trial ~commit:false st (fun () ->
               solve (Term.Def wrong);
               Unify.wake st));
        assert_eq ~expected:false (Term.meta_solved st m);
        assert_eq ~expected:None (Unify.retry st);
        require
          (List.hd (Term.postponed st) == original)
          "rebuilt a sleeping equation";
        solve (Term.Var 0);
        assert_eq ~expected:false (Unify.waits_on_path st original);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected:[] (Term.postponed st)
      in
      List.iter check [ false; true ]);
  it "should roll back a reflected path if either endpoint disagrees" (fun () ->
      let st = Term.create () in
      let add name definition =
        Term.add_global st ~name ~type_:set ~type_value:set_value definition
      in
      let zero = add "i0" (Term.Primitive Term.Interval_zero) in
      let one = add "i1" (Term.Primitive Term.Interval_one) in
      let endpoints = { Term.zero; Term.one; Term.min = -1; Term.max = -1 } in
      let neg = add "neg" (Term.Primitive (Term.Interval_negation endpoints)) in
      let path_elim = add "apply" (Term.Primitive Term.Path_apply) in
      st.Term.faces <-
        {
          st.faces with
          Term.endpoints;
          Term.path = add "PathP" Term.Axiom;
          Term.path_elim;
        };
      let x = variable 0 and y = variable 1 in
      let p = variable 2 and i = variable 3 in
      let family =
        Term.VLam
          ( Term.explicit "_",
            { Term.env = []; Term.body = Term.Def (add "A" Term.Axiom) } )
      in
      let at left right path point =
        [ Term.zero_level; family; left; right; path; point ]
      in
      let rhs = Eval.apply_global st path_elim (at x y p i) in
      let reversed = Eval.apply_global st neg [ i ] in
      let meta = Term.fresh_meta st in
      let hole = Term.VFlex (meta, Term.spine_of [ x; y; p ]) in
      (* Solving ?q (~ i) = p i requires ?q to start at y and end at x. *)
      let solve left right =
        Unify.assign_path st 4 (Term.spine_of (at left right hole reversed)) rhs
      in
      let reject left right =
        assert_eq ~expected:false (solve left right);
        assert_eq ~expected:false (Term.meta_solved st meta);
        equal_int ~expected:0 st.solved;
        assert_eq ~expected:[] (Term.postponed st)
      in
      reject x x;
      reject y y;
      assert_eq ~expected:true (solve y x);
      let solution = Eval.force st hole in
      assert_eq ~expected:y (Eval.apply st solution (Term.VDef (zero, [])));
      assert_eq ~expected:x (Eval.apply st solution (Term.VDef (one, []))));
  let transport st =
    let add name definition =
      Term.add_global st ~name ~type_:set ~type_value:set_value definition
    in
    let zero = add "i0" (Term.Primitive Term.Interval_zero) in
    let one = add "i1" (Term.Primitive Term.Interval_one) in
    let endpoints = { Term.zero; Term.one; Term.min = -1; Term.max = -1 } in
    let names = { Term.interval = -1; Term.endpoints; Term.negation = -1 } in
    let transp =
      add "transport" (Term.Primitive (Term.Kan (Term.Transport, names)))
    in
    st.Term.faces <- { st.faces with Term.path = add "Path" Term.Axiom };
    let call ?(face = zero) ?(base = 2) level body =
      let line =
        Term.VLam
          ( Term.explicit "i",
            { Term.env = [ { Term.operand_raw = variable level } ]; Term.body }
          )
      in
      Term.VDef
        ( transp,
          Term.spine_of
            [ Term.zero_level; line; Term.VDef (face, []); variable base ] )
    in
    (call, one, add "F" Term.Axiom, add "A" Term.Axiom)
  in
  it
    "should compare shared transport syntax only under matching rigid \
     substitutions" (fun () ->
      let st = Term.create ~eval_mode:Term.Native ~max_steps:100000 () in
      let call, one, f, a = transport st in
      let rec tree n =
        if n = 0 then Term.Var 1
        else
          let child = tree (n - 1) in
          Term.App (Term.App (Term.Def f, child), child)
      in
      let check = Unify.equate st 4 in
      check (call 0 (tree 18)) (call 0 (tree 18));
      mismatch (fun () -> check (call 0 (Term.Var 1)) (call 1 (Term.Var 1)));
      mismatch (fun () -> check (call 0 (Term.Var 1)) (call 0 (Term.Def a)));
      mismatch (fun () ->
          check (call 0 (Term.Var 1)) (call ~base:3 0 (Term.Var 1)));
      mismatch (fun () ->
          check (call 0 (Term.Var 1)) (call ~face:one 0 (Term.Var 1)));
      let b = Term.explicit "x" in
      let pi binder = call 0 (Term.Pi (binder, Term.Def a, Term.Def a)) in
      mismatch (fun () -> check (pi b) (pi { b with Term.erased = true }));
      mismatch (fun () -> check (pi b) (pi { b with Term.irrelevant = true }));
      let hole = Term.fresh_meta st in
      check (call 0 (Term.Meta hole)) (call 0 (Term.Def a));
      assert_eq
        ~expected:(Term.VDef (a, []))
        (Eval.force st (Term.VFlex (hole, [])));
      st.Term.fuel <- 2;
      raises ~expected:"step limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> check (call 0 (tree 4)) (call 0 (tree 4))));
  it
    "should read projected families in the current solution state after \
     rollback" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let call, _, f, a = transport st in
        let project field = function
          | Term.VDef (id, spine) ->
              Term.VDef (id, Term.EProj (field, f) :: Term.EProj (1, f) :: spine)
          | _ -> fail "missing transport"
        in
        let hole = Term.fresh_meta st in
        let left = project 0 (call 0 (Term.Meta hole))
        and right = project 0 (call 1 (Term.Def a)) in
        let trial id =
          Unify.trial ~commit:false st (fun () ->
              Unify.set_solution st hole (Term.VDef (id, []));
              Unify.equate st 4 left right)
        in
        assert_eq ~expected:Unify.Fits (trial a);
        assert_eq ~expected:Unify.Different (trial f);
        assert_eq ~expected:false (Term.meta_solved st hole);
        mismatch (fun () ->
            Unify.equate st 4 right (project 1 (call 1 (Term.Def a))));
        Unify.equate st 4 left right;
        assert_eq
          ~expected:(Term.VDef (a, []))
          (Eval.force st (Term.VFlex (hole, [])))
      in
      List.iter check [ Term.Reference; Term.Cached; Term.Native ]);
  it "should retain ordinary family comparisons during capture and rewriting"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let call, _, f, a = transport st in
      let compare () =
        let line () = call 0 (Term.App (Term.Def f, Term.Def a)) in
        let before = st.Term.fuel in
        Unify.equate st 4 (line ()) (line ());
        before - st.fuel
      in
      let direct = compare () in
      let captured =
        Eval.with_operand_capture st ~quotation:Term.erased ~return:None compare
      in
      require (captured > direct) "capture skipped opening the families";
      let rule =
        Term.add_rewrite_rule st
          {
            Term.proof = Term.erased;
            Term.head = a;
            Term.uninvertible = true;
            Term.patterns = [ Term.Rewrite_variable 0 ];
            Term.arity = 1;
            Term.variables = 1;
            Term.rhs = Term.Var 0;
          }
      in
      Term.activate_rewrite_rules st [ rule ];
      equal_int ~expected:captured (compare ()));
  it "should compare distinct copies of each endpoint in one step" (fun () ->
      let st = Term.create ~max_steps:2 () in
      let zero, one, _, _, _ = interval st in
      let copy = function
        | Term.VDef (i, []) -> Term.VDef (Sys.opaque_identity i, [])
        | _ -> fail "expected an endpoint"
      in
      Unify.equate st 0 zero (copy zero);
      assert_eq ~expected:true (Unify.convertible st 0 (copy one) one);
      equal_int ~expected:0 (Term.remaining_steps st);
      equal_int ~expected:0 (Term.depth st));
  it "should reduce the endpoints of interval operations as upstream does"
    (fun () ->
      let st = Term.create () in
      let zero, one, meet, join, negate = interval st in
      let i = variable 0 in
      assert_eq ~expected:one (negate zero);
      assert_eq ~expected:zero (meet i zero);
      assert_eq ~expected:i (meet one i);
      assert_eq ~expected:one (join i one);
      assert_eq ~expected:i (negate (negate i));
      assert_eq
        ~expected:(join (negate i) (negate (variable 1)))
        (negate (meet i (variable 1))));
  it "should equate interval expressions by the De Morgan laws" (fun () ->
      let st = Term.create () in
      let zero, _, meet, join, negate = interval st in
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let equal left right =
        assert_eq ~expected:true (Unify.convertible st 3 left right);
        assert_eq ~expected:true (Unify.convertible st 3 right left)
      in
      equal (join zero i) i;
      equal (negate (join i j)) (meet (negate i) (negate j));
      equal (meet i j) (meet j i);
      equal (meet i (join i j)) i;
      equal (join i (meet i j)) i;
      equal (meet i (join j k)) (join (meet i j) (meet i k));
      equal (join (meet i (negate i)) i) i);
  it "should keep the interval a De Morgan algebra rather than a Boolean one"
    (fun () ->
      let st = Term.create () in
      let zero, one, meet, join, negate = interval st in
      let i = variable 0 and j = variable 1 in
      let different left right =
        assert_eq ~expected:false (Unify.convertible st 2 left right);
        assert_eq ~expected:false (Unify.convertible st 2 right left)
      in
      different zero one;
      different (join i (negate i)) one;
      different (meet i (negate i)) zero;
      different i (negate i);
      different (meet i j) i;
      different (join i j) (meet i j);
      different i zero);
  it "should equate interval expressions exactly when the De Morgan model does"
    (fun () ->
      (* [IntervalConversion] in unify.agda (decision 0498): two expressions
         are equal in the free De Morgan algebra exactly when they agree
         under every valuation in its four-element algebra, here pairs of
         booleans ordered componentwise with ~(x, y) = (not y, not x). Every
         expression of depth at most two over i0, i1, i, and j is compared
         with one representative of each class of agreeing expressions. *)
      let st = Term.create () in
      let zero, one, meet, join, negate = interval st in
      let elements =
        [ (false, false); (true, false); (false, true); (true, true) ]
      in
      let valuations =
        List.concat_map (fun x -> List.map (fun y -> (x, y)) elements) elements
      in
      let leaf term value = (term, List.map value valuations) in
      let atoms =
        [
          leaf zero (fun _ -> (false, false));
          leaf one (fun _ -> (true, true));
          leaf (variable 0) fst;
          leaf (variable 1) snd;
        ]
      in
      let binary operation value (left, lefts) (right, rights) =
        (operation left right, List.map2 value lefts rights)
      in
      let grow terms =
        terms
        @ List.map
            (fun (term, values) ->
              (negate term, List.map (fun (x, y) -> (not y, not x)) values))
            terms
        @ List.concat_map
            (fun left ->
              List.concat_map
                (fun right ->
                  [
                    binary meet
                      (fun (a, b) (c, d) -> (a && c, b && d))
                      left right;
                    binary join
                      (fun (a, b) (c, d) -> (a || c, b || d))
                      left right;
                  ])
                terms)
            terms
      in
      let terms = grow (grow atoms) in
      let classes = Hashtbl.create 64 in
      List.iter
        (fun (term, values) ->
          if not (Hashtbl.mem classes values) then
            Hashtbl.add classes values term)
        terms;
      let representatives =
        Hashtbl.fold (fun _ term acc -> term :: acc) classes []
      in
      List.iter
        (fun (term, values) ->
          let representative = Hashtbl.find classes values in
          List.iter
            (fun other ->
              assert_eq ~expected:(other == representative)
                (Unify.convertible st 2 term other))
            representatives)
        terms);
  it "should enumerate ordered products without dropping repeated literals"
    (fun () ->
      let st = Term.create () in
      let _, _, meet, join, negate = interval st in
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let part = meet (join i j) (join (negate i) k) in
      let clauses =
        [
          [ (i, true); (i, false) ];
          [ (i, true); (k, true) ];
          [ (j, true); (i, false) ];
          [ (j, true); (k, true) ];
        ]
      in
      assert_eq ~expected:(clauses @ clauses)
        (Unify.interval_form st (join part part));
      assert_eq
        ~expected:
          (Some
             [
               [ (2, true); (0, true) ];
               [ (0, false); (1, true) ];
               [ (2, true); (1, true) ];
             ])
        (Unify.face_maps st part);
      assert_eq
        ~expected:[ [ (i, false); (j, false) ]; [ (i, false); (k, false) ] ]
        (Unify.interval_form st (negate (join i (meet j k)))));
  it "should index consistent faces without changing sparse assignment order"
    (fun () ->
      let st = Term.create () in
      let slots = [ 3; 70000; 5; 0; 90000; 2; 4; 1; 7 ] in
      let clause = List.map (fun i -> (variable i, i land 1 = 0)) slots in
      let assignment clause = Unify.face_assignment st Fun.id clause in
      let expected = Some (List.rev_map (fun i -> (i, i land 1 = 0)) slots) in
      assert_eq ~expected (assignment (clause @ clause));
      List.iter
        (fun i ->
          assert_eq ~expected:None
            (assignment (clause @ [ (variable i, i land 1 <> 0) ])))
        [ 3; 90000 ];
      let _, _, meet, _, negate = interval st in
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      let face =
        List.fold_left
          (fun a i -> meet a (variable i))
          (meet (variable 0) (negate (variable 0)))
          slots
      in
      assert_eq ~expected:(Some []) (Unify.face_maps st face);
      assert_eq ~expected:None (Unify.face_maps st (meet face hole)));
  it "should agree with literal conversion for dense, sparse and mixed clauses"
    (fun () ->
      let st = Term.create () in
      let atom i = (variable i, i land 1 = 0) in
      let cases =
        List.init 24 (fun i -> [ atom 0; atom (i + 1); atom (i + 1) ])
      in
      let flip = List.map (fun (x, p) -> (x, not p)) in
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      let long = List.init 24 atom in
      let forms =
        [
          cases;
          List.rev_map List.rev cases;
          [] :: cases;
          [ long ];
          [ flip long ];
          [ long; long ];
          [ atom 0 :: long ];
          [ atom 70000 :: long ];
          [ flip long; long ];
          [ (hole, true) :: long ];
          [ long @ [ (hole, true) ] ];
          List.map (fun c -> atom 70000 :: c) cases;
          List.map (fun c -> atom 0 :: flip c) cases;
        ]
      in
      List.iter
        (fun l ->
          List.iter
            (fun r ->
              let expected = Unify.general_below st 90001 l r in
              assert_eq ~expected (Unify.interval_below st 90001 l r))
            forms)
        forms);
  it "should keep the cost of long meets, joins and sparse matches bounded"
    (fun () ->
      let st = Term.create ~max_steps:250000 () in
      let _, _, meet, join, _ = interval st in
      let n = 2048 in
      let xs = List.init n variable in
      let chain f = function
        | [] -> fail "empty chain"
        | x :: xs -> List.fold_left f x xs
      in
      List.iter
        (fun f ->
          let a = chain f xs and b = chain f (List.rev xs) in
          let before = Gc.allocated_bytes () in
          assert_eq ~expected:true (Unify.convertible st n a b);
          require
            (Gc.allocated_bytes () -. before < 8_000_000.)
            "copied an interval prefix on each operation")
        [ meet; join ];
      let pairs = List.map (fun x -> [ (variable 0, true); (x, false) ]) xs in
      assert_eq ~expected:true
        (Unify.interval_below st n pairs (List.rev_map List.rev pairs));
      assert_eq ~expected:false
        (Unify.interval_below st n pairs (List.tl pairs)));
  it "should exhaust the step budget during exponential distribution" (fun () ->
      let st = Term.create () in
      let _, _, meet, join, _ = interval st in
      let pair = join (variable 0) (variable 1) in
      let large = List.fold_left meet pair (List.init 16 (fun _ -> pair)) in
      st.Term.fuel <- 4096;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Unify.interval_form st large));
      equal_int ~expected:0 st.fuel);
  it "should wait when an interval expression waits for a metavariable"
    (fun () ->
      let st = Term.create () in
      let _, _, meet, _, _ = interval st in
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      let i = variable 0 and j = variable 1 in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 2 (meet hole i) (meet i j)));
  it "should preserve endpoint lookup order in an indexed face environment"
    (fun () ->
      let names =
        { Term.zero = 7; Term.one = 8; Term.min = 9; Term.max = 10 }
      in
      let check level map =
        let expected =
          List.init level (fun i ->
              let j = level - 1 - i in
              match List.assoc_opt j map with
              | Some true -> Term.VDef (names.Term.one, [])
              | Some false -> Term.VDef (names.zero, [])
              | None -> variable j)
        in
        assert_eq ~expected:(cells expected)
          (Unify.face_environment names level map)
      in
      let map = List.init 512 (fun i -> (i, i land 1 = 0)) in
      check 0 map;
      check 1024 map;
      check 30 ((2, false) :: (-1, false) :: (4, false) :: map);
      check 12 (List.take 7 map);
      check 12 (List.take 8 map));
  it "should restrict only direct captures of a single face variable" (fun () ->
      let st = Term.create ~max_steps:100_000 () in
      let names =
        { Term.zero = 7; Term.one = 8; Term.min = 9; Term.max = 10 }
      in
      let binder = Term.explicit "o" in
      let close values =
        let env = cells values in
        Term.VLam (binder, { Term.env; Term.body = Term.Var 1 })
      in
      let i = variable 1 and j = variable 2 in
      let restrict map v =
        Unify.restrict_face_operand st ~nested:false names 3 map v
      in
      let rec shared n =
        if n = 0 then variable 0
        else
          let v = shared (n - 1) in
          Term.VRigid
            ( 0,
              [
                Term.EApp { Term.operand_raw = v };
                Term.EApp { Term.operand_raw = v };
              ] )
      in
      let graph = shared 20 in
      let before = Term.remaining_steps st in
      let term = close [ i; graph; j; i ] in
      List.iter
        (fun p ->
          let map = [ (1, p) ] in
          match restrict map term with
          | Some (Term.VLam (_, { Term.env = [ a; x; y; b ]; _ }) as restricted)
            ->
              let a = Eval.force_operand st a in
              let x = Eval.force_operand st x in
              let y = Eval.force_operand st y in
              let b = Eval.force_operand st b in
              let endpoint =
                Term.VDef ((if p then names.Term.one else names.zero), [])
              in
              assert_eq ~expected:endpoint a;
              assert_eq ~expected:endpoint b;
              require (x == graph && y == j) "copied an independent capture";
              assert_eq ~expected:endpoint (Eval.apply st restricted set_value)
          | _ -> fail "lost the restricted closure")
        [ true; false ];
      require
        (before - Term.remaining_steps st < 4096)
        "expanded a shared graph";
      let meta = Term.fresh_meta st in
      List.iter
        (fun nested ->
          assert_eq ~expected:None (restrict [ (1, true) ] (close [ nested ])))
        [
          close [ i ];
          Term.VFlex (meta, [ Term.EApp { Term.operand_raw = i } ]);
          Term.VBlocked (42, [ Term.EApp { Term.operand_raw = i } ], meta);
          Term.VLevel (0, [ (i, 1) ]);
          Term.VSort (Term.VUniverse i);
          Term.VPi (binder, i, { Term.env = []; Term.body = set });
          Term.VCon (9, [ { Term.operand_raw = i } ]);
          Term.VRigid (1, [ Term.EApp { Term.operand_raw = j } ]);
          shared 270;
        ];
      assert_eq ~expected:None (restrict [ (1, true); (2, false) ] term);
      assert_eq ~expected:None
        (restrict [ (1, true) ] (close (List.init 49 variable)));
      assert_eq ~expected:None (restrict [ (3, true) ] term);
      Term.charge st (Term.remaining_steps st);
      raises ~expected:"step limit"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (restrict [ (1, true) ] term)));
  it
    "should restrict nested captures without opening or duplicating a shared \
     term" (fun () ->
      let st = Term.create ~max_steps:100_000 () in
      let names =
        { Term.zero = 7; Term.one = 8; Term.min = 9; Term.max = 10 }
      in
      let b = Term.explicit "o" in
      let close values =
        let env = cells values in
        Term.VLam (b, { Term.env; Term.body = Term.Var 1 })
      in
      let i = variable 1 and j = variable 0 in
      let meta = Term.fresh_meta st in
      let nested =
        Term.VPi
          ( b,
            i,
            {
              Term.env =
                [
                  {
                    Term.operand_raw =
                      Term.VFlex (meta, [ Term.EApp { Term.operand_raw = i } ]);
                  };
                  { Term.operand_raw = j };
                ];
              Term.body = Term.Var 1;
            } )
      in
      let rec share n =
        if n = 0 then close [ nested ]
        else
          let x = share (n - 1) in
          Term.VRigid
            ( 0,
              [
                Term.EApp { Term.operand_raw = x };
                Term.EApp { Term.operand_raw = x };
              ] )
      in
      let dag = share 22 in
      let restrict v =
        Unify.restrict_face_operand st ~nested:true names 2 [ (1, true) ] v
      in
      let before = Term.remaining_steps st in
      (match restrict (close [ dag; dag; j ]) with
      | Some (Term.VLam (_, { Term.env = [ x; y; z ]; _ })) ->
          let x = Eval.force_operand st x in
          let y = Eval.force_operand st y in
          let z = Eval.force_operand st z in
          require (x != dag && y != dag && z == j) "copied the wrong captures";
          let rec leaf = function
            | Term.VRigid (0, [ Term.EApp first; Term.EApp _ ]) ->
                let first = Eval.force_operand st first in
                leaf first
            | v -> v
          in
          let one = Term.VDef (names.Term.one, []) in
          assert_eq
            ~expected:
              (close
                 [
                   Term.VPi
                     ( b,
                       one,
                       {
                         Term.env =
                           [
                             {
                               Term.operand_raw =
                                 Term.VFlex
                                   ( meta,
                                     [ Term.EApp { Term.operand_raw = one } ] );
                             };
                             { Term.operand_raw = j };
                           ];
                         Term.body = Term.Var 1;
                       } );
                 ])
            (leaf x);
          assert_eq ~expected:(leaf x) (leaf y)
      | _ -> fail "lost the restricted graph");
      require
        (before - Term.remaining_steps st < 4096)
        "expanded a shared subterm";
      assert_eq ~expected:false (Term.meta_solved st meta);
      List.iter
        (fun v -> assert_eq ~expected:None (restrict (close [ v ])))
        [
          Term.VRigid (1, [ Term.EApp { Term.operand_raw = j } ]);
          Term.VBlocked (42, [ Term.EApp { Term.operand_raw = i } ], meta);
          Term.VLevel (0, [ (i, 1) ]);
          Term.VSort (Term.VUniverse i);
          share 270;
        ];
      st.Term.call_inference <- Term.Lossy;
      assert_eq ~expected:None (restrict (close [ dag ])));
  it "should replay only changed cubical heads under a single face" (fun () ->
      let st = Term.create () in
      let add name primitive =
        Term.add_global st ~name ~type_:set ~type_value:set_value
          (Term.Primitive primitive)
      in
      let zero = add "i0" Term.Interval_zero
      and one = add "i1" Term.Interval_one in
      let names =
        {
          Term.zero;
          Term.one;
          Term.min = add "min" Term.Interval_min;
          Term.max = add "max" Term.Interval_max;
        }
      in
      let neg = add "neg" (Term.Interval_negation names)
      and union = add "or" (Term.Partial_union names)
      and path = add "apply" Term.Path_apply in
      let i = variable 0 and j = variable 1 in
      let complement x = Eval.apply_global st neg [ x ] in
      let wall x =
        Term.VLam
          ( Term.explicit "o",
            { Term.env = [ { Term.operand_raw = x } ]; Term.body = Term.Var 1 }
          )
      in
      let point =
        Eval.apply_global st path
          [
            set_value;
            set_value;
            Term.VDef (zero, []);
            Term.VDef (one, []);
            j;
            i;
          ]
      in
      let join x y = Eval.apply_global st names.Term.max [ x; y ] in
      let sides a b =
        Eval.apply_global st union
          [ set_value; a; b; set_value; wall (complement i); wall point ]
      in
      let system = sides (join (complement i) j) i in
      let overlap = sides i (complement j) in
      let open_interval =
        Eval.apply_global st union
          [
            set_value;
            join j (complement j);
            j;
            set_value;
            wall j;
            wall (complement j);
          ]
      in
      let restrict map v =
        match Unify.restrict_face_operand st ~nested:true names 2 map v with
        | Some x -> x
        | None -> fail "expected a restricted wall"
      in
      let observe v =
        Eval.quote st 2 (Eval.apply st v (Term.VDef (Term.erased, [])))
      in
      List.iter
        (fun map ->
          List.iter
            (fun v ->
              let expected =
                Eval.eval st
                  (Unify.face_environment names 2 map)
                  (Eval.quote st 2 v)
              in
              assert_eq ~expected:(observe expected) (observe (restrict map v)))
            [ wall point; system; overlap; open_interval ])
        [ [ (0, true) ]; [ (0, false) ]; [ (1, true) ]; [ (1, false) ] ];
      require
        (restrict [ (0, true) ] open_interval == open_interval)
        "treated a free interval variable as an endpoint";
      assert_eq ~expected:None
        (Unify.restrict_face_operand st ~nested:true names 2
           [ (0, true); (1, false) ]
           system));
  it "should specialize only a decisive endpoint of a saturated face operand"
    (fun () ->
      let st = Term.create ~eval_mode:Term.Native () in
      let add name primitive =
        Term.add_global st ~name ~type_:set ~type_value:set_value
          (Term.Primitive primitive)
      in
      let zero = add "i0" Term.Interval_zero
      and one = add "i1" Term.Interval_one in
      let names = { Term.zero; Term.one; Term.min = -1; Term.max = -1 } in
      let path = add "apply" Term.Path_apply
      and union = add "or" (Term.Partial_union names) in
      let i = variable 0 and j = variable 1 in
      let left =
        Term.VLam
          (Term.explicit "o", { Term.env = []; Term.body = Term.Def zero })
      in
      let right =
        Term.VLam
          (Term.explicit "o", { Term.env = []; Term.body = Term.Def one })
      in
      let point =
        Term.VDef
          (path, Term.spine_of [ set_value; set_value; left; right; j; i ])
      in
      let system =
        Term.VDef
          (union, Term.spine_of [ set_value; i; j; set_value; left; right ])
      in
      let choose v = Unify.face_branch st names 2 [ (0, v) ] in
      assert_eq ~expected:left (choose false point);
      assert_eq ~expected:right (choose true point);
      assert_eq ~expected:right (choose false system);
      assert_eq ~expected:left (choose true system);
      let neg = add "neg" (Term.Interval_negation names) in
      let inverted =
        Term.VDef
          ( union,
            Term.spine_of
              [
                set_value;
                Term.VDef (neg, [ Term.EApp { Term.operand_raw = i } ]);
                i;
                set_value;
                left;
                right;
              ] )
      in
      assert_eq ~expected:left (choose false inverted);
      assert_eq ~expected:right (choose true inverted);
      Eval.with_record_lines st (fun () ->
          Term.charge st 16_384;
          List.iter
            (fun v ->
              let map = [ (0, v) ] in
              let expected =
                Eval.eval st
                  (Unify.face_environment names 2 map)
                  (Eval.quote st 2 inverted)
              in
              let result = Unify.substitute_faces st names 2 map inverted in
              assert_eq
                ~expected:(Eval.apply st expected set_value)
                (Eval.apply st result set_value))
            [ true; false ]);
      assert_eq ~expected:system
        (Unify.face_branch st names 2 [ (1, true) ] system);
      let extra = Eval.apply st point i in
      assert_eq ~expected:extra (choose true extra);
      let blocked =
        Term.VBlocked
          ( union,
            Term.spine_of [ set_value; i; j; set_value; left; right ],
            Term.fresh_meta st )
      in
      assert_eq ~expected:blocked (choose true blocked);
      let maps = [ [ (0, false) ]; [ (0, true) ] ] in
      Unify.compare_faces st names 2 maps point system (fun map a b ->
          let generic value =
            Eval.apply st
              (Unify.substitute_faces st names 2 map value)
              (Term.VDef (Term.erased, []))
          in
          assert_eq ~expected:(generic point) a;
          assert_eq ~expected:(generic system) b);
      st.Term.fuel <- 0;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (choose true point)));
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
          { Term.equiv_fun = -1; Term.fst = -1; Term.snd = -1; Term.proof = -1 }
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
        [ Term.Reference; Term.Projection; Term.Cached; Term.Native ]);
  it "should compare partial elements only where their face holds" (fun () ->
      let st = Term.create () in
      let zero, one, _, join, negate = interval st in
      let axiom name type_ =
        Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
          Term.Axiom
      in
      let interval_type = axiom "I" set in
      let is_one =
        axiom "IsOne" (Term.Pi (Term.explicit "_", Term.Def interval_type, set))
      in
      let carrier = axiom "A" set in
      let proof = { (Term.explicit "o") with Term.irrelevant = true } in
      (* [Partial φ A] and [Sub : (φ : I) → Partial φ A → Set]. *)
      let partial face =
        Term.VPi
          ( proof,
            Term.VDef (is_one, [ Term.EApp { Term.operand_raw = face } ]),
            { Term.env = []; Term.body = Term.Def carrier } )
      in
      let sub =
        axiom "Sub"
          (Term.Pi
             ( Term.explicit "φ",
               Term.Def interval_type,
               Term.Pi
                 ( Term.explicit "u",
                   Term.Pi
                     ( proof,
                       Term.App (Term.Def is_one, Term.Var 0),
                       Term.Def carrier ),
                   set ) ))
      in
      (* [λ _ → f r] in a context [i, f]. *)
      let i = variable 0 and f = variable 1 in
      let constant point =
        Term.VLam
          ( proof,
            {
              Term.env =
                [ { Term.operand_raw = point }; { Term.operand_raw = f } ];
              Term.body = Term.App (Term.Var 2, Term.Var 1);
            } )
      in
      let at_i = constant i and at_one = constant one in
      let at_zero = constant zero in
      (* [i : I], [f : I → A], and the variables of function eta in [A]. *)
      let variable_type = function
        | 0 -> Term.VDef (interval_type, [])
        | 1 ->
            Term.VPi
              ( Term.explicit "_",
                Term.VDef (interval_type, []),
                { Term.env = []; Term.body = Term.Def carrier } )
        | _ -> Term.VDef (carrier, [])
      in
      let equal face left right =
        Unify.equate_argument st ~variable_type 2 (partial face) left right
      in
      let sub_of face element =
        Term.VDef
          ( sub,
            [
              Term.EApp { Term.operand_raw = element };
              Term.EApp { Term.operand_raw = face };
            ] )
      in
      (* Before [IsOne] is bound, partial elements are ordinary functions. *)
      mismatch (fun () -> equal i at_i at_one);
      mismatch (fun () ->
          Unify.equate_types st ~variable_type 2 (sub_of i at_i)
            (sub_of i at_one));
      st.Term.faces <-
        {
          Term.is_one;
          Term.path = -1;
          Term.path_elim = -1;
          Term.union = -1;
          Term.transport = -1;
          Term.hcomp = -1;
          Term.endpoints =
            {
              Term.zero = (match zero with Term.VDef (id, _) -> id | _ -> -1);
              Term.one = (match one with Term.VDef (id, _) -> id | _ -> -1);
              Term.min = -1;
              Term.max = -1;
            };
        };
      (* [f i] and [f i1] agree where [i = i1], and [f i0] does not. *)
      equal i at_i at_one;
      mismatch (fun () -> equal i at_i at_zero);
      equal (negate i) at_i at_zero;
      mismatch (fun () -> equal (join i (negate i)) at_i at_one);
      (* Nothing is compared on the empty face. *)
      equal zero at_one at_zero;
      Unify.equate_types st ~variable_type 2 (sub_of i at_i) (sub_of i at_one);
      mismatch (fun () ->
          Unify.equate_types st ~variable_type 2 (sub_of i at_i)
            (sub_of i at_zero));
      (* A face that waits for a metavariable compares nothing yet. *)
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      mismatch (fun () -> equal hole at_i at_one);
      (* An irrelevant domain other than [IsOne φ] is an ordinary function. *)
      mismatch (fun () ->
          Unify.equate_argument st ~variable_type 2
            (Term.VPi
               ( proof,
                 Term.VDef (carrier, []),
                 { Term.env = []; Term.body = Term.Def carrier } ))
            at_i at_one));
  it "should place the interval universe below the strict universes only"
    (fun () ->
      let st = Term.create () in
      let leq left right = Unify.sort_leq st 0 left right in
      assert_eq ~expected:false
        (leq Term.VInterval_universe (Term.VUniverse Term.zero_level));
      assert_eq ~expected:true
        (leq Term.VInterval_universe (Term.VStrict Term.zero_level));
      assert_eq ~expected:true
        (leq (Term.VUniverse Term.zero_level) (Term.VStrict Term.zero_level));
      assert_eq ~expected:false
        (leq (Term.VStrict Term.zero_level) (Term.VUniverse Term.zero_level));
      assert_eq ~expected:false (leq (Term.VStrict_omega 0) (Term.VOmega 0));
      assert_eq ~expected:true (leq (Term.VOmega 0) (Term.VStrict_omega 0)));
  it "should give functions out of the interval the sort of their codomain"
    (fun () ->
      let st = Term.create () in
      let pi domain codomain = Unify.pi_sort st 0 domain codomain in
      assert_eq ~expected:(Term.VUniverse Term.zero_level)
        (pi Term.VInterval_universe (Term.VUniverse Term.zero_level));
      assert_eq ~expected:(Term.VStrict Term.zero_level)
        (pi Term.VInterval_universe Term.VInterval_universe);
      assert_eq ~expected:(Term.VStrict Term.zero_level)
        (pi (Term.VUniverse Term.zero_level) Term.VInterval_universe);
      assert_eq ~expected:(Term.VStrict_omega 0)
        (pi Term.VInterval_universe (Term.VUniverse (variable 0)));
      assert_eq ~expected:(Term.VProposition Term.zero_level)
        (pi Term.VInterval_universe (Term.VProposition Term.zero_level));
      assert_eq ~expected:(Term.VStrict Term.zero_level)
        (pi Term.VInterval_universe (Term.VStrict Term.zero_level));
      (* An omega on either side makes the function type a strict omega. *)
      assert_eq ~expected:(Term.VStrict_omega 1)
        (pi Term.VInterval_universe (Term.VOmega 1));
      assert_eq ~expected:(Term.VStrict_omega 2)
        (pi (Term.VOmega 2) Term.VInterval_universe));
  it "should follow funSort for sizes, strict sorts, and omegas" (fun () ->
      let st = Term.create () in
      let pi domain codomain = Unify.pi_sort st 0 domain codomain in
      let one = Eval.level_successor st Term.zero_level in
      let level_of = function
        | Term.VUniverse level | Term.VProposition level | Term.VStrict level ->
            level
        | _ -> fail "expected a sort with a level"
      in
      assert_eq ~expected:(Term.VOmega 2)
        (pi Term.VSize_universe (Term.VOmega 2));
      assert_eq ~expected:(Term.VOmega 1)
        (pi (Term.VOmega 1) Term.VSize_universe);
      assert_eq ~expected:(Term.VStrict_omega 0)
        (pi (Term.VStrict_omega 0) (Term.VUniverse Term.zero_level));
      assert_eq ~expected:(Term.VStrict_omega 1)
        (pi (Term.VUniverse Term.zero_level) (Term.VStrict_omega 1));
      (match pi (Term.VStrict Term.zero_level) (Term.VUniverse one) with
      | Term.VStrict level -> require (Unify.convertible st 0 level one) "SSet₁"
      | _ -> fail "a function from a strict sort left the strict sorts");
      let successor sort = Unify.successor_sort st sort in
      (match successor (Term.VStrict Term.zero_level) with
      | Term.VStrict level -> require (Unify.convertible st 0 level one) "SSet₁"
      | _ -> fail "the sort of SSet is SSet₁");
      assert_eq ~expected:(Term.VStrict_omega 4)
        (successor (Term.VStrict_omega 3));
      assert_eq ~expected:true
        (Unify.convertible st 0 one
           (level_of (successor Term.VInterval_universe)));
      (match successor Term.VInterval_universe with
      | Term.VStrict _ -> ()
      | _ -> fail "the sort of IUniv is SSet₁");
      (match successor Term.VLevel_universe with
      | Term.VUniverse level ->
          require (Unify.convertible st 0 level one) "Set₁"
      | _ -> fail "the sort of LevelUniv is Set₁");
      assert_eq ~expected:(Term.VOmega 0) (successor Term.VSize_universe));
  it "should relate the remaining sorts only to themselves and strict omegas"
    (fun () ->
      let st = Term.create () in
      let leq left right = Unify.sort_leq st 0 left right in
      assert_eq ~expected:true
        (leq (Term.VUniverse Term.zero_level) (Term.VStrict_omega 0));
      assert_eq ~expected:true (leq Term.VLevel_universe Term.VLevel_universe);
      assert_eq ~expected:true (leq Term.VSize_universe Term.VSize_universe);
      assert_eq ~expected:false
        (leq Term.VSize_universe (Term.VUniverse Term.zero_level));
      assert_eq ~expected:false
        (leq Term.VLevel_universe (Term.VUniverse Term.zero_level)))
