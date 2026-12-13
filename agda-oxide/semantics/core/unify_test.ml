let describe, require, equal_int = Test.(describe, require, equal_int)
let raises, fail, assert_eq = Test.(raises, fail, assert_eq)

open Term

let () =
  describe "unify" @@ fun it ->
  let set = Sort (Universe (Def level_zero)) in

  let set_value = VSort (VUniverse zero_level) in

  let eval st = Eval.eval st in

  let variable level = VRigid (level, []) in
  (* The variable types of a comparison that never reaches a variable head. *)
  let no_variable_type _ = fail "unexpected variable head" in

  let mismatch action =
    raises ~expected:"Term.Mismatch"
      ~matches:(function Mismatch -> true | _ -> false)
      action
  in

  let record_fixture st ~name ~parameters type_ constructor_type fields =
    let add name type_ definition =
      add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
    in
    let info =
      {
        parameters;
        indices = 0;
        constructors = [||];
        record = true;
        eta = true;
        projections = [||];
        transport_parameters = [||];
        irrelevant = [||];
        positive = [||];
        defined = false;
      }
    in
    let record = add name type_ (Datatype info) in
    let constructor =
      add (name ^ ".make") (constructor_type record)
        (Constructor
           {
             datatype = record;
             ordinal = 0;
             parameters;
             fields = List.length fields;
             index_fields = None;
           })
    in
    info.constructors <- [| constructor |];
    info.projections <-
      Array.of_list
        (List.map
           (fun (name, _, type_) -> add name (type_ record) Axiom)
           fields);
    info.irrelevant <-
      Array.of_list (List.map (fun (_, irrelevant, _) -> irrelevant) fields);
    info.defined <- true;
    (record, constructor)
  in

  let unit_record st =
    record_fixture st ~name:"Unit" ~parameters:0 set (fun id -> Def id) []
  in

  it
    "should reuse open record lines only at the entry solutions of one \
     comparison" (fun () ->
      let st = create ~eval_mode:Native () in
      let binder = explicit "_" in
      let record, _ =
        record_fixture st ~name:"R" ~parameters:1
          (Pi (binder, set, set))
          (fun id -> Pi (binder, set, App (Def id, Var 0)))
          []
      in
      st.faces <- { st.faces with path = record };
      let meta = fresh_meta st in
      let family =
        VLam (binder, { env = []; body = App (Def record, Meta meta) })
      in
      let read st =
        let #(size, line) = Eval.open_record_line st family in
        equal_int ~expected:0 size;
        line
      in
      let empty st =
        let cache = st.scope in
        equal_int ~expected:(-1) cache.opening_at;
        equal_int ~expected:0 cache.line_count;
        require
          (Array.for_all Option.is_none cache.lines)
          "retained a record line"
      in
      Eval.with_record_lines st (fun () ->
          let first = read st in
          require (read st == first) "reopened the same family";
          Eval.with_operand_capture st ~quotation:erased ~return:None (fun () ->
              let fresh = read st in
              assert_eq ~expected:first fresh;
              require (fresh != first) "reused an opening while capturing";
              equal_int ~expected:1 st.scope.line_count);
          empty (fork st ~fuel:100);
          assert_eq ~expected:Unify.Fits
            (Unify.trial ~commit:false st (fun () ->
                 Unify.set_solution st meta set_value;
                 assert_eq
                   ~expected:(VDef (record, [ EApp set_value ]))
                   (read st)));
          require (read st == first) "lost the entry state after rollback";
          assert_eq ~expected:(VDef (record, [ EApp (VFlex (meta, [])) ])) first;
          for n = 1 to 4 do
            let other =
              VLam (binder, { env = []; body = App (Def record, Lit (Nat n)) })
            in
            let #(_, opened) = Eval.open_record_line st other in
            assert_eq ~expected:(VDef (record, [ EApp (VLit (Nat n)) ])) opened
          done;
          let reopened = read st in
          require (reopened != first) "failed to evict an older opening";
          assert_eq ~expected:first reopened);
      empty st;
      mismatch (fun () ->
          Eval.with_record_lines st (fun () ->
              ignore (read st);
              raise Mismatch));
      empty st;
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () ->
          Eval.with_record_lines st (fun () ->
              ignore (read st);
              st.fuel <- 0;
              ignore (read st)));
      empty st);

  it "should isolate a cached subtree bound from earlier siblings and solves"
    (fun () ->
      let st = create ~eval_mode:Native () in
      st.faces <- { st.faces with path = erased };
      let meta = fresh_meta st in
      let shared = VCon (erased, [ variable 5; VFlex (meta, []) ]) in
      let family level =
        VCon
          ( erased,
            variable level
            :: (List.init 254 (fun i -> VLit (Nat i)) @ [ shared ]) )
      in
      let empty st =
        require (Option.is_none st.scope.bounds) "retained a bound"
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
            empty (fork st ~fuel:1000);
            assert_eq ~expected:Unify.Fits
              (Unify.trial ~commit:false st (fun () ->
                   Unify.set_solution st meta (variable 31);
                   ignore (read 32)));
            equal_int ~expected:next (read 6);
            next)
      in
      equal_int ~expected:1 next;
      require (next < first) "revisited the shared subtree";
      empty st;
      mismatch (fun () ->
          Eval.with_record_lines st (fun () ->
              ignore (Eval.transport_bound st (family 1));
              raise Mismatch));
      empty st;
      Unify.set_solution st meta (variable 41);
      ignore (read 42));

  it "should compare copies of shared captures only inside one conversion"
    (fun () ->
      List.iter
        (fun eval_mode ->
          let st = create ~eval_mode ~max_steps:200_000 () in
          st.faces <- { st.faces with path = erased };
          let binder = explicit "x" and body = Var 1 in
          let rec copy n leaf =
            if n = 0 then leaf
            else
              let child = copy (n - 1) leaf in
              VRigid (0, [ EApp child; EApp child ])
          in
          let close v = VLam (binder, { body; env = [ v ] }) in
          let make slot = close (copy 22 (variable slot)) in
          let left = make 1 and right = make 1 in
          let different = make 2 in
          let meta = fresh_meta st in
          let captured () = close (copy 22 (VFlex (meta, []))) in
          let empty st =
            equal_int ~expected:0 (Array.length st.scope.captures);
            equal_int ~expected:(-1) st.scope.capture_after
          in
          Eval.with_record_lines st (fun () ->
              charge st 8192;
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
                assert_eq ~expected:None st.metas.(meta).solution
              in
              check_assignment 1 different;
              (* Each mismatch defers the next graph comparison. *)
              charge st 256;
              check_assignment 2 left);
          empty st;
          Eval.with_record_lines st (fun () ->
              charge st 8192;
              let start = st.fuel in
              require
                (Unify.convertible st 3 left right)
                "equal copies differed";
              require (start - st.fuel < 2048) "opened the repeated tree";
              require (Array.length st.scope.captures > 0) "no shared subgraphs";
              empty (fork st ~fuel:100);
              require
                (not (Unify.convertible st 3 left different))
                "ignored a different leaf");
          empty st;
          mismatch (fun () ->
              Eval.with_record_lines st (fun () ->
                  charge st 8192;
                  Unify.equate st 3 left right;
                  Unify.equate st 3 left different));
          empty st)
        [ Reference; Cached; Native; Projection ]);
  it "should compare both the call and its result in a captured environment"
    (fun () ->
      let st = create () in
      st.call_inference <- Lossy;
      let body = Var 1 in
      let close f arg result =
        { body; env = [ VCall (f, [ EApp (variable arg) ], variable result) ] }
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
      let st = create ~max_steps:40_000 () in
      st.faces <- { st.faces with path = erased };
      let binder = explicit "x" and body = Var 1 in
      let close v = VLam (binder, { body; env = [ v ] }) in
      let m = fresh_meta st in
      let x = close (VFlex (m, [])) and y = close (variable 0) in
      Eval.with_record_lines st (fun () ->
          charge st 8192;
          assert_eq ~expected:Unify.Fits
            (Unify.trial ~commit:false st (fun () ->
                 Unify.equate st 1 x (close (VLit (Nat 3)))));
          assert_eq ~expected:None st.metas.(m).solution;
          require (not (Unify.convertible st 1 x y)) "stale solution";
          charge st 8192;
          Unify.equate st 1 x (close (VLit (Nat 4)));
          assert_eq ~expected:(Some (VLit (Nat 4))) st.metas.(m).solution);
      raises ~expected:"step limit"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () ->
          Eval.with_record_lines st (fun () ->
              charge st (st.fuel - 1);
              Unify.equate st 1 (close (variable 0)) (close (variable 0))));
      equal_int ~expected:(-1) st.scope.capture_after;
      equal_int ~expected:0 (Array.length st.scope.captures));

  (* A case function with one constructor case, [select chosen x = x]. *)
  let selection ?(result_type = fun _ -> set) st =
    let add name type_ definition =
      add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
    in
    let info =
      {
        parameters = 0;
        indices = 0;
        constructors = [||];
        record = false;
        eta = false;
        projections = [||];
        transport_parameters = [||];
        irrelevant = [||];
        positive = [||];
        defined = true;
      }
    in
    let data = add "Choice" set (Datatype info) in
    let chosen =
      add "chosen" (Def data)
        (Constructor
           {
             datatype = data;
             ordinal = 0;
             parameters = 0;
             fields = 0;
             index_fields = None;
           })
    in
    info.constructors <- [| chosen |];
    let tree =
      Bind
        (Bind
           (Split
              {
                slot = 0;
                data;
                branches = [: Some (0, Body (Var 0)) :];
                index_refinements = None;
              }))
    in
    let result = result_type data in
    let type_ =
      Pi (explicit "choice", Def data, Pi (explicit "x", result, result))
    in
    let select =
      add "select" type_
        (Function { tree = Some tree; constant = None; builtin = None })
    in
    let call choice argument =
      eval st [ argument; choice ] (App (App (Def select, Var 1), Var 0))
    in
    (call, VCon (chosen, []))
  in

  let datatype_family st =
    let type_ = Pi (explicit "A", set, Pi (explicit "B", set, set)) in
    add_global st ~name:"Pair" ~type_ ~type_value:(eval st [] type_)
      (Datatype
         {
           parameters = 2;
           indices = 0;
           constructors = [||];
           record = false;
           eta = false;
           projections = [||];
           transport_parameters = [||];
           irrelevant = [||];
           positive = [||];
           defined = true;
         })
  in

  let naturals st =
    let add name type_ definition =
      add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
    in
    let info =
      {
        parameters = 0;
        indices = 0;
        constructors = [||];
        record = false;
        eta = false;
        projections = [||];
        transport_parameters = [||];
        irrelevant = [||];
        positive = [||];
        defined = true;
      }
    in
    let datatype = add "Nat" set (Datatype info) in
    let nat = Def datatype in
    let constructor name ordinal fields type_ =
      add name type_
        (Constructor
           { datatype; ordinal; parameters = 0; fields; index_fields = None })
    in
    let zero = constructor "zero" 0 0 nat in
    let suc = constructor "suc" 1 1 (Pi (explicit "n", nat, nat)) in
    info.constructors <- [| zero; suc |];
    bind_naturals st ~zero ~suc;
    (datatype, zero, suc)
  in

  let addition st ~name ~builtin datatype suc =
    let nat = Def datatype in
    let type_ = Pi (explicit "n", nat, Pi (explicit "m", nat, nat)) in
    let fn = { tree = None; constant = None; builtin } in
    let id =
      add_global st ~name ~type_ ~type_value:(eval st [] type_) (Function fn)
    in
    let recursive_call = App (App (Def id, Var 0), Var 1) in
    fn.tree <-
      Some
        (Bind
           (Bind
              (Split
                 {
                   slot = 0;
                   data = datatype;
                   branches =
                     [:
                       Some (0, Body (Var 0));
                       Some (1, Body (App (Con suc, recursive_call)));
                     :];
                   index_refinements = None;
                 })));
    fun left right -> eval st [ right; left ] (App (App (Def id, Var 1), Var 0))
  in

  let literal_cases st datatype cases fallback =
    let nat = Def datatype in
    let type_ = Pi (explicit "choice", nat, Pi (explicit "input", nat, nat)) in
    let tree = Bind (Bind (Split_literal { slot = 0; cases; fallback })) in
    let id =
      add_global st ~name:"literalCases" ~type_ ~type_value:(eval st [] type_)
        (Function { tree = Some tree; constant = None; builtin = None })
    in
    fun choice input ->
      eval st [ input; choice ] (App (App (Def id, Var 1), Var 0))
  in

  (* A record with eta and two fields; the second is irrelevant when asked. *)
  let pair st ~irrelevant =
    let add name type_ definition =
      add_global st ~name ~type_ ~type_value:(Eval.eval st [] type_) definition
    in
    let record =
      add "Pair" set
        (Datatype
           {
             parameters = 0;
             indices = 0;
             constructors = [||];
             record = true;
             eta = true;
             projections = [||];
             transport_parameters = [||];
             irrelevant = [||];
             positive = [||];
             defined = false;
           })
    in
    let constructor =
      add "_,_"
        (Pi (explicit "a", set, Pi (explicit "b", set, Def record)))
        (Constructor
           {
             datatype = record;
             ordinal = 0;
             parameters = 0;
             fields = 2;
             index_fields = None;
           })
    in
    let projection name =
      add name
        (Pi (explicit "p", Def record, set))
        (Function { tree = None; constant = None; builtin = None })
    in
    let first = projection "fst" in
    let second = projection "snd" in
    (match (global st record).definition with
    | Datatype info ->
        info.constructors <- [| constructor |];
        info.projections <- [| first; second |];
        if irrelevant then info.irrelevant <- [| false; true |];
        info.defined <- true
    | _ -> fail "not a datatype");
    (constructor, first, second)
  in
  it "should distinguish a successful probe from mismatch and blocking"
    (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let hole = VFlex (meta, []) in
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 0 hole set_value);
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 1 hole (variable 0));
      assert_eq ~expected:Unify.Different
        (Unify.probe_equate st 0 set_value (VDef (level_type, [])));
      assert_eq ~expected:false (meta_solved st meta);
      assert_eq ~expected:[] (postponed st));
  it "should restore assignments and constraints after a failed trial"
    (fun () ->
      let st = create () in
      let stalled = fresh_meta st in
      Unify.equate st 1 (VFlex (stalled, [])) (variable 0);
      let saved = postponed st in
      let hole = fresh_meta st in
      let function_type domain body =
        VPi (explicit "_", domain, { env = []; body })
      in
      let left = function_type (VFlex (hole, [])) set in
      let right = function_type set_value (Def level_type) in
      let fuel = remaining_steps st in
      require
        (not (Unify.try_equate st 1 left right))
        "mismatched result committed";
      require (not (meta_solved st hole)) "a failed trial assigned the domain";
      equal_int ~expected:0 (solved_count st);
      require (postponed st == saved) "a prior constraint changed";
      require (remaining_steps st < fuel) "the trial refunded its work";
      require
        (Unify.try_equate st 1 left (function_type set_value set))
        "a matching result was rejected";
      require (meta_solved st hole) "a successful trial lost its assignment";
      require (postponed st == saved) "success discarded a prior constraint");
  it "should reclaim pruned metavariables after an undecided trial" (fun () ->
      let st = create () in
      let hole = fresh_meta st in
      let x = variable 0 and y = variable 1 in
      let repeated = VFlex (hole, [ EApp x; EApp y; EApp x ]) in
      require
        (not (Unify.try_equate st 2 repeated x))
        "an undecided trial committed";
      equal_int ~expected:1 (meta_count st);
      equal_int ~expected:0 (solved_count st);
      require (not (meta_solved st hole)) "pruning survived the rollback";
      require (postponed st = []) "the speculative equation survived";
      equal_int ~expected:1 (fresh_meta st));
  it "should let an outer trial undo what a nested trial committed" (fun () ->
      let st = create () in
      let hole = fresh_meta st and other = fresh_meta st in
      let x = variable 0 and y = variable 1 in
      let repeated = VFlex (hole, [ EApp x; EApp y; EApp x ]) in
      let outer =
        Unify.trial ~commit:false st (fun () ->
            (* The inner trial waits on the pruned equation and is undone. *)
            require
              (Unify.trial ~commit:true st (fun () ->
                   Unify.equate st 2 repeated x)
              = Unify.Waits)
              "the pruned equation did not wait";
            equal_int ~expected:2 (meta_count st);
            require (postponed st = []) "the inner equation survived";
            (* This one commits into the outer trial. *)
            require
              (Unify.trial ~commit:true st (fun () ->
                   Unify.equate st 2 (VFlex (other, [])) set_value)
              = Unify.Fits)
              "a solvable equation did not fit";
            require (meta_solved st other) "the inner commit was lost")
      in
      require (outer = Unify.Fits) "the outer trial did not fit";
      require (not (meta_solved st other)) "the outer rollback kept a solution";
      equal_int ~expected:2 (meta_count st);
      equal_int ~expected:0 (solved_count st);
      require (postponed st = []) "a speculative equation survived");
  it "should roll back a probe that exhausts the metavariable budget" (fun () ->
      let st = create ~max_metas:2 () in
      let hole = fresh_meta st and family = fresh_meta st in
      let x = variable 0 and y = variable 1 in
      let repeated = VFlex (family, [ EApp x; EApp y; EApp x ]) in
      let pi domain codomain =
        VPi (explicit "_", domain, { env = [ codomain ]; body = Var 1 })
      in
      let hole = VFlex (hole, []) in
      set_origin st 19;
      raises ~expected:"metavariable budget"
        ~matches:(function Resource_exhausted Metas -> true | _ -> false)
        (fun () ->
          ignore (Unify.probe_equate st 2 (pi hole repeated) (pi set_value x)));
      equal_int ~expected:19 (origin st);
      equal_int ~expected:0 (depth st);
      equal_int ~expected:0 (solved_count st);
      assert_eq ~expected:[] (postponed st);
      assert_eq ~expected:false (Unify.convertible st 2 hole set_value);
      assert_eq ~expected:true (Unify.try_equate st 2 hole set_value));
  it "should ensure that pattern equations are solved by renaming" (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let x = variable 0 in
      (* ?m x =?= x → x gives ?m := λ x. x → x *)
      Unify.equate st 1
        (VFlex (meta, [ EApp x ]))
        (eval st [ x ] (Pi (explicit "_", Var 0, Var 1)));
      require (meta_solved st meta) "a pattern equation was not solved";
      require
        (Eval.quote st 0 (eval st [] (Meta meta))
        = Lam (explicit "x", Pi (explicit "_", Var 0, Var 1)))
        "the wrong solution was recorded");
  it "should ensure that projections of a variable are pattern arguments"
    (fun () ->
      let projected field = VRigid (0, [ EProj (field, 100 + field) ]) in
      (* ?m (fst p) (snd p) =?= snd p → fst p gives ?m := λ a b. b → a *)
      let st = create () in
      let meta = fresh_meta st in
      Unify.equate st 1
        (VFlex (meta, [ EApp (projected 1); EApp (projected 0) ]))
        (VPi
           ( explicit "_",
             projected 1,
             { env = [ variable 0 ]; body = Proj (Var 1, 0, 100) } ));
      require (meta_solved st meta) "projections were not taken as arguments";
      require
        (Eval.quote st 0 (eval st [] (Meta meta))
        = Lam (explicit "x", Lam (explicit "x", Pi (explicit "_", Var 0, Var 2)))
        )
        "the wrong solution was recorded";
      (* A projection that is not an argument cannot be mentioned. *)
      let st = create () in
      let meta = fresh_meta st in
      Unify.equate st 1 (VFlex (meta, [ EApp (projected 0) ])) (projected 1);
      require (not (meta_solved st meta)) "an absent projection escaped";
      (* Nor can the variable itself: it is more than the projections given. *)
      let st = create () in
      let meta = fresh_meta st in
      Unify.equate st 1 (VFlex (meta, [ EApp (projected 0) ])) (variable 0);
      require (not (meta_solved st meta)) "the whole variable escaped";
      (* The same projection twice, or the variable beside its projection, is
     no pattern. *)
      let st = create () in
      let meta = fresh_meta st in
      Unify.equate st 1
        (VFlex (meta, [ EApp (projected 0); EApp (projected 0) ]))
        (projected 0);
      require (not (meta_solved st meta)) "a repeated projection was a pattern";
      let st = create () in
      let meta = fresh_meta st in
      Unify.equate st 1
        (VFlex (meta, [ EApp (projected 0); EApp (variable 0) ]))
        (projected 0);
      require
        (not (meta_solved st meta))
        "a variable beside its projection was a pattern");
  it "should assemble an eta pair from matching postponed projections"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(frozen = false)
          ?(other = false) ?(guarded = false) ?(level = 3) ?(args = [ 0; 1 ])
          ?source ?(result = 1) ?(wrong_field = false) ?(reverse = false)
          expected =
        let st = create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (constructor_info st constructor).datatype in
        (datatype_info st data).eta <- eta;
        let projection id =
          if id = first then Some (data, 0)
          else if id = second then Some (data, 1)
          else None
        in
        let meta = fresh_meta st in
        if frozen then freeze_meta st meta;
        let head = if other then fresh_meta st else meta in
        let applied id args =
          List.rev_map (fun i -> EApp (variable i)) args |> fun spine ->
          VFlex (id, spine)
        in
        let left = applied meta [ 0; 1 ] in
        let observe level guarded left right =
          let left, right = if reverse then (right, left) else (left, right) in
          {
            level;
            left;
            right;
            origin = 0;
            inversion = 0;
            arguments = 0;
            guarded;
          }
        in
        let x, y, solution =
          match source with
          | None ->
              ( variable 0,
                variable result,
                VCon (constructor, [ variable 1; variable 0 ]) )
          | Some source ->
              ( Eval.apply_elim st (variable source) (EProj (0, first)),
                Eval.apply_elim st (variable result) (EProj (1, second)),
                variable source )
        in
        let one =
          observe 3 false (Eval.apply_elim st left (EProj (0, first))) x
        in
        let two =
          observe level guarded y
            (Eval.apply_elim st (applied head args)
               (EProj (1, if wrong_field then first else second)))
        in
        st.postponed <- [ two; one ];
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 3 left solution));
        equal_int ~expected:0 (depth st)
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
        let st = create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (constructor_info st constructor).datatype in
        (datatype_info st data).eta <- eta;
        let _, wrap =
          record_fixture st ~name:"Wrapped" ~parameters:0 set
            (fun record -> Pi (explicit "x", Def data, Def record))
            [
              ( "unwrap",
                false,
                fun record -> Pi (explicit "w", Def record, Def data) );
            ]
        in
        let projection id =
          if id = first then Some (data, 0)
          else if id = second then Some (data, 1)
          else None
        in
        let meta = fresh_meta st in
        if frozen then freeze_meta st meta;
        let argument field =
          let source, id = if field = 0 then (0, first) else (other, second) in
          EApp (VRigid (source, [ EProj (field, id) ]))
        in
        let left = VFlex (meta, List.rev_map argument fields) in
        let right = VCon (wrap, [ variable 0 ]) in
        (* Test the postponed equation before ordinary pruning can
           replace a mixed-source spine by a narrower metavariable. *)
        st.postponed <-
          [
            {
              level = 2;
              left;
              right;
              origin = 0;
              inversion = 0;
              arguments = 0;
              guarded = false;
            };
          ];
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (meta_solved st meta);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Unify.convertible st 2 left right);
        equal_int ~expected:0 (depth st)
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
          ?(other = false) expected =
        let st = create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant:false in
        let data = (constructor_info st constructor).datatype in
        let projection id =
          if id = first then Some (data, 0)
          else if id = second then Some (data, 1)
          else None
        in
        let meta = fresh_meta st in
        let fst = EApp (VRigid (0, [ EProj (0, first) ])) in
        let snd =
          EApp (VRigid ((if other then 1 else 0), [ EProj (1, second) ]))
        in
        let left =
          VFlex (meta, if swapped then [ fst; snd ] else [ snd; fst ])
        in
        let source = variable (if escape then 2 else 0) in
        let right =
          if not blocked then source
          else
            let ty = Pi (explicit "p", Def data, Def data) in
            let f =
              add_global st ~name:"observe" ~type_:ty
                ~type_value:(eval st [] ty)
                (Function { tree = None; constant = None; builtin = None })
            in
            VBlocked (f, [ EProj (0, first); EApp source ], undefined f)
        in
        st.postponed <-
          [
            {
              level = 3;
              left;
              right;
              origin = 0;
              inversion = 0;
              arguments = 0;
              guarded = false;
            };
          ];
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (meta_solved st meta);
        if expected then (
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 3 left right));
        equal_int ~expected:0 (depth st)
      in
      check true;
      check ~blocked:false true;
      check ~swapped:true true;
      check ~other:true false;
      check ~escape:true false);
  it "should restrict arguments applied to a known relevant projection"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(wrong = false)
          ?(inside = false) ?(hidden = false) expected =
        let st = create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (constructor_info st constructor).datatype in
        (datatype_info st data).eta <- eta;
        let projection id = if id = second then Some (data, 1) else None in
        let f = variable 0 and later = variable 1 in
        let meta = fresh_meta st in
        let argument = VFlex (meta, [ EApp later; EApp f ]) in
        let left = VFlex (fresh_meta st, [ EApp f ]) in
        let field = EProj (1, if wrong then first else second) in
        let args =
          if inside then [ EApp f; field; EApp argument ]
          else [ EApp argument; field ]
        in
        let right = VRigid ((if hidden then 1 else 0), args) in
        Unify.equate st 2 left right;
        assert_eq ~expected:false (meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (meta_solved st meta);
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
          ?(wrong = false) expected =
        let st = create ~max_steps:4096 () in
        let binder = { (explicit "x") with irrelevant } in
        let family = Pi (explicit "a", set, Pi (binder, set, set)) in
        let data, _ =
          record_fixture st ~name:"R" ~parameters:0 set
            (fun id -> Pi (explicit "F", family, Def id))
            [ ("F", false, fun id -> Pi (explicit "r", Def id, family)) ]
        in
        let info = datatype_info st data in
        info.eta <- false;
        let id = info.projections.(0) in
        (global st id).sealed <- sealed;
        let projection name =
          if name = id then Some (data, if wrong then 1 else 0) else None
        in
        let receiver = variable 0 and x = variable 1 and later = variable 2 in
        let meta = fresh_meta st in
        let argument = VFlex (meta, [ EApp later; EApp x; EApp receiver ]) in
        let left = VFlex (fresh_meta st, [ EApp x; EApp receiver ]) in
        let rest = [ EProj (0, id) ] in
        let right =
          VRigid (0, EApp argument :: (if partial then rest else EApp x :: rest))
        in
        Unify.equate st 3 left right;
        assert_eq ~expected:false (meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected (meta_solved st meta);
        if expected then (
          assert_eq ~expected:false (Unify.try_equate st 3 argument later);
          assert_eq ~expected:true (Unify.try_equate st 3 argument x);
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:true (Unify.convertible st 3 left right))
      in
      check true;
      check ~irrelevant:true false;
      check ~partial:true false;
      check ~sealed:true false;
      check ~wrong:true false);
  it "should prune an applied eta field only when its sibling suffices"
    (fun () ->
      let check ?(eta = true) ?(irrelevant = false) ?(whole = true)
          ?(same = false) ?(capture = false) ?(nested = false) ~expected () =
        let st = create () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (constructor_info st constructor).datatype in
        (datatype_info st data).eta <- eta;
        let projection id = if id = first then Some (data, 0) else None in
        let meta = fresh_meta st in
        let parent = if nested then [ EProj (0, first) ] else [] in
        let argument =
          VRigid (0, EApp (variable 1) :: EProj (0, first) :: parent)
        in
        let inputs = if whole then [ EApp (variable 0) ] else [] in
        let left = VFlex (meta, EApp (variable 1) :: EApp argument :: inputs) in
        let field = if same then EProj (0, first) else EProj (1, second) in
        let extra =
          if capture then
            [
              EApp
                (eval st
                   [ variable 0 ]
                   (Lam (explicit "x", Proj (Var 1, 0, first))));
            ]
          else []
        in
        let right =
          VRigid (0, (EApp (variable 1) :: extra) @ (field :: parent))
        in
        Unify.equate st 2 left right;
        assert_eq ~expected:false (meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Unify.convertible st 2 left right);
        assert_eq ~expected (meta_solved st meta);
        equal_int ~expected:0 (depth st)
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
        let st = create () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (constructor_info st constructor).datatype in
        (datatype_info st data).eta <- eta;
        let projection id = if id = second then Some (data, 1) else None in
        let meta = fresh_meta st in
        if frozen then freeze_meta st meta;
        let fst = VRigid (0, [ EProj (0, first) ]) in
        let snd = VRigid (0, [ EProj (1, second) ]) in
        let inputs = if whole then [ EApp (variable 0) ] else [] in
        let left = VFlex (meta, EApp snd :: EApp (variable 1) :: inputs) in
        let arg =
          match argument with
          | `First -> fst
          | `Second -> snd
          | `Whole -> variable 0
        in
        let right = VRigid (1, [ EApp arg ]) in
        if reverse then Unify.equate st 2 right left
        else Unify.equate st 2 left right;
        assert_eq ~expected:false (meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Unify.convertible st 2 left right);
        equal_int ~expected:0 (depth st)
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
        let st = create ~max_steps:4096 () in
        let constructor, first, second = pair st ~irrelevant in
        let data = (constructor_info st constructor).datatype in
        (datatype_info st data).eta <- eta;
        let projection id = if id = first then Some (data, 0) else None in
        let meta = fresh_meta st in
        if freeze then freeze_meta st meta;
        let observe field =
          let arg = VRigid (source, [ field ]) in
          VRigid (2, [ EApp arg; EProj (0, first) ])
        in
        let fields =
          [ observe (EProj (1, second)); observe (EProj (0, first)) ]
        in
        let inputs = if duplicate then [ EApp (variable 0) ] else [] in
        let left =
          VFlex
            ( meta,
              EApp (VCon (constructor, fields)) :: EApp (variable 0) :: inputs
            )
        in
        let right = VRigid (0, [ EProj (0, first) ]) in
        Unify.equate st 3 left right;
        assert_eq ~expected:false (meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family ~projection st);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (Unify.convertible st 3 left right);
        assert_eq ~expected (meta_solved st meta);
        equal_int ~expected:0 (depth st)
      in
      check ~expected:true ();
      check ~freeze:true ~expected:false ();
      check ~source:0 ~expected:false ();
      check ~duplicate:true ~expected:false ();
      check ~eta:false ~expected:false ();
      check ~irrelevant:true ~expected:false ());
  it "should keep the common positions of two linear variable spines" (fun () ->
      let st = create ~max_steps:4096 () in
      let meta = fresh_meta st in
      let x = variable 0 and y = variable 1 and z = variable 2 in
      let call a b = VFlex (meta, [ EApp b; EApp a ]) in
      Unify.equate st 3 (call x y) (call x z);
      Unify.equate st 3 (call x x) x;
      assert_eq ~expected:false (meta_solved st meta);
      assert_eq ~expected:true (Unify.try_stuck_family st);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st);
      assert_eq ~expected:true (Unify.convertible st 3 (call y z) y);
      assert_eq ~expected:false (Unify.convertible st 3 (call y z) z));
  it "should leave repeated and preserved spines alone" (fun () ->
      let x = variable 0 and y = variable 1 and z = variable 2 in
      let check ~preserved second =
        let st = create ~max_steps:4096 () in
        let meta = fresh_meta st in
        let call arg = VFlex (meta, [ EApp arg; EApp x ]) in
        Unify.equate st 3 (call second) (call z);
        let solve () = Unify.try_stuck_family st in
        let solved =
          if preserved then preserve_meta_scope st meta solve else solve ()
        in
        assert_eq ~expected:false solved;
        assert_eq ~expected:false (meta_solved st meta);
        equal_int ~expected:1 (meta_count st)
      in
      check ~preserved:false x;
      check ~preserved:true y);
  it "should choose the explicit field for a postponed result family" (fun () ->
      let record = variable 0 in
      let field = VRigid (0, [ EProj (0, 100) ]) in
      let run ?(extra = []) domain =
        let st = create () in
        let meta = fresh_meta st in
        let left = VFlex (meta, (EApp field :: extra) @ [ EApp record ]) in
        let right =
          VPi
            ( explicit "_",
              domain,
              { env = [ record ]; body = Proj (Var 1, 0, 100) } )
        in
        Unify.equate st 1 left right;
        assert_eq ~expected:false (meta_solved st meta);
        (st, meta, left, right)
      in
      let st, meta, left, right = run field in
      assert_eq ~expected:true (Unify.try_stuck_family st);
      assert_eq
        ~expected:
          (Lam
             (explicit "x", Lam (explicit "x", Pi (explicit "_", Var 0, Var 1))))
        (Eval.quote st 0 (eval st [] (Meta meta)));
      assert_eq ~expected:true (Unify.convertible st 1 left right);
      let st, meta, _, _ = run record in
      assert_eq ~expected:false (Unify.try_stuck_family st);
      assert_eq ~expected:false (meta_solved st meta);
      let st, meta, _, _ = run ~extra:[ EApp set_value ] field in
      assert_eq ~expected:false (Unify.try_stuck_family st);
      assert_eq ~expected:false (meta_solved st meta));
  it "should exclude duplicated record fields from a postponed family solution"
    (fun () ->
      (* In ?F x z (x , y), only z has a unique parameter outside the pair. *)
      let x = variable 0 and y = variable 1 and z = variable 2 in
      let check argument expected =
        let st = create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let carrier = datatype_family st in
        let meta = fresh_meta st in
        let record = VCon (constructor, [ y; x ]) in
        let family = VFlex (meta, [ EApp record; EApp z; EApp x ]) in
        let result = VDef (carrier, [ EApp z; EApp argument ]) in
        Unify.equate st 3 family result;
        assert_eq ~expected:false (meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (meta_solved st meta);
        assert_eq ~expected (Unify.convertible st 3 family result);
        assert_eq ~expected:0 (depth st)
      in
      check z true;
      check x false);
  it "should infer an independent family parameter beside a repeated eta pair"
    (fun () ->
      (* In [B A x y (x , y) = A], neither field can supply A.
         A duplicated field or a repeated A has no unique inverse. *)
      let x = variable 0 and y = variable 1 and a = variable 2 in
      let check ?(extra = []) ?(frozen = false) result expected =
        let st = create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let meta = fresh_meta st in
        if frozen then freeze_meta st meta;
        let record = VCon (constructor, [ y; x ]) in
        let family =
          VFlex (meta, EApp record :: EApp y :: EApp x :: EApp a :: extra)
        in
        Unify.equate st 4 family result;
        assert_eq ~expected:false (meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (meta_solved st meta);
        assert_eq ~expected (Unify.convertible st 4 family result);
        assert_eq ~expected:0 (depth st)
      in
      check a true;
      check x false;
      check y false;
      check (variable 3) false;
      check ~extra:[ EApp a ] a false;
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
        let st = create () in
        let constructor, _, _ = pair st ~irrelevant in
        let meta = fresh_meta st in
        if frozen then freeze_meta st meta;
        let record = VCon (constructor, [ y; x ]) in
        let family =
          VFlex
            ( meta,
              EApp last :: EApp record :: EApp y :: EApp x :: EApp a :: extra )
        in
        Unify.equate st 5 family result;
        assert_eq ~expected:false (meta_solved st meta);
        assert_eq ~expected (Unify.try_stuck_family st);
        assert_eq ~expected (meta_solved st meta);
        assert_eq ~expected (Unify.convertible st 5 family result);
        assert_eq ~expected:0 (depth st)
      in
      check a true;
      check ~extra:[ EApp y ] a true;
      check x false;
      check y false;
      check (variable 4) false;
      check ~last:a a false;
      check ~extra:[ EApp a ] a false;
      check ~irrelevant:true a false;
      check ~frozen:true a false);
  it "should invert an eta record constructor of variables in a family"
    (fun () ->
      (* Agda 2.8.0's [inverseSubst] maps the fields of [?F (x , y) z] to
         the projections of the parameter, so the equation is solved at
         once. *)
      let check ?(fields = fun _ -> [ variable 2; variable 1 ]) protect ~carrier
          ~expected =
        let st = create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let data = (constructor_info st constructor).datatype in
        let argument = VCon (constructor, fields st) in
        let meta = fresh_meta st in
        protect st meta;
        let family = VFlex (meta, [ EApp argument; EApp (variable 0) ]) in
        let result = VDef (carrier data, []) in
        Unify.equate st 3 family result;
        assert_eq ~expected (meta_solved st meta);
        assert_eq ~expected:false (Unify.try_stuck_family st);
        assert_eq ~expected (Unify.convertible st 3 family result)
      in
      let assignable _ _ = () and datatype id = id in
      check assignable ~carrier:datatype ~expected:true;
      check freeze_meta ~carrier:datatype ~expected:false;
      check keep_meta ~carrier:datatype ~expected:true;
      check assignable ~carrier:(fun _ -> level_type) ~expected:true;
      (* Agda 2.8.0 inverts only constructors of variables. *)
      check assignable ~carrier:datatype ~expected:false ~fields:(fun st ->
          let _, chosen = selection st in
          [ chosen; variable 1 ]));
  it "should project the fields of an inverted record argument" (fun () ->
      (* [?F (x , y) = x] solves [?F] to the first projection, also when
         a field is itself a projection or a projection of a projection of
         a variable. A repeated field variable leaves the equation open. *)
      let solve fields value =
        let st = create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let meta = fresh_meta st in
        let family = VFlex (meta, [ EApp (VCon (constructor, fields)) ]) in
        Unify.equate st 3 family value;
        (meta_solved st meta, Unify.convertible st 3 family value)
      in
      assert_eq ~expected:(true, true)
        (solve [ variable 2; variable 1 ] (variable 1));
      assert_eq ~expected:(true, true)
        (solve
           [ variable 2; VRigid (0, [ EProj (0, 100) ]) ]
           (VRigid (0, [ EProj (0, 100) ])));
      assert_eq ~expected:(true, true)
        (solve
           [ VRigid (0, [ EProj (1, 101); EProj (0, 100) ]); variable 1 ]
           (VRigid (0, [ EProj (1, 101); EProj (0, 100) ])));
      assert_eq ~expected:(false, false)
        (solve [ variable 1; variable 1 ] (variable 1));
      let first = VRigid (0, [ EProj (0, 100) ])
      and nested = VRigid (0, [ EProj (1, 101); EProj (0, 100) ]) in
      assert_eq ~expected:(false, false) (solve [ first; first ] first);
      assert_eq ~expected:(false, false) (solve [ nested; nested ] nested);
      assert_eq ~expected:(false, false) (solve [ nested; first ] nested);
      List.iter
        (fun field ->
          assert_eq ~expected:(false, false) (solve [ field; variable 1 ] field))
        [
          VRigid (0, [ EProj (4096, 100) ]);
          VRigid (0, [ EProj (4096, 101); EProj (0, 100) ]);
          VRigid (0, [ EProj (0, 101); EProj (4096, 100) ]);
        ];
      (* A field index must fit the code of its position. *)
      assert_eq ~expected:(false, false)
        (solve
           (List.init 4096 (fun index -> variable (index + 3)))
           (variable 3));
      (* An irrelevant field is not inverted. *)
      let st = create () in
      let constructor, _, _ = pair st ~irrelevant:true in
      let meta = fresh_meta st in
      let family =
        VFlex (meta, [ EApp (VCon (constructor, [ variable 2; variable 1 ])) ])
      in
      Unify.equate st 3 family (variable 1);
      assert_eq ~expected:false (meta_solved st meta));
  it "should read a field determined by an earlier argument there" (fun () ->
      (* A match on [refl : fst x ≡ fst y] refines [y] to [(fst x , snd y)].
         In [?F x (fst x , snd y)], the field [fst x] is read through [x]
         and [snd y] through the pair. Over a repeated [x] it is not. *)
      let first = VRigid (0, [ EProj (0, 100) ])
      and second = VRigid (1, [ EProj (1, 101) ]) in
      let solve arguments value =
        let st = create () in
        let constructor, _, _ = pair st ~irrelevant:false in
        let pair = VCon (constructor, [ second; first ]) in
        let meta = fresh_meta st in
        let family =
          VFlex (meta, EApp pair :: List.map (fun value -> EApp value) arguments)
        in
        Unify.equate st 2 family value;
        (meta_solved st meta, Unify.convertible st 2 family value)
      in
      assert_eq ~expected:(true, true) (solve [ variable 0 ] second);
      assert_eq ~expected:(true, true) (solve [ variable 0 ] first);
      assert_eq ~expected:(false, false)
        (solve [ variable 0; variable 0 ] second));
  it "should keep a family over a data constructor postponed" (fun () ->
      (* [?F (suc x) = Nat] has other solutions that inspect the argument. *)
      let st = create () in
      let _, chosen = selection st in
      let data =
        match chosen with
        | VCon (id, []) -> (constructor_info st id).datatype
        | _ -> fail "expected the choice constructor"
      in
      let meta = fresh_meta st in
      let family = VFlex (meta, [ EApp chosen; EApp (variable 0) ]) in
      Unify.equate st 1 family (VDef (data, []));
      assert_eq ~expected:false (Unify.try_stuck_family st);
      assert_eq ~expected:false (meta_solved st meta);
      equal_int ~expected:1 (List.length (postponed st)));
  it "should compare partial functions using their checked telescopes"
    (fun () ->
      let st = create () in
      let binder = explicit "" in
      let partial ?(last = binder) ?(result = set) name domain body =
        let type_ = Pi (binder, set, Pi (last, domain, result)) in
        let id =
          add_global st ~name ~type_ ~type_value:(eval st [] type_)
            (Function
               {
                 tree = Some (Bind (Bind (Body body)));
                 constant = None;
                 builtin = None;
               })
        in
        Eval.apply st (VDef (id, [])) (variable 0)
      in
      let left = partial "left" set (Var 1) in
      let same = partial "same" set (Var 1) in
      let different = partial "different" set (Var 0) in
      let other_domain = partial "other_domain" (Var 0) (Var 1) in
      let irrelevant =
        partial ~last:{ binder with irrelevant = true } "irrelevant" set (Var 1)
      in
      assert_eq ~expected:true (Unify.convertible st 1 left same);
      assert_eq ~expected:false (Unify.convertible st 1 left different);
      assert_eq ~expected:false (Unify.convertible st 1 left other_domain);
      assert_eq ~expected:false (Unify.convertible st 1 left irrelevant);
      assert_eq ~expected:false (Unify.convertible st 1 irrelevant left);
      let result = Pi (binder, set, set) in
      let captured = partial ~result "captured" set (Lam (binder, Var 2)) in
      let bound = partial ~result "bound" set (Lam (binder, Var 0)) in
      assert_eq ~expected:false (Unify.convertible st 1 captured bound));
  it "should solve partial function universes without leaking trial assignments"
    (fun () ->
      let st = create () in
      let binder = explicit "level" and domain = Def level_type in
      let family name =
        let type_ = Pi (binder, domain, Sort (Universe (Var 0))) in
        add_global st ~name ~type_ ~type_value:(eval st [] type_) Axiom
      in
      let carrier = family "carrier" and other = family "other" in
      let partial name family level =
        let type_ = Pi (binder, domain, Sort (Universe level)) in
        let id =
          add_global st ~name ~type_ ~type_value:(eval st [] type_)
            (Function
               {
                 tree = Some (Bind (Body (App (Def family, level))));
                 constant = None;
                 builtin = None;
               })
        in
        VDef (id, [])
      in
      let universe = fresh_meta st in
      let inferred = partial "inferred" carrier (Meta universe) in
      let expected = partial "expected" carrier (Def level_zero) in
      let different = partial "different" other (Def level_zero) in
      assert_eq ~expected:false (Unify.convertible st 0 inferred expected);
      assert_eq ~expected:Unify.Different
        (Unify.probe_equate st 0 inferred different);
      assert_eq ~expected:false (meta_solved st universe);
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 0 inferred expected);
      assert_eq ~expected:false (meta_solved st universe);
      assert_eq ~expected:true (Unify.try_equate st 0 inferred expected);
      assert_eq ~expected:true (meta_solved st universe));
  it "should compare a partial datatype with its eta-expanded alias" (fun () ->
      let st = create () in
      let data = datatype_family st and other = datatype_family st in
      let binder = explicit "" in
      let type_ = Pi (binder, set, Pi (binder, set, set)) in
      let alias name first second =
        let body = App (App (Def data, Var first), Var second) in
        add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (Function
             {
               tree = Some (Bind (Bind (Body body)));
               constant = None;
               builtin = None;
             })
      in
      let applied id = Eval.apply st (VDef (id, [])) (variable 0) in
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
      let st = create () in
      let meta = fresh_meta st in
      let x = variable 0 and y = variable 1 in
      Unify.equate st 2 (VFlex (meta, [ EApp y; EApp x; EApp x ])) y;
      require (meta_solved st meta) "a repeated variable blocked the solution";
      require
        (Eval.quote st 0 (eval st [] (Meta meta))
        = Lam (explicit "x", Lam (explicit "x", Lam (explicit "x", Var 0))))
        "the wrong solution was recorded";
      (* … and by a constant when the other side has no variable at all. *)
      let st = create () in
      let meta = fresh_meta st in
      Unify.equate st 1 (VFlex (meta, [ EApp x; EApp x ])) set_value;
      require (meta_solved st meta) "a constant was not a solution";
      (* A solution that needs the repeated variable is not chosen: it could
     mean either position. *)
      let st = create () in
      let meta = fresh_meta st in
      Unify.equate st 1 (VFlex (meta, [ EApp x; EApp x ])) x;
      require
        (not (meta_solved st meta))
        "a position was chosen for a repetition";
      require (postponed st <> []) "the equation was dropped");
  it
    "should ensure that a repetition restricts the metavariable to what is \
     mentioned" (fun () ->
      (* ?g f x y x =?= f x cannot be solved, but it shows that y is of no use;
     ?g f x y y =?= f y is then ?n f x y =?= f y, a pattern. *)
      let st = create () in
      let meta = fresh_meta st in
      let f = variable 0 and x = variable 1 and y = variable 2 in
      let applied argument = VRigid (0, [ EApp argument ]) in
      let spine last = [ EApp last; EApp y; EApp x; EApp f ] in
      Unify.equate st 3 (VFlex (meta, spine x)) (applied x);
      require (meta_solved st meta) "the metavariable was not restricted";
      (match Eval.force st (VFlex (meta, spine x)) with
      | VFlex (restricted, [ EApp _; EApp _; EApp _ ]) ->
          require (restricted <> meta) "the same metavariable"
      | _ ->
          fail "the restricted metavariable keeps f, x, and the last argument");
      Unify.equate st 3 (VFlex (meta, spine y)) (applied y);
      require
        (Eval.quote st 3 (Eval.force st (VFlex (meta, spine y)))
        = App (Var 2, Var 0))
        "the second equation did not solve it";
      (* Both equations hold of the solution. *)
      require
        (Eval.quote st 3 (Eval.force st (VFlex (meta, spine x)))
        = App (Var 2, Var 1))
        "the first equation fails for the solution";
      (* With nothing to drop, nothing is restricted. *)
      let st = create () in
      let meta = fresh_meta st in
      Unify.equate st 2 (VFlex (meta, [ EApp x; EApp x; EApp f ])) (applied x);
      require
        (not (meta_solved st meta))
        "a metavariable was restricted for nothing");
  it "should postpone narrowing until a written operand can use its scope"
    (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let f = variable 0 and x = variable 1 in
      let fn = VFlex (meta, [ EApp x; EApp f ]) in
      let application = Eval.apply st fn (VRigid (0, [ EApp x ])) in
      preserve_meta_scope st meta (fun () ->
          Unify.equate st 2 application x;
          assert_eq ~expected:false (meta_solved st meta);
          let checked = eval st [ x; f ] (Lam (explicit "u", Var 1)) in
          Unify.equate st 2 fn checked;
          assert_eq ~expected:true (meta_solved st meta);
          assert_eq ~expected:None (Unify.retry st));
      assert_eq ~expected:[] (postponed st));
  it "should release a preserved scope when checking raises" (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let f = variable 0 and x = variable 1 in
      let application =
        VFlex (meta, [ EApp (VRigid (0, [ EApp x ])); EApp x; EApp f ])
      in
      mismatch (fun () ->
          preserve_meta_scope st meta (fun () ->
              Unify.equate st 2 application x;
              raise Mismatch));
      assert_eq ~expected:false (meta_solved st meta);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:true (meta_solved st meta));
  it "should prune beside a rigid application and solve the remaining equations"
    (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let from = variable 0 and y = variable 1 and x = variable 2 in
      let to_x = VRigid (3, [ EApp x ]) in
      let inverse argument = VRigid (0, [ EApp argument ]) in
      let unknown argument =
        VFlex (meta, [ EApp argument; EApp y; EApp from ])
      in
      Unify.equate st 4 (unknown y) (inverse y);
      require (not (meta_solved st meta)) "the duplicate position was chosen";
      Unify.equate st 4 (unknown to_x) (inverse to_x);
      require (meta_solved st meta) "the unused argument was kept";
      require (Unify.retry st = None) "the pruned equations did not solve";
      require (postponed st = []) "the pruned equations remained postponed";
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
        let st = create () in
        let kept = fresh_meta st in
        let other = fresh_meta st in
        keep_meta st kept;
        let kept_value = VFlex (kept, [ EApp x ]) in
        let other_value = VFlex (other, [ EApp x ]) in
        if order then Unify.equate st 1 kept_value other_value
        else Unify.equate st 1 other_value kept_value;
        require (meta_solved st other) "the other metavariable was not solved";
        require (not (meta_solved st kept)) "the kept metavariable was solved"
      in
      either true;
      either false;
      (* Of two that are kept, the older is left. *)
      let both order =
        let st = create () in
        let older = fresh_meta st in
        let younger = fresh_meta st in
        keep_meta st older;
        keep_meta st younger;
        let older_value = VFlex (older, [ EApp x ]) in
        let younger_value = VFlex (younger, [ EApp x ]) in
        if order then Unify.equate st 1 older_value younger_value
        else Unify.equate st 1 younger_value older_value;
        require (meta_solved st younger)
          "the younger metavariable was not solved";
        require (not (meta_solved st older)) "the older metavariable was solved"
      in
      both true;
      both false;
      (* Kept is not frozen: against a value it is solved. *)
      let st = create () in
      let kept = fresh_meta st in
      keep_meta st kept;
      Unify.equate st 1 (VFlex (kept, [ EApp x ])) set_value;
      require (meta_solved st kept)
        "a kept metavariable was not solved to a value");
  it "should recover a uniquely supplied generalizable parameter" (fun () ->
      let st = create () in
      let parameter = fresh_meta st in
      keep_meta st parameter;
      let expected = VFlex (parameter, []) in
      let literal = VLit (Nat 1) in
      let fresh = fresh_meta st in
      let term = VFlex (fresh, [ EApp literal; EApp expected ]) in
      Unify.equate st 0 term expected;
      require (meta_solved st fresh) "the family did not return its parameter";
      require (not (meta_solved st parameter)) "the parameter was specialized";
      let first_argument = VLit (Nat 4) in
      let applied = VFlex (fresh, [ EApp literal; EApp first_argument ]) in
      require
        (Unify.convertible st 0 applied first_argument)
        "the solution did not project the supplied argument";
      let duplicate = fresh_meta st in
      let term =
        VFlex (duplicate, [ EApp expected; EApp literal; EApp expected ])
      in
      (* The parameter occurs under the other metavariable, so the
         equation waits instead of failing the occurs check. *)
      Unify.equate st 0 term expected;
      require (postponed st <> []) "the ambiguous equation did not wait";
      require (not (meta_solved st duplicate)) "ambiguous projection was chosen");
  it "should recover fields of a frozen generalizable parameter in either order"
    (fun () ->
      let check reverse =
        let st = create () in
        let record, constructor =
          record_fixture st ~name:"Box" ~parameters:0 set
            (fun id -> Pi (explicit "x", set, Def id))
            [ ("value", false, fun id -> Pi (explicit "b", Def id, set)) ]
        in
        let projection = (datatype_info st record).projections.(0) in
        let p = fresh_meta st and family = fresh_meta st in
        keep_meta st p;
        freeze_meta st p;
        let parameter = VFlex (p, []) in
        let call arg = VFlex (family, [ EApp (VLit (Nat 2)); EApp arg ]) in
        let box = VCon (constructor, [ call parameter ]) in
        let left, right =
          if reverse then (box, parameter) else (parameter, box)
        in
        assert_eq ~expected:Unify.Fits (Unify.probe_equate st 0 left right);
        assert_eq ~expected:0 (solved_count st);
        Unify.equate st 0 left right;
        assert_eq ~expected:false (meta_solved st p);
        assert_eq ~expected:true (meta_solved st family);
        assert_eq ~expected:[] (postponed st);
        assert_eq
          ~expected:(VRigid (0, [ EProj (0, projection) ]))
          (Eval.force st (call (variable 0)))
      in
      check true;
      check false);
  it "should preserve the order of nested fields and reject ambiguous slots"
    (fun () ->
      let st = create () in
      let p = fresh_meta st and family = fresh_meta st in
      keep_meta st p;
      let parameter = VFlex (p, []) in
      let call x = VFlex (family, [ EApp x; EApp parameter ]) in
      let literal = VLit (Nat 0) in
      let fields = [ EProj (1, 20); EProj (0, 10) ] in
      let target = VFlex (p, fields) in
      let waits term rhs =
        assert_eq ~expected:Unify.Waits (Unify.probe_equate st 0 term rhs);
        assert_eq ~expected:0 (solved_count st)
      in
      waits (call literal) target;
      freeze_meta st p;
      waits (call parameter) target;
      waits (call literal) (VFlex (p, EProj (1, 20) :: EApp literal :: fields));
      Unify.equate st 0 (call literal) target;
      assert_eq
        ~expected:(VRigid (0, fields))
        (Eval.force st (VFlex (family, [ EApp literal; EApp (variable 0) ]))));
  it "should bound field selection before installing a solution" (fun () ->
      let check st limit =
        let p = fresh_meta st and family = fresh_meta st in
        keep_meta st p;
        freeze_meta st p;
        let spine = [ EApp (VLit (Nat 2)); EApp (VFlex (p, [])) ] in
        let fields = List.init 32 (fun _ -> EProj (0, 10)) in
        raises ~expected:"projection budget"
          ~matches:(function
            | Resource_exhausted actual -> actual = limit | _ -> false)
          (fun () ->
            ignore (Unify.assign st 0 family spine (VFlex (p, fields))));
        assert_eq ~expected:0 (solved_count st)
      in
      check (create ~max_steps:12 ()) Steps;
      check (create ~max_depth:8 ()) Depth);
  it "should postpone projection of a kept parameter outside its allowed scope"
    (fun () ->
      let check ~older ~kept_result ~supplied =
        let st = create ~max_steps:1024 () in
        let first = fresh_meta st and second = fresh_meta st in
        let parameter, family =
          if older then (first, second) else (second, first)
        in
        keep_meta st parameter;
        freeze_meta st parameter;
        if kept_result then keep_meta st family;
        let parameter = VFlex (parameter, []) in
        let literal = EApp (VLit (Nat 1)) in
        let arguments =
          if supplied then [ literal; EApp parameter ] else [ literal ]
        in
        let call = VFlex (family, arguments) in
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
      let st = create () in
      let meta = fresh_meta st in
      let other = fresh_meta st in
      freeze_meta st meta;
      let x = variable 0 in
      Unify.equate st 1 (VFlex (meta, [ EApp x ])) x;
      require (not (meta_solved st meta)) "a frozen metavariable was solved";
      require (postponed st <> []) "the equation was dropped";
      (* It is equal to itself, and another metavariable may be solved to it. *)
      Unify.equate st 1 (VFlex (meta, [ EApp x ])) (VFlex (meta, [ EApp x ]));
      Unify.equate st 1 (VFlex (other, [ EApp x ])) (VFlex (meta, [ EApp x ]));
      require (meta_solved st other) "nothing may be solved to a frozen one";
      require (not (meta_solved st meta)) "a frozen metavariable was solved";
      (* As an argument it is as good as a variable:
     ?n (?frozen x) x =?= ?frozen x is solved by the first projection. *)
      let st = create () in
      let frozen = fresh_meta st in
      let solvable = fresh_meta st in
      freeze_meta st frozen;
      let fixed = VFlex (frozen, [ EApp x ]) in
      Unify.equate st 1 (VFlex (solvable, [ EApp x; EApp fixed ])) fixed;
      require (meta_solved st solvable) "a frozen argument was no pattern";
      require
        (Eval.quote st 0 (eval st [] (Meta solvable))
        = Lam (explicit "x", Lam (explicit "x", Var 1)))
        "the wrong solution was recorded");
  it "should solve an argument equation once its common head is frozen"
    (fun () ->
      let st = create () in
      let family = fresh_meta st and index = fresh_meta st in
      let variable = variable 0 in
      let hole = VFlex (index, [ EApp variable ]) in
      let apply argument = VFlex (family, [ EApp argument ]) in
      Unify.equate st 1 (apply hole) (apply variable);
      assert_eq ~expected:false (meta_solved st index);
      freeze_meta st family;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st);
      assert_eq ~expected:true (Unify.convertible st 1 hole variable);
      assert_eq ~expected:false (meta_solved st family));
  it
    "should keep applied definitions shared across full solutions and \
     evaluation" (fun () ->
      let run eval_mode =
        let st = create ~eval_mode () in
        let head =
          add_global st ~name:"R" ~type_:set ~type_value:set_value Axiom
        in
        st.faces <- { st.faces with path = head };
        let rec tower n v =
          if n = 0 then v else tower (n - 1) (VDef (head, [ EApp v; EApp v ]))
        in
        let rhs = tower 18 (variable 0) in
        let meta = fresh_meta st in
        let before = Gc.allocated_bytes () in
        Unify.equate st 1 (VFlex (meta, [ EApp (variable 0) ])) rhs;
        let value =
          Eval.apply st (Option.get st.metas.(meta).solution) (variable 2)
        in
        require
          (Gc.allocated_bytes () -. before < 12_000_000.)
          "expanded a shared application";
        let rec check n = function
          | VDef (id, [ EApp x; EApp y ]) when id = head && n > 0 ->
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
      List.iter run [ Reference; Projection; Cached; Native ]);
  it "should leave invalid neutral solutions to the ordinary occurrence checks"
    (fun () ->
      let st = create () in
      let head =
        add_global st ~name:"R" ~type_:set ~type_value:set_value Axiom
      in
      st.faces <- { st.faces with path = head };
      let meta = fresh_meta st and spine = [ EApp (variable 0) ] in
      let test arg =
        Unify.probe_equate st 1
          (VFlex (meta, spine))
          (VDef (head, [ EApp arg ]))
      in
      assert_eq ~expected:Unify.Different (test (VFlex (meta, spine)));
      assert_eq ~expected:Unify.Waits (test (variable 1));
      assert_eq ~expected:Unify.Waits (test (variable (-1)));
      assert_eq ~expected:Unify.Fits (test (variable 0));
      assert_eq ~expected:false (meta_solved st meta);
      assert_eq ~expected:[] st.postponed;
      equal_int ~expected:0 st.depth);
  it "should share large constructor solutions only under the same binders"
    (fun () ->
      let check eval_mode ~capture ~rewrite =
        let st = create ~eval_mode () in
        let constructor, first, _ = pair st ~irrelevant:false in
        st.faces <- { st.faces with path = constructor };
        (if rewrite then
           let rule =
             add_rewrite_rule st
               {
                 proof = erased;
                 head = first;
                 uninvertible = true;
                 patterns = [ Rewrite_variable 0 ];
                 arity = 1;
                 variables = 1;
                 rhs = Var 0;
               }
           in
           activate_rewrite_rules st [ rule ]);
        let rec graph n =
          if n = 0 then variable 0
          else
            let child = graph (n - 1) in
            VDef (erased, [ EApp child; EApp child; EApp (VLit (Nat n)) ])
        in
        let shared = graph 14 in
        let under = VLam (explicit "i", { env = [ shared ]; body = Var 1 }) in
        let rhs =
          VCon (constructor, [ under; VCon (constructor, [ shared; shared ]) ])
        in
        let expected = Rename.rename_full st (-1) 1 rhs in
        let meta = fresh_meta st in
        let solve () =
          Unify.equate st 1 (VFlex (meta, [ EApp (variable 0) ])) rhs
        in
        if capture then
          Eval.with_operand_capture st ~quotation:erased ~return:None solve
        else solve ();
        match st.metas.(meta).solution with
        | Some
            (VLam
              ( _,
                {
                  body =
                    App (App (_, App (App (_, first), second)), Lam (_, inner))
                    as body;
                  _;
                } )) ->
            assert_eq ~expected body;
            assert_eq ~expected:(not (capture || rewrite)) (first == second);
            require (first != inner) "reused a term under a different binder"
        | _ -> fail "expected a solution over one variable"
      in
      List.iter
        (fun mode -> check mode ~capture:false ~rewrite:false)
        [ Reference; Projection; Cached; Native ];
      check Native ~capture:true ~rewrite:false;
      check Native ~capture:false ~rewrite:true);
  it
    "should preserve occurrence, projection and scope checks in constructor \
     solutions" (fun () ->
      let check eval_mode =
        let st = create ~eval_mode () in
        let constructor, first, _ = pair st ~irrelevant:false in
        st.faces <- { st.faces with path = constructor };
        let meta = fresh_meta st in
        let spine = [ EApp (variable 0) ] in
        let try_field field =
          Unify.probe_equate st 1
            (VFlex (meta, spine))
            (VCon (constructor, [ field; variable 0 ]))
        in
        assert_eq ~expected:Unify.Different (try_field (VFlex (meta, spine)));
        assert_eq ~expected:Unify.Waits
          (try_field (VFlex (meta, EProj (0, first) :: spine)));
        assert_eq ~expected:Unify.Waits (try_field (variable 1));
        assert_eq ~expected:Unify.Waits (try_field (variable (-1)));
        assert_eq ~expected:Unify.Fits (try_field (variable 0));
        equal_int ~expected:0 st.depth;
        assert_eq ~expected:[] st.postponed;
        assert_eq ~expected:false (meta_solved st meta)
      in
      List.iter check [ Reference; Projection; Cached; Native ]);
  it
    "should discard an unrepresentable transport level without losing the \
     constructor solution" (fun () ->
      let st = create ~eval_mode:Native () in
      let constructor, _, _ = pair st ~irrelevant:false in
      st.faces <- { st.faces with path = constructor };
      let meta = fresh_meta st in
      let b =
        {
          (explicit "x") with
          transport_levels = Open_levels (Meta meta, Def level_zero);
        }
      in
      let family = VPi (b, set_value, { env = []; body = set }) in
      Unify.equate st 0
        (VFlex (meta, []))
        (VCon (constructor, [ family; set_value ]));
      match Eval.force st (VFlex (meta, [])) with
      | VCon (_, VPi (binder, _, _) :: _) ->
          assert_eq ~expected:Unknown_levels binder.transport_levels
      | _ -> fail "missing function field");
  it "should propagate depth exhaustion during a constructor assignment"
    (fun () ->
      let st = create ~eval_mode:Native ~max_depth:32 () in
      let constructor, _, _ = pair st ~irrelevant:false in
      st.faces <- { st.faces with path = constructor };
      let meta = fresh_meta st in
      let rec nest n =
        if n = 0 then set_value
        else VCon (constructor, [ nest (n - 1); set_value ])
      in
      let rhs = nest (st.max_depth + 1) in
      raises ~expected:"depth budget"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> Unify.equate st 0 (VFlex (meta, [])) rhs);
      assert_eq ~expected:false (meta_solved st meta));
  it "should leave a constructor assignment uninstalled on fuel exhaustion"
    (fun () ->
      let st = create ~eval_mode:Native () in
      let constructor, _, _ = pair st ~irrelevant:false in
      st.faces <- { st.faces with path = constructor };
      let meta = fresh_meta st in
      let b = explicit "x" in
      let id =
        add_global st ~name:"identity"
          ~type_:(Pi (b, set, set))
          ~type_value:(eval st [] (Pi (b, set, set)))
          (Function
             {
               tree = Some (Bind (Body (Var 0)));
               constant = None;
               builtin = None;
             })
      in
      let body = App (Def id, Var 0) in
      let rhs =
        VCon (constructor, [ VLam (b, { env = []; body }); set_value ])
      in
      st.fuel <- 1;
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> Unify.equate st 0 (VFlex (meta, [])) rhs);
      assert_eq ~expected:false (meta_solved st meta));
  it "should ensure that solutions stay in scope and acyclic" (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      (* ?m =?= x: the variable is not an argument of ?m, so it would escape. *)
      Unify.equate st 1 (VFlex (meta, [])) (variable 0);
      require (not (meta_solved st meta)) "a variable escaped its scope";
      equal_int ~expected:1 (List.length (postponed st));
      let st = create () in
      let meta = fresh_meta st in
      let x = variable 0 in
      (* ?m x =?= ?m x → Set mentions ?m itself. *)
      mismatch (fun () ->
          Unify.equate st 1
            (VFlex (meta, [ EApp x ]))
            (VPi
               (explicit "_", VFlex (meta, [ EApp x ]), { env = []; body = set }))));
  it "should ensure that undecided equations are postponed, not guessed"
    (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      (* ?m Set =?= Set: both λ _. Set and λ x. x are solutions. *)
      Unify.equate st 0 (VFlex (meta, [ EApp set_value ])) set_value;
      require (not (meta_solved st meta)) "a non-pattern equation was guessed";
      equal_int ~expected:1 (List.length (postponed st));
      Unify.equate st 0
        (VFlex (meta, []))
        (eval st [] (Lam (explicit "x", Var 0)));
      require (Unify.retry st = None) "the postponed equation failed";
      equal_int ~expected:0 (List.length (postponed st));
      (* A postponed equation that turns out false is reported by retry. *)
      let st = create () in
      let meta = fresh_meta st in
      Unify.equate st 0 (VFlex (meta, [ EApp set_value ])) set_value;
      Unify.equate st 0
        (VFlex (meta, []))
        (eval st [] (Lam (explicit "x", Def level_type)));
      require (Unify.retry st <> None) "a false postponed equation was accepted");
  it "should retry earlier equations after a later one solves their blocker"
    (fun () ->
      let st = create () in
      let select, chosen = selection ~result_type:(fun id -> Def id) st in
      let x = variable 0 in
      let driver = VFlex (fresh_meta st, []) in
      let family = fresh_meta st and result = fresh_meta st in
      let applied meta argument = VFlex (meta, [ EApp argument ]) in
      let first = applied result (select (applied family x) x) in
      Unify.equate st 1 first x;
      Unify.equate st 1 (applied family (select driver x)) chosen;
      equal_int ~expected:2 (List.length (postponed st));
      Unify.equate st 1 driver chosen;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st);
      assert_eq ~expected:true
        (Unify.convertible st 1 (applied family x) chosen);
      assert_eq ~expected:true (Unify.convertible st 1 (applied result x) x));
  it "should return the original equation when a postponed call mismatches"
    (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let left = VFlex (meta, [ EApp set_value ]) in
      set_origin st 17;
      Unify.equate st 0 left set_value;
      set_origin st 29;
      Unify.equate st 0
        (VFlex (meta, []))
        (eval st [] (Lam (explicit "x", Def level_type)));
      assert_eq
        ~expected:
          (Some
             {
               level = 0;
               left;
               right = set_value;
               origin = 17;
               inversion = 0;
               arguments = 0;
               guarded = false;
             })
        (Unify.retry st);
      equal_int ~expected:29 (origin st));
  it "should compare a blocked call when its reduction returns a rigid argument"
    (fun () ->
      let st = create () in
      let select, _ = selection st in
      let choice = variable 0 in
      let result = VRigid (1, [ EApp choice ]) in
      let hole = VFlex (fresh_meta st, [ EApp choice ]) in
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
      let st = create ~max_steps:1024 () in
      let nat, _, _ = naturals st in
      let choose =
        literal_cases st nat [: (Nat 0, Body (Var 0)) :] (Body (Lit (Nat 9)))
      in
      let left = VFlex (fresh_meta st, [])
      and right = VFlex (fresh_meta st, []) in
      Unify.equate st 0
        (choose left (VLit (Nat 1)))
        (choose right (VLit (Nat 2)));
      equal_int ~expected:1 (List.length (postponed st));
      Unify.equate st 0 left (VLit (Nat 1));
      assert_eq ~expected:None (Unify.retry st);
      equal_int ~expected:1 (List.length (postponed st));
      Unify.equate st 0 right (VLit (Nat 1));
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st));
  it "should postpone when reduction can return the same blocked call"
    (fun () ->
      let st = create () in
      let select, chosen = selection st in
      let choice = variable 0 and result = variable 1 in
      let meta = fresh_meta st in
      let hole = VFlex (meta, []) in
      let stuck = select choice result in
      Unify.equate st 2 (select hole stuck) stuck;
      require (not (meta_solved st meta)) "a choice was committed prematurely";
      equal_int ~expected:1 (List.length (postponed st));
      Unify.equate st 2 hole chosen;
      require (Unify.retry st = None) "a valid reducing choice was rejected";
      require (postponed st = []) "the equation did not resume");
  it
    "should infer a blocked argument when both calls pass the same fixed result"
    (fun () ->
      let check reverse =
        let st = create () in
        let datatype, _, _ = naturals st in
        let select, chosen =
          selection ~result_type:(fun _ -> Def datatype) st
        in
        let other, _ = selection ~result_type:(fun _ -> Def datatype) st in
        let choice = variable 0 and input = variable 1 in
        let hole = VFlex (fresh_meta st, [ EApp choice ]) in
        let flexible = select hole (other input (VLit (Nat 0))) in
        let rigid = select choice (other input (VLit (Nat 0))) in
        if reverse then Unify.equate st 2 rigid flexible
        else Unify.equate st 2 flexible rigid;
        assert_eq ~expected:[] (postponed st);
        assert_eq ~expected:true (Unify.convertible st 2 hole choice);
        assert_eq ~expected:false (Unify.convertible st 2 hole chosen)
      in
      check false;
      check true);
  it
    "should keep a reducing solution available when the forwarded argument is \
     free" (fun () ->
      let st = create () in
      let datatype, _, _ = naturals st in
      let select, chosen = selection ~result_type:(fun _ -> Def datatype) st in
      let other, _ = selection ~result_type:(fun _ -> Def datatype) st in
      let choice = variable 0 and input = variable 1 in
      let prefix = fresh_meta st and suffix = fresh_meta st in
      let goal = select choice (other input (VLit (Nat 0))) in
      let prefix_hole = VFlex (prefix, []) in
      let suffix_hole = VFlex (suffix, [ EApp input; EApp choice ]) in
      Unify.equate st 2 (select prefix_hole suffix_hole) goal;
      assert_eq ~expected:false (meta_solved st prefix);
      assert_eq ~expected:false (meta_solved st suffix);
      equal_int ~expected:1 (List.length (postponed st));
      Unify.equate st 2 prefix_hole chosen;
      Unify.equate st 2 suffix_hole goal;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st));
  it "should infer a blocked argument when reduction returns a constructor"
    (fun () ->
      let check reversed =
        let st = create () in
        let select, chosen = selection ~result_type:(fun id -> Def id) st in
        let choice = variable 0 in
        let hole = VFlex (fresh_meta st, [ EApp choice ]) in
        let blocked = select hole chosen and stuck = select choice chosen in
        if reversed then Unify.equate st 1 stuck blocked
        else Unify.equate st 1 blocked stuck;
        require (Unify.convertible st 1 hole choice) "expected the rigid choice";
        require (postponed st = []) "the equation remained postponed"
      in
      check false;
      check true);
  it "should compare a function awaiting an argument with a variable by eta"
    (fun () ->
      let st = create () in
      let select, chosen = selection st in
      let id =
        match select (variable 0) set_value with
        | VBlocked (id, _, _) -> id
        | _ -> fail "expected a stuck call"
      in
      (* [select chosen] is the identity, which no variable [g] equals:
         [select chosen x = x] differs from [g x]. *)
      let partial = VDef (id, [ EApp chosen ]) in
      mismatch (fun () -> Unify.equate st 1 partial (variable 0));
      mismatch (fun () -> Unify.equate st 1 (variable 0) partial));
  it "should keep a reducing choice possible for an eta record result"
    (fun () ->
      let st = create () in
      let constructor, _, _ = pair st ~irrelevant:true in
      let data = (constructor_info st constructor).datatype in
      (datatype_info st data).irrelevant <- [| true; true |];
      let select, chosen = selection ~result_type:(fun _ -> Def data) st in
      let choice = variable 0 and meta = fresh_meta st in
      let result = VCon (constructor, [ set_value; set_value ]) in
      let hole = VFlex (meta, []) in
      Unify.equate st 1 (select hole result) (select choice result);
      require (not (meta_solved st meta)) "the choice was guessed";
      Unify.equate st 1 hole chosen;
      require (Unify.retry st = None) "the eta-equal reduction was rejected";
      require (postponed st = []) "the equality did not resume");
  it
    "should infer blocked arguments when all literal clauses return known heads"
    (fun () ->
      let st = create ~max_steps:2048 () in
      let datatype, _, _ = naturals st in
      let fixed n = Bound (Lit (Nat n), Body (Var 0)) in
      let call =
        literal_cases st datatype
          [: (Nat 0, fixed 10); (Nat 7, fixed 20); (Nat 11, fixed 30) :]
          (fixed 40)
      in
      let argument = VLit (Nat 2) in
      List.iter
        (fun (choice, expected) ->
          assert_eq ~expected:(VLit (Nat expected))
            (call (VLit (Nat choice)) argument))
        [ (0, 10); (1, 40); (7, 20); (10, 40); (11, 30); (12, 40) ];
      let x = variable 0 in
      let hole = VFlex (fresh_meta st, [ EApp x ]) in
      assert_eq ~expected:true
        (Unify.try_equate st 1 (call hole argument) (call x argument));
      assert_eq ~expected:x (Eval.force st hole);
      assert_eq ~expected:[] (postponed st));
  it "should postpone literal clauses that can return the same blocked call"
    (fun () ->
      let check ~case_returns_argument =
        let st = create ~max_steps:2048 () in
        let datatype, _, _ = naturals st in
        let constant = Body (Lit (Nat 5)) and argument = Body (Var 0) in
        let zero_case, fallback, choice =
          if case_returns_argument then (argument, constant, 0)
          else (constant, argument, 1)
        in
        let call =
          literal_cases st datatype [: (Nat 0, zero_case) :] fallback
        in
        let meta = fresh_meta st in
        let hole = VFlex (meta, []) in
        let stuck = call (variable 0) (VLit (Nat 3)) in
        Unify.equate st 1 (call hole stuck) stuck;
        assert_eq ~expected:false (meta_solved st meta);
        equal_int ~expected:1 (List.length (postponed st));
        Unify.equate st 1 hole (VLit (Nat choice));
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected:[] (postponed st)
      in
      check ~case_returns_argument:true;
      check ~case_returns_argument:false);
  it "should cancel literal prefixes without dropping the open addends"
    (fun () ->
      let st = create ~max_depth:32 ~max_steps:1024 () in
      let datatype, _, suc = naturals st in
      let add = addition st ~name:"_+_" ~builtin:(Some Nat_plus) datatype suc in
      let sum n x = add (VLit n) (variable x) in
      let equal = Unify.convertible st 2 in
      let successor x = Eval.apply st (VCon (suc, [])) x in
      List.iter
        (fun n ->
          let previous = natural_pred n in
          assert_eq ~expected:true (equal (sum n 0) (sum n 0));
          assert_eq ~expected:true
            (equal (sum n 0) (successor (sum previous 0)));
          assert_eq ~expected:false (equal (sum n 0) (sum previous 0));
          assert_eq ~expected:false (equal (sum n 0) (sum n 1));
          assert_eq ~expected:false (equal (sum n 0) (VLit n));
          assert_eq ~expected:false (equal (VLit n) (sum n 0));
          let type_ = VDef (datatype, []) in
          mismatch (fun () ->
              Unify.equate_argument st ~variable_type:no_variable_type 2 type_
                (sum n 0) (sum n 1)))
        [
          Nat 1_000_000_000;
          natural_result (Wide.of_digits ~radix:16 (String.make 32 'f'));
        ];
      assert_eq ~expected:[] (postponed st));
  it "should infer a natural addend from successors of the same neutral"
    (fun () ->
      let st = create ~max_steps:2048 () in
      let datatype, _, suc = naturals st in
      let add = addition st ~name:"_+_" ~builtin:(Some Nat_plus) datatype suc in
      let successor n = Eval.apply st (VCon (suc, [])) n in
      let right = variable 0 in
      let goal () = VFlex (fresh_meta st, []) in
      let input = goal () in
      let expected = VLit (Nat 2) in
      let known = successor (successor right) in
      let blocked = add input right in
      assert_eq ~expected:false (Unify.convertible st 1 blocked known);
      Unify.equate st 1 blocked known;
      assert_eq ~expected (Eval.force st input);
      let input = goal () in
      Unify.equate st 1 known (add input right);
      assert_eq ~expected (Eval.force st input);
      assert_eq ~expected:[] (postponed st));
  it "should keep a neutral tail when recovering an addend from a blocked sum"
    (fun () ->
      let st = create ~max_steps:2048 () in
      let datatype, _, suc = naturals st in
      let add = addition st ~name:"_+_" ~builtin:(Some Nat_plus) datatype suc in
      let select, _ = selection ~result_type:(fun _ -> Def datatype) st in
      let tail = variable 1 in
      let right = select (variable 0) tail in
      let input = VFlex (fresh_meta st, [ EApp tail ]) in
      let successor n = Eval.apply st (VCon (suc, [])) n in
      let expected = successor (successor tail) in
      Unify.equate st 2 (add input right)
        (successor (successor (add tail right)));
      assert_eq ~expected (Eval.force st input);
      assert_eq ~expected:[] (postponed st));
  it "should compare blocked sums when the second addend has a distinct head"
    (fun () ->
      let st = create ~max_steps:2048 () in
      let datatype, _, suc = naturals st in
      let add = addition st ~name:"_+_" ~builtin:(Some Nat_plus) datatype suc in
      let select, _ = selection ~result_type:(fun _ -> Def datatype) st in
      let x = variable 1 in
      let right = select (variable 0) x in
      let input = VFlex (fresh_meta st, [ EApp x ]) in
      assert_eq ~expected:true
        (Unify.try_equate st 2 (add input right) (add x right));
      assert_eq ~expected:x (Eval.force st input);
      let meta = fresh_meta st in
      let input = VFlex (meta, []) and right = add x x in
      Unify.equate st 2 (add input right) right;
      assert_eq ~expected:false (meta_solved st meta);
      equal_int ~expected:1 (List.length (postponed st));
      Unify.equate st 2 input (VLit (Nat 0));
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st));
  it "should invert addition only through a head its clauses can return"
    (fun () ->
      (* Upstream [useInjectivity]: [_+_] returns its second argument or a
         successor. [?g + r = suc l] needs [?n + r = l] after [?g := suc ?n],
         which no clause can give for distinct [l] and [r]. *)
      let st = create ~max_steps:2048 () in
      let datatype, _, suc = naturals st in
      let add = addition st ~name:"_+_" ~builtin:(Some Nat_plus) datatype suc in
      let other = addition st ~name:"plus" ~builtin:None datatype suc in
      let successor n = Eval.apply st (VCon (suc, [])) n in
      let left = variable 0 and right = variable 1 in
      let goal () = VFlex (fresh_meta st, []) in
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
      let select, _ = selection ~result_type:(fun _ -> Def datatype) st in
      let blocked_right = select (goal ()) right in
      waits (add (goal ()) blocked_right) (successor blocked_right);
      differs (add (select (goal ()) left) right) (successor right));
  (* Upstream [checkInjectivity] and [useInjectivity] on case trees: a
     function over naturals into an enumeration [a | b | c]. *)
  let enumeration st =
    let add name type_ definition =
      add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
    in
    let info =
      {
        parameters = 0;
        indices = 0;
        constructors = [||];
        record = false;
        eta = false;
        projections = [||];
        transport_parameters = [||];
        irrelevant = [||];
        positive = [||];
        defined = true;
      }
    in
    let data = add "Three" set (Datatype info) in
    let constructor ordinal name =
      add name (Def data)
        (Constructor
           {
             datatype = data;
             ordinal;
             parameters = 0;
             fields = 0;
             index_fields = None;
           })
    in
    info.constructors <-
      [| constructor 0 "a"; constructor 1 "b"; constructor 2 "c" |];
    (data, info.constructors)
  in
  let function_of st name type_ tree =
    add_global st ~name ~type_ ~type_value:(eval st [] type_)
      (Function { tree = Some tree; constant = None; builtin = None })
  in
  let on_nat nat ?(index_refinements = None) zero successor =
    Bind
      (Split
         {
           slot = 0;
           data = nat;
           branches = [: Some (0, zero); Some (1, successor) :];
           index_refinements;
         })
  in
  it "should require an active absurd helper on both sides" (fun () ->
      let st = create () in
      let arrow = Pi (explicit "x", set, set) in
      let helper name = function_of st name arrow (Bind Unreachable) in
      let a = helper "λ-1" and b = helper "λ-2" in
      let left = VBlocked (a, [ EApp (variable 0) ], rigid)
      and right = VBlocked (b, [ EApp (variable 1) ], rigid) in
      let compare expected =
        assert_eq ~expected (Unify.convertible st 2 left right)
      in
      compare false;
      (global st a).absurd_lambda <- true;
      compare false;
      (global st b).absurd_lambda <- true;
      compare true;
      (global st a).sealed <- true;
      compare false);
  it "should group the clauses of a function by the head each returns"
    (fun () ->
      let st = create ~max_steps:4096 () in
      let nat, zero, suc = naturals st in
      let three, constructors = enumeration st in
      let a = constructors.(0) and b = constructors.(1) in
      let arrow = Pi (explicit "n", Def nat, Def three) in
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
        (inverse (on_nat nat (Body (Con a)) (Body (Con b))));
      (* Without a proper match there is nothing to invert. *)
      assert_eq ~expected:None (heads (Bind (Body (Con a))));
      (* Two clauses with unknown heads make it not injective. *)
      let unknown = Body (Lam (explicit "x", Var 0)) in
      assert_eq ~expected:None (heads (on_nat nat unknown unknown));
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads (on_nat nat unknown (Body (Con b))));
      (* A variable bound inside a constructor pattern is not an argument. *)
      assert_eq ~expected:None
        (heads (on_nat nat (Body (Con a)) (Body (Var 0))));
      (* A literal with the natural builtins bound has a constructor head. *)
      assert_eq
        ~expected:(Some [ Unify.Head_constant zero; Unify.Head_constant suc ])
        (heads (on_nat nat (Body (Lit (Nat 0))) (Body (Lit (Nat 2)))));
      (* Sorts, function types, datatypes, and postulates are rigid heads;
         an argument returned unchanged is a head at its position. *)
      let postulate = function_of st "p" set (Body (Def three)) in
      let axiom =
        add_global st ~name:"q" ~type_:(Def nat)
          ~type_value:(eval st [] (Def nat)) Axiom
      in
      assert_eq
        ~expected:(Some [ Unify.Head_sort; Unify.Head_pi ])
        (heads (on_nat nat (Body set) (Body (Pi (explicit "x", set, set)))));
      assert_eq
        ~expected:
          (Some [ Unify.Head_constant three; Unify.Head_constant axiom ])
        (heads (on_nat nat (Body (Def postulate)) (Body (Def axiom))));
      assert_eq
        ~expected:(Some [ Unify.Head_constant a; Unify.Head_argument 0 ])
        (Option.map
           (List.map (fun (clause : Unify.clause) -> clause.result))
           (Unify.clause_inverse st
              (function_of st "g"
                 (Pi (explicit "n", Def nat, Pi (explicit "m", Def nat, Def nat)))
                 (Bind
                    (Bind
                       (Split
                          {
                            slot = 1;
                            data = nat;
                            branches =
                              [:
                                Some (0, Body (Con a)); Some (1, Body (Var 2));
                              :];
                            index_refinements = None;
                          }))))));
      (* An applied variable has no head, and an impossible clause none at
         all. A single-clause function is unfolded through its argument. *)
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads (on_nat nat (Body (App (Var 0, Lit (Nat 1)))) (Body (Con b))));
      assert_eq ~expected:(Some [ Unify.Head_constant b ])
        (heads (on_nat nat Unreachable (Body (Con b))));
      let identity =
        function_of st "identity"
          (Pi (explicit "n", Def nat, Def nat))
          (Bind (Body (Var 0)))
      in
      assert_eq
        ~expected:(Some [ Unify.Head_constant a; Unify.Head_constant b ])
        (heads (on_nat nat (Body (App (Def identity, Con a))) (Body (Con b))));
      (* A literal split on a computed value has an unknown head, and a
         variable matched against a literal has the literal's head. *)
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads
           (on_nat nat
              (Bound
                 ( Lit (Nat 0),
                   Split_literal
                     { slot = 1; cases = [::]; fallback = Body (Con a) } ))
              (Body (Con b))));
      assert_eq
        ~expected:(Some [ Unify.Head_constant suc; Unify.Head_constant b ])
        (heads
           (Bind
              (Split_literal
                 {
                   slot = 0;
                   cases = [: (Nat 3, Body (Var 0)) :];
                   fallback = Body (Con b);
                 })));
      (* Literal cases and their fallback are clauses of their own. *)
      let literal =
        Bind
          (Split_literal
             {
               slot = 0;
               cases = [: (Nat 3, Body (Con a)) :];
               fallback = Body (Con b);
             })
      in
      assert_eq
        ~expected:
          (Some
             [
               ([ Unify.Literal (Nat 3) ], Unify.Head_constant a);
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
              (Bound
                 ( Lit (Nat 0),
                   Split
                     {
                       slot = 1;
                       data = nat;
                       branches = [: Some (0, Body (Con a)) :];
                       index_refinements = None;
                     } ))
              (Body (Con b))));
      assert_eq
        ~expected:(Some [ Unify.Head_unknown; Unify.Head_constant b ])
        (heads
           (on_nat nat
              (Copattern { record = three; fields = [::] })
              (Body (Con b))));
      (* An index refinement makes an earlier variable a dot pattern. *)
      let forced =
        Bind
          (Bind
             (Split
                {
                  slot = 1;
                  data = nat;
                  branches =
                    [: Some (0, Body (Var 1)); Some (1, Body (Con b)) :];
                  index_refinements =
                    Some
                      [: [ (1, Lit (Nat 0)) ]; [ (2, App (Con suc, Var 0)) ] :];
                }))
      in
      assert_eq
        ~expected:
          (Some
             [
               ( [
                   Unify.Dot (Lit (Nat 0), [ Unify.Unused; Unify.Unused ]);
                   Unify.Constructor (zero, []);
                 ],
                 Unify.Head_constant zero );
               ( [
                   Unify.Dot
                     ( App (Con suc, Var 0),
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
                 (Pi (explicit "n", Def nat, Pi (explicit "m", Def nat, Def nat)))
                 forced))));
  it "should solve, fail, or postpone a blocked call by its candidate clauses"
    (fun () ->
      let st = create ~max_steps:8192 () in
      let nat, zero, suc = naturals st in
      let three, constructors = enumeration st in
      let a = constructors.(0)
      and b = constructors.(1)
      and c = constructors.(2) in
      let arrow = Pi (explicit "n", Def nat, Def three) in
      let call name tree =
        let id = function_of st name arrow tree in
        fun argument -> eval st [ argument ] (App (Def id, Var 0))
      in
      let f = call "f" (on_nat nat (Body (Con a)) (Body (Con b))) in
      let g = call "g" (on_nat nat (Body (Con a)) (Body (Con a))) in
      let hole () =
        let meta = fresh_meta st in
        (meta, VFlex (meta, []))
      in
      let constant id = VCon (id, []) in
      let probe expected left right =
        assert_eq ~expected (Unify.probe_equate st 0 left right)
      in
      (* The zero clause alone returns [a]. *)
      let meta, input = hole () in
      Unify.equate st 0 (f input) (constant a);
      require (meta_solved st meta) "the zero clause was not inverted";
      require
        (Unify.convertible st 0 (VFlex (meta, [])) (VCon (zero, [])))
        "expected zero";
      probe Unify.Fits (snd (hole ()) |> f) (constant b);
      probe Unify.Different (snd (hole ()) |> f) (constant c);
      probe Unify.Different (constant c) (snd (hole ()) |> f);
      probe Unify.Waits (snd (hole ()) |> g) (constant a);
      (* Another call of [f] stuck for good: [f] cannot reduce to itself, so
         the arguments are compared. *)
      let k =
        add_global st ~name:"k" ~type_:(Def nat)
          ~type_value:(eval st [] (Def nat)) Axiom
      in
      let stuck = f (VDef (k, [])) in
      let meta, input = hole () in
      Unify.equate st 0 (f input) stuck;
      require
        (Unify.convertible st 0 (VFlex (meta, [])) (VDef (k, [])))
        "expected the arguments to be compared";
      (* A value with no head, such as a literal without a constructor
         form, waits. *)
      probe Unify.Waits (snd (hole ()) |> f) (VLit (Character 0));
      (* A clause that waits for another argument does not reduce, so the
         inversion is undone. *)
      let two =
        function_of st "two"
          (Pi (explicit "n", Def nat, Pi (explicit "m", Def nat, Def three)))
          (Bind
             (Bind
                (Split
                   {
                     slot = 0;
                     data = nat;
                     branches =
                       [:
                         Some
                           ( 0,
                             Split
                               {
                                 slot = 1;
                                 data = nat;
                                 branches =
                                   [:
                                     Some (0, Body (Con a));
                                     Some (1, Body (Con c));
                                   :];
                                 index_refinements = None;
                               } );
                         Some (1, Body (Con b));
                       :];
                     index_refinements = None;
                   })))
      in
      let both left right =
        eval st [ right; left ] (App (App (Def two, Var 1), Var 0))
      in
      let first, left = hole () in
      let second_meta = fresh_meta st in
      let select, _ = selection ~result_type:(fun _ -> Def nat) st in
      let blocked_second =
        select (VFlex (second_meta, [])) (VFlex (fresh_meta st, []))
      in
      probe Unify.Waits (both left blocked_second) (constant a);
      assert_eq ~expected:false (meta_solved st first);
      (* A literal pattern is compared as the literal. *)
      let literal =
        function_of st "literal" arrow
          (Bind
             (Split_literal
                {
                  slot = 0;
                  cases = [: (Nat 3, Body (Con a)) :];
                  fallback = Body (Con b);
                }))
      in
      let literal_meta, input = hole () in
      Unify.equate st 0
        (eval st [ input ] (App (Def literal, Var 0)))
        (constant a);
      require
        (Unify.convertible st 0 (VFlex (literal_meta, [])) (VLit (Nat 3)))
        "expected the literal";
      let axiom =
        add_global st ~name:"ax" ~type_:(Def three)
          ~type_value:(eval st [] (Def three)) Axiom
      in
      (* A clause that needs more arguments than the call has is not used. *)
      let lazy_ =
        function_of st "lazy"
          (Pi (explicit "n", Def nat, Pi (explicit "m", Def nat, Def three)))
          (on_nat nat (Bind (Body (Con a))) (Bind (Body (Con b))))
      in
      probe Unify.Waits
        (eval st [ snd (hole ()) ] (App (Def lazy_, Var 0)))
        (VDef (axiom, []));
      (* Applied to more arguments than its patterns, a clause keeps a head
         only if no argument can eliminate it: the record constructor of a
         pair can be projected. *)
      let mk, _, _ = pair st ~irrelevant:false in
      let over =
        function_of st "over"
          (Pi (explicit "n", Def nat, Pi (explicit "r", set, set)))
          (Bind
             (Bind
                (Split
                   {
                     slot = 0;
                     data = nat;
                     branches =
                       [: Some (0, Body (Def axiom)); Some (1, Body (Var 1)) :];
                     index_refinements = None;
                   })))
      in
      let pair_value = VCon (mk, [ set_value; set_value ]) in
      probe Unify.Waits
        (eval st
           [ VLit (Nat 1); pair_value; snd (hole ()) ]
           (App (App (App (Def over, Var 2), Var 1), Var 0)))
        (VDef (axiom, [ EApp (VLit (Nat 1)) ]));
      (* A dot pattern is compared after the patterns it uses. *)
      let forced =
        function_of st "forced"
          (Pi (explicit "n", Def nat, Pi (explicit "m", Def nat, Def three)))
          (Bind
             (Bind
                (Split
                   {
                     slot = 1;
                     data = nat;
                     branches =
                       [: Some (0, Body (Con a)); Some (1, Body (Con b)) :];
                     index_refinements =
                       Some
                         [:
                           [ (1, Lit (Nat 0)) ]; [ (2, App (Con suc, Var 0)) ];
                         :];
                   })))
      in
      let index_meta, index = hole () and _, value = hole () in
      Unify.equate st 0
        (eval st [ value; index ] (App (App (Def forced, Var 1), Var 0)))
        (constant b);
      match Eval.force st (VFlex (index_meta, [])) with
      | VCon (head, [ _ ]) -> assert_eq ~expected:suc head
      | _ -> fail "expected the index to be a successor");
  it "should compare partial applications of a function by eta" (fun () ->
      (* Upstream's [equalFun]: [f ?m] and [f x] are applied to a fresh
         variable and unfold, so their arguments are not compared. *)
      let st = create ~max_steps:4096 () in
      let nat, _, _ = naturals st in
      let unknown = Body (Lam (explicit "y", Var 0)) in
      let f =
        function_of st "f"
          (Pi (explicit "n", Def nat, Pi (explicit "m", Def nat, Def nat)))
          (Bind (on_nat nat unknown unknown))
      in
      let partial argument = VDef (f, [ EApp argument ]) in
      let meta = fresh_meta st in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 1
           (partial (VFlex (meta, [])))
           (partial (variable 0)));
      assert_eq ~expected:Unify.Fits
        (Unify.probe_equate st 1 (partial (variable 0)) (partial (variable 0)));
      (* A datatype does not reduce, so its arguments are compared. *)
      let pair = datatype_family st in
      assert_eq ~expected:Unify.Different
        (Unify.probe_equate st 2
           (VDef (pair, [ EApp (variable 1) ]))
           (VDef (pair, [ EApp (variable 0) ]))));
  it "should compare nested partial applications once at each depth" (fun () ->
      let compare eval_mode solve ~max_steps ~max_depth =
        let st = create ~eval_mode ~max_steps ~max_depth () in
        let binder = explicit "_" in
        let arrow = Pi (binder, set, set) in
        let wrap =
          function_of st "wrap"
            (Pi (binder, arrow, arrow))
            (Bind (Bind (Body (App (Var 1, Var 0)))))
        in
        let leaf = variable 0 in
        let rec nest n =
          if n = 0 then leaf else VDef (wrap, [ EApp (nest (n - 1)) ])
        in
        let left = nest 32 and right = nest 32 in
        if solve then Unify.equate st 1 left right
        else assert_eq ~expected:true (Unify.convertible st 1 left right);
        equal_int ~expected:0 (remaining_steps st);
        equal_int ~expected:0 (depth st)
      in
      let once eval_mode solve =
        let check = compare eval_mode solve in
        check ~max_steps:32 ~max_depth:32;
        raises ~expected:"step budget"
          ~matches:(function Resource_exhausted Steps -> true | _ -> false)
          (fun () -> check ~max_steps:31 ~max_depth:32);
        raises ~expected:"depth budget"
          ~matches:(function Resource_exhausted Depth -> true | _ -> false)
          (fun () -> check ~max_steps:32 ~max_depth:31)
      in
      List.iter
        (fun mode ->
          once mode false;
          once mode true)
        [ Reference; Projection; Cached; Native ]);
  it "should inspect empty erased tokens once through nested partial calls"
    (fun () ->
      let check eval_mode =
        let st = create ~eval_mode ~max_steps:33 () in
        let binder = explicit "_" in
        let arrow = Pi (binder, set, set) in
        let wrap =
          function_of st "wrap"
            (Pi (binder, arrow, arrow))
            (Bind (Bind (Body (App (Var 1, Var 0)))))
        in
        let rec nest n =
          if n = 0 then VDef (Sys.opaque_identity erased, [])
          else VDef (wrap, [ EApp (nest (n - 1)) ])
        in
        Unify.equate st 0 (nest 32) (nest 32);
        equal_int ~expected:0 (remaining_steps st);
        equal_int ~expected:0 (depth st)
      in
      List.iter check [ Reference; Projection; Cached; Native ]);
  (* A partial call with a large prefix followed by two copies of a
     lambda pair. The sides have different code, and each copy has a
     newly constructed environment. *)
  let inspect_lambdas st ?(lossy = false) ?(path = true) ?(first = Fun.id)
      ?(wrap = Fun.id) build =
    let rec tree n leaf =
      if n = 0 then leaf
      else
        let x = tree (n - 1) leaf in
        VRigid (0, [ EApp x; EApp x ])
    in
    let prefix () =
      let root = tree 13 (variable (Sys.opaque_identity 1)) in
      List.init 9 (fun _ -> EApp root)
    in
    let binder = explicit "x" in
    let left v = VLam (binder, { body = Var 1; env = [ v ] }) in
    let right v = VLam (binder, { body = Var 2; env = [ variable 1; v ] }) in
    let x, y, z = build (tree 13) in
    let arguments f a b =
      EApp (wrap (f b)) :: EApp (first (f a)) :: prefix ()
    in
    let ls = arguments left x x and rs = arguments right y z in
    if path then
      st.faces <-
        {
          st.faces with
          path =
            add_global st ~name:"Path" ~type_:set ~type_value:set_value Axiom;
        };
    Eval.with_record_lines st (fun () ->
        if lossy then (
          st.call_inference <- Lossy;
          let id =
            function_of st "observe"
              (Pi (binder, set, set))
              (Bind (Body (Var 0)))
          in
          let args = [ EApp (variable 0) ] in
          let call sp = VCall (id, args, VRigid (0, sp)) in
          Unify.lossy_compare st 3 (call ls) (call rs))
        else Unify.compare_partial_spine st Solve 3 ls rs)
  in
  let copies tree =
    let fresh () = tree (variable (Sys.opaque_identity 1)) in
    let right = fresh () in
    (fresh (), right, right)
  in
  it "should check both images in a lossy comparison without solving" (fun () ->
      let check build expected =
        let st = create ~max_steps:170_000 () in
        assert_eq ~expected (inspect_lambdas st ~lossy:true build);
        equal_int ~expected:0 (depth st)
      in
      check copies true;
      let changed tree =
        let x, y, _ = copies tree in
        (x, y, tree (variable 2))
      in
      check changed false);
  it "should inspect repeated lambda pairs once at a stable depth" (fun () ->
      List.iter
        (fun eval_mode ->
          List.iter
            (fun path ->
              let st = create ~eval_mode ~max_steps:170_000 () in
              assert_eq ~expected:true (inspect_lambdas st ~path copies);
              equal_int ~expected:0 (depth st);
              equal_int ~expected:(-1) st.scope.opening_at)
            [ true; false ])
        [ Reference; Cached; Projection; Native ]);
  it "should distinguish changed captures and preserve the depth limit"
    (fun () ->
      let st = create () in
      let changed tree =
        let x, y, _ = copies tree in
        (x, y, tree (variable 2))
      in
      assert_eq ~expected:false (inspect_lambdas st changed);
      assert_eq ~expected:false (inspect_lambdas st ~path:false changed);
      equal_int ~expected:0 (depth st);
      let st = create ~max_depth:15 () in
      let wrap arg = VRigid (0, [ EApp arg ]) in
      raises ~expected:"deeper second call"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> ignore (inspect_lambdas st ~wrap copies));
      assert_eq ~expected:(-1) st.scope.opening_at);
  it "should charge a fresh read under another binder at the same depth"
    (fun () ->
      let st = create ~max_steps:170_000 () in
      let first arg = VRigid (0, [ EApp arg ]) in
      let wrap arg = VLam (explicit "outer", { body = Var 1; env = [ arg ] }) in
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (inspect_lambdas st ~first ~wrap copies));
      assert_eq ~expected:(-1) st.scope.opening_at);
  it "should keep the solving replay requested inside a reused lambda"
    (fun () ->
      let st = create () in
      let m = fresh_meta st in
      mark_irrelevant_goal st m;
      let witness = VLit (Nat 4) in
      let hole = VFlex (m, []) in
      let witnesses tree =
        let put graph v =
          VRigid (0, [ EApp (VDef (erased, [ EApp v ])); EApp graph ])
        in
        let x, y, _ = copies tree in
        let expected = put y witness in
        (put x hole, expected, expected)
      in
      assert_eq ~expected:true (inspect_lambdas st witnesses);
      assert_eq ~expected:witness (Eval.force st hole);
      assert_eq ~expected:[] (postponed st));
  it "should retain replay during operand capture and active rewriting"
    (fun () ->
      let st = create ~eval_mode:Native () in
      let binder = explicit "_" in
      let arrow = Pi (binder, set, set) in
      let wrap =
        function_of st "wrap"
          (Pi (binder, arrow, arrow))
          (Bind (Bind (Body (App (Var 1, Var 0)))))
      in
      let leaf = variable 0 in
      let nest () = VDef (wrap, [ EApp (VDef (wrap, [ EApp leaf ])) ]) in
      let left = nest () and right = nest () in
      let cost () =
        let start = remaining_steps st in
        Unify.equate st 1 left right;
        start - remaining_steps st
      in
      equal_int ~expected:3
        (Eval.with_operand_capture st ~quotation:erased ~return:None cost);
      equal_int ~expected:2 (cost ());
      let rule =
        add_rewrite_rule st
          {
            proof = erased;
            head = wrap;
            uninvertible = true;
            patterns = [ Rewrite_variable 0 ];
            arity = 1;
            variables = 1;
            rhs = Var 0;
          }
      in
      activate_rewrite_rules st [ rule ];
      equal_int ~expected:3 (cost ()));
  it "should compare the results by eta when partial arguments disagree"
    (fun () ->
      let st = create () in
      let binder = explicit "_" in
      let binary = Pi (binder, set, Pi (binder, set, set)) in
      let compare name body =
        let id = function_of st name binary (Bind (Bind (Body body))) in
        let partial x = VDef (id, [ EApp (variable x) ]) in
        Unify.convertible st 2 (partial 0) (partial 1)
      in
      assert_eq ~expected:true (compare "second" (Var 0));
      assert_eq ~expected:false (compare "first" (Var 1)));
  it "should still solve erased arguments of equal partial applications"
    (fun () ->
      let st = create () in
      let hidden = { (explicit "A") with irrelevant = true } in
      let keep =
        function_of st "keep"
          (Pi (hidden, set, Pi (explicit "B", set, set)))
          (Bind (Bind (Body (Var 0))))
      in
      let partial value =
        VDef (keep, [ EApp (VDef (erased, [ EApp value ])) ])
      in
      let meta = fresh_meta st in
      mark_irrelevant_goal st meta;
      let x = variable 0 in
      let hole = VFlex (meta, [ EApp x ]) in
      let left = partial hole and right = partial x in
      assert_eq ~expected:true (Unify.convertible st 1 left right);
      assert_eq ~expected:false (meta_solved st meta);
      Unify.equate st 1 left right;
      assert_eq ~expected:x (Eval.force st hole);
      assert_eq ~expected:[] (postponed st));
  it "should replay nested evidence only after every argument agrees" (fun () ->
      let check eval_mode =
        let st = create ~eval_mode () in
        let binder = explicit "_" in
        let hidden = { binder with irrelevant = true } in
        let arrow = Pi (binder, set, set) in
        let keep =
          function_of st "keep"
            (Pi (hidden, set, Pi (binder, set, arrow)))
            (Bind (Bind (Bind (Body (Var 0)))))
        in
        let wrap =
          function_of st "wrap"
            (Pi (binder, arrow, arrow))
            (Bind (Bind (Body (App (Var 1, Var 0)))))
        in
        let partial proof argument =
          let evidence = VDef (erased, [ EApp proof ]) in
          let inner = VDef (keep, [ EApp argument; EApp evidence ]) in
          VDef (wrap, [ EApp inner ])
        in
        let meta = fresh_meta st in
        mark_irrelevant_goal st meta;
        let x = variable 0 and y = variable 1 in
        let hole = VFlex (meta, [ EApp x ]) in
        let left = partial hole x and right = partial x x in
        (* Eta succeeds after the second argument disagrees. The first
           argument alone cannot license a speculative assignment. *)
        Unify.equate st 2 left (partial x y);
        assert_eq ~expected:false (meta_solved st meta);
        (* An out-of-scope witness fails without postponing the equation. *)
        Unify.equate st 2 left (partial y x);
        assert_eq ~expected:false (meta_solved st meta);
        assert_eq ~expected:Unify.Fits (Unify.probe_equate st 2 left right);
        assert_eq ~expected:false (meta_solved st meta);
        Unify.equate st 2 left right;
        assert_eq ~expected:x (Eval.force st hole);
        assert_eq ~expected:[] (postponed st);
        equal_int ~expected:0 (depth st)
      in
      List.iter check [ Reference; Projection; Cached; Native ]);
  it "should fail a trial whose assignment makes a postponed equation false"
    (fun () ->
      (* Upstream's [solveAwakeConstraints] inside [checkCandidateForMeta]. *)
      let st = create ~max_steps:4096 () in
      let nat, zero, _ = naturals st in
      let three, constructors = enumeration st in
      let f =
        function_of st "f"
          (Pi (explicit "n", Def nat, Def three))
          (on_nat nat
             (Body (Con constructors.(0)))
             (Body (Con constructors.(1))))
      in
      let input = VFlex (fresh_meta st, []) in
      Unify.equate st 0
        (eval st [ input ] (App (Def f, Var 0)))
        (VLit (Character 0));
      equal_int ~expected:1 (List.length (postponed st));
      let assign value () =
        Unify.equate st 0 input value;
        Unify.wake st
      in
      assert_eq ~expected:Unify.Different
        (Unify.trial ~commit:false st (assign (VCon (zero, []))));
      (* An equation that still waits leaves the trial as it was. *)
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () -> Unify.wake st));
      equal_int ~expected:1 (List.length (postponed st)));
  it "should reuse scoped erased evidence in either orientation" (fun () ->
      let erase value = VDef (erased, [ EApp value ]) in
      let check reverse =
        let st = create () in
        let x = variable 0 in
        let meta = fresh_meta st in
        mark_irrelevant_goal st meta;
        let hole = VFlex (meta, [ EApp x ]) in
        let left = erase (erase hole) and right = erase (erase (erase x)) in
        let left, right = if reverse then (right, left) else (left, right) in
        assert_eq ~expected:true (Unify.convertible st 1 left right);
        assert_eq ~expected:false (meta_solved st meta);
        Unify.equate st 1 left right;
        assert_eq ~expected:x (Eval.force st hole);
        assert_eq ~expected:[] (postponed st)
      in
      check false;
      check true);
  it "should reuse evidence only in the retained scope of a narrowed goal"
    (fun () ->
      let st = create () in
      let erase value = VDef (erased, [ EApp value ]) in
      let x = variable 0 and y = variable 1 in
      let narrow ~irrelevant =
        let meta = fresh_meta st in
        if irrelevant then mark_irrelevant_goal st meta;
        let hole = VFlex (meta, [ EApp y; EApp x ]) in
        let restricted = meta_count st in
        Unify.narrow st meta 2 [ true; false ] (fun keep -> keep);
        assert_eq
          ~expected:(VFlex (restricted, [ EApp x ]))
          (Eval.force st hole);
        (restricted, hole)
      in
      let restricted, hole = narrow ~irrelevant:true in
      Unify.equate st 2 (erase hole) (erase y);
      assert_eq ~expected:false (meta_solved st restricted);
      Unify.equate st 2 (erase hole) (erase x);
      assert_eq ~expected:x (Eval.force st hole);
      let ordinary, hole = narrow ~irrelevant:false in
      Unify.equate st 2 (erase hole) (erase x);
      assert_eq ~expected:false (meta_solved st ordinary);
      assert_eq ~expected:[] (postponed st));
  it "should accept erased evidence whose reuse fails the occurs check"
    (fun () ->
      (* As upstream's [compareIrrelevant]: in [Data.Rational.Unnormalised
         .Properties], an earlier argument solved one witness to the other,
         so [_m := _m] was tried, and the [_/_] applications were reported
         unequal. *)
      let st = create () in
      let _, _, suc = naturals st in
      let erase value = VDef (erased, [ EApp value ]) in
      let meta = fresh_meta st in
      mark_irrelevant_goal st meta;
      let hole = VFlex (meta, [ EApp (variable 0) ]) in
      List.iter
        (fun (left, right) ->
          assert_eq ~expected:Unify.Fits
            (Unify.trial ~commit:true st (fun () ->
                 Unify.equate st 1 left right)))
        [
          (erase (erase hole), erase hole);
          (erase hole, erase (VCon (suc, [ hole ])));
        ];
      assert_eq ~expected:false (meta_solved st meta));
  it "should keep an erased goal open when its witness cannot be reused"
    (fun () ->
      let st = create () in
      let erase value = VDef (erased, [ EApp value ]) in
      let x = variable 0 and y = variable 1 in
      let check ~irrelevant witness =
        let meta = fresh_meta st in
        if irrelevant then mark_irrelevant_goal st meta;
        let hole = VFlex (meta, [ EApp x ]) in
        Unify.equate st 2 (erase hole) (erase witness);
        assert_eq ~expected:false (meta_solved st meta)
      in
      check ~irrelevant:false x;
      check ~irrelevant:true y;
      check ~irrelevant:true (VDef (erased, []));
      assert_eq ~expected:[] (postponed st));
  it "should preserve arguments when another argument can be matched" (fun () ->
      let st = create () in
      let _, chosen = selection st in
      let x = variable 0 in
      let check argument =
        let meta = fresh_meta st in
        Unify.equate st 1 (VFlex (meta, [ EApp argument; EApp x ])) chosen;
        require
          (not (meta_solved st meta))
          "a potentially needed argument was dropped"
      in
      check chosen;
      check (VFlex (fresh_meta st, []));
      equal_int ~expected:2 (List.length (postponed st)));
  it "should wait on a projected hole without reading an unusable result"
    (fun () ->
      let check eval_mode ~max_depth ~wrong =
        let st = create ~eval_mode ~max_depth () in
        let b = explicit "x" in
        let r, make =
          record_fixture st ~name:"Box" ~parameters:0 set
            (fun id -> Pi (b, set, Def id))
            [ ("field", false, fun id -> Pi (b, Def id, set)) ]
        in
        let projection = (datatype_info st r).projections.(0) in
        let a =
          add_global st ~name:"A" ~type_:set ~type_value:set_value Axiom
        in
        let rec nested n =
          if n = 0 then Def a else Pi (b, Def a, nested (n - 1))
        in
        let hole = fresh_meta st in
        let left = VFlex (hole, [ EProj (0, projection) ]) in
        let type_ = Pi (b, set, set) in
        let family =
          add_global st ~name:"F" ~type_ ~type_value:(eval st [] type_) Axiom
        in
        let right = VDef (family, [ EApp (eval st [] (nested 24)) ]) in
        let attempt () = Unify.equate st 0 left right in
        assert_eq ~expected:Unify.Waits (Unify.trial ~commit:false st attempt);
        assert_eq ~expected:[] (postponed st);
        attempt ();
        equal_int ~expected:1 (meta_count st);
        equal_int ~expected:0 (solved_count st);
        (match postponed st with
        | [ eq ] ->
            require
              (eq.left == left && eq.right == right)
              "changed the equation"
        | _ -> fail "missing projected equation");
        let field = if wrong then VDef (a, []) else right in
        Unify.set_solution st hole (VCon (make, [ field ]));
        assert_eq ~expected:wrong (Option.is_some (Unify.retry st));
        assert_eq ~expected:[] (postponed st);
        equal_int ~expected:0 (depth st)
      in
      List.iter
        (fun wrong ->
          List.iter
            (fun mode -> check mode ~max_depth:8 ~wrong)
            [ Reference; Projection; Cached; Native ])
        [ false; true ]);
  it "should prune a finally stuck argument with an unused rigid head"
    (fun () ->
      let st = create () in
      let select, _ = selection ~result_type:(fun id -> Def id) st in
      let choice = variable 0 and input = variable 1 and result = variable 2 in
      let stuck = select choice input in
      let meta = fresh_meta st in
      let left =
        VFlex (meta, [ EApp stuck; EApp result; EApp input; EApp choice ])
      in
      require
        (not (Unify.try_equate st 3 left result))
        "the speculative equation did not finish";
      equal_int ~expected:1 (meta_count st);
      require (not (meta_solved st meta)) "the trial leaked its substitution";
      Unify.equate st 3 left result;
      require (meta_solved st meta) "the unused argument was kept";
      require (Unify.retry st = None) "the restricted equation did not solve";
      require (Unify.convertible st 3 left result) "the inferred term differs");
  it "should prune a neutral argument by any definitely rigid variable"
    (fun () ->
      (* As upstream [rigidVarsNotContainedIn]: [x₁] occurs only inside a
         datatype argument of the stuck call, and the result is [x₀]. *)
      let st = create () in
      let pair = datatype_family st in
      let select, _ = selection ~result_type:(fun _ -> set) st in
      let inner = VDef (pair, [ EApp (variable 1); EApp (variable 1) ]) in
      let check argument =
        let meta = fresh_meta st in
        let left = VFlex (meta, [ EApp argument; EApp (variable 0) ]) in
        Unify.equate st 2 left (variable 0);
        assert_eq ~expected:None (Unify.retry st);
        require (meta_solved st meta) "the neutral argument was kept"
      in
      check (select (variable 0) inner);
      check inner;
      assert_eq ~expected:[] (postponed st));
  it "should not count the variables of an irrelevant argument as rigid"
    (fun () ->
      (* As upstream [AnyRigid (Arg a)]: [x₁] occurs only as evidence of an
         irrelevant argument, which any value may replace. Agda 2.8.0
         leaves [?m (P x₁) x₀ = x₀] unsolved for [P : .Nat → Set]. *)
      let st = create () in
      let pair = datatype_family st in
      let erase value = VDef (erased, [ EApp value ]) in
      let inner =
        VDef (pair, [ EApp (erase (variable 1)); EApp (erase (variable 1)) ])
      in
      let meta = fresh_meta st in
      let left = VFlex (meta, [ EApp inner; EApp (variable 0) ]) in
      Unify.equate st 2 left (variable 0);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:false (meta_solved st meta);
      equal_int ~expected:1 (List.length (postponed st)));
  it "should stop inverting at the inversion depth and resume there" (fun () ->
      (* Upstream's [--inversion-max-depth]: past the limit an equation
         waits, and a retry resumes at the depth where it waited. *)
      let st = create ~max_steps:4096 () in
      let nat, zero, _ = naturals st in
      let three, constructors = enumeration st in
      let a = VCon (constructors.(0), []) and c = VCon (constructors.(2), []) in
      let f =
        function_of st "f"
          (Pi (explicit "n", Def nat, Def three))
          (on_nat nat
             (Body (Con constructors.(0)))
             (Body (Con constructors.(1))))
      in
      let call () =
        let meta = fresh_meta st in
        (meta, eval st [] (App (Def f, Meta meta)))
      in
      equal_int ~expected:Term.default_max_inversion_depth
        st.max_inversion_depth;
      st.inversion_depth <- st.max_inversion_depth;
      let meta, blocked = call () in
      Unify.equate st 0 blocked a;
      assert_eq ~expected:false (meta_solved st meta);
      st.inversion_depth <- 0;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:false (meta_solved st meta);
      equal_int ~expected:0 st.inversion_depth;
      (* A lower depth inverts it. *)
      st.max_inversion_depth <- st.max_inversion_depth + 1;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:true
        (Unify.convertible st 0 (VFlex (meta, [])) (VCon (zero, [])));
      assert_eq ~expected:[] (postponed st);
      (* No clause returns [c], so the inversion fails and the depth is
         restored, also when a retried equation fails. *)
      mismatch (fun () -> Unify.equate st 0 (snd (call ())) c);
      equal_int ~expected:0 st.inversion_depth;
      st.max_inversion_depth <- 0;
      let _, blocked = call () in
      Unify.equate st 0 blocked c;
      st.max_inversion_depth <- 1;
      (match Unify.retry st with
      | Some equation -> equal_int ~expected:0 equation.inversion
      | None -> fail "the retried inversion did not fail");
      equal_int ~expected:0 st.inversion_depth);
  it "should ignore an irrelevant argument when inverting a spine" (fun () ->
      (* Upstream [inverseSubst'] drops an irrelevant argument that is not a
         variable: [?F x₀ (erased (f x₁)) = x₀] is solved by [λ x _ → x].
         A variable bound only irrelevantly is not available to the
         solution. *)
      let erase value = VDef (erased, [ EApp value ]) in
      let check argument result ~expected =
        let st = create () in
        let meta = fresh_meta st in
        let left = VFlex (meta, [ EApp (variable 0); EApp argument ]) in
        Unify.equate st 2 left result;
        assert_eq ~expected (meta_solved st meta)
      in
      check
        (erase (VRigid (1, [ EApp (variable 0) ])))
        (variable 0) ~expected:true;
      check (VDef (erased, [])) (variable 0) ~expected:true;
      check (erase (variable 1)) (variable 1) ~expected:false);
  it "should skip an argument that no clause uses in a stuck call" (fun () ->
      (* Upstream polarity makes such an argument [Nonvariant], and
         [compareElims] ignores it: [f x ?m = f x k] leaves [?m] open, and
         [f x y = f x z] holds. A used argument is compared. *)
      let check body ~expected =
        let st = create () in
        let nat, _, _ = naturals st in
        let call =
          literal_cases st nat [: (Nat 0, body) :] (Body (Lit (Nat 9)))
        in
        let meta = fresh_meta st in
        let context =
          [ EApp (variable 2); EApp (variable 1); EApp (variable 0) ]
        in
        Unify.equate st 3
          (call (variable 0) (VFlex (meta, context)))
          (call (variable 0) (variable 1));
        assert_eq ~expected (meta_solved st meta);
        Unify.equate st 3
          (call (variable 0) (variable 1))
          (call (variable 0) (variable 2))
      in
      check (Body (Lit (Nat 1))) ~expected:false;
      mismatch (fun () -> check (Body (Var 0)) ~expected:true));
  it "should compare calls of a function that awaits its clauses" (fun () ->
      let st = create ~max_steps:4096 () in
      let nat, _, _ = naturals st in
      let declare name =
        let type_ = Pi (explicit "n", Def nat, set) in
        add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (Function { tree = None; constant = None; builtin = None })
      in
      let pending = declare "F" and other = declare "G" in
      let call id blocker argument =
        VBlocked (id, [ EApp argument ], undefined blocker)
      in
      let meta = fresh_meta st in
      (* Upstream does not block on missing clauses: it compares arguments. *)
      Unify.equate st 1
        (call pending pending (VFlex (meta, [ EApp (variable 0) ])))
        (call pending pending (variable 0));
      require
        (Unify.convertible st 1
           (VFlex (meta, [ EApp (variable 0) ]))
           (variable 0))
        "the argument was not compared";
      mismatch (fun () ->
          Unify.equate st 1
            (call pending pending (VLit (Nat 1)))
            (call pending pending (VLit (Nat 0))));
      (* So does a call stuck on another function's missing clauses, as
         [fresh ?x (fromList rs)] while [fromList] is being defined. *)
      let other_meta = fresh_meta st in
      Unify.equate st 1
        (call pending other (VFlex (other_meta, [ EApp (variable 0) ])))
        (call pending other (variable 0));
      assert_eq ~expected:true (meta_solved st other_meta);
      (* A call waiting for a metavariable is not compared by arguments. *)
      let blocker = fresh_meta st and waiting = fresh_meta st in
      Unify.equate st 1
        (VBlocked
           (pending, [ EApp (VFlex (waiting, [ EApp (variable 0) ])) ], blocker))
        (VBlocked (pending, [ EApp (variable 0) ], blocker));
      assert_eq ~expected:false (meta_solved st waiting));
  it "should count neither own recursive arguments nor solved metavariables"
    (fun () ->
      let st = create ~max_steps:4096 () in
      let nat, _, _ = naturals st in
      let n = Def nat in
      let arrows = Pi (explicit "x", n, Pi (explicit "y", n, n)) in
      let nonvariant ?(type_ = arrows) body =
        let id =
          add_global st ~name:"f" ~type_ ~type_value:(eval st [] type_)
            (Function { tree = None; constant = None; builtin = None })
        in
        (match (global st id).definition with
        | Function fn -> fn.tree <- Some (Bind (Bind (Body (body (Def id)))))
        | _ -> failwith "expected a function");
        Unify.nonvariant_arguments st id
      in
      let call self first second = App (App (self, first), second) in
      (* Upstream's occurrence graph: an argument passed on in its own
         position by a recursive call is unused. *)
      equal_int ~expected:0b11
        (nonvariant (fun self -> call self (Var 1) (Var 0)));
      equal_int ~expected:0 (nonvariant (fun self -> call self (Var 0) (Var 1)));
      equal_int ~expected:0b10
        (nonvariant (fun self -> call self (App (Def nat, Var 1)) (Var 0)));
      (* A metavariable solved after the clauses were checked is read
         through its solution, which here ignores both arguments. *)
      let solved = fresh_meta st in
      Unify.equate st 2
        (VFlex (solved, [ EApp (variable 1); EApp (variable 0) ]))
        (VLit (Nat 0));
      let applied = call (Meta solved) (Var 1) (Var 0) in
      equal_int ~expected:0b11 (nonvariant (fun _ -> applied));
      let constant = fresh_meta st in
      Unify.equate st 0 (VFlex (constant, [])) (VLit (Nat 0));
      equal_int ~expected:0b11 (nonvariant (fun _ -> Meta constant));
      let open_meta = fresh_meta st in
      equal_int ~expected:0
        (nonvariant (fun _ -> call (Meta open_meta) (Var 1) (Var 0)));
      (* So is one in the type of a later argument. *)
      let typed =
        Pi
          ( explicit "x",
            n,
            Pi (explicit "y", App (App (Meta solved, Var 0), Var 0), n) )
      in
      equal_int ~expected:0b1 (nonvariant ~type_:typed (fun _ -> Var 0));
      (* Only solved metavariables change; every other form is kept. *)
      let kept =
        Lam
          ( explicit "z",
            Pi
              ( explicit "w",
                Proj (Var 0, 0, 0),
                App
                  ( App
                      (Sort (Universe (Var 1)), Sort (Proposition (Lit (Nat 1)))),
                    App (Sort (Strict (Con 0)), Sort Size_universe) ) ) )
      in
      assert_eq ~expected:kept (Unify.instantiate_solved st 0 kept);
      assert_eq ~expected:(Lit (Nat 0)) (Unify.instantiate_solved st 2 applied));
  it "should share unchanged application prefixes when reading solutions"
    (fun () ->
      let st = create () in
      let solved = fresh_meta st and pending = fresh_meta st in
      Unify.equate st 0 (VFlex (solved, [])) (VLit (Nat 17));
      let rec apply n term =
        if n = 0 then term else apply (n - 1) (App (term, Var 0))
      in
      let prefix = apply 512 (Meta pending) in
      let last = App (Var 0, Meta solved) in
      let term = App (prefix, last) in
      (match Unify.instantiate_solved st 1 term with
      | App (fn, argument) ->
          require (fn == prefix) "rebuilt an unchanged application prefix";
          assert_eq ~expected:(App (Var 0, Lit (Nat 17))) argument
      | _ -> fail "lost an open application");
      assert_eq ~expected:false (meta_solved st pending));
  it "should count only used arguments of a fully applied visible alias"
    (fun () ->
      let st = create ~max_steps:4096 () in
      let binder = explicit "_" in
      let binary = Pi (binder, set, Pi (binder, set, set)) in
      let define name type_ body =
        function_of st name type_ (Bind (Bind (Body body)))
      in
      let second = define "second" binary (Var 0) in
      let call id = App (App (Def id, Var 1), Var 0) in
      let mask term =
        Unify.nonvariant_arguments st (define "caller" binary term)
      in
      equal_int ~expected:0b01 (mask (call second));
      equal_int ~expected:0b10 (mask (App (App (Def second, Var 0), Var 1)));
      equal_int ~expected:0b10 (mask (App (Def second, Var 1)));
      equal_int ~expected:0 (mask (App (call second, Var 0)));
      let nested = define "nested" binary (call second) in
      equal_int ~expected:0 (mask (call nested));
      let dependent = Pi (binder, set, Pi (binder, Var 0, Var 1)) in
      equal_int ~expected:0 (mask (call (define "dependent" dependent (Var 0))));
      (global st second).sealed <- true;
      equal_int ~expected:0 (mask (call second)));
  it "should reuse only complete polarity analyses with the same solutions"
    (fun () ->
      let run eval_mode =
        let st = create ~eval_mode () in
        let binder = explicit "_" in
        let binary = Pi (binder, set, Pi (binder, set, set)) in
        let define name body =
          function_of st name binary (Bind (Bind (Body body)))
        in
        let first = define "first" (Var 1) in
        let meta = fresh_meta st in
        let caller =
          define "caller" (App (App (Def first, App (Meta meta, Var 1)), Var 0))
        in
        let nested = define "nested" (App (App (Def caller, Var 1), Var 0)) in
        st.faces <- { st.faces with path = first };
        let read st expected =
          let before = remaining_steps st in
          equal_int ~expected (Unify.nonvariant_arguments st caller);
          before - remaining_steps st
        in
        let cost = read st 0b10 in
        let hit = 1 in
        require (cost > 1) "expected a nontrivial alias";
        Eval.with_record_lines st (fun () ->
            equal_int ~expected:cost (read st 0b10);
            equal_int ~expected:hit (read st 0b10);
            (* Alias analysis stops after a single hop. *)
            equal_int ~expected:0 (Unify.nonvariant_arguments st nested);
            equal_int ~expected:cost (read (fork st ~fuel:1000) 0b10);
            equal_int ~expected:cost
              (Eval.with_operand_capture st ~quotation:erased ~return:None
                 (fun () -> read st 0b10));
            assert_eq ~expected:Unify.Fits
              (Unify.trial ~commit:false st (fun () ->
                   Unify.set_solution st meta (eval st [] (Lam (binder, set)));
                   require (read st 0b11 > 1) "used a speculative mask";
                   require (read st 0b11 > 1) "published a speculative mask"));
            equal_int ~expected:hit (read st 0b10));
        equal_int ~expected:cost (read st 0b10);
        let rule =
          add_rewrite_rule st
            {
              proof = first;
              head = first;
              uninvertible = false;
              patterns = [];
              arity = 0;
              variables = 0;
              rhs = set;
            }
        in
        activate_rewrite_rules st [ rule ];
        Eval.with_record_lines st (fun () ->
            ignore (read st 0);
            ignore (read st 0));
        activate_rewrite_rules st [];
        (global st first).sealed <- true;
        Eval.with_record_lines st (fun () -> ignore (read st 0));
        (global st first).sealed <- false;
        Unify.set_solution st meta (eval st [] (Lam (binder, set)));
        Eval.with_record_lines st (fun () -> ignore (read st 0b11))
      in
      List.iter run [ Reference; Projection; Cached; Native ]);
  it "should evict colliding argument masks and drop them on exhaustion"
    (fun () ->
      let st = create ~eval_mode:Native () in
      let binder = explicit "_" in
      let binary = Pi (binder, set, Pi (binder, set, set)) in
      let define body = function_of st "f" binary (Bind (Bind (Body body))) in
      let first = define (Var 1) in
      let call a b = App (App (Def first, Var a), Var b) in
      let left = define (call 1 0) in
      for _ = 1 to Unify.nonvariant_slots - 1 do
        ignore (define (Var 1))
      done;
      let right = define (call 0 1) in
      st.faces <- { st.faces with path = first };
      let check id expected =
        equal_int ~expected (Unify.nonvariant_arguments st id)
      in
      let exhausted action =
        raises ~expected:"step budget"
          ~matches:(function Resource_exhausted Steps -> true | _ -> false)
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
      let st = create () in
      let binder = explicit "_" in
      let binary = Pi (binder, set, Pi (binder, set, set)) in
      let type_ = Pi (binder, binary, binary) in
      let mask name first second =
        let body = App (App (Var 2, first), second) in
        let id = function_of st name type_ (Bind (Bind (Bind (Body body)))) in
        Unify.nonvariant_arguments st id
      in
      equal_int ~expected:0b100 (mask "left" (Var 1) (Var 1));
      equal_int ~expected:0b010 (mask "right" (Var 0) (Var 0));
      equal_int ~expected:0 (mask "both" (Var 1) (Var 0)));
  it "should find the arguments that upstream polarity makes nonvariant"
    (fun () ->
      let st = create () in
      let nat, _, _ = naturals st in
      let constructor, _, _ = pair st ~irrelevant:false in
      let record = (constructor_info st constructor).datatype in
      let n = Def nat in
      let rec arrows count =
        if count = 0 then n else Pi (explicit "x", n, arrows (count - 1))
      in
      let nonvariant ?(type_ = arrows 2) tree =
        let id =
          add_global st ~name:"f" ~type_ ~type_value:(eval st [] type_)
            (Function { tree = Some tree; constant = None; builtin = None })
        in
        Unify.nonvariant_arguments st id
      in
      let split data branches =
        Split { slot = 0; data; branches; index_refinements = None }
      in
      (* Uses under binders, a projection, and a sort count; a bound
         variable does not. *)
      equal_int ~expected:0b1000
        (nonvariant ~type_:(arrows 4)
           (Bind
              (Bind
                 (Bind
                    (Bind
                       (Body
                          (Lam
                             ( explicit "y",
                               Pi
                                 ( explicit "z",
                                   Var 2,
                                   Proj
                                     ( App
                                         ( App (Var 0, Var 4),
                                           Sort (Universe (Var 5)) ),
                                       0,
                                       0 ) ) ))))))));
      (* A match uses its argument; a split field uses the argument it came
         from. Matching an eta record alone does not. *)
      equal_int ~expected:0b10
        (nonvariant
           (Bind (Bind (split nat [: None; Some (1, Body (Lit (Nat 0))) :]))));
      equal_int ~expected:0b10
        (nonvariant (Bind (Bind (split record [: Some (2, Body (Var 0)) :]))));
      equal_int ~expected:0b11
        (nonvariant
           (Bind (Bind (split record [: Some (2, Body (Lit (Nat 0))) :]))));
      equal_int ~expected:0b1
        (nonvariant
           (Bind
              (Bind
                 (Split_literal
                    {
                      slot = 1;
                      cases = [: (Nat 0, Body (Var 0)) :];
                      fallback = Body (Lit (Nat 1));
                    }))));
      (* A computed value uses what it mentions when it is used. *)
      equal_int ~expected:0b10
        (nonvariant (Bind (Bind (Bound (Var 1, Body (Var 0))))));
      (* Copatterns use every argument, and without a reachable clause or
         past the end of the type nothing is skipped. *)
      equal_int ~expected:0
        (nonvariant (Bind (Copattern { record; fields = [::] })));
      equal_int ~expected:0 (nonvariant (Bind Unreachable));
      equal_int ~expected:0 (nonvariant ~type_:n (Bind (Body (Lit (Nat 0)))));
      equal_int ~expected:0 (nonvariant (Bind (Body (Var 3))));
      (* Upstream [dependentPolarity]: the result or a used argument's type
         may need an unused argument; a skipped argument's type may not. *)
      let dependent = App (Def nat, Var 0) in
      equal_int ~expected:0
        (nonvariant
           ~type_:
             (Pi (explicit "a", n, Pi (explicit "b", n, App (Def nat, Var 1))))
           (Bind (Bind (Body (Var 0)))));
      equal_int ~expected:0
        (nonvariant
           ~type_:(Pi (explicit "a", n, Pi (explicit "b", dependent, n)))
           (Bind (Bind (Body (Var 0)))));
      equal_int ~expected:0b11
        (nonvariant
           ~type_:(Pi (explicit "a", n, Pi (explicit "b", dependent, n)))
           (Bind (Bind (Body (Lit (Nat 0)))))));
  it "should expose only visible aliases when computing argument polarity"
    (fun () ->
      let st = create () in
      let define name type_ tree =
        add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (Function { tree = Some tree; constant = None; builtin = None })
      in
      let arrow = define "Arrow" set (Body (Pi (explicit "X", set, set))) in
      let alias = define "Alias" set (Body (Def arrow)) in
      let id =
        define "constant"
          (Pi (explicit "A", set, Def alias))
          (Bind (Bind (Body (Var 1))))
      in
      equal_int ~expected:0b10 (Unify.nonvariant_arguments st id);
      equal_int ~expected:0 (depth st);
      let limited = fork st ~fuel:2 in
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (Unify.nonvariant_arguments limited id));
      (global st arrow).sealed <- true;
      equal_int ~expected:0 (Unify.nonvariant_arguments st id));
  it "should track domain and result dependencies through applied aliases"
    (fun () ->
      let st = create () in
      let define name type_ tree =
        add_global st ~name ~type_ ~type_value:(eval st [] type_)
          (Function { tree = Some tree; constant = None; builtin = None })
      in
      let pi name body = Pi (explicit name, set, body) in
      (* Arrow X Y = Y → X. Under A and B, Arrow B A therefore
         needs B for its result and A only if the last argument is used. *)
      let arrow =
        define "Arrow"
          (pi "X" (pi "Y" set))
          (Bind (Bind (Body (Pi (explicit "y", Var 0, Var 2)))))
      in
      let mask application result =
        let id =
          define "f"
            (pi "A" (pi "B" application))
            (Bind (Bind (Bind (Body result))))
        in
        Unify.nonvariant_arguments st id
      in
      let partial = App (Def arrow, Var 0) in
      let applied = App (partial, Var 1) in
      equal_int ~expected:0b101 (mask applied (Lit (Nat 0)));
      equal_int ~expected:0 (mask applied (Var 0));
      equal_int ~expected:0b001 (mask (App (partial, Var 0)) (Var 0));
      let lambda =
        define "Endo" (pi "X" set)
          (Body (Lam (explicit "X", App (App (Def arrow, Var 0), Var 0))))
      in
      equal_int ~expected:0b001 (mask (App (Def lambda, Var 0)) (Var 0));
      equal_int ~expected:0 (mask partial (Lit (Nat 0)));
      equal_int ~expected:0 (mask (App (applied, Var 0)) (Lit (Nat 0)));
      (global st arrow).sealed <- true;
      equal_int ~expected:0 (mask applied (Lit (Nat 0))));
  it "should compare stuck calls on a frozen metavariable by their arguments"
    (fun () ->
      (* A generalized variable becomes a bound variable, so [m + ?k] and
         [m + n] are stuck on it for good, as in Agda 2.8.0. *)
      let st = create () in
      let nat, _, suc = naturals st in
      let plus = addition st ~name:"plus" ~builtin:None nat suc in
      let frozen = fresh_meta st and meta = fresh_meta st in
      freeze_meta st frozen;
      Unify.equate st 1
        (plus (VFlex (frozen, [])) (VFlex (meta, [ EApp (variable 0) ])))
        (plus (VFlex (frozen, [])) (variable 0));
      require (meta_solved st meta) "the blocked calls were not compared";
      assert_eq ~expected:[] (postponed st));
  it "should keep a stuck primitive argument because it can be matched"
    (fun () ->
      (* Upstream binds the natural number builtins as primitives. Agda
         2.8.0 leaves [?m (n + d) = t] unsolved instead of pruning. *)
      let check builtin ~expected =
        let st = create () in
        let nat, _, suc = naturals st in
        let plus = addition st ~name:"_+_" ~builtin nat suc in
        let sum = plus (variable 0) (variable 1) and result = variable 2 in
        let meta = fresh_meta st in
        let left = VFlex (meta, [ EApp sum; EApp result ]) in
        Unify.equate st 3 left result;
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected (meta_solved st meta);
        assert_eq ~expected (postponed st = [])
      in
      check None ~expected:true;
      check (Some Nat_plus) ~expected:false);
  it
    "should preserve finally stuck arguments whose heads all occur in the \
     result" (fun () ->
      let st = create () in
      let select, _ = selection ~result_type:(fun id -> Def id) st in
      let stuck = select (variable 0) (variable 1) in
      let meta = fresh_meta st in
      Unify.equate st 2 (VFlex (meta, [ EApp stuck ])) stuck;
      require (not (meta_solved st meta)) "a mentioned argument was removed";
      equal_int ~expected:1 (List.length (postponed st)));
  it "should preserve dependencies when a neighbour may still reduce" (fun () ->
      let st = create () in
      let select, chosen = selection ~result_type:(fun id -> Def id) st in
      let input = variable 0 and result = variable 1 in
      let stuck = select input input in
      let waits = select (VFlex (fresh_meta st, [])) input in
      let check neighbour =
        let meta = fresh_meta st in
        let left = VFlex (meta, [ EApp stuck; EApp neighbour; EApp result ]) in
        Unify.equate st 2 left result;
        require (not (meta_solved st meta)) "a matchable neighbour was ignored"
      in
      check chosen;
      check waits;
      equal_int ~expected:2 (List.length (postponed st)));
  it "should prune a projection of a finally stuck call" (fun () ->
      (* Agda 2.8.0 solves [cong _ e] for [e : value (select x y) ≡ …]. *)
      let st = create () in
      let constructor, field, _ = pair st ~irrelevant:false in
      let record = (constructor_info st constructor).datatype in
      (datatype_info st record).eta <- false;
      let select, _ = selection ~result_type:(fun _ -> Def record) st in
      let projected =
        Eval.project st (select (variable 0) (variable 1)) 0 field
      in
      let result = variable 2 and meta = fresh_meta st in
      Unify.equate st 3 (VFlex (meta, [ EApp projected; EApp result ])) result;
      assert_eq ~expected:None (Unify.retry st);
      require (meta_solved st meta) "the projected call kept its argument";
      assert_eq ~expected:[] (postponed st));
  it "should infer a datatype and keep its parameter in scope" (fun () ->
      let st = create () in
      let pair = datatype_family st in
      let scope = variable 0 and later = variable 1 in
      let inferred_type = VFlex (fresh_meta st, [ EApp scope ]) in
      let parameter = VFlex (fresh_meta st, [ EApp later; EApp scope ]) in
      let found = VDef (pair, [ EApp scope; EApp parameter ]) in
      require
        (Unify.try_equate st 2 inferred_type found)
        "the type stayed blocked";
      Unify.equate st 2 parameter scope;
      require
        (Unify.convertible st 2 inferred_type
           (VDef (pair, [ EApp scope; EApp scope ])))
        "the inferred type was not updated with its parameter");
  it "should restrict a successor under addition stuck on a variable" (fun () ->
      let st = create ~max_steps:4096 () in
      let datatype, _, suc = naturals st in
      let add = addition st ~name:"_+_" ~builtin:(Some Nat_plus) datatype suc in
      let m = variable 0 and later = variable 1 in
      let inferred = VFlex (fresh_meta st, [ EApp m ]) in
      let argument = VFlex (fresh_meta st, [ EApp later; EApp m ]) in
      let sum left value = add left (VCon (suc, [ value ])) in
      let prefix = VFlex (fresh_meta st, [ EApp m ]) in
      Unify.equate st 2 inferred (sum prefix argument);
      assert_eq ~expected:3 (meta_count st);
      equal_int ~expected:1 (List.length (postponed st));
      Unify.equate st 2 prefix m;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st);
      assert_eq ~expected:false (Unify.try_equate st 2 argument later);
      assert_eq ~expected:true (Unify.try_equate st 2 argument m);
      assert_eq ~expected:true (Unify.convertible st 2 inferred (sum m m)));
  it "should restrict the scope of an argument under a rigid variable"
    (fun () ->
      let st = create ~max_steps:4096 () in
      let f = variable 0 and x = variable 1 and later = variable 2 in
      let inferred = VFlex (fresh_meta st, [ EApp x; EApp f ]) in
      let argument = VFlex (fresh_meta st, [ EApp later; EApp x; EApp f ]) in
      let apply value = VRigid (0, [ EApp value; EApp x ]) in
      assert_eq ~expected:true (Unify.try_equate st 3 inferred (apply argument));
      assert_eq ~expected:false (Unify.try_equate st 3 argument later);
      assert_eq ~expected:true (Unify.try_equate st 3 argument x);
      assert_eq ~expected:true (Unify.convertible st 3 inferred (apply x));
      assert_eq ~expected:[] (postponed st));
  it "should not restrict arguments under an unavailable or projected head"
    (fun () ->
      let check head spine =
        let st = create ~max_steps:4096 () in
        let f = variable 0 and later = variable 1 in
        let meta = fresh_meta st in
        let argument = VFlex (meta, [ EApp later; EApp f ]) in
        let inferred = VFlex (fresh_meta st, [ EApp f ]) in
        Unify.equate st 2 inferred (VRigid (head, EApp argument :: spine));
        assert_eq ~expected:false (meta_solved st meta);
        equal_int ~expected:2 (meta_count st);
        equal_int ~expected:1 (List.length (postponed st))
      in
      check 1 [];
      check 0 [ EProj (0, 0) ]);
  it "should prune a sort's level metavariable of a variable out of scope"
    (fun () ->
      (* As upstream's occurs check: [?B x = Set (?l x a)] drops [a]. *)
      let x = variable 0 and a = variable 1 in
      let check ?(frozen = false) sort =
        let st = create ~max_steps:4096 () in
        let typed = fresh_meta st and level = fresh_meta st in
        if frozen then freeze_meta st typed;
        let inner = VFlex (level, [ EApp a; EApp x ]) in
        let value = VSort (sort inner) in
        let solved = Unify.try_equate st 2 (VFlex (typed, [ EApp x ])) value in
        (solved, meta_count st)
      in
      let universe inner = VUniverse inner in
      assert_eq ~expected:(true, 3) (check universe);
      assert_eq ~expected:(true, 3) (check (fun inner -> VProposition inner));
      assert_eq ~expected:(true, 3)
        (check (fun inner -> VUniverse (VLevel (1, [ (inner, 0) ]))));
      (* A frozen metavariable stands for a variable and keeps waiting. *)
      assert_eq ~expected:(false, 2) (check ~frozen:true universe));
  it "should restrict a raised level to the context of an outer universe"
    (fun () ->
      let check ?(frozen = false) ?(rigid = 0) ?(reverse = false) ?(shift = 1)
          ~expected () =
        let st = create ~max_steps:4096 () in
        let outside = fresh_meta st and inside = fresh_meta st in
        if frozen then freeze_meta st inside;
        let a = variable 0 in
        let level = VFlex (inside, [ EApp (variable 1); EApp a ]) in
        let outer = VFlex (outside, [ EApp a ]) in
        let atoms = [ (variable rigid, 0); (level, shift) ] in
        let maximum = VLevel (0, if reverse then List.rev atoms else atoms) in
        assert_eq ~expected (Unify.try_equate st 2 outer maximum);
        assert_eq ~expected (meta_solved st outside);
        assert_eq ~expected (meta_solved st inside);
        if expected then (
          assert_eq ~expected:true (Unify.try_equate st 2 level zero_level);
          assert_eq ~expected:true
            (Unify.convertible st 2 outer
               (Eval.level_maximum st a (Eval.level_successor st zero_level))));
        assert_eq ~expected:[] (postponed st)
      in
      check ~expected:true ();
      check ~reverse:true ~expected:true ();
      check ~frozen:true ~expected:false ();
      check ~rigid:1 ~expected:false ();
      check ~shift:0 ~expected:false ());
  it "should retain a lambda binder when restricting a datatype argument"
    (fun () ->
      let check ~frozen =
        let st = create ~max_steps:4096 () in
        let pair = datatype_family st in
        let type_ =
          Pi
            ( explicit "A",
              set,
              Pi (explicit "family", Pi (explicit "B", set, set), set) )
        in
        let shape =
          add_global st ~name:"Shape" ~type_ ~type_value:(eval st [] type_)
            (Datatype { (datatype_info st pair) with constructors = [||] })
        in
        let x = variable 0 and outside = variable 1 in
        let inferred = fresh_meta st and family = fresh_meta st in
        if frozen then freeze_meta st family;
        let inferred = VFlex (inferred, [ EApp x ]) in
        let binder = explicit "B" in
        let lambda =
          eval st
            [ x; outside; VFlex (family, []) ]
            (Lam (binder, App (App (App (Var 3, Var 1), Var 2), Var 0)))
        in
        let expected = VDef (shape, [ EApp lambda; EApp x ]) in
        if frozen then (
          Unify.equate st 2 inferred expected;
          assert_eq ~expected:false (meta_solved st family);
          equal_int ~expected:2 (meta_count st);
          equal_int ~expected:1 (List.length (postponed st)))
        else (
          assert_eq ~expected:true (Unify.try_equate st 2 inferred expected);
          let input =
            VFlex (family, [ EApp (variable 2); EApp outside; EApp x ])
          in
          assert_eq ~expected:true (Unify.try_equate st 3 input (variable 2));
          let identity = eval st [] (Lam (binder, Var 0)) in
          let shape_of_identity = VDef (shape, [ EApp identity; EApp x ]) in
          assert_eq ~expected:true
            (Unify.convertible st 2 inferred shape_of_identity);
          assert_eq ~expected:[] (postponed st))
      in
      check ~frozen:false;
      check ~frozen:true);
  it "should restore a pruned datatype argument after a failed trial" (fun () ->
      let st = create () in
      let pair = datatype_family st in
      let later = variable 0 in
      let inferred_type = VFlex (fresh_meta st, []) in
      let param = fresh_meta st in
      let found =
        VDef (pair, [ EApp (VFlex (param, [ EApp later ])); EApp later ])
      in
      require
        (not (Unify.try_equate st 1 inferred_type found))
        "a rigid variable escaped the scope";
      require (not (meta_solved st param)) "the trial changed an argument";
      equal_int ~expected:2 (meta_count st);
      require (postponed st = []) "the trial left a postponed equation");
  it "should preserve a datatype argument when its spine can be matched"
    (fun () ->
      let st = create () in
      let pair = datatype_family st in
      let _, chosen = selection st in
      let later = variable 0 in
      let inferred_type = VFlex (fresh_meta st, []) in
      let param = fresh_meta st in
      let found =
        VDef
          ( pair,
            [
              EApp (VFlex (param, [ EApp chosen; EApp later ])); EApp set_value;
            ] )
      in
      Unify.equate st 1 inferred_type found;
      require (not (meta_solved st param)) "a matchable argument was pruned";
      equal_int ~expected:1 (List.length (postponed st)));
  it "should ensure that two metavariables are solved from either side"
    (fun () ->
      let st = create () in
      let narrow = fresh_meta st in
      let wide = fresh_meta st in
      let x = variable 0 in
      let y = variable 1 in
      (* ?narrow y =?= ?wide x y: only ?wide can hold the other side. *)
      Unify.equate st 2
        (VFlex (narrow, [ EApp y ]))
        (VFlex (wide, [ EApp y; EApp x ]));
      require (meta_solved st wide) "the wider metavariable was not solved";
      require
        (not (meta_solved st narrow))
        "the narrower metavariable was solved";
      let st = create () in
      let narrow = fresh_meta st in
      let wide = fresh_meta st in
      Unify.equate st 2
        (VFlex (wide, [ EApp y; EApp x ]))
        (VFlex (narrow, [ EApp y ]));
      require (meta_solved st wide) "the order of the sides mattered");
  it "should ensure that conversion does not solve metavariables" (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      require
        (not (Unify.convertible st 0 (VFlex (meta, [])) set_value))
        "an unsolved metavariable is convertible with a sort";
      require
        (not (meta_solved st meta))
        "a conversion test solved a metavariable";
      require
        (Unify.convertible st 0 set_value set_value)
        "a sort differs from itself";
      mismatch (fun () ->
          Unify.equate st 0 set_value (eval st [] (Def level_type))));
  it "should solve a kept metavariable when only its scope admits the equation"
    (fun () ->
      let check reverse =
        let st = create () in
        let wide = fresh_meta st and narrow = fresh_meta st in
        keep_meta st wide;
        let x = variable 0 and y = variable 1 in
        let wide_call = VFlex (wide, [ EApp y; EApp x ]) in
        let narrow_call = VFlex (narrow, [ EApp y ]) in
        if reverse then Unify.equate st 2 narrow_call wide_call
        else Unify.equate st 2 wide_call narrow_call;
        assert_eq ~expected:true (Unify.convertible st 2 wide_call narrow_call);
        assert_eq ~expected:false (meta_solved st narrow);
        assert_eq ~expected:[] (postponed st)
      in
      check false;
      check true;
      let st = create () in
      let left = fresh_meta st and right = fresh_meta st in
      freeze_meta st left;
      freeze_meta st right;
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 0 (VFlex (left, [])) (VFlex (right, []))));
  it "should ensure that functions are equal up to eta" (fun () ->
      let st = create () in
      let f = variable 0 in
      let expanded = eval st [ f ] (Lam (explicit "x", App (Var 1, Var 0))) in
      require
        (Unify.convertible st 1 expanded f)
        "eta expansion changed a function";
      require (Unify.convertible st 1 f expanded) "eta is not symmetric";
      require
        (not (Unify.convertible st 2 f (variable 1)))
        "distinct variables are equal";
      let hidden = { (explicit "x") with visibility = Implicit } in
      mismatch (fun () ->
          Unify.equate st 0
            (eval st [] (Pi (explicit "x", set, set)))
            (eval st [] (Pi (hidden, set, set))));
      let irrelevant = { (explicit "x") with irrelevant = true } in
      mismatch (fun () ->
          Unify.equate st 0
            (eval st [] (Pi (explicit "x", set, set)))
            (eval st [] (Pi (irrelevant, set, set)))));
  it "should distinguish which variable a nested function returns" (fun () ->
      let st = create () in
      let lambda index =
        eval st [] (Lam (explicit "x", Lam (explicit "y", Var index)))
      in
      assert_eq ~expected:true (Unify.convertible st 0 (lambda 1) (lambda 1));
      assert_eq ~expected:false (Unify.convertible st 0 (lambda 1) (lambda 0)));
  it "should ensure that records are equal up to eta and irrelevance" (fun () ->
      (* p = (fst p , snd p), and nothing else. *)
      let st = create () in
      let constructor, first, second = pair st ~irrelevant:false in
      let p = variable 0 in
      let projected field projection =
        VRigid (0, [ EProj (field, projection) ])
      in
      Unify.equate st 1
        (VCon (constructor, [ projected 1 second; projected 0 first ]))
        p;
      Unify.equate st 1 p
        (VCon (constructor, [ projected 1 second; projected 0 first ]));
      mismatch (fun () ->
          Unify.equate st 1
            (VCon (constructor, [ set_value; projected 0 first ]))
            p);
      (* An irrelevant field is the same whatever it holds. *)
      let st = create () in
      let constructor, first, _ = pair st ~irrelevant:true in
      Unify.equate st 1 (VCon (constructor, [ set_value; projected 0 first ])) p;
      Unify.equate st 1 p
        (VCon (constructor, [ VDef (erased, []); projected 0 first ]));
      mismatch (fun () ->
          Unify.equate st 1
            (VCon (constructor, [ VDef (erased, []); set_value ]))
            p));
  it "should require a known argument type for unit eta" (fun () ->
      let st = create () in
      let record, _ = unit_record st in
      let unit = datatype_info st record in
      let family_type = Pi (explicit "x", Def record, set) in
      let family =
        add_global st ~name:"Family" ~type_:family_type
          ~type_value:(eval st [] family_type)
          (Datatype
             {
               unit with
               record = false;
               eta = false;
               constructors = [||];
               indices = 1;
             })
      in
      let x = variable 0 and y = variable 1 in
      let at arg = VDef (family, [ EApp arg ]) in
      mismatch (fun () -> Unify.equate st 2 x y);
      mismatch (fun () ->
          Unify.equate_types st ~variable_type:no_variable_type 2 x y);
      mismatch (fun () -> Unify.equate st 2 (at x) (at y));
      Unify.equate_types st ~variable_type:no_variable_type 2 (at x) (at y);
      let point =
        add_global st ~name:"point" ~type_:(Def record)
          ~type_value:(VDef (record, []))
          Axiom
      in
      let neutral = VDef (point, []) in
      let compare a b =
        Unify.equate_types st ~variable_type:no_variable_type 2 (at a) (at b)
      in
      compare neutral x;
      compare y neutral;
      mismatch (fun () -> Unify.equate st 2 x neutral);
      unit.eta <- false;
      mismatch (fun () -> compare neutral x);
      mismatch (fun () ->
          Unify.equate_types st ~variable_type:no_variable_type 2 (at x) (at y)));
  it "should compare applications of one head at its domains" (fun () ->
      let st = create ~max_steps:4096 () in
      let unit, _ = unit_record st in
      let nat, _, _ = naturals st in
      let erased = { (explicit "e") with irrelevant = true } in
      (* Slot 0 is [g : ⊤ → .ℕ → ℕ → ℕ]; slots 1 and 2 are of type ⊤. *)
      let head_type =
        Pi
          ( explicit "u",
            Def unit,
            Pi (erased, Def nat, Pi (explicit "n", Def nat, Def nat)) )
      in
      let variable_type slot =
        if slot = 0 then eval st [] head_type else VDef (unit, [])
      in
      let nat_value = VDef (nat, []) in
      let compare left right =
        Unify.equate_argument st ~variable_type 3 nat_value left right
      in
      (* A spine lists the last argument first. *)
      let g u e n = VRigid (0, [ EApp n; EApp e; EApp u ]) in
      let zero = VLit (Nat 0) and one = VLit (Nat 1) in
      compare (g (variable 1) zero zero) (g (variable 2) one zero);
      equal_int ~expected:0 (depth st);
      mismatch (fun () ->
          compare (g (variable 1) zero zero) (g (variable 2) zero one));
      mismatch (fun () ->
          compare (VRigid (0, [ EApp (variable 1) ])) (g (variable 2) zero one));
      mismatch (fun () ->
          Unify.equate_argument st
            ~variable_type:(fun _ -> nat_value)
            3 nat_value
            (VRigid (0, [ EApp zero ]))
            (VRigid (0, [ EApp one ])));
      (* A definition's arguments are compared at its own type. *)
      let p =
        add_global st ~name:"p"
          ~type_:(Pi (explicit "u", Def unit, Def nat))
          ~type_value:(eval st [] (Pi (explicit "u", Def unit, Def nat)))
          Axiom
      in
      let call blocker argument =
        if blocker = Term.rigid then VDef (p, [ EApp argument ])
        else VBlocked (p, [ EApp argument ], blocker)
      in
      compare (call Term.rigid (variable 1)) (call Term.rigid (variable 2));
      compare
        (VBlocked (p, [ EApp (variable 1) ], Term.rigid))
        (VBlocked (p, [ EApp (variable 2) ], Term.rigid));
      (* A call blocked on a metavariable may still reduce. *)
      let blocker = fresh_meta st in
      mismatch (fun () ->
          compare (call blocker (variable 1)) (call blocker (variable 2))));
  it "should retry an equation of one global head at the head's type" (fun () ->
      (* As upstream, which retries a postponed equation at its type: once
         [H _n y = H _n z] reduces to [p y = p z], the arguments are
         compared at [p]'s domain [⊤]. Slots 1 and 2 are of type [⊤]. *)
      let st = create ~max_steps:4096 () in
      let unit, _ = unit_record st in
      let nat, _, _ = naturals st in
      let axiom name domain =
        let type_ = Pi (explicit "u", domain, Def nat) in
        add_global st ~name ~type_ ~type_value:(eval st [] type_) Axiom
      in
      let p = axiom "p" (Def unit) and q = axiom "q" (Def nat) in
      let postpone left right =
        st.postponed <-
          [
            {
              level = 3;
              left;
              right;
              origin = 0;
              inversion = 0;
              arguments = 0;
              guarded = false;
            };
          ]
      in
      let call head argument = VDef (head, [ EApp argument ]) in
      postpone (call p (variable 1)) (call p (variable 2));
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () -> Unify.wake st));
      assert_eq ~expected:None (Unify.retry st);
      postpone
        (VBlocked (p, [ EApp (variable 1) ], Term.rigid))
        (VBlocked (p, [ EApp (variable 2) ], Term.rigid));
      assert_eq ~expected:None (Unify.retry st);
      (* Arguments of a type with more than one value still differ. *)
      postpone (call q (VLit (Nat 0))) (call q (VLit (Nat 1)));
      assert_eq ~expected:Unify.Different
        (Unify.trial ~commit:false st (fun () -> Unify.wake st));
      require (Unify.retry st <> None) "a false retried equation was accepted";
      postpone (VDef (p, [])) (VLit (Nat 0));
      require (Unify.retry st <> None) "a false retried equation was accepted");
  it "should undo a run that raises and keep one that returns" (fun () ->
      let st = create () in
      let kept = fresh_meta st and undone = fresh_meta st in
      let count = Term.meta_count st in
      let run () =
        Unify.equate st 0 (VFlex (undone, [])) set_value;
        ignore (fresh_meta st);
        raise Exit
      in
      (match Unify.undo_on_error st run with
      | () -> fail "the run returned"
      | exception Exit -> ());
      assert_eq ~expected:false (meta_solved st undone);
      equal_int ~expected:count (Term.meta_count st);
      (* Inside a trial, what a returning run solves is undone with it. *)
      assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false st (fun () ->
             Unify.undo_on_error st (fun () ->
                 Unify.equate st 0 (VFlex (kept, [])) set_value)));
      assert_eq ~expected:false (meta_solved st kept);
      Unify.undo_on_error st (fun () ->
          Unify.equate st 0 (VFlex (kept, [])) set_value);
      assert_eq ~expected:true (meta_solved st kept));
  it "should take proofs of a proposition as equal" (fun () ->
      let st = create ~max_steps:4096 () in
      let prop = Sort (Proposition (Def level_zero)) in
      let axiom name type_ =
        add_global st ~name ~type_ ~type_value:(eval st [] type_) Axiom
      in
      (* [P : Set → Prop], [Q : Set → Set], and slot 0 is [R : Prop]. *)
      let p = axiom "P" (Pi (explicit "A", set, prop)) in
      let q = axiom "Q" (Pi (explicit "A", set, set)) in
      let variable_type _ = VSort (VProposition zero_level) in
      let compare type_ left right =
        Unify.equate_argument st ~variable_type 3 type_ left right
      in
      let at head = VDef (head, [ EApp set_value ]) in
      compare (at p) (variable 1) (variable 2);
      compare (VRigid (0, [])) (variable 1) (variable 2);
      mismatch (fun () -> compare (at q) (variable 1) (variable 2));
      mismatch (fun () ->
          compare
            (VDef (p, [ EApp set_value; EApp set_value ]))
            (variable 1) (variable 2));
      (* A metavariable among the proofs is solved, also inside the
         evidence wrapper. *)
      let meta = fresh_meta st in
      let proof = at q in
      compare (at p) (VDef (erased, [ EApp (VFlex (meta, [])) ])) proof;
      assert_eq ~expected:true (Unify.convertible st 3 (VFlex (meta, [])) proof));
  it "should synthesize singleton sections with relevant and erased fields"
    (fun () ->
      let st = create ~max_steps:4096 () in
      let unit, inhabitant = unit_record st in
      let nat, _, _ = naturals st in
      let binder = { (explicit "n") with visibility = Implicit } in
      let section = Pi (binder, Def nat, Def unit) in
      let discarded = { (explicit "discarded") with irrelevant = true } in
      let record, make =
        record_fixture st ~name:"Sections" ~parameters:0 set
          (fun id ->
            Pi (discarded, set, Pi (explicit "section", section, Def id)))
          [
            ("discarded", true, fun id -> Pi (explicit "self", Def id, set));
            ("section", false, fun id -> Pi (explicit "self", Def id, section));
          ]
      in
      let carrier = VDef (record, []) in
      let expected =
        App (App (Con make, Def erased), Lam (binder, Con inhabitant))
      in
      assert_eq ~expected:(Some expected) (Unify.singleton_term st 0 carrier);
      let outer = explicit "index" in
      let function_type = eval st [] (Pi (outer, Def nat, Def record)) in
      assert_eq
        ~expected:(Some (Lam (outer, expected)))
        (Unify.singleton_term st 0 function_type);
      Unify.equate_argument st ~variable_type:no_variable_type 2 carrier
        (variable 0) (variable 1);
      Unify.equate_argument st ~variable_type:no_variable_type 2 carrier
        (variable 1) (variable 0);
      equal_int ~expected:0 (depth st);
      mismatch (fun () ->
          Unify.equate_argument st ~variable_type:no_variable_type 2 carrier
            (variable 2) (variable 1));
      mismatch (fun () ->
          Unify.equate_argument st ~variable_type:no_variable_type 2 carrier
            (variable 0) (variable 2)));
  it "should use the supplied parameter when constructing a singleton record"
    (fun () ->
      let st = create ~max_steps:4096 () in
      let unit, inhabitant = unit_record st in
      let nat, _, _ = naturals st in
      let a = explicit "A" in
      let box id parameter = App (Def id, parameter) in
      let record, make =
        record_fixture st ~name:"Box" ~parameters:1
          (Pi (a, set, set))
          (fun id ->
            Pi (a, set, Pi (explicit "contents", Var 0, box id (Var 1))))
          [
            ( "contents",
              false,
              fun id -> Pi (a, set, Pi (explicit "self", box id (Var 0), Var 1))
            );
          ]
      in
      let carrier type_ = eval st [] (box record (Def type_)) in
      assert_eq
        ~expected:(Some (App (Con make, Con inhabitant)))
        (Unify.singleton_term st 0 (carrier unit));
      assert_eq ~expected:None (Unify.singleton_term st 0 (carrier nat));
      assert_eq ~expected:None (Unify.singleton_term st 0 (VDef (record, []))));
  it "should stop singleton synthesis at recursive record fields" (fun () ->
      let st = create ~max_steps:4096 () in
      let node, _ =
        record_fixture st ~name:"Node" ~parameters:0 set
          (fun id -> Pi (explicit "next", Def id, Def id))
          [ ("next", false, fun id -> Pi (explicit "self", Def id, Def id)) ]
      in
      let carrier = VDef (node, []) in
      assert_eq ~expected:None (Unify.singleton_term st 0 carrier);
      mismatch (fun () ->
          Unify.equate_argument st ~variable_type:no_variable_type 2 carrier
            (variable 0) (variable 1)));
  it "should report exhausted budgets while searching for singleton terms"
    (fun () ->
      let no_steps = create ~max_steps:0 () in
      let unit, _ = unit_record no_steps in
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (Unify.singleton_term no_steps 0 (VDef (unit, []))));
      let no_steps = create ~max_steps:0 () in
      let unit, _ = unit_record no_steps in
      let into_unit =
        VPi (explicit "x", set_value, { env = []; body = Def unit })
      in
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (Unify.singleton_term no_steps 0 into_unit));
      let shallow = create ~max_depth:1 () in
      let unit, _ = unit_record shallow in
      let into_unit =
        VPi (explicit "x", set_value, { env = []; body = Def unit })
      in
      raises ~expected:"depth budget"
        ~matches:(function Resource_exhausted Depth -> true | _ -> false)
        (fun () -> ignore (Unify.singleton_term shallow 0 into_unit)));
  it "should require saturated constructor terms and carrier types" (fun () ->
      let st = create () in
      let add name type_ definition =
        add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
      in
      let hidden, _, _ = pair st ~irrelevant:true in
      let hidden = (constructor_info st hidden).datatype in
      (datatype_info st hidden).irrelevant <- [| true; true |];
      let outcome = datatype_family st in
      let constructor_type =
        Pi
          ( explicit "A",
            set,
            Pi
              ( explicit "B",
                set,
                Pi
                  ( explicit "f",
                    Pi (explicit "_", Var 1, Def hidden),
                    App (App (Def outcome, Var 2), Var 1) ) ) )
      in
      let answer =
        add "answer" constructor_type
          (Constructor
             {
               datatype = outcome;
               ordinal = 0;
               parameters = 2;
               fields = 1;
               index_fields = None;
             })
      in
      (datatype_info st outcome).constructors <- [| answer |];
      let compare carrier left right =
        let info = { (datatype_info st outcome) with parameters = 1 } in
        let predicate =
          add "Predicate" (Pi (explicit "x", carrier, set)) (Datatype info)
        in
        let at value = VDef (predicate, [ EApp value ]) in
        Unify.equate_types st ~variable_type:no_variable_type 2 (at left)
          (at right)
      in
      let partial = App (Def outcome, Def hidden) in
      let carrier = App (partial, Def hidden) in
      let left = VCon (answer, [ variable 0 ]) in
      let right = VCon (answer, [ variable 1 ]) in
      compare carrier left right;
      mismatch (fun () -> compare partial left right);
      mismatch (fun () -> compare carrier left (VCon (answer, [])));
      mismatch (fun () ->
          compare carrier left (VCon (answer, [ variable 1; variable 1 ]))));
  it "should compare dependent constructor fields at the computed index type"
    (fun () ->
      let st = create ~max_steps:4096 () in
      let nat, _, _ = naturals st in
      let unit, _ = unit_record st in
      let add name type_ definition =
        add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
      in
      let family_type = Pi (explicit "index", Def nat, set) in
      let payload_type =
        let tree =
          Bind
            (Split_literal
               {
                 slot = 0;
                 cases = [: (Nat 0, Body (Def unit)) :];
                 fallback = Body (Def nat);
               })
        in
        add "Payload" family_type
          (Function { tree = Some tree; constant = None; builtin = None })
      in
      let info =
        {
          parameters = 0;
          indices = 1;
          constructors = [||];
          record = false;
          eta = false;
          projections = [||];
          transport_parameters = [||];
          irrelevant = [||];
          positive = [||];
          defined = true;
        }
      in
      let packet = add "Packet" family_type (Datatype info) in
      let make_type =
        Pi
          ( explicit "index",
            Def nat,
            Pi
              ( explicit "payload",
                App (Def payload_type, Var 0),
                App (Def packet, Var 1) ) )
      in
      let make =
        add "packet" make_type
          (Constructor
             {
               datatype = packet;
               ordinal = 0;
               parameters = 0;
               fields = 2;
               index_fields = Some [| true; false |];
             })
      in
      info.constructors <- [| make |];
      let compare ~carrier ~index =
        let carrier = VDef (packet, [ EApp (VLit (Nat carrier)) ]) in
        let instance value = VCon (make, [ value; VLit (Nat index) ]) in
        Unify.equate_argument st ~variable_type:no_variable_type 2 carrier
          (instance (variable 0))
          (instance (variable 1))
      in
      compare ~carrier:0 ~index:0;
      equal_int ~expected:0 (depth st);
      mismatch (fun () -> compare ~carrier:1 ~index:1);
      mismatch (fun () -> compare ~carrier:1 ~index:0));
  it "should compare natural literals with zero and successor constructors"
    (fun () ->
      let st = create () in
      let _, zero, suc = naturals st in
      let zero = VCon (zero, []) and suc n = VCon (suc, [ n ]) in
      let check value n expected =
        let literal = VLit (Nat n) in
        assert_eq ~expected (Unify.convertible st 0 value literal);
        assert_eq ~expected (Unify.convertible st 0 literal value)
      in
      check zero 0 true;
      check zero 1 false;
      check (suc zero) 1 true;
      check (suc zero) 0 false;
      check (suc (VLit (Nat 2))) 3 true;
      check (suc (VLit (Nat 2))) 2 false);
  it "should ensure that level equations are inverted" (fun () ->
      let st = create () in
      let a = variable 0 in
      let suc = Eval.level_successor st in
      let meta = fresh_meta st in
      let applied = VFlex (meta, [ EApp a ]) in
      Unify.equate st 1 (suc applied) (suc (suc a));
      require
        (Unify.convertible st 1 applied (suc a))
        "a successor was not inverted";
      let meta = fresh_meta st in
      let applied = VFlex (meta, [ EApp a ]) in
      (* ?m ⊔ a = lzero forces both to be lzero; a is a variable, so it fails. *)
      mismatch (fun () -> Unify.equate st 1 (suc a) zero_level);
      Unify.equate st 1 applied zero_level;
      require
        (Unify.convertible st 1 applied zero_level)
        "a level was not solved";
      mismatch (fun () -> Unify.equate st 1 a (suc a)));
  it "should keep a level applied to a constructor argument waiting" (fun () ->
      (* A solution could match on the constructor. Agda 2.8.0 leaves
         [?ℓ true a = lsuc a] unsolved; a level under an anonymous arrow
         never takes that argument. *)
      let st = create ~max_steps:4096 () in
      let _, choice = selection st in
      let a = variable 1 in
      let meta = fresh_meta st in
      let goal = VFlex (meta, [ EApp a; EApp choice ]) in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 2 goal (Eval.level_successor st a));
      equal_int ~expected:0 (solved_count st));
  it "should subtract a successor only when every level component admits it"
    (fun () ->
      let st = create () in
      let suc = Eval.level_successor st and join = Eval.level_maximum st in
      let a = variable 0 and b = variable 1 in
      let applied meta = VFlex (meta, [ EApp b; EApp a ]) in
      let expected = join a (suc b) in
      let rhs = join (suc a) (suc (suc b)) in
      let left = applied (fresh_meta st) and right = applied (fresh_meta st) in
      Unify.equate st 2 (suc left) rhs;
      Unify.equate st 2 rhs (suc right);
      assert_eq ~expected:true (Unify.convertible st 2 left expected);
      assert_eq ~expected:true (Unify.convertible st 2 right expected);
      let waits lhs rhs =
        assert_eq ~expected:Unify.Waits (Unify.probe_equate st 2 lhs rhs)
      in
      waits (suc (suc (applied (fresh_meta st)))) rhs;
      waits (suc (applied (fresh_meta st))) zero_level;
      waits (join (suc (suc zero_level)) (suc (applied (fresh_meta st)))) rhs);
  it "should share a level when opposite bounds meet across binders" (fun () ->
      let st = create () in
      let older = fresh_meta st and younger = fresh_meta st in
      keep_meta st older;
      keep_meta st younger;
      let a = VFlex (older, []) and b = VFlex (younger, []) in
      let join = Eval.level_maximum st in
      let first = join a b and second = join b a in
      Unify.equate st 2 a first;
      equal_int ~expected:1 (List.length (postponed st));
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 3 second b);
      assert_eq ~expected:false (meta_solved st older);
      assert_eq ~expected:false (meta_solved st younger);
      equal_int ~expected:1 (List.length (postponed st));
      Unify.equate st 3 second b;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st);
      assert_eq ~expected:false (meta_solved st older);
      assert_eq ~expected:true (meta_solved st younger);
      assert_eq ~expected:true (Unify.convertible st 0 a b));
  it "should meet opposite bounds at the same local level across binders"
    (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let at x y = VFlex (meta, [ EApp y; EApp x ]) in
      let i = variable 0 and j = variable 1 in
      let join = Eval.level_maximum st in
      Unify.equate st 2 i (join (at i j) i);
      assert_eq ~expected:false (meta_solved st meta);
      Unify.equate st 3 (join i (at i j)) (at i j);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st);
      assert_eq ~expected:true (Unify.convertible st 2 (at j i) j));
  it "should meet both bounds on a successor across extra binders" (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let at x y = VFlex (meta, [ EApp y; EApp x ]) in
      let i = variable 0 and j = variable 1 in
      let join = Eval.level_maximum st and suc = Eval.level_successor st in
      let m = at i j and bound = suc i in
      Unify.equate st 2 bound (join m bound);
      assert_eq ~expected:false (meta_solved st meta);
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 3 (join bound m) m);
      assert_eq ~expected:false (meta_solved st meta);
      Unify.equate st 3 (join bound m) m;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st);
      assert (Unify.convertible st 2 (at j i) (suc j)));
  it "should require the exact reciprocal successor bound" (fun () ->
      let i = variable 0 and j = variable 1 in
      let waits ?(guarded = false) upper lower xs ys =
        let st = create () in
        let meta = fresh_meta st in
        let at args = VFlex (meta, List.map (fun x -> EApp x) args) in
        let join = Eval.level_maximum st in
        let upper = upper st and lower = lower st in
        let first = join (at xs) upper in
        if guarded then Unify.postpone_guarded st 2 first upper
        else Unify.equate st 2 first upper;
        Unify.equate st 3 (at ys) (join lower (at ys));
        assert_eq ~expected:false (meta_solved st meta);
        equal_int ~expected:2 (List.length (postponed st))
      in
      let suc st = Eval.level_successor st i in
      waits suc (fun _ -> i) [ j; i ] [ j; i ];
      waits suc suc [ j; i ] [ i; j ];
      waits suc suc [ i; i ] [ i; i ];
      waits suc suc [ j ] [ j ];
      waits ~guarded:true suc suc [ j; i ] [ j; i ]);
  it "should respect the parameter position in permuted level bounds" (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let at x y z = VFlex (meta, [ EApp x; EApp y; EApp z ]) in
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let applied = at i k j in
      let join = Eval.level_maximum st in
      Unify.equate st 3 i (join applied i);
      assert_eq ~expected:false (meta_solved st meta);
      Unify.equate st 4 applied (join i applied);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st);
      assert_eq ~expected:j (Eval.force st (at j k i)));
  let generalized st =
    let m = fresh_meta st in
    keep_meta st m;
    freeze_meta st m;
    VFlex (m, [])
  in
  it "should project a generalized level across the written binders" (fun () ->
      let st = create () in
      let x = generalized st in
      let y = generalized st in
      let meta = fresh_meta st in
      let at a b =
        VFlex (meta, [ EApp a; EApp b; EApp (variable 1); EApp (variable 0) ])
      in
      let applied = at y x and join = Eval.level_maximum st in
      Unify.equate st 2 x (join applied x);
      assert_eq ~expected:false (meta_solved st meta);
      Unify.equate st 3 applied (join x applied);
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st);
      assert_eq ~expected:(variable 2)
        (Eval.force st (at (variable 3) (variable 2))));
  it "should require matching generalized parameters and distinct local slots"
    (fun () ->
      let i = variable 0 and j = variable 1 in
      let st = create () in
      let x = generalized st in
      let y = generalized st in
      let z = generalized st in
      let waits ?(guarded = false) ?other args =
        let meta = fresh_meta st in
        let at xs = VFlex (meta, List.map (fun v -> EApp v) xs) in
        let first = at args
        and second = at (Option.value ~default:args other) in
        let join = Eval.level_maximum st in
        if guarded then Unify.postpone_guarded st 2 x (join x first)
        else Unify.equate st 2 x (join x first);
        Unify.equate st 2 second (join x second);
        assert_eq ~expected:false (meta_solved st meta)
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
        let st = create () in
        let meta = fresh_meta st in
        let at xs = VFlex (meta, List.map (fun x -> EApp x) xs) in
        let join = Eval.level_maximum st in
        let first = at xs and second = at ys in
        if guarded then Unify.postpone_guarded st 3 first (join i first)
        else Unify.equate st 3 first (join i first);
        Unify.equate st 3 i (join second i);
        assert_eq ~expected:false (meta_solved st meta);
        equal_int ~expected:2 (List.length (postponed st))
      in
      waits ~guarded:false [ j; i ] [ k; i ];
      waits ~guarded:false [ i; k; j ] [ j; k; i ];
      waits ~guarded:false [ i; k; i ] [ i; k; i ];
      waits ~guarded:false [ j; i; k; j ] [ j; i; k; j ];
      waits ~guarded:false [ i; k; zero_level ] [ i; k; zero_level ];
      waits ~guarded:false [ j; k ] [ j; k ];
      waits ~guarded:true [ i; k; j ] [ i; k; j ];
      waits ~guarded:false [ j; i; i ] [ j; i; i ];
      waits ~guarded:false [ j ] [ j ];
      waits ~guarded:true [ j; i ] [ j; i ]);
  it "should charge the duplicate scan before using permuted bounds" (fun () ->
      let st = create ~max_steps:8 () in
      let i = variable 0 in
      let args = List.init 16 (fun slot -> EApp (variable slot)) in
      let meta = fresh_meta st in
      let maximum = VLevel (0, [ (i, 0); (VFlex (meta, args), 0) ]) in
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (Unify.absorb_level_maximum st 16 i maximum));
      assert_eq ~expected:false (meta_solved st meta);
      assert_eq ~expected:[] (postponed st));
  it "should preserve strict level bounds without inferring equality" (fun () ->
      let st = create () in
      let upper = fresh_meta st and lower = fresh_meta st in
      let a = VFlex (upper, []) and b = VFlex (lower, []) in
      let one = Eval.level_successor st zero_level in
      Unify.equate st 0 a (Eval.level_maximum st a b);
      equal_int ~expected:1 (List.length (postponed st));
      assert_eq ~expected:false (meta_solved st upper);
      assert_eq ~expected:false (meta_solved st lower);
      Unify.equate st 0 a one;
      Unify.equate st 0 b zero_level;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st));
  it "should postpone a level that is its own maximum under arguments"
    (fun () ->
      (* [?a x = ?a x ⊔ ?b x] bounds [?b] by [?a] without solving either. *)
      let st = create () in
      let upper = fresh_meta st and lower = fresh_meta st in
      let a = VFlex (upper, [ EApp (variable 0) ])
      and b = VFlex (lower, [ EApp (variable 0) ]) in
      Unify.equate st 1 a (Eval.level_maximum st a b);
      equal_int ~expected:1 (List.length (postponed st));
      assert_eq ~expected:false (meta_solved st upper);
      assert_eq ~expected:false (meta_solved st lower);
      (* Its own successor is still a contradiction. *)
      let impossible = Eval.level_maximum st (Eval.level_successor st a) b in
      assert_eq ~expected:Unify.Different (Unify.probe_equate st 1 a impossible));
  it "should identify only atoms equal to the same three-way maximum" (fun () ->
      let check ~guarded ~different =
        let st = create () in
        let applied () = VFlex (fresh_meta st, [ EApp (variable 0) ]) in
        let a = applied () and b = applied () and c = applied () in
        let join third = VLevel (0, [ (a, 0); (b, 0); (third, 0) ]) in
        if guarded then Unify.postpone_guarded st 1 a (join c)
        else Unify.equate st 1 a (join c);
        equal_int ~expected:0 (solved_count st);
        Unify.equate st 1 (join (if different then applied () else c)) b;
        equal_int
          ~expected:(if guarded || different then 0 else 1)
          (solved_count st);
        if not (guarded || different) then (
          Unify.equate st 1 c zero_level;
          Unify.equate st 1 a (variable 0);
          assert_eq ~expected:None (Unify.retry st);
          assert_eq ~expected:[] (postponed st);
          assert_eq ~expected:(variable 0) (Eval.force st b))
      in
      check ~guarded:false ~different:false;
      check ~guarded:true ~different:false;
      check ~guarded:false ~different:true);
  it "should share applied levels after both bounds and respect rollback"
    (fun () ->
      let st = create () in
      let a = fresh_meta st and b = fresh_meta st in
      let at meta i j = VFlex (meta, [ EApp j; EApp i ]) in
      let i = variable 0 and j = variable 1 in
      let l = at a i j and r = at b i j in
      let join = Eval.level_maximum st in
      Unify.equate st 2 (join l r) l;
      equal_int ~expected:1 (List.length (postponed st));
      assert_eq ~expected:Unify.Fits (Unify.probe_equate st 3 r (join r l));
      equal_int ~expected:0 (solved_count st);
      equal_int ~expected:1 (List.length (postponed st));
      Unify.equate st 3 r (join r l);
      Unify.equate st 2 (join l r) j;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st);
      assert_eq ~expected:i (Eval.force st (at a j i));
      assert_eq ~expected:i (Eval.force st (at b j i)));
  it
    "should keep applied level bounds separate without matching variable spines"
    (fun () ->
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let waits ?(guarded = false) xs ys =
        let st = create () in
        let applied xs = VFlex (fresh_meta st, List.map (fun x -> EApp x) xs) in
        let l = applied xs and r = applied ys in
        let join = Eval.level_maximum st in
        if guarded then Unify.postpone_guarded st 3 l (join l r)
        else Unify.equate st 3 l (join l r);
        Unify.equate st 3 (join r l) r;
        equal_int ~expected:0 (solved_count st);
        equal_int ~expected:2 (List.length (postponed st))
      in
      waits [ j; i ] [ k; i ];
      waits [ j; i ] [ j ];
      waits [ j; j ] [ j; j ];
      waits [ j; zero_level ] [ j; zero_level ];
      waits [ j; i ] [ i; j ];
      waits ~guarded:true [ j; i ] [ j; i ]);
  it "should decline a repeated slot before trying to solve applied bounds"
    (fun () ->
      let st = create () in
      let i = variable 0 and j = variable 1 in
      let applied () = VFlex (fresh_meta st, [ EApp j; EApp i; EApp i ]) in
      let a = applied () and b = applied () in
      assert_eq ~expected:false
        (Unify.absorb_level_maximum st 2 a (Eval.level_maximum st a b));
      equal_int ~expected:0 (solved_count st);
      assert_eq ~expected:[] (postponed st));
  it "should charge both alignment and matching of applied level arguments"
    (fun () ->
      let prefix = List.init 8 (fun i -> EApp (variable (9 - i))) in
      let exhaust xs ys =
        let st = create ~max_steps:8 () in
        let a = VFlex (fresh_meta st, xs) and b = VFlex (fresh_meta st, ys) in
        let maximum = VLevel (0, [ (a, 0); (b, 0) ]) in
        raises ~expected:"step budget"
          ~matches:(function Resource_exhausted Steps -> true | _ -> false)
          (fun () -> ignore (Unify.absorb_level_maximum st 10 a maximum));
        equal_int ~expected:0 (solved_count st);
        assert_eq ~expected:[] (postponed st)
      in
      (* The shared prefix consumes the budget before either the last
         comparison or the separate match against the single operand. *)
      exhaust (prefix @ [ EApp (variable 0) ]) (prefix @ [ EApp (variable 1) ]);
      exhaust prefix prefix);
  it "should distinguish the same level functions at different arguments"
    (fun () ->
      let st = create () in
      let a = fresh_meta st and b = fresh_meta st in
      let at m x = VFlex (m, [ EApp x ]) in
      let join x = Eval.level_maximum st (at a x) (at b x) in
      let i = variable 0 in
      Unify.equate st 1 (at a zero_level) (join zero_level);
      Unify.equate st 1 (at b i) (join i);
      equal_int ~expected:0 (solved_count st);
      equal_int ~expected:2 (List.length (postponed st));
      (* The constant zero function and the identity satisfy both bounds. *)
      Unify.equate st 1 (at a i) zero_level;
      Unify.equate st 1 (at b i) i;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st));
  it "should allow strict level bounds that share only the middle application"
    (fun () ->
      let check reverse =
        let st = create () in
        let applied () = VFlex (fresh_meta st, [ EApp (variable 0) ]) in
        let a = applied () and b = applied () and c = applied () in
        let join = Eval.level_maximum st in
        (* c ≤ a ≤ b does not imply a = b, in either order of the join. *)
        assert_eq ~expected:false (Unify.absorb_level_maximum st 1 b (join a c));
        Unify.equate st 1 a (join a c);
        Unify.equate st 1 b (if reverse then join b a else join a b);
        equal_int ~expected:0 (solved_count st);
        equal_int ~expected:2 (List.length (postponed st));
        Unify.equate st 1 c zero_level;
        Unify.equate st 1 a zero_level;
        Unify.equate st 1 b (Eval.level_successor st zero_level);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected:[] (postponed st)
      in
      check false;
      check true);
  it "should search the first 32 pending equations for a reciprocal bound"
    (fun () ->
      let probe padding =
        let st = create () in
        let applied () = VFlex (fresh_meta st, [ EApp (variable 0) ]) in
        let a = applied () and b = applied () in
        let join = Eval.level_maximum st a b in
        Unify.equate st 1 a join;
        for _ = 1 to padding do
          Unify.postpone_guarded st 1 a join
        done;
        let result = Unify.probe_equate st 1 b join in
        equal_int ~expected:0 (solved_count st);
        equal_int ~expected:(padding + 1) (List.length (postponed st));
        result
      in
      assert_eq ~expected:Unify.Fits (probe 31);
      assert_eq ~expected:Unify.Waits (probe 32));
  it "should charge guarded equations while scanning for a reciprocal bound"
    (fun () ->
      let st = create ~max_steps:8 () in
      let a = VFlex (fresh_meta st, []) and b = VFlex (fresh_meta st, []) in
      let join = VLevel (0, [ (a, 0); (b, 0) ]) in
      for _ = 1 to 9 do
        Unify.postpone_guarded st 0 a join
      done;
      let pending = postponed st in
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (Unify.absorb_level_maximum st 0 b join));
      equal_int ~expected:0 (solved_count st);
      assert_eq ~expected:pending (postponed st));
  it "should reject a level bound containing its own successor" (fun () ->
      let st = create () in
      let a = VFlex (fresh_meta st, []) and b = VFlex (fresh_meta st, []) in
      let impossible = Eval.level_maximum st (Eval.level_successor st a) b in
      assert_eq ~expected:Unify.Different (Unify.probe_equate st 0 a impossible));
  it
    "should subtract a common successor from an open level with a constant \
     floor" (fun () ->
      let st = create () in
      let suc = Eval.level_successor st and join = Eval.level_maximum st in
      let a = variable 0 in
      let hole = VFlex (fresh_meta st, [ EApp a ]) in
      let two = suc (suc zero_level) in
      let target = join (suc two) (suc a) in
      assert_eq ~expected:true (Unify.try_equate st 1 (suc hole) target);
      assert_eq ~expected:true (Unify.convertible st 1 hole (join two a)));
  it "should postpone a level equation while one of its atoms can still reduce"
    (fun () ->
      let st = create ~max_steps:1024 () in
      let select, chosen =
        selection ~result_type:(fun _ -> Def level_type) st
      in
      let suc = Eval.level_successor st in
      let a = variable 1 in
      let pending = VFlex (fresh_meta st, []) in
      let fixed = suc a in
      let right = suc (select pending a) in
      assert_eq ~expected:Unify.Waits (Unify.probe_equate st 2 fixed right);
      assert_eq ~expected:Unify.Different
        (Unify.probe_equate st 2 fixed (suc (select (variable 0) a)));
      Unify.equate st 2 fixed right;
      equal_int ~expected:1 (List.length (postponed st));
      Unify.equate st 2 pending chosen;
      assert_eq ~expected:None (Unify.retry st);
      assert_eq ~expected:[] (postponed st));
  it "should solve only a maximum of unshifted flexible levels to zero"
    (fun () ->
      let st = create () in
      let join = Eval.level_maximum st and suc = Eval.level_successor st in
      let hole () = VFlex (fresh_meta st, []) in
      let a = hole () and b = hole () and c = hole () and d = hole () in
      Unify.equate st 0 (join a b) zero_level;
      Unify.equate st 0 zero_level (join c d);
      List.iter
        (fun level ->
          assert_eq ~expected:true (Unify.convertible st 0 level zero_level))
        [ a; b; c; d ];
      let waits level =
        assert_eq ~expected:Unify.Waits
          (Unify.probe_equate st 1 level zero_level)
      in
      waits (join (suc (hole ())) (hole ()));
      waits (join (variable 0) (hole ()));
      waits (join (suc zero_level) (join (hole ()) (hole ()))));
  it "should compare open levels by their constants and shifted variables"
    (fun () ->
      let st = create ~max_steps:100_000 () in
      let a = variable 0 and b = variable 1 in
      let suc = Eval.level_successor st and join = Eval.level_maximum st in
      let one = suc zero_level in
      (* Zero tests the constant floor. A large value for one variable
         exposes its presence and offset independently of the other. *)
      let valuations = [ (0, 0); (8, 0); (0, 8) ] in
      let cases =
        [
          (zero_level, fun _ _ -> 0);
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
              let env = [ VLevel (y, []); VLevel (x, []) ] in
              assert_eq
                ~expected:(VLevel (expected x y, []))
                (eval st env quoted))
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
                (Unify.sort_leq st 2 (VUniverse level) (VUniverse other)))
            cases)
        cases);
  it "should compare and raise proposition and omega sorts" (fun () ->
      let st = create () in
      let prop = VProposition zero_level in
      let higher_prop = VProposition (Eval.level_successor st zero_level) in
      let omega = VOmega 2 and higher = VOmega 3 in
      List.iter
        (fun (left, right, expected) ->
          assert_eq ~expected (Unify.sort_leq st 0 left right))
        [
          (prop, prop, true);
          (prop, higher_prop, true);
          (higher_prop, prop, false);
          (prop, VUniverse zero_level, true);
          (VUniverse zero_level, prop, false);
          (omega, omega, true);
          (omega, higher, true);
          (higher, omega, false);
        ];
      assert_eq ~expected:true
        (Unify.convertible st 0 (VSort omega) (VSort (VOmega 2)));
      assert_eq ~expected:false
        (Unify.convertible st 0 (VSort omega) (VSort higher));
      assert_eq ~expected:higher (Unify.pi_sort st 0 omega higher);
      assert_eq ~expected:higher (Unify.pi_sort st 0 higher omega);
      assert_eq ~expected:higher (Unify.successor_sort st omega));
  it "should order Propω below Setω and keep the codomain's kind" (fun () ->
      let st = create () in
      let prop = VProposition zero_level and set = VUniverse zero_level in
      let prop_omega = VProposition_omega 0 and omega = VOmega 0 in
      List.iter
        (fun (left, right, expected) ->
          assert_eq ~expected (Unify.sort_leq st 0 left right))
        [
          (prop, prop_omega, true);
          (set, prop_omega, false);
          (prop_omega, omega, true);
          (omega, prop_omega, false);
          (prop_omega, VProposition_omega 1, true);
          (VProposition_omega 1, omega, false);
          (prop_omega, prop, false);
        ];
      assert_eq ~expected:false
        (Unify.convertible st 0 (VSort prop_omega) (VSort omega));
      assert_eq ~expected:prop_omega (Unify.pi_sort st 0 omega prop);
      assert_eq ~expected:omega (Unify.pi_sort st 0 prop_omega set);
      assert_eq ~expected:(VProposition_omega 1)
        (Unify.pi_sort st 0 (VOmega 1) prop_omega);
      assert_eq ~expected:(VOmega 1) (Unify.successor_sort st prop_omega);
      match Unify.pi_sort st 0 set prop with
      | VProposition level ->
          require (Unify.convertible st 0 level zero_level) "Set → Prop"
      | _ -> fail "a function into Prop left Prop");
  it "should ensure that sorts of function types follow their levels" (fun () ->
      let st = create () in
      let one = Eval.level_successor st zero_level in
      (match Unify.pi_sort st 0 (VUniverse zero_level) (VUniverse one) with
      | VUniverse level ->
          require (Unify.convertible st 0 level one) "max of 0 and 1"
      | _ -> fail "a small function type left the hierarchy");
      (match
         Unify.pi_sort st 0 (VUniverse zero_level) (VUniverse (variable 0))
       with
      | VOmega 0 -> ()
      | _ -> fail "a level-polymorphic function type has a finite level");
      require
        (Unify.sort_leq st 0 (VUniverse zero_level) (VUniverse one))
        "Set ≤ Set₁";
      require
        (not (Unify.sort_leq st 0 (VUniverse one) (VUniverse zero_level)))
        "Set₁ ≤ Set";
      require (Unify.sort_leq st 0 (VUniverse one) (VOmega 0)) "Set₁ ≤ Setω";
      require
        (not (Unify.sort_leq st 0 (VOmega 0) (VUniverse one)))
        "Setω ≤ Set₁";
      match Unify.successor_sort st (VUniverse zero_level) with
      | VUniverse level ->
          require (Unify.convertible st 0 level one) "the sort of Set"
      | _ -> fail "the sort of Set is not a universe");
  it "should keep an outer maximum and detect a dependent level spine"
    (fun () ->
      let st = create () in
      let meta = fresh_meta st in
      let outer = Eval.level_maximum st (variable 0) (VFlex (meta, [])) in
      let domain = VUniverse zero_level in
      (match Unify.pi_sort st 1 domain (VProposition outer) with
      | VProposition result -> assert (Unify.convertible st 1 result outer)
      | _ -> fail "an outer level left its universe");
      let dependent = VFlex (meta, [ EApp (variable 1) ]) in
      assert (Unify.pi_sort st 1 domain (VUniverse dependent) = VOmega 0));
  it "should keep outer variable applications when strengthening a codomain"
    (fun () ->
      let st = create () in
      let domain = VUniverse zero_level in
      let outer = VRigid (0, [ EApp (variable 1) ]) in
      let inner = VRigid (0, [ EApp (variable 2) ]) in
      assert_eq ~expected:(VUniverse outer)
        (Unify.pi_sort st 2 domain (VUniverse outer));
      assert_eq ~expected:(VProposition_omega 0)
        (Unify.pi_sort st 2 domain (VProposition inner)));
  it "should preserve a positive floor in a level equation against zero"
    (fun () ->
      let st = create () in
      let hole = VFlex (fresh_meta st, []) in
      let floor = Eval.level_successor st zero_level in
      let maximum = Eval.level_maximum st floor hole in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 0 maximum zero_level);
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 0 zero_level maximum));
  it "should detect an inner level among otherwise outer atoms" (fun () ->
      let st = create () in
      let both = Eval.level_maximum st (variable 0) (variable 1) in
      assert_eq ~expected:(VOmega 0)
        (Unify.pi_sort st 1 (VUniverse zero_level) (VUniverse both)));
  it "should keep a constructor-refined family with unsupported arguments open"
    (fun () ->
      let st = create () in
      let _, choice = selection st in
      let carrier =
        match choice with
        | VCon (id, []) -> (constructor_info st id).datatype
        | _ -> fail "expected the choice constructor"
      in
      let meta = fresh_meta st in
      let family = VFlex (meta, [ EApp choice; EApp (VLit (Nat 0)) ]) in
      Unify.equate st 0 family (VDef (carrier, []));
      assert_eq ~expected:false (Unify.try_stuck_family st);
      assert_eq ~expected:false (meta_solved st meta);
      equal_int ~expected:1 (List.length (postponed st)));
  it "should preserve reflexive and strict ordering between omega sorts"
    (fun () ->
      let st = create () in
      let smaller = VOmega 0 and larger = VOmega 1 in
      assert_eq ~expected:true (Unify.sort_leq st 0 smaller smaller);
      assert_eq ~expected:true (Unify.sort_leq st 0 smaller larger);
      assert_eq ~expected:false (Unify.sort_leq st 0 larger smaller));
  it "should keep a level equation with a rigid atom open against zero"
    (fun () ->
      let st = create () in
      let rigid = variable 0 in
      let hole = VFlex (fresh_meta st, [ EApp rigid ]) in
      let maximum = Eval.level_maximum st rigid hole in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 1 maximum zero_level);
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 1 zero_level maximum));
  (* The interval's endpoints and De Morgan operations, as
     Agda.Primitive.Cubical declares them. Conversion ignores their types. *)
  let interval st =
    let add name definition =
      add_global st ~name ~type_:set ~type_value:set_value
        (Primitive definition)
    in
    let zero = add "i0" Interval_zero and one = add "i1" Interval_one in
    let min = add "primIMin" Interval_min in
    let max = add "primIMax" Interval_max in
    let negation = add "primINeg" (Interval_negation { zero; one; min; max }) in
    let call id arguments = Eval.apply_global st id arguments in
    ( VDef (zero, []),
      VDef (one, []),
      (fun left right -> call min [ left; right ]),
      (fun left right -> call max [ left; right ]),
      fun operand -> call negation [ operand ] )
  in
  it "should sleep only while a projected path cannot be assigned" (fun () ->
      let check trailing =
        let st = create () in
        let add name definition =
          add_global st ~name ~type_:set ~type_value:set_value definition
        in
        let zero = add "i0" (Primitive Interval_zero)
        and one = add "i1" (Primitive Interval_one)
        and op = add "apply" (Primitive Path_apply)
        and field = add "fst" Axiom in
        let endpoints = { zero; one; min = -1; max = -1 } in
        st.faces <-
          { st.faces with endpoints; path_elim = op; path = add "PathP" Axiom };
        let wrong = add "wrong" Axiom in
        let m = fresh_meta st in
        let p =
          if trailing then variable 0 else VRigid (0, [ EProj (0, field) ])
        in
        let at path =
          let v =
            Eval.apply_global st op
              [
                zero_level; set_value; variable 1; variable 2; path; variable 3;
              ]
          in
          if trailing then Eval.project st v 0 field else v
        in
        let blocked = at (VFlex (m, [ EApp p ])) and neutral = at p in
        if trailing then Unify.equate st 4 blocked neutral
        else Unify.equate st 4 neutral blocked;
        let original = List.hd (postponed st) in
        assert_eq ~expected:true (Unify.waits_on_path st original);
        (if not trailing then
           (* An argument that could become a bare variable must be
             reconsidered even when the path itself remains unsolved. *)
           let arg = VFlex (fresh_meta st, []) in
           let open_path = at (VFlex (m, [ EApp arg ])) in
           assert_eq ~expected:false
             (Unify.waits_on_path st { original with right = open_path }));
        let solve body =
          Unify.equate st 0
            (VFlex (m, []))
            (eval st [] (Lam (explicit "p", body)))
        in
        assert_eq ~expected:Unify.Different
          (Unify.trial ~commit:false st (fun () ->
               solve (Def wrong);
               Unify.wake st));
        assert_eq ~expected:false (meta_solved st m);
        assert_eq ~expected:None (Unify.retry st);
        require
          (List.hd (postponed st) == original)
          "rebuilt a sleeping equation";
        solve (Var 0);
        assert_eq ~expected:false (Unify.waits_on_path st original);
        assert_eq ~expected:None (Unify.retry st);
        assert_eq ~expected:[] (postponed st)
      in
      List.iter check [ false; true ]);
  it "should roll back a reflected path if either endpoint disagrees" (fun () ->
      let st = create () in
      let add name definition =
        add_global st ~name ~type_:set ~type_value:set_value definition
      in
      let zero = add "i0" (Primitive Interval_zero) in
      let one = add "i1" (Primitive Interval_one) in
      let endpoints = { zero; one; min = -1; max = -1 } in
      let neg = add "neg" (Primitive (Interval_negation endpoints)) in
      let path_elim = add "apply" (Primitive Path_apply) in
      st.faces <-
        { st.faces with endpoints; path = add "PathP" Axiom; path_elim };
      let x = variable 0 and y = variable 1 in
      let p = variable 2 and i = variable 3 in
      let family =
        VLam (explicit "_", { env = []; body = Def (add "A" Axiom) })
      in
      let at left right path point =
        [ zero_level; family; left; right; path; point ]
      in
      let rhs = Eval.apply_global st path_elim (at x y p i) in
      let reversed = Eval.apply_global st neg [ i ] in
      let meta = fresh_meta st in
      let hole = VFlex (meta, spine_of [ x; y; p ]) in
      (* Solving ?q (~ i) = p i requires ?q to start at y and end at x. *)
      let solve left right =
        Unify.assign_path st 4 (spine_of (at left right hole reversed)) rhs
      in
      let reject left right =
        assert_eq ~expected:false (solve left right);
        assert_eq ~expected:false (meta_solved st meta);
        equal_int ~expected:0 st.solved;
        assert_eq ~expected:[] (postponed st)
      in
      reject x x;
      reject y y;
      assert_eq ~expected:true (solve y x);
      let solution = Eval.force st hole in
      assert_eq ~expected:y (Eval.apply st solution (VDef (zero, [])));
      assert_eq ~expected:x (Eval.apply st solution (VDef (one, []))));
  let transport st =
    let add name definition =
      add_global st ~name ~type_:set ~type_value:set_value definition
    in
    let zero = add "i0" (Primitive Interval_zero) in
    let one = add "i1" (Primitive Interval_one) in
    let endpoints = { zero; one; min = -1; max = -1 } in
    let names = { interval = -1; endpoints; negation = -1 } in
    let transp = add "transport" (Primitive (Kan (Transport, names))) in
    st.faces <- { st.faces with path = add "Path" Axiom };
    let call ?(face = zero) ?(base = 2) level body =
      let line = VLam (explicit "i", { env = [ variable level ]; body }) in
      VDef
        (transp, spine_of [ zero_level; line; VDef (face, []); variable base ])
    in
    (call, one, add "F" Axiom, add "A" Axiom)
  in
  it
    "should compare shared transport syntax only under matching rigid \
     substitutions" (fun () ->
      let st = create ~eval_mode:Native ~max_steps:100000 () in
      let call, one, f, a = transport st in
      let rec tree n =
        if n = 0 then Var 1
        else
          let child = tree (n - 1) in
          App (App (Def f, child), child)
      in
      let check = Unify.equate st 4 in
      check (call 0 (tree 18)) (call 0 (tree 18));
      mismatch (fun () -> check (call 0 (Var 1)) (call 1 (Var 1)));
      mismatch (fun () -> check (call 0 (Var 1)) (call 0 (Def a)));
      mismatch (fun () -> check (call 0 (Var 1)) (call ~base:3 0 (Var 1)));
      mismatch (fun () -> check (call 0 (Var 1)) (call ~face:one 0 (Var 1)));
      let b = explicit "x" in
      let pi binder = call 0 (Pi (binder, Def a, Def a)) in
      mismatch (fun () -> check (pi b) (pi { b with erased = true }));
      mismatch (fun () -> check (pi b) (pi { b with irrelevant = true }));
      let hole = fresh_meta st in
      check (call 0 (Meta hole)) (call 0 (Def a));
      assert_eq ~expected:(VDef (a, [])) (Eval.force st (VFlex (hole, [])));
      st.fuel <- 2;
      raises ~expected:"step limit"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> check (call 0 (tree 4)) (call 0 (tree 4))));
  it
    "should read projected families in the current solution state after \
     rollback" (fun () ->
      let check eval_mode =
        let st = create ~eval_mode () in
        let call, _, f, a = transport st in
        let project field = function
          | VDef (id, spine) ->
              VDef (id, EProj (field, f) :: EProj (1, f) :: spine)
          | _ -> fail "missing transport"
        in
        let hole = fresh_meta st in
        let left = project 0 (call 0 (Meta hole))
        and right = project 0 (call 1 (Def a)) in
        let trial id =
          Unify.trial ~commit:false st (fun () ->
              Unify.set_solution st hole (VDef (id, []));
              Unify.equate st 4 left right)
        in
        assert_eq ~expected:Unify.Fits (trial a);
        assert_eq ~expected:Unify.Different (trial f);
        assert_eq ~expected:false (meta_solved st hole);
        mismatch (fun () ->
            Unify.equate st 4 right (project 1 (call 1 (Def a))));
        Unify.equate st 4 left right;
        assert_eq ~expected:(VDef (a, [])) (Eval.force st (VFlex (hole, [])))
      in
      List.iter check [ Reference; Cached; Native ]);
  it "should retain ordinary family comparisons during capture and rewriting"
    (fun () ->
      let st = create ~eval_mode:Native () in
      let call, _, f, a = transport st in
      let compare () =
        let line () = call 0 (App (Def f, Def a)) in
        let before = st.fuel in
        Unify.equate st 4 (line ()) (line ());
        before - st.fuel
      in
      let direct = compare () in
      let captured =
        Eval.with_operand_capture st ~quotation:erased ~return:None compare
      in
      require (captured > direct) "capture skipped opening the families";
      let rule =
        add_rewrite_rule st
          {
            proof = erased;
            head = a;
            uninvertible = true;
            patterns = [ Rewrite_variable 0 ];
            arity = 1;
            variables = 1;
            rhs = Var 0;
          }
      in
      activate_rewrite_rules st [ rule ];
      equal_int ~expected:captured (compare ()));
  it "should reduce the endpoints of interval operations as upstream does"
    (fun () ->
      let st = create () in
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
      let st = create () in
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
      let st = create () in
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
      let st = create () in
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
      let st = create () in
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
      let st = create () in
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
      let hole = VFlex (fresh_meta st, []) in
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
      let st = create () in
      let atom i = (variable i, i land 1 = 0) in
      let cases =
        List.init 24 (fun i -> [ atom 0; atom (i + 1); atom (i + 1) ])
      in
      let flip = List.map (fun (x, p) -> (x, not p)) in
      let hole = VFlex (fresh_meta st, []) in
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
      let st = create ~max_steps:250000 () in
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
      let st = create () in
      let _, _, meet, join, _ = interval st in
      let pair = join (variable 0) (variable 1) in
      let large = List.fold_left meet pair (List.init 16 (fun _ -> pair)) in
      st.fuel <- 4096;
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (Unify.interval_form st large));
      equal_int ~expected:0 st.fuel);
  it "should wait when an interval expression waits for a metavariable"
    (fun () ->
      let st = create () in
      let _, _, meet, _, _ = interval st in
      let hole = VFlex (fresh_meta st, []) in
      let i = variable 0 and j = variable 1 in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 2 (meet hole i) (meet i j)));
  it "should preserve endpoint lookup order in an indexed face environment"
    (fun () ->
      let names = { zero = 7; one = 8; min = 9; max = 10 } in
      let check level map =
        let expected =
          List.init level (fun i ->
              let j = level - 1 - i in
              match List.assoc_opt j map with
              | Some true -> VDef (names.one, [])
              | Some false -> VDef (names.zero, [])
              | None -> variable j)
        in
        assert_eq ~expected (Unify.face_environment names level map)
      in
      let map = List.init 512 (fun i -> (i, i land 1 = 0)) in
      check 0 map;
      check 1024 map;
      check 30 ((2, false) :: (-1, false) :: (4, false) :: map);
      check 12 (List.take 7 map);
      check 12 (List.take 8 map));
  it "should restrict only direct captures of a single face variable" (fun () ->
      let st = create ~max_steps:100_000 () in
      let names = { zero = 7; one = 8; min = 9; max = 10 } in
      let binder = explicit "o" in
      let close env = VLam (binder, { env; body = Var 1 }) in
      let i = variable 1 and j = variable 2 in
      let restrict map v =
        Unify.restrict_face_operand st ~nested:false names 3 map v
      in
      let rec shared n =
        if n = 0 then variable 0
        else
          let v = shared (n - 1) in
          VRigid (0, [ EApp v; EApp v ])
      in
      let graph = shared 20 in
      let before = remaining_steps st in
      let term = close [ i; graph; j; i ] in
      List.iter
        (fun p ->
          let map = [ (1, p) ] in
          match restrict map term with
          | Some (VLam (_, { env = [ a; x; y; b ]; _ }) as restricted) ->
              let endpoint = VDef ((if p then names.one else names.zero), []) in
              assert_eq ~expected:endpoint a;
              assert_eq ~expected:endpoint b;
              require (x == graph && y == j) "copied an independent capture";
              assert_eq ~expected:endpoint (Eval.apply st restricted set_value)
          | _ -> fail "lost the restricted closure")
        [ true; false ];
      require (before - remaining_steps st < 4096) "expanded a shared graph";
      let meta = fresh_meta st in
      List.iter
        (fun nested ->
          assert_eq ~expected:None (restrict [ (1, true) ] (close [ nested ])))
        [
          close [ i ];
          VFlex (meta, [ EApp i ]);
          VBlocked (42, [ EApp i ], meta);
          VLevel (0, [ (i, 1) ]);
          VSort (VUniverse i);
          VPi (binder, i, { env = []; body = set });
          VCon (9, [ i ]);
          VRigid (1, [ EApp j ]);
          shared 270;
        ];
      assert_eq ~expected:None (restrict [ (1, true); (2, false) ] term);
      assert_eq ~expected:None
        (restrict [ (1, true) ] (close (List.init 49 variable)));
      assert_eq ~expected:None (restrict [ (3, true) ] term);
      charge st (remaining_steps st);
      raises ~expected:"step limit"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (restrict [ (1, true) ] term)));
  it
    "should restrict nested captures without opening or duplicating a shared \
     term" (fun () ->
      let st = create ~max_steps:100_000 () in
      let names = { zero = 7; one = 8; min = 9; max = 10 } in
      let b = explicit "o" in
      let close env = VLam (b, { env; body = Var 1 }) in
      let i = variable 1 and j = variable 0 in
      let meta = fresh_meta st in
      let nested =
        VPi (b, i, { env = [ VFlex (meta, [ EApp i ]); j ]; body = Var 1 })
      in
      let rec share n =
        if n = 0 then close [ nested ]
        else
          let x = share (n - 1) in
          VRigid (0, [ EApp x; EApp x ])
      in
      let dag = share 22 in
      let restrict v =
        Unify.restrict_face_operand st ~nested:true names 2 [ (1, true) ] v
      in
      let before = remaining_steps st in
      (match restrict (close [ dag; dag; j ]) with
      | Some (VLam (_, { env = [ x; y; z ]; _ })) ->
          require (x != dag && y != dag && z == j) "copied the wrong captures";
          let rec leaf = function
            | VRigid (0, [ EApp first; EApp _ ]) -> leaf first
            | v -> v
          in
          let one = VDef (names.one, []) in
          assert_eq
            ~expected:
              (close
                 [
                   VPi
                     ( b,
                       one,
                       { env = [ VFlex (meta, [ EApp one ]); j ]; body = Var 1 }
                     );
                 ])
            (leaf x);
          assert_eq ~expected:(leaf x) (leaf y)
      | _ -> fail "lost the restricted graph");
      require (before - remaining_steps st < 4096) "expanded a shared subterm";
      assert_eq ~expected:false (meta_solved st meta);
      List.iter
        (fun v -> assert_eq ~expected:None (restrict (close [ v ])))
        [
          VRigid (1, [ EApp j ]);
          VBlocked (42, [ EApp i ], meta);
          VLevel (0, [ (i, 1) ]);
          VSort (VUniverse i);
          share 270;
        ];
      st.call_inference <- Lossy;
      assert_eq ~expected:None (restrict (close [ dag ])));
  it "should replay only changed cubical heads under a single face" (fun () ->
      let st = create () in
      let add name primitive =
        add_global st ~name ~type_:set ~type_value:set_value
          (Primitive primitive)
      in
      let zero = add "i0" Interval_zero and one = add "i1" Interval_one in
      let names =
        {
          zero;
          one;
          min = add "min" Interval_min;
          max = add "max" Interval_max;
        }
      in
      let neg = add "neg" (Interval_negation names)
      and union = add "or" (Partial_union names)
      and path = add "apply" Path_apply in
      let i = variable 0 and j = variable 1 in
      let complement x = Eval.apply_global st neg [ x ] in
      let wall x = VLam (explicit "o", { env = [ x ]; body = Var 1 }) in
      let point =
        Eval.apply_global st path
          [ set_value; set_value; VDef (zero, []); VDef (one, []); j; i ]
      in
      let join x y = Eval.apply_global st names.max [ x; y ] in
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
      let observe v = Eval.quote st 2 (Eval.apply st v (VDef (erased, []))) in
      List.iter
        (fun map ->
          List.iter
            (fun v ->
              let expected =
                eval st (Unify.face_environment names 2 map) (Eval.quote st 2 v)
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
      let st = create ~eval_mode:Native () in
      let add name primitive =
        add_global st ~name ~type_:set ~type_value:set_value
          (Primitive primitive)
      in
      let zero = add "i0" Interval_zero and one = add "i1" Interval_one in
      let names = { zero; one; min = -1; max = -1 } in
      let path = add "apply" Path_apply
      and union = add "or" (Partial_union names) in
      let i = variable 0 and j = variable 1 in
      let left = VLam (explicit "o", { env = []; body = Def zero }) in
      let right = VLam (explicit "o", { env = []; body = Def one }) in
      let point =
        VDef (path, spine_of [ set_value; set_value; left; right; j; i ])
      in
      let system =
        VDef (union, spine_of [ set_value; i; j; set_value; left; right ])
      in
      let choose v = Unify.face_branch st names 2 [ (0, v) ] in
      assert_eq ~expected:left (choose false point);
      assert_eq ~expected:right (choose true point);
      assert_eq ~expected:right (choose false system);
      assert_eq ~expected:left (choose true system);
      let neg = add "neg" (Interval_negation names) in
      let inverted =
        VDef
          ( union,
            spine_of
              [ set_value; VDef (neg, [ EApp i ]); i; set_value; left; right ]
          )
      in
      assert_eq ~expected:left (choose false inverted);
      assert_eq ~expected:right (choose true inverted);
      Eval.with_record_lines st (fun () ->
          charge st 16_384;
          List.iter
            (fun v ->
              let map = [ (0, v) ] in
              let expected =
                eval st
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
        VBlocked
          ( union,
            spine_of [ set_value; i; j; set_value; left; right ],
            fresh_meta st )
      in
      assert_eq ~expected:blocked (choose true blocked);
      let maps = [ [ (0, false) ]; [ (0, true) ] ] in
      Unify.compare_faces st names 2 maps point system (fun map a b ->
          let generic value =
            Eval.apply st
              (Unify.substitute_faces st names 2 map value)
              (VDef (erased, []))
          in
          assert_eq ~expected:(generic point) a;
          assert_eq ~expected:(generic system) b);
      st.fuel <- 0;
      raises ~expected:"step budget"
        ~matches:(function Resource_exhausted Steps -> true | _ -> false)
        (fun () -> ignore (choose true point)));
  it "should share readback only between sibling faces with unchanged solutions"
    (fun () ->
      let run eval_mode solve =
        let st = create ~eval_mode () in
        let zero, one, _, _, _ = interval st in
        let id = function
          | VDef (id, []) -> id
          | _ -> fail "expected endpoint"
        in
        let names = { zero = id zero; one = id one; min = -1; max = -1 } in
        let meta = fresh_meta st in
        let meet =
          add_global st ~name:"meet" ~type_:set ~type_value:set_value
            (Primitive Interval_min)
        in
        let value =
          VLam
            ( explicit "o",
              {
                env = [ variable 0 ];
                body = App (App (Def meet, Var 1), Def names.one);
              } )
        in
        let maps = [ [ (0, false) ]; [ (0, true) ] ] in
        let seen = ref [] in
        Unify.compare_faces st names 1 maps value value (fun _ a b ->
            assert_eq ~expected:a b;
            if solve && !seen = [] then Unify.set_solution st meta one;
            seen := a :: !seen);
        assert_eq ~expected:[ one; zero ] !seen;
        equal_int ~expected:0 (depth st);
        remaining_steps st
      in
      List.iter
        (fun mode ->
          let invalidated = run mode true in
          equal_int ~expected:(invalidated + 2) (run mode false))
        [ Reference; Projection; Cached; Native ]);
  it "should compare systems over applied carriers at ordinary spine cost"
    (fun () ->
      let st = create () in
      let zero, one, _, join, negate = interval st in
      let id = function VDef (id, []) -> id | _ -> fail "expected endpoint" in
      let names = { zero = id zero; one = id one; min = -1; max = -1 } in
      let family =
        add_global st ~name:"F"
          ~type_:(Pi (explicit "_", set, set))
          ~type_value:(eval st [] (Pi (explicit "_", set, set)))
          Axiom
      in
      let target = VDef (family, [ EApp (variable 0) ]) in
      let extent = join (variable 1) (negate (variable 1)) in
      let spine base =
        let proof = { (explicit "o") with irrelevant = true } in
        let sides =
          VLam (explicit "i", { env = [ base ]; body = Lam (proof, Var 2) })
        in
        spine_of [ zero_level; target; extent; sides; base ]
      in
      let left = spine (variable 2) and right = spine (variable 2) in
      let cost compare =
        let before = remaining_steps st in
        compare left right;
        before - remaining_steps st
      in
      let compare a b = Unify.unify_composition st Read 3 names a b in
      let expected = cost (fun a b -> Unify.unify_spine st Read 3 a b) in
      equal_int ~expected (cost compare);
      mismatch (fun () -> compare left (spine (variable 0))));
  it "should inspect Glue lambdas once and still replay evidence on a face"
    (fun () ->
      let check eval_mode =
        let st = create ~eval_mode () in
        let zero, one, _, _, _ = interval st in
        let names =
          { interval = -1; endpoints = st.faces.endpoints; negation = -1 }
        in
        let kit = { equiv_fun = -1; fst = -1; snd = -1; proof = -1 } in
        let glue =
          add_global st ~name:"Glue" ~type_:set ~type_value:set_value
            (Primitive (Kan (Glue_type kit, names)))
        in
        let proof = { (explicit "o") with irrelevant = true } in
        let constant value = VLam (proof, { body = Var 1; env = [ value ] }) in
        let argument face side equiv =
          let args = [ zero_level; zero_level; set_value; face; side; equiv ] in
          [ EApp (VDef (glue, spine_of args)) ]
        in
        let inspect mode l r =
          let before = remaining_steps st in
          require (Unify.compare_partial_spine st mode 1 l r) "Glue comparison";
          before - remaining_steps st
        in
        let on_face value =
          argument one (constant set_value) (constant value)
        in
        let token () = on_face (VDef (Sys.opaque_identity erased, [])) in
        let left = token () and right = token () in
        let once = inspect Read left right in
        equal_int ~expected:once (inspect Solve left right);
        let meta = fresh_meta st in
        mark_irrelevant_goal st meta;
        let x = variable 0 in
        let hole = VFlex (meta, [ EApp x ]) in
        let witness value = on_face (VDef (erased, [ EApp value ])) in
        ignore (inspect Read (witness hole) (witness x));
        assert_eq ~expected:false (meta_solved st meta);
        ignore (inspect Solve (witness hole) (witness x));
        assert_eq ~expected:x (Eval.force st hole);
        (* An empty face cannot determine the body of a missing function.
           Compare that argument whole in solving mode. *)
        let missing = fresh_meta st in
        let side = VFlex (missing, []) in
        let constant_side = VLam (proof, { env = []; body = set }) in
        let empty side = argument zero side constant_side in
        ignore (inspect Solve (empty side) (empty constant_side));
        assert_eq ~expected:true (meta_solved st missing);
        assert_eq ~expected:[] (postponed st)
      in
      List.iter check [ Reference; Projection; Cached; Native ]);
  it "should compare partial elements only where their face holds" (fun () ->
      let st = create () in
      let zero, one, _, join, negate = interval st in
      let axiom name type_ =
        add_global st ~name ~type_ ~type_value:(eval st [] type_) Axiom
      in
      let interval_type = axiom "I" set in
      let is_one = axiom "IsOne" (Pi (explicit "_", Def interval_type, set)) in
      let carrier = axiom "A" set in
      let proof = { (explicit "o") with irrelevant = true } in
      (* [Partial φ A] and [Sub : (φ : I) → Partial φ A → Set]. *)
      let partial face =
        VPi
          (proof, VDef (is_one, [ EApp face ]), { env = []; body = Def carrier })
      in
      let sub =
        axiom "Sub"
          (Pi
             ( explicit "φ",
               Def interval_type,
               Pi
                 ( explicit "u",
                   Pi (proof, App (Def is_one, Var 0), Def carrier),
                   set ) ))
      in
      (* [λ _ → f r] in a context [i, f]. *)
      let i = variable 0 and f = variable 1 in
      let constant point =
        VLam (proof, { env = [ point; f ]; body = App (Var 2, Var 1) })
      in
      let at_i = constant i and at_one = constant one in
      let at_zero = constant zero in
      (* [i : I], [f : I → A], and the variables of function eta in [A]. *)
      let variable_type = function
        | 0 -> VDef (interval_type, [])
        | 1 ->
            VPi
              ( explicit "_",
                VDef (interval_type, []),
                { env = []; body = Def carrier } )
        | _ -> VDef (carrier, [])
      in
      let equal face left right =
        Unify.equate_argument st ~variable_type 2 (partial face) left right
      in
      let sub_of face element = VDef (sub, [ EApp element; EApp face ]) in
      (* Before [IsOne] is bound, partial elements are ordinary functions. *)
      mismatch (fun () -> equal i at_i at_one);
      mismatch (fun () ->
          Unify.equate_types st ~variable_type 2 (sub_of i at_i)
            (sub_of i at_one));
      st.faces <-
        {
          is_one;
          path = -1;
          path_elim = -1;
          union = -1;
          transport = -1;
          hcomp = -1;
          endpoints =
            {
              zero = (match zero with VDef (id, _) -> id | _ -> -1);
              one = (match one with VDef (id, _) -> id | _ -> -1);
              min = -1;
              max = -1;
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
      let hole = VFlex (fresh_meta st, []) in
      mismatch (fun () -> equal hole at_i at_one);
      (* An irrelevant domain other than [IsOne φ] is an ordinary function. *)
      mismatch (fun () ->
          Unify.equate_argument st ~variable_type 2
            (VPi (proof, VDef (carrier, []), { env = []; body = Def carrier }))
            at_i at_one));
  it "should place the interval universe below the strict universes only"
    (fun () ->
      let st = create () in
      let leq left right = Unify.sort_leq st 0 left right in
      assert_eq ~expected:false (leq VInterval_universe (VUniverse zero_level));
      assert_eq ~expected:true (leq VInterval_universe (VStrict zero_level));
      assert_eq ~expected:true (leq (VUniverse zero_level) (VStrict zero_level));
      assert_eq ~expected:false
        (leq (VStrict zero_level) (VUniverse zero_level));
      assert_eq ~expected:false (leq (VStrict_omega 0) (VOmega 0));
      assert_eq ~expected:true (leq (VOmega 0) (VStrict_omega 0)));
  it "should give functions out of the interval the sort of their codomain"
    (fun () ->
      let st = create () in
      let pi domain codomain = Unify.pi_sort st 0 domain codomain in
      assert_eq ~expected:(VUniverse zero_level)
        (pi VInterval_universe (VUniverse zero_level));
      assert_eq ~expected:(VStrict zero_level)
        (pi VInterval_universe VInterval_universe);
      assert_eq ~expected:(VStrict zero_level)
        (pi (VUniverse zero_level) VInterval_universe);
      assert_eq ~expected:(VStrict_omega 0)
        (pi VInterval_universe (VUniverse (variable 0)));
      assert_eq ~expected:(VProposition zero_level)
        (pi VInterval_universe (VProposition zero_level));
      assert_eq ~expected:(VStrict zero_level)
        (pi VInterval_universe (VStrict zero_level));
      (* An omega on either side makes the function type a strict omega. *)
      assert_eq ~expected:(VStrict_omega 1) (pi VInterval_universe (VOmega 1));
      assert_eq ~expected:(VStrict_omega 2) (pi (VOmega 2) VInterval_universe));
  it "should follow funSort for sizes, strict sorts, and omegas" (fun () ->
      let st = create () in
      let pi domain codomain = Unify.pi_sort st 0 domain codomain in
      let one = Eval.level_successor st zero_level in
      let level_of = function
        | VUniverse level | VProposition level | VStrict level -> level
        | _ -> fail "expected a sort with a level"
      in
      assert_eq ~expected:(VOmega 2) (pi VSize_universe (VOmega 2));
      assert_eq ~expected:(VOmega 1) (pi (VOmega 1) VSize_universe);
      assert_eq ~expected:(VStrict_omega 0)
        (pi (VStrict_omega 0) (VUniverse zero_level));
      assert_eq ~expected:(VStrict_omega 1)
        (pi (VUniverse zero_level) (VStrict_omega 1));
      (match pi (VStrict zero_level) (VUniverse one) with
      | VStrict level -> require (Unify.convertible st 0 level one) "SSet₁"
      | _ -> fail "a function from a strict sort left the strict sorts");
      let successor sort = Unify.successor_sort st sort in
      (match successor (VStrict zero_level) with
      | VStrict level -> require (Unify.convertible st 0 level one) "SSet₁"
      | _ -> fail "the sort of SSet is SSet₁");
      assert_eq ~expected:(VStrict_omega 4) (successor (VStrict_omega 3));
      assert_eq ~expected:true
        (Unify.convertible st 0 one (level_of (successor VInterval_universe)));
      (match successor VInterval_universe with
      | VStrict _ -> ()
      | _ -> fail "the sort of IUniv is SSet₁");
      (match successor VLevel_universe with
      | VUniverse level -> require (Unify.convertible st 0 level one) "Set₁"
      | _ -> fail "the sort of LevelUniv is Set₁");
      assert_eq ~expected:(VOmega 0) (successor VSize_universe));
  it "should relate the remaining sorts only to themselves and strict omegas"
    (fun () ->
      let st = create () in
      let leq left right = Unify.sort_leq st 0 left right in
      assert_eq ~expected:true (leq (VUniverse zero_level) (VStrict_omega 0));
      assert_eq ~expected:true (leq VLevel_universe VLevel_universe);
      assert_eq ~expected:true (leq VSize_universe VSize_universe);
      assert_eq ~expected:false (leq VSize_universe (VUniverse zero_level));
      assert_eq ~expected:false (leq VLevel_universe (VUniverse zero_level)))
