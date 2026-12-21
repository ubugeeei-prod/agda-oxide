let register ~three ~set it =
  it "should split surviving fields only for a new typed argument" (fun () ->
      let core = Term.create () in
      let ctx : Context.t = three core in
      let add name definition =
        Term.add_global core ~name
          ~type_:(Term.Sort (Term.Universe (Term.Def Term.level_zero)))
          ~type_value:set definition
      in
      let first = add "first" Term.Axiom in
      let second = add "second" Term.Axiom in
      let data =
        add "Pair"
          (Term.Datatype
             {
               Term.parameters = 0;
               indices = 0;
               constructors = [||];
               record = true;
               eta = true;
               projections = [| first; second |];
               transport_parameters = [||];
               irrelevant = [| false; false |];
               positive = [||];
               defined = true;
             })
      in
      let pair =
        add "pair"
          (Term.Constructor
             {
               Term.datatype = data;
               ordinal = 0;
               parameters = 0;
               fields = 2;
               index_fields = None;
             })
      in
      (Term.datatype_info core data).constructors <- [| pair |];
      let pack x y =
        Term.VCon (pair, [ { Term.operand_raw = y }; { Term.operand_raw = x } ])
      in
      let shared ?(src = 0) ?(slot = 2) ?(p = first) ?(q = second)
          ?(bound = true) ?(expose = true) retain =
        let head x k = Term.VRigid (x, [ Term.EProj (0, k) ]) in
        let original =
          if expose then pack (head 0 first) (Term.VDef (second, []))
          else Term.VRigid (0, [])
        in
        let refined =
          pack (head src p) (Term.VRigid (slot, [ Term.EProj (1, q) ]))
        in
        let env =
          List.map
            (fun operand_raw -> { Term.operand_raw })
            [ refined; Term.VRigid (1, []); original ]
        in
        let ctx = { ctx with env; bound = [ true; true; bound ] } in
        let id = Term.meta_count core in
        let start = Term.Meta id in
        let x =
          if expose then Term.Proj (Term.Var 2, 0, first) else Term.Var 2
        in
        let fn =
          Term.App ((if bound then Term.App (start, x) else start), Term.Var 1)
        in
        let arg =
          if retain then Term.Proj (Term.Var 0, 1, second) else Term.Var 0
        in
        Test.assert_eq
          ~expected:(Term.App (fn, arg))
          (Context.fresh_typed_meta core ctx);
        let original = if bound then Term.App (start, Term.Var 2) else start in
        Test.assert_eq
          ~expected:(Term.App (Term.App (original, Term.Var 1), Term.Var 0))
          (Context.meta_term ctx id)
      in
      shared true;
      shared ~src:1 false;
      shared ~src:2 false;
      shared ~slot:1 false;
      shared ~p:second false;
      shared ~q:first false;
      shared ~bound:false false;
      let copied_heads ?(receiver = 0) ?(masked = false) ?(alias = false)
          ?(last = 2) ?(depth = 5) ?(shift = 0) ?(repeat = false)
          ?(elide = false) split =
        let path count = List.init count (fun _ -> Term.EProj (1, second)) in
        let rec fields index =
          if index = depth then Term.VRigid (last, path (depth + shift))
          else
            let source = if index = 2 then receiver else 0 in
            let p = if repeat && index = 2 then 1 else index in
            let value = Term.VRigid (source, Term.EProj (0, first) :: path p) in
            if elide && index = 3 then fields (index + 1)
            else pack value (fields (index + 1))
        in
        let env =
          List.map
            (fun operand_raw -> { Term.operand_raw })
            [
              fields 0;
              Term.VRigid (1, []);
              Term.VRigid ((if alias then 1 else 0), []);
            ]
        in
        let ctx = { ctx with env; bound = [ true; true; not masked ] } in
        let expected id split =
          let left = Term.Meta id in
          let fn = if masked then left else Term.App (left, Term.Var 2) in
          let rec suffix i t =
            if i = 0 then t else suffix (i - 1) (Term.Proj (t, 1, second))
          in
          Term.App
            ( Term.App (fn, Term.Var 1),
              suffix (if split then depth else 0) (Term.Var 0) )
        in
        let id = Term.meta_count core in
        Test.assert_eq ~expected:(expected id split)
          (Context.fresh_typed_meta core ctx);
        Test.assert_eq ~expected:(expected id false) (Context.meta_term ctx id);
        Test.assert_eq
          ~expected:(expected (id + 1) false)
          (Context.fresh_meta core ctx)
      in
      copied_heads true;
      copied_heads ~depth:3 true;
      copied_heads ~depth:8 true;
      copied_heads ~depth:9 false;
      copied_heads ~masked:true false;
      copied_heads ~alias:true false;
      copied_heads ~last:1 false;
      copied_heads ~receiver:1 false;
      copied_heads ~shift:1 false;
      copied_heads ~shift:(-1) false;
      copied_heads ~repeat:true false;
      copied_heads ~elide:true false;
      shared ~expose:false false;
      let fn =
        Term.VLam (Term.explicit "x", { Term.env = []; body = Term.Var 0 })
      in
      let value =
        pack
          (Term.VRigid (2, [ Term.EProj (0, first) ]))
          (pack fn
             (Term.VRigid (2, [ Term.EProj (1, second); Term.EProj (1, second) ])))
      in
      let ctx =
        { ctx with env = { Term.operand_raw = value } :: List.tl ctx.env }
      in
      let applied id =
        Term.App (Term.App (Term.Meta id, Term.Var 2), Term.Var 1)
      in
      let projected id =
        Term.App (applied id, Term.Proj (Term.Var 0, 0, first))
      in
      let id = Term.meta_count core in
      let suffix = Term.Proj (Term.Proj (Term.Var 0, 1, second), 1, second) in
      Test.assert_eq
        ~expected:(Term.App (projected id, suffix))
        (Context.fresh_typed_meta core ctx);
      Test.assert_eq
        ~expected:(projected (id + 1))
        (Context.fresh_meta core ctx);
      Test.assert_eq
        ~expected:(Term.App (applied (id + 1), Term.Var 0))
        (Context.meta_term ctx (id + 1));
      let next =
        Term.VRigid (2, [ Term.EProj (0, first); Term.EProj (1, second) ])
      in
      let indices =
        pack (Term.VRigid (2, [ Term.EProj (0, first) ])) (pack next value)
      in
      let ctx =
        { ctx with env = { Term.operand_raw = indices } :: List.tl ctx.env }
      in
      let key = Term.Proj (Term.Proj (Term.Var 0, 1, second), 0, first) in
      Test.assert_eq
        ~expected:(Term.App (projected (id + 2), key))
        (Context.fresh_typed_meta core ctx);
      Test.assert_eq
        ~expected:(projected (id + 3))
        (Context.fresh_meta core ctx);
      let after_projection ?(owner = 2) ?(source = 1) ?(hidden = false)
          ?(projection = second) ?(depth = 3) retain =
        let tail = List.init depth (fun _ -> Term.EProj (1, projection)) in
        let copy = Term.VRigid (source, [ Term.EProj (0, first) ]) in
        let value =
          pack
            (Term.VRigid (2, [ Term.EProj (0, first) ]))
            (pack next (pack copy (Term.VRigid (owner, tail))))
        in
        let ctx =
          {
            ctx with
            env = { Term.operand_raw = value } :: List.tl ctx.env;
            bound = [ true; not hidden; true ];
          }
        in
        let id = Term.meta_count core in
        let fn =
          if hidden then Term.App (Term.Meta id, Term.Var 2) else applied id
        in
        let heads =
          Term.App (Term.App (fn, Term.Proj (Term.Var 0, 0, first)), key)
        in
        let expected =
          if retain then Term.App (heads, Term.Proj (suffix, 1, second))
          else heads
        in
        Test.assert_eq ~expected (Context.fresh_typed_meta core ctx);
        Test.assert_eq
          ~expected:(Term.App (fn, Term.Var 0))
          (Context.meta_term ctx id)
      in
      after_projection true;
      after_projection ~source:2 false;
      after_projection ~owner:1 false;
      after_projection ~hidden:true false;
      after_projection ~projection:first false;
      after_projection ~depth:2 false;
      after_projection ~depth:4 false;
      let check_suffix ?(owner = 2) ?(source = 1) ?(hidden = false)
          ?(projection = first) retain =
        let middle =
          Term.VRigid
            (source, [ Term.EProj (1, second); Term.EProj (0, projection) ])
        in
        let head =
          Term.VRigid (owner, [ Term.EProj (0, first); Term.EProj (0, first) ])
        in
        let tail = Term.VRigid (1, [ Term.EProj (1, second) ]) in
        let ctx =
          {
            ctx with
            env =
              { Term.operand_raw = pack (pack head middle) tail }
              :: List.tl ctx.env;
            bound = [ true; not hidden; true ];
          }
        in
        let id = Term.meta_count core in
        let fn =
          if hidden then Term.App (Term.Meta id, Term.Var 2) else applied id
        in
        let arg =
          if retain then Term.Proj (Term.Proj (Term.Var 0, 0, first), 0, first)
          else Term.Var 0
        in
        Test.assert_eq
          ~expected:(Term.App (fn, arg))
          (Context.fresh_typed_meta core ctx);
        Test.assert_eq
          ~expected:(Term.App (applied (id + 1), Term.Var 0))
          (Context.fresh_meta core { ctx with bound = [ true; true; true ] })
      in
      check_suffix true;
      check_suffix ~owner:1 false;
      check_suffix ~source:0 false;
      check_suffix ~hidden:true false;
      check_suffix ~projection:second false;
      let copied ?(source = 1) ?(owner = 2) ?(hidden = false)
          ?(projection = second) ?(depth = 2) retain =
        let fields = List.init depth (fun _ -> Term.EProj (1, projection)) in
        let value =
          pack
            (Term.VRigid (2, [ Term.EProj (0, first) ]))
            (pack (Term.VRigid (source, [])) (Term.VRigid (owner, fields)))
        in
        let ctx =
          {
            ctx with
            env = { Term.operand_raw = value } :: List.tl ctx.env;
            bound = [ true; not hidden; true ];
          }
        in
        let head id =
          if hidden then
            Term.App
              ( Term.App (Term.Meta id, Term.Var 2),
                Term.Proj (Term.Var 0, 0, first) )
          else projected id
        in
        let id = Term.meta_count core in
        Test.assert_eq ~expected:(head id) (Context.fresh_meta core ctx);
        let fn = head (id + 1) in
        Test.assert_eq
          ~expected:(if retain then Term.App (fn, suffix) else fn)
          (Context.fresh_typed_meta core ctx)
      in
      copied true;
      copied ~hidden:true false;
      copied ~source:2 false;
      copied ~owner:1 false;
      copied ~projection:first false;
      copied ~depth:1 false;
      copied ~depth:3 false;
      let indexed ?(owner = 2) ?(slot = 2) ?(source = 1) ?(hidden = false)
          ?(projection = second) ?(heads = 1) ?(witnesses = 1) depth retain =
        let fixed x = pack (Term.VRigid (0, [])) (Term.VRigid (x, [])) in
        let path n p = List.init n (fun _ -> Term.EProj (1, p)) in
        let rec fields n =
          if n = depth + witnesses then Term.VRigid (owner, path n projection)
          else if n >= depth then pack (fixed source) (fields (n + 1))
          else if n < heads then pack (fixed 0) (fields (n + 1))
          else
            pack
              (Term.VRigid (slot, Term.EProj (0, first) :: path n second))
              (fields (n + 1))
        in
        let value = pack (fixed 0) (fields 1) in
        let ctx =
          {
            ctx with
            env = { Term.operand_raw = value } :: List.tl ctx.env;
            bound = [ true; not hidden; true ];
          }
        in
        let id = Term.meta_count core in
        let head i =
          if hidden then Term.App (Term.Meta i, Term.Var 2) else applied i
        in
        let whole i = Term.App (head i, Term.Var 0) in
        let rec projected n fn x =
          let tail = Term.Proj (x, 1, second) in
          if n = depth + witnesses then Term.App (fn, x)
          else if n < heads || n >= depth then projected (n + 1) fn tail
          else projected (n + 1) (Term.App (fn, Term.Proj (x, 0, first))) tail
        in
        Test.assert_eq ~expected:(whole id) (Context.meta_term ctx id);
        Test.assert_eq ~expected:(whole id) (Context.fresh_meta core ctx);
        let expected =
          if retain then
            projected 1 (head (id + 1)) (Term.Proj (Term.Var 0, 1, second))
          else whole (id + 1)
        in
        Test.assert_eq ~expected (Context.fresh_typed_meta core ctx)
      in
      indexed 2 true;
      indexed 7 true;
      indexed ~heads:2 ~witnesses:2 5 true;
      indexed ~heads:2 ~witnesses:2 6 true;
      indexed ~heads:2 ~witnesses:2 7 false;
      indexed ~heads:2 ~witnesses:1 5 false;
      indexed ~heads:1 ~witnesses:2 5 false;
      indexed ~heads:2 ~witnesses:2 ~owner:1 5 false;
      indexed ~heads:2 ~witnesses:2 ~source:2 5 false;
      indexed 8 false;
      indexed ~owner:1 2 false;
      indexed ~slot:1 3 false;
      indexed ~source:2 2 false;
      indexed ~hidden:true 3 false;
      indexed ~projection:first 4 false;
      let flags = Term.datatype_info core data in
      flags.eta <- false;
      indexed 3 false;
      flags.eta <- true;
      flags.irrelevant.(0) <- true;
      indexed 3 false;
      flags.irrelevant.(0) <- false;
      let check ?(owner = 2) ?(source = 1) ?(projection = second)
          ?(hidden = false) ?copied depth retained =
        let fields = List.init depth (fun _ -> Term.EProj (1, projection)) in
        let rec build count =
          if count = 1 then Term.VRigid (owner, fields)
          else
            let fixed =
              match copied with
              | None -> pack (Term.VRigid (0, [])) (Term.VRigid (1, []))
              | Some slot -> Term.VRigid (slot, [])
            in
            pack fixed (build (count - 1))
        in
        let pair = pack (Term.VRigid (source, [])) (build depth) in
        let ctx =
          {
            ctx with
            env = { Term.operand_raw = pair } :: List.tl ctx.env;
            bound = [ true; not hidden; true ];
          }
        in
        let head id =
          if hidden then Term.App (Term.Meta id, Term.Var 2) else applied id
        in
        let whole id = Term.App (head id, Term.Var 0) in
        let id = Term.meta_count core in
        Test.assert_eq ~expected:(whole id) (Context.fresh_meta core ctx);
        Test.assert_eq ~expected:(whole id) (Context.meta_term ctx id);
        let rec path = function
          | 0 -> Term.Var 0
          | n -> Term.Proj (path (n - 1), 1, second)
        in
        let expected =
          if retained then Term.App (head (id + 1), path depth)
          else whole (id + 1)
        in
        Test.assert_eq ~expected (Context.fresh_typed_meta core ctx);
        if Option.is_some copied && retained then
          let inner =
            Context.bind core ctx "m"
              { (Term.explicit "m") with visibility = Term.Implicit }
              set
          in
          let expected = Context.meta_term inner (Term.meta_count core) in
          Test.assert_eq ~expected (Context.fresh_typed_meta core inner)
      in
      check 1 true;
      check 2 true;
      check 3 true;
      check 4 true;
      check 5 false;
      check ~copied:0 2 true;
      check ~copied:1 ~source:0 2 true;
      check ~copied:1 ~source:0 ~hidden:true 2 false;
      check ~copied:2 2 false;
      check ~copied:0 ~owner:1 2 false;
      check ~copied:0 ~projection:first 2 false;
      check ~copied:0 3 false;
      check ~owner:1 4 false;
      check ~projection:first 4 false;
      check ~hidden:true 1 false;
      check ~owner:1 1 false;
      check ~source:2 1 false;
      check ~projection:first 3 false;
      let unit =
        add "Unit"
          (Term.Datatype
             {
               (Term.datatype_info core data) with
               record = false;
               eta = false;
               projections = [||];
               irrelevant = [||];
               constructors = [||];
             })
      in
      let literal =
        add "tt"
          (Term.Constructor
             {
               Term.datatype = unit;
               ordinal = 0;
               parameters = 0;
               fields = 0;
               index_fields = None;
             })
      in
      (Term.datatype_info core unit).constructors <- [| literal |];
      let proof_split ?(first_slot = 4) ?(next_slot = 5) ?(last_slot = 6)
          ?(fixed = literal) ?(second_fixed = literal) ?(extra = false)
          ?(alias = false) ?(padding = 0) split =
        let ctx : Context.t = three core in
        let rigid i = Term.VRigid (i, []) in
        let tail =
          Term.VRigid (2, [ Term.EProj (1, second); Term.EProj (1, second) ])
        in
        let value = pack (rigid 0) (pack (rigid 1) tail) in
        let ctx =
          { ctx with env = { Term.operand_raw = value } :: List.tl ctx.env }
        in
        let rest =
          pack
            (Term.VCon (fixed, []))
            (pack (Term.VCon (second_fixed, [])) (rigid last_slot))
        in
        let proof = pack (rigid first_slot) (pack (rigid next_slot) rest) in
        let ctx = Context.define core ctx "" (Term.explicit "") set proof in
        let ctx =
          List.fold_left
            (fun ctx name ->
              Context.bind core ctx name (Term.explicit name) set)
            ctx [ "p"; "q"; "r" ]
        in
        let ctx =
          if alias then
            { ctx with env = { Term.operand_raw = rigid 4 } :: List.tl ctx.env }
          else ctx
        in
        let ctx =
          if extra then
            Context.bind core ctx "j"
              { (Term.explicit "j") with visibility = Term.Implicit }
              set
          else ctx
        in
        let rec pad count ctx =
          if count = 0 then ctx
          else
            pad (count - 1)
              (Context.define core ctx "" (Term.explicit "") set (rigid 6))
        in
        let ctx = pad padding ctx in
        let id = Term.meta_count core in
        let rec expected = function
          | Term.App (fn, Term.Var x) when split && x = ctx.level - 3 ->
              Term.App
                (fn, Term.Proj (Term.Proj (Term.Var x, 1, second), 1, second))
          | Term.App (fn, arg) -> Term.App (expected fn, arg)
          | term -> term
        in
        let ordinary = Context.meta_term ctx id in
        Test.assert_eq ~expected:ordinary (Context.fresh_meta core ctx);
        let original = Context.meta_term ctx (id + 1) in
        Test.assert_eq ~expected:(expected original)
          (Context.fresh_typed_meta core ctx);
        Test.assert_eq ~expected:original (Context.meta_term ctx (id + 1))
      in
      proof_split true;
      proof_split ~padding:20 true;
      proof_split ~padding:21 false;
      proof_split ~first_slot:1 false;
      proof_split ~last_slot:4 false;
      proof_split ~last_slot:7 false;
      proof_split ~first_slot:5 ~next_slot:4 false;
      proof_split ~fixed:pair ~second_fixed:pair false;
      proof_split ~fixed:first ~second_fixed:first false;
      proof_split ~fixed:pair false;
      proof_split ~extra:true false;
      proof_split ~alias:true false;
      let constant ?(owner = 2) ?(projection = second)
          ?(body = Term.Con literal) ?(binder = Term.explicit "x") split =
        let lambda = Term.VLam (binder, { Term.env = ctx.env; body }) in
        let value =
          pack lambda (Term.VRigid (owner, [ Term.EProj (1, projection) ]))
        in
        let ctx =
          { ctx with env = { Term.operand_raw = value } :: List.tl ctx.env }
        in
        let id = Term.meta_count core in
        let whole id = Term.App (applied id, Term.Var 0) in
        Test.assert_eq ~expected:(whole id) (Context.fresh_meta core ctx);
        let arg =
          if split then Term.Proj (Term.Var 0, 1, second) else Term.Var 0
        in
        Test.assert_eq
          ~expected:(Term.App (applied (id + 1), arg))
          (Context.fresh_typed_meta core ctx);
        Test.assert_eq
          ~expected:(whole (id + 1))
          (Context.meta_term ctx (id + 1))
      in
      constant true;
      constant ~body:(Term.Proj (Term.Var 1, 0, first)) false;
      constant ~body:(Term.Var 0) false;
      constant ~owner:1 false;
      constant ~projection:first false;
      constant ~binder:{ (Term.explicit "x") with erased = true } false;
      let info = Term.datatype_info core data in
      info.eta <- false;
      constant false;
      check 1 false;
      info.eta <- true;
      info.irrelevant.(1) <- true;
      constant false;
      check 2 false;
      info.irrelevant.(1) <- false;
      core.operand_capture <-
        Some
          {
            Term.quotation = Term.erased;
            omega_quotation = None;
            return = None;
            operands = [||];
            next_operand = 0;
          };
      constant false;
      check 3 false)
