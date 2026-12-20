let require, equal_int, equal_string = Test.(require, equal_int, equal_string)
let fail = Test.fail

let () =
  Test.describe "context" @@ fun it ->
  let set = Term.VSort (Term.VUniverse Term.zero_level) in

  let binder name = Term.explicit name in

  it "should exclude only earlier heads from a pair field dependency check"
    (fun () ->
      let first t = Term.Proj (t, 0, 8) and second t = Term.Proj (t, 1, 9) in
      let levels term =
        let found = ref [] in
        Context.iter_free_levels ~record_slot:0 ~before_tail:2 2
          (fun slot -> found := slot :: !found)
          term;
        !found
      in
      let pair = Term.Var 1 in
      Test.assert_eq ~expected:[] (levels (first pair));
      Test.assert_eq ~expected:[] (levels (first (second pair)));
      Test.assert_eq ~expected:[ 0 ] (levels (first (second (second pair))));
      Test.assert_eq ~expected:[ 0 ] (levels (second (second pair)));
      Test.assert_eq ~expected:[ 1 ] (levels (first (second (Term.Var 0))));
      Test.assert_eq ~expected:[]
        (levels (Term.Lam (binder "x", first (second (Term.Var 2))))));
  it "should retain only in-scope family calls when closing a lossy telescope"
    (fun () ->
      let core = Term.create () in
      let a = binder "A" and p = binder "p" in
      let universe = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
      let result =
        Term.add_global core ~name:"B" ~type_:universe ~type_value:set
          Term.Axiom
      in
      let domain = Term.Def result in
      let signature = Term.Pi (a, universe, universe) in
      let empty = Context.empty () in
      let family =
        Term.add_global core ~name:"F" ~type_:signature
          ~type_value:(Context.eval core empty signature)
          (Term.Function
             {
               tree = Some (Term.Bind (Term.Body domain));
               constant = None;
               builtin = None;
             })
      in
      let ctx = Context.bind core empty "A" a set in
      let call = Term.App (Term.Def family, Term.Var 0) in
      let close parent value =
        let inner = Context.bind core parent "p" p value in
        Context.close_above parent.Context.level inner domain
      in
      let pi arg = Term.Pi (p, arg, domain) in
      Test.assert_eq ~expected:(pi domain)
        (close ctx (Context.eval core ctx call));
      core.Term.call_inference <- Term.Lossy;
      let value = Context.eval core ctx call in
      Test.assert_eq ~expected:(pi call) (close ctx value);
      Test.assert_eq ~expected:(pi domain) (close empty value);
      equal_int ~expected:0 (Term.depth core));

  it "should resolve shadowed names through index creation and truncation"
    (fun () ->
      let lookup = Context.lookup in
      let core = Term.create () in
      let ctx = Context.empty () in
      let outer = Context.bind core ctx "x" (binder "x") set in
      let middle =
        List.fold_left
          (fun ctx name -> Context.bind core ctx name (binder name) set)
          outer
          (List.init 39 (fun index -> "field" ^ string_of_int index))
      in
      let inner = Context.bind core middle "x" (binder "x") set in
      equal_int ~expected:0 (lookup inner "x");
      equal_int ~expected:39 (lookup inner "field0");
      equal_int ~expected:(-1) (lookup inner "absent");
      equal_int ~expected:39 (lookup (Context.truncate inner 40) "x");
      equal_int ~expected:29 (lookup (Context.truncate inner 30) "x");
      let renamed = Context.with_names inner ("y" :: List.tl inner.names) in
      equal_int ~expected:0 (lookup renamed "y");
      equal_int ~expected:40 (lookup renamed "x");
      let hidden = Context.hide [ "x" ] inner in
      equal_int ~expected:(-1) (lookup hidden "x");
      equal_int ~expected:(-1) (lookup (Context.truncate hidden 40) "x"));

  it "should display a later variable of a shared name with a subscript"
    (fun () ->
      let core = Term.create () in
      let bind ctx name = Context.bind core ctx name (binder name) set in
      let ctx = bind (bind (bind (Context.empty ()) "A") "x") "A" in
      equal_string ~expected:"A₁ x A" (String.concat " " (Context.display ctx));
      (* A taken subscript is skipped, and lookup keeps the written names. *)
      let ctx = bind (bind ctx "A₂") "A" in
      equal_string ~expected:"A₃ A₂ A₁ x A"
        (String.concat " " (Context.display ctx));
      equal_int ~expected:0 (Context.lookup ctx "A");
      (* A slot defined as a variable shows that variable. Another
         definition keeps its own name and reserves none. *)
      let alias =
        Context.define core ctx "y" (binder "y") set (Term.VRigid (1, []))
      in
      let refined = Context.define core alias "x" (binder "x") set set in
      let fresh = bind refined "x" in
      equal_string ~expected:"x₁ x x A₃ A₂ A₁ x A"
        (String.concat " " (Context.display fresh)));

  it "should agree with the innermost-first scan below and above the index"
    (fun () ->
      (* Conformance with `indexed-local`, `bind-valid`, and
         `renamed-lookup` in context.agda: the level index and the linear
         scan both return the innermost binding, below and above the
         threshold, after `with_names`, and after binding past it. *)
      let core = Term.create () in
      let pool = [| "a"; "b"; "c"; "d"; "e" |] in
      let rec first index name = function
        | [] -> -1
        | candidate :: rest ->
            if candidate = name then index else first (index + 1) name rest
      in
      let check (ctx : Context.t) =
        Array.iter
          (fun name ->
            equal_int ~expected:(first 0 name ctx.names)
              (Context.lookup ctx name))
          (Array.append pool [| "absent" |])
      in
      let ctx = ref (Context.empty ()) in
      for level = 0 to 69 do
        let name = pool.(level * level mod Array.length pool) in
        ctx := Context.bind core !ctx name (binder name) set;
        check !ctx;
        let renamed = Context.with_names !ctx (List.rev !ctx.names) in
        check renamed;
        check (Context.bind core renamed "c" (binder "c") set)
      done);

  let state () = Term.create () in

  (* A context of three variables x, y, z of type Set. *)
  let three core =
    List.fold_left
      (fun ctx name -> Context.bind core ctx name (binder name) set)
      (Context.empty ()) [ "x"; "y"; "z" ]
  in
  it "should ensure that slots are addressed by level" (fun () ->
      let core = state () in
      let ctx = three core in
      equal_int ~expected:3 ctx.level;
      require
        (Context.slot_value core ctx 0 = Term.VRigid (0, []))
        "the outermost slot";
      require
        (Context.slot_value core ctx 2 = Term.VRigid (2, []))
        "the innermost slot";
      equal_string ~expected:"y" (Context.slot_binder ctx 1).Term.name;
      require (Context.slot_bound ctx 1) "a variable is not bound";
      equal_int ~expected:0 (Context.local 0 "z" ctx.names);
      equal_int ~expected:2 (Context.local 0 "x" ctx.names);
      equal_int ~expected:(-1) (Context.local 0 "w" ctx.names);
      require (Context.display ctx = [ "z"; "y"; "x" ]) "display order");
  it "should ensure that definitions evaluate to their value" (fun () ->
      let core = state () in
      let ctx = three core in
      let defined =
        Context.define core ctx "w" (binder "w") set
          (Context.slot_value core ctx 0)
      in
      equal_int ~expected:4 defined.level;
      require (not (Context.slot_bound defined 3)) "a definition is a variable";
      require
        (Context.quote core defined (Context.eval core defined (Term.Var 0))
        = Term.Var 3)
        "a defined slot does not evaluate to its value";
      (* A metavariable is applied to the variables only. *)
      require
        (Context.meta_term defined 7
        = Term.App
            ( Term.App (Term.App (Term.Meta 7, Term.Var 3), Term.Var 2),
              Term.Var 1 ))
        "a definition became an argument of a metavariable");
  it "should project the free field only for a fresh meta on the refined slot"
    (fun () ->
      let core = state () in
      let ctx = three core in
      let pair owner second =
        let first = Term.VRigid (owner, [ Term.EProj (0, 8) ]) in
        {
          ctx with
          env =
            {
              Term.operand_raw =
                Term.VCon
                  ( 9,
                    [
                      { Term.operand_raw = second };
                      { Term.operand_raw = first };
                    ] );
            }
            :: List.tl ctx.env;
        }
      in
      let application =
        Term.VRigid (1, [ Term.EApp { Term.operand_raw = Term.VRigid (0, []) } ])
      in
      let args last =
        Term.App
          (Term.App (Term.App (Term.Meta 7, Term.Var 2), Term.Var 1), last)
      in
      let whole = args (Term.Var 0) in
      let fresh ctx = Context.fresh_meta_term core ctx 7 in
      List.iter
        (fun fields ->
          let value = Term.VCon (10, fields) in
          require
            (fresh (pair 2 value) = args (Term.Proj (Term.Var 0, 0, 8)))
            "the constructor entered the fresh meta spine";
          require
            (Context.meta_term (pair 2 value) 7 = whole)
            "changed an existing meta";
          require (fresh (pair 0 value) = whole) "projected another slot")
        [ []; [ { Term.operand_raw = Term.VRigid (1, []) } ] ];
      require
        (fresh (pair 2 application) = args (Term.Proj (Term.Var 0, 0, 8)))
        "the computed field entered the fresh meta spine";
      require
        (Context.meta_term (pair 2 application) 7 = whole)
        "an existing meta changed its argument";
      require
        (fresh (pair 0 application) = whole)
        "the first field came from a different slot";
      require
        (fresh (pair 2 (Term.VRigid (1, []))) = whole)
        "a bare variable was treated as an application");
  it "should keep the second field when the first is an application" (fun () ->
      let core = state () in
      let ctx = three core in
      let pair_with owner first =
        let second = Term.VRigid (owner, [ Term.EProj (1, 9) ]) in
        {
          ctx with
          env =
            {
              Term.operand_raw =
                Term.VCon
                  ( 8,
                    [
                      { Term.operand_raw = second };
                      { Term.operand_raw = first };
                    ] );
            }
            :: List.tl ctx.env;
        }
      in
      let args last =
        Term.App
          (Term.App (Term.App (Term.Meta 7, Term.Var 2), Term.Var 1), last)
      in
      let whole = args (Term.Var 0) in
      let pair owner fields = pair_with owner (Term.VCon (10, fields)) in
      let fields =
        [
          { Term.operand_raw = Term.VRigid (1, []) };
          { Term.operand_raw = Term.VRigid (0, []) };
        ]
      in
      let fresh ctx = Context.fresh_meta_term core ctx 7 in
      require
        (fresh (pair 2 fields) = args (Term.Proj (Term.Var 0, 1, 9)))
        "lost the remaining free projection";
      require
        (Context.meta_term (pair 2 fields) 7 = whole)
        "changed the argument of an existing meta";
      require (fresh (pair 0 fields) = whole) "projected a different slot";
      require (fresh (pair 2 []) = whole) "changed a nullary constructor";
      let application =
        Term.VRigid (1, [ Term.EApp { Term.operand_raw = Term.VRigid (0, []) } ])
      in
      require
        (fresh (pair_with 2 application) = args (Term.Proj (Term.Var 0, 1, 9)))
        "the local call entered the fresh meta spine";
      require
        (Context.meta_term (pair_with 2 application) 7 = whole)
        "changed a pre-existing meta after the split";
      require
        (fresh (pair_with 0 application) = whole)
        "the witness came from another slot";
      require
        (fresh (pair_with 2 (Term.VRigid (1, []))) = whole)
        "a variable was treated as a call");
  it "should split surviving fields only for a new typed argument" (fun () ->
      let core = state () in
      let ctx = three core in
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
      let fn = Term.VLam (binder "x", { Term.env = []; body = Term.Var 0 }) in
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
      let check ?(owner = 2) ?(source = 1) ?(projection = second)
          ?(hidden = false) depth retained =
        let fields = List.init depth (fun _ -> Term.EProj (1, projection)) in
        let rec build count =
          if count = 1 then Term.VRigid (owner, fields)
          else
            let fixed = pack (Term.VRigid (0, [])) (Term.VRigid (1, [])) in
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
        Test.assert_eq ~expected (Context.fresh_typed_meta core ctx)
      in
      check 1 true;
      check 2 true;
      check 3 true;
      check 4 true;
      check 5 false;
      check ~hidden:true 1 false;
      check ~owner:1 1 false;
      check ~source:2 1 false;
      check ~projection:first 3 false;
      let info = Term.datatype_info core data in
      info.eta <- false;
      check 1 false;
      info.eta <- true;
      info.irrelevant.(1) <- true;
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
      check 3 false);
  it "should ensure that refinement replaces a variable everywhere" (fun () ->
      let core = state () in
      let ctx = three core in
      (* w is defined as y, then y is refined to x. *)
      let ctx =
        Context.define core ctx "w" (binder "w") set
          (Context.slot_value core ctx 1)
      in
      let refined =
        Context.refine core ctx ~flexible:0 1 (Context.slot_value core ctx 0)
      in
      equal_int ~expected:ctx.level refined.level;
      require
        (not (Context.slot_bound refined 1))
        "the refined slot is still a variable";
      require
        (Context.slot_value core refined 1 = Term.VRigid (0, []))
        "the slot's own value";
      require
        (Context.slot_value core refined 3 = Term.VRigid (0, []))
        "a dependent definition";
      require
        (Context.slot_value core refined 2 = Term.VRigid (2, []))
        "an unrelated slot";
      require
        (Context.refresh core refined (Term.VRigid (1, []))
        = Term.VRigid (0, []))
        "a stale value was not refreshed";
      require
        (Context.mentions core ctx 1 (Context.slot_value core ctx 3))
        "an occurrence";
      require
        (not
           (Context.mentions core refined 1 (Context.slot_value core refined 3)))
        "a refined variable still occurs");
  it "should ensure that slots below the flexible ones are not touched"
    (fun () ->
      let core = state () in
      let ctx = three core in
      let outer = Context.slot_value core ctx 0 in
      let refined =
        Context.refine core ctx ~flexible:2 2 (Context.slot_value core ctx 0)
      in
      require
        (Context.slot_value core refined 0 == outer)
        "an outer slot was rebuilt");
  it "should ensure that hiding and truncation keep levels" (fun () ->
      let core = state () in
      let ctx = three core in
      let hidden = Context.hide [ "y" ] ctx in
      equal_int ~expected:(-1) (Context.local 0 "y" hidden.names);
      equal_int ~expected:2 (Context.local 0 "x" hidden.names);
      require (Context.hide [] ctx == ctx) "hiding nothing copied the context";
      let prefix = Context.truncate ctx 1 in
      equal_int ~expected:1 prefix.level;
      require (prefix.names = [ "x" ]) "the wrong slots were kept";
      require ((Context.truncate ctx 3).names = ctx.names) "a full truncation");
  it "should ensure that closing abstracts every slot, outermost first"
    (fun () ->
      let core = state () in
      let ctx = three core in
      let universe = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
      (match Context.close ctx (Term.Var 0) with
      | Term.Pi (x, _, Term.Pi (y, _, Term.Pi (z, _, Term.Var 0))) ->
          require
            ((x.Term.name, y.Term.name, z.Term.name) = ("x", "y", "z"))
            "binder order";
          require (x.visibility = Term.Explicit) "visibility changed"
      | _ -> fail "the context was not abstracted");
      (match Context.close_hidden ctx universe with
      | Term.Pi (x, _, Term.Pi (_, _, Term.Pi (_, _, _))) ->
          require
            (x.Term.visibility = Term.Implicit)
            "a hidden closing left a visible binder"
      | _ -> fail "the context was not abstracted");
      require
        (Context.close (Context.empty ()) universe = universe)
        "an empty context";
      require (Context.take 2 [ 1; 2; 3 ] = [ 1; 2 ]) "take";
      require (Context.drop 2 [ 1; 2; 3 ] = [ 3 ]) "drop";
      require
        (Context.take 5 [ 1 ] = [ 1 ] && Context.drop 5 [ 1 ] = [])
        "overlong")
