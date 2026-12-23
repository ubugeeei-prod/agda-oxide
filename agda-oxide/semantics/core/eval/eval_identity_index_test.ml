module IdentityIndex = Eval.IdentityIndex

let assert_eq, fail = Test.(assert_eq, fail)

let cells, set, add, datatype, complete, install, function_ =
  Eval_fixture_test.(cells, set, add, datatype, complete, install, function_)

let pi name domain body = Term.Pi (Term.explicit name, domain, body)

let applied head arguments =
  List.fold_left (fun fn x -> Term.App (fn, x)) (Term.Def head) arguments

(* Id : (ℓ : Level) (A : Set ℓ) (x y : A) → Set ℓ with refl, and its
   symmetry by cases. *)
let identity_fixture st =
  let telescope body =
    pi "ℓ" (Term.Def Term.level_type)
      (pi "A" (Term.Sort (Term.Universe (Term.Var 0)))
         (pi "x" (Term.Var 0) body))
  in
  let data =
    add st "Id"
      (telescope (pi "y" (Term.Var 1) (Term.Sort (Term.Universe (Term.Var 3)))))
      (datatype ~parameters:3 ())
  in
  let refl =
    add st "refl"
      (telescope
         (applied data [ Term.Var 2; Term.Var 1; Term.Var 0; Term.Var 0 ]))
      (Term.Constructor
         {
           datatype = data;
           ordinal = 0;
           parameters = 3;
           fields = 0;
           index_fields = None;
         })
  in
  complete st data [| refl |] [||];
  let proof = applied data [ Term.Var 3; Term.Var 2; Term.Var 1; Term.Var 0 ] in
  let reversed =
    applied data [ Term.Var 4; Term.Var 3; Term.Var 1; Term.Var 2 ]
  in
  let sym =
    add st "sym"
      (telescope (pi "y" (Term.Var 1) (pi "p" proof reversed)))
      (function_ ())
  in
  let rec bind n tree = if n = 0 then tree else bind (n - 1) (Term.Bind tree) in
  let branches = [: Some (0, Term.Body (Term.Con refl)) :] in
  install st sym
    (bind 5 (Term.Split { slot = 4; data; branches; index_refinements = None }));
  (data, refl, sym)

let register it =
  it "should recognize a function that splits on an identity proof" (fun () ->
      let st = Term.create () in
      let data, refl, sym = identity_fixture st in
      (match IdentityIndex.identity_split Eval.engine st data sym with
      | Some { slot; start; carrier = `Term carrier; branch; _ } ->
          assert_eq ~expected:4 slot;
          assert_eq ~expected:2 start;
          assert_eq ~expected:1 carrier;
          assert_eq ~expected:(Term.Body (Term.Con refl)) branch
      | _ -> fail "expected a split on the proof");
      (Term.global st sym).sealed <- true;
      assert_eq ~expected:true
        (IdentityIndex.identity_split Eval.engine st data sym = None));
  it "should read a loop through transported reflexivity and symmetry"
    (fun () ->
      let st = Term.create () in
      let names, transport = Eval_fixture_test.transport_fixture st in
      st.faces <- { st.faces with transport; endpoints = names.endpoints };
      let data, refl, sym = identity_fixture st in
      let element = add st "E" set (datatype ()) in
      complete st element [||] [||];
      let point name =
        Term.VDef (add st name (Term.Def element) Term.Axiom, [])
      in
      let x = point "x" and other = point "other" in
      let carrier = Term.VDef (element, []) in
      let spine values = List.map (fun v -> Term.EApp v) (cells values) in
      let level = Term.zero_level in
      let line =
        let body =
          applied data [ Term.Var 3; Term.Var 2; Term.Var 1; Term.Var 1 ]
        in
        Term.VLam
          (Term.explicit "i", { env = cells [ x; carrier; level ]; body })
      in
      let zero = Term.VDef (names.endpoints.zero, []) in
      let proof =
        Term.VDef (transport, spine [ Term.VCon (refl, []); zero; line; level ])
      in
      let reversed =
        Term.VBlocked (sym, spine [ proof; x; x; carrier; level ], Term.rigid)
      in
      let depth endpoint proof =
        match
          IdentityIndex.identity_index Eval.engine st names data refl endpoint
            proof
        with
        | Some index ->
            assert_eq ~expected:carrier index.carrier;
            Some index.depth
        | None -> None
      in
      assert_eq ~expected:(Some 0) (depth x proof);
      assert_eq ~expected:(Some 0) (depth x reversed);
      assert_eq ~expected:None (depth other proof);
      assert_eq ~expected:None (depth x (Term.VCon (refl, []))))
