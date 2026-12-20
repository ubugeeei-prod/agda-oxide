let equal_int, raises, fail, assert_eq =
  Test.(equal_int, raises, fail, assert_eq)

let set, add, naturals, normal, booleans =
  Eval_fixture_test.(set, add, naturals, normal, booleans)

let builtin_function st ~operand ~result ~arity builtin body =
  let rec signature = function
    | 0 -> result
    | arity -> Term.Pi (Term.explicit "_", operand, signature (arity - 1))
  in
  let rec tree = function 0 -> body | arity -> Term.Bind (tree (arity - 1)) in
  let id =
    add st "builtin" (signature arity)
      (Term.Function
         {
           Term.tree = Some (tree arity);
           Term.constant = None;
           Term.builtin = Some builtin;
         })
  in
  fun arguments ->
    List.fold_left
      (fun fn n -> Term.App (fn, Term.Lit (Term.Nat n)))
      (Term.Def id) arguments

let register it =
  it "should convert words exactly and keep the low 64 bits of a Nat" (fun () ->
      let st = Term.create () in
      let from_nat =
        add st "fromNat" set
          (Term.Primitive (Term.Word_operation Term.Word_from_nat))
      in
      let to_nat =
        add st "toNat" set
          (Term.Primitive (Term.Word_operation Term.Word_to_nat))
      in
      List.iter
        (fun (number, high, low) ->
          let word = Term.Lit (Term.Word { high; low }) in
          assert_eq ~expected:word
            (normal st
               (Term.App (Term.Def from_nat, Term.Lit (Term.Nat number))));
          assert_eq ~expected:(Term.Lit (Term.Nat number))
            (normal st (Term.App (Term.Def to_nat, word))))
        [
          (0, 0, 0);
          (0xffff_ffff, 0, 0xffff_ffff);
          (0x1_0000_0000, 1, 0);
          (max_int, max_int lsr 32, 0xffff_ffff);
        ];
      let word =
        Term.Lit (Term.Word { high = (max_int lsr 32) + 1; low = 0 })
      in
      let wide = normal st (Term.App (Term.Def to_nat, word)) in
      assert_eq
        ~expected:(Term.Lit (Term.natural_add (Term.Nat max_int) (Term.Nat 1)))
        wide;
      assert_eq ~expected:word (normal st (Term.App (Term.Def from_nat, wide))));
  it "should retry a float primitive blocked on its second operand" (fun () ->
      let st = Term.create () in
      let plus =
        add st "plus" set (Term.Primitive (Term.Float_operation Term.Float_add))
      in
      let id = Term.fresh_meta st in
      let half = Term.Lit (Term.Float 0.5) in
      let stuck =
        Eval.eval st []
          (Term.App (Term.App (Term.Def plus, half), Term.Meta id))
      in
      (match stuck with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:id blocker
      | _ -> fail "expected a blocked sum");
      st.Term.metas.(id).Term.solution <- Some (Term.VLit (Term.Float 0.25));
      assert_eq ~expected:(Term.VLit (Term.Float 0.75)) (Eval.force st stuck));
  it "should retry word conversion when its input metavariable is solved"
    (fun () ->
      let st = Term.create () in
      let convert =
        add st "fromNat" set
          (Term.Primitive (Term.Word_operation Term.Word_from_nat))
      in
      let id = Term.fresh_meta st in
      let stuck = Eval.eval st [] (Term.App (Term.Def convert, Term.Meta id)) in
      assert_eq
        ~expected:
          (Term.VBlocked
             ( convert,
               [ Term.EApp { Term.operand_raw = Term.VFlex (id, []) } ],
               id ))
        stuck;
      st.Term.metas.(id).Term.solution <- Some (Term.VLit (Term.Nat 42));
      assert_eq
        ~expected:(Term.VLit (Term.Word { high = 0; low = 42 }))
        (Eval.force st stuck));
  it "should erase only identical rigid projections and their arguments"
    (fun () ->
      let st = Term.create () in
      let _, refl, _, _ = naturals st in
      let erase =
        add st "erase" set (Term.Primitive (Term.Erase_equality refl))
      in
      let ignored = Term.VDef (Term.erased, []) in
      let check left right =
        List.fold_left (Eval.apply st)
          (Term.VDef (erase, []))
          [ ignored; ignored; left; right; ignored ]
      in
      let endpoint head field projection arg =
        Term.VRigid
          ( head,
            [
              Term.EApp { Term.operand_raw = arg };
              Term.EProj (field, projection);
            ] )
      in
      let x = Term.VRigid (1, []) in
      let left = endpoint 0 0 2 x in
      let matched = Term.VCon (refl, []) in
      assert_eq ~expected:matched (check left left);
      assert_eq ~expected:matched (check left (endpoint 0 0 2 x));
      List.iter
        (fun right ->
          match check left right with
          | Term.VBlocked (id, _, blocker) ->
              equal_int ~expected:erase id;
              equal_int ~expected:Term.rigid blocker
          | _ -> fail "erased distinct rigid endpoints")
        [
          endpoint 2 0 2 x;
          endpoint 0 1 2 x;
          endpoint 0 0 3 x;
          endpoint 0 0 2 (Term.VRigid (2, []));
          x;
        ];
      let meta = Term.fresh_meta st in
      let pending = endpoint 0 0 2 (Term.VFlex (meta, [])) in
      (match check pending pending with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:meta blocker
      | _ -> fail "sharing bypassed a blocked rigid argument");
      let stuck = check left pending in
      (match stuck with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:meta blocker
      | _ -> fail "erased a blocked rigid argument");
      st.Term.metas.(meta).solution <- Some x;
      assert_eq ~expected:matched (Eval.force st stuck));
  it "should charge equality erasure for every shared projection" (fun () ->
      let st = Term.create ~max_steps:8 () in
      let erase =
        add st "erase" set (Term.Primitive (Term.Erase_equality Term.erased))
      in
      let ignored = Term.VDef (Term.erased, []) in
      let endpoint =
        Term.VRigid (0, List.init 32 (fun _ -> Term.EProj (0, 2)))
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () ->
          ignore
            (List.fold_left (Eval.apply st)
               (Term.VDef (erase, []))
               [ ignored; ignored; endpoint; endpoint; ignored ])));
  it "should resume equality erasure after a nested endpoint meta is solved"
    (fun () ->
      let st = Term.create () in
      let _, refl, suc, _ = naturals st in
      let erase =
        add st "erase" set (Term.Primitive (Term.Erase_equality refl))
      in
      let meta = Term.fresh_meta st in
      let endpoint field = Term.VCon (suc, [ { Term.operand_raw = field } ]) in
      let left = endpoint (Term.VFlex (meta, [])) in
      let right = endpoint (Term.VLit (Term.Nat 42)) in
      let ignored = Term.VDef (Term.erased, []) in
      let partial =
        List.fold_left (Eval.apply st)
          (Term.VDef (erase, []))
          [ ignored; ignored; left; right ]
      in
      let stuck = Eval.apply st partial ignored in
      (match stuck with
      | Term.VBlocked (id, _, blocker) ->
          equal_int ~expected:erase id;
          equal_int ~expected:meta blocker
      | _ -> fail "the endpoint meta did not block erasure");
      st.Term.metas.(meta).Term.solution <- Some (Term.VLit (Term.Nat 42));
      assert_eq ~expected:(Term.VCon (refl, [])) (Eval.force st stuck));
  it "should charge the equality erasure comparison for nested endpoints"
    (fun () ->
      let st = Term.create ~max_steps:1 () in
      let erase =
        add st "erase" set (Term.Primitive (Term.Erase_equality Term.erased))
      in
      let ignored = Term.VDef (Term.erased, []) in
      let endpoint field =
        Term.VCon
          (Term.erased, [ { Term.operand_raw = Term.VLit (Term.Nat field) } ])
      in
      let partial =
        List.fold_left (Eval.apply st)
          (Term.VDef (erase, []))
          [ ignored; ignored; endpoint 1; endpoint 2 ]
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Eval.apply st partial ignored)));
  it "should wait for reflexivity before reducing conversion injectivity"
    (fun () ->
      let st = Term.create () in
      let _, refl, other, _ = naturals st in
      List.iter
        (fun (conversion, input) ->
          let injective =
            add st "injective" set
              (Term.Primitive (Term.Conversion_injective (conversion, refl)))
          in
          let partial =
            Eval.apply st
              (Eval.apply st (Term.VDef (injective, [])) input)
              input
          in
          let spine proof =
            [
              Term.EApp { Term.operand_raw = proof };
              Term.EApp { Term.operand_raw = input };
              Term.EApp { Term.operand_raw = input };
            ]
          in
          let refl = Term.VCon (refl, []) in
          assert_eq ~expected:refl (Eval.apply st partial refl);
          List.iter
            (fun proof ->
              assert_eq
                ~expected:(Term.VBlocked (injective, spine proof, Term.rigid))
                (Eval.apply st partial proof))
            [ Term.VRigid (0, []); Term.VCon (other, []) ];
          let id = Term.fresh_meta st in
          let proof = Term.VFlex (id, []) in
          let stuck = Eval.apply st partial proof in
          assert_eq ~expected:(Term.VBlocked (injective, spine proof, id)) stuck;
          st.Term.metas.(id).Term.solution <- Some refl;
          assert_eq ~expected:refl (Eval.force st stuck))
        [
          ( Term.Word_to_nat_injective,
            Term.VLit (Term.Word { high = 1; low = 0 }) );
          (Term.Char_to_nat_injective, Term.VLit (Term.Character 0x10ffff));
          (Term.String_to_list_injective, Term.VLit (Term.text "λ"));
          (Term.String_from_list_injective, Term.VCon (other, []));
        ]);
  it "should reduce natural subtraction and multiplication on literals"
    (fun () ->
      let st = Term.create () in
      let nat, _, _, _ = naturals st in
      let binary builtin =
        builtin_function st ~operand:(Term.Def nat) ~result:(Term.Def nat)
          ~arity:2 builtin Term.Unreachable
      in
      let minus = binary Term.Nat_minus in
      assert_eq ~expected:(Term.Lit (Term.Nat 2)) (normal st (minus [ 5; 3 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 0)) (normal st (minus [ 3; 5 ]));
      let times = binary Term.Nat_times in
      assert_eq ~expected:(Term.Lit (Term.Nat 15)) (normal st (times [ 5; 3 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 0))
        (normal st (times [ 0; max_int ]));
      assert_eq
        ~expected:
          (Term.Lit (Term.natural_add (Term.Nat max_int) (Term.Nat max_int)))
        (normal st (times [ max_int; 2 ])));
  it "should use registered Boolean constructors for natural comparisons"
    (fun () ->
      let st = Term.create () in
      let nat, _, _, _ = naturals st in
      let bool, true_, false_ = booleans st in
      let comparison builtin =
        builtin_function st ~operand:(Term.Def nat) ~result:(Term.Def bool)
          ~arity:2 builtin (Term.Body (Term.Con true_))
      in
      let equal = comparison Term.Nat_equal in
      let less = comparison Term.Nat_less in
      assert_eq ~expected:(Term.Con true_) (normal st (equal [ 2; 3 ]));
      Term.bind_boolean st ~value:true true_;
      assert_eq ~expected:(Term.Con true_) (normal st (equal [ 2; 3 ]));
      Term.bind_boolean st ~value:false false_;
      assert_eq ~expected:(Term.Con true_) (normal st (equal [ 2; 2 ]));
      assert_eq ~expected:(Term.Con false_) (normal st (equal [ 2; 3 ]));
      assert_eq ~expected:(Term.Con true_) (normal st (less [ 2; 3 ]));
      assert_eq ~expected:(Term.Con false_) (normal st (less [ 2; 2 ])));
  it "should reduce division and modulo on both sides of the counter boundary"
    (fun () ->
      let st = Term.create () in
      let nat, _, _, _ = naturals st in
      let helper builtin =
        builtin_function st ~operand:(Term.Def nat) ~result:(Term.Def nat)
          ~arity:4 builtin Term.Unreachable
      in
      let div = helper Term.Nat_div_helper in
      let modulo = helper Term.Nat_mod_helper in
      assert_eq ~expected:(Term.Lit (Term.Nat 5))
        (normal st (div [ 5; 2; 1; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 5))
        (normal st (div [ 5; 2; 2; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 6))
        (normal st (div [ 5; 2; 3; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 7))
        (normal st (div [ 5; 2; 8; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 6))
        (normal st (modulo [ 5; 2; 1; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 7))
        (normal st (modulo [ 5; 2; 2; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 0))
        (normal st (modulo [ 5; 2; 3; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 2))
        (normal st (modulo [ 5; 2; 8; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 5))
        (normal st (div [ 5; max_int; 2; 2 ]));
      assert_eq ~expected:(Term.Lit (Term.Nat 6))
        (normal st (div [ 5; max_int - 1; 2; 0 ]));
      assert_eq
        ~expected:(Term.Lit (Term.natural_add (Term.Nat max_int) (Term.Nat 1)))
        (normal st (div [ max_int; 2; 3; 2 ]));
      assert_eq
        ~expected:(Term.Lit (Term.natural_add (Term.Nat max_int) (Term.Nat 2)))
        (normal st (modulo [ max_int; 2; 2; 2 ])))
