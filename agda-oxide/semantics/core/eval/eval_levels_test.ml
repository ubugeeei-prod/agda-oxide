let require, fail, assert_eq = Test.(require, fail, assert_eq)
let cells, exhausts_steps = Eval_fixture_test.(cells, exhausts_steps)

let register it =
  it "should ensure that levels evaluate to maxima" (fun () ->
      let st = Term.create () in
      let a = Term.VRigid (0, []) in
      let b = Term.VRigid (1, []) in
      let quote = Eval.quote st 2 in
      let ( ||| ) = Eval.level_maximum st in
      let suc = Eval.level_successor st in
      require (quote (a ||| a) = Term.Var 1) "⊔ is not idempotent";
      require
        (quote (Term.zero_level ||| a) = Term.Var 1)
        "lzero is not neutral";
      require (quote (a ||| suc a) = quote (suc a)) "a smaller offset survived";
      require
        (quote (suc (a ||| b)) = quote (suc a ||| suc b))
        "suc does not distribute";
      require
        (quote (suc (suc Term.zero_level))
        = Term.App
            ( Term.Def Term.level_suc,
              Term.App (Term.Def Term.level_suc, Term.Def Term.level_zero) ))
        "a closed level is not a numeral";
      let max =
        Term.App
          ( Term.App (Term.Def Term.level_max, Term.Var 1),
            Term.App (Term.Def Term.level_suc, Term.Var 0) )
      in
      require
        (Eval.quote st 2 (Eval.eval st (cells [ b; a ]) max) = max)
        "a normal maximum changed");
  it "should quote level maxima in order with only meaningful components"
    (fun () ->
      let st = Term.create () in
      let a = Term.VRigid (0, []) and b = Term.VRigid (1, []) in
      let zero = Term.Def Term.level_zero in
      let suc level = Term.App (Term.Def Term.level_suc, level) in
      let maximum left right =
        Term.App (Term.App (Term.Def Term.level_max, left), right)
      in
      let quote constant atoms =
        Eval.quote st 2 (Term.VLevel (constant, atoms))
      in
      assert_eq ~expected:zero (quote 0 []);
      assert_eq ~expected:(suc (suc zero)) (quote 2 []);
      assert_eq ~expected:(suc (Term.Var 1)) (quote 0 [ (a, 1) ]);
      assert_eq
        ~expected:(maximum (suc (Term.Var 1)) (Term.Var 0))
        (quote 0 [ (a, 1); (b, 0) ]);
      assert_eq
        ~expected:
          (maximum (maximum (suc (suc zero)) (suc (Term.Var 1))) (Term.Var 0))
        (quote 2 [ (a, 1); (b, 0) ]));
  it "should share an independent maximum and merge repeated atoms" (fun () ->
      let st = Term.create () in
      let a = Term.VRigid (0, [])
      and b = Term.VRigid (1, [])
      and c = Term.VRigid (2, []) in
      let ( ||| ) = Eval.level_maximum st in
      let suc = Eval.level_successor st in
      let tail = b ||| c in
      (match (a ||| tail, tail) with
      | Term.VLevel (0, _ :: rest), Term.VLevel (0, atoms) ->
          assert (rest == atoms)
      | _ -> fail "expected a maximum of distinct variables");
      let same_a = Term.VRigid (0, []) in
      assert (
        Eval.quote st 3 (a ||| (b ||| suc same_a))
        = Eval.quote st 3 (suc a ||| b)));
  it "should share dominated level atoms without changing comparison fuel"
    (fun () ->
      let st = Term.create () in
      let a = Term.VRigid (0, []) in
      let b = Term.VRigid (1, []) in
      let c = Term.VRigid (2, []) in
      let first = (a, 0) in
      let tail = [ (c, 0) ] in
      let original = first :: (b, 1) :: tail in
      let left = Term.VLevel (0, original) in
      let before = Term.remaining_steps st in
      let right = Term.VRigid (Sys.opaque_identity 1, []) in
      (match Eval.level_maximum st left right with
      | Term.VLevel (0, atoms) ->
          require (atoms == original) "a dominated join rebuilt its atoms"
      | _ -> fail "a dominated join changed the level shape");
      assert_eq ~expected:2 (before - Term.remaining_steps st);
      let right = Term.VLevel (0, [ (right, 2) ]) in
      match Eval.level_maximum st left right with
      | Term.VLevel (0, prefix :: (atom, 2) :: rest) ->
          require (prefix == first) "the prefix entry was rebuilt";
          require (atom == b) "the previous atom representative was replaced";
          require (rest == tail) "the unchanged suffix was rebuilt"
      | _ -> fail "a raised atom changed the order or shape");
  it "should distinguish applied level heads before reading their arguments"
    (fun () ->
      let st = Term.create () in
      let m = Term.fresh_meta st and n = Term.fresh_meta st in
      let arg = Term.VRigid (2, []) in
      let spine = [ Term.EApp { Term.operand_raw = arg } ] in
      let x = Term.VRigid (0, spine) and y = Term.VRigid (1, spine) in
      let a = Term.VFlex (m, spine) and b = Term.VFlex (n, spine) in
      let before = Term.remaining_steps st in
      List.iter
        (fun (l, r) -> assert_eq ~expected:false (Eval.same_atom st l r))
        [ (x, y); (a, b); (x, a); (b, y) ];
      assert_eq ~expected:4 (before - Term.remaining_steps st);
      let different =
        [ Term.EApp { Term.operand_raw = Term.VRigid (3, []) } ]
      in
      assert_eq ~expected:false
        (Eval.same_atom st a (Term.VFlex (m, different)));
      st.Term.metas.(m).Term.solution <- Some (Term.VRigid (0, []));
      assert_eq ~expected:true (Eval.same_atom st a x);
      st.Term.metas.(n).Term.solution <- Some (Term.VRigid (0, []));
      assert_eq ~expected:true (Eval.same_atom st a b));
  it "should charge level comparison when atom identity does not settle it"
    (fun () ->
      let st = Term.create ~max_steps:0 () in
      let atom () = Term.VRigid (Sys.opaque_identity 0, []) in
      let a = atom () and b = atom () in
      assert_eq ~expected:a (Eval.level_maximum st a a);
      exhausts_steps (fun () -> ignore (Eval.level_maximum st a b));
      let st = Term.create ~max_steps:2 () in
      assert_eq ~expected:a (Eval.level_maximum st a b))
