let register it =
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
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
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
