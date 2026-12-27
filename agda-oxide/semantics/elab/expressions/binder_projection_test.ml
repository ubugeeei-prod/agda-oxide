let assert_eq = Test.assert_eq
let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep a checked family in the type of a projected lambda binder"
    (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
        let family =
          Term.add_global st ~name:"family" ~type_:set
            ~type_value:(Term.VSort (Term.VUniverse Term.zero_level))
            (Term.Function
               {
                 tree = Some (Term.Bind (Term.Body set));
                 constant = None;
                 builtin = None;
               })
        in
        let receiver = Term.Var 0 in
        let field = Term.Proj (receiver, 0, family) in
        let read term level =
          let args = Term.spine_of [ Term.VRigid (level, []) ] in
          let image = Term.VSort (Term.VUniverse Term.zero_level) in
          Binders.lambda_pattern_type st 1 term
            (Term.VCall (family, args, image))
        in
        let expanded = set in
        let ordinary () = assert_eq ~expected:expanded (read field 0) in
        st.call_inference <- Term.Lossy;
        st.scope.completed_globals <- family;
        ordinary ();
        st.scope.completed_globals <- Term.global_count st;
        assert_eq
          ~expected:(Term.App (Term.Def family, receiver))
          (read field 0);
        assert_eq ~expected:expanded (read receiver 0);
        assert_eq ~expected:expanded (read field 1);
        assert_eq ~expected:0 (Term.depth st);
        st.scope.reading_endpoint <- true;
        ordinary ();
        st.scope.reading_endpoint <- false;
        (Term.global st family).sealed <- true;
        ordinary ();
        (Term.global st family).sealed <- false;
        st.call_inference <- Term.Unique;
        ordinary ()
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should name a family whose value is too large to evaluate" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode () in
        let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
        let type_value = Term.VSort (Term.VUniverse Term.zero_level) in
        let add name definition =
          Term.add_global st ~name ~type_:set ~type_value definition
        in
        let family =
          add "family"
            (Term.Function
               {
                 tree = Some (Term.Bind (Term.Body set));
                 constant = None;
                 builtin = None;
               })
        in
        let node = add "node" Term.Axiom in
        st.call_inference <- Term.Unique;
        st.retain_calls <- true;
        st.scope.completed_globals <- Term.global_count st;
        let rec tree depth =
          if depth = 0 then Term.VRigid (0, [])
          else
            let part = tree (depth - 1) in
            Term.VDef (node, Term.spine_of [ part; part ])
        in
        let receiver = Term.Var 0 in
        let read depth =
          let args = Term.spine_of [ Term.VRigid (0, []) ] in
          Binders.lambda_pattern_type st 1
            (Term.Proj (receiver, 0, family))
            (Term.VCall (family, args, tree depth))
        in
        assert_eq
          ~expected:(Term.App (Term.App (Term.Def node, receiver), receiver))
          (read 1);
        assert_eq ~expected:(Term.App (Term.Def family, receiver)) (read 19);
        assert_eq ~expected:0 (Term.depth st)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should check a let projection at the index of its own pair" (fun () ->
      let source options index =
        "{-# OPTIONS --without-K" ^ options ^ " #-}\n"
        ^ {|open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
family : (Bool → Set) → Bool → Set
family P b = P b
test : (P : Bool → Set) (b : Σ Bool (family P)) → P |}
        ^ index ^ "\ntest P b = let (i , p) = b in p\n"
      in
      List.iter
        (fun options ->
          accepts ~bare:true (source options "(fst b)");
          rejects ~bare:true (source options "true") "!=<")
        [ " --lossy-unification"; "" ]);
  it "should check the dependent result of a pattern lambda against its index"
    (fun () ->
      let source =
        {|{-# OPTIONS --without-K --lossy-unification #-}
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
postulate P : Bool → Set
Box : Set
Box = Σ Bool P
family : Bool → Set
family b = P b
|}
      in
      accepts ~bare:true
        (source ^ "ok : (b : Box) → family (fst b)\nok = λ (i , p) → p\n");
      rejects ~bare:true
        (source ^ "bad : Box → family true\nbad = λ (i , p) → p\n")
        "!=<")
