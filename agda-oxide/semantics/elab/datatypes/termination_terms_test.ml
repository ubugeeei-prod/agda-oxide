let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination term visits" @@ fun it ->
  it "should distinguish an indexed predecessor from its reconstruction"
    (fun () ->
      let source arg =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero n = leaf n
grow (suc k) n = fork (grow k n) (grow k (suc n))
data Input (t : Tree) : Set where
  accept : Input t
data W : Nat → Set where
  z : W zero
  s : (k : Nat) → W k → W (suc k)
test : (n : Nat) → Input (grow 4 n) → (m : Nat) → W m → Nat
test n p m w = aux m w
  where
    aux : (i : Nat) → W i → Nat
    aux .zero z = n
    aux .(suc k) (s k v) = aux %s
|}
          arg
      in
      accepts ~bare:true (source "k v");
      rejects ~bare:true (source "(suc k) (s k v)")
        "termination checking failed for aux");
  it "should find a later member after a run of shared subtrees" (fun () ->
      let core = Term.create ~max_steps:4096 () in
      let rec repeat n id =
        if n = 0 then Term.Def id
        else
          let child = repeat (n - 1) id in
          Term.App (child, child)
      in
      let clause =
        List.fold_right
          (fun term rest -> Term.App (term, rest))
          (List.init 40 (repeat 17))
          (Term.Def 40)
      in
      Test.assert_eq ~expected:[ 40; 0 ]
        (Termination.mentioned_members core
           [ (0, (), (), ()); (40, (), (), ()) ]
           [] clause));
  it "should count a shared solved argument once without losing later calls"
    (fun () ->
      let core = Term.create ~max_steps:256 () in
      let rec repeat n =
        if n = 0 then Term.Def 7
        else
          let child = repeat (n - 1) in
          Term.App (child, child)
      in
      let functions = [ (7, (), (), ()); (9, (), (), ()) ] in
      let shared = repeat 28 in
      let clause = Term.App (shared, Term.App (shared, Term.Def 9)) in
      Test.assert_eq ~expected:[ 9; 7 ]
        (Termination.mentioned_members core functions [] clause);
      Test.assert_eq ~expected:[ 7 ]
        (Termination.mentioned_members core functions [] shared));
  it "should read a completed solution again on a nonvariable argument"
    (fun () ->
      let core = Term.create () in
      core.faces <- { core.faces with path = Term.erased };
      let member =
        Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
      in
      let solve body =
        let m = Term.fresh_meta core in
        core.metas.(m).solution <-
          Some (Term.VLam (Term.explicit "x", { env = []; body }));
        m
      in
      let call m x = Term.App (Term.Meta m, x) in
      let members m other =
        let earlier = call m (Term.Var 0) in
        Termination.clause_members core member
          [ (member, (), (), ()) ]
          1 []
          (Term.App (earlier, other))
      in
      let constant = solve (Term.Def Term.erased) in
      let identity = solve (Term.Var 0) in
      let later = solve (Term.Def member) in
      Test.assert_eq ~expected:[]
        (members constant (call constant (Term.Def member)));
      Test.assert_eq ~expected:[ member ]
        (members identity (call identity (Term.Def member)));
      Test.assert_eq ~expected:[ member ]
        (members constant (call later (Term.Var 0))));
  it "should retain complete solved calls when a shared probe runs out"
    (fun () ->
      let core = Term.create () in
      core.call_inference <- Term.Lossy;
      let member =
        Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
      in
      let rec tree depth =
        if depth = 0 then Term.Var 0
        else
          let half = tree (depth - 1) in
          Term.App (half, half)
      in
      let prefix = tree 15 in
      let m = Term.fresh_meta core in
      let call = Term.App (Term.Meta m, Term.Def member) in
      let members body =
        core.metas.(m).solution <-
          Some (Term.VLam (Term.explicit "arg", { env = []; body }));
        Termination.clause_members ~bounded:true core member
          [ (member, (), (), ()) ]
          1 []
          (Term.App (prefix, call))
      in
      let fresh = Term.meta_count core in
      Test.assert_eq ~expected:[] (members (Term.Def Term.erased));
      Test.assert_eq ~expected:[ member ] (members (Term.Var 0));
      Test.assert_eq ~expected:[ member ] (members (Term.Def member));
      core.call_inference <- Term.Unique;
      Test.assert_eq ~expected:[] (members (Term.Def Term.erased));
      Test.assert_eq ~expected:[ member ] (members (Term.Var 0));
      Test.assert_eq ~expected:[ member ] (members (Term.Def member));
      Test.assert_eq ~expected:fresh (Term.meta_count core));
  it "should inspect a solved function after the retained syntax scan runs out"
    (fun () ->
      let core = Term.create ~max_steps:256 () in
      core.call_inference <- Term.Lossy;
      let member =
        Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
      in
      let rec tree n =
        if n = 0 then Term.Var 0
        else
          let child = tree (n - 1) in
          Term.App (child, child)
      in
      let binder = Term.explicit "x" in
      let m = Term.fresh_meta core in
      let body = Term.Lam (binder, tree 12) in
      core.metas.(m).solution <- Some (Term.VLam (binder, { env = []; body }));
      let ignored = Term.App (Term.Meta m, Term.Def member) in
      let clause = Term.App (tree 15, ignored) in
      let members t =
        Termination.clause_members ~bounded:true core member
          [ (member, (), (), ()) ]
          1 [] t
      in
      Test.assert_eq ~expected:[] (members clause);
      Test.assert_eq ~expected:[ member ]
        (members (Term.App (clause, Term.Def member))));
  it "should restart a spent value scan without losing a later call" (fun () ->
      let core = Term.create ~max_steps:2048 () in
      core.call_inference <- Term.Lossy;
      let identity =
        Term.add_global core ~name:"identity" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1))
          (Term.Function
             {
               tree = Some (Term.Bind (Term.Body (Term.Var 0)));
               constant = None;
               builtin = None;
             })
      in
      let member =
        Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
      in
      let binder = Term.explicit "x" in
      let rec tree n =
        if n = 0 then Term.App (Term.Def identity, Term.Var 0)
        else
          let half = tree (n - 1) in
          Term.Pi (binder, half, half)
      in
      let cell value = { Term.operand_raw = value } in
      let wide = Term.VLam (binder, { env = []; body = tree 14 }) in
      let late = Term.VDef (member, []) in
      let members value =
        let m = Term.fresh_meta core in
        (* The outer closure captures an unused group member. Only
         the selected value contributes calls to this application. *)
        let env = [ cell late; cell value ] in
        core.metas.(m).solution <-
          Some (Term.VLam (binder, { env; body = Term.Var 2 }));
        Termination.clause_members ~bounded:true core member
          [ (member, (), (), ()) ]
          1 []
          (Term.App (Term.Meta m, Term.Var 0))
      in
      Test.assert_eq ~expected:[] (members wide);
      Test.assert_eq ~expected:[ member ]
        (members
           (Term.VRigid (0, [ Term.EApp (cell wide); Term.EApp (cell late) ]))));
  it "should find a late call after both retained scans run out" (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode ~max_steps:32768 () in
        core.call_inference <- Term.Lossy;
        let member =
          Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
            ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
        in
        let binder = Term.explicit "x" in
        let rec tree n =
          if n = 0 then Term.Var 0
          else
            let child = tree (n - 1) in
            Term.Pi (binder, child, child)
        in
        let proof = Term.VLam (binder, { env = []; body = tree 17 }) in
        let cell operand_raw = { Term.operand_raw } in
        let members result =
          let m = Term.fresh_meta core in
          let env = [ cell result ] in
          core.metas.(m).solution <-
            Some (Term.VLam (binder, { env; body = Term.Var 1 }));
          Termination.clause_members ~bounded:true core member
            [ (member, (), (), ()) ]
            1 []
            (Term.App (Term.Meta m, Term.Def member))
        in
        Test.assert_eq ~expected:[] (members proof);
        Test.assert_eq ~expected:[ member ]
          (members
             (Term.VRigid (0, Term.spine_of [ proof; Term.VDef (member, []) ])));
        Test.assert_eq ~expected:0 (Term.depth core)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should inspect an instance solution after a large captured environment"
    (fun () ->
      let core = Term.create ~max_steps:70_000 () in
      core.call_inference <- Term.Unique;
      let member =
        Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
          ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
      in
      let binder = Term.explicit "x" in
      let rec evidence depth =
        if depth = 0 then Term.Def Term.level_type
        else
          let half = evidence (depth - 1) in
          Term.Pi (binder, half, half)
      in
      let captured = Term.VLam (binder, { env = []; body = evidence 23 }) in
      let env = [ { Term.operand_raw = captured } ] in
      let m = Term.fresh_meta core in
      core.metas.(m).solution <-
        Some (Term.VLam (binder, { env; body = Term.Var 0 }));
      let call = Term.App (Term.Meta m, Term.Def member) in
      Test.assert_eq ~expected:[ member ]
        (Termination.clause_members ~bounded:true core member
           [ (member, (), (), ()) ]
           0 [] call));
  it "should inspect later instance arguments after an oversized capture"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode ~max_depth:16 ~max_steps:70_000 () in
        core.call_inference <- Term.Unique;
        let member =
          Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
            ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
        in
        let binder = Term.explicit "x" in
        let rec evidence depth =
          if depth = 0 then Term.Var 0
          else
            let half = evidence (depth - 1) in
            Term.Pi (binder, half, half)
        in
        let solved value =
          let id = Term.fresh_meta core in
          core.metas.(id).solution <- Some value;
          Term.Meta id
        in
        let env =
          [
            {
              Term.operand_raw =
                Term.VLam (binder, { env = []; body = evidence 23 });
            };
          ]
        in
        let first = solved (Term.VLam (binder, { env; body = Term.Var 0 })) in
        let rec nest depth =
          if depth = 0 then Term.VRigid (0, [])
          else Term.VCon (0, [ { Term.operand_raw = nest (depth - 1) } ])
        in
        let second = solved (nest 32) in
        let last = solved (Term.VDef (member, [])) in
        let body = Term.App (Term.App (Term.Var 0, first), second) in
        Test.assert_eq ~expected:[ member ]
          (Termination.clause_members ~bounded:true core member
             [ (member, (), (), ()) ]
             1 []
             (Term.App (body, last)));
        Test.assert_eq ~expected:0 core.depth
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should inspect the selected proof after a large instance capture"
    (fun () ->
      let check eval_mode keep =
        let core = Term.create ~eval_mode ~max_steps:65_536 () in
        core.call_inference <- Term.Unique;
        let member =
          Term.add_global core ~name:"member" ~type_:(Term.Sort (Term.Omega 1))
            ~type_value:(Term.VSort (Term.VOmega 1)) Term.Axiom
        in
        let binder = Term.explicit "x" in
        let rec evidence depth =
          if depth = 0 then Term.Var 0
          else
            let half = evidence (depth - 1) in
            Term.Pi (binder, half, half)
        in
        let captured = Term.VLam (binder, { env = []; body = evidence 23 }) in
        let cell operand_raw = { Term.operand_raw } in
        let rec shared depth =
          if depth = 0 then Term.VRigid (0, [])
          else
            let child = Term.EApp (cell (shared (depth - 1))) in
            Term.VRigid (0, [ child; child ])
        in
        let late =
          if keep then Term.VDef (member, []) else Term.VRigid (0, [])
        in
        let selected =
          Term.VRigid
            (0, [ Term.EApp (cell (shared 16)); Term.EApp (cell late) ])
        in
        let env = [ cell captured; cell selected ] in
        let m = Term.fresh_meta core in
        core.metas.(m).solution <-
          Some (Term.VLam (binder, { env; body = Term.Var 2 }));
        let call = Term.App (Term.Meta m, Term.Def member) in
        Test.assert_eq
          ~expected:(if keep then [ member ] else [])
          (Termination.clause_members ~bounded:true core member
             [ (member, (), (), ()) ]
             1 [] call);
        Test.assert_eq ~expected:0 core.depth
      in
      List.iter
        (fun mode ->
          check mode false;
          check mode true)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should scan every argument without probing each application prefix"
    (fun () ->
      let rec spine n head =
        if n = 0 then head else spine (n - 1) (Term.App (head, Term.Var 0))
      in
      let rec tree depth =
        if depth = 0 then spine 48 (Term.Def 0)
        else Term.App (tree (depth - 1), tree (depth - 1))
      in
      let prefix = Term.App (spine 12 (Term.Def 1), Term.Def 2) in
      let clause = Term.App (tree 12, spine 12 prefix) in
      let scan max_steps =
        let core = Term.create ~max_steps () in
        Termination.clause_members core 1
          [ (1, (), (), ()); (2, (), (), ()) ]
          1 [] clause
      in
      Test.assert_eq ~expected:[ 2; 1 ] (scan 3500);
      Test.raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (scan 128)));
  it "should bound table work on a tree of distinct applications" (fun () ->
      let rec tree depth start =
        if depth = 0 then Term.Def start
        else
          let half = 1 lsl (depth - 1) in
          Term.App (tree (depth - 1) start, tree (depth - 1) (start + half))
      in
      let depth = 17 in
      let last = (1 lsl depth) - 1 in
      let functions = [ (0, (), (), ()); (last, (), (), ()) ] in
      let term = tree depth 0 in
      let scan max_steps =
        let core = Term.create ~max_steps () in
        Termination.mentioned_members core functions [] term
      in
      Test.assert_eq ~expected:[ last; 0 ] (scan 4096);
      Test.raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (scan 128)));
  it "should check recursive lets inside postponed constructor arguments"
    (fun () ->
      let source recursive last =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree
data Other : Set where
  alt : Other
  node : Tree → Tree → Other
choose : ∀ {A : Set} → A → A → A
choose x _ = x
f : Nat → Tree
f zero = leaf
f (suc n) =
  let a : Tree
      a = %s
      b : Tree
      b = node a a
      t = choose (node b b) %s
  in t
|}
          recursive last
      in
      accepts ~bare:true (source "f n" "leaf");
      rejects ~bare:true
        (source "f (suc n)" "leaf")
        "termination checking failed";
      rejects ~bare:true (source "f n" "alt") "Other !=< Tree");
  it "should find calls in later helpers and solved implicit arguments"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let header =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Box : Nat → Set where
  box : (n : Nat) → Box n
peek : {n : Nat} → Box n → Nat
peek {n} _ = n
|}
      in
      (* A where helper is declared after the function it belongs to. *)
      rejects ~bare:true ~options
        (header
       ^ "f : Nat → Nat\n\
          f zero = zero\n\
          f (suc n) = h n\n\
         \  where\n\
         \    h : Nat → Nat\n\
         \    h m = f (suc m)\n")
        "termination checking failed for f";
      let implicit argument =
        header ^ "g : Nat → Nat\ng zero = zero\ng (suc n) = peek {" ^ argument
        ^ "} (box _)\n"
      in
      accepts ~bare:true ~options (implicit "g n");
      rejects ~bare:true ~options (implicit "g (suc n)")
        "termination checking failed for g");
  it "should keep mutual calls beside an earlier component in a solved index"
    (fun () ->
      let source pragma argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Box : Nat → Set where
  box : (n : Nat) → Box n
peek : {n : Nat} → Box n → Nat
peek {n} _ = n

mutual
  id : Nat → Nat
  id n = n
  %s
  f : Nat → Nat
  f zero = zero
  f (suc n) = peek {id (g n)} (box _)
  g : Nat → Nat
  g n = peek {id (f (%s))} (box _)
|}
          pragma argument
      in
      List.iter
        (fun pragma ->
          accepts ~bare:true (source pragma "n");
          rejects ~bare:true (source pragma "suc n")
            "termination checking failed for f")
        [ ""; "{-# INLINE id #-}" ])
