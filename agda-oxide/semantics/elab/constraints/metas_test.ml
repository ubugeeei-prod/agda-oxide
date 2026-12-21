let () =
  Test.describe "metas" @@ fun it ->
  it "should finish the pending scan inside an opaque block" (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Lossy;
        let hole = Term.fresh_meta core in
        let outer = Term.VRigid (0, []) in
        let open_ = Term.VFlex (hole, []) in
        let scan block count tail =
          let fields =
            List.init count (fun i ->
                { Term.operand_raw = (if i + 1 = count then tail else outer) })
          in
          Metas.retry_readback core ~block (( = ) hole) 1
            (Term.VCon (0, fields))
        in
        (* The constructor itself takes one visit. Outside an opaque block
           the local limit conservatively retains the parent. *)
        Test.assert_eq ~expected:false (scan (-1) 1023 outer);
        Test.assert_eq ~expected:true (scan (-1) 1024 outer);
        Test.assert_eq ~expected:false (scan 0 1024 outer);
        Test.assert_eq ~expected:true (scan 0 1024 open_);
        core.metas.(hole).Term.solution <- Some outer;
        Test.assert_eq ~expected:false (scan 0 1024 open_);
        Test.assert_eq ~expected:0 (Term.depth core)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should keep both applied fields pending beyond a local scan" (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Unique;
        core.retain_calls <- true;
        let hole = Term.fresh_meta core in
        let outer = Term.VRigid (0, []) and goal = Term.VFlex (hole, []) in
        let field id value =
          { Term.operand_raw = Term.VCall (id, Term.spine_of [ outer ], value) }
        in
        let scan ?(reverse = false) block count tail =
          let args =
            List.init count (fun i -> if i + 1 = count then tail else outer)
          in
          let first = field 1 (Term.VRigid (0, Term.spine_of args)) in
          let second = field 2 (Term.VDef (Term.erased, [])) in
          let fields =
            if reverse then [ second; first ] else [ first; second ]
          in
          Metas.retry_readback core ~block (( = ) hole) 1
            (Term.VCon (0, fields))
        in
        Test.assert_eq ~expected:false (scan (-1) 1021 outer);
        Test.assert_eq ~expected:true (scan (-1) 1022 outer);
        Test.assert_eq ~expected:false (scan ~reverse:true (-1) 1022 outer);
        Test.assert_eq ~expected:false (scan 0 1022 outer);
        Test.assert_eq ~expected:true (scan 0 1022 goal);
        Test.assert_eq ~expected:true (scan (-1) 1 goal);
        core.metas.(hole).Term.solution <- Some outer;
        Test.assert_eq ~expected:false (scan (-1) 1 goal);
        Test.assert_eq ~expected:0 (Term.depth core)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should reuse only finished comparisons at the same field in a settlement"
    (fun () ->
      let st = Term.create ~max_steps:500_000 () in
      st.faces <- { Term.no_faces with path = 0 };
      st.call_inference <- Term.Lossy;
      let domain = Term.set_zero in
      let expected =
        Term.VPi
          (Term.explicit "x", domain, { Term.env = []; body = Term.Var 0 })
      in
      let calls = ref 0 in
      let checked =
        Metas.field_checks st (fun _ run _ ->
            incr calls;
            Term.charge st 16384;
            run ())
      in
      let parent = ref 0 in
      let a = Metas.field_path 1 0 and b = Metas.field_path 1 1 in
      let check path = checked parent path (fun () -> true) expected in
      check a;
      check a;
      Test.assert_eq ~expected:1 !calls;
      check b;
      checked (ref 0) a (fun () -> true) expected;
      Test.assert_eq ~expected:3 !calls;
      Term.withhold_definitions st;
      checked parent a (fun () -> false) expected;
      check a;
      Test.assert_eq ~expected:5 !calls;
      let deep = Metas.field_path max_int 0 in
      Test.assert_eq ~expected:0 (Metas.field_path 1 63);
      Test.assert_eq ~expected:0 (Metas.field_path deep 2);
      check deep;
      check deep;
      Test.assert_eq ~expected:7 !calls;
      let nested = Metas.field_path a 0 in
      checked parent nested
        (fun () ->
          st.postponed <-
            {
              Term.level = 0;
              left = domain;
              right = domain;
              origin = 0;
              inversion = 0;
              arguments = 0;
              guarded = false;
            }
            :: st.postponed;
          true)
        expected;
      check nested;
      Test.assert_eq ~expected:9 !calls;
      let later = Metas.field_path b 0 in
      checked parent later
        (fun () ->
          st.solved <- st.solved + 1;
          true)
        expected;
      check later;
      Test.assert_eq ~expected:11 !calls);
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
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should prune repeated variables before opening a proof lambda" (fun () ->
      let options = "{-# OPTIONS --prop #-}\n" in
      let source arguments =
        Printf.sprintf
          {|
postulate
  P : Prop
  B : Set
  plus : B → B → B
  lift : ∀ {A B C : Set} (f : A → B → C) {x y u v} → x ≡ y → u ≡ v → f x u ≡ f y v
O : Set
O = P → B
op : O → O → O
op = λ x y p → plus (x p) (y p)
test : {x y u v : O} → x ≡ y → u ≡ v → op x u ≡ op %s
test = lift _
|}
          arguments
      in
      Source_cases.accepts ~options (source "y v");
      Source_cases.rejects ~options (source "v y") "!=<");
  it "should recheck both ends after a later argument fixes the line" (fun () ->
      let source options proof =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical %s --no-import-sorts #-}
module Demo where
open import Agda.Primitive using (Level) renaming (Set to Type)
open import Agda.Primitive.Cubical using (I; i0; i1; primTransp; primINeg)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)

transport : ∀ {ℓ} {A B : Type ℓ} → A ≡ B → A → B
transport p a = primTransp (λ i → p i) i0 a
back : ∀ {ℓ} {A B : Type ℓ} → A ≡ B → B → A
back p = transport (λ i → p (primINeg i))

module Test {ℓ : Level} {X : Type ℓ} (f : I → X)
  (p : f i0 ≡ f i0) (q : f i1 ≡ f i1)
  (flip : {A : I → Type ℓ} {x : A i0} {y : A i1} →
          x ≡ back (λ i → A i) y → transport (λ i → A i) x ≡ y)
  (h : p ≡ back (λ i → f i ≡ f i) q) where

  test : transport (λ i → f i ≡ f i) p ≡ q
  test = %s
|}
          options proof
      in
      Source_cases.accepts ~bare:true (source "--lossy-unification" "flip h");
      Source_cases.rejects ~bare:true (source "" "flip h")
        "unsolved metavariable";
      Source_cases.accepts ~bare:true (source "" "flip {A = λ i → f i ≡ f i} h"));
  it "should infer a path constructor across a later function binder" (fun () ->
      let source family =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical --no-import-sorts #-}
module Demo where
open import Agda.Primitive using (Level) renaming (Set to Type)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
refl : ∀ {ℓ} {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} i = a

data Bouquet {ℓ : Level} (A : Type ℓ) : Type ℓ where
  base : Bouquet A
  loop : A → base ≡ base

looping : ∀ {ℓ} {A : Type ℓ} → A → base {A = A} ≡ base
looping _ = refl

module Test {ℓ} {A : Type ℓ} (a : A)
  (move : {p : base {A = A} ≡ base} →
          PathP (λ i → A → base ≡ p i) looping looping → A)
  (edge : PathP (λ i → %s) looping looping) where

  test : A
  test = move edge
|}
          family
      in
      Source_cases.accepts ~bare:true (source "A → base ≡ loop a i");
      Source_cases.rejects ~bare:true
        (source "(b : A) → base ≡ loop b i")
        "unsolved metavariable");
  it "should infer a map under two calls to the same empty eliminator"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Sigma using (Σ; _,_; snd)
data E : Set where
rec : {A : Set} → E → A
rec ()

record Equiv (f : E → E) : Set where
  constructor equiv
  field inverse : E → E

empty : (E → E) → (E → E) → Σ (E → E) Equiv
empty a b = (λ x → rec (a x)) , equiv b

g : E → E
g ()
f : E → E
f x = rec (g x)
lemma : Equiv f
lemma = empty %s (λ{()}) .snd
|}
          argument
      in
      Source_cases.accepts ~bare:true (source "_");
      Source_cases.rejects ~bare:true (source "(λ x → x)") "!=<");
  it "should reuse absence only in the same closed meta store" (fun () ->
      let st = Term.create ~max_steps:500_000 () in
      st.faces <- { Term.no_faces with path = 0 };
      let kept = Term.fresh_meta st and solved = Term.fresh_meta st in
      st.metas.(solved).solution <- Some Term.set_zero;
      let closed = Metas.closed_store st (( = ) kept) in
      Test.assert_eq ~expected:false (closed ());
      Term.charge st 65536;
      Test.assert_eq ~expected:true (closed ());
      let after = Term.remaining_steps st in
      Test.assert_eq ~expected:true (closed ());
      Test.assert_eq ~expected:after (Term.remaining_steps st);
      let fresh = Term.fresh_meta st in
      Term.freeze_meta st fresh;
      Test.assert_eq ~expected:false (closed ());
      Term.charge st 65536;
      Test.assert_eq ~expected:false (closed ());
      st.metas.(fresh).solution <- Some Term.set_zero;
      Term.charge st 65536;
      Test.assert_eq ~expected:true (closed ());
      Term.retract st [ (fresh, None) ] ~count:(Term.meta_count st);
      Test.assert_eq ~expected:false (closed ());
      Term.charge st 65536;
      Test.assert_eq ~expected:false (closed ()));
  it "should charge a store survey before certifying closure" (fun () ->
      let st = Term.create ~max_steps:65536 () in
      st.faces <- { Term.no_faces with path = 0 };
      let kept = Term.fresh_meta st in
      let closed = Metas.closed_store st (( = ) kept) in
      Term.charge st 65536;
      Test.raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (closed ())));
  it "should retain an ordinary lossy retry under a neutral field" (fun () ->
      let source index =
        Printf.sprintf
          {|{-# OPTIONS --lossy-unification #-}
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
    depth : Nat
    build : Nat

data Witness (t : Bundle) (n : Nat) : Set where
  witness : Witness t n

take : {t : Bundle} → Witness t 10 → Nat
take w = zero

module _ (apply : (Nat → Tree) → Nat) where
  proof : {n : Nat} → Witness (pack n (apply (λ x → grow 12 x))) %s
  proof = witness

  example : Nat
  example = value where
    value : Nat
    value = take proof
|}
          index
      in
      let check eval_mode =
        let run max_steps index =
          Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
            (Source.of_string (source index))
        in
        (match run 50_000 "n" with
        | Ok result -> Test.assert_eq ~expected:15 (Check.declarations result)
        | Error d -> Test.failf "%s" d.message);
        let open_field = Result.get_error (run 50_000 "10") in
        Test.assert_eq ~expected:Check.Typing open_field.kind;
        Test.require
          (Test.contains open_field.message "unsolved metavariable")
          open_field.message;
        Test.assert_eq ~expected:Check.Resource
          (Result.get_error (run 100 "n")).kind
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should keep a record retry without opening the whole proof field"
    (fun () ->
      let source build field index =
        Printf.sprintf
          {|{-# OPTIONS --cubical --lossy-unification #-}
module Demo where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  branch : (Nat → Tree) → Tree

grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = branch (λ _ → fork (grow n x) (grow n (suc x)))

record Box : Set where
  constructor hold
  field run : Nat → Tree

buildBox : Nat → Box
buildBox n = hold (λ x → grow 12 x)

keep : Tree → Nat → Tree
keep t _ = t

make : Nat → Nat → Tree
make n = keep (branch (λ x → grow 12 x))

record Bundle : Set where
  constructor pack
  field
    depth : Nat
    build : %s

data Witness (t : Bundle) (n : Nat) : Set where
  witness : Witness t n

take : {t : Bundle} → Witness t 10 → Nat
take w = zero

proof : {n : Nat} → Witness (pack n (%s)) %s
proof = witness

example : Nat
example = value where
  value : Nat
  value = take proof
|}
          build field index
      in
      let check_field (build, field) =
        List.iter
          (fun mode ->
            let check fuel index =
              Check.run ~eval_mode:mode ~max_steps:fuel ~path:"Demo.agda"
                (Source.of_string (source build field index))
            in
            Test.require
              (Result.is_ok (check 3_000 "n"))
              "expected the index to fix the depth";
            let diagnostic = Result.get_error (check 3_000 "10") in
            Test.assert_eq ~expected:Check.Typing diagnostic.kind;
            Test.require
              (Test.contains diagnostic.message "unsolved metavariable")
              diagnostic.message;
            Test.assert_eq ~expected:Check.Resource
              (Result.get_error (check 100 "n")).kind)
          [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]
      in
      List.iter check_field
        [
          ("Nat → Tree", "λ x → grow 12 x");
          ("Box", "hold (λ x → grow 12 x)");
          ("Box", "buildBox n");
          ("Nat → Tree", "make n");
        ]);
  it "should settle a data constructor without rereading its inferred tree"
    (fun () ->
      let source =
        Source.of_string
          {|{-# OPTIONS --safe --cubical #-}
module Demo where

open import Agda.Builtin.Nat using (Nat; zero; suc)

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree

grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = fork (grow n x) (grow n x)

data Witness (t : Tree) (n : Nat) : Set where
  witness : Witness t n

take : {t : Tree} → Witness t 10 → Nat
take w = zero

branch : {n : Nat} → Witness (fork (grow n 0) (leaf n)) n
branch = witness

example : Nat
example = take branch
|}
      in
      let check eval_mode =
        match Check.run ~eval_mode ~max_steps:3000 ~path:"Demo.agda" source with
        | Ok result -> Test.assert_eq ~expected:9 (Check.declarations result)
        | Error d -> Test.failf "%s" d.message
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should reject an open field even when the constructor is settled"
    (fun () ->
      Source_cases.rejects ~options:"{-# OPTIONS --safe --cubical #-}\n"
        {|
data Tree : Set where
  leaf : ℕ → Tree

data Witness (t : Tree) : Set where
  witness : Witness t

take : {t : Tree} → Witness t → ℕ
take w = zero

branch : {n : ℕ} → Witness (leaf n)
branch = witness

example : ℕ
example = take branch
|}
        "unsolved metavariable");
  Metas_solutions_test.register it;
  Metas_universes_test.register it;
  Metas_inferred_levels_test.register it;
  Metas_inversion_test.register it;
  Metas_datatype_inference_test.register it;
  Metas_erasure_test.register it;
  Metas_checks_test.register it;
  Metas_function_clause_test.register it;
  Metas_projection_solutions_test.register it;
  Metas_function_sorts_test.register it;
  Metas_endpoint_types_test.register it

let () = Metas_level_differential_test.run ()
