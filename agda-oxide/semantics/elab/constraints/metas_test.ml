let () =
  Test.describe "metas" @@ fun it ->
  Metas_readback_test.register it;
  it "should distinguish rigid solutions from exposed holes in retained calls"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Unique;
        core.retain_calls <- true;
        let hole = Term.fresh_meta core in
        let meta = Term.fresh_meta core in
        let solve body =
          core.metas.(meta).solution <-
            Some (Term.VLam (Term.explicit "x", { env = []; body }))
        in
        let args = Term.spine_of [ Term.VFlex (hole, []) ] in
        let rigid = Metas.rigid_for_index core meta in
        Test.assert_eq ~expected:false (rigid args);
        solve (Term.Var 0);
        Test.assert_eq ~expected:false (rigid args);
        Test.assert_eq ~expected:true (rigid []);
        solve (Term.Meta hole);
        Test.assert_eq ~expected:false (rigid args);
        solve (Term.App (Term.Con 0, Term.Var 0));
        Test.assert_eq ~expected:true (rigid args);
        Test.assert_eq ~expected:false (rigid (Term.EProj (0, 0) :: args));
        Test.assert_eq ~expected:false (Term.meta_solved core hole);
        core.retain_calls <- false;
        Test.assert_eq ~expected:false (rigid args);
        core.retain_calls <- true;
        core.faces <- { Term.no_faces with path = 0 };
        Test.assert_eq ~expected:false (rigid args)
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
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
  it
    "should recheck rigid fields after changing the completed prefix or \
     rolling back" (fun () ->
      let check eval_mode =
        let st = Term.create ~eval_mode ~max_steps:1_000_000 () in
        let id =
          Term.add_global st ~name:"f" ~type_:(Term.Sort Term.Level_universe)
            ~type_value:Term.set_zero Term.Axiom
        in
        let parent =
          {
            Session.obligation_ctx = Context.empty ();
            obligation_meta = Term.VFlex (0, []);
            obligation_type = Term.set_zero;
            obligation_token = 0;
            obligation_mode = Session.Compile_time;
            obligation_irrelevant = false;
            obligation_binder = false;
            obligation_unused_sort = false;
            obligation_field = Null;
          }
        in
        let calls = ref 0 in
        let visit ?(ok = true) ?(cost = 8192) blocker =
          let field =
            Term.VBlocked (id, Term.spine_of [ Term.VRigid (0, []) ], blocker)
          in
          Metas.Dependencies.check_rigid_field st
            (fun _ _ _ ->
              incr calls;
              Term.charge st cost;
              ok)
            parent (Metas.field_path 1 1) field
            (Term.VDef (id, []))
        in
        st.scope.completed_globals <- id;
        visit Term.rigid;
        st.scope.completed_globals <- id + 1;
        visit ~ok:false Term.rigid;
        visit Term.rigid;
        visit Term.rigid;
        Test.equal_int ~expected:3 !calls;
        visit (Term.undefined id);
        visit (Term.fresh_meta st);
        Test.equal_int ~expected:5 !calls;
        Term.withhold_definitions st;
        visit Term.rigid;
        visit Term.rigid;
        Test.equal_int ~expected:6 !calls;
        st.scope.completed_globals <- id;
        visit Term.rigid;
        Test.equal_int ~expected:7 !calls;
        Term.withhold_definitions st;
        st.scope.completed_globals <- id + 1;
        visit ~cost:8191 Term.rigid;
        visit ~cost:8191 Term.rigid;
        Test.equal_int ~expected:9 !calls
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  Metas_dependencies_test.register it;
  Metas_map_test.register it;
  it "should infer a weakening when two refined pairs share a head" (fun () ->
      let source body =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data C : Set where
  ext : C → Nat → C
  emp : C
record Pair : Set where
  constructor pair
  field
    defs : Nat
    vars : C
open Pair using (defs; vars)
push : Pair → Nat → Pair
push (pair d v) a = pair d (ext v a)
data Good (p : Pair) (a : Nat) : Set where
  good : Good p a
data WF (d : Nat) : C → Set where
  ok : ∀ {v a} → Good (pair d v) a → WF d (ext v a)
data Mark : Pair → Set where
  mark : ∀ {p a} → Good p a → Mark (push p a)
data At : C → Nat → Set where
  here : ∀ {v a} → At (ext v a) a
weaken : ∀ {d v a} → Good (pair d v) a → Good (pair d v) a → Good (pair d (ext v a)) a
weaken x y = good
test : ∀ {p a} → WF (defs p) (vars p) → Mark p → At (vars p) a → Good p a
test (ok g) (mark h) here = %s
|}
          body
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      accepts ~bare:true (source "weaken g h");
      accepts ~bare:true (source "weaken h g");
      rejects ~bare:true (source "weaken g _") "unsolved";
      List.iter
        (fun body -> rejects ~bare:true (source body) "!=<")
        [
          "weaken {d = zero} g h";
          "weaken {v = emp} g h";
          "weaken {a = zero} g h";
          "weaken (weaken h g) h";
        ]);
  it "should recover the free tail after copying a projected index" (fun () ->
      let source ?(eq = "a ≡ x r") ?(pair = "Nat") ?(tail = "b , e") branch =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Sigma using (Σ; _,_)
record R : Set where
  no-eta-equality
  pattern
  constructor box
  field y x : Nat
open R
case_of_ : {A B : Set} → A → (A → B) → B
case v of f = f v
module _ (r : R) where
  same : {n : Nat} → n ≡ n
  same = refl
  check : {P : Set} → P → Nat
  check _ = zero
  T = Σ Nat λ _ → Σ Nat λ _ → Σ Nat λ a → Σ (%s) λ _ → %s
  test : T → Nat
  test = λ (l , m , a , %s) → case e of λ { %s }
|}
          pair eq tail branch
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      let use goal = "refl → check {P = " ^ goal ^ "} same" in
      accepts ~bare:true (source (use "b ≡ b"));
      accepts ~bare:true (source ~eq:"x r ≡ a" (use "a ≡ x r"));
      accepts ~bare:true (source ~pair:"a ≡ a" "refl → check {P = x r ≡ x r} b");
      List.iter
        (fun goal -> rejects ~bare:true (source (use goal)) "!=<")
        [ "a ≡ y r"; "b ≡ a"; "l ≡ x r"; "m ≡ x r" ];
      rejects ~bare:true (source "()") "not absurd";
      rejects ~bare:true
        (source ~pair:"a ≡ x r" ~tail:"e , q"
           "refl → case q of λ { refl → zero }")
        "without K");
  it "should keep exactly the free field after matching a nested suffix"
    (fun () ->
      let source ?(other = "y") goal =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
Pair = Σ Nat λ _ → Nat
T = Σ Pair λ _ → Nat

reorder : T → Σ Nat (λ _ → Pair)
reorder t = fst (fst t) , (snd (fst t) , snd t)
keep : {x : Nat} → x ≡ x
keep = refl

test : (x y : T) → snd (reorder %s) ≡ snd (reorder x) → %s
test x y refl = keep
|}
          other goal
      in
      let keep = "snd (fst x) ≡ snd (fst y)" in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      accepts ~bare:true (source keep);
      accepts ~bare:true (source "snd x ≡ snd y");
      accepts ~bare:true (source "fst (fst y) ≡ fst (fst y)");
      rejects ~bare:true (source "fst (fst x) ≡ fst (fst y)") "!=<";
      rejects ~bare:true (source "snd (fst x) ≡ snd y") "!=<";
      rejects ~bare:true (source ~other:"x" keep) "without K");
  it "should settle guarded applications with the enclosing eliminator"
    (fun () ->
      let source body =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

data Tr (A : Set) : Set where
  pack : A → Tr A

record Desc : Set₁ where
  constructor desc
  field ty : Set
open Desc using (ty)
module _ {A : Set} {B : A → Set} where
  elim : (C : Desc) → ((a : A) → B a → ty C) → Tr (Σ A B) → ty C
  elim C k (pack (x , y)) = k x y

same : (i : Nat) → i ≡ i
same i = refl

run : (Nat → Nat) → Nat
run k = k zero

test : Tr (Σ (Nat → Nat) (λ μ → (x y : Nat) → y ≡ μ x → Nat)) → Nat
test = elim (desc Nat) λ μ f → run λ where
  x → %s
|}
          body
      in
      Source_cases.accepts ~bare:true
        (source "f x (μ x) (same (μ x))"
        ^ {|
law : test (pack (suc , (λ x y p → y))) ≡ 1
law = refl
|});
      Source_cases.rejects ~bare:true (source "f x (μ x) (same x)") "!=<";
      Source_cases.rejects ~bare:true (source "f x (μ x) (same (μ x)) x") "!=<";
      Source_cases.rejects ~bare:true (source "f x (μ x) _") "unsolved");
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
      let closed = Metas.closed_store st (( = ) kept) ~block:(-1) in
      Test.assert_eq ~expected:false (closed Term.set_zero);
      Term.charge st 65536;
      Test.assert_eq ~expected:true (closed Term.set_zero);
      let after = Term.remaining_steps st in
      Test.assert_eq ~expected:true (closed Term.set_zero);
      Test.assert_eq ~expected:after (Term.remaining_steps st);
      let fresh = Term.fresh_meta st in
      Term.freeze_meta st fresh;
      Test.assert_eq ~expected:false (closed Term.set_zero);
      Term.charge st 65536;
      Test.assert_eq ~expected:false (closed Term.set_zero);
      st.metas.(fresh).solution <- Some Term.set_zero;
      Term.charge st 65536;
      Test.assert_eq ~expected:true (closed Term.set_zero);
      Term.retract st [ (fresh, None) ] ~count:(Term.meta_count st);
      Test.assert_eq ~expected:false (closed Term.set_zero);
      Term.charge st 65536;
      Test.assert_eq ~expected:false (closed Term.set_zero));
  it "should charge a store survey before certifying closure" (fun () ->
      let st = Term.create ~max_steps:65536 () in
      st.faces <- { Term.no_faces with path = 0 };
      let kept = Term.fresh_meta st in
      let closed = Metas.closed_store st (( = ) kept) ~block:(-1) in
      Term.charge st 65536;
      Test.raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (closed Term.set_zero)));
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
  Metas_refinement_test.register it;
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
