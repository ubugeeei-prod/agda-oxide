let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should apply a variable whose type waits on a non-pattern metavariable"
    (fun () ->
      (* Pinned Agda 2.8.0 accepts [fresh] and rejects the others. The type
         of [k] is a metavariable over [v] and [k]'s first argument, so
         [k (suc n)] has a type that cannot be solved until [Ran] fixes it. *)
      let code =
        {|
data Code : Set where
  out : ℕ → Code
record Ran (k : ℕ → ℕ → Code) (v : ℕ) : Set where
  field
    runs : k v v ≡ out v
|}
      in
      accepts
        (code
       ^ "fresh : ∀ v k n → k (suc n) n ≡ out n → Ran k v → Ran k v\n\
          fresh v k n eq r = r\n");
      (* Solved later to a type that is no function type, it is an error. *)
      rejects
        (code
       ^ "record Run (k : ℕ → Code) (v : ℕ) : Set where\n\
         \  field\n\
         \    runs : k v ≡ out v\n\
          wrong : ∀ v k n → k (suc n) n ≡ out n → Run k v → Run k v\n\
          wrong v k n eq r = r\n")
        "Code !=< Nat → Code";
      (* Never solved, it stays unsolved. *)
      rejects
        (code
       ^ "loose : ∀ v k n → k (suc n) n ≡ out (v + n) → ℕ\nloose v k n eq = n\n"
        )
        "unsolved";
      rejects "bad : (k : ℕ) → ℕ\nbad k = k 1\n"
        "Nat is not a function type, but it is applied");
  it "should wait for something else to give an applied variable its type"
    (fun () ->
      (* Pinned Agda 2.8.0 postpones [p n] until the type of [p] is known:
         it rejects a module where nothing else determines that type, with
         UnsolvedConstraints, and checks the waiting application once it
         is. A lambda refines its type to a function type at once. *)
      let code = "data P : Set where\n  a b : P\n" in
      List.iter
        (fun body -> rejects (code ^ body) "unsolved")
        [
          "f : ∀ (n : ℕ) p → p n ≡ a → ℕ\nf n p e = n\n";
          "f : ∀ p (n : ℕ) → p n ≡ a → ℕ\nf p n e = n\n";
          "f : ∀ (q : ℕ → P) p n → (∀ m → q m ≡ p m) → q n ≡ p n\n\
           f q p n r = r n\n";
        ];
      accepts
        (code
       ^ "f : ∀ p (n : ℕ) → p n ≡ a → (q : ℕ → P) → p ≡ q → ℕ\n\
          f p n e q r = n\n\
          g : ∀ (q : ℕ → P) p (n : ℕ) → p ≡ q → p n ≡ a → ℕ\n\
          g q p n r e = n\n\
          h : ∀ p → p ≡ (λ n → n) → p 0 ≡ 0 → ℕ\n\
          h p e e′ = 0\n");
      rejects
        (code
       ^ "f : ∀ p (n : ℕ) → p n ≡ a → (q : P) → p ≡ q → ℕ\nf p n e q r = n\n")
        "P !=< Nat → P";
      rejects
        (code
       ^ "f : ∀ p (n : ℕ) → p n ≡ a → (q : P → P) → p ≡ q → ℕ\n\
          f p n e q r = n\n")
        "P → P !=< Nat → P";
      (* The implicit argument of [_∘′_] is created where [k] and [m] are
         bound. Agda's occurs check prunes them from it when the type of
         [k] is solved with a function type over it. Pinned Agda 2.8.0
         accepts [f] and leaves that argument unsolved in [g]. *)
      let fold =
        {|
fold : {A : Set} → A → (A → A) → ℕ → A
fold z s zero = z
fold z s (suc n) = s (fold z s n)
_∘′_ : {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘′ g) x = f (g x)
|}
      in
      accepts
        (fold
       ^ "f : ∀ (z : ℕ) (s : ℕ → ℕ) {k} m → fold k (s ∘′_) m z ≡ z → ℕ\n\
          f z s m e = m\n");
      rejects
        (fold
       ^ "g : ∀ (z : ℕ) (s : ℕ → ℕ) {k} m → fold k (_∘′_ {B = ℕ} s) m ≡ k → ℕ\n\
          g z s m e = m\n")
        "unsolved");
  it
    "should infer hidden eta records before comparing repeated path projections"
    (fun () ->
      let example ?(annotation = "") ?(field = "Pair.b p") ?(target = "image y")
          () =
        Printf.sprintf
          {|{-# OPTIONS --cubical #-}
module Endpoint where

open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Nat using (Nat; zero; suc)

record Pair : Set where
%s  constructor pair
  field
    a b : Nat

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree

grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = fork (grow n x) (grow n x)

data Box : Set where
  wrap : Tree → Nat → Nat → Box

image : Pair → Box
image p = wrap (grow 8 (Pair.a p)) (Pair.a p) (%s)

postulate
  step : {p q : Pair} → Nat → image p ≡ image q

example : (x y : Pair) → image x ≡ %s
example x y = step zero
|}
          annotation field target
      in
      let source = Source.of_string (example ()) in
      let check eval_mode =
        let run max_steps =
          Check.run ~eval_mode ~path:"Endpoint.agda" ~max_steps source
        in
        (match run 3847 with
        | Ok result -> Test.assert_eq ~expected:13 (Check.declarations result)
        | Error d -> Test.failf "%s" d.message);
        match run 3846 with
        | Error d -> Test.assert_eq ~expected:Check.Resource d.kind
        | Ok _ ->
            Test.fail "the endpoint comparison must still pay for its work"
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ];
      rejects ~bare:true
        (example ~annotation:"  no-eta-equality\n" ())
        "unsolved metavariable";
      rejects ~bare:true (example ~field:"Pair.a p" ()) "unsolved metavariable";
      rejects ~bare:true
        (example ~field:"Pair.a p"
           ~target:"wrap (grow 8 (Pair.a y)) (Pair.a y) (Pair.b y)" ())
        "!=")
