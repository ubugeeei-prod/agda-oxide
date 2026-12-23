let register it =
  it "should keep the family call in an inferred type" (fun () ->
      let source body =
        {|
open import Agda.Builtin.Sigma using (Σ; fst; snd)
open import Agda.Builtin.Cubical.Path using (_≡_)
record Full (A : Set) : Set where
  no-eta-equality
  constructor full
  field one : A ; op : A → A → A ; law : A → A
record Part (A : Set) : Set where
  no-eta-equality
  constructor part
  field one : A ; op : A → A → A
Alg = Σ Set Full
forget : {A : Set} → Full A → Part A
forget s = part (Full.one s) (Full.op s)
record IsHom {A B : Set} (M : Part A) (f : A → B) (N : Part B) : Set where
  field preserves : f (Part.one M) ≡ Part.one N
Hom : Alg → Alg → Set
Hom M N = Σ (fst M → fst N) λ f → IsHom (forget (snd M)) f (forget (snd N))
postulate
  source-point : (A B : Alg) → Hom A B → fst A
  same : {A : Set} → A → A
module _ {X : Set} (σ : X → Alg) (x y z : X)
         (c : (x y : X) → Σ (Hom (σ x) (σ y)) λ _ → X) where
|}
        ^ body
      in
      (* [forget] drops the law, so only the call tells which algebra it is. *)
      let options = "{-# OPTIONS --cubical --lossy-unification #-}\n" in
      let accepts body =
        Source_cases.accepts ~options ~bare:true (source body)
      in
      accepts
        "  h = c y x .fst\n  u : fst (σ y)\n  u = source-point (σ y) _ h\n";
      accepts
        "  h = same (c y x .fst)\n\
        \  u : fst (σ y)\n\
        \  u = source-point (σ y) _ h\n";
      accepts
        "  u : fst (σ y)\n  u = let h = c y x .fst in source-point (σ y) _ h\n";
      Source_cases.rejects ~options ~bare:true
        (source
           "  h = c y x .fst\n\
           \  u : fst (σ y)\n\
           \  u = source-point (σ y) (σ z) h\n")
        "!=")
