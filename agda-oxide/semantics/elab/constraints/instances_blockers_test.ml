let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should wake path endpoints before settling a generalized instance"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source extra p =
        Printf.sprintf
          {|open import Agda.Primitive.Cubical using (I; primINeg)
open import Agda.Builtin.Cubical.Path using (PathP; _≡_)
record Dual {l} {A B : Set l} (R : A → B → Set l) (S : B → A → Set l) : Set l where
  no-eta-equality
  field rev : {x : A} {y : B} → R x y → S y x
open Dual ⦃ ... ⦄ using (rev)
sym : ∀ {l} {A : Set l} {R : A → A → Set l} ⦃ d : Dual R R ⦄ {x y : A} → R x y → R y x
sym = rev
instance
  dual : ∀ {l} {A : I → Set l} → Dual (λ x y → PathP A x y) (λ x y → PathP (λ i → A (primINeg i)) x y)
  dual .rev p i = p (primINeg i)
%sopen import Agda.Primitive using (Level)
private variable
  l : Level
  S : Set l → Set l
postulate
  act : ∀ {l} (S : Set l → Set l) {X Y : Set l} → X ≡ Y → S X → S Y
  law : {X Y : Set l} (p : X ≡ Y) (t : S Y) → act S %s t ≡ act S %s t
|}
          extra p p
      in
      accepts ~bare:true ~options (source "" "(sym p)");
      rejects ~bare:true ~options (source "" "p") "S !=< S";
      rejects ~bare:true ~options
        (source
           {|  duplicate : ∀ {l} {A : I → Set l} → Dual (λ x y → PathP A x y) (λ x y → PathP (λ i → A (primINeg i)) x y)
  duplicate .rev p i = p (primINeg i)
|}
           "(sym p)")
        "Resolve instance argument of type Dual");
  it
    "should exclude instance candidates that cannot build an overloaded \
     argument" (fun () ->
      let source =
        {|
data Box (A : Set) : Set where
  wrap : A → Box A
data Envelope (A : Set) : Set where
  wrap : A → Envelope A
data Tag (A : Set) : Set where
  tag : A → Tag A
record Reader (F : Set → Set) : Set₁ where
  field
    read : F ℕ → ℕ
open Reader ⦃...⦄ using (read)

instance
  tagReader : Reader Tag
  tagReader .Reader.read (tag x) = x
|}
      in
      let box =
        {|
instance
  boxReader : Reader Box
  boxReader .Reader.read (wrap x) = x
|}
      in
      let envelope =
        {|
instance
  envelopeReader : Reader Envelope
  envelopeReader .Reader.read (wrap x) = x
|}
      in
      let law = "\nlaw : read (wrap 1) ≡ 1\nlaw = refl\n" in
      accepts (source ^ box ^ law);
      rejects (source ^ law) "No instance of type Reader";
      rejects
        (source ^ box ^ envelope ^ law)
        "candidates boxReader, envelopeReader")
