let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "call matrices" @@ fun it ->
  it "should place a constructor one step above its fields" (fun () ->
      (* Upstream's compareTerm': [n , n] is at most [suc n], so the field
         taken from the with-pattern is below it. *)
      let pair = "data _×_ (A B : Set) : Set where\n  _,_ : A → B → A × B\n" in
      let source pattern =
        pair ^ {|
f : ℕ → ℕ
f zero = zero
f (suc n) with |} ^ pattern
        ^ "\n... | a , b = f a\n"
      in
      accepts (source "n , n");
      (* A field equal to the pattern leaves the pair above it, and a
         nullary field is unrelated. Agda 2.8.0 rejects both. *)
      rejects (source "suc n , n") "does not decrease";
      rejects (source "n , zero") "does not decrease");
  it "should not place a record constructor above its fields" (fun () ->
      (* [g]'s call wraps [x], which is at most the record pattern
         [x , y], in [w]. Agda 2.8.0 accepts it when [w] constructs a
         record, with or without eta, and rejects it when [w] is a datatype
         constructor. *)
      let source wrapper =
        wrapper
        ^ {|
data D : Set where
  leaf : D
  c : D → D

record P : Set where
  constructor _,_
  field
    fst snd : D

mutual
  f : W D → ℕ
  f (w leaf) = 0
  f (w (c x)) = g (x , x)

  g : P → ℕ
  g (x , y) = f (w x)
|}
      in
      accepts
        (source
           "record W (A : Set) : Set where\n  constructor w\n  field un : A\n");
      accepts
        (source
           "record W (A : Set) : Set where\n\
           \  pattern\n\
           \  no-eta-equality\n\
           \  constructor w\n\
           \  field un : A\n");
      rejects
        (source "data W (A : Set) : Set where\n  w : A → W A\n")
        "does not decrease");
  it "should count descent only at datatypes without K" (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      (* At the type [X], [f] is smaller than [wrap f] only because matching
         [refl] identified [X] with [WOne]. *)
      let wrapped =
        {|
data WOne : Set
FOne : Set

data WOne where
  wrap : FOne → WOne
FOne = ⊥ → WOne

postulate iso : WOne ≡ FOne

noo : (X : Set) → (WOne ≡ X) → X → ⊥
noo .WOne refl (wrap f) = noo FOne iso f
|}
      in
      rejects ~options wrapped "termination checking failed for noo";
      accepts wrapped;
      accepts ~options
        {|
data Tree : Set where
  leaf : Tree
  node : (ℕ → Tree) → Tree

depth : Tree → ℕ
depth leaf = zero
depth (node branch) = suc (depth (branch zero))

sum : {A : Set} → (A → ℕ) → List A → ℕ
sum f [] = zero
sum f (x ∷ xs) = f x + sum f xs
|})
