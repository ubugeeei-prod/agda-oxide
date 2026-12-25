let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should generalize variables mentioned only inside do notation" (fun () ->
      accepts
        {|
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= f = nothing
just x >>= f = f x
_>>_ : {A B : Set} → Maybe A → Maybe B → Maybe B
m >> n = m >>= λ _ → n
variable
  m n : ℕ
bound : (do x ← just m ; just 1) ≡ just 1
bound = refl
sequenced : (do just n ; just 1) ≡ just 1
sequenced = refl
matched : (do (suc k) ← just (suc m) where zero → just 0
              just 1) ≡ just 1
matched = refl
lets : (do let k = 1
           just k) ≡ just 1
lets = refl
bound₃ : (do x ← just 3 ; just 1) ≡ just 1
bound₃ = bound {m = 3}
sequenced₂ : (do just 2 ; just 1) ≡ just 1
sequenced₂ = sequenced {n = 2}
matched₁ : (do (suc k) ← just 2 where zero → just 0
               just 1) ≡ just 1
matched₁ = matched {m = 1}
|});
  it "should generalize datatype parameters whose types use do notation"
    (fun () ->
      accepts
        {|
data Maybe (A : Set) : Set where
  nothing : Maybe A
  just : A → Maybe A
_>>=_ : {A B : Set} → Maybe A → (A → Maybe B) → Maybe B
nothing >>= f = nothing
just x >>= f = f x
_>>_ : {A B : Set} → Maybe A → Maybe B → Maybe B
m >> n = m >>= λ _ → n
variable
  m n : ℕ
data Bound (e : (do x ← just m ; just 1) ≡ just 1) : Set where
  mk : Bound e
data Then (e : (do just n ; just 1) ≡ just 1) : Set where
  mk : Then e
data Match (e : (do (suc k) ← just (suc m) where zero → just 0
                    just 1) ≡ just 1) : Set where
  mk : Match e
data Let (e : (do let k = m
                  just k) ≡ just m) : Set where
  mk : Let e
b : Bound {m = 2} refl
b = mk
t : Then {n = 2} refl
t = mk
c : Match {m = 2} refl
c = mk
l : Let {m = 2} refl
l = mk
|});
  it "should name a nested generalized parameter after its owner" (fun () ->
      let relation =
        {|
postulate
  Vec : ℕ → Set
  Rel : ∀ {n} → Vec n → Set → Set
variable
  n : ℕ
  xs : Vec n
|}
      in
      accepts
        (relation
       ^ {|
module M {A} (r : Rel xs A) where
  f : n ≡ n → n ≡ n
  f {n = n} proof = proof
postulate
  one : Vec 1
  r : Rel one ℕ
other : 5 ≡ 5
other = M.f r {n = 5} refl
|}
        );
      rejects
        (relation
       ^ {|
module M {A} (r : Rel xs A) (ys : Vec n) where
  f : n ≡ n → n ≡ n
  f {n = n} proof = proof
|}
        )
        "unexpected hidden argument pattern");
  it "should generalize what the type of a parameter leaves open" (fun () ->
      let source =
        {|
postulate
  Vec : ℕ → Set
  Even : ∀ {n} → Vec n → Set
  Rel : ∀ {n} {xs : Vec n} → Even xs → Set → Set
variable
  even : Even _
module M {A} (r : Rel even A) where
  f : A → A
  f x = x
postulate
  xs : Vec 1
  ys : Even xs
  r : Rel ys ℕ
|}
      in
      accepts (source ^ {|
applied : M.f r 3 ≡ 3
applied = refl
|});
      rejects (source ^ {|
applied : M.f r 3 ≡ 4
applied = refl
|}) "!=");
  it "should order the variables of a waiting application as written" (fun () ->
      let source signature patterns =
        Printf.sprintf
          {|module test where
open import Agda.Primitive using (Level)
open import Agda.Builtin.Nat using (Nat; _+_)
open import Agda.Builtin.Equality using (_≡_)
variable
  a : Level
  A : Set a
  f g x y _<_ : A
postulate
  Map : (Nat → Nat) → Nat → Set
  Operation : (Nat → Nat → Nat) → Nat → Set
t : %s → Set
t %s = Nat
|}
          signature patterns
      in
      let accepts signature patterns =
        accepts ~bare:true (source signature patterns)
      in
      let rejects signature patterns =
        rejects ~bare:true
          (source signature patterns)
          "unexpected hidden argument pattern"
      in
      (* Each application of [f] waits for the premise after it. *)
      let sum = "f (x + g y) ≡ f y → Map f x → Map g y" in
      accepts sum "{f = f} {x = x} {g = g} {y = y} p q r";
      rejects sum "{f = f} {g = g} {x = x} {y = y} p q r";
      let operator = "f (x < y) ≡ y → Map f x → Operation _<_ y" in
      accepts operator "{f = f} {x = x} {_<_ = _<_} {y = y} p q r";
      rejects operator "{f = f} {_<_ = _<_} {x = x} {y = y} p q r")
