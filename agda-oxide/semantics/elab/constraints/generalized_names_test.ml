let accepts = Source_cases.accepts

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
|})
