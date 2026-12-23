let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  (* Sized cases agree with pinned Agda 2.8.0. A variable of type [Size< i]
     is below [i] only where Agda's [usableSizeVars] admits it. *)
  let sized = "{-# OPTIONS --sized-types #-}\n" in
  let unguarded = "{-# OPTIONS --sized-types --no-guardedness #-}\n" in
  let size = "open import Agda.Builtin.Size\n" in
  let accessible =
    size
    ^ {|data Acc (i : Size) : Set where
  acc : ((j : Size< i) → Acc j) → Acc i
|}
  in
  let unit = "record ⊤ : Set where\n" in
  let below declaration =
    size ^ unit ^ declaration
    ^ {|
postulate
  any : ∀ i → Below i
f : ∀ i → Below i → ⊤
f i (below j) = f j (any j)
|}
  in
  let thunk =
    {|record S (i : Size) : Set where
  coinductive
  field force : ∀ {j : Size< i} → S j
open S
|}
  in
  let successors =
    size
    ^ {|data Nat : Size → Set where
  zero : ∀ {i} → Nat (↑ i)
  suc : ∀ {i} → Nat i → Nat (↑ i)
postulate
  any : ∀ i → Nat i
|}
  in
  it "should not count a plain size argument below its bound" (fun () ->
      rejects ~options:sized
        (accessible
       ^ {|wf : ∀ i → (j : Size< i) → Acc j
wf i j = acc (wf j)
stuck : Acc ∞ → ⊥
stuck (acc f) = stuck (f ∞)
absurd : ⊥
absurd = stuck (wf (↑ ∞) ∞)
|}
        )
        "termination checking failed for wf";
      rejects ~options:sized
        (accessible
       ^ {|wf : ∀ i → (j : Size< i) → Acc j
wf i j = acc go
  where
  go : (k : Size< j) → Acc k
  go k = wf j k
|}
        )
        "termination checking failed for wf");
  it "should read the sizes of a clause with literal and equality patterns"
    (fun () ->
      (* [refl]'s target index is its parameter, which aliases no field,
         and the literal column binds nothing. *)
      accepts ~options:sized
        (below
           "data Below (i : Size) : Set where\n  below : Size< i → Below i\n"
        ^ {|g : (n : ℕ) → n ≡ n → ∀ i → Below i → ⊤
g 0 refl i (below j) = g 0 refl j (any j)
g (suc n) refl i b = g n refl i b
|}
        ));
  it "should count a size bound by a constructor pattern below its bound"
    (fun () ->
      accepts ~options:sized
        (size
       ^ {|data Nat (i : Size) : Set where
  zero : Nat i
  suc : (j : Size< i) → Nat j → Nat i
postulate
  sub : ∀ i → Nat i → Nat ∞ → Nat i
div : ∀ i → Nat i → Nat ∞ → Nat i
div i zero m = zero
div i (suc j n) m = suc j (div j (sub j n m) m)
|}
        );
      (* The index of the constructor's target identifies its field with
         the matched variable's index. *)
      accepts ~options:sized
        (size
       ^ {|data Nat : Size → Set where
  zero : ∀ {i} → Nat i
  suc : ∀ {i} (j : Size< i) → Nat j → Nat i
postulate
  sub : ∀ {i} → Nat i → Nat ∞ → Nat i
div : ∀ i → Nat i → Nat ∞ → Nat i
div i zero m = zero
div i (suc j n) m = suc j (div j (sub n m) m)
|}
        );
      accepts ~options:sized
        (below
           "data Below (i : Size) : Set where\n  below : Size< i → Below i\n");
      accepts ~options:sized
        (below
           "record Below (i : Size) : Set where\n\
           \  inductive\n\
           \  no-eta-equality\n\
           \  pattern\n\
           \  constructor below\n\
           \  field j : Size< i\n");
      (* A record with eta, or one not declared inductive, may be
         coinductive for all Agda knows. *)
      rejects ~options:sized
        (below
           "record Below (i : Size) : Set where\n\
           \  constructor below\n\
           \  field j : Size< i\n")
        "termination checking failed for f";
      rejects ~options:sized
        (below
           "record Below (i : Size) : Set where\n\
           \  no-eta-equality\n\
           \  pattern\n\
           \  constructor below\n\
           \  field j : Size< i\n")
        "termination checking failed for f");
  it "should count sizes after a coinductive projection only" (fun () ->
      (* The clause is eta-expanded over [(k : Size< j) → S k]. *)
      accepts ~options:unguarded
        (size
       ^ {|record S (i : Size) : Set where
  coinductive
  field force : (k : Size< i) → S k
open S
f : ∀ i → (j : Size< i) → S j
f i j .force = f j
|}
        );
      rejects ~options:sized
        (size
       ^ {|record R (i : Size) : Set where
  inductive
  no-eta-equality
  field out : (j : Size< i) → R j
open R
f : ∀ i → R i
f i .out j = f j
|}
        )
        "termination checking failed for f-out";
      (* A column without structural descent under --without-K still offers
         its variable. *)
      accepts
        ~options:"{-# OPTIONS --sized-types --without-K --no-guardedness #-}\n"
        (size
       ^ {|record S (i : Size) : Set₁ where
  coinductive
  field force : (A : Set) → {j : Size< i} → S j
open S
f : ∀ i → S i
f i .force A {j} = f j
|}
        ));
  it "should not see a size variable below a dot pattern" (fun () ->
      rejects ~options:unguarded
        (size ^ thunk
       ^ {|data D : Size → Set where
  c : D ∞
  d : ∀ {i} → D i
g : ∀ i → D i → S i
g .∞ c .force {j} = g j d
g i d .force {j} = g j d
|}
        )
        "termination checking failed for g-force";
      accepts ~options:unguarded
        (size ^ thunk
       ^ {|data D : Size → Set where
  d : ∀ {i} → D i
g : ∀ i → D i → S i
g i d .force {j} = g j d
|}
        ));
  it "should let a size successor cancel an increase" (fun () ->
      (* [j : Size< ↑ k] is below the pattern [↑ k], but only as large as
         [k]. *)
      accepts ~options:unguarded
        (successors ^ thunk
       ^ {|f : ∀ i → Nat i → S i
f .(↑ k) (zero {k}) .force {j} = f j (any j)
f .(↑ k) (suc {k} n) .force {j} = f k n
|}
        );
      rejects ~options:unguarded
        (successors ^ thunk
       ^ {|g : ∀ k → Nat (↑ k) → S (↑ k)
g k n .force {j} = g j (any (↑ j))
|})
        "termination checking failed for g-force")
