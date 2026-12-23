let accepts, rejects = Source_cases.(accepts, rejects)

let sized, naturals, streams, invariant =
  Sizes_sources_test.(sized, naturals, streams, invariant)

let register it =
  it "should report a size metavariable without an upper bound" (fun () ->
      rejects ~options:sized
        (naturals
       ^ "pred : ∀ {i} → SNat (↑ i) → SNat i\n\
          pred zero = zero\n\
          pred (suc n) = n\n")
        "inconsistent upper bound");
  it "should reject a size constraint that a later solution contradicts"
    (fun () ->
      (* [j] is solved to [i] after [↑ j ≤ i] waits, as Agda also rejects. *)
      rejects ~options:sized
        (naturals
       ^ "postulate P : Size → Set\n\
          g : {j : Size} → SNat (↑ j) → P j → SNat (↑ j)\n\
          g n p = n\n\
          bad : (i : Size) → P i → SNat i → SNat i\n\
          bad i p n = g (suc n) p\n")
        "↑ i";
      accepts ~options:sized
        (naturals
       ^ "f : (i : Size) → SNat i → SNat ∞\n\
          f i n = suc {_} n\n\
          k : (i : Size) → (j : Size) → SNat j → SNat ∞\n\
          k i j n = f _ n\n"));
  it "should default a complete size cluster beside a pending signature"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Size
postulate get : {i : Size} {j : Size< i} → ℕ
mutual
  f : ℕ
  g : ∀ {i} → Size< i → ℕ
  f = get
  g _ = zero
|}
      in
      accepts ~options:sized source;
      rejects ~options:sized
        {|
open import Agda.Builtin.Size
postulate get : {i : Size} {j : Size< i} → ℕ
mutual
  f : (i : Size) → ℕ
  g : ∀ {i} → Size< i → ℕ
  f i = get {i}
  g _ = zero
|}
        "Cannot solve size constraints");
  it "should default sizes from comparisons in sibling field contexts"
    (fun () ->
      accepts ~options:sized
        (streams
       ^ {|record Ops (F : Set → Set) : Set₁ where
  field
    extract : {A : Set} → F A → A
    extend : {A B : Set} → (F A → B) → F A → F B

postulate
  extendStream : {A B : Set} {i j k : Size} →
    (Stream i A → B) → Stream j A → Stream k B

ops : Ops (λ A → Stream _ A)
ops = record { extract = hd ; extend = extendStream }
|}
        ));
  it "should solve the inferred size of a generalized thunk" (fun () ->
      let options =
        "{-# OPTIONS --sized-types --erasure --no-projection-like #-}\n"
      in
      let delay =
        {|open import Agda.Builtin.Size
record Thunk (F : @0 Size → Set) (@0 i : Size) : Set where
  coinductive
  field force : {@0 j : Size< i} → F j
open Thunk
private variable
  a : Set
  y : a
  @0 i : Size
data Delay (a : Set) (@0 i : Size) : Set where
  now : a → Delay a i
  later : Thunk (Delay a) i → Delay a i
data HasResult (x : a) : Delay a i → Set where
  now : HasResult x (now x)
|}
      in
      accepts ~options
        (delay
       ^ {|  later : HasResult x (y .force) → HasResult x (later y)
runDelay : {@0 x : a} (y : Delay a ∞) → @0 HasResult x y → a
runDelay (now x) now = x
runDelay (later y) (later p) = runDelay (y .force) p
|}
        );
      (* With a written size the thunk must work for every i. *)
      rejects ~options
        (delay
       ^ {|  later : {y : Thunk (Delay a) i} → HasResult x (y .force) → HasResult x (later y)
|}
        )
        "unsolved constraint");
  it "should default signature sizes before checking top-level clauses"
    (fun () ->
      accepts ~options:sized (invariant ^ "f : P _ → P ∞\nf x = x\n");
      rejects ~options:sized
        (invariant ^ "f : (i : Size) → P _ → P i\nf i x = x\n")
        "P ∞ !=< P i";
      rejects ~options:sized
        (invariant ^ "f : (i : Size) → P i → P _\nf i x = x\n")
        "P i !=< P ∞";
      accepts ~options:sized
        (invariant
       ^ {|w : (i : Size) → P i → P i
w i x = aux x where
  aux : P _ → P i
  aux y = y
|}
        ))
