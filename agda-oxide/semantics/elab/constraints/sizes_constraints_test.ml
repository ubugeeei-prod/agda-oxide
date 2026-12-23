let accepts, rejects = Source_cases.(accepts, rejects)

let sized, naturals, streams, postulated, thunks, invariant =
  Sizes_sources_test.(sized, naturals, streams, postulated, thunks, invariant)

let register it =
  it "should solve a sealed local signature beside pending size comparisons"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Size
open import Agda.Builtin.Equality
record Stream (i : Size) : Set where
  coinductive
  field
    force : {j : Size< i} → Stream j
open Stream
opaque
  test : {i : Size} (x : Stream i) → Set
  test {i} x = T
    where
    T : Set
    T = ∀ {j : Size< i} → x .force {j} ≡ x .force
|}
      in
      accepts ~options:sized
        (source
       ^ {|
    equal : ∀ {j : Size< i} → x .force {j} ≡ x .force
    equal = refl
|}
        );
      rejects ~options:sized
        (source
       ^ {|
    equal : ∀ {j : Size< i} → x .force {j} ≡ x .force {i}
    equal = refl
|}
        )
        "Size< i");
  it "should relate sizes as the size constraint model does" (fun () ->
      (* [SizeConstraints] in unify.agda (decision 0527): ∞ < ∞ holds,
         i < ↑ i holds, and i < i does not, since a size variable may be
         finite. Pinned Agda 2.8.0 gives the same answers. *)
      let sizes = "open import Agda.Builtin.Size\n" in
      accepts ~options:sized
        (sizes
       ^ "below : Size< ∞\n\
          below = ∞\n\
          smaller : (i : Size) → Size< (↑ i)\n\
          smaller i = i\n");
      accepts ~options:sized (naturals ^ "two : SNat _\ntwo = suc (suc zero)\n");
      rejects ~options:sized
        (sizes ^ "self : (i : Size) → Size< i\nself i = i\n")
        "Size< i";
      rejects ~options:sized
        (naturals ^ "loop : ∀ {i} → SNat i → SNat ∞\nloop x = suc (loop x)\n")
        "termination checking failed";
      (* A plain argument j : Size< i may be ∞ where i is ([descends-forever]),
         so its bound is no decrease. *)
      rejects ~options:sized
        (sizes
       ^ "data Acc (i : Size) : Set where\n\
         \  acc : ((j : Size< i) → Acc j) → Acc i\n\
          wf : ∀ i → (j : Size< i) → Acc j\n\
          wf i j = acc (wf j)\n")
        "termination checking failed for wf";
      (* A size that a constructor pattern binds names a subterm
         ([values-accessible]): div recurses on minus n m, whose size is
         that of n. *)
      accepts ~options:sized
        (naturals
       ^ {|minus : ∀ {i} → SNat i → SNat ∞ → SNat i
minus zero m = zero
minus n zero = n
minus (suc n) (suc m) = minus n m
div : ∀ {i} → SNat i → SNat ∞ → SNat i
div zero m = zero
div (suc n) m = suc (div (minus n m) m)
|}
        ));
  it "should ensure that the size builtins need --sized-types" (fun () ->
      rejects "{-# BUILTIN SIZEUNIV SizeUniv #-}\n" "--sized-types needed";
      rejects "open import Agda.Builtin.Size\n" "InfectiveImport";
      accepts ~options:sized
        "open import Agda.Builtin.Size\nu : SizeUniv\nu = Size\n";
      rejects ~options:sized
        "open import Agda.Builtin.Size\ndata D : SizeUniv where\n"
        "does not admit data");
  it "should preserve written size bounds during constructor generalization"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Size
private variable i : Size
|}
      in
      accepts ~options:sized
        (source
       ^ {|
postulate P : Size< ∞ → Set
data D : Set where
  d : P i → D
|});
      accepts ~options:sized
        (source
       ^ {|
postulate P : (j : Size) → Size< (↑ j) → Set
data D : Set where
  d : P i i → D
mk : (j : Size) → P j j → D
mk j = d {j}
|}
        );
      rejects ~options:sized
        (source
       ^ {|
postulate P : (j : Size) → Size< j → Set
data D : Set where
  d : P i i → D
|}
        )
        "!=<");
  it "should use the enclosing result to bound a copattern clause" (fun () ->
      let chain result =
        {|
open import Agda.Builtin.Size
mutual
  data R (i : Size) (x y : ℕ) : Set where
    step : Delay i x y → R i x y
  record Delay (i : Size) (x y : ℕ) : Set where
    coinductive
    field force : {j : Size< i} → R j x y
open Delay
postulate
  chain : ∀ {i} m {n o} → R i n o → R i m n → R i m o
  done : ∀ {i} x → R i x x
f : ∀ {i x} → R i x x → R |}
        ^ result
        ^ {| x x
f {x = x} (step p) = chain x (done x) (step λ { .force → f (force p) })
|}
      in
      accepts ~options:sized (chain "i");
      rejects ~options:sized (chain "∞") "Cannot solve size constraints");
  it "should reject postulated sizes in a context with module parameters"
    (fun () ->
      let preamble =
        "open import Agda.Builtin.Size\nS : SizeUniv\nS = Size\n"
      in
      List.iter
        (fun type_ ->
          rejects ~options:sized
            (preamble ^ "module M (A : Set) where\n  postulate i : " ^ type_
           ^ "\n")
            "cannot postulate a size in a parameterized module")
        [ "Size"; "Size< ∞"; "A → Size"; "S" ];
      accepts ~options:sized
        (preamble
       ^ {|module Closed where
  postulate i : Size
module M (A : Set) where
  postulate F : Size → Set
  i : Size
  i = ∞
|}
        ));
  it "should ensure that a coinductive size index is contravariant" (fun () ->
      accepts ~options:sized
        (streams
       ^ "g : {A : Set} → Stream ∞ A → (i : Size) → Stream i A\ng s i = s\n");
      rejects ~options:sized
        (streams
       ^ "g : {A : Set} (i : Size) → Stream i A → Stream ∞ A\ng i s = s\n")
        "!=<");
  it "should ensure that size metavariables are solved by the solver" (fun () ->
      (* The arguments of [node] are solved from the subtrees. *)
      accepts ~options:sized
        {|open import Agda.Builtin.Size
data Tree : Size → Set where
  leaf : {i : Size} → Tree (↑ i)
  node : {i j : Size} → Tree i → Tree j → Tree (↑ (i ⊔ˢ j))
swap : {i j : Size} → Tree i → Tree j → Tree (↑ (i ⊔ˢ j))
swap l r = node r l
|};
      rejects ~options:sized
        (naturals
       ^ "f : {i : Size} → SNat i → SNat ∞\n\
          f zero = zero\n\
          f (suc {i} m) = f {i} zero\n")
        "Cannot solve size constraints");
  it "should distinguish bounded sizes from unrelated signature holes"
    (fun () ->
      rejects ~options:sized
        (invariant
       ^ {|postulate Q : (i : Size) → Size< (↑ i) → Set
f : (i : Size) → Q i _ → P _ → P i
f i q x = x
|}
        )
        "P ∞ !=< P i";
      rejects ~options:sized
        (invariant
       ^ {|postulate Q : (i : Size) → Size< i → Set
f : (i j : Size) → Q (i ⊔ˢ j) _ → P i → P i
f i j q x = x
|}
        )
        "Cannot solve size constraints");
  it "should ensure that sizes decrease for termination" (fun () ->
      accepts ~options:sized
        (naturals
       ^ "monus : {i : Size} → SNat i → SNat ∞ → SNat i\n\
          monus zero _ = zero\n\
          monus (suc m) zero = suc m\n\
          monus (suc m) (suc n) = monus m n\n\
          div : {i : Size} → SNat i → SNat ∞ → SNat i\n\
          div zero _ = zero\n\
          div (suc m) n = suc (div (monus m n) n)\n");
      rejects ~options:sized
        (naturals
       ^ "bad : {i : Size} → SNat i → SNat ∞\nbad {i} n = bad {i} n\n")
        "termination";
      (* A corecursive call at a smaller size is productive. *)
      accepts ~options:sized
        (streams
       ^ "repeat : {i : Size} {A : Set} → A → Stream i A\n\
          hd (repeat a) = a\n\
          tl (repeat a) = repeat a\n");
      rejects ~options:sized
        (streams
       ^ "bad : {i : Size} {A : Set} → A → Stream i A\n\
          hd (bad a) = a\n\
          tl (bad {i} a) = bad {i} a\n")
        "termination");
  it "should ensure that a bounded size is below its bound" (fun () ->
      accepts ~options:sized
        (naturals
       ^ "g : (i : Size) (j : Size< i) → SNat (↑ j) → SNat i\ng i j n = n\n");
      rejects ~options:sized
        (naturals
       ^ "g : (i : Size) (j : Size< i) → SNat (↑ ↑ j) → SNat i\ng i j n = n\n")
        "!=<";
      accepts ~options:sized
        (naturals
       ^ "g : (i : Size) (j : Size< i) (k : Size< j) → SNat k → SNat i\n\
          g i j k n = n\n");
      accepts ~options:sized
        (naturals ^ "g : (i : Size) (j : Size< i) → Size< (↑ i)\ng i j = j\n");
      rejects ~options:sized
        (naturals
       ^ "g : (i : Size) → (Size< i → SNat ∞) → Size< (↑ i) → SNat ∞\n\
          g i h k = h k\n")
        "!=<";
      accepts ~options:sized (naturals ^ "g : Size → Size< ∞\ng i = i\n");
      rejects ~options:sized
        (postulated ^ "g : (i : Size) → Size< (↑ (f i))\ng i = f i\n")
        "!=<";
      rejects ~options:sized
        (naturals
       ^ "g : (i : Size) → SNat ∞\n\
          h : (i : Size) (j : Size< i) → SNat ∞\n\
          g i = h i i\n\
          h i j = g j\n")
        "!=<");
  it "should solve signature sizes before matching indexed constructors"
    (fun () ->
      let options = "{-# OPTIONS --sized-types --cubical-compatible #-}\n" in
      let family =
        {|open import Agda.Builtin.Size
data D : Size → Set where
  c : ∀ {k} → Bool → D k → D (↑ k)
|}
      in
      let test variables =
        "test : ∀ " ^ variables ^ " → c x s ≡ c y t → x ≡ y\ntest refl = refl\n"
      in
      accepts ~options (family ^ test "{i} {x y : Bool} {s t : D i}");
      let general = family ^ "variable i j : Size\n" in
      accepts ~options (general ^ test "{x y : Bool} {s : D i} {t}");
      (* Both endpoints at the smaller type leave no variable that can
         be solved at the generalized constructor field's size ∞. *)
      rejects ~options
        (general ^ test "{x y : Bool} {s t : D i}")
        "cannot decide whether the constructor refl applies";
      rejects ~options (general ^ "bad : D i → D j\nbad x = x\n") "!=<";
      rejects ~options (general ^ "bad : D (↑ i) → D i\nbad x = x\n") "!=<")
