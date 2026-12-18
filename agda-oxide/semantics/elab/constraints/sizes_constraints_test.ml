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
  it "should ignore solved level arguments when computing size polarity"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Size
open import Agda.Primitive
private variable
  a : Level
  A : Set a
  i : Size
mutual
  data D (A : Set a) (i : Size) : Set a where
    nil : D A i
    step : A → Delay A i → D A i
  record Delay (A : Set a) (i : Size) : Set a where
    coinductive
    field force : {j : Size< i} → D A j
open Delay
|}
      in
      accepts ~options:sized
        (source
       ^ {|
cons : A → D A i → D A i
cons x xs = step x λ { .force → xs }
|});
      rejects ~options:sized
        (source ^ {|
bad : ∀ {j : Size< i} → D A j → D A i
bad xs = xs
|})
        "!=<");
  it "should compare successors of infinity under a neutral application"
    (fun () ->
      let source = {|
open import Agda.Builtin.Size
postulate f : Size → ℕ
|} in
      accepts ~options:sized
        (source
       ^ {|
left : f (↑ ∞) ≡ f ∞
left = refl
right : f ∞ ≡ f (↑ (↑ ∞))
right = refl
|}
        );
      rejects ~options:sized
        (source ^ {|
bad : (i : Size) → f (↑ i) ≡ f ∞
bad i = refl
|})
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
  it "should ensure that size subtyping only goes up" (fun () ->
      accepts ~options:sized
        (naturals
       ^ "grow : {i : Size} → SNat i → SNat (↑ i)\n\
          grow n = n\n\
          forget : {i : Size} → SNat i → SNat ∞\n\
          forget n = n\n");
      rejects ~options:sized
        (naturals ^ "shrink : {i : Size} → SNat (↑ i) → SNat i\nshrink n = n\n")
        "!=<";
      (* A bounded size is below its bound, and a size coerces to a
         bounded size type by its value. *)
      accepts ~options:sized
        (naturals
       ^ "f : (i : Size) (j : Size< i) → SNat j → SNat i\n\
          f i j n = n\n\
          h : (i : Size) → Size< (↑ i)\n\
          h i = i\n");
      rejects ~options:sized
        (naturals ^ "below : (i : Size) → Size< i\nbelow i = i\n")
        "!=<");
  it "should require a bounded size lambda domain to be inhabited" (fun () ->
      let preamble =
        "open import Agda.Builtin.Size\npostulate f : Size → Size\n"
      in
      List.iter
        (fun bound ->
          rejects ~options:sized
            (preamble ^ "bad : (i : Size) → Size< (" ^ bound ^ ") → Size\n"
           ^ "bad i = λ j → j\n")
            "Possibly empty type of sizes")
        [ "i"; "f i"; "i ⊔ˢ ∞" ];
      accepts ~options:sized
        (preamble
       ^ {|successor : (i : Size) → Size< (↑ (f i)) → Size
successor i = λ j → j
infinite : Size< ∞ → Size
infinite = λ j → j
clause : (i : Size) → Size< i → Size
clause i j = j
extended : (i : Size) → Size< i → Size
extended i = λ where j → j
omitted : (i : Size) → {j : Size< i} → Size
omitted i = ∞
|}
        ));
  it "should account for transitive size bounds and successor offsets"
    (fun () ->
      let body tail =
        "open import Agda.Builtin.Size\n"
        ^ "test : (i : Size) (j : Size< (↑ ↑ i)) (k : Size< j) " ^ tail ^ "\n"
      in
      rejects ~options:sized
        (body "→ Size< i → Size\ntest i j k = λ m → m")
        "Possibly empty type of sizes: Size< i";
      accepts ~options:sized
        (body "(l : Size< k) → Size< i → Size\ntest i j k l = λ m → m"));
  it "should recheck a lambda domain after later operands solve its bound"
    (fun () ->
      let preamble =
        {|open import Agda.Builtin.Size
postulate
  W : Size → Set
  choose : {i : Size} → (Size< i → Size) → W i → Set
|}
      in
      accepts ~options:sized
        (preamble ^ "good : W ∞ → Set\ngood w = choose (λ j → j) w\n");
      rejects ~options:sized
        (preamble
       ^ "bad : (i : Size) → W i → Set\nbad i w = choose (λ j → j) w\n")
        "Possibly empty type of sizes: Size< i");
  it "should wait for a definition that determines a lambda domain" (fun () ->
      accepts ~options:sized
        {|open import Agda.Builtin.Size
open import Agda.Builtin.Bool
open import Agda.Builtin.Unit

F : Bool → Set
g : F true → F true
g = λ x → x
F true = ⊤
F false = ⊤
|});
  it "should ensure that a coinductive size index is contravariant" (fun () ->
      accepts ~options:sized
        (streams
       ^ "g : {A : Set} → Stream ∞ A → (i : Size) → Stream i A\ng s i = s\n");
      rejects ~options:sized
        (streams
       ^ "g : {A : Set} (i : Size) → Stream i A → Stream ∞ A\ng i s = s\n")
        "!=<");
  it "should compute both polarities of an inferred size parameter" (fun () ->
      let coerce fields direction =
        thunks ^ "data D (A : Set) i : Set where\n  step : " ^ fields
        ^ " → D A i\ncoerce : ∀ {A} (i : Size) (j : Size< i) → " ^ direction
        ^ "\ncoerce i j p = p\n"
      in
      let down = "D A i → D A j" and up = "D A j → D A i" in
      let delayed = coerce "A → Thunk (D A) i" in
      accepts ~options:sized (delayed down);
      rejects ~options:sized (delayed up) "!=<";
      let bounded = coerce "Size< i" in
      accepts ~options:sized (bounded up);
      rejects ~options:sized (bounded down) "!=<";
      let mixed = coerce "Size< i → Thunk (D A) i" in
      rejects ~options:sized (mixed down) "!=<";
      rejects ~options:sized (mixed up) "!=<");
  it "should preserve dependencies on an inferred size parameter" (fun () ->
      rejects ~options:sized
        {|open import Agda.Builtin.Size
data D i (k : Size< i) : Set where
  step : Size< k → D i k
coerce : (i : Size) (k : Size< i) → D i k → D ∞ k
coerce i k p = p
|}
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
        ));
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
  it "should compare sizes by their maximum views, as Agda does" (fun () ->
      accepts ~options:sized (postulated ^ "g : P (↑ ∞) → P ∞\ng p = p\n");
      accepts ~options:sized
        (postulated
       ^ "g : (i j : Size) → P (i ⊔ˢ j) → P (j ⊔ˢ i)\ng i j p = p\n");
      rejects ~options:sized
        (postulated ^ "g : (i : Size) → P i → P ∞\ng i p = p\n")
        "!=<";
      rejects ~options:sized
        (postulated ^ "g : (i : Size) → P ∞ → P i\ng i p = p\n")
        "!=<";
      rejects ~options:sized
        (postulated ^ "g : (i : Size) → P ∞ → P (f i)\ng i p = p\n")
        "!=<";
      accepts ~options:sized
        (postulated ^ "g : (i : Size) → P (i ⊔ˢ (↑ i)) → P (↑ i)\ng i p = p\n");
      accepts ~options:sized
        (postulated ^ "g : (i : Size) → P (i ⊔ˢ ∞) → P ∞\ng i p = p\n");
      accepts ~options:sized
        (naturals ^ "g : (i j : Size) → SNat i → SNat (i ⊔ˢ j)\ng i j n = n\n");
      accepts ~options:sized
        (naturals
       ^ "g : (i j : Size) → SNat ((↑ i) ⊔ˢ i) → SNat (↑ i)\ng i j n = n\n");
      (* A view drops the smaller view of the same variable wherever it
         stands among others. Pinned Agda 2.8.0 accepts these and rejects
         the two below them with unsolved size constraints. *)
      List.iter
        (fun (left, right) ->
          accepts ~options:sized
            (postulated ^ "g : (i j k : Size) → P (" ^ left ^ ") → P (" ^ right
           ^ ")\ng i j k p = p\n"))
        [
          ("(i ⊔ˢ j) ⊔ˢ (↑ i)", "j ⊔ˢ (↑ i)");
          ("((↑ i) ⊔ˢ j) ⊔ˢ i", "(↑ i) ⊔ˢ j");
          ("i ⊔ˢ (j ⊔ˢ (↑ i))", "j ⊔ˢ (↑ i)");
        ];
      accepts ~options:sized
        (naturals
       ^ "g : (i j k : Size) → SNat ((i ⊔ˢ k) ⊔ˢ j) →\n\
         \  SNat ((j ⊔ˢ (↑ i)) ⊔ˢ k)\n\
          g i j k n = n\n");
      rejects ~options:sized
        (postulated
       ^ "g : (i j : Size) → P ((↑ i) ⊔ˢ j) → P (i ⊔ˢ j)\ng i j p = p\n")
        "Cannot solve size constraints: ↑ i =< i ⊔ˢ j";
      rejects ~options:sized
        (naturals
       ^ "g : (i j : Size) → SNat ((↑ i) ⊔ˢ j) → SNat (i ⊔ˢ j)\ng i j n = n\n")
        "Cannot solve size constraints: ↑ i =< i ⊔ˢ j");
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
  it "should ensure that function domains are contravariant" (fun () ->
      accepts ~options:sized
        (naturals
       ^ "g : (i : Size) → (SNat ∞ → SNat ∞) → SNat i → SNat ∞\ng i h = h\n");
      rejects ~options:sized
        (naturals
       ^ "g : (i : Size) → (SNat i → SNat ∞) → SNat ∞ → SNat ∞\ng i h = h\n")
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
      rejects ~options (general ^ "bad : D (↑ i) → D i\nbad x = x\n") "!=<");
  it "should follow positive type parameters inside sized constructor fields"
    (fun () ->
      let family field =
        "open import Agda.Builtin.Size\n\
         open import Agda.Builtin.Sigma\n\
         data D : Size → Set where\n\
        \  c : ∀ {i} → Σ Bool (λ _ → " ^ field
        ^ ") → D (↑ i)\nup : ∀ {i} → D i → D (↑ i)\nup d = d\n"
      in
      accepts ~options:sized (family "Bool → D i");
      rejects ~options:sized (family "Size< i → Bool") "!=<")
