let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "sizes" @@ fun it ->
  let sized = "{-# OPTIONS --sized-types #-}\n" in
  let naturals =
    {|open import Agda.Builtin.Size
data SNat : Size → Set where
  zero : {i : Size} → SNat (↑ i)
  suc  : {i : Size} → SNat i → SNat (↑ i)
|}
  in
  let streams =
    {|open import Agda.Builtin.Size
record Stream (i : Size) (A : Set) : Set where
  coinductive
  field
    hd : A
    tl : {j : Size< i} → Stream j A
open Stream
|}
  in
  let postulated =
    {|open import Agda.Builtin.Size
postulate
  P : Size → Set
  f : Size → Size
|}
  in
  let thunks =
    {|open import Agda.Builtin.Size
record Thunk (F : Size → Set) (i : Size) : Set where
  coinductive
  field force : {j : Size< i} → F j
open Thunk
data Conat (i : Size) : Set where
  zero : Conat i
  suc  : Thunk Conat i → Conat i
|}
  in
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
  let invariant = "open import Agda.Builtin.Size\npostulate P : Size → Set\n" in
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
      rejects ~options:sized (family "Size< i → Bool") "!=<");
  it "should give polarities only to arguments that are sizes" (fun () ->
      accepts ~options:sized
        (naturals
       ^ "data D (i : Size) : Set where\n\
         \  c : D i\n\
          h : (i j : Size) → D i → D j\n\
          h i j d = d\n");
      accepts ~options:sized
        (naturals
       ^ "data D (i : Size) (k : Size< i) : Set where\n\
         \  c : D i k\n\
          h : (i : Size) (k : Size< i) → D i k → D ∞ k\n\
          h i k d = d\n");
      rejects ~options:sized
        (naturals
       ^ "data D : Size → Set where\n\
         \  c : (i : Size) → (Size< i → SNat ∞) → D (↑ i)\n\
          h : (i : Size) → D i → D ∞\n\
          h i d = d\n")
        "!=<";
      rejects ~options:sized
        (naturals
       ^ "data D : Size → Set where\n\
         \  c : (i : Size) → SNat i → D (i ⊔ˢ i)\n\
          h : (i : Size) → D i → D ∞\n\
          h i d = d\n")
        "!=<";
      (* A type met again in its own mutual block counts as invariant: a
         deliberate deviation that rejects what Agda accepts. *)
      rejects ~options:sized
        (naturals
       ^ "data A (i : Size) : Set\n\
          data B (i : Size) : Set\n\
          data A i where\n\
         \  a : B i → A i\n\
         \  a0 : A i\n\
          data B i where\n\
         \  b : A i → B i\n\
          h : (i : Size) → A i → A ∞\n\
          h i x = x\n")
        "!=<";
      accepts ~options:sized
        (naturals
       ^ "data D (i : Size) : Set where\n\
         \  c : (SNat i → SNat ∞) → D i\n\
          h : (i : Size) → D ∞ → D i\n\
          h i d = d\n");
      rejects ~options:sized
        (naturals
       ^ "data D (F : Size → Set) (i : Size) : Set where\n\
         \  c : F i → D F i\n\
          h : (i : Size) → D SNat i → D SNat ∞\n\
          h i d = d\n")
        "!=<");
  it "should ensure that thunks of sizes are productive" (fun () ->
      accepts ~options:sized
        (thunks
       ^ "_⊕_ : {i : Size} → Conat i → Conat i → Conat i\n\
          zero ⊕ n = n\n\
          suc m ⊕ n = suc λ where .force → m .force ⊕ n\n");
      rejects ~options:sized
        (thunks
       ^ "bad : {i : Size} → Conat i\n\
          bad {i} = suc λ where .force {j} → bad {i}\n")
        "termination checking failed";
      accepts ~options:sized
        (thunks
       ^ "data Fin : Conat ∞ → Set where\n\
         \  zero : Fin zero\n\
         \  suc : ∀ {n} → Fin (n .force) → Fin (suc n)\n");
      accepts ~options:sized
        (streams
       ^ "map : {i : Size} {A B : Set} → (A → B) → Stream i A → Stream i B\n\
          hd (map f s) = f (hd s)\n\
          tl (map f s) = map f (tl s)\n");
      accepts ~options:sized
        (streams
       ^ "repeat : {i : Size} {A : Set} → A → Stream i A\n\
          hd (repeat a) = a\n\
          tl (repeat {i} a) {j} = repeat {j} a\n"));
  it "should ensure that a larger size is no decrease" (fun () ->
      rejects ~options:sized
        (naturals ^ "g : (i : Size) → SNat i → SNat ∞\ng i n = g (↑ i) n\n")
        "termination checking failed";
      accepts ~options:sized
        (naturals
       ^ "g : (i : Size) → SNat i → SNat ∞\n\
          g .(↑ i) (zero {i}) = zero\n\
          g .(↑ ↑ i) (suc {.(↑ i)} (suc {i} n)) = g (↑ i) (suc n)\n\
          g .(↑ ↑ i) (suc {.(↑ i)} (zero {i})) = zero\n"));
  it "should ensure that open sizes and sorts are settled" (fun () ->
      accepts ~options:sized
        (naturals ^ "g : SNat ∞\ng = h where\n  h : SNat ∞\n  h = zero\n");
      rejects ~options:sized
        (naturals
       ^ "g : (i : Size) (j k : Size< i) → SNat j → SNat k → SNat i\n\
          g i j k m n = suc′ m n where\n\
         \  suc′ : {l : Size} → SNat l → SNat l → SNat (↑ l)\n\
         \  suc′ a b = suc a\n")
        "Cannot solve size constraints";
      accepts ~options:sized
        (naturals
       ^ "All : (Size → Set) → Set\n\
          All F = ∀ {i} → F i\n\
          x : All SNat → SNat ∞\n\
          x a = a\n");
      accepts ~options:sized (naturals ^ "T : Set → SizeUniv\nT A = Size\n"));
  it "should ensure that a size the solver does not understand waits" (fun () ->
      rejects ~options:sized
        (postulated
       ^ "postulate Q : Size → Set\ng : (i : Size) → P i → Q i\ng i p = p\n")
        "!=<";
      (* [↑ i ≤ f i] and [↑ j ≤ f i] stay unsolved, as in Agda. *)
      rejects ~options:sized
        (postulated ^ "g : (i : Size) → Size< (f i)\ng i = i\n")
        "Cannot solve size constraints";
      rejects ~options:sized
        (postulated ^ naturals
       ^ "h : (i : Size) (j : Size< (f i)) → SNat j → SNat (f i)\n\
          h i j n = suc n\n")
        "Cannot solve size constraints");
  it "should take the maximum with ∞ as ∞ and drop a smaller size" (fun () ->
      accepts ~options:sized
        "open import Agda.Builtin.Size\n\
         m1 : (i : Size) → Size< (↑ (i ⊔ˢ ∞))\n\
         m1 i = i\n\
         m2 : (i : Size) → Size< (↑ (∞ ⊔ˢ i))\n\
         m2 i = ∞\n\
         m3 : (i j : Size) → Size< (↑ ((↑ i) ⊔ˢ i))\n\
         m3 i j = i\n\
         m4 : (i j : Size) → Size< (↑ (i ⊔ˢ (↑ i)))\n\
         m4 i j = ↑ i\n\
         m5 : (i j : Size) → Size< (↑ ((i ⊔ˢ j) ⊔ˢ ∞))\n\
         m5 i j = j\n\
         m6 : (i j : Size) → Size< (↑ (∞ ⊔ˢ (i ⊔ˢ j)))\n\
         m6 i j = j\n";
      accepts ~options:sized
        (naturals
       ^ "k : (i : Size) → (j : Size< i) → SNat j → SNat ∞\n\
          k i j n = suc (suc n)\n\
          mx : (i j : Size) → SNat i → SNat (i ⊔ˢ j)\n\
          mx i j n = n\n\
          mx2 : (i j : Size) → SNat i → SNat j → SNat (↑ (i ⊔ˢ j))\n\
          mx2 i j n m = suc m\n"));
  it "should find a domain below ∞ or a successor inhabited" (fun () ->
      accepts ~options:sized
        (naturals
       ^ "apply∞ : (Size< ∞ → SNat ∞) → SNat ∞\n\
          apply∞ f = f ∞\n\
          c1 : SNat ∞\n\
          c1 = apply∞ (λ j → zero)\n\
          applyS : (i : Size) → (Size< (↑ i) → SNat ∞) → SNat ∞\n\
          applyS i f = f i\n\
          c2 : Size → SNat ∞\n\
          c2 i = applyS i (λ j → zero)\n"));
  it "should report a size metavariable without an upper bound" (fun () ->
      rejects ~options:sized
        (naturals
       ^ "pred : ∀ {i} → SNat (↑ i) → SNat i\n\
          pred zero = zero\n\
          pred (suc n) = n\n")
        "inconsistent upper bound");
  it "should find the polarity of a size through every kind of field" (fun () ->
      (* Projections, sorts, and redexes that do not mention the size. *)
      accepts ~options:sized
        "open import Agda.Builtin.Size\n\
         record R (i : Size) : Set₁ where\n\
        \  field T : Set\n\
         data D (i : Size) : Set₁ where\n\
        \  c : R.T (record { T = ℕ }) → Set → D i\n\
         up : ∀ {i} → D i → D (↑ i)\n\
         up x = x\n\
         data E (i : Size) : Set₁ where\n\
        \  e : ((λ (X : Set) → X) ℕ) → E i\n\
         upE : ∀ {i} → E i → E (↑ i)\n\
         upE x = x\n";
      (* A bound of a function domain occurs contravariantly. *)
      rejects ~options:sized
        "open import Agda.Builtin.Size\n\
         data D (i : Size) : Set where\n\
        \  c : (Size< i → ℕ) → D i\n\
         up : ∀ {i} → D i → D (↑ i)\n\
         up x = x\n"
        "!=<";
      accepts ~options:sized
        "open import Agda.Builtin.Size\n\
         data D (i : Size) : Set where\n\
        \  c : ((j : Size< i) → Size< j → ℕ) → D i\n\
         dn : ∀ {i} → D (↑ i) → D i\n\
         dn x = x\n");
  let sized_data fields = "open import Agda.Builtin.Size\n" ^ fields in
  let up = "up : ∀ {i} → D i → D (↑ i)\nup x = x\n" in
  let down = "dn : ∀ {i} → D (↑ i) → D i\ndn x = x\n" in
  it "should meet the polarities of a size in several fields" (fun () ->
      accepts ~options:sized
        (sized_data
           "data D (i : Size) : Set where\n  c : Size< i → Size< i → D i\n"
        ^ up);
      accepts ~options:sized
        (sized_data
           "data D (i : Size) : Set where\n\
           \  c : (Size< i → ℕ) → (Size< i → ℕ) → D i\n"
        ^ down);
      (* Covariant and contravariant fields make the size invariant. *)
      let mixed =
        sized_data
          "data D (i : Size) : Set where\n  c : Size< i → (Size< i → ℕ) → D i\n"
      in
      rejects ~options:sized (mixed ^ up) "!=<";
      rejects ~options:sized (mixed ^ down) "!=<";
      (* An argument of a postulate is invariant. *)
      rejects ~options:sized
        (sized_data
           "postulate F : Size → Set\n\
            data D (i : Size) : Set where\n\
           \  c : Size< i → F i → D i\n"
        ^ up)
        "!=<");
  it "should compose the polarities of nested positions" (fun () ->
      (* The domain of a contravariant type is covariant. *)
      accepts ~options:sized
        (sized_data
           "data C (i : Size) : Set where\n\
           \  c : (Size< i → ℕ) → C i\n\
            data D (i : Size) : Set where\n\
           \  e : (C i → ℕ) → D i\n"
        ^ up);
      (* So is the domain of a domain. *)
      accepts ~options:sized
        (sized_data
           "data D (i : Size) : Set where\n  c : ((Size< i → ℕ) → ℕ) → D i\n"
        ^ up);
      (* The maximum of sizes is covariant in both. *)
      accepts ~options:sized
        (sized_data
           "data D (i : Size) : Set where\n  c : Size< (i ⊔ˢ i) → D i\n"
        ^ up));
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
          k i j n = f _ n\n"))

(* Generated sized data, codata, and size-preserving functions, compared with
   pinned Agda 2.8.0. *)
let () =
  describe "sized types differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let rec minus n k = if n = 0 || k = 0 then n else minus (n - 1) (k - 1) in
  let rec divide n k = if n = 0 then 0 else 1 + divide (minus (n - 1) k) k in
  let rec numeral n =
    if n = 0 then "zero" else "suc (" ^ numeral (n - 1) ^ ")"
  in
  (* Each template comes right or, one time in four, with one mistake: a size
     bound that does not hold, subtyping in the wrong direction, a call
     whose size does not decrease, or an equation the computation does not
     meet. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let p left right =
        add (Printf.sprintf "p%d : %s ≡ %s\np%d = refl\n" d left right d)
      in
      match pick state 18 with
      | 0 ->
          add
            (Printf.sprintf
               "m%d : ∀ {i} → SNat i → ℕ → SNat %s\n\
                m%d sz _ = sz\n\
                m%d (ss x) zero = ss x\n\
                m%d (ss x) (suc y) = m%d x y\n\
                v%d : ∀ {i} → SNat i → ℕ → SNat i\n\
                v%d sz _ = sz\n\
                v%d (ss x) y = ss (v%d (m%d x y) y)\n"
               d (pick2 "i" "∞") d d d d d d d d d)
      | 1 ->
          let n = pick state 9 and k = pick state 3 in
          let value = divide n k in
          p
            (Printf.sprintf "toN (div0 (fromN %d) %d)" n k)
            (string_of_int (pick2 value (value + 1)))
      | 2 ->
          add
            (Printf.sprintf "b%d : (i : Size) → Size< (↑ ↑ i)\nb%d i = %s\n" d d
               (pick2 (if pick state 2 = 0 then "i" else "↑ i") "↑ ↑ i"))
      | 3 ->
          add
            (Printf.sprintf
               "t%d : (i : Size) (j : Size< i) (k : Size< j) → Size< i\n\
                t%d i j k = %s\n"
               d d
               (pick2 (if pick state 2 = 0 then "j" else "k") "i"))
      | 4 ->
          add
            (Printf.sprintf "z%d : ∀ {i} → SNat %s\nz%d = sz\n" d
               (pick2 "(↑ i)" "i") d)
      | 5 ->
          let domain, codomain =
            match (pick state 2, wrong) with
            | 0, false -> ("SNat i", "SNat ∞")
            | 0, true -> ("SNat ∞", "SNat i")
            | _, false -> ("SNat i", "SNat (↑ i)")
            | _, true -> ("SNat (↑ i)", "SNat i")
          in
          add
            (Printf.sprintf "u%d : ∀ {i} → %s → %s\nu%d x = x\n" d domain
               codomain d)
      | 6 ->
          let domain, codomain =
            pick2 ("Stream ∞ ℕ", "Stream i ℕ") ("Stream i ℕ", "Stream ∞ ℕ")
          in
          add
            (Printf.sprintf "w%d : ∀ {i} → %s → %s\nw%d s = s\n" d domain
               codomain d)
      | 7 ->
          let n = 1 + pick state 3 and k = pick state 4 in
          let element = string_of_int (pick2 (k + 1) k) in
          p
            (Printf.sprintf "take %d (smap suc (repeat %d))" n k)
            (String.concat " ∷ " (List.init n (fun _ -> element)) ^ " ∷ []")
      | 8 ->
          let k = pick state 4 and m = pick state 4 in
          p
            (Printf.sprintf "hd (tl (tl (smap (λ x → x + %d) (repeat %d))))" k m)
            (string_of_int (pick2 (k + m) (k + m + 1)))
      | 9 ->
          add
            (Printf.sprintf
               "l%d : ∀ {i} → SNat i → ℕ\nl%d sz = zero\nl%d (ss x) = l%d %s\n"
               d d d d (pick2 "x" "(ss x)"))
      | 10 ->
          add
            (Printf.sprintf
               "h%d : ∀ {i} → SNat i → ℕ\n\
                h%d sz = zero\n\
                h%d (ss x) = suc (h%d %s)\n"
               d d d d
               (pick2 "(minus x 1)" "(fromN (toN x))"))
      | 11 ->
          add
            (Printf.sprintf "c%d : ∀ {i} → Conat i\nc%d {i} = %s\n" d d
               (match (pick state 2, wrong) with
               | _, false -> Printf.sprintf "csuc λ where .force → c%d" d
               | 0, true -> Printf.sprintf "c%d {i}" d
               | _, true -> Printf.sprintf "csuc λ where .force → c%d {i}" d))
      | 12 ->
          add
            (Printf.sprintf
               "s%d : (i : Size) → Size< i → Size< i\ns%d i j = %s\n" d d
               (pick2 "j" "↑ j"))
      | 13 ->
          add
            (Printf.sprintf
               "r%d : ∀ {i} → ℕ → Stream i ℕ\nhd (r%d n) = n\ntl (r%d n) = %s\n"
               d d d
               (pick2 (Printf.sprintf "r%d n" d)
                  (Printf.sprintf "tl (r%d n)" d)))
      | 14 ->
          let n = pick state 5 in
          p
            (Printf.sprintf "toN (pr (fromN %d))" n)
            (string_of_int (pick2 (max 0 (n - 1)) n))
      | 15 ->
          add
            (Printf.sprintf "q%d : SNat ∞\nq%d = sz {%s}\n" d d
               (pick2 (if pick state 2 = 0 then "∞" else "↑ ∞") "1"))
      | 16 ->
          add
            (Printf.sprintf "e%d : Size< ∞\ne%d = %s\n" d d
               (match pick state 3 with 0 -> "∞" | 1 -> "↑ ∞" | _ -> "↑ ↑ ∞"));
          if wrong then
            add (Printf.sprintf "e%d′ : Size< e%d\ne%d′ = e%d\n" d d d d)
      | _ ->
          let n = pick state 5 in
          p
            (Printf.sprintf "toN (fromN (%s))" (numeral n))
            (string_of_int (pick2 n (n + 2)))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "{-# OPTIONS --sized-types #-}\nmodule " ^ name ^ " where\n"
    ^ Source_cases.prelude
    ^ {|open import Agda.Builtin.Size
data SNat : Size → Set where
  sz : {i : Size} → SNat (↑ i)
  ss : {i : Size} → SNat i → SNat (↑ i)
toN : ∀ {i} → SNat i → ℕ
toN sz = zero
toN (ss n) = suc (toN n)
fromN : ℕ → SNat ∞
fromN zero = sz
fromN (suc n) = ss (fromN n)
minus : ∀ {i} → SNat i → ℕ → SNat i
minus sz _ = sz
minus (ss x) zero = ss x
minus (ss x) (suc y) = minus x y
div0 : ∀ {i} → SNat i → ℕ → SNat i
div0 sz _ = sz
div0 (ss x) y = ss (div0 (minus x y) y)
pr : SNat ∞ → SNat ∞
pr sz = sz
pr (ss x) = x
record Stream (i : Size) (A : Set) : Set where
  coinductive
  field
    hd : A
    tl : {j : Size< i} → Stream j A
open Stream
repeat : ∀ {i} → ℕ → Stream i ℕ
hd (repeat n) = n
tl (repeat n) = repeat n
smap : ∀ {i} → (ℕ → ℕ) → Stream i ℕ → Stream i ℕ
hd (smap f s) = f (hd s)
tl (smap f s) = smap f (tl s)
take : ℕ → Stream ∞ ℕ → List ℕ
take zero s = []
take (suc n) s = hd s ∷ take n (tl s)
record Thunk (F : Size → Set) (i : Size) : Set where
  coinductive
  field force : {j : Size< i} → F j
open Thunk
data Conat (i : Size) : Set where
  czero : Conat i
  csuc : Thunk Conat i → Conat i
|}
    ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "Z%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_SIZES_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_SIZES_SEED") in
          let count = int_of_string (Sys.getenv "AGX_SIZES_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None ->
      (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 1, in order:
         [A]ccepted or [R]ejected. agx agrees on every case. *)
      let agda =
        "RRARAAAARAARAARRRRARAAARRRRARARAAAAAARAAAAARARRARRARRRAAAAARAAAAAAAARAAAAARARRAARAARRARAARAAAARARAAAAAAARAARARRAAAAARAARAAAAAARRAAAAAAAAAARRAAARRAAAARRRRARRAAARARARAAARAARARRAAAAARRRARARAARARAAAARAARRRAAARRARAARAARRAARAAARRRAARRAAAARRRAARAAARARAAAAAARRRAAAAARRARAARAAARARAAARRAAARAARAARRRRAAARRRARRARAARAAAARARAARARRARARARAAARARRAARARAARARRARARAARARRARAAAARRAARARAAAARAAARAAAAAARAAAAAARAARRRRARARRARAAAAAAAARARARARRRAAARRAAARARRAAAARAARARAAAAARRAAAARARARARRAAAAAAAAAAAARARARRRAARAARRARARRAAARRAARRRRRRAAARRAARRARARARRAAAAAAAAAAAAARARRAAAAARRRARRARRRARAAARAAAAARARAAAAAARARARRRAAAAAARAAAAAAAAARARARARRARARARAAARRRARARARAARRARARAAARAARRAAARAAARRAAARAAARAARRRRARARRRAARARRAAAAARAARAAAAAARRAAAAAARRRRRAAAAARAAAARARARAAAAAAAARRRARARARAAAARAAAAAAAAAARRAARAARRAARRAAAAAARAAAAAARARRAARARAARRRAARRARRAAAARRAAAARRAAAAARAARRRAARRAAAAARRARRAAAAAARRARAAARAARRRAARRARAAARRARRAARRRAAAARAARARRRAAAAARARAARRAARAARAAARRRAAAARRARARRARAAAARARRRRRAARAAARARARRRRAAARARRARRRARAARAARAAAAAAARRRRAARRAARAAARARRAARARRAARRAAAAAARARAAARAARAAARAAARAAARRAAAAARARAARRAAARARARAARAAARARRARARAARARRRRRRAAAARAARRARARRARARRAAARRARAARRARRARARRARRRAARAAAAAARRAARAAARAARRRAAAAAARARARAAAARRRAAARRAAAARRRRARAARAAARAAARAAAARARRARRAARRAAAAARRARAARRARRARRAARRRRARRRAAAAARRRRRAARAARARARRRARRRRRARAAARARAAAARAAARRARRAARAARRRAAARAAARARRAAAAAARAARRARAARAAAARRRRRAARRRARARRARARAAAAAARAAAARAAAAARAAAARARAAAAAAAAAAARRARARRAAAAAARRAAARRAAARRARRRRRAAARARRRAARRRRRRAARARRAARRARARARRARRRAARRAARARAAAARARRRRAAAAARAAAAAAARAARAAARAAAARRARRRARRRAAAAAAAARAARRRRRRRAAAARAARAARARAAARAARRRARRRRAAAAAAAAAAAARRARRAARARRAAAARARRRRAAARAAARAARAAARAARRRAAARAAAAAARAARAARAAARARAAARAAAAAAAAAARAAAAARRRAAAAAARRARARARARARAAAAARAARRRRAAARARAAAAAARARRARRARRAAAARAAARAAAAAARRRRAAAARAAARAARAARAAAARRRAARARARRAARRRRARAARAAARAAAARAARRRRARAAAAARARAAAAARAARARAARARAARAAAAAAARARARAAARAAAARAAARRAAARARRARRRRAAAARAAARAAARAAAAARRAAAAARAAAAARRARAARARRRARRRARRAARARARRAAARRRAARAAARARRRRRRARRAAAARAARRRRRRAARRARARAAAAAARAAAAAARAAAAAAARRARRARRRRARRAAAARAAARAARARRAARRAARAAARAAAAARAAAAAARRAAAAARRAAAARRARRAAAARARAAAAARRRARARRRRAAAAAAARARAARARRAARAAARAARARARAAAAAARARARARAARARAARARARAAAAAAARRARAARAARRRAAARRRAARAAAAARAARRRRAAARRARAARRARARARARAAAAAARRARRAARARARRRARAAAAAAAARRRRARARAAAARAAARAARRAARRARRRRARARRARAARAARARAAAARAAAARRRRAAAARAARARARAAARRAAARAAAARRRAARAAARRAARAAARAAAARAARRRRAAAARARRRARAAARAAAAAARAAAAARAAARRRRAAARAARAAARAAAARAAARRRAARARARAARRRARRRARRAAARRARARAARAAAAARAARAAARAAARAARAARAARARRARRRARARAAARAAAAAARARRARRRAAAAAAAARAARAARAAARAAAARRRRAAAARAAAARAAAAARRARRRRARAARRARAAARRARARAARRAAAAARAAAARRRRRRRARARRRRAAAARARRRARAAARAARRAARAAAAAAAAAAARAAARAAARARRARARRAARAARRAAAARARAAAAARARARAARRAARAARAARARRRAARRAAAARARRARAARAAARARRAAAARRAARARARAAARRARRRRRAARRARAARRAAAAAARRAAARARRRRRAAAAAARAAAARAARAAAAARRARRARRRAAARARAAARAAAAAARAARARRAAARARAAARRARARAARRAAAAAAARARRAAARAARAARARRRARARAAARRARAARAARAARARAAAAAAAAARRRAARAAAAAAARARAAARAAAAAAARAARRRAAARAAAARAAARRAAAAARRRAAAARRRARRAARRARAAAARAARRRARARAAARAAARARAARRRRARARAAAARARARRAAARRAAAAARARRRRAARAAAAAAAARARRRAAAARARARAARAARARRRAARAARARAAA"
      in
      it "should check generated sized types as pinned Agda does" (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"5be5a1e3216fbda45df8b0170ed59abb"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "Z%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
