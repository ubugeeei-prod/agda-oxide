let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should warn as Agda about an ETA pragma that does not apply" (fun () ->
      (* Each is accepted with a warning, which --warning=error makes fatal. *)
      let warns source warning =
        accepts ~bare:true source;
        rejects ~bare:true ~options:"{-# OPTIONS --warning=error #-}\n" source
          warning
      in
      let no_record = "[UselessPragma] ETA pragma is only applicable" in
      warns "data D : Set where\n{-# ETA D #-}\n" no_record;
      warns "postulate A : Set\n{-# ETA A #-}\n" no_record;
      (* Record directives leave --warning=error undecided. *)
      accepts ~bare:true
        "record R : Set where\n  inductive\n  field x : R\n{-# ETA R #-}\n";
      warns "data D : Set where\n  c : D\n{-# ETA c #-}\n"
        "[PragmaExpectsDefinedSymbol] Target of ETA pragma";
      warns "{-# ETA Nope #-}\n" "[NotInScope] Not in scope: Nope";
      (* A coinductive record gets eta without a warning, unless it was
         declared without eta. *)
      let stream eta =
        "record S : Set where\n  coinductive" ^ eta
        ^ "\n  field s : S\n{-# ETA S #-}\n"
      in
      accepts ~bare:true ~options:"{-# OPTIONS --guardedness #-}\n" (stream "");
      (* Without eta, [eta_conflicting_pragma] in the rejected fixtures
         fails as in Agda. *)
      accepts ~bare:true ~options:"{-# OPTIONS --guardedness #-}\n"
        (stream "; no-eta-equality"));
  it "should warn as Agda about an overlap pragma without an instance"
    (fun () ->
      let warns source warning =
        accepts ~bare:true source;
        rejects ~bare:true ~options:"{-# OPTIONS --warning=error #-}\n" source
          warning
      in
      warns "{-# OVERLAPPABLE nothing #-}\n"
        "[NotInScope] Not in scope: nothing";
      warns "data D : Set where\n  c : D\n{-# OVERLAPPING c #-}\n"
        "[UselessPragma] OVERLAPPING pragma can only be applied to instances");
  it "should distinguish forwarded record methods from recursive displays"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let display application rhs =
        "record R (A : Set) : Set where\n\
        \  field _⊗_ : A → A → A\n\
        \  _⊙_ : A → A → A\n\
        \  x ⊙ y = y ⊗ x\n\
         open R " ^ application ^ " using (_⊙_)\n{-# DISPLAY R._⊙_ _ x y = "
        ^ rhs ^ " #-}\n"
      in
      let instance = display "⦃ ... ⦄" in
      accepts ~bare:true ~options (instance "x ⊙ y");
      List.iter
        (fun source ->
          rejects ~bare:true ~options source "unsupported: --warning=error")
        [
          display "" "x ⊙ y";
          instance "x ⊙ z";
          instance "x ⊙ x";
          instance "R._⊙_ x y";
        ]);
  it "should check projection display forms against the instance-opened copy"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let record =
        "record R (A : Set) : Set where\n\
        \  field\n\
        \    x : A\n\
        \    p : A → A\n\
        \    ⟦_⟧ : A → A\n\
        \    _⊗_ : A → A → A\n"
      in
      let display source form =
        record ^ source ^ "\n{-# DISPLAY " ^ form ^ " #-}\n"
      in
      let instance = display "open R ⦃ ... ⦄" in
      List.iter
        (fun form -> accepts ~bare:true ~options (instance form))
        [
          "R.x _ = x";
          "R.p _ a = p a";
          "R.⟦_⟧ _ a = ⟦ a ⟧";
          "R._⊗_ _ a b = a ⊗ b";
        ];
      let refuse source =
        rejects ~bare:true ~options source "unsupported: --warning=error"
      in
      refuse (display "open R" "R.⟦_⟧ _ a = ⟦ a ⟧");
      refuse (instance "R.p _ a = p unknown");
      refuse (instance "R.p r a = p a");
      refuse (instance "R.p _ a = R.p a");
      refuse (instance "R._⊗_ _ a b = a ⊗ a"));
  it "should distinguish record constructor pragmas from function inlining"
    (fun () ->
      let options =
        "{-# OPTIONS --exact-split -Werror -WnoDuplicateRecordDirective \
         -WnoUselessPatternDeclarationForRecord #-}\n"
      in
      let record =
        "record R : Set₁ where\n  no-eta-equality\n  field val : Set\n"
      in
      let inline = "{-# INLINE R.constructor #-}\n" in
      let define = "f : Set → R\n" in
      let source = record ^ inline in
      let accept = accepts ~bare:true ~options in
      let reject = rejects ~bare:true ~options in
      accept (source ^ define ^ "f X .R.val = X\n");
      accept (source ^ define ^ "{-# INLINE f #-}\nf X = R.constructor X\n");
      accept
        (source ^ "{-# NOINLINE R.constructor #-}\n" ^ define
       ^ "f X = R.constructor X\n");
      accept "id : Set → Set\nid X = X\n{-# INLINE id #-}\n";
      accept ("record R : Set₁ where\n  field val : Set\n" ^ inline);
      let inexact = "[InlineNoExactSplit]" in
      reject (source ^ define ^ "f X = record { val = X }\n") inexact;
      reject (source ^ define ^ "f X = R.constructor X\n") inexact;
      reject
        (source ^ "record Wrap : Set₁ where\n  field item : R\n"
       ^ "{-# INLINE Wrap.constructor #-}\nf : Set → Wrap\n"
       ^ "f X = Wrap.constructor (R.constructor X)\n")
        "unsupported: copattern translation";
      reject (record ^ "{-# INLINE Q.constructor #-}\n") "Not in scope";
      reject
        ("record R : Set₁ where\n\
         \  no-eta-equality\n\
         \  pattern\n\
         \  field val : Set\n" ^ inline)
        "[UselessPragma]");
  it "should share inline marks for named non-eta record constructors"
    (fun () ->
      let options = "{-# OPTIONS --exact-split -Werror #-}\n" in
      let source =
        "record R : Set₁ where\n\
        \  no-eta-equality\n\
        \  constructor mk\n\
        \  field val : Set\n"
      in
      let inline = source ^ "{-# INLINE mk #-}\n" in
      let direct = "f : Set → R\nf A = mk A\n" in
      accepts ~bare:true ~options
        (inline ^ "apply : Set → (R → Set) → Set\napply A k = k (mk A)\n");
      rejects ~bare:true ~options (inline ^ direct) "[InlineNoExactSplit]";
      accepts ~bare:true ~options
        (inline ^ "{-# NOINLINE R.constructor #-}\n" ^ direct);
      accepts ~bare:true ~options
        (source ^ "{-# INLINE R.constructor #-}\n{-# NOINLINE mk #-}\n" ^ direct);
      rejects ~bare:true ~options
        "data D : Set where\n  z : D\n{-# INLINE z #-}\n" "[UselessPragma]";
      rejects ~bare:true
        ~options:
          "{-# OPTIONS -Werror -WnoDuplicateRecordDirective \
           -WnoUselessPatternDeclarationForRecord #-}\n"
        "record R : Set₁ where\n\
        \  no-eta-equality\n\
        \  pattern\n\
        \  constructor mk\n\
        \  field val : Set\n\
         {-# INLINE mk #-}\n"
        "[UselessPragma]");
  it "should inline checked fields behind non-eta copatterns" (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
record Object : Set₁ where
  field
    Family : Nat → Set
    value : (n : Nat) → Family n
record R (n : Nat) : Set where
  no-eta-equality
  field x y : Nat
{-# INLINE R.constructor #-}
obj : Object
obj .Object.Family = R
obj .Object.value n = record { x = n ; y = 2 }
p : R.x (Object.value obj 1) ≡ 1
p = refl
q : R.y (Object.value obj 1) ≡ 2
q = refl
|}
      in
      accepts ~bare:true source;
      rejects ~bare:true
        (source ^ "r : Object.value obj 1 ≡ R.constructor 1 2\nr = refl\n")
        "!=";
      rejects ~bare:true
        (source ^ "r : R.y (Object.value obj 1) ≡ 1\nr = refl\n")
        "!=";
      rejects ~bare:true ~options:"{-# OPTIONS --exact-split -Werror #-}\n"
        source "[InlineNoExactSplit]");
  it "should specialize the type of each inlined projection" (fun () ->
      let source =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)
record Box : Set₁ where
  no-eta-equality
  field
    Carrier : Set
    item : Carrier
{-# INLINE Box.constructor #-}
make : (A : Set) → A → Box
make A a = Box.constructor A a
p : (A : Set) (a : A) → Box.item (make A a) ≡ a
p A a = refl
|}
      in
      accepts ~bare:true source;
      rejects ~bare:true
        (source
       ^ "q : (A : Set) (a : A) → make A a ≡ Box.constructor A a\n\
          q A a = refl\n")
        "!=";
      rejects ~bare:true
        (source ^ "bad : (A : Set) → Box\nbad A = Box.constructor A A\n")
        "!=");
  it "should display an alias of a postulate under fatal warnings" (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source = "postulate T : Set → Set\nS : Set → Set\nS = T\n" in
      let display = "{-# DISPLAY S = T #-}\n" in
      accepts ~bare:true ~options (source ^ display);
      accepts ~bare:true ~options
        ("postulate T : {X : Set} → X → X\nS : {X : Set} → X → X\nS = T\n"
       ^ display);
      List.iter
        (fun form ->
          rejects ~bare:true ~options
            (source ^ display ^ "{-# DISPLAY " ^ form ^ " #-}\n")
            "UselessPragma")
        [ "T = S"; "S = S"; "S = Q" ]);
  it "should check nested display patterns and reject indirect cycles"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source =
        {|
postulate T : Set → Set → Set → Set
S : Set → Set → Set → Set
S = T
{-# DISPLAY S = T #-}
module M where
  f : Set → Set → Set → Set
  f A B C = C
data U : Set where
V : Set → Set → Set → Set → Set
V A B C D = T (M.f U B D) A C
|}
      in
      let display form = source ^ "{-# DISPLAY " ^ form ^ " #-}\n" in
      let valid = display "T (M.f U B D) A C = V A B C D" in
      accepts ~bare:true ~options valid;
      let reject code = rejects ~bare:true ~options code "UselessPragma" in
      reject (valid ^ "{-# DISPLAY V _ B = S B #-}\n");
      List.iter
        (fun form -> reject (display form))
        [
          "T (M.g U B D) A C = V A B C D";
          "T (M . f U B D) A C = V A B C D";
          "T (M.f U B D) A C = V A B C C";
          "T (M.f U B D) A C = T A B C D";
          "T (M.f U B D) A C = Q A B C D";
        ]);
  it "should check acyclic application displays and named eta constructors"
    (fun () ->
      let options = "{-# OPTIONS --exact-split -Werror #-}\n" in
      let definitions =
        {|open import Agda.Builtin.Sigma using (Σ; _,_)
{-# INLINE _,_ #-}
pair : {A B : Set} → A → B → Σ A (λ _ → B)
pair a b = a , b
S : {A : Set} → (A → Set) → Set
S {A} B = Σ A B
T : (A : Set) → (A → Set) → Set
T A B = Σ A B
|}
      in
      let source form = definitions ^ "{-# DISPLAY " ^ form ^ " #-}\n" in
      accepts ~bare:true ~options (source "Σ _ B = S B");
      accepts ~bare:true ~options (source "T _ B = S B");
      List.iter
        (fun form ->
          rejects ~bare:true ~options (source form)
            "unsupported: --warning=error")
        [
          "T _ B = T B";
          "T _ B = S C";
          "T _ B = Q B";
          "T _ B = S S";
          "Σ _ B = Σ B";
        ]);
  it "should preserve solved type fields when an eta constructor is inline"
    (fun () ->
      let options = "{-# OPTIONS --exact-split -Werror #-}\n" in
      let box =
        {|open import Agda.Builtin.Bool using (true)
record Box : Set₁ where
  constructor box
  field
    {A} : Set
    value : A
{-# INLINE box #-}
boxed : Box
boxed = box true
|}
      in
      let record =
        "record R : Set₁ where\n\
        \  no-eta-equality\n\
        \  field result : Set\n\
         {-# INLINE R.constructor #-}\n"
      in
      let check prefix = accepts ~options ~bare:true (prefix ^ box) in
      check "";
      check record;
      check
        (record
       ^ "{-# INLINE R.constructor #-}\n{-# NOINLINE R.constructor #-}\n");
      check
        (record
       ^ "{-# NOINLINE R.constructor #-}\n{-# NOINLINE R.constructor #-}\n"));
  it "should resolve a unary prefix display to the aliased function" (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source form =
        "data E : Set where\n¬_ : Set → Set\n¬ A = A → E\nNot = ¬_\n"
        ^ "{-# DISPLAY " ^ form ^ " #-}\n"
      in
      accepts ~bare:true ~options (source "Not A = ¬ A");
      List.iter
        (fun form ->
          rejects ~bare:true ~options (source form)
            "unsupported: --warning=error")
        [ "Not A = ¬ B"; "Not A = ¬ E"; "Not A = Not A"; "Not A = missing A" ]);
  it "should ensure that malformed and unknown pragmas are errors" (fun () ->
      rejects "{-# BUILTIN FROBNICATE ℕ #-}\n" "unsupported: builtin FROBNICATE";
      rejects "{-# FROBNICATE #-}\n" "unsupported: pragma FROBNICATE";
      rejects "{-# #-}\n" "empty pragma");
  it "should ignore INLINE on a name that is not a function" (fun () ->
      (* Pinned Agda warns about both and checks the module. *)
      accepts "data N : Set where\n  z : N\n{-# INLINE N #-}\n";
      accepts "{-# INLINE missing #-}\n");
  let guarded = "{-# OPTIONS --guardedness #-}\n" in
  let musical =
    "open import Agda.Builtin.Coinduction\n\
     data Coℕ : Set where\n\
    \  z : Coℕ\n\
    \  s : ∞ Coℕ → Coℕ\n"
  in
  it "should bind the musical builtins only to postulates, INFINITY first"
    (fun () ->
      (* Agda 2.8.0 reports "No binding for builtin thing INFINITY" and "The
         argument to BUILTIN INFINITY must be a postulated name". *)
      rejects ~bare:true
        "postulate\n\
        \  ∞ : ∀ {a} (A : Set a) → Set a\n\
        \  ♯_ : ∀ {a} {A : Set a} → A → ∞ A\n\
         {-# BUILTIN SHARP ♯_ #-}\n"
        "the builtin INFINITY must be bound before SHARP";
      rejects ~bare:true
        "data ∞ {a} (A : Set a) : Set a where\n{-# BUILTIN INFINITY ∞ #-}\n"
        "the builtin INFINITY must be a postulate");
  it "should ensure that ♯ suspends its argument and ♭ forces it" (fun () ->
      accepts ~options:guarded
        (musical
       ^ {|
inf : Coℕ
inf = s (♯ inf)
pred : Coℕ → Coℕ
pred z = z
pred (s n) = ♭ n
forced : ∀ {A : Set} (x : A) → ♭ (♯ x) ≡ x
forced x = refl
unfolded : pred inf ≡ inf
unfolded = refl
|}
        );
      (* Each ♯ is a fresh suspension, and none can be matched on. *)
      rejects ~options:guarded
        (musical ^ "p : s (♯ z) ≡ s (♯ z)\np = refl\n")
        "!=";
      rejects ~options:guarded
        (musical ^ "f : ∞ Coℕ → Coℕ\nf (♯ x) = x\n")
        "only a constructor can be applied to arguments in a pattern";
      rejects ~options:guarded
        (musical ^ "f : Coℕ\nf = ♭ (♯ f)\n")
        "termination checking failed for f";
      rejects ~options:guarded
        (musical ^ "id : Coℕ → Coℕ\nid n = n\nf : Coℕ\nf = s (♯ id f)\n")
        "termination checking failed for f");
  it "should check corecursion as the productivity model" (fun () ->
      (* [Productivity] in termination.agda (decision 0494). Pinned Agda
         2.8.0 gives the same four answers. *)
      let stream =
        "open import Agda.Builtin.Coinduction\n\
         data Stream : Set where\n\
        \  cons : ℕ → ∞ Stream → Stream\n\
         tail : Stream → Stream\n\
         tail (cons _ xs) = ♭ xs\n\
         map : (ℕ → ℕ) → Stream → Stream\n\
         map f (cons x xs) = cons (f x) (♯ map f (♭ xs))\n"
      in
      (* A call under a constructor is guarded. *)
      accepts ~options:guarded
        (stream ^ "from : ℕ → Stream\nfrom n = cons n (♯ from (suc n))\n");
      (* Under a destructor the equation has many solutions in the model. *)
      rejects ~options:guarded
        (stream ^ "bad : Stream\nbad = cons 0 (♯ tail bad)\n")
        "termination checking failed for bad";
      (* Guarded in the model, but the call is an argument of map, which the
         syntactic check does not look through. *)
      rejects ~options:guarded
        (stream ^ "nats : Stream\nnats = cons 0 (♯ map suc nats)\n")
        "termination checking failed for nats";
      (* ♯ (♭ t) is a fresh suspension, not t. *)
      rejects ~options:guarded
        (stream
       ^ "back : (t : ∞ Stream) → _≡_ {A = ∞ Stream} (♯ (♭ t)) t\n\
          back t = refl\n")
        "!=");
  it "should refuse each pragma that --safe forbids with Agda's error"
    (fun () ->
      List.iter
        (fun (pragma, message) ->
          rejects ~options:"{-# OPTIONS --safe #-}\n"
            ("data X : Set where\n{-# " ^ pragma ^ " #-}\nf : X → X\nf x = x\n")
            message)
        [
          ( "COMPILE GHC X = data X",
            "[PragmaCompiled] COMPILE pragma not allowed" );
          ("ETA X", "[SafeFlagEta] Cannot use ETA pragma");
          ("INJECTIVE X", "[SafeFlagInjective] Cannot use INJECTIVE pragma");
          ("NON_COVERING", "[SafeFlagNoCoverageCheck] Cannot use NON_COVERING");
          ( "NO_POSITIVITY_CHECK",
            "[SafeFlagNoPositivityCheck] Cannot use NO_POSITIVITY_CHECK" );
          ( "NO_UNIVERSE_CHECK",
            "[SafeFlagNoUniverseCheck] Cannot use NO_UNIVERSE_CHECK" );
          ( "NON_TERMINATING",
            "[SafeFlagNonTerminating] Cannot use NON_TERMINATING" );
          ("POLARITY X", "[SafeFlagPolarity] Cannot use POLARITY pragma");
          ("TERMINATING", "[SafeFlagTerminating] Cannot use TERMINATING pragma");
        ])
