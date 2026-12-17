let require, failf = Test.(require, failf)
let accepts, rejects = Elab_check_support_test.(accepts, rejects)

let register it =
  it "should compare a named substitution with its final constructor action"
    (fun () ->
      let source action =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

data Tree : Set where
  var alt : Nat → Tree

tail : (Nat → Tree) → Nat → Tree
tail f x = f (suc x)

cons : (Nat → Tree) → Tree → Nat → Tree
cons f t zero = t
cons f t (suc x) = f x

opaque
  use : Tree → (Nat → Tree) → Tree
  use t f = f zero

test : (t u : Tree) → use u (tail (cons var t)) ≡ use u %s
test t u = refl
|}
          action
      in
      Source_cases.accepts ~bare:true (source "var");
      Source_cases.rejects ~bare:true (source "alt") "!=<");
  it "should prune a sealed application from a congruence witness" (fun () ->
      let source value =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

opaque
  wrap : Nat → Nat
  wrap x = x

data Pair : Set where
  pair : Nat → Nat → Pair

cong : (f : Nat → Pair) {x y : Nat} → x ≡ y → f x ≡ f y
cong f refl = refl

apply : (x n : Nat) → pair (wrap x) n ≡ pair (wrap x) %s
apply x n = cong (λ y → pair y _) refl
|}
          value
      in
      Source_cases.accepts ~bare:true (source "n");
      Source_cases.rejects ~bare:true (source "(suc n)") "!=<");
  it "should infer a constructor through a match on a sealed application"
    (fun () ->
      let source result argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
data A : Set where
  z : A
  s : A → A
data B : Set where
  c : A → B
data C : Set where
  c : A → C
infixr -1 _$_
_$_ : ∀ {A : Set} {B : A → Set} → ((x : A) → B x) → ((x : A) → B x)
f $ x = f x
opaque
  hide : A → A
  hide x = x
step : A → A
step z = z
step (s x) = x
test : A → %s
test x = c $ %s
|}
          result argument
      in
      let blocked = "step (hide x)" in
      Source_cases.accepts ~bare:true (source "B" blocked);
      Source_cases.accepts ~bare:true (source "C" ("step (" ^ blocked ^ ")"));
      Source_cases.rejects ~bare:true (source "A" blocked)
        "no constructor of this name";
      Source_cases.rejects ~bare:true (source "B" "s x") "ambiguous constructor";
      Source_cases.rejects ~bare:true
        (source "B" "step (hide z)")
        "ambiguous constructor");
  it "should expose a solved carrier when splitting a composition" (fun () ->
      let source goal proof =
        {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; primHComp)
data S : Set where
  a b : S
  loop : a ≡ a
f : S → S
f a = b
f b = a
f (loop i) = b
fill : {A : Set} → A → I → A
fill {A} x i = primHComp {A = A} {φ = i} (λ _ _ → x) x
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
lemma : {A : Set} (g : A → S) (x : A) (i : I) → g (fill x i) ≡ g (fill x i)
lemma g x i = refl
test : (i : I) → |}
        ^ goal ^ "\ntest i = " ^ proof ^ "\n"
      in
      let goal = "fill b i ≡ fill b i" in
      let proof = "lemma f a i" in
      Source_cases.accepts ~bare:true (source goal proof);
      Source_cases.accepts ~bare:true (source goal "lemma {S} f a i");
      Source_cases.rejects ~bare:true (source goal "lemma f b i") "!=<";
      Source_cases.rejects ~bare:true
        (source goal "lemma f _ i")
        "unsolved metavariable";
      Source_cases.rejects ~bare:true (source "fill b i ≡ fill a i" proof) "!=<";
      Source_cases.rejects ~bare:true (source "b ≡ b" proof) "!=<");
  it "should split a composition at the computed image of a type family"
    (fun () ->
      let source point =
        {|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Demo where
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; primHComp)
open import Agda.Builtin.Bool using (Bool; true; false)
data S : Set where
  a b : S
  loop : a ≡ a
f : S → S
f a = b
f b = a
f (loop i) = b
fill : {A : Set} → A → I → A
fill {A} x i = primHComp {A = A} {φ = i} (λ _ _ → x) x
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
P : Bool → Set
P true = S
P false = Bool
test : (i : I) → f (fill {P true} a i) ≡ fill |}
        ^ point ^ " i\ntest i = refl\n"
      in
      Source_cases.accepts ~bare:true (source "b");
      Source_cases.rejects ~bare:true (source "a") "!=<");
  it "should skip the accumulator only on a strict descent to a constant branch"
    (fun () ->
      let source step =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality

keep : Bool → Bool
keep b = b

down : Nat → Nat → Bool → Bool
down zero zero p = p
down zero (suc m) p = true
down (suc n) zero p = false
down (suc n) (suc m) p = |}
        ^ step
        ^ {|

test : down 257 258 (keep false) ≡ true
test = refl

same : down 3 3 (keep false) ≡ false
same = refl

greater : down 4 2 (keep true) ≡ false
greater = refl
|}
      in
      Source_cases.accepts ~bare:true (source "down n m (keep p)");
      Source_cases.rejects ~bare:true (source "down m n (keep p)") "!=";
      Source_cases.rejects ~bare:true (source "down n n (keep p)") "!=");
  it "should restore a large import with private writes and shared terms"
    (fun () ->
      let spent = 65_537 in
      let max_steps = spent + 2 in
      let initial = Elab.session ~max_steps () in
      let core = Elab.core initial in
      let size = 2 * 1024 * 1024 in
      let tree = Term.Body (Lit (Text (String.make size 'a', 0))) in
      let type_ = Term.Def Term.level_type in
      let type_value = Term.VDef (Term.level_type, []) in
      let id =
        Term.add_global core ~name:"shared" ~type_ ~type_value
          (Function { tree = Some tree; constant = None; builtin = None })
      in
      let meta = Term.fresh_meta core in
      Term.charge core spent;
      require
        (Elab.Import_snapshot.capture_serial initial ~allow_large:false = None)
        "a compact checkpoint refuses the large import";
      let snapshot =
        match Elab.Import_snapshot.capture_serial initial ~allow_large:true with
        | Some snapshot -> snapshot
        | None -> failf "the large checkpoint was refused"
      in
      require (Elab.Import_snapshot.is_large snapshot) "use the structural path";
      require
        (Elab.Import_snapshot.restore_serial snapshot ~max_steps:(spent - 1)
        = None)
        "a restoration needs a budget for each saved module";
      let restore () =
        match Elab.Import_snapshot.restore_serial snapshot ~max_steps with
        | Some session -> Elab.core session
        | None -> failf "the checkpoint could not be restored"
      in
      let function_at core =
        match (Term.global core id).definition with
        | Function function_ -> function_
        | _ -> failf "the checked function is missing"
      in
      let first = restore () in
      Term.freeze_meta first meta;
      (function_at first).tree <- None;
      (Term.global core id).definition <- Axiom;
      let second = restore () in
      require
        (Term.remaining_steps second = max_steps)
        "the restored root starts with its own budget";
      require (not (Term.meta_frozen second meta)) "isolate meta writes";
      match (function_at second).tree with
      | Some restored -> require (restored == tree) "share the immutable tree"
      | None -> failf "the saved tree was changed");

  it "should distinguish nested sibling methods while inferring a section"
    (fun () ->
      let source lhs =
        {|
open import Agda.Builtin.Sigma
record R (G : Set) : Set where
  field
    _·_ : G → G → G
    inv : G → G
module _ (g : Σ Set R) where
  G = fst g
  open R (snd g)
  module _ (P : G → Set) (ax : (f : G → G) (x : G) → P (f (inv x))) where
    f : (a b : G) → P ((|}
        ^ lhs ^ {|) · inv b)
    f a b = ax (_ ·_) b
|}
      in
      accepts (source "a · a");
      rejects (source "inv a") "unsolved metavariable");
  it "should ensure that implicit arguments and universe levels are inferred"
    (fun () ->
      accepts
        "open import Agda.Primitive using (Level; lsuc; _⊔_)\n\
         id : ∀ {a} {A : Set a} → A → A\n\
         id x = x\n\
         const : ∀ {a b} {A : Set a} {B : Set b} → A → B → A\n\
         const x _ = x\n\
         two : ℕ\n\
         two = id (const 2 Set)\n\
         compose : ∀ {a b c} {A : Set a} {B : Set b} {C : Set c} →\n\
        \  (B → C) → (A → B) → A → C\n\
         compose f g x = f (g x)\n\
         level-of : ∀ {a} → Set a → Level\n\
         level-of {a} _ = a\n\
         big : Set (lsuc (level-of ℕ ⊔ level-of Set))\n\
         big = Set₁\n";
      rejects "u : Set₁\nu = _\n" "unsolved metavariable";
      rejects "f : {A : Set} → ℕ\nf = 0\nn : ℕ\nn = f\n" "unsolved metavariable");
  it "should ensure that type errors report both sides" (fun () ->
      rejects "bad : ℕ\nbad = true\n" "Bool !=< Nat";
      rejects "U : Set\nU = Set\n" "Set₁ !=< Set";
      rejects "oops : zero ≡ suc zero\noops = refl\n" "!=<";
      rejects "f : ℕ → ℕ\nf n = n n\n" "is not a function type";
      rejects "x : ℕ\nx = y\n" "not in scope: y");
  it "should ensure that indexed families refine types and rule out cases"
    (fun () ->
      accepts
        "data Vec (A : Set) : ℕ → Set where\n\
        \  [] : Vec A zero\n\
        \  _∷ᵛ_ : ∀ {n} → A → Vec A n → Vec A (suc n)\n\
         head : ∀ {A n} → Vec A (suc n) → A\n\
         head (x ∷ᵛ xs) = x\n\
         append : ∀ {A m n} → Vec A m → Vec A n → Vec A (m + n)\n\
         append [] ys = ys\n\
         append (x ∷ᵛ xs) ys = x ∷ᵛ append xs ys\n\
         data Fin : ℕ → Set where\n\
        \  fzero : ∀ {n} → Fin (suc n)\n\
        \  fsuc : ∀ {n} → Fin n → Fin (suc n)\n\
         lookup : ∀ {A n} → Vec A n → Fin n → A\n\
         lookup (x ∷ᵛ xs) fzero = x\n\
         lookup (x ∷ᵛ xs) (fsuc i) = lookup xs i\n\
         no-fin : Fin zero → ⊥\n\
         no-fin ()\n\
         sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x\n\
         sym refl = refl\n\
         trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z\n\
         trans refl q = q\n\
         suc-injective : ∀ {m n} → suc m ≡ suc n → m ≡ n\n\
         suc-injective refl = refl\n\
         zero≢suc : ∀ {n} → zero ≡ suc n → ⊥\n\
         zero≢suc ()\n");
  it "should ensure that coverage and absurdity are checked" (fun () ->
      rejects "f : Bool → Bool\nf true = false\n" "incomplete pattern matching";
      rejects "f : ℕ → ℕ → ℕ\nf zero zero = 0\nf (suc n) m = 1\n"
        "incomplete pattern matching";
      rejects "f : ℕ → ℕ\nf ()\n" "not absurd";
      rejects "f : Bool → ℕ\nf false = 0\nf true\n" "no right-hand side";
      rejects "f : ℕ → ℕ\nf n m = n\n" "too many arguments";
      rejects "f : ℕ → ℕ → ℕ\nf n n = n\n" "repeated pattern variable";
      rejects "f : (n : ℕ) → n ≡ zero → ℕ\nf .(suc zero) refl = 0\n"
        "dot pattern";
      accepts "f : (n : ℕ) → n ≡ zero → ℕ\nf .zero refl = 0\n");
  it "should ensure that recursion must terminate" (fun () ->
      accepts
        "even : ℕ → Bool\n\
         odd : ℕ → Bool\n\
         even zero = true\n\
         even (suc n) = odd n\n\
         odd zero = false\n\
         odd (suc n) = even n\n\
         ack : ℕ → ℕ → ℕ\n\
         ack zero n = suc n\n\
         ack (suc m) zero = ack m 1\n\
         ack (suc m) (suc n) = ack m (ack (suc m) n)\n\
         half : ℕ → ℕ\n\
         half zero = zero\n\
         half (suc zero) = zero\n\
         half (suc (suc n)) = suc (half n)\n";
      rejects "loop : ℕ → ℕ\nloop n = loop n\n" "termination checking failed";
      rejects "loop : ℕ → ℕ\nloop n = loop (suc n)\n"
        "termination checking failed";
      rejects "absurd : ⊥\nabsurd = absurd\n" "termination checking failed";
      rejects "f : ℕ → ℕ\ng : ℕ → ℕ\nf n = g n\ng n = f n\n"
        "termination checking failed";
      rejects "f : ℕ → ℕ\nf zero = zero\nf (suc n) = f (suc (suc n))\n"
        "termination checking failed";
      rejects
        "f : ℕ → ℕ\n\
         f n = helper n\n\
        \  where\n\
        \  helper : ℕ → ℕ\n\
        \  helper m = f m\n"
        "termination checking failed");
  it "should ensure that datatypes must be positive and fit their universe"
    (fun () ->
      accepts
        "data Tree : Set where\n\
        \  leaf : Tree\n\
        \  node : (ℕ → Tree) → Tree\n\
         data Rose : Set where\n\
        \  rose : List Rose → Rose\n\
         depth : Tree → ℕ\n\
         depth leaf = 0\n\
         depth (node children) = suc (depth (children 0))\n";
      rejects "data Bad : Set where\n  bad : (Bad → ℕ) → Bad\n"
        "not strictly positive";
      rejects "data Bad : Set where\n  bad : ((Bad → ℕ) → ℕ) → Bad\n"
        "not strictly positive";
      rejects
        "data Wrap (F : Set → Set) : Set where\n  wrap : F (Wrap F) → Wrap F\n"
        "not strictly positive";
      rejects "data Big : Set where\n  big : Set → Big\n" "universe";
      rejects "data D : Set where\n  c : ℕ\n" "must build D";
      rejects "data D (A : Set) : Set where\n  c : D ℕ\n" "declared parameters";
      accepts "data Big : Set₁ where\n  big : Set → Big\n");
  it "should ensure that without K refuses reflexive equations" (fun () ->
      let uip = "uip : (x : ℕ) (p : x ≡ x) → p ≡ refl\nuip x refl = refl\n" in
      accepts uip;
      rejects ~options:"{-# OPTIONS --without-K #-}\n" uip "without K";
      accepts ~options:"{-# OPTIONS --without-K #-}\n"
        "J : {A : Set} {x : A} (P : (y : A) → x ≡ y → Set) → P x refl →\n\
        \  {y : A} (p : x ≡ y) → P y p\n\
         J P base refl = base\n");
  it "should ensure that with and rewrite abstract the goal" (fun () ->
      accepts
        "data Maybe (A : Set) : Set where\n\
        \  nothing : Maybe A\n\
        \  just : A → Maybe A\n\
         filter : {A : Set} → (A → Bool) → List A → List A\n\
         filter p [] = []\n\
         filter p (x ∷ xs) with p x\n\
         ... | true = x ∷ filter p xs\n\
         ... | false = filter p xs\n\
         +-zero : ∀ n → n + 0 ≡ n\n\
         +-zero zero = refl\n\
         +-zero (suc n) rewrite +-zero n = refl\n\
         +-suc : ∀ m n → m + suc n ≡ suc (m + n)\n\
         +-suc zero n = refl\n\
         +-suc (suc m) n rewrite +-suc m n = refl\n\
         +-comm : ∀ m n → m + n ≡ n + m\n\
         +-comm zero n rewrite +-zero n = refl\n\
         +-comm (suc m) n rewrite +-suc n m | +-comm m n = refl\n\
         is-zero : ℕ → Bool\n\
         is-zero zero = true\n\
         is-zero (suc _) = false\n\
         decide : ∀ n → Maybe (is-zero n ≡ true)\n\
         decide n with is-zero n in eq\n\
         ... | true = just refl\n\
         ... | false = nothing\n\
         both : ℕ → ℕ → ℕ\n\
         both m n with is-zero m | is-zero n\n\
         ... | true | true = 0\n\
         ... | true | false = 1\n\
         ... | false | _ = 2\n";
      rejects "f : ℕ → ℕ\nf n with n\n... | zero = 0\n"
        "incomplete pattern matching";
      rejects "f : ℕ → ℕ\nf n rewrite n = n\n"
        "rewrite needs a proof of an equation");
  it "should ensure that records have projections and eta" (fun () ->
      accepts
        "record Pair (A B : Set) : Set where\n\
        \  constructor _,_\n\
        \  field\n\
        \    fst : A\n\
        \    snd : B\n\
         open Pair\n\
         swap : ∀ {A B} → Pair A B → Pair B A\n\
         swap (a , b) = b , a\n\
         swap′ : ∀ {A B} → Pair A B → Pair B A\n\
         swap′ p = record { fst = snd p; snd = fst p }\n\
         eta : ∀ {A B} (p : Pair A B) → (fst p , snd p) ≡ p\n\
         eta p = refl\n\
         swap-swap : ∀ {A B} (p : Pair A B) → swap (swap p) ≡ p\n\
         swap-swap p = refl\n\
         record Σ′ (A : Set) (B : A → Set) : Set where\n\
        \  constructor _,′_\n\
        \  field\n\
        \    proj₁ : A\n\
        \    proj₂ : B proj₁\n\
         second : ∀ {A B} (p : Σ′ A B) → B (Σ′.proj₁ p)\n\
         second = Σ′.proj₂\n";
      rejects
        "record R : Set where\n\
        \  field\n\
        \    f : ℕ\n\
         x : R\n\
         x = record { g = 1 }\n"
        "unsolved metavariable";
      rejects "record R : Set where\n  field\n    f : Set\n" "universe");
  it "should ensure that local definitions and lambdas check" (fun () ->
      accepts
        "double : ℕ → ℕ\n\
         double n = twice n\n\
        \  where\n\
        \  twice : ℕ → ℕ\n\
        \  twice zero = zero\n\
        \  twice (suc m) = suc (suc (twice m))\n\
         four : ℕ\n\
         four = let two = 2 in two + two\n\
         not : Bool → Bool\n\
         not = λ { true → false ; false → true }\n\
         pred : ℕ → ℕ\n\
         pred = λ where\n\
        \  zero → zero\n\
        \  (suc n) → n\n\
         explode : {A : Set} → ⊥ → A\n\
         explode = λ ()\n\
         double-four : double 2 ≡ four\n\
         double-four = refl\n\
         not-not : ∀ b → not (not b) ≡ b\n\
         not-not true = refl\n\
         not-not false = refl\n");
  it "should ensure that modules scope and generalize" (fun () ->
      accepts
        "module M (A : Set) where\n\
        \  id : A → A\n\
        \  id x = x\n\
        \  module N where\n\
        \    twice : (A → A) → A → A\n\
        \    twice f x = f (f x)\n\
         three : ℕ\n\
         three = M.id ℕ 3\n\
         five : ℕ\n\
         five = M.N.twice ℕ suc 3\n\
         variable\n\
        \  X : Set\n\
        \  xs : List X\n\
         length : List X → ℕ\n\
         length [] = 0\n\
         length (_ ∷ rest) = suc (length rest)\n\
         length-self : length xs ≡ length xs\n\
         length-self = refl\n\
         private\n\
        \  hidden : ℕ\n\
        \  hidden = 0\n\
         uses-hidden : ℕ\n\
         uses-hidden = hidden\n";
      accepts
        ~modules:
          [
            ( "Lib",
              "module Lib where\n\
               open import Agda.Builtin.Nat\n\
               infixl 6 _⊕_\n\
               _⊕_ : Nat → Nat → Nat\n\
               m ⊕ n = m + n\n\
               private\n\
              \  secret : Nat\n\
              \  secret = 0\n" );
          ]
        "open import Lib using (_⊕_)\n\
         import Lib as L\n\
         six : ℕ\n\
         six = L._⊕_ (1 ⊕ 2) 3\n";
      rejects
        ~modules:
          [
            ( "Lib",
              "module Lib where\nprivate\n  secret : Set₁\n  secret = Set\n" );
          ]
        "open import Lib\nx : Set₁\nx = secret\n" "not in scope: secret";
      rejects "open import Missing\n" "module not found";
      rejects
        ~modules:[ ("A", "module A where\nopen import A\n") ]
        "open import A\n" "cyclic module dependency";
      rejects "open import Agda.Builtin.Nat using (missing)\nn = missing\n"
        "not in scope: missing");
  it "should infer local postulates only within the enclosing check" (fun () ->
      let assumption body =
        "f : (A : Set) → A\nf A = " ^ body ^ "\n  where postulate p : _\n"
      in
      accepts (assumption "p");
      accepts "f : ℕ\nf = let postulate p : _ in p\n";
      accepts "f : ℕ → ℕ\nf n = p n\n  where postulate p : ℕ → _\n";
      rejects ~options:"{-# OPTIONS --safe #-}\n" (assumption "p")
        "not allowed with --safe";
      rejects "f : ℕ\nf = 0\n  where postulate p : _\n" "unsolved metavariable";
      rejects "postulate p : _\nf : ℕ\nf = p\n" "unsolved metavariable";
      rejects "f : ℕ\nf = p\n  where postulate p : ?\n" "unsolved goal");
  it "should ensure that unchecked declarations never pass" (fun () ->
      rejects "f : ℕ\n" "missing definition";
      rejects "f : ℕ\nf = 0\nf : ℕ\nf = 1\n" "duplicate definition";
      rejects "f : ℕ\nf = ?\n" "unsolved goal";
      rejects "f = g\n" "not in scope";
      rejects ~options:"{-# OPTIONS --safe #-}\n" "postulate\n  A : Set\n"
        "not allowed with --safe";
      accepts "postulate\n  A : Set\n  a : A\nb : A\nb = a\n";
      rejects ~options:"{-# OPTIONS --type-in-type #-}\n" ""
        "unsupported: option";
      (* TERMINATING is Agda's unsafe assumption; --safe still refuses it. *)
      rejects ~options:"{-# OPTIONS --safe #-}\n"
        "{-# TERMINATING #-}\nf : ℕ\nf = f\n" "[SafeFlagTerminating]";
      accepts "instance\n  x : ℕ\n  x = 0\n";
      rejects "instance\n  x : ℕ\n  x = ?\n" "unsolved goal");
  it "should ensure that literals compute" (fun () ->
      accepts
        "open import Agda.Builtin.Nat using (_*_; _-_; _==_; _<_)\n\
         a : 2 + 3 * 4 ≡ 14\n\
         a = refl\n\
         b : 10 - 20 ≡ 0\n\
         b = refl\n\
         c : (1000000 * 1000000 == 1000000000000) ≡ true\n\
         c = refl\n\
         d : (3 < 2) ≡ false\n\
         d = refl\n\
         e : suc (suc zero) ≡ 2\n\
         e = refl\n\
         f : ℕ → Bool\n\
         f 0 = true\n\
         f 1 = false\n\
         f (suc (suc n)) = f n\n\
         g : f 5 ≡ false\n\
         g = refl\n";
      rejects "a : 2 + 2 ≡ 5\na = refl\n" "!=<");
  it "should ensure that irrelevant arguments are checked, then erased"
    (fun () ->
      let box =
        "record Irrelevant (A : Set) : Set where\n\
        \  constructor [_]\n\
        \  field .irrelevant : A\n"
      in
      accepts
        (box
       ^ "const′ : {A B : Set} → A → .B → A\n\
          const′ x _ = x\n\
          irrelevant-arguments-agree : {A B : Set} (x : A) (y z : B) →\n\
         \  const′ x y ≡ const′ x z\n\
          irrelevant-arguments-agree x y z = refl\n\
          boxes-agree : {A : Set} (x y : A) → [ x ] ≡ [ y ]\n\
          boxes-agree x y = refl\n\
          map : {A B : Set} → (A → B) → Irrelevant A → Irrelevant B\n\
          map f [ x ] = [ f x ]\n\
          relax : {A : Set} {B : .A → Set} → (.(x : A) → B x) → ((x : A) → B x)\n\
          relax f = λ x → f x\n\
          keep : {A : Set} → Irrelevant A → Irrelevant A\n\
          keep [ x ] = [ x ]\n\
          keep-is-identity : {A : Set} (b : Irrelevant A) → keep b ≡ b\n\
          keep-is-identity b = refl\n\
          data D : Set where\n\
         \  c : .ℕ → ℕ → D\n\
          bump : D → D\n\
          bump (c x n) = c (suc x) n\n\
          bump-is-identity : (d : D) → bump d ≡ d\n\
          bump-is-identity (c x n) = refl\n\
          written-out : {A : Set} (x y : A) →\n\
         \  _≡_ {A = Irrelevant A} (record { irrelevant = x }) [ y ]\n\
          written-out x y = refl\n");
      rejects "leak : {A : Set} → .A → A\nleak x = x\n" "x is irrelevant";
      rejects
        (box
       ^ "open Irrelevant\n\
          unbox : {A : Set} → Irrelevant A → A\n\
          unbox b = irrelevant b\n")
        "irrelevant field";
      (* The default also disallows projecting in an irrelevant position. *)
      rejects
        (box
       ^ "open Irrelevant\n\
          rebox : {A : Set} → Irrelevant A → Irrelevant A\n\
          rebox b = [ irrelevant b ]\n")
        "the projection of an irrelevant field cannot be used";
      let options = "{-# OPTIONS --irrelevant-projections #-}\n" in
      let opened = box ^ "open Irrelevant\n" in
      accepts ~options
        (opened
       ^ ".recover : {A : Set} → Irrelevant A → A\n\
          recover b = irrelevant b\n\
          rebox : {A : Set} → Irrelevant A → Irrelevant A\n\
          rebox b = [ b .irrelevant ]\n");
      rejects ~options
        (opened
       ^ "recover : {A : Set} → Irrelevant A → A\nrecover b = b .irrelevant\n")
        "DefinitionIsIrrelevant";
      rejects "f : .ℕ → ℕ\nf zero = 0\nf (suc n) = 1\n" "irrelevant argument";
      rejects "f : (ℕ → ℕ) → ℕ\ng : (.ℕ → ℕ) → ℕ\nf h = 0\ng h = f h\n" "!=<");
  (* Upstream loads Agda.Primitive.Cubical before every cubical module, so
     a module of its own cannot bind the interval again. *)
  it "should keep the interval builtins in Agda.Primitive.Cubical" (fun () ->
      let interval = "{-# BUILTIN INTERVAL I #-}\n" in
      rejects ~options:"{-# OPTIONS --cubical #-}\n" interval
        "Duplicate binding for built-in thing INTERVAL";
      rejects interval "needs --cubical or --erased-cubical")
