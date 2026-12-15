let describe, require, failf = Test.(describe, require, failf)

let () =
  describe "elab" @@ fun it ->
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
      let tree = Core.Body (Lit (Text (String.make size 'a', 0))) in
      let type_ = Core.Def Core.level_type in
      let type_value = Core.VDef (Core.level_type, []) in
      let id =
        Core.add_global core ~name:"shared" ~type_ ~type_value
          (Function { tree = Some tree; constant = None; builtin = None })
      in
      let meta = Core.fresh_meta core in
      Core.charge core spent;
      require
        (Elab.Import_snapshot.capture_serial initial ~max_steps
           ~allow_large:false
        = None)
        "a compact checkpoint refuses the large import";
      let snapshot =
        match
          Elab.Import_snapshot.capture_serial initial ~max_steps
            ~allow_large:true
        with
        | Some snapshot -> snapshot
        | None -> failf "the large checkpoint was refused"
      in
      require (Elab.Import_snapshot.is_large snapshot) "use the structural path";
      require
        (Elab.Import_snapshot.restore_serial snapshot ~max_steps:(spent - 1)
        = None)
        "a restoration must pay for the checked import";
      let restore () =
        match Elab.Import_snapshot.restore_serial snapshot ~max_steps with
        | Some session -> Elab.core session
        | None -> failf "the checkpoint could not be restored"
      in
      let function_at core =
        match (Core.global core id).definition with
        | Function function_ -> function_
        | _ -> failf "the checked function is missing"
      in
      let first = restore () in
      Core.freeze_meta first meta;
      (function_at first).tree <- None;
      (Core.global core id).definition <- Axiom;
      let second = restore () in
      require (Core.remaining_steps second = 2) "charge the saved work once";
      require (not (Core.meta_frozen second meta)) "isolate meta writes";
      match (function_at second).tree with
      | Some restored -> require (restored == tree) "share the immutable tree"
      | None -> failf "the saved tree was changed");

  let prelude =
    "open import Agda.Builtin.Nat using (zero; suc; _+_) renaming (Nat to ℕ)\n\
     open import Agda.Builtin.Bool using (Bool; true; false)\n\
     open import Agda.Builtin.Equality using (_≡_; refl)\n\
     open import Agda.Builtin.List using (List; []; _∷_)\n\
     data ⊥ : Set where\n"
  in

  let check ?(options = "") ?(modules = []) body =
    let load name =
      match Library.find name with
      | Some text ->
          Elab.Loaded
            ("<builtin>/" ^ name, Source.of_string text, Elab.No_library)
      | None -> (
          match List.assoc_opt name modules with
          | Some text ->
              Elab.Loaded
                (name ^ ".agda", Source.of_string text, Elab.No_library)
          | None -> Elab.Missing)
    in
    let session = Elab.session () in
    let text = options ^ "module test where\n" ^ prelude ^ body in
    let tokens = Lex.scan (Source.of_string text) in
    match Elab.check session ~load ~path:"test.agda" (Parse.parse tokens) with
    | (_ : Warnings.report list) -> Ok (Elab.definitions session)
    | exception Elab.Error diagnostic -> Error diagnostic.message
    | exception Parse.Error { message; _ } -> Error ("syntax: " ^ message)
  in

  let accepts ?options ?modules body =
    match check ?options ?modules body with
    | Ok _ -> ()
    | Error message -> failf "rejected: %s\n%s" message body
  in

  let contains text fragment =
    let size = String.length fragment in
    let rec search position =
      position + size <= String.length text
      && (String.sub text position size = fragment || search (position + 1))
    in
    search 0
  in

  let rejects ?options ?modules body fragment =
    match check ?options ?modules body with
    | Ok _ -> failf "accepted:\n%s" body
    | Error message ->
        require
          (contains message fragment)
          (Printf.sprintf "expected %S in the message %S" fragment message)
  in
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
      rejects "{-# TERMINATING #-}\nf : ℕ\nf = f\n" "unsupported: pragma";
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
      rejects interval "needs --cubical or --erased-cubical");
  let cubical = "{-# OPTIONS --cubical #-}\n" in
  let interval =
    "open import Agda.Primitive.Cubical\n\
    \  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_;\n\
    \            itIsOne to 1=1)\n"
  in
  it "should compare paths at the type of their interior points" (fun () ->
      let paths fields =
        interval
        ^ {|
open import Agda.Builtin.Unit
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
same : {A : Set} {x : A} → x ≡p x
same {x = x} i = x
record R : Set where
|}
        ^ fields
        ^ {|
test : (x y : R) (p q : x ≡p y) → p ≡p q
test x y p q = same
|}
      in
      accepts ~options:cubical (paths "  field value : ⊤");
      rejects ~options:cubical (paths "  field value : ℕ") "!=<";
      rejects ~options:cubical
        (paths "  no-eta-equality\n  field value : ⊤")
        "!=<");
  it "should prune a neutral path but retain a matchable constructor" (fun () ->
      let path =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n"
      in
      accepts ~options:cubical
        (path
       ^ {|
data E : Set where
prop : (x y : E) → x ≡p y
prop ()
elim : {P : E → Set} (x : E) → P x
elim ()
direct : {A : Set} (x y : E) (p : x ≡p y) (i : I) → A
direct x y p i = elim (p i)
blocked : {A : Set} (x y : E) (i : I) → A
blocked x y i = elim (prop x y i)
record R : Set where
  no-eta-equality
  field key : E
projected : {A : Set} (x y : R) (p : x ≡p y) (i : I) → A
projected x y p i = elim (R.key (p i))
|}
        );
      rejects ~options:cubical
        (path
       ^ {|
data T : Set where
  up : T
  squash : (x y : T) → x ≡p y
postulate elim : {P : T → Set} (x : T) → P x
test : {A : Set} (x y : T) (i : I) → A
test x y i = elim (squash x y i)
|}
        )
        "unsolved metavariable");
  it "should retry a path occurrence after a later argument fixes it" (fun () ->
      let source body =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
same : {A : Set} {x : A} → x ≡p x
same {x = x} i = x
postulate
  choose : {A : Set} {x : A} → (f : A → A) → f x ≡p x → (z : A) → z ≡p x → A
eta : {A : Set} {x y : A} → x ≡p y → x ≡p y → x ≡p y
eta q p i = |}
        ^ body
        ^ {|
test : {A : Set} {x y : A} → x ≡p y → x ≡p y → x ≡p y
test q p = choose (eta q) same p same
|}
      in
      accepts ~options:cubical (source "p i");
      rejects ~options:cubical (source "q i") "!=<");
  it "should infer a constructor over a reversed abstract path" (fun () ->
      let source proof =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data Fin : Nat → Set where
  zero : {n : Nat} → Fin (suc n)
  suc : {n : Nat} → Fin n → Fin (suc n)
module Hidden where
  abstract
    keep : {x y : Nat} → x ≡ y → x ≡ y
    keep p = p
rev : {x y : Nat} → x ≡ y → y ≡ x
rev p i = p (primINeg i)
cong : {A : Set} {B : A → Set} {x y : A} (f : (a : A) → B a) (p : x ≡ y) →
       PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)
test : (x y : Nat) → x ≡ y → suc y ≡ suc x
test x y p = cong suc |}
        ^ proof ^ "\n"
      in
      Source_cases.accepts ~bare:true ~options:cubical
        (source "(rev (Hidden.keep p))");
      Source_cases.rejects ~bare:true ~options:cubical
        (source "(Hidden.keep p)") "!=<");
  it "should infer an overloaded successor over a recursive path" (fun () ->
      let congruence =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data Fin : ℕ → Set where
  zero : {n : ℕ} → Fin (suc n)
  suc : {n : ℕ} → Fin n → Fin (suc n)
cong : {A : Set} {B : A → Set} {x y : A} (f : (a : A) → B a) (p : x ≡p y) →
       PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)
same : (n : ℕ) → n ≡p n
same zero i = 0
same (suc n) = cong suc |}
      in
      accepts ~options:cubical (congruence ^ "(same n)\n");
      rejects ~options:cubical (congruence ^ "(same (suc n))\n") "!=<");
  it "should infer an overloaded successor after projecting a recursive path"
    (fun () ->
      let source call =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data Fin : Nat → Set where
  zero : {n : Nat} → Fin (suc n)
  suc : {n : Nat} → Fin n → Fin (suc n)
record Cell : Set where
  constructor cell
  field val : Nat
open Cell
cong : {A : Set} {B : A → Set} {x y : A} (f : (a : A) → B a) (p : x ≡ y) →
       PathP (λ i → B (p i)) (f x) (f y)
cong f p i = f (p i)
lift : {x y : Cell} → val x ≡ val y → x ≡ y
lift p i = cell (p i)
same : (n : Nat) → cell n ≡ cell n
same zero i = cell 0
same (suc n) = lift (cong suc (cong val |}
        ^ call ^ "))\n"
      in
      Source_cases.accepts ~bare:true ~options:cubical (source "(same n)");
      Source_cases.rejects ~bare:true ~options:cubical (source "(same (suc n))")
        "!=<");
  it "should compare nested path applications under eta" (fun () ->
      let square point =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
flat : (n : ℕ) → n ≡p n
flat n i = n
test : (n : ℕ) (p : flat n ≡p flat n) (i : I) → p i ≡p p i
test n p i k j = p i |}
        ^ point ^ "\n"
      in
      accepts ~options:cubical (square "j");
      rejects ~options:cubical (square "(~ j)") "at the endpoint i0");
  it "should compare partial functions on the intersection of their faces"
    (fun () ->
      let system right =
        interval
        ^ {|
identity : ℕ → ℕ
identity n = n
test : (i j : I) → Partial (i ∨ j) (ℕ → ℕ)
test i j (i = i1) = primTransp (λ _ → ℕ) i0
test i j (j = i1) = |}
        ^ right ^ "\n"
      in
      accepts ~options:cubical (system "identity");
      rejects ~options:cubical (system "suc") "!= suc");
  it "should check systems against partial element types" (fun () ->
      accepts ~options:cubical
        (interval
       ^ "ends : (i : I) → Partial (i ∨ ~ i) Bool\n\
          ends i (i = i0) = true\n\
          ends i (i = i1) = false\n\
          ends′ : (i : I) → Partial (i ∨ ~ i) Bool\n\
          ends′ i = λ where\n\
         \  (i = i0) → true\n\
         \  (i = i1) → false\n\
          overlapping : (i j : I) → Partial (~ i ∨ i ∨ (i ∧ j)) Bool\n\
          overlapping i j = λ where\n\
         \  (i = i1) → true\n\
         \  (i = i1) (j = i1) → true\n\
         \  (i = i0) → false\n\
          nowhere : {A : Set} → Partial i0 A\n\
          nowhere = λ ()\n\
          at0 : ends i0 1=1 ≡ true\n\
          at0 = refl\n\
          at1 : ends′ i1 1=1 ≡ false\n\
          at1 = refl\n\
          union : primPOr i0 i1 {A = λ _ → ℕ} (λ _ → 0) (λ _ → 1) 1=1 ≡ 1\n\
          union = refl\n\
          union′ : (i j : I) → primPOr i1 j {A = λ _ → ℕ} (λ _ → 0) (λ _ → 1) \
          1=1 ≡ 0\n\
          union′ i j = refl\n\
          right : (i : I) → primPOr i i1 {A = λ _ → ℕ} (λ _ → 0) (λ _ → 1) 1=1 \
          ≡ 1\n\
          right i = refl\n\
          left : (i : I) (o : IsOne i) →\n\
         \  primPOr i i0 {A = λ _ → ℕ} (λ _ → 0) (λ _ → 1) o ≡ 0\n\
          left i o = refl\n");
      (* A clause is checked where its face holds: [a : A i0] has type [A i]
         there. *)
      accepts ~options:cubical
        (interval
       ^ "start : (A : I → Set) (a : A i0) (i : I) → Partial (~ i) (A i)\n\
          start A a i (i = i0) = a\n");
      rejects ~options:cubical
        (interval
       ^ "clash : (i j : I) → Partial (i ∨ (i ∧ j)) Bool\n\
          clash i j = λ where\n\
         \  (i = i1) → true\n\
         \  (i = i1) (j = i1) → false\n")
        "true != false of type Bool";
      rejects ~options:cubical
        (interval
       ^ "half : (i : I) → Partial (i ∨ ~ i) Bool\nhalf i (i = i0) = true\n")
        "!= primINeg i of type I";
      (* The interval is a De Morgan algebra, not a Boolean one. *)
      rejects ~options:cubical
        (interval
       ^ "whole : (i : I) → Partial i1 Bool\n\
          whole i (i = i0) = true\n\
          whole i (i = i1) = false\n")
        "of type I";
      accepts ~options:cubical
        (interval
       ^ "both : (i j : I) → Partial (i ∧ j) Bool\n\
          both i j = λ where ((i ∧ j) = i1) → true\n\
          corner : (i j : I) → Partial (~ i ∧ j) Bool\n\
          corner i j = λ where ((i ∨ ~ j) = i0) → true\n");
      rejects ~options:cubical
        (interval
       ^ "bad : (i j : I) → Partial (i ∧ j) Bool\n\
          bad i j = λ where ((i ∨ j) = i1) → true\n")
        "not a single conjunction";
      rejects ~options:cubical
        (interval
       ^ "bad : (i j : I) → Partial j Bool\n\
          bad i j = λ where ((i ∨ ~ j) = i0) → true\n")
        "of type I";
      rejects ~options:cubical
        (interval
       ^ "bad : (i j : I) → Partial i Bool\n\
          bad i j = λ { ((i ∧ j) = i1) → true ; (i = i1) → false }\n")
        "true != false of type Bool";
      rejects ~options:cubical
        (interval
       ^ "bad : (i j : I) → Partial i Bool\nbad i j = λ where (i = j) → true\n"
        )
        "endpoint is not i0 or i1";
      rejects ~options:cubical
        (interval
       ^ "bad : (i : I) → Partial i0 Bool\n\
          bad i = λ where (i = i0) (i = i1) → true\n")
        "contradict each other";
      rejects ~options:cubical
        (interval
       ^ "bad : (b : Bool) (i : I) → Partial i Bool\n\
          bad b i = λ where (b = i1) → true\n")
        "b is not of type I";
      rejects ~options:cubical
        (interval
       ^ "postulate use : {φ : I} → Partial φ Bool → Bool\n\
          bad : (i : I) → Partial (~ i) Bool\n\
          bad i = λ where (i = i0) → use (λ where (i = i1) → true)\n")
        "a variable that already has a value";
      rejects ~options:cubical
        (interval ^ "bad : (i : I) → Bool\nbad i = λ where (i = i1) → true\n")
        "a system needs a partial element type, not Bool";
      rejects ~options:cubical
        (interval
       ^ "bad : (i : I) → ℕ → Bool\nbad i = λ where (i = i1) → true\n")
        "a system needs a partial element type";
      (* An irrelevant domain is not IsOne either; Agda 2.8.0 reports that
         splitting on partial elements needs the type Partial. *)
      rejects ~options:cubical
        (interval
       ^ "bad : (i : I) → .ℕ → Bool\nbad i = λ where (i = i1) → true\n")
        "a system needs a partial element type";
      rejects ~options:cubical
        (interval
       ^ "bad : (i : I) → Partial i Bool\nbad i = λ where (x = i1) → true\n")
        "not in scope: x");
  rejects ~options:cubical "bad : Set → Set\nbad = λ where (x = y) → x\n"
    "unsupported: cubical face constraints";
  (* Clauses with auxiliary declarations are not read as a system. *)
  rejects ~options:cubical
    (interval
   ^ "bad : (i : I) → Partial i Bool\nbad i (i = i1) = b\n  where b = true\n")
    "unsupported: cubical face constraints";
  (* Clauses with different patterns make separate systems. *)
  rejects ~options:cubical
    (interval
   ^ "bad : (i : I) → Partial (i ∨ ~ i) Bool\n\
      bad i (i = i0) = true\n\
      bad j (j = i1) = false\n")
    "of type I";
  accepts ~options:cubical
    (interval ^ "nowhere : {A : Set} → Partial i0 A\nnowhere ()\n");
  rejects ~options:cubical
    (interval ^ "bad : (i : I) → Partial i Bool\nbad i ()\n")
    "IsOne i: it is not a defined datatype";
  (* A module that stands in for a cubical builtin module binds its
     builtins only with upstream's types and in upstream's order. *)
  let standing_in ~name body fragment =
    let load name =
      match Library.find name with
      | Some text ->
          Elab.Loaded
            ("<builtin>/" ^ name, Source.of_string text, Elab.No_library)
      | None -> Elab.Missing
    in
    let text =
      "{-# OPTIONS --cubical #-}\nmodule " ^ name ^ " where\n" ^ body
    in
    match
      Elab.check (Elab.session ()) ~load
        ~path:(String.map (function '.' -> '/' | c -> c) name ^ ".agda")
        (Parse.parse (Lex.scan (Source.of_string text)))
    with
    | (_ : Warnings.report list) -> failf "accepted:\n%s" text
    | exception Elab.Error diagnostic ->
        require
          (contains diagnostic.message fragment)
          (Printf.sprintf "expected %S in the message %S" fragment
             diagnostic.message)
  in
  let primitive_module body =
    standing_in ~name:"Agda.Primitive.Cubical"
      ("{-# BUILTIN INTERVAL I #-}\n" ^ body)
  in
  it "should infer a path from its line only when both endpoints agree"
    (fun () ->
      let example boundary =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n\
           postulate\n\
          \  F : (I → Set) → Set\n\
          \  pick : {X Y : Set} {P : X ≡p " ^ boundary
        ^ "} → F (λ i → P i) → X ≡p Y\n\
           infer : (X Y : Set) (P : X ≡p Y) → F (λ i → P i) → X ≡p Y\n\
           infer X Y P p = pick p\n"
      in
      accepts ~options:cubical (example "Y");
      rejects ~options:cubical (example "X") "unsolved metavariable");
  it "should compare named paths at a fresh point" (fun () ->
      let example path =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
module _ {A : Set} (x : A) (p : x ≡p x) where
  fixed : x ≡p x
  fixed i = x
  flip : x ≡p x → x ≡p x
  flip q i = q (~ i)
  test : fixed ≡p flip |}
        ^ path ^ "\n  test i = fixed\n"
      in
      accepts ~options:cubical (example "fixed");
      rejects ~options:cubical (example "p") "at the endpoint i1");
  it "should check deferred local interval clauses before leaving a block"
    (fun () ->
      let example rhs =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
test : zero ≡p zero
test = use
  where
  line : _
  line i = |}
        ^ rhs ^ {|
  use : zero ≡p zero
  use = line
|}
      in
      accepts ~options:cubical (example "zero");
      rejects ~options:cubical (example "suc zero") "at the endpoint i0";
      rejects ~options:cubical (example "absent") "not in scope");
  it "should check path lambdas, applications, and interval clauses" (fun () ->
      let path =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n\
           reflp : {A : Set} {x : A} → x ≡p x\n\
           reflp {x = x} = λ i → x\n\
           sym : {A : Set} {x y : A} → x ≡p y → y ≡p x\n\
           sym p = λ i → p (~ i)\n\
           cong : {A B : Set} (f : A → B) {x y : A} → x ≡p y → f x ≡p f y\n\
           cong f p i = f (p i)\n"
      in
      accepts ~options:cubical
        (path
       ^ "at0 : {A : Set} {x y : A} (p : x ≡p y) → p i0 ≡ x\n\
          at0 p = refl\n\
          inner : {A : Set} {x y : A} (p : x ≡p y) (i : I) →\n\
         \  cong (λ a → a) p i ≡ p i\n\
          inner p i = refl\n\
          outer : {A : Set} {x y : A} (p : x ≡p y) (i : I) →\n\
         \  p i ≡ cong (λ a → a) p i\n\
          outer p i = refl\n\
          at1 : {A : Set} {x y : A} (p : x ≡p y) → sym p i0 ≡ y\n\
          at1 p = refl\n\
          symsym : {A : Set} {x y : A} (p : x ≡p y) → sym (sym p) ≡p p\n\
          symsym p = reflp\n\
          congid : {A : Set} {x y : A} (p : x ≡p y) → cong (λ a → a) p ≡p p\n\
          congid p = reflp\n\
          eta : {A : Set} {x y : A} (p : x ≡p y) →\n\
         \  _≡_ {A = x ≡p y} (λ i → p i) p\n\
          eta p = refl\n\
          funExt : {A B : Set} {f g : A → B} → ((a : A) → f a ≡p g a) → f ≡p g\n\
          funExt h i a = h a i\n\
          square : {A : Set} {x : A} → PathP (λ i → x ≡p x) reflp reflp\n\
          square {x = x} i j = x\n\
          meets : {A : Set} {x y : A} (p : x ≡p y) → PathP (λ i → x ≡p p i) \
          reflp p\n\
          meets p i j = p (i ∧ j)\n\
          congcomp : {A B C : Set} (f : A → B) (g : B → C) {x y : A}\n\
         \  (p : x ≡p y) → cong (λ a → g (f a)) p ≡p cong g (cong f p)\n\
          congcomp f g p = reflp\n\
          two : PathP (λ i → ℕ) 1 1\n\
          two = λ _ → 1\n");
      rejects ~options:cubical
        (path ^ "bad : {A : Set} {x y : A} → x ≡p y\nbad {x = x} = λ i → x\n")
        "!= y of type";
      rejects ~options:cubical
        (path
       ^ "stay : {A : Set} {x : A} → x ≡p x\nstay {x = x} = λ (i : I) → x\n")
        "a lambda with a typed binder is a function";
      rejects ~options:cubical
        (path ^ "stay : {A : Set} {x : A} → x ≡p x\nstay {x = x} = λ {i} → x\n")
        "a path lambda binds one explicit interval variable";
      rejects ~options:cubical
        (path ^ "bad : {A : Set} {x y : A} → x ≡p y\nbad {x = x} i = x\n")
        "at the endpoint i1 of the path";
      rejects ~options:cubical
        (path
       ^ "data B : Set where\n\
         \  t f : B\n\
          bad : B → t ≡p t\n\
          bad t i = t\n\
          bad x = reflp\n")
        "do not all bind its interval variable";
      (* Paths of different endpoints are different. *)
      rejects ~options:cubical
        (path
       ^ "data B : Set where\n\
         \  t f : B\n\
          bad : (p : t ≡p f) → p i0 ≡ f\n\
          bad p = refl\n")
        "!=";
      rejects ~options:cubical
        (path
       ^ "data B : Set where\n\
         \  t f : B\n\
          bad : (p : t ≡p t) (i : I) → p i ≡ t\n\
          bad p i = refl\n")
        "!=";
      rejects ~options:cubical
        (path
       ^ "bad : {A : Set} {x : A} → x ≡p x → x ≡p x\n\
          bad p i with p i\n\
          ... | y = y\n")
        "rewrite or with in a clause that binds an interval variable";
      rejects ~options:cubical "postulate _~_ : Set\n{-# BUILTIN PATH _~_ #-}\n"
        "a PATH builtin outside Agda.Builtin.Cubical.Path";
      rejects "postulate _~_ : Set\n{-# BUILTIN PATH _~_ #-}\n"
        "the PATH builtin needs --cubical";
      standing_in ~name:"Agda.Builtin.Cubical.Path" "{-# BUILTIN PATH _~_ #-}\n"
        "not in scope: _~_");
  it "should check both faces after abstracting a path's later arguments"
    (fun () ->
      let total branch =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
total : (P : Bool → Bool) → ((x : Bool) → P x ≡p false) → P ≡p (λ _ → false)
total P never i x with P x | never x
... | false | _ = false
... | true  | q = |}
        ^ branch ^ "\n"
      in
      accepts ~options:cubical (total "q i");
      rejects ~options:cubical (total "false") "at the endpoint i0";
      rejects ~options:cubical (total "true") "at the endpoint i1");
  it "should preserve constructor faces under nested with-clauses" (fun () ->
      let split last =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data Segment : Set where
  a b : Segment
  edge : a ≡p b
go : (f : Bool → Bool) → Segment → Bool
go f a with f true
... | true = true
... | false = false
go f b with f true
... | true = true
... | false = false
go f (edge i) with f true with f false
... | true | true = true
... | true | false = true
go f (edge i) | false | true = false
go f (edge i) | false | false = |}
        ^ last ^ "\n"
      in
      accepts ~options:cubical (split "false");
      rejects ~options:cubical (split "true") "at the endpoint i0");
  it "should check cubical subtypes and compare partial elements on faces"
    (fun () ->
      let sub =
        interval
        ^ "open import Agda.Builtin.Cubical.Sub renaming (primSubOut to outS)\n\
           ends : (i : I) → Partial (i ∨ ~ i) Bool\n\
           ends i (i = i0) = true\n\
           ends i (i = i1) = false\n\
           ends′ : (i : I) → Partial (~ i ∨ i) Bool\n\
           ends′ i (i = i1) = false\n\
           ends′ i (i = i0) = true\n"
      in
      accepts ~options:cubical
        (sub
       ^ "out-in : {A : Set} {φ : I} (x : A) → outS {φ = φ} (inS x) ≡ x\n\
          out-in x = refl\n\
          out-one : {A : Set} {u : Partial i1 A} (x : Sub A i1 u) →\n\
         \  outS x ≡ u 1=1\n\
          out-one x = refl\n\
          stuck : {A : Set} (φ : I) {u : Partial φ A} (x : Sub A φ u) →\n\
         \  outS x ≡ outS x\n\
          stuck φ x = refl\n\
          same : (i : I) → Sub Bool (i ∨ ~ i) (λ _ → true) →\n\
         \  Sub Bool (i ∨ ~ i) (λ { (i = i0) → true ; (i = i1) → true })\n\
          same i x = x\n\
          swap : (i : I) → Sub Bool (i ∨ ~ i) (ends i) →\n\
         \  Sub Bool (i ∨ ~ i) (ends′ i)\n\
          swap i x = x\n\
          start : Sub Bool i1 (λ _ → true) → Sub Bool (i0 ∨ i1) (λ _ → true)\n\
          start x = x\n");
      rejects ~options:cubical
        (sub ^ "bad : (i : I) → Sub Bool (i ∨ ~ i) (ends i)\nbad i = inS true\n")
        "!=";
      rejects ~options:cubical
        (sub
       ^ "bad : (i : I) → Sub Bool (i ∨ ~ i) (λ _ → true) →\n\
         \  Sub Bool (i ∨ ~ i) (ends i)\n\
          bad i x = x\n")
        "!=";
      rejects ~options:cubical
        (interval ^ "{-# BUILTIN SUB Sub #-}\n")
        "previous binding to Agda.Builtin.Cubical.Sub";
      rejects ~options:cubical
        (interval ^ "primitive\n  primSubOut : I\n")
        "declared only by Agda.Builtin.Cubical.Sub";
      standing_in ~name:"Agda.Builtin.Cubical.Sub"
        "open import Agda.Primitive.Cubical\n\
         {-# BUILTIN SUB Sub #-}\n\
         postulate inS : I\n\
         {-# BUILTIN SUBIN inS #-}\n"
        "SUBIN does not have the type of the builtin");
  it "should use the expected composition carrier when checking Glue sides"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source endpoint side base =
        Printf.sprintf
          {|open import Agda.Primitive.Cubical renaming (primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool
eq : Bool ≃ Bool
fst eq n = n
fst (equiv-proof (snd eq) n) = n , (λ _ → n)
snd (equiv-proof (snd eq) n) (x , p) i = p (~ i) , λ j → p (~ i ∨ j)
G : I → Set
G i = primGlue Bool {φ = i} (λ _ → Bool) (λ _ → eq)
test : (j : I) (x : G j) → PathP (λ _ → Σ Bool (λ _ → G j)) (true , x) (%s , x)
test j x k = primHComp
  (λ l → λ { (k = i0) → (true , prim^glue (λ { (j = i1) → %s }) (prim^unglue {φ = j} x))
           ; (k = i1) → (true , x) })
  (%s , x)
|}
          endpoint side base
      in
      Source_cases.accepts ~options ~bare:true (source "true" "x" "true");
      let reject program = Source_cases.rejects ~options ~bare:true program in
      reject (source "true" "false" "true") "on the glue face";
      reject (source "true" "x" "false") "false , x !=";
      reject (source "false" "x" "true") "at the endpoint i1");
  it "should infer the face of a local system from its use in hcomp" (fun () ->
      let source last =
        interval ^ "use : I → ℕ\nuse i = primHComp sys 0\n  where\n"
        ^ "    sys = λ { j (i = i0) → 0 ; j (i = i1) → " ^ last ^ " }\n"
      in
      accepts ~options:cubical (source "0");
      rejects ~options:cubical (source "1") "0 != 1";
      accepts ~options:cubical
        (interval
       ^ {|
open import Agda.Builtin.Cubical.Equiv
asEquiv : (P : I → Set) → P i0 ≃ P i1
asEquiv P = pathToEquiv P
|}
        ));
  it "should infer the path under a reversed coordinate and check its ends"
    (fun () ->
      let source line =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
rev : {x y : Nat} → x ≡ y → y ≡ x
rev p i = p (primINeg i)
data Wrap {x y : Nat} (p : x ≡ y) : Set where
  wrap : Wrap p
revWrap : {x y : Nat} (p : x ≡ y) → Wrap (rev p)
revWrap p = wrap
test : {x y : Nat} (p : x ≡ y) → Wrap p
|}
        ^ line ^ "\n"
      in
      Source_cases.accepts ~bare:true ~options:cubical
        (source "test p = revWrap _");
      Source_cases.rejects ~bare:true ~options:cubical
        (source "test {x} {y} p = revWrap {x} {y} _")
        "!=<");
  it "should compose paths at a point with both endpoints fixed" (fun () ->
      let source face left right =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
point : (i : I) {x y : Nat} (p : x ≡ y) → x ≡ y
point i {x} {y} p j =
  primHComp (λ k → λ { (i = |}
        ^ face
        ^ {|) → p j
                     ; (j = i0) → x
                     ; (j = i1) → y }) (p j)
test : (i : I) {x y : Nat} (p q : x ≡ y) →
       |}
        ^ left ^ " ≡ " ^ right ^ "\ntest i p q = refl\n"
      in
      let comp = "primHComp {A = x ≡ y} {φ = i} (λ _ _ → p) p" in
      let point = "point i p" in
      Source_cases.accepts ~bare:true ~options:cubical (source "i1" comp point);
      Source_cases.accepts ~bare:true ~options:cubical (source "i1" point comp);
      Source_cases.rejects ~bare:true ~options:cubical (source "i0" comp point)
        "!=<";
      Source_cases.rejects ~bare:true ~options:cubical
        (source "i1" comp "point i q")
        "!=<");
  it "should keep transport levels inferred under the argument of a map"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source body =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
keep : ∀ {a b} {X : Set a} {Y : X → Set b} (u : (x : X) → Y x) (x : X) → Y x
keep u x = u x
box : ∀ {b} {Y : Set b} → Y → Y
box y = primHComp {φ = i0} (λ _ → λ ()) y
through : ∀ {a b} {X : Set a} {Y : Set b} (f : X → Y) (x : X) → box (f x) ≡ box (f x)
through f x i = box (f x)
test : ∀ {a b} {A : Set a} {P : A → Set b} (s : (x : A) → P x)
     → (λ i → box s) ≡ through (λ (k : (x : A) → P x) → keep k) s
test s i j = |}
        ^ body ^ "\n"
      in
      Source_cases.accepts ~bare:true ~options (source "box s");
      Source_cases.rejects ~bare:true ~options (source "s") "at the endpoint i0";
      Source_cases.rejects ~bare:true ~options (source "_")
        "unsolved metavariable");
  it "should apply a projected function after neutral composition" (fun () ->
      let source argument =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
record R : Set where
  field run : ℕ → ℕ
use : I → R → ℕ
use i r = R.run (primHComp {φ = i} (λ _ _ → r) r) 0
test : (i : I) (r : R) → use i r ≡p use i r
test i r _ = R.run (primHComp {φ = i} (λ _ _ → r) r) |}
        ^ argument ^ "\n"
      in
      accepts ~options:cubical (source "0");
      rejects ~options:cubical (source "1") "at the endpoint i0");
  it "should retain scoped hidden levels in a transported arrow" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source argument =
        {|
open import Agda.Primitive
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
tr : ∀ {a} {A : Set a} → A → A
tr {A = A} x = primTransp (λ _ → A) i0 x
data W {a b} {A : Set a} {B : Set b} (f : A → B) : Set (a ⊔ b) where
  box : A → W f
test : ∀ {a b} (A : Set a) (B : Set b) (f : A → B) →
      primTransp (λ _ → A → W f) i0 box ≡ (λ x → box (tr (tr x)))
test A B f i x = box |}
        ^ argument ^ "\n"
      in
      Source_cases.accepts ~bare:true ~options (source "(tr (tr x))");
      List.iter
        (fun argument ->
          Source_cases.rejects ~bare:true ~options (source argument)
            "at the endpoint i0")
        [ "x"; "(tr x)" ]);
  let universe =
    {|module Universe where
open import Agda.Builtin.Cubical.HCompU
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Sub
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
|}
  in
  it "should compute universe gluing and quantify interval faces" (fun () ->
      Source_cases.accepts ~options:cubical ~bare:true
        (universe
       ^ {|
choose : (i : I) → Nat → Nat
choose i n = prim^unglueU {φ = i} {T = λ _ _ → Nat} {A = inS Nat}
              (prim^glueU {φ = i} {T = λ _ _ → Nat} {A = inS Nat} (λ _ → n) n)

roundtrip : ∀ i n → choose i n ≡ n
roundtrip i n j = n

total : ∀ n → prim^glueU {φ = i1} {T = λ _ _ → Nat} {A = inS Nat} (λ _ → n) n ≡ n
total n j = n

back : ∀ n → prim^unglueU {φ = i1} {T = λ _ _ → Nat} {A = inS Nat} n ≡ n
back n j = n

quantified : (i : I) → IsOne (primFaceForall (λ j → primIMax i (primINeg j))) → IsOne i
quantified i p = p
|}
        ));
  it "should refresh dependent sibling fields on a path constructor face"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source endpoint =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.HCompU
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Bool
data D : Set where
  a b : D
  seg : a ≡ b
E : (p : Bool ≡ Nat) → D → Set
E p a = Bool
E p b = Nat
E p (seg i) = p i
use : (p : Bool ≡ Nat) (cast : (i : I) → p i → Bool) → Σ D (E p) → Bool
use p cast (a , x) = cast i0 x
use p cast (b , x) = cast i1 x
use p cast (seg i , x) = primHComp (λ j → λ { (i = i0) → cast i0 x ; (i = i1) → cast |}
        ^ endpoint ^ {| x }) (cast i x)
|}
      in
      Source_cases.accepts ~options ~bare:true (source "i1");
      Source_cases.rejects ~options ~bare:true (source "i0") "Nat !=< Bool");
  it "should compare record compositions mapped by a parameterized split"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source side base argument =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.HCompU
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
data D : Set where
  pt : D
  loop : pt ≡ pt
P : Set
P = Σ D (λ _ → Nat)
f : Nat → D → P
f n pt = pt , n
f n (loop i) = loop i , n
q : pt ≡ pt
q i = primHComp (λ j → λ { (i = i0) → pt ; (i = i1) → loop j }) (loop i)
r : (n : Nat) → (pt , n) ≡ (pt , n)
r n i = primComp (λ _ → P) (λ j → λ { (i = i0) → pt , n ; (i = i1) → |}
        ^ side ^ {| , n }) (|} ^ base
        ^ {| , n)
test : (n : Nat) (i : I) → f n (q i) ≡ r |} ^ argument
        ^ {| i
test n i k = r |} ^ argument ^ {| i
|}
      in
      Source_cases.accepts ~options ~bare:true (source "loop j" "loop i" "n");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i0"
      in
      reject (source "pt" "loop i" "n");
      reject (source "loop j" "pt" "n");
      reject (source "loop j" "loop i" "(suc n)"));
  it "should compare compositions mapped back into a parameterized datatype"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source side base argument =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.HCompU
open import Agda.Builtin.Nat
data D (A : Set) : Set where
  pt : D A
  loop : A → pt ≡ pt
f : Nat → D Nat → D Nat
f n pt = pt
f n (loop m i) = loop n i
q : pt {Nat} ≡ pt
q i = primHComp (λ j → λ { (i = i0) → pt ; (i = i1) → loop zero j }) (loop zero i)
r : (n : Nat) → pt {Nat} ≡ pt
r n i = primComp (λ _ → D Nat) (λ j → λ { (i = i0) → pt ; (i = i1) → |}
        ^ side ^ {| }) (|} ^ base ^ {|)
test : (n : Nat) (i : I) → f |}
        ^ argument ^ {| (q i) ≡ r n i
test n i k = r n i
|}
      in
      Source_cases.accepts ~options ~bare:true
        (source "loop n j" "loop n i" "n");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i0"
      in
      reject (source "loop zero j" "loop n i" "n");
      reject (source "loop n j" "loop zero i" "n");
      reject (source "loop n j" "loop n i" "(suc n)"));
  it "should keep captured slots until a path lambda checks its boundaries"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source left =
        Printf.sprintf
          {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data D : Set where
  l r : D
  push : l ≡ r
test : D → (x : D) → l ≡ x
test unused = λ { l i → %s ; r i → push i ; (push j) i → push (primIMin i j) }
|}
          left
      in
      Source_cases.accepts ~options ~bare:true (source "l");
      Source_cases.rejects ~options ~bare:true
        (source "push (primIMin i (primINeg i))")
        "!=<");
  it "should compose functions at the generalized codomain level" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source fn =
        Printf.sprintf
          {|open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
variable
  ℓ : Level
  A B : Set ℓ
copy : (f : A → B) → (a : A) → B
copy f = λ x → f x
module _ {l m : Level} {X : Set l} {Y : Set m} (f g : X → Y) (a : X) (i : I) where
  point : Y
  point = primHComp {φ = i} (λ j o → %s a) (%s a)
  p : copy f ≡ copy f
  p j = copy f
  law : primHComp {φ = i} (λ j o → p j) (p i0) a ≡ point
  law j = point
|}
          fn fn
      in
      Source_cases.accepts ~options ~bare:true (source "f");
      Source_cases.rejects ~options ~bare:true (source "g") "at the endpoint i0");
  it "should follow the filler when a higher inductive split returns a path"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prelude =
        {|module Demo where
open import Agda.Primitive.Cubical using (I; i0; i1; primComp; primHComp; primIMin; primIMax; primINeg; primPOr)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
data S : Set where
  b : S
  l : b ≡ b
follow : (x : S) → x ≡ x
follow b = λ _ → b
follow (l i) = λ _ → l i
box : I → S
box i = primHComp {φ = i} (λ j o → l j) b
fill : I → I → S
fill i k = primHComp {φ = primIMax i (primINeg k)}
  (λ j → primPOr i (primINeg k) (λ o → l (primIMin k j)) (λ o → b)) b
step : (i : I) → box i ≡ box i
step i = primComp (λ k → fill i k ≡ fill i k) {φ = i} (λ j o → follow (fill i j)) (follow b)
|}
      in
      let accept body =
        Source_cases.accepts ~bare:true ~options (prelude ^ body)
      in
      accept {|
test : (i : I) → follow (box i) ≡ step i
test i j = step i
|};
      accept
        {|
test : (i k : I) → follow (box i) k ≡ step i k
test i k j = step i k
|};
      Source_cases.rejects ~bare:true ~options
        (prelude
       ^ {|
test : (i : I) → follow (box i) ≡ (λ _ → box i)
test i j = λ _ → box i
|}
        )
        "at the endpoint i0";
      Source_cases.rejects ~bare:true ~options
        (prelude
       ^ {|
empty : (i : I) → box i ≡ box i
empty i = primComp (λ k → fill i k ≡ fill i k) {φ = i0} (λ j o → follow (fill i j)) (follow b)
test : (i : I) → follow (box i) ≡ empty i
test i j = empty i
|}
        )
        "!=");

  it
    "should infer a square before eta adds another interval and check both \
     edges" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source left right result equation =
        Printf.sprintf
          {|module Demo where
open import Agda.Primitive.Cubical using (I)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
data S : Set where
  b : S
  l : b ≡ b
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
family : I → Set
family i = l i ≡ l i
side : b ≡ b
side i = b
extend : PathP family %s %s → %s
extend p i = p i
check : (p : PathP family %s %s) → %s → S
check p q = b
test : S
test = check _ refl
|}
          left right result left right equation
      in
      let path = "PathP family side side" and fn = "(i : I) → family i" in
      let eq = "extend p ≡ (λ i k → l i)" in
      let accept ty equation =
        Source_cases.accepts ~bare:true ~options
          (source "side" "side" ty equation)
      in
      accept path eq;
      accept path "(λ i k → l i) ≡ extend p";
      accept fn eq;
      let reject left right =
        Source_cases.rejects ~bare:true ~options (source left right fn eq)
          "unsolved metavariable"
      in
      reject "l" "side";
      reject "side" "l");

  it "should preserve lossy inference of the first edge of a reoriented cube"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical --lossy-unification #-}\n" in
      let source =
        {|module Demo where
open import Agda.Primitive.Cubical using (I; i0; i1)
open import Agda.Builtin.Cubical.Path using (_≡_; PathP)
cong : {X Y : Set} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
cong f p i = f (p i)
SquareP :
  (A : I → I → Set)
  {a₀₀ : A i0 i0} {a₀₁ : A i0 i1} (a₀₋ : PathP (λ j → A i0 j) a₀₀ a₀₁)
  {a₁₀ : A i1 i0} {a₁₁ : A i1 i1} (a₁₋ : PathP (λ j → A i1 j) a₁₀ a₁₁)
  (a₋₀ : PathP (λ i → A i i0) a₀₀ a₁₀) (a₋₁ : PathP (λ i → A i i1) a₀₁ a₁₁)
  → Set
SquareP A a₀₋ a₁₋ a₋₀ a₋₁ = PathP (λ i → PathP (λ j → A i j) (a₋₀ i) (a₋₁ i)) a₀₋ a₁₋
module _ {A B : Set}{a : A}(f : A → B) where
  goal : {b c : A}{a' b' c' : B}
    (pa : f a ≡ a')(pb : f b ≡ b')(pc : f c ≡ c')
    {p  : a  ≡ b }(q  r  : b  ≡ c )
    {p' : a' ≡ b'}{q' r' : b' ≡ c'}
    (h   : PathP (λ i → pa i ≡ pb i) (cong f p) p')
    (h'  : PathP (λ i → pb i ≡ pc i) (cong f q) q')
    (h'' : PathP (λ i → pb i ≡ pc i) (cong f r) r')
    (sqr  : PathP (λ i → p  i ≡ q  i) p  r)
    (sqr' : PathP (λ i → p' i ≡ q' i) p' r')
    → Set
  goal pa pb pc q r h h' h'' sqr sqr' = B
  make :
    (b : A)(p : a ≡ b)
    (c : A)(q : b ≡ c)
    (a' : B)(pa : f a ≡ a')
    (b' : B)(pb : f b ≡ b')
    (c' : B)(pc : f c ≡ c')
    (r : b ≡ c)(sqr  : PathP (λ i → p  i ≡ q  i) p r)
    (p' : a' ≡ b')(h   : PathP (λ i → pa i ≡ pb i) (cong f p) p')
    (q' : b' ≡ c')(h'  : PathP (λ i → pb i ≡ pc i) (cong f q) q')
    (r' : b' ≡ c')(h'' : PathP (λ i → pb i ≡ pc i) (cong f r) r')
    (sqr' : PathP (λ i → p' i ≡ q' i) p' r')
    (hsqr : SquareP (λ i j → h i j ≡ h' i j) (λ i j → f (sqr i j)) sqr' h h'')
    → goal pa pb pc q r h h' h'' sqr sqr'
  make b p c q a' pa b' pb c' pc r sqr p' h q' h' r' h'' sqr' hsqr = a'
  use :
    ∀ {b c a' b' c' pa pb pc} p q r {p' q' r' h h' h''} sqr {sqr'}
    (hsqr : SquareP (λ i j → f (sqr i j) ≡ sqr' i j)
      (λ i j → h j i) (λ i j → h'' j i) (λ i j → h j i) (λ i j → h' j i))
    → goal {b = b} {c = c} {a' = a'} {b' = b'} {c' = c'}
        pa pb pc q r {p' = p'} {q' = q'} {r' = r'} h h' h'' sqr sqr'
  use {b} {c} {a'} {b'} {c'} {pa} {pb} {pc} p q r {p'} {q'} {r'} {h} {h'} {h''} sqr {sqr'} hsqr =
    make b p c q a' _ b' pb c' pc r sqr p' _ q' h' r' h'' sqr' (λ i j k → hsqr j k i)
|}
      in
      Source_cases.accepts ~bare:true ~options source);

  it "should infer a line on a reconstructed pair only after both faces agree"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let accepts body = Source_cases.accepts ~options ~bare:true body in
      let rejects body =
        Source_cases.rejects ~options ~bare:true body "unsolved metavariable"
      in
      let prelude =
        {|open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Primitive.Cubical using (I)

data S : Set where
  b c : S
  l : b ≡ b
  r : b ≡ c
  t : c ≡ b

Pair : Set
Pair = Σ S (λ _ → S)

refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x

|}
      in
      let line equation =
        prelude
        ^ Printf.sprintf
            {|image : (Pair → b ≡ b) → Pair → I → S
image p x i = p (fst x , snd x) i

check : (p : Pair → b ≡ b) → %s → S
check p _ = b

test : S
test = check _ refl
|}
            equation
      in
      accepts (line "image p ≡ (λ x i → l i)");
      accepts (line "(λ x i → l i) ≡ image p");
      rejects (line "image p ≡ (λ x i → t i)");
      rejects (line "image p ≡ (λ x i → r i)");
      let fields argument rhs =
        prelude
        ^ Printf.sprintf
            {|module _ (f : S → b ≡ b) where
  image : (Pair → b ≡ b) → Pair → Pair → I → S
  image p x y i = p (%s) i

  check : (p : Pair → b ≡ b) → image p ≡ (λ x y i → f (%s) i) → S
  check p _ = b

  test : S
  test = check _ refl
|}
            argument rhs
      in
      accepts (fields "fst x , snd x" "snd x");
      rejects (fields "fst x , fst x" "snd x");
      rejects (fields "fst x , snd y" "snd x");
      rejects (fields "fst x , snd x" "snd y");
      rejects
        (prelude
       ^ {|record No : Set where
  no-eta-equality
  constructor box
  field
    first second : S
open No using (first; second)

module _ (f : No → b ≡ b) where
  image : (No → b ≡ b) → No → I → S
  image p x i = p (box (first x) (second x)) i

  check : (p : No → b ≡ b) → image p ≡ (λ x i → f x i) → S
  check p _ = b

  test : S
  test = check _ refl
|}
        ));

  it "should compare two compositions after the same higher inductive split"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source arg face side base =
        Printf.sprintf
          {|open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data D (A : Set) : Set where
  l r : A → D A
  push : (x : A) → l x ≡ r x
out : {A : Set} → (A → A) → D A → A
out f (l a) = f a
out f (r a) = f a
out f (push a i) = f a
module _ (A : Set) (f g : A → A) (x y : A) (p : x ≡ y) (i k : I) where
  left : A
  left = out f (primHComp {φ = i} (λ j o → l (p j)) (l x))
  test : left ≡ out %s (primHComp {φ = %s} (λ j o → %s) (%s))
  test j = left
|}
          arg face side base
      in
      let accepts body = Source_cases.accepts ~options ~bare:true body in
      accepts (source "f" "i" "r (p j)" "r x");
      accepts (source "f" "i" "push (p j) k" "push x k");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i1"
      in
      reject (source "g" "i" "r (p j)" "r x");
      reject (source "f" "primINeg i" "r (p j)" "r x");
      reject (source "f" "i" "push x k" "push x k");
      reject (source "f" "i" "r (p j)" "r (p (primINeg i))"));
  it "should transport a dependent path pointwise" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source base =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.HCompU
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
module _ (A : I → Set) (x y : (i : I) → A i) (p q : x i0 ≡ y i0) where
  point : x i1 ≡ y i1
  point j = primComp A (λ i → λ { (j = i0) → x i ; (j = i1) → y i }) (|}
        ^ base
        ^ {| j)
  law : primTransp (λ i → x i ≡ y i) i0 p ≡ point
  law = refl
|}
      in
      Source_cases.accepts ~options ~bare:true (source "p");
      Source_cases.rejects ~options ~bare:true (source "q") "!=<");
  it "should read binary comparison tags without forcing unused proofs"
    (fun () ->
      let source apply =
        {|{-# OPTIONS --safe #-}
module Demo where
open import Agda.Builtin.Nat
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
data Flag : Set where
  yes no : Nat → Flag
data Box : Set where
  box : Nat → Box
slow : Nat → Nat
slow zero = zero
slow (suc n) = suc (slow n)
choose : Nat → Nat → Flag
choose m n with m < n | n < m
... | true | _ = yes (slow m)
... | false | true = yes (slow n)
... | false | false = no (slow m)
|}
        ^ apply
        ^ {|
relay : Box → Box → Flag
relay (box m) (box n) with choose m n
... | yes x = no (suc x)
... | no x = yes $ suc x
same : Box → Box → Bool
same m n with relay m n
... | yes _ = true
... | no _ = false
|}
      in
      let common = source {|_$_ : {A B : Set} → (A → B) → A → B
f $ a = f a|} in
      let accept goal = Source_cases.accepts ~bare:true (common ^ goal) in
      let reject goal = Source_cases.rejects ~bare:true (common ^ goal) "!=<" in
      accept
        {|test : same (box 80000) (box 80000) ≡ true
test = refl
other : same (box 80000) (box 80001) ≡ false
other = refl
|};
      reject {|test : same (box 80000) (box 80000) ≡ false
test = refl
|};
      reject {|test : (m n : Box) → same m n ≡ true
test m n = refl
|};
      let get =
        {|get : Box → Box → Nat
get m n with relay m n
... | yes k = k
... | no k = k
|}
      in
      accept (get ^ {|test : get (box 50) (box 50) ≡ 51
test = refl
|});
      reject (get ^ {|test : get (box 50) (box 50) ≡ 50
test = refl
|});
      let ignore_argument =
        source {|_$_ : (Nat → Flag) → Nat → Flag
f $ a = no zero|}
      in
      Source_cases.rejects ~bare:true
        (ignore_argument ^ {|test : same (box 50) (box 50) ≡ true
test = refl
|})
        "!=<");
  it "should project a fixed field after casting along transported reflexivity"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prelude =
        {|
module Demo where
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Cubical.Path using () renaming (_≡_ to Path)
open import Agda.Primitive.Cubical using (I; i0; primTransp)
open import Agda.Builtin.Nat using (Nat; zero; suc)
toEq : {A : Set} {x y : A} → Path x y → x ≡ y
toEq {x = x} p = primTransp (λ i → x ≡ p i) i0 refl
move : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
move P refl b = b
|}
      in
      let accept body =
        Source_cases.accepts ~bare:true ~options (prelude ^ body)
      in
      let reject body =
        Source_cases.rejects ~bare:true ~options (prelude ^ body) "!=<"
      in
      accept
        {|
data Circle : Set where
  base : Circle
  loop : Path base base
test : {A : Set} {x y : A} (p : Path x y) (P : A → Circle → Set) (u : Σ Circle (P x))
     → fst (move (λ z → Σ Circle (P z)) (toEq p) u) ≡ fst u
test p P u = refl
|};
      reject
        {|
data Circle : Set where
  base : Circle
  loop : Path base base
test : {A : Set} {x y : A} (p : Path x y) (P : A → Circle → Set) (u : Σ Circle (P x))
     → fst (move (λ z → Σ Circle (P z)) (toEq p) u) ≡ base
test p P u = refl
|};
      accept
        {|
data Circle : Set where
  base : Circle
  loop : Path base base
test : {A : Set} {x y : A} (p : Path x y) (i : I)
     → fst (move (λ z → Σ Circle (λ _ → Nat)) (toEq p) (loop i , zero)) ≡ loop i
test p i = refl
|};
      accept
        {|
test : {A : Set} {x y : A} (p : Path x y) (P : A → Nat → Set) (u : Σ Nat (P x))
     → fst (move (λ z → Σ Nat (P z)) (toEq p) u) ≡ fst u
test p P u = refl
|};
      accept
        {|
test : {f g : Nat → Nat} (p : Path f g) (n : Nat)
     → fst (move (λ h → Σ Nat (λ k → h k ≡ f n)) (toEq p) (n , refl)) ≡ n
test p n = refl
|};
      accept
        {|
record R (X Y : Set) : Set where
  field get : Y
open R using (get)
test : {A : Set} {x y : A} (p : Path x y) (P : A → Set) (u : R (P x) Nat)
     → get (move (λ z → R (P z) Nat) (toEq p) u) ≡ get u
test p P u = refl
|};
      reject
        {|
test : {A : Set} {x y : A} (p : Path x y) (P : A → Nat → Set) (u : Σ Nat (P x))
     → fst (move (λ z → Σ Nat (P z)) (toEq p) u) ≡ suc (fst u)
test p P u = refl
|};
      reject
        {|
test : {A : Set} {x y : A} (p : x ≡ y) (P : A → Nat → Set) (u : Σ Nat (P x))
     → fst (move (λ z → Σ Nat (P z)) p u) ≡ fst u
test p P u = refl
|};
      reject
        {|
test : {A : Set} {x y : A} (p : Path x y) (q : x ≡ x) (P : A → Nat → Set) (u : Σ Nat (P x))
     → fst (move (λ z → Σ Nat (P z)) {x} {y} (primTransp (λ i → x ≡ p i) i0 q) u) ≡ fst u
test p q P u = refl
|};
      reject
        {|
test : {A B : Set} {x y : A} (p : Path x y) (u : Σ Nat (λ _ → B))
     → snd (move (λ z → Σ Nat (λ _ → B)) (toEq p) u) ≡ snd u
test p u = refl
|};
      reject
        {|
test : {A B : Set} {x y : A} (p : Path x y) (u : Σ B (λ _ → Nat))
     → fst (move (λ z → Σ B (λ _ → Nat)) (toEq p) u) ≡ fst u
test p u = refl
|};
      reject
        {|
record R (X Y : Set) : Set where
  field get : Y
open R using (get)
test : {A B : Set} {x y : A} (p : Path x y) (u : R Nat B)
     → get (move (λ z → R Nat B) (toEq p) u) ≡ get u
test p u = refl
|};
      reject
        {|
twist : {A : Set} (f : (X : Set) → X → X) (P : A → Set) {x y : A} → x ≡ y → P x → P y
twist f P refl b = f _ b
test : {A : Set} {x y : A} (p : Path x y) (P : A → Nat → Set) (u : Σ Nat (P x))
       (f : (X : Set) → X → X) → fst (twist f (λ z → Σ Nat (P z)) (toEq p) u) ≡ fst u
test p P u f = refl
|});

  it "should observe constructor tags through indexed transport" (fun () ->
      let source =
        {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Bool

module _ (A : Set) where
  data R : A → A → Set where
    eq : {x y : A} → x ≡ y → R x y
    lt : {x y : A} → R x y
  wrap : {x y : A} → R x y → Bool → R x y
  wrap (eq _) _ = lt
  wrap lt _ = lt
  tag : {x y : A} → R x y → Bool
  tag (eq _) = false
  tag lt = true
  move : (x y : A) → x ≡ y → R x y → R y y
  move x y p r = primTransp (λ i → R (p i) y) i0 r
|}
      in
      let check goal = Source_cases.accepts ~bare:true (source ^ goal) in
      let reject goal =
        Source_cases.rejects ~bare:true (source ^ goal) "at the endpoint i0"
      in
      check
        {|  direct : (x y : A) (p : x ≡ y) → tag (move x y p (eq p)) ≡ false
  direct x y p i = false
  test : (x y : A) (p : x ≡ y) → tag (wrap (move x y p (eq p)) true) ≡ true
  test x y p i = true
|};
      reject
        {|  test : (x y : A) (p : x ≡ y) → tag (wrap (move x y p (eq p)) true) ≡ false
  test x y p i = false
|};
      reject
        {|  test : (x y : A) (p : x ≡ y) → move x y p lt ≡ lt
  test x y p i = lt
|};
      reject
        {|  test : (x y : A) (p : x ≡ y) (r : R x y) → tag (wrap (move x y p r) true) ≡ true
  test x y p r i = true
|});
  it "should split on a point of a transported loop" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source base endpoint =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Glue
open import Agda.Primitive.Cubical
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
data C : Set where
  b : C
  loop : b ≡ b
code : C → Set
code b = Nat
code (loop i) = Nat
walk : b ≡ b
walk = primTransp (λ _ → b ≡ b) i0 loop
test : primTransp (λ i → code (walk i)) i0 %s ≡ %s
test = λ _ → zero
|}
          base endpoint
      in
      Source_cases.accepts ~options ~bare:true (source "zero" "zero");
      let reject base endpoint =
        Source_cases.rejects ~options ~bare:true (source base endpoint) "!="
      in
      reject "1" "zero";
      reject "zero" "1");
  it "should infer the edges of a square inside a cube" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source point =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data D : Set where
  a b : D
test : {p q : a ≡ a} {s : PathP (λ i → p i ≡ q i) (λ _ → a) (λ _ → a)}
       → PathP (λ i → PathP (λ j → s i j ≡ s i j) (λ _ → p i) (λ _ → q i))
            (λ _ _ → a) (λ _ _ → a) → D
test _ = a
ok : D
ok = test (λ i j k → |}
        ^ point ^ ")\n"
      in
      Source_cases.accepts ~options ~bare:true (source "a");
      Source_cases.rejects ~options ~bare:true (source "b") "!= λ");
  it "should infer a constant edge and check both vertices" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source vertices =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data D : Set where
  north south : D
select : {x y : D} {p : x ≡ y} → PathP (λ i → p i ≡ p i) (λ _ → x) (λ _ → y) → D
select {x} _ = x
test : D
test = select |}
        ^ vertices ^ {|(λ i j → north)
ok : test ≡ north
ok i = north
|}
      in
      Source_cases.accepts ~options ~bare:true (source "");
      List.iter
        (fun vertices ->
          Source_cases.rejects ~options ~bare:true (source vertices) "!= λ")
        [ "{x = south} "; "{y = south} " ]);
  it "should compare a mapped split after transport of its base reduces"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source side base argument =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.HCompU
open import Agda.Builtin.Nat
data D : Set where
  pt : D
  loop : pt ≡ pt
data E (A : Set) : Set where
  e : E A
  edge : A → e ≡ e
f : Nat → D → E Nat
f n pt = e
f n (loop i) = edge n i
q : pt ≡ pt
q i = primHComp (λ j → λ { (i = i0) → pt ; (i = i1) → loop j }) pt
r : (n : Nat) → e {Nat} ≡ e
r n i = primComp (λ _ → E Nat) (λ j → λ { (i = i0) → e ; (i = i1) → |}
        ^ side ^ {| }) |} ^ base ^ {|
test : (n : Nat) (i : I) → f |} ^ argument
        ^ {| (q i) ≡ r n i
test n i k = r n i
|}
      in
      Source_cases.accepts ~options ~bare:true (source "edge n j" "e" "n");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i0"
      in
      reject (source "edge zero j" "e" "n");
      reject (source "edge n j" "(edge n i)" "n");
      reject (source "edge n j" "e" "(suc n)"));
  it "should hold recursor parameters fixed over a composition into Set"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source args face side =
        Printf.sprintf
          {|open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data S : Set where
  base : S
  loop : base ≡ base
rec : ∀ {a} {A : Set a} (x : A) → x ≡ x → S → A
rec x p base = x
rec x p (loop i) = p i
test : (A B : Set) (p q : A ≡ A) (r : B ≡ B) (i : I) →
  rec %s (primHComp {φ = %s} (λ j o → %s) base) ≡
  primHComp {φ = i} (λ j o → p j) A
test A B p q r i k = primHComp {φ = i} (λ j o → p j) A
|}
          args face side
      in
      Source_cases.accepts ~options ~bare:true (source "A p" "i" "loop j");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i0"
      in
      reject (source "A q" "i" "loop j");
      reject (source "B r" "i" "loop j");
      reject (source "A p" "primINeg i" "loop j");
      reject (source "A p" "i" "base"));
  it "should preserve the index fillers of transported identity proofs"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let setup =
        {|open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
open import Agda.Primitive.Cubical
open import Agda.Builtin.Equality
toEq : {A : Set} {x y : A} → x ≡p y → x ≡ y
toEq {x = x} p = primTransp (λ i → x ≡ p i) i0 refl
cast : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x → P y
cast P refl a = a
toPath : {A : Set} {x y : A} → x ≡ y → x ≡p y
toPath {x = x} refl i = x
join : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
join refl q = q
invert : {A : Set} {x y : A} → x ≡ y → y ≡ x
invert refl = refl
data S : Set where
  b : S
  l m : b ≡p b
e : b ≡ b
e = toEq l
index : b ≡p b → b ≡p b
index q n = primHComp (λ j → λ { (n = i0) → b ; (n = i1) → q j }) b
|}
      in
      let check source =
        Source_cases.accepts ~options ~bare:true (setup ^ source)
      in
      let reject source =
        Source_cases.rejects ~options ~bare:true (setup ^ source) "!=<"
      in
      let cast line =
        Printf.sprintf
          {|
compute : (P : S → Set) (u : P b) →
  cast P e u ≡ primTransp (λ i → P (%s i)) i0 (primTransp (λ _ → P b) i0 u)
compute P u = refl
|}
          line
      in
      let path line =
        Printf.sprintf
          {|
compute : (i : I) → toPath e i ≡ %s i
compute i = refl
|} line
      in
      let chain result =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool
compute : cast (λ _ → Bool) (join (join (invert e) e) e) true ≡ %s
compute = refl
|}
          result
      in
      check (cast "index l");
      reject (cast "index m");
      reject (cast "l");
      check (path "index (index l)");
      reject (path "index (index m)");
      reject (path "index l");
      check (chain "true");
      reject (chain "false"));
  it "should cast through the corrected index of a path of types" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let setup =
        {|open import Agda.Primitive.Cubical
open import Agda.Primitive using (Level)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
open import Agda.Builtin.Equality
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Glue using (isEquiv; equiv-proof; primGlue)
open import Agda.Builtin.Sigma using (_,_; snd)

cast : {ℓ : Level} {A B : Set ℓ} → A ≡ B → A → B
cast refl x = x
toEq : {ℓ : Level} {A B : Set ℓ} → A ≡p B → A ≡ B
toEq {A = A} p = primTransp (λ i → A ≡ p i) i0 refl
index : Bool ≡p Bool → Bool ≡p Bool
index p i = primHComp (λ j → λ { (i = i0) → Bool ; (i = i1) → p j }) Bool

idIsEquiv : isEquiv (λ (x : Bool) → x)
equiv-proof idIsEquiv y =
  (y , (λ _ → y)) , λ z i → snd z (primINeg i) , λ j → snd z (primIMax (primINeg i) j)
swap : Bool → Bool
swap true = false
swap false = true
postulate swapIsEquiv : isEquiv swap

swapPath : Bool ≡p Bool
swapPath i = primGlue Bool (λ { (i = i0) → Bool ; (i = i1) → Bool })
  (λ { (i = i0) → swap , swapIsEquiv ; (i = i1) → (λ x → x) , idIsEquiv })
|}
      in
      let neutral line =
        Printf.sprintf
          {|
compute : (p : Bool ≡p Bool) (x : Bool) →
  cast (toEq p) x ≡ primTransp (λ i → %s i) i0 (primTransp (λ _ → Bool) i0 x)
compute p x = refl
|}
          line
      in
      let concrete result =
        Printf.sprintf
          {|
compute : cast (toEq swapPath) true ≡ %s
compute = refl
|} result
      in
      let check source =
        Source_cases.accepts ~options ~bare:true (setup ^ source)
      in
      check (neutral "index p");
      check (concrete "false");
      Source_cases.rejects ~options ~bare:true (setup ^ concrete "true") "!=<");
  it "should enforce the modality of a type transported by an indexed split"
    (fun () ->
      let source prefix motive clause =
        Printf.sprintf
          {|data Eq {A : Set} (x : A) : A → Set where
  reflEq : Eq x x

%scast : {A : Set} {x y : A} (%sP : A → Set) → Eq x y → P x → P y
cast _ reflEq %s
|}
          prefix motive clause
      in
      let options = "{-# OPTIONS --cubical --erasure #-}\n" in
      let reject clause =
        Source_cases.rejects ~options ~bare:true (source "" "@0 " clause)
          "not usable at the required modality"
      in
      reject "p = p";
      reject "= λ p → p";
      Source_cases.accepts ~options ~bare:true (source "" "" "p = p");
      Source_cases.accepts ~options ~bare:true (source "@0 " "@0 " "p = p");
      Source_cases.accepts ~options:"{-# OPTIONS --with-K --erasure #-}\n"
        ~bare:true (source "" "@0 " "p = p"));
  it "should map independent projections over a higher inductive split"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source line argument second =
        Printf.sprintf
          {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
data C : Set where
  b other : C
  loop : b ≡ b
pair : C → Σ C (λ _ → C)
pair b = b , b
pair other = other , b
pair (loop i) = %s , b
walk : I → C
walk i = primHComp (λ j → λ { (i = i0) → b ; (i = i1) → loop j }) b
still : I → C
still i = primHComp (λ j → λ { (i = i0) → b ; (i = i1) → b }) b
left : (i : I) → fst (pair (%s i)) ≡ walk i
left i _ = walk i
right : (i : I) → snd (pair (walk i)) ≡ %s i
right i _ = %s i
|}
          line argument second second
      in
      Source_cases.accepts ~options ~bare:true (source "loop i" "walk" "still");
      let reject program =
        Source_cases.rejects ~options ~bare:true program "at the endpoint i0"
      in
      reject (source "b" "walk" "still");
      reject (source "loop i" "still" "still");
      reject (source "loop i" "walk" "walk"));
  it "should map higher inductive splits over composition on every face"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source side arg term =
        {|open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Cubical.HCompU
open import Agda.Builtin.Nat
data D : Set where
  pt : D
  loop : pt ≡ pt
data H (A : Set) : Set where
  p : H A
  edge : A → p ≡ p
f : H Nat → D
f p = pt
f (edge n i) = loop i
g : D → D → D
g pt x = x
g (loop i) x = x
q : p {Nat} ≡ p
q i = primHComp (λ j → λ { (i = i0) → p ; (i = i1) → edge zero j }) (edge zero i)
r : pt ≡ pt
r i = primHComp (λ j → λ { (i = i1) → |}
        ^ side
        ^ {| ; (i = i0) → pt }) (loop i)
test : (i : I) → f (q i) ≡ r i
test i k = r i
s : pt ≡ pt
s i = primHComp (λ j → λ { (i = i1) → pt ; (i = i0) → pt }) (loop i)
right : (i : I) → g (r i) |}
        ^ arg
        ^ {| ≡ s i
right i k = s i
F : D → Set
F pt = Nat
F (loop i) = Nat
ok : (n : Nat) → primTransp (λ i → F (r i)) i0 n ≡ n
ok n i = |}
        ^ term ^ "\n"
      in
      Source_cases.accepts ~options ~bare:true (source "loop j" "(loop i)" "n");
      let reject body =
        Source_cases.rejects ~options ~bare:true body "at the endpoint i0"
      in
      reject (source "pt" "(loop i)" "n");
      reject (source "loop j" "pt" "n");
      reject (source "loop j" "(loop i)" "suc n"));
  it "should check both coordinates of successive and nested line patterns"
    (fun () ->
      let source both inner =
        {|open import Agda.Builtin.Cubical.Path
data D : Set where
  pt : D
  loop : pt ≡ pt
data H (A : Set) : Set where
  p : H A
  edge : A → p ≡ p
two : D → D → D
two pt pt = pt
two pt (loop i) = loop i
two (loop i) pt = pt
two (loop i) (loop j) = |}
        ^ both
        ^ {|
nested : H D → D
nested p = pt
nested (edge pt i) = pt
nested (edge (loop j) i) = |}
        ^ inner ^ "\n"
      in
      Source_cases.accepts ~options:cubical ~bare:true (source "loop j" "pt");
      let reject body =
        Source_cases.rejects ~options:cubical ~bare:true body
          "at the endpoint i0"
      in
      reject (source "loop i" "pt");
      reject (source "loop j" "loop i");
      reject (source "loop j" "loop j"));
  it "should transport through the three edges of a universe composition"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let check ?(proof = true) middle =
        (if proof then "open import Agda.Builtin.Cubical.HCompU\n" else "")
        ^ {|
open import Agda.Primitive.Cubical renaming (primINeg to ~_; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path

module _ (A B C D : Set) (p : B ≡ A) (q q′ : B ≡ C) (r : C ≡ D) (x : A) where
  line : A ≡ D
  line i = primHComp {φ = ~ i ∨ i}
             (λ j → λ { (i = i0) → p j ; (i = i1) → r j }) (q i)
  result : D
  result = primTransp (λ i → r i) i0
             (primTransp (λ i → |}
        ^ middle
        ^ {| i) i0 (primTransp (λ i → p (~ i)) i0 x))
  test : primTransp (λ i → line i) i0 x ≡ result
  test _ = result
|}
      in
      Source_cases.accepts ~bare:true ~options (check "q");
      Source_cases.rejects ~bare:true ~options (check "q′") "at the endpoint i0";
      Source_cases.rejects ~bare:true ~options (check ~proof:false "q")
        "at the endpoint i0");
  it "should check the base on each face of a fully applied glueU" (fun () ->
      Source_cases.rejects ~options:cubical ~bare:true
        (universe
       ^ {|
bad : (i : I) → primHComp {φ = i} (λ _ _ → Nat) Nat
bad i = prim^glueU {φ = i} {T = λ _ _ → Nat} {A = inS Nat} (λ _ → 0) 1
|}
        )
        "1 != 0 on the glue face";
      Source_cases.rejects ~options:cubical ~bare:true
        (universe
       ^ {|
bad : (i : I) → Nat → primHComp {φ = i} (λ _ _ → Nat) Nat
bad i = prim^glueU {φ = i} {T = λ _ _ → Nat} {A = inS Nat} (λ _ → 0)
|}
        )
        "must be fully applied";
      standing_in ~name:"Agda.Builtin.Cubical.HCompU"
        (interval ^ "primitive\n  prim^glueU : I\n")
        "declared only by Agda.Builtin.Cubical.HCompU");
  it "should compute glue on the total face and project a glued base" (fun () ->
      Source_cases.accepts ~options:cubical ~bare:true
        {|module Gluing where
open import Agda.Builtin.Cubical.Glue
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat

eq : Nat ≃ Nat
eq = pathToEquiv (λ _ → Nat)

G : I → Set
G i = primGlue Nat {φ = i} (λ _ → Nat) (λ _ → eq)

pack : (i : I) → Nat → G i
pack i n = prim^glue {φ = i} {T = λ _ → Nat} {e = λ _ → eq} (λ _ → n) n

unpack : (i : I) → G i → Nat
unpack i = prim^unglue {φ = i} {T = λ _ → Nat} {e = λ _ → eq}

roundtrip : ∀ i n → unpack i (pack i n) ≡ n
roundtrip i n j = n

intro : ∀ n → pack i1 n ≡ n
intro n j = n

elim : ∀ n → unpack i1 n ≡ n
elim n j = n
|});
  it "should transport a glued point on a uniform face" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let common =
        {|open import Agda.Primitive.Cubical using (I; i0; i1; primHComp) renaming
  (primINeg to ~_; primIMax to _∨_; primIMin to _∧_; primTransp to transp)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Cubical.Glue using (primGlue; prim^glue; _≃_; isEquiv)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Bool using (Bool; true; false)

idEquiv : (A : Set) → A ≃ A
idEquiv A .fst x = x
idEquiv A .snd .isEquiv.equiv-proof y =
  (y , λ _ → y) , λ z i → z .snd (~ i) , λ j → z .snd (~ i ∨ j)
|}
      in
      let test ?(extent = "i0") ?(face = "(i ∨ j) ∨ (~ i ∧ ~ j)")
          ?(side = "true") expected =
        common
        ^ Printf.sprintf
            {|
G : I → I → Set
G i j = primGlue Bool {φ = %s} (λ _ → Bool) (λ _ → idEquiv Bool)

start : (i : I) → G i i0
start i = prim^glue {φ = i ∨ ~ i} (λ _ → %s) true

moved : I → Bool
moved i = transp (λ j → G i j) %s (start i)

_ : moved ≡ (λ _ → %s)
_ = λ _ → moved
|}
            face side extent expected
      in
      let check = Source_cases.accepts ~options ~bare:true in
      let reject = Source_cases.rejects ~options ~bare:true in
      check (test "true");
      check (test ~extent:"i" "true");
      check (test ~face:"(~ i ∨ j) ∨ (i ∧ ~ j)" "true");
      reject (test "false") "moved != λ";
      reject (test ~side:"false" "true") "on the glue face";
      reject (test ~side:"_" "true") "unsolved";
      let flipped expected =
        common
        ^ Printf.sprintf
            {|
flip : Bool → Bool
flip true = false
flip false = true

twice : (x : Bool) → flip (flip x) ≡ x
twice true i = true
twice false i = false

Fiber : Bool → Set
Fiber y = Σ Bool (λ x → flip x ≡ y)

first : (y : Bool) (z : Fiber y) → flip y ≡ z .fst
first y (true , p) i = flip (p (~ i))
first y (false , p) i = flip (p (~ i))

open import Agda.Builtin.Cubical.Path using (PathP)
Goal : (y : Bool) (z : Fiber y) → Set
Goal y z = PathP (λ i → flip (first y z i) ≡ y) (twice y) (z .snd)

proof : (y : Bool) (z : Fiber y) → Goal y z
proof y (true , p) =
  transp (λ i → Goal (p i) (true , λ j → p (i ∧ j))) i0 (λ _ _ → false)
proof y (false , p) =
  transp (λ i → Goal (p i) (false , λ j → p (i ∧ j))) i0 (λ _ _ → true)

swap : Bool ≃ Bool
swap .fst = flip
swap .snd .isEquiv.equiv-proof y =
  (flip y , twice y) , λ z i → first y z i , proof y z i

G : I → I → Set
G i j = primGlue Bool {φ = (i ∨ j) ∨ (~ i ∧ ~ j)} (λ _ → Bool)
  (λ { (i = i1) → swap ; (j = i1) → swap ; (~ i ∧ ~ j = i1) → idEquiv Bool })

start : (i : I) → G i i0
start i = prim^glue {φ = i ∨ ~ i} (λ { (i = i1) → false ; (i = i0) → true }) true

moved : I → Bool
moved i = transp (λ j → G i j) i0 (start i)

_ : moved ≡ (λ _ → %s)
_ = λ _ → moved
|}
            expected
      in
      check (flipped "false");
      reject (flipped "true") "moved != λ";
      let circle expected =
        common
        ^ Printf.sprintf
            {|
data Circle : Set where
  base : Circle
  loop : base ≡ base

G : I → I → Set
G i j = primGlue Circle {φ = (i ∨ j) ∨ (~ i ∧ ~ j)} (λ _ → Circle) (λ _ → idEquiv Circle)

start : (i : I) → G i i0
start i = prim^glue {φ = i ∨ ~ i} (λ _ → base) base

moved : I → Circle
moved i = transp (λ j → G i j) i0 (start i)

mid : I → Circle
mid i = primHComp {φ = i ∨ ~ i} (λ _ _ → base) base

end : I → Circle
end i = primHComp {φ = i ∨ ~ i} (λ _ → λ { (i = i1) → base ; (i = i0) → mid i }) (mid i)

_ : moved ≡ %s
_ = λ _ → moved
|}
            expected
      in
      check (circle "end");
      reject (circle "mid") "moved != mid";
      reject (circle "(λ _ → base)") "moved != λ");
  it "should compare both projections of a Glue system on each face" (fun () ->
      let system right =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
open import Agda.Builtin.Sigma
postulate e f : Bool ≃ Bool
G : (i : I) → Set
G i = primGlue Bool {φ = ~ i ∨ i} (λ _ → Bool) (λ _ → e)
H : (i : I) → Set
H i = primGlue Bool {φ = ~ i ∨ i} (λ o → fst (pair o)) (λ o → snd (pair o))
  where
  pair : Partial (~ i ∨ i) (Σ Set (λ T → T ≃ Bool))
  pair (i = i0) = Bool , e
  pair (i = i1) = Bool , |}
        ^ right ^ {|
same : (i : I) → G i ≡p H i
same i j = G i
|}
      in
      accepts ~options:cubical (system "e");
      rejects ~options:cubical (system "f") "at the endpoint i1");
  it "should reconstruct the original Glue element from its image" (fun () ->
      let program =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
postulate e : Bool ≃ Bool
G : I → Set
G i = primGlue Bool {φ = i} (λ _ → Bool) (λ _ → e)
back : (i : I) → G i → Bool
back i = prim^unglue {φ = i} {T = λ _ → Bool} {e = λ _ → e}
round : (i : I) → G i → G i
round i x = prim^glue {φ = i} {T = λ _ → Bool} {e = λ _ → e} (λ { (i = i1) → x }) (back i x)
|}
      in
      accepts ~options:cubical
        (program ^ "test : (i : I) (x : G i) → round i x ≡p x\ntest i x j = x\n");
      rejects ~options:cubical
        (program
       ^ "test : (i : I) (x y : G i) → round i x ≡p y\ntest i x y j = y\n")
        "at the endpoint i0");
  let identity_glue =
    interval
    ^ {|
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
open import Agda.Builtin.Sigma
eq : ℕ ≃ ℕ
fst eq n = n
fst (equiv-proof (snd eq) n) = n , (λ _ → n)
snd (equiv-proof (snd eq) n) (m , p) i = p (~ i) , (λ j → p (~ i ∨ j))
G : I → Set
G i = primGlue ℕ {φ = ~ i ∨ i} (λ _ → ℕ) (λ _ → eq)
|}
  in
  it "should compare the side families of glue and unglue on their faces"
    (fun () ->
      let program =
        identity_glue
        ^ {|
module _ (j : I) where
  φ = ~ j ∨ j
  S : Partial φ (Σ Set (λ X → X ≃ ℕ))
  S = λ { (j = i0) → ℕ , eq ; (j = i1) → ℕ , eq }
  F : Set
  F = primGlue ℕ {φ = φ} (λ o → fst (S o)) (λ o → snd (S o))
  left : ℕ → G j
  left x = prim^glue (λ { (j = i0) → x ; (j = i1) → x }) x
  right : ℕ → F
  right x = prim^glue (λ { (j = i0) → x ; (j = i1) → x }) x
  unL : G j → ℕ
  unL x = prim^unglue {φ = φ} x
  unR : F → ℕ
  unR x = prim^unglue {φ = φ} x
|}
      in
      accepts ~options:cubical
        (program
       ^ {|
  packed : (x : ℕ) → left x ≡p right x
  packed x i = left x
  unpacked : (x : G j) → unL x ≡p unR x
  unpacked x i = unL x
|}
        );
      rejects ~options:cubical
        (program
       ^ {|
  bad : (x y : ℕ) → left x ≡p right y
  bad x y i = left x
|})
        "at the endpoint i1";
      rejects ~options:cubical
        (program
       ^ {|
  bad : (x y : G j) → unL x ≡p unR y
  bad x y i = unL x
|})
        "at the endpoint i1");
  it "should require the side of Glue to determine an omitted face" (fun () ->
      let pack side =
        identity_glue ^ "pack : (i : I) → ℕ → G i\npack i n = prim^glue " ^ side
        ^ "\n"
      in
      accepts ~options:cubical (pack "(λ { (i = i0) → n ; (i = i1) → n }) n");
      accepts ~options:cubical
        (pack "side n\n  where\n  side : Partial (~ i ∨ i) ℕ\n  side _ = n");
      rejects ~options:cubical (pack "(λ _ → n) n")
        "a formula that waits for a metavariable");
  it "should compare the interior of both Glue transport compositions"
    (fun () ->
      let filler outer inner =
        identity_glue
        ^ {|
fill : (i : I) → ℕ → G i
fill i n = primTransp (λ j → G (i ∧ j)) (~ i) n
test : (i : I) (n : ℕ) (p : n ≡p n) → fill i n ≡p fill i n
test i n p _ = prim^glue {φ = ~ i ∨ i} {T = λ _ → ℕ} {e = λ _ → eq} (λ _ → n)
  (primHComp (λ k → λ { (i = i0) → n ; (i = i1) → |}
        ^ outer ^ {| })
    (primHComp (λ k → λ { (i = i0) → |} ^ inner
        ^ " ; (i = i1) → n }) n))\n"
      in
      accepts ~options:cubical (filler "n" "n");
      rejects ~options:cubical (filler "p k" "n") "at the endpoint i0";
      rejects ~options:cubical (filler "n" "p k") "at the endpoint i0");
  it "should transport through the two endpoint equivalences" (fun () ->
      let line =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Glue
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
eq : ℕ ≃ ℕ
eq = pathToEquiv (λ _ → ℕ)
line : I → Set
line i = primGlue ℕ {φ = ~ i ∨ i} (λ _ → ℕ) (λ _ → eq)
test : (x : ℕ) → primTransp line i0 x ≡p x
|}
      in
      accepts ~options:cubical (line ^ "test x i = x\n");
      let function_path =
        line ^ "test x i = x\n"
        ^ "through : (f : ℕ → ℕ) (n : ℕ) → primTransp (λ i → line i → line i) \
           i0 f n ≡p f n\n"
      in
      accepts ~options:cubical (function_path ^ "through f n i = f n\n");
      rejects ~options:cubical
        (function_path ^ "through f n i = suc (f n)\n")
        "at the endpoint i0";
      rejects ~options:cubical
        (line ^ "test x i = suc x\n")
        "at the endpoint i0");
  it "should check the image of a glued side on its face" (fun () ->
      let prefix =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Glue
eq : ℕ ≃ ℕ
eq = pathToEquiv (λ _ → ℕ)
G : I → Set
G i = primGlue ℕ {φ = i} (λ _ → ℕ) (λ _ → eq)
|}
      in
      rejects ~options:cubical
        (prefix
       ^ {|
bad : (i : I) → ℕ → G i
bad i n = prim^glue {φ = i} {T = λ _ → ℕ} {e = λ _ → eq} (λ _ → n) (suc n)
|}
        )
        "suc n != n on the glue face";
      rejects ~options:cubical
        (prefix
       ^ {|
partial : (i : I) → ℕ → G i
partial i = prim^glue {φ = i} {T = λ _ → ℕ} {e = λ _ → eq} (λ _ → 0)
|}
        )
        "must be fully applied");
  it "should erase Glue operations only in erased cubical consumers" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let program prefix =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Glue
eq : ℕ ≃ ℕ
eq = pathToEquiv (λ _ → ℕ)
|}
        ^ prefix
        ^ {|pack : (i : I) → ℕ → primGlue ℕ {φ = i} (λ _ → ℕ) (λ _ → eq)
pack i n = prim^glue {φ = i} {T = λ _ → ℕ} {e = λ _ → eq} (λ _ → n) n
|}
      in
      rejects ~options (program "") "Identifier prim^glue is declared erased";
      accepts ~options (program "@0 ");
      accepts ~options:cubical (program ""));
  it "should infer a motive domain from an independent path" (fun () ->
      let program body =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
postulate
  substP : {A : Set} {x y : A} → (B : A → Set) → x ≡p y → B x → B y
  p q : true ≡p false
  edge : p ≡p q
test : PathP (λ i → q i ≡p q i) (λ _ → true) (λ _ → false)
test = substP (λ r → PathP (λ i → r i ≡p r i) (λ _ → true) (λ _ → false)) edge (λ i _ → |}
        ^ body ^ ")\n"
      in
      accepts ~options:cubical (program "p i");
      rejects ~options:cubical (program "true") "true != p i");
  it "should preserve projections after neutral path applications" (fun () ->
      let record =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
record R : Set where
  field val : Bool
        fn : Bool → Bool
open R
|}
      in
      let line body =
        record ^ "line : {x y : R} (p : x ≡p y) (i : I) → " ^ body
        ^ " ≡p true\nline p i j = true\n"
      in
      rejects ~options:cubical (line "val (p i)") "at the endpoint i0";
      rejects ~options:cubical (line "fn (p i) true") "at the endpoint i0";
      accepts ~options:cubical
        (record
       ^ "use : {x y : R} (p : x ≡p y) (i : I) → Bool\n\
          use p i = fn (p i) true\n"));
  it "should check a path from a hub to an applied field" (fun () ->
      let data =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data T (A : Set) : Set where
  hub : (A → T A) → T A
  spoke : (f : A → T A) (a : A) → hub f ≡p f a
  path : ∀ {x y} (p : A → x ≡p y) → x ≡p y
  face : ∀ {x y} (p : A → x ≡p y) (a : A) → path p ≡p p a
|}
      in
      let endpoint side =
        data ^ "test : (A : Set) (f : A → T A) (a : A) → spoke f a " ^ side
        ^ " ≡p f a\ntest A f a i = f a\n"
      in
      accepts ~options:cubical (endpoint "i1");
      rejects ~options:cubical (endpoint "i0") "at the endpoint i0";
      rejects ~options:cubical
        (data ^ "  wrong : ∀ (x y : A) → x ≡p y\n")
        "higher inductive types");
  it "should exclude a nested square only at an impossible index" (fun () ->
      let source index clauses =
        {|
import Agda.Builtin.Cubical.Path as P
data T : ℕ → Set where
  z : T 0
  up : {n : ℕ} → T n → T (suc n)
  line : {n : ℕ} (x : T n) → P._≡_ (up x) (up x)
  square : {n : ℕ} (x : T n) → P._≡_ (line x) (line x)

data Wrapper : Set where
  pack : T |}
        ^ index ^ {| → Wrapper

out : Wrapper → ℕ
|} ^ clauses
      in
      let zero = source "0" "out (pack z) = 0\n" in
      let image n =
        zero ^ "test : P._≡_ (out (pack z)) " ^ n ^ "\ntest i = 0\n"
      in
      accepts ~options:cubical (image "0");
      rejects ~options:cubical (image "1") "at the endpoint i1";
      rejects ~options:cubical
        (source "1" "out (pack (up x)) = 0\nout (pack (line x i)) = 0\n")
        "unsupported: pattern matching on higher inductive types");
  let mapped_square =
    interval
    ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data T (A : Set) (F : A → A) : Set where
  point : A → T A F
  lift : (g h : A → T A F) (p : (s : A) → g (F s) ≡p h (F s)) (a : A) → g a ≡p h a
  face : (g h : A → T A F) (p : (s : A) → g (F s) ≡p h (F s)) (a : A) → lift g h p (F a) ≡p p a
|}
  in
  it "should check both corners at a mapped field in a square" (fun () ->
      let square side =
        mapped_square
        ^ {|test : (A : Set) (F : A → A) (g h : A → T A F) (p : (s : A) → g (F s) ≡p h (F s)) (a : A) (i : I)
     → face g h p a i |}
        ^ side ^ " ≡p h (F a)\ntest A F g h p a i j = h (F a)\n"
      in
      accepts ~options:cubical (square "i1");
      rejects ~options:cubical (square "i0") "at the endpoint i0");
  it "should descend through applied path fields of the same split" (fun () ->
      let copy lift =
        mapped_square
        ^ {|copy : ∀ {A F} → T A F → T A F
copy (point a) = point a
copy (lift g h p a i) = |}
        ^ lift
        ^ {|
copy (face g h p a i j) = face (λ x → copy (g x)) (λ x → copy (h x)) (λ s k → copy (p s k)) a i j
|}
      in
      accepts ~options:cubical
        (copy
           "lift (λ x → copy (g x)) (λ x → copy (h x)) (λ s j → copy (p s j)) \
            a i");
      rejects ~options:cubical
        (copy "copy (lift g h p a i)")
        "termination checking failed";
      rejects ~options:cubical
        (copy
           "lift (λ x → copy (g x)) (λ x → copy (h x)) (λ s j → copy (p s i)) \
            a i")
        "!=");
  it "should check specialized square corners at a constant constructor"
    (fun () ->
      let copy arg =
        mapped_square
        ^ {|copy : T Bool (λ _ → true) → T Bool (λ _ → true)
copy (point a) = point a
copy (lift g h p a i) = lift (λ x → copy (g x)) (λ x → copy (h x)) (λ s j → copy (p s j)) a i
copy (face g h p a i j) = face (λ x → copy (g x)) (λ x → copy (h x)) (λ s k → copy (p s k)) |}
        ^ arg ^ " i j\n"
      in
      accepts ~options:cubical (copy "a");
      rejects ~options:cubical (copy "true") "at the endpoint i1");
  it "should check recursive path constructors and their boundaries" (fun () ->
      let data =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data T (A : Set) : Set where
  up : A → T A
  squash : (x y : T A) → x ≡p y
|}
      in
      accepts ~options:cubical
        (data
       ^ {|
p : {A : Set} → (x y : T A) → x ≡p y
p = squash
test : {A : Set} → (x y : T A) → squash x y i0 ≡p x
test x y i = x
|}
        );
      rejects ~options:cubical
        (data ^ "bad : (x y : T Bool) → x ≡p x\nbad x y = squash x y\n")
        "!=";
      rejects ~options:cubical
        (data ^ "only : T Bool → Bool\nonly (up x) = x\n")
        "incomplete pattern matching";
      let recursor =
        data
        ^ {|
rec : {A B : Set} → ((x y : B) → x ≡p y) → (A → B) → T A → B
rec p f (up a) = f a
rec p f (squash x y i) = |}
      in
      accepts ~options:cubical
        (recursor
       ^ {|p (rec p f x) (rec p f y) i
point : {A B : Set} (p : (x y : B) → x ≡p y) (f : A → B) (a : A) → rec p f (up a) ≡p f a
point p f a i = f a
edge : {A B : Set} (p : (x y : B) → x ≡p y) (f : A → B) (x y : T A) (i : I)
     → rec p f (squash x y i) ≡p p (rec p f x) (rec p f y) i
edge p f x y i j = p (rec p f x) (rec p f y) i
|}
        );
      rejects ~options:cubical
        (recursor ^ "p (rec p f x) (rec p f x) i\n")
        "at the endpoint i1";
      rejects ~options:cubical
        (recursor ^ "rec p f (squash x y i)\n")
        "termination checking failed";
      rejects ~options:cubical
        (data ^ "empty : T Bool → Bool\nempty ()\n")
        "unsupported: pattern matching on higher inductive types";
      rejects ~options:cubical
        (data ^ "  neg : (T A → A) → (x y : T A) → x ≡p y\n")
        "not strictly positive";
      rejects ~options:cubical
        (data ^ "  bad : (x y : T Bool) → x ≡p y\n")
        "applied to the declared parameters");
  it "should keep point fields out of recursive path arguments" (fun () ->
      let prefix =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
data T (A : Set) : Set where
  up : A → T A
  squash : (x y : T A) → x ≡p y
module _ {A : Set} where
  rec2 : {B : Set} → ((x y : B) → x ≡p y) → (A → A → B) → T A → T A → B
  rec2 p f (up x) (up y) = f x y
|}
      in
      let outer =
        "  rec2 p f (squash x y i) z = p (rec2 p f x z) (rec2 p f y z) i\n"
      in
      let check a b =
        prefix ^ "  rec2 p f (up x) (squash y z i) = p (rec2 p f (up x) " ^ a
        ^ ") (rec2 p f (up x) " ^ b ^ ") i\n" ^ outer
      in
      accepts ~options:cubical (check "y" "z");
      rejects ~options:cubical (check "y" "y") "at the endpoint i1";
      rejects ~options:cubical (check "z" "z") "at the endpoint i0";
      rejects ~options:cubical (prefix ^ outer) "incomplete pattern matching");
  it "should check path endpoints built from earlier point constructors"
    (fun () ->
      let path =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n"
      in
      let circle =
        path ^ "data S¹ : Set where\n  base : S¹\n  loop : base ≡p base\n"
      in
      accepts ~options:cubical
        (circle ^ "test : loop i0 ≡p base\ntest i = base\n");
      let join =
        path
        ^ {|
data Join (A : Set) : Set where
  left : A → Join A
  right : Join A
  edge : (a : A) → left a ≡p right
start : {A : Set} (a : A) → edge a i0 ≡p left a
|}
      in
      accepts ~options:cubical
        (join
       ^ "start a i = left a\n\
          end : {A : Set} (a : A) → edge a i1 ≡p right\n\
          end a i = right\n");
      rejects ~options:cubical
        (join ^ "start a i = right\n")
        "at the endpoint i0";
      rejects ~options:cubical
        (circle ^ "only : S¹ → Bool\nonly base = true\n")
        "incomplete pattern matching";
      let recursor =
        join
        ^ {|
start a i = left a
rec : {A B : Set} (f : A → B) (b : B) → ((a : A) → f a ≡p b) → Join A → B
rec f b p (left x) = f x
rec f b p right = b
rec f b p (edge a i) = |}
      in
      accepts ~options:cubical
        (recursor
       ^ {|
  p a i
test : {A B : Set} (f : A → B) (b : B) (p : (a : A) → f a ≡p b) (a : A) (i : I)
     → rec f b p (edge a i) ≡p p a i
test f b p a i j = p a i
|}
        );
      rejects ~options:cubical (recursor ^ "b\n") "at the endpoint i0";
      rejects ~options:cubical (recursor ^ "f a\n") "at the endpoint i1");
  it "should refuse unsupported path constructor targets" (fun () ->
      let path =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n"
      in
      rejects ~options:cubical
        (path
       ^ "postulate b : Bool\ndata T : Set where\n  t : T\n  p : b ≡p b\n")
        "unsupported: higher inductive types";
      (* Other errors in a constructor type stay errors. *)
      rejects ~options:cubical
        (path ^ "data T : Set where\n  t : T\n  u : missing → T\n")
        "not in scope: missing";
      rejects "data T : Set where\n  t : T\n  u : t → T\n" "not in scope: t");
  it "should compare a system on either side of a constant partial element"
    (fun () ->
      (* Pinned Agda 2.8.0 accepts [back] and rejects it when the system
         is false on the face [i = i1]. *)
      let back value =
        interval
        ^ "open import Agda.Builtin.Cubical.Sub\n\
           back : (i : I) →\n\
          \  Sub Bool (i ∨ ~ i) (λ { (i = i0) → true ; (i = i1) → " ^ value
        ^ " }) →\n  Sub Bool (i ∨ ~ i) (λ _ → true)\nback i x = x\n"
      in
      accepts ~options:cubical (back "true");
      rejects ~options:cubical (back "false") "!=<";
      (* A clause whose face lies inside another face's agrees with it. *)
      accepts ~options:cubical
        (interval
       ^ "open import Agda.Builtin.Cubical.Sub\n\
          two : (i j : I) → Sub Bool (i ∨ (i ∧ j)) (λ _ → true) →\n\
         \  Sub Bool (i ∨ (i ∧ j))\n\
         \    (λ { (i = i1) → true ; (i = i1) (j = i1) → true })\n\
          two i j x = x\n"));
  (* Pinned Agda 2.8.0 gives each verdict below. *)
  it "should compare a partial element on its faces against a variable"
    (fun () ->
      let sub = interval ^ "open import Agda.Builtin.Cubical.Sub\n" in
      let ends left right =
        "(λ { (i = i0) → " ^ left ^ " ; (i = i1) → " ^ right ^ " })"
      in
      let into system =
        "f : (i : I) (u : Partial (i ∨ ~ i) Bool) → Sub Bool (i ∨ ~ i) u →\n\
        \  Sub Bool (i ∨ ~ i) " ^ system ^ "\nf i u x = x\n"
      and from system =
        "g : (i : I) (u : Partial (i ∨ ~ i) Bool) →\n  Sub Bool (i ∨ ~ i) "
        ^ system ^ " → Sub Bool (i ∨ ~ i) u\ng i u x = x\n"
      in
      accepts ~options:cubical
        (sub ^ into (ends "u 1=1" "u 1=1") ^ from (ends "u 1=1" "u 1=1"));
      rejects ~options:cubical (sub ^ into (ends "u 1=1" "true")) "!=<";
      rejects ~options:cubical (sub ^ from (ends "true" "u 1=1")) "!=<");
  (* Pinned Agda 2.8.0 gives each verdict below: upstream compares the
     partial element of [Sub] only where its face holds. *)
  it "should retry every face after installing the local system" (fun () ->
      let system left right =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
open import Agda.Primitive.Cubical renaming (primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Sub
open import Agda.Builtin.Bool

module _ (i : I) (extend : (u : Partial (i ∨ ~ i) Bool) → Sub Bool (i ∨ ~ i) u) where
  result : Sub Bool (i ∨ ~ i) (λ _ → true)
  result = inS (primSubOut (extend p))
    where
    p : Partial _ Bool
    p (i = i0) = %s
    p (i = i1) = %s
|}
          left right
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      accepts ~bare:true (system "true" "true");
      accepts ~bare:true (system "true" "_");
      rejects ~bare:true (system "false" "true") "false !=< true";
      rejects ~bare:true (system "true" "false") "false !=< true");
  it "should compare the partial element of Sub only on its face" (fun () ->
      let sub =
        interval
        ^ "open import Agda.Builtin.Cubical.Sub\n\
           open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n"
      in
      accepts ~options:cubical
        (sub
       ^ "total : (u : Partial i1 Bool) → Sub Bool i1 u\n\
          total u = inS (u 1=1)\n\
          off : (p : false ≡p true) (i : I) →\n\
         \  Sub Bool i (λ { (i = i1) → true })\n\
          off p i = inS (p i)\n\
          none : (u : Partial i0 Bool) → Sub Bool i0 u\n\
          none u = inS true\n");
      rejects ~options:cubical
        (sub
       ^ "off : (p : false ≡p true) (i : I) →\n\
         \  Sub Bool (~ i) (λ { (i = i0) → true })\n\
          off p i = inS (p i)\n")
        "!=<");
  (* As upstream's [forallFaceMaps], a face atom that is no variable assigns
     nothing, so the system stays stuck there and equals only itself. A
     contradictory conjunction has no face to compare on. *)
  it "should compare a system on a face that is no variable" (fun () ->
      let sub =
        interval ^ "open import Agda.Builtin.Cubical.Sub\npostulate h : I → I\n"
      in
      let system face left right =
        "(primPOr " ^ face ^ " (λ _ → " ^ left ^ ") (λ _ → " ^ right ^ "))"
      in
      let cast formula from into =
        sub ^ "f : (i j : I) → Sub Bool (" ^ formula ^ ") " ^ from
        ^ " →\n  Sub Bool (" ^ formula ^ ") " ^ into ^ "\nf i j x = x\n"
      in
      let stuck = system "(h i) (~ h i)" "true" "true" in
      accepts ~options:cubical (cast "h i ∨ ~ h i" stuck stuck);
      rejects ~options:cubical (cast "h i ∨ ~ h i" "(λ _ → true)" stuck) "!=<";
      rejects ~options:cubical
        (cast "h i ∨ i"
           (system "(h i) i" "true" "true")
           (system "(h i) i" "false" "true"))
        "!=<";
      accepts ~options:cubical
        (cast "(i ∧ i) ∨ j" "(λ _ → true)" (system "(i ∧ i) j" "true" "true"));
      rejects ~options:cubical
        (cast "(i ∧ i) ∨ j" "(λ _ → true)" (system "(i ∧ i) j" "false" "true"))
        "!=<";
      accepts ~options:cubical
        (cast "(i ∧ ~ i) ∨ j" "(λ _ → true)"
           (system "(i ∧ ~ i) j" "false" "true")));
  it "should keep a neutral path application apart from another head" (fun () ->
      let path =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n\
           postulate\n\
          \  A : Set\n\
          \  a : A\n\
          \  q : I → A\n"
      in
      rejects ~options:cubical
        (path ^ "bad : (p : a ≡p a) (i : I) → p i ≡ q i\nbad p i = refl\n")
        "p i ≡ p i !=< p i ≡ q i";
      rejects ~options:cubical
        (path ^ "bad : (p : a ≡p a) (i : I) → q i ≡ p i\nbad p i = refl\n")
        "q i ≡ q i !=< q i ≡ p i";
      rejects ~options:cubical
        (path
       ^ "bad : (p : a ≡p a) (i : I) (x : A) → x ≡ p i\nbad p i x = refl\n")
        "x ≡ x !=< x ≡ p i";
      rejects ~options:cubical
        (path
       ^ "bad : (p : a ≡p a) (i : I) (x : A) → p i ≡ x\nbad p i x = refl\n")
        "p i ≡ p i !=< p i ≡ x");
  it "should transport an inductive product only at a ready constructor"
    (fun () ->
      let product =
        interval
        ^ {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)

same : {A : Set} {x : A} → x ≡p x
same {x = x} _ = x

data Pair (A B : Set) : Set where
  pair : A → B → Pair A B
|}
      in
      accepts ~options:cubical
        (product
       ^ {|
move : (i : I) (n m : ℕ) → primTransp (λ _ → Pair ℕ ℕ) i (pair n m) ≡p pair n m
move i n m = same
|}
        );
      let stuck body = rejects ~options:cubical (product ^ body) "!=" in
      stuck
        {|
neutral : (p : Pair ℕ ℕ) → primTransp (λ _ → Pair ℕ ℕ) i0 p ≡p p
neutral p = same
|};
      stuck
        {|
unknown : (A : Set) (x : A) → primTransp (λ _ → Pair ℕ A) i0 (pair 2 x) ≡p pair 2 x
unknown A x = same
|};
      stuck
        {|
wrong : primTransp (λ _ → Pair ℕ ℕ) i0 (pair 1 2) ≡p pair 2 1
wrong = same
|});

  it "should transport a unary constructor along its own parameter line"
    (fun () ->
      let box =
        interval
        ^ {|
open import Agda.Primitive
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
same : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡p x
same {x = x} _ = x
data Box {ℓ k} (A : Set ℓ) (B : Set k) : Set (ℓ ⊔ k) where
  wrap : A → Box A B
|}
      in
      accepts ~options:cubical
        (box
       ^ {|
move : ∀ {ℓ k} (A : I → Set ℓ) (B : I → Set k) (x : A i0) →
  primTransp (λ i → Box (A i) (B i)) i0 (wrap x) ≡p wrap (primTransp A i0 x)
move A B x = same
nested : (A : Set) (r : I) (x : A) →
  primTransp (λ _ → Box (Box A ℕ) ℕ) r (wrap (wrap x))
  ≡p wrap (wrap (primTransp (λ _ → A) r x))
nested A r x = same
|}
        );
      rejects ~options:cubical
        (box
       ^ {|
wrong : (A : Set) (x : A) → primTransp (λ _ → Box A ℕ) i0 (wrap x) ≡p wrap x
wrong A x = same
|}
        )
        "!=");
  it "should transport a nested point and its projected payload" (fun () ->
      let source transport start finish element =
        Printf.sprintf
          {|{-# OPTIONS --safe --cubical #-}
module Demo where
import Agda.Primitive.Cubical as I
import Agda.Primitive as L
import Agda.Builtin.Cubical.Path as P
import Agda.Builtin.Sigma as S

module M {ℓ : L.Level} (A : S.Σ (Set ℓ) (λ X → X)) where
  X = S.fst A
  data T (i j : I.I) : Set ℓ where
    z : T i j
    pair : X → T i j → T i j
  data W (i : I.I) : Set ℓ where
    pack : T i (I.primINeg i) → W i

  along : {A B : Set ℓ} → P._≡_ A B → A → B
  along p x = I.primTransp (λ i → p i) I.i0 x
  move : W %s → W %s
  move w = %s w
  base : P._≡_ (move (pack z)) (pack z)
  base i = pack z
  step : (x : X) → P._≡_ (move (pack (pair x z))) (pack (pair %s z))
  step x i = pack (pair %s z)
|}
          start finish transport element element
      in
      let moved = "(I.primTransp (λ _ → X) I.i0 x)" in
      let path = source "along (λ i → W i)" "I.i0" "I.i1" in
      Source_cases.accepts ~bare:true (path moved);
      Source_cases.accepts ~bare:true
        (source "I.primTransp (λ _ → W I.i0) I.i0" "I.i0" "I.i0" moved);
      Source_cases.rejects ~bare:true (path "x") "at the endpoint i0";
      Source_cases.rejects ~bare:true
        (source "I.primTransp (λ i → W i) I.i0" "I.i0" "I.i1" moved)
        "at the endpoint i0");
  it "should transport two independent fields at their own universe levels"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prelude =
        {|
module Demo where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I; i0; primTransp)
open import Agda.Builtin.List using (List; []; _∷_)
data Pair {ℓ k : Level} (A : Set ℓ) (B : Set k) : Set (ℓ ⊔ k) where
  pair : A → B → Pair A B
|}
      in
      let accept body =
        Source_cases.accepts ~bare:true ~options (prelude ^ body)
      in
      let reject body =
        Source_cases.rejects ~bare:true ~options (prelude ^ body)
          "at the endpoint i0"
      in
      accept
        {|
move : ∀ {ℓ k} (A : I → Set ℓ) (B : I → Set k) (x : A i0) (y : B i0)
     → primTransp (λ i → Pair (A i) (B i)) i0 (pair x y)
       ≡ pair (primTransp A i0 x) (primTransp B i0 y)
move A B x y i = pair (primTransp A i0 x) (primTransp B i0 y)
list : ∀ {ℓ} (A : I → Set ℓ) (x : A i0) (xs : List (A i0))
     → primTransp (λ i → List (A i)) i0 (x ∷ xs)
       ≡ primTransp A i0 x ∷ primTransp (λ i → List (A i)) i0 xs
list A x xs i = primTransp A i0 x ∷ primTransp (λ j → List (A j)) i0 xs
side : (A : Set) (x : A) (xs : List A) (r : I)
     → primTransp (λ _ → List A) r (x ∷ xs)
       ≡ primTransp (λ _ → A) r x ∷ primTransp (λ _ → List A) r xs
side A x xs r i = primTransp (λ _ → A) r x ∷ primTransp (λ _ → List A) r xs
check : primTransp (λ _ → List (Pair Nat Nat)) i0 (pair 1 2 ∷ []) ≡ pair 1 2 ∷ []
check i = pair 1 2 ∷ []
|};
      reject
        {|
wrong : (A : Set) (x : A) → primTransp (λ _ → Pair A Nat) i0 (pair x 1) ≡ pair x 1
wrong A x i = pair x 1
|};
      reject
        {|
drop : (xs : List Nat) → primTransp (λ _ → List Nat) i0 (1 ∷ xs) ≡ 1 ∷ xs
drop xs i = 1 ∷ xs
|};
      reject
        {|
data Family (A : Set) (B : A → Set) : Set where
  pack : (x : A) → B x → Family A B
drop : (A : Set) (B : A → Set) (x : A) (y : B x)
     → primTransp (λ _ → Family A B) i0 (pack x y) ≡ pack x y
drop A B x y i = pack x y
|};
      reject
        {|
data Flip (A B : Set) : Set where
  link : A → Flip B A → Flip A B
drop : (A B : Set) (x : A) (xs : Flip B A)
     → primTransp (λ _ → Flip A B) i0 (link x xs)
       ≡ link (primTransp (λ _ → A) i0 x) xs
drop A B x xs i = link (primTransp (λ _ → A) i0 x) xs
|});
  it "should transport direct record parameters at the field universe"
    (fun () ->
      let prelude =
        interval
        ^ {|
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to transp)
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
reflp : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡p x
reflp {x = x} = λ i → x
|}
      in
      let box =
        prelude
        ^ {|
record Box {ℓ} (k : Level) (A : Set ℓ) : Set (ℓ ⊔ k) where
  constructor wrap
  field get : A
open Box
|}
      in
      accepts ~options:cubical
        (box
       ^ {|
move : ∀ {ℓ k} (A : I → Set ℓ) (b : Box k (A i0)) →
       get (transp (λ i → Box k (A i)) i0 b) ≡p transp A i0 (get b)
move A b = reflp
constant : ∀ {ℓ k} {A : Set ℓ} (x : A) (r : I) →
       get (transp (λ _ → Box k A) r (wrap x)) ≡p transp (λ _ → A) r x
constant x r = reflp
|}
        );
      accepts ~options:cubical
        (prelude
       ^ {|
record Pair (A B : Set) : Set where
  field first : A
        second : B
open Pair
second-moves : (A B : I → Set) (p : Pair (A i0) (B i0)) →
  second (transp (λ i → Pair (A i) (B i)) i0 p) ≡p transp B i0 (second p)
second-moves A B p = reflp
|}
        );
      accepts ~options:cubical
        (prelude
       ^ {|
open import Agda.Builtin.Sigma
first-moves : (A : I → Set) (B : (i : I) → A i → Set)
              (p : Σ (A i0) (B i0)) →
  fst (transp (λ i → Σ (A i) (B i)) i0 p) ≡p transp A i0 (fst p)
first-moves A B p = reflp
|}
        );
      rejects ~options:cubical
        (box
       ^ {|
wrong : ∀ {ℓ k} {A : Set ℓ} (x : A) →
       get (transp (λ _ → Box k A) i0 (wrap x)) ≡p x
wrong x = reflp
|}
        )
        "!=<";
      rejects ~options:cubical
        (prelude
       ^ {|
record Strict (A : Set) : Set where
  no-eta-equality
  pattern
  field item : A
open Strict
neutral : (A : I → Set) (b : Strict (A i0)) →
  item (transp (λ i → Strict (A i)) i0 b) ≡p transp A i0 (item b)
neutral A b = reflp
|}
        )
        "!=<");

  it "should fill the first field when transporting a dependent second field"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source second =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} i = x

module _ {a b} (A : I → Set a) (B : (i : I) → A i → Set b)
         (p : Σ (A i0) (B i0)) (q : B i0 (fst p)) where
  fill : (i : I) → A i
  fill i = primTransp (λ j → A (primIMin i j)) (primINeg i) (fst p)
  law : snd (primTransp (λ i → Σ (A i) (B i)) i0 p)
      ≡ primTransp (λ i → B i (fill i)) i0 |}
        ^ second ^ "\n  law = refl\n"
      in
      Source_cases.accepts ~bare:true ~options (source "(snd p)");
      Source_cases.rejects ~bare:true ~options (source "q") "!=<");

  it "should project an independent function before a dependent record law"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source base =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical using (I; i0; primTransp)
open import Agda.Builtin.Cubical.Path using (_≡_)

record Maps (A : Set) : Set where
  field
    run : A → A
    law : (x : A) → run x ≡ x

test : (A : I → Set) (s r : Maps (A i0)) →
  Maps.run (primTransp (λ i → Maps (A i)) i0 r) ≡
  primTransp (λ i → A i → A i) i0 (Maps.run %s)
test A s r i = Maps.run (primTransp (λ j → Maps (A j)) i0 r)
|}
          base
      in
      Source_cases.accepts ~bare:true ~options (source "r");
      Source_cases.rejects ~bare:true ~options (source "s") "!=");
  it "should transport a named constant family with its original face and pair"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source rhs =
        Printf.sprintf
          {|
open import Agda.Primitive.Cubical using (I; primTransp)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; snd)

constant : (A B : Set) → A → Set
constant A B _ = B

test : (A B : Set) (φ : I) (p q : Σ A (constant A B)) →
  snd (primTransp (λ _ → Σ A (constant A B)) φ p) ≡
  %s
test A B φ p q _ = primTransp (λ _ → B) φ (snd p)
|}
          rhs
      in
      Source_cases.accepts ~bare:true ~options
        (source "primTransp (λ _ → B) φ (snd p)");
      Source_cases.rejects ~bare:true ~options
        (source "primTransp (λ _ → B) φ (snd q)")
        "!=";
      Source_cases.rejects ~bare:true ~options (source "snd p") "!=");
  it "should project a transported function from a non-pattern no-eta record"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source directive base =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
record R (A : Set) : Set where
  no-eta-equality
|}
        ^ directive
        ^ {|
  field run : A → A
open R

test : (A : I → Set) (s r : R (A i0))
     → run (primTransp (λ i → R (A i)) i0 r)
     ≡ primTransp (λ i → A i → A i) i0 (run |}
        ^ base ^ {|)
test A s r i = run (primTransp (λ j → R (A j)) i0 r)
|}
      in
      Source_cases.accepts ~bare:true ~options (source "" "r");
      Source_cases.rejects ~bare:true ~options (source "" "s") "!=";
      Source_cases.rejects ~bare:true ~options (source "  pattern" "r") "!=");
  it "should project the wall and base of a universe-valued composition"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source field =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma

P : Set₁
P = Σ Set (λ _ → Set)

test : (p : P) (φ : I) →
   fst (primHComp {A = P} {φ} (λ _ _ → p) p) ≡
   primHComp {A = Set} {φ} (λ _ _ → |}
        ^ field ^ {| p) (|} ^ field
        ^ {| p)
test p φ i = primHComp {A = Set} {φ} (λ _ _ → fst p) (fst p)
|}
      in
      Source_cases.accepts ~bare:true ~options (source "fst");
      Source_cases.rejects ~bare:true ~options (source "snd") "!=");
  it "should transport an applied field independent of the enclosing record"
    (fun () ->
      let accepts, rejects = Source_cases.(accepts, rejects) in
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let record arg =
        {|
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to tr)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma

refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} i = x

record R {a b} (A : Set a) (B : A → Set b) (x y : A) : Set (a ⊔ b) where
  constructor box
  field value : B |}
        ^ arg ^ "\nopen R\n"
      in
      accepts ~bare:true ~options
        (record "x"
       ^ {|
move : ∀ {a b} (A : Set a) (B : A → Set b) (x : I → A) (z : R A B (x i0) (x i0)) →
  value (tr (λ i → R A B (x i) (x i0)) i0 z) ≡ tr (λ i → B (x i)) i0 (value z)
move A B x z = refl

nested : ∀ {a b} (A : Set a) (B : A → Set b) (x : I → A)
         (z : Σ A (λ y → R A B (x i0) y)) →
  value (snd (tr (λ i → Σ A (λ y → R A B (x i) y)) i0 z)) ≡ tr (λ i → B (x i)) i0 (value (snd z))
nested A B x z = refl
|}
        );
      rejects ~bare:true ~options
        (record "x"
       ^ {|
wrong : (A : Set) (B : A → Set) (x : A) (z : R A B x x) →
  value (tr (λ _ → R A B x x) i0 z) ≡ value z
wrong A B x z = refl
|}
        )
        "!=<";
      let wrong =
        {|
wrong : (A : Set) (B : A → Set) (x : A) (z : Σ A (λ y → R A B x y)) →
  value (snd (tr (λ _ → Σ A (λ y → R A B x y)) i0 z)) ≡ value (snd z)
wrong A B x z = refl
|}
      in
      rejects ~bare:true ~options (record "x" ^ wrong) "!=<";
      rejects ~bare:true ~options (record "y" ^ wrong) "!=<");
  it "should transport the second projection of a constant family" (fun () ->
      let accepts, rejects = Source_cases.(accepts, rejects) in
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let sigma =
        {|
open import Agda.Primitive
open import Agda.Primitive.Cubical renaming (primTransp to tr)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat

refl : ∀ {ℓ} {X : Set ℓ} {x : X} → x ≡ x
refl {x = x} i = x
|}
      in
      accepts ~bare:true ~options
        (sigma
       ^ {|
move : ∀ {a b} (A : I → Set a) (B : I → Set b)
       (p : Σ (A i0) (λ _ → B i0)) →
       snd (tr (λ i → Σ (A i) (λ _ → B i)) i0 p) ≡ tr B i0 (snd p)
move A B p = refl
extent : ∀ {a b} (A : Set a) (B : Set b) (φ : I) (p : Σ A (λ _ → B)) →
         snd (tr (λ _ → Σ A (λ _ → B)) φ p) ≡ tr (λ _ → B) φ (snd p)
extent A B φ p = refl
|}
        );
      rejects ~bare:true ~options
        (sigma
       ^ {|
wrong : (A B : Set) (p : Σ A (λ _ → B)) →
        snd (tr (λ _ → Σ A (λ _ → B)) i0 p) ≡ snd p
wrong A B p = refl
|}
        )
        "!=<";
      rejects ~bare:true ~options
        (sigma
       ^ {|
wrong : (B : Nat → Set) (p : Σ Nat B) →
        snd (tr (λ _ → Σ Nat (λ x → B x)) i0 p) ≡ snd p
wrong B p = refl
|}
        )
        "!=<");
  it "should transport a Pi at separate open universe levels" (fun () ->
      let accepts, rejects = Source_cases.(accepts, rejects) in
      let source =
        {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical renaming (primTransp to tr; primINeg to ~_; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path
refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

module _ (d c : Level) (A : I → Set d) (B : (i : I) → A i → Set c)
         (f : (x : A i0) → B i0 x) (u : A i1) where
  v : (i : I) → A i
  v i = tr (λ j → A (i ∨ ~ j)) i u

  law : tr (λ i → (x : A i) → B i x) i0 f u
      ≡ tr (λ i → B i (v i)) i0 (f (v i0))
  law = refl

module _ (d c : Level) (A : Set d) (B : Set c) (f : A → B) (u : A) where
  arrow : tr (λ _ → A → B) i0 f u ≡ |}
      in
      let law rhs = source ^ rhs ^ "\n  arrow = refl\n" in
      accepts ~bare:true (law "tr (λ _ → B) i0 (f (tr (λ _ → A) i0 u))");
      rejects ~bare:true (law "tr (λ _ → B) i0 (f u)") "!=<";
      rejects ~bare:true (law "f (tr (λ _ → A) i0 u)") "!=<");
  it "should preserve both level lines under a nested arrow" (fun () ->
      let law rhs =
        {|{-# OPTIONS --cubical --safe #-}
module Demo where
open import Agda.Primitive using (Level)
open import Agda.Primitive.Cubical renaming (primTransp to tr; primINeg to ~_; primIMax to _∨_)
open import Agda.Builtin.Cubical.Path
refl : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡ x
refl {x = x} = λ _ → x

module _ (d c : Level) (A : Set d) (B : Set c) (f : A → A → B) (u : A) where
  t : A
  t = tr (λ _ → A) i0 u

  law : tr (λ _ → A → A → B) i0 f u u ≡ |}
        ^ rhs ^ "\n  law = refl\n"
      in
      let accepts, rejects = Source_cases.(accepts, rejects) in
      accepts ~bare:true (law "tr (λ _ → B) i0 (f t t)");
      rejects ~bare:true (law "tr (λ _ → B) i0 (f t u)") "!=<";
      rejects ~bare:true (law "tr (λ _ → B) i0 (f u t)") "!=<";
      rejects ~bare:true (law "f t t") "!=<");
  it "should reduce transp by type former and check its side condition"
    (fun () ->
      let transport =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n\
           open import Agda.Builtin.String\n\
           open import Agda.Builtin.Char\n\
           open import Agda.Builtin.Word\n\
           open import Agda.Primitive\n\
           reflp : ∀ {ℓ} {A : Set ℓ} {x : A} → x ≡p x\n\
           reflp {x = x} = λ i → x\n\
           open import Agda.Primitive.Cubical using ()\n\
          \  renaming (primTransp to transp)\n"
      in
      let accepts_reduced body = accepts ~options:cubical (transport ^ body) in
      let rejects_reduced body fragment =
        rejects ~options:cubical (transport ^ body) fragment
      in
      rejects ~options:cubical
        (interval ^ "move = primTransp\n")
        "primTransp must be fully applied";
      accepts_reduced
        "record ⊤ : Set where\n\
         one : {A : Set} (a : A) → transp (λ _ → A) i1 a ≡p a\n\
         one a = reflp\n\
         nat : (n : ℕ) (φ : I) → transp (λ _ → ℕ) φ n ≡p n\n\
         nat n φ = reflp\n\
         three : transp (λ _ → ℕ) i0 3 ≡p 3\n\
         three = reflp\n\
         set : (A : Set) → transp (λ _ → Set) i0 A ≡p A\n\
         set A = reflp\n\
         unit : (u : ⊤) → transp (λ _ → ⊤) i0 u ≡p u\n\
         unit u = reflp\n\
         text : (s : String) (c : Char) (w : Word64) (l : Level) →\n\
        \  transp (λ _ → String) i0 s ≡p s\n\
         text s c w l = λ i → transp (λ _ → String) i0 s\n\
         char : (c : Char) → transp (λ _ → Char) i0 c ≡p c\n\
         char c = reflp\n\
         word : (w : Word64) → transp (λ _ → Word64) i0 w ≡p w\n\
         word w = reflp\n\
         level : (l : Level) → transp (λ _ → Level) i0 l ≡p l\n\
         level l = reflp\n\
         fun : (f : ℕ → Bool) (n : ℕ) → transp (λ _ → ℕ → Bool) i0 f n ≡p f n\n\
         fun f n = reflp\n\
         eta : (f : ℕ → ℕ) (i : I) → transp (λ _ → ℕ → ℕ) i f ≡p f\n\
         eta f i = reflp\n\
         along : (f : I → ℕ) (i : I) → transp (λ _ → I → ℕ) i0 f i ≡p f i\n\
         along f i = reflp\n\
         types : (f : Set → Set) (A : Set) → transp (λ _ → Set → Set) i0 f A \
         ≡p f A\n\
         types f A = reflp\n\
         lists : (f : List ℕ → ℕ) (l : List ℕ) →\n\
        \  transp (λ _ → List ℕ → ℕ) i0 f l ≡p transp (λ _ → ℕ) i0\n\
        \    (f (transp (λ _ → List ℕ) i0 l))\n\
         lists f l = reflp\n\
         postulate F : ℕ → Set\n\
         family : (f : F 1 → ℕ) (x : F 1) →\n\
        \  transp (λ _ → F 1 → ℕ) i0 f x ≡p f (transp (λ _ → F 1) i0 x)\n\
         family f x = reflp\n\
         higher : (f : (ℕ → ℕ) → ℕ) (g : ℕ → ℕ) →\n\
        \  transp (λ _ → (ℕ → ℕ) → ℕ) i0 f g ≡p f g\n\
         higher f g = reflp\n\
         points : (f : (I → ℕ) → ℕ) (g : I → ℕ) →\n\
        \  transp (λ _ → (I → ℕ) → ℕ) i0 f g ≡p f g\n\
         points f g = reflp\n\
         dependent : (P : ℕ → Set) (f : (n : ℕ) → P n) (n : ℕ) →\n\
        \  transp (λ _ → (n : ℕ) → P n) i0 f n ≡p transp (λ _ → P n) i0 (f n)\n\
         dependent P f n = reflp\n\
         backwards : (p : ℕ ≡p ℕ) (f : ℕ → ℕ) (n : ℕ) →\n\
        \  transp (λ i → p i → ℕ) i0 f n ≡p f (transp (λ i → p (~ i)) i0 n)\n\
         backwards p f n = reflp\n\
         forwards : {A B : Set} (p : A ≡p B) (f : ℕ → A) (n : ℕ) →\n\
        \  transp (λ i → ℕ → p i) i0 f n ≡p transp (λ i → p i) i0 (f n)\n\
         forwards p f n = reflp\n\
         constant : {A B : Set} (p : A ≡p B) (i : I) → A → p i\n\
         constant p i a = transp (λ j → p (i ∧ j)) (~ i) a\n\
         applied : (n : ℕ) → transp (λ _ → ℕ → ℕ) i0 (λ m → m + n) 2 ≡p 2 + n\n\
         applied n = reflp\n\
         two : transp (λ _ → ℕ → ℕ → ℕ) i0 _+_ 1 2 ≡p 3\n\
         two = reflp\n";
      let high_domain =
        {|module _ (A : I → Set₁) (B : Set) (f : A i0 → B) (u : A i1) where
  pi : transp (λ i → (x : A i) → B) i0 f u
     ≡p |}
      in
      accepts_reduced
        (high_domain
       ^ "transp (λ _ → B) i0 (f (transp (λ j → A (~ j)) i0 u))\n  pi = reflp\n"
        );
      rejects_reduced
        (high_domain ^ "f (transp (λ j → A (~ j)) i0 u)\n  pi = reflp\n")
        "!=";
      (* Transport along a variable type remains stuck, including the
         backward transport inserted at a function argument. *)
      rejects_reduced
        "stuck : {A : Set} (a : A) → transp (λ _ → A) i0 a ≡p a\n\
         stuck a = reflp\n"
        "!=";
      rejects_reduced
        "stuck : {A : Set} (f : A → ℕ) (a : A) → transp (λ _ → A → ℕ) i0 f a \
         ≡p f a\n\
         stuck f a = reflp\n"
        "!=";
      rejects_reduced
        "record R : Set where\n\
        \  field r : ℕ\n\
         stuck : (x : R) → transp (λ _ → R) i0 x ≡p x\n\
         stuck x = reflp\n"
        "!=";
      rejects_reduced
        "abstract\n\
        \  data D : Set where\n\
        \    d : D\n\
         stuck : (x : D) → transp (λ _ → D) i0 x ≡p x\n\
         stuck x = reflp\n"
        "!=";
      rejects_reduced
        "wrong : transp (λ _ → Bool) i0 true ≡p false\nwrong = reflp\n" "!=";
      rejects_reduced
        "wrong : (p : ℕ ≡p ℕ) (f : ℕ → ℕ) (n : ℕ) →\n\
        \  transp (λ i → p i → ℕ) i0 f n ≡p f (transp (λ i → p i) i0 n)\n\
         wrong p f n = reflp\n"
        "!=";
      (* The side condition: the line is constant where the formula holds. *)
      rejects_reduced
        "coerce : {A B : Set} → A ≡p B → A → B\n\
         coerce p a = transp (λ i → p i) i1 a\n"
        "p i != A of type Set";
      rejects_reduced
        "coerce : {A B : Set} (p : A ≡p B) (i : I) → A → p i\n\
         coerce p i a = transp (λ j → p (i ∧ j)) i a\n"
        "p i != A of type Set";
      accepts_reduced
        "postulate f : Bool → I\n\
         move : ℕ → ℕ\n\
         move n = transp (λ _ → ℕ) (f true ∧ f false) n\n";
      rejects_reduced
        "postulate f : Bool → I\n\
         move : {A B : Set} → A ≡p B → (i : I) → A → B\n\
         move p i = transp (λ j → p j) (f true ∨ (i ∧ ~ i))\n"
        (* As Agda 2.8.0, the line's binder is told apart from [i]. *)
        "p i₁ != A of type Set";
      (* A repeated literal is one constraint, and a contradiction ends a
         conjunction. *)
      accepts_reduced
        "move : ℕ → (i : I) → ℕ\n\
         move n i = transp (λ _ → ℕ) (i ∧ i) n\n\
         move′ : {A B : Set} → A ≡p B → (i : I) → A → B\n\
         move′ p i = transp (λ j → p j) (~ i ∧ i ∧ i)\n";
      (* No endpoints make [~ i ∧ i] hold, so nothing is compared. *)
      accepts_reduced
        "move : {A B : Set} → A ≡p B → (i : I) → A → B\n\
         move p i = transp (λ j → p j) (~ i ∧ i)\n";
      rejects_reduced
        "move : {A B : Set} → A ≡p B → A → B\nmove p = transp (λ j → p j) _\n"
        "unsupported: transp: a formula that waits for a metavariable";
      rejects_reduced
        "partial : (A : I → Set) → I → A i0 → A i1\npartial A = transp A\n"
        "transp must be fully applied");
  it "should peel one successor only across an entire composition" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source left base right =
        {|
open import Agda.Primitive.Cubical renaming (primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
join : {x : Nat} → x ≡ x → x ≡ x → x ≡ x → x ≡ x
join p q r i = hcomp (λ { j (i = i0) → p j ; j (i = i1) → r j }) (q i)
step : {x : Nat} → x ≡ x → suc x ≡ suc x
step p i = suc (p i)
test : {x : Nat} (p q r : x ≡ x) (s : suc x ≡ suc x) (i : I)
     → join |}
        ^ left ^ " " ^ base ^ " " ^ right
        ^ {| i ≡ suc (join p q r i)
test p q r s i j = suc (join p q r i)
|}
      in
      let p, q, r = ("(step p)", "(step q)", "(step r)") in
      Source_cases.accepts ~bare:true ~options (source p q r);
      let wrong left base right =
        Source_cases.rejects ~bare:true ~options (source left base right)
          "at the endpoint i0"
      in
      (* All corners agree, including for the arbitrary loop s. *)
      wrong q q r;
      wrong p r r;
      wrong p q p;
      wrong "s" q r;
      wrong p "s" r;
      wrong p q "s");
  it "should return a literal base only when every wall reads it" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source left base right =
        {|
open import Agda.Primitive.Cubical renaming (primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
join : {x : Nat} → x ≡ x → x ≡ x → x ≡ x → x ≡ x
join p q r i = hcomp (λ { j (i = i0) → p j ; j (i = i1) → r j }) (q i)
four : 4 ≡ 4
four _ = 4
data T : Nat → Set where
  t : (n : Nat) → T (suc n)
test : (s : 4 ≡ 4) (q : 3 ≡ 3) (i : I) → T (join |}
        ^ left ^ " " ^ base ^ " " ^ right ^ {| i)
test s q i = t _
|}
      in
      Source_cases.accepts ~bare:true ~options (source "four" "four" "four");
      (* A successor base reads each literal wall as a successor. *)
      Source_cases.accepts ~bare:true ~options
        (source "four" "(λ i → suc (q i))" "four");
      let wrong left base right =
        Source_cases.rejects ~bare:true ~options (source left base right)
          "T (suc"
      in
      wrong "s" "four" "four";
      wrong "four" "s" "four";
      wrong "four" "four" "s";
      let nested wall =
        {|
open import Agda.Primitive.Cubical renaming (primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
test : (s : 4 ≡ 4) (i k : I)
     → hcomp (λ { j (i = i0) → 4 ; j (i = i1) → 4 ; j (k = i0) → |}
        ^ wall ^ {| }) 4 ≡ 4
test s i k _ = 4
|}
      in
      Source_cases.accepts ~bare:true ~options (nested "4");
      Source_cases.rejects ~bare:true ~options (nested "s j") "4 != ");
  it "should peel a successor from every component of any system" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let header =
        {|
open import Agda.Primitive.Cubical renaming (primHComp to hcomp)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
|}
      in
      let single wall =
        header
        ^ {|test : {x : Nat} (p q : x ≡ x) (s : suc x ≡ suc x) (i : I)
     → hcomp (λ { j (i = i0) → |}
        ^ wall
        ^ {| }) (suc (q i))
     ≡ suc (hcomp (λ { j (i = i0) → p j }) (q i))
test p q s i j = suc (hcomp (λ { j (i = i0) → p j }) (q i))
|}
      in
      Source_cases.accepts ~bare:true ~options (single "suc (p j)");
      Source_cases.rejects ~bare:true ~options (single "s j") "suc (primHComp";
      let three wall =
        header
        ^ {|test : {x : Nat} (s : suc x ≡ suc x) (i k : I)
     → hcomp (λ { j (i = i0) → suc x ; j (i = i1) → |}
        ^ wall
        ^ {| ; j (k = i0) → suc x }) (suc x)
     ≡ suc (hcomp (λ { j (i = i0) → x ; j (i = i1) → x ; j (k = i0) → x }) x)
test {x} s i k j =
  suc (hcomp (λ { j (i = i0) → x ; j (i = i1) → x ; j (k = i0) → x }) x)
|}
      in
      Source_cases.accepts ~bare:true ~options (three "suc x");
      Source_cases.rejects ~bare:true ~options (three "s j") "s j");
  it "should transport a dependent field along its recursive predecessor"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let prelude =
        {|
module test where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (i0; primINeg; primTransp)
module _ (A : Set) where
  data D : Set
  data Good (x : A) : D → Set
  data D where
    nil : D
    cons : (x : A) (xs : D) → Good x xs → D
  data Good x where
    empty : Good x nil
tr : D Nat → D Nat
tr = primTransp (λ _ → D Nat) i0
headD : D Nat → Nat
headD nil = 0
headD (cons x _ _) = x
|}
      in
      let shape proof =
        {|
shape : (x : Nat) (xs : D Nat) (p q : Good Nat x xs)
  → tr (cons x xs p) ≡ cons x (tr xs)
      (primTransp (λ i → Good Nat x (primTransp (λ _ → D Nat) (primINeg i) xs)) i0 |}
        ^ proof ^ ")\nshape x xs p q i = tr (cons x xs p)\n"
      in
      Source_cases.accepts ~bare:true ~options
        (prelude ^ shape "p"
       ^ "test : headD (tr (cons 2 nil empty)) ≡ 2\ntest i = 2\n");
      let reject body endpoint =
        Source_cases.rejects ~bare:true ~options (prelude ^ body)
          ("at the endpoint " ^ endpoint)
      in
      reject (shape "q") "i1";
      reject "wrong : headD (tr (cons 2 nil empty)) ≡ 0\nwrong i = 0\n" "i0";
      reject
        {|
drop : (x : Nat) (xs : D Nat) (p : Good Nat x xs) → tr (cons x xs p) ≡ cons x xs p
drop x xs p i = cons x xs p
|}
        "i0");
  it "should keep a natural index and transport its dependent payload"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source payload =
        {|
open import Agda.Primitive using (Level; lsuc)
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
record Family (ℓ : Level) : Set (lsuc ℓ) where
  field at : Nat → Set ℓ
open Family
data Pack {ℓ : Level} (X : Family ℓ) : Set ℓ where
  inj : {n : Nat} → at X n → Pack X
test : ∀ {ℓ} (X : Family ℓ) (n : Nat) (x : at X n)
     → primTransp (λ _ → Pack X) i0 (inj {n = n} x) ≡ inj {n = n} |}
        ^ payload ^ "\ntest X n x i = inj {n = n} " ^ payload ^ "\n"
      in
      Source_cases.accepts ~bare:true ~options
        (source "(primTransp (λ _ → at X n) i0 x)");
      Source_cases.rejects ~bare:true ~options (source "x") "at the endpoint i0");
  it "should reduce hcomp and check its base against its sides" (fun () ->
      let composition =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n\
           open import Agda.Primitive.Cubical using ()\n\
          \  renaming (primHComp to hcomp)\n\
           reflp : {A : Set} {x : A} → x ≡p x\n\
           reflp {x = x} = λ i → x\n"
      in
      let accepts_composed body =
        accepts ~options:cubical (composition ^ body)
      in
      let rejects_composed body fragment =
        rejects ~options:cubical (composition ^ body) fragment
      in
      accepts_composed
        "compPath : {A : Set} {x y z : A} → x ≡p y → y ≡p z → x ≡p z\n\
         compPath {x = x} p q i =\n\
        \  hcomp (λ { j (i = i0) → x ; j (i = i1) → q j }) (p i)\n\
         ends : {A : Set} {x y z : A} (p : x ≡p y) (q : y ≡p z) →\n\
        \  compPath p q i0 ≡p x\n\
         ends p q = reflp\n\
         full : {A : Set} (a : A) → hcomp {φ = i1} (λ _ _ → a) a ≡p a\n\
         full a = reflp\n\
         fun : (f : ℕ → ℕ) (n : ℕ) (i : I) →\n\
        \  hcomp {A = ℕ → ℕ} {φ = i} (λ _ _ → f) f n ≡p\n\
        \  hcomp {A = ℕ} {φ = i} (λ _ _ → f n) (f n)\n\
         fun f n i = reflp\n\
         eta : (f : ℕ → ℕ) (i : I) →\n\
        \  hcomp {A = ℕ → ℕ} {φ = i} (λ _ _ → f) f ≡p\n\
        \  (λ n → hcomp {A = ℕ} {φ = i} (λ _ _ → f n) (f n))\n\
         eta f i = reflp\n\
         along : (f : I → ℕ) (k i : I) →\n\
        \  hcomp {A = I → ℕ} {φ = i} (λ _ _ → f) f k ≡p\n\
        \  hcomp {A = ℕ} {φ = i} (λ _ _ → f k) (f k)\n\
         along f k i = reflp\n\
         square : {A : Set} {x : A} (p : x ≡p x) → (i j : I) →\n\
        \  Partial (i ∨ ~ i) A\n\
         square {x = x} p = λ { i j (i = i0) → x ; i j (i = i1) → p j }\n\
         blank : {A : Set} {x : A} (p : x ≡p x) → I → (i : I) →\n\
        \  Partial (i ∨ ~ i) A\n\
         blank {x = x} p = λ { _ i (i = i0) → x ; _ i (i = i1) → p i }\n";
      (* Upstream keeps these stuck: a variable type, and agx keeps a
         function stuck when it cannot see the sort of its domain. *)
      rejects_composed
        "stuck : {A : Set} (a : A) (i : I) → hcomp {φ = i} (λ _ _ → a) a ≡p a\n\
         stuck a i = reflp\n"
        "!=";
      rejects_composed
        "stuck : {A : Set} (f : A → ℕ) (a : A) (i : I) →\n\
        \  hcomp {A = A → ℕ} {φ = i} (λ _ _ → f) f a ≡p f a\n\
         stuck f a i = reflp\n"
        "!=";
      rejects_composed
        "wrong : {A : Set} (a b : A) → hcomp {φ = i1} (λ j _ → a) a ≡p b\n\
         wrong a b = reflp\n"
        "!=";
      (* The base must agree with the sides at i0. *)
      rejects_composed
        "bad : {A : Set} {x y z : A} → x ≡p y → y ≡p z → x ≡p z\n\
         bad {x = x} p q i =\n\
        \  hcomp (λ { j (i = i0) → x ; j (i = i1) → q j }) (q i)\n"
        "y != x of type A";
      rejects_composed
        "part : (u : I → Partial i1 ℕ) → ℕ → ℕ\npart u = hcomp u\n"
        "hcomp must be fully applied";
      (* Leading variables that differ, or name a constructor, stay
         refused, and so does a variable where no function is expected. *)
      rejects_composed
        "bad : {A : Set} {x : A} (p : x ≡p x) → (i : I) → I →\n\
        \  Partial (i ∨ ~ i) A\n\
         bad {x = x} p = λ { j k (j = i0) → x ; k j (k = i1) → p j }\n"
        "unsupported: cubical face constraints";
      rejects_composed
        "bad : Bool → (i : I) → Partial i Bool\n\
         bad = λ { true i (i = i1) → true }\n"
        "unsupported: cubical face constraints";
      accepts_composed
        "blank : {A : Set} {x y : A} (i : I) → I → Partial (i ∨ ~ i) A\n\
         blank {x = x} {y} i = λ { _ (i = i0) → x ; _ (i = i1) → y }\n";
      rejects_composed "bad : Bool\nbad = λ { j (j = i1) → true }\n"
        "unsupported: cubical face constraints";
      rejects_composed "bad : Partial i1 Bool\nbad = λ { j (j = i1) → true }\n"
        "");
  it "should reduce comp to hcomp and check its base against its sides"
    (fun () ->
      let composition =
        interval
        ^ "open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)\n\
           open import Agda.Primitive.Cubical using ()\n\
          \  renaming (primHComp to hcomp; primComp to comp)\n\
           reflp : {A : Set} {x : A} → x ≡p x\n\
           reflp {x = x} = λ i → x\n"
      in
      accepts ~options:cubical
        (composition
       ^ "full : (A : Set) (x : A) → comp (λ _ → A) {i1} (λ _ _ → x) x ≡p x\n\
          full A x = reflp\n\
          fun : (r : I) (f : ℕ → ℕ) (n : ℕ) →\n\
         \  comp (λ _ → ℕ → ℕ) (λ i → λ { (r = i1) → f }) f n ≡p\n\
         \  hcomp {A = ℕ} (λ i → λ { (r = i1) → f n }) (f n)\n\
          fun r f n = reflp\n");
      rejects ~options:cubical
        (composition
       ^ "stuck : (A : I → Set) (a : A i0) →\n\
         \  comp A {i0} (λ _ → isOneEmpty) a ≡p primTransp A i0 a\n\
          stuck A a = reflp\n")
        "!=";
      rejects ~options:cubical
        (composition
       ^ "bad : {A : Set} {x y z : A} → x ≡p y → y ≡p z → x ≡p z\n\
          bad {A = A} {x = x} p q i =\n\
         \  comp (λ _ → A) (λ j → λ { (i = i0) → x ; (i = i1) → q j }) (q i)\n"
        )
        "y != x of type A";
      rejects ~options:cubical
        (composition
       ^ "part : (A : Set) → A → A\n\
          part A = comp (λ _ → A) (λ _ → isOneEmpty)\n")
        "comp must be fully applied");
  it "should let an unannotated binder range over the interval" (fun () ->
      accepts ~options:cubical
        (interval
       ^ "middle : {A : Set} (u : ∀ i → Partial i1 A) (j : I) → A\n\
          middle u j = u (j ∧ ~ j) 1=1\n\
          same : (i : I) (u : Partial i Bool) (v : Partial (~ i) Bool)\n\
         \  (o p : IsOne (i ∨ ~ i)) → Bool → Bool\n\
          same i u v o p b = b\n");
      (* The function type has the sort of its codomain. *)
      rejects ~options:cubical
        (interval ^ "Faces : Set\nFaces = ∀ i → Partial i Bool\n")
        "SSet !=< Set");
  it "should declare the Kan operations only in their module" (fun () ->
      rejects ~options:cubical "primitive\n  primHComp : Set\n"
        "declared only by Agda.Primitive.Cubical";
      rejects ~options:cubical
        "open import Agda.Primitive.Cubical using (I)\n\
         primitive\n\
        \  primPOr : Set\n"
        "declared only by Agda.Primitive.Cubical";
      primitive_module
        "{-# BUILTIN IZERO i0 #-}\n\
         {-# BUILTIN IONE i1 #-}\n\
         {-# BUILTIN ISONE IsOne #-}\n\
         postulate itIsOne : IsOne i0\n\
         {-# BUILTIN ITISONE itIsOne #-}\n"
        "ITISONE does not have the type of the builtin";
      primitive_module
        "{-# BUILTIN ISONE IsOne #-}\n\
         {-# BUILTIN IZERO i0 #-}\n\
         {-# BUILTIN ITISONE i0 #-}\n"
        "ITISONE needs a postulate";
      primitive_module "{-# BUILTIN PARTIAL Partial #-}\n"
        "PARTIAL needs the ISONE builtin";
      (* Without [primComp] and [primTransp], [primHComp] has nothing to
         complete. *)
      primitive_module
        "{-# BUILTIN IZERO i0 #-}\n\
         {-# BUILTIN IONE i1 #-}\n\
         primitive\n\
        \  primIMin primIMax : I → I → I\n\
        \  primINeg : I → I\n\
         {-# BUILTIN ISONE IsOne #-}\n\
         {-# BUILTIN PARTIAL Partial #-}\n\
         primitive\n\
        \  primHComp : I\n\
         postulate bad : primComp\n"
        "primComp";
      primitive_module "primitive\n  primPOr : I\n"
        "primitive needs the ISONE builtin";
      primitive_module
        "{-# BUILTIN ISONE IsOne #-}\nprimitive\n  primHComp : I\n"
        "primitive needs the PARTIAL builtin";
      rejects ~options:cubical "{-# BUILTIN ISONE IsOne #-}\n"
        "Duplicate binding for built-in thing ISONE";
      rejects ~options:cubical
        (interval ^ "postulate p : Set\n{-# BUILTIN PATHP p #-}\n")
        "Duplicate binding for built-in thing PATHP")

(* Generated interval expressions under a path, compared with pinned Agda
   2.8.0. *)
let () =
  describe "interval differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let module E = struct
    type t =
      | Zero
      | One
      | Var of string
      | Neg of t
      | Min of t * t
      | Max of t * t
  end in
  let rec render : E.t -> string = function
    | Zero -> "i0"
    | One -> "i1"
    | Var v -> v
    | Neg a -> "(~ " ^ render a ^ ")"
    | Min (a, b) -> "(" ^ render a ^ " ∧ " ^ render b ^ ")"
    | Max (a, b) -> "(" ^ render a ^ " ∨ " ^ render b ^ ")"
  in
  let rec random state variables depth : E.t =
    match if depth = 0 then pick state 2 else pick state 6 with
    | 0 -> Var (List.nth variables (pick state (List.length variables)))
    | 1 ->
        if pick state 3 = 0 then if pick state 2 = 0 then Zero else One
        else Var (List.nth variables (pick state (List.length variables)))
    | 2 | 3 -> Neg (random state variables (depth - 1))
    | 4 ->
        Min
          ( random state variables (depth - 1),
            random state variables (depth - 1) )
    | _ ->
        Max
          ( random state variables (depth - 1),
            random state variables (depth - 1) )
  in
  (* One law of De Morgan algebras applied at the root, or, when [sound] is
     false, one step that is not a law: ∧ for ∨, a dropped negation, a
     variable renamed, or a ∧ ~ a = i0 and a ∨ ~ a = i1. *)
  let step state variables sound (a : E.t) : E.t =
    let other () = random state variables 1 in
    if sound then
      match (pick state 12, a) with
      | 0, Min (b, c) -> Min (c, b)
      | 0, Max (b, c) -> Max (c, b)
      | 1, _ -> Neg (Neg a)
      | 2, Neg (Min (b, c)) -> Max (Neg b, Neg c)
      | 2, Neg (Max (b, c)) -> Min (Neg b, Neg c)
      | 3, _ -> Min (a, a)
      | 4, _ -> Max (a, a)
      | 5, _ -> Max (a, Min (a, other ()))
      | 6, _ -> Min (a, Max (a, other ()))
      | 7, Min (b, Max (c, d)) -> Max (Min (b, c), Min (b, d))
      | 7, Max (b, Min (c, d)) -> Min (Max (b, c), Max (b, d))
      | 8, _ -> Min (a, One)
      | 9, _ -> Max (Zero, a)
      | 10, Zero -> Min (other (), Zero)
      | 10, One -> Max (One, other ())
      | 11, Neg Zero -> One
      | 11, Neg One -> Zero
      | 11, Neg (Neg b) -> b
      | _ -> Min (a, a)
    else
      match (pick state 6, a) with
      | 0, Min (b, c) -> Max (b, c)
      | 0, Max (b, c) -> Min (b, c)
      | 1, Neg b -> b
      | 2, Var v -> Var (List.find (fun w -> w <> v) (List.rev variables))
      | 3, _ -> Min (a, Neg a)
      | 4, Min (b, Neg c) when b = c -> Zero
      | 4, Max (b, Neg c) when b = c -> One
      | 5, _ -> Max (a, Neg a)
      | _ -> Neg a
  in
  let rec value env : E.t -> bool = function
    | Zero -> false
    | One -> true
    | Var v -> List.assoc v env
    | Neg a -> not (value env a)
    | Min (a, b) -> value env a && value env b
    | Max (a, b) -> value env a || value env b
  in
  let variables = [ "i"; "j"; "k" ] in
  let generate state =
    let buffer = Buffer.create 512 in
    for d = 0 to pick state 4 do
      let line format =
        Printf.ksprintf (fun s -> Buffer.add_string buffer (s ^ "\n")) format
      in
      match pick state 4 with
      | 0 | 1 ->
          (* An equation between two expressions, the second obtained by
             up to three steps, one of them unsound one time in three. *)
          let a = random state variables 3 in
          let unsound = pick state 3 = 0 in
          let steps = 1 + pick state 3 in
          let bad = pick state steps in
          let b = ref a in
          for s = 0 to steps - 1 do
            b := step state variables (not (unsound && s = bad)) !b
          done;
          line "e%d : (i j k : I) → p %s ≣ p %s" d (render a) (render !b);
          line "e%d i j k = refl" d
      | 2 ->
          (* A closed expression at an endpoint. *)
          let a = random state [ "i0" ] 3 in
          let a = if a = Var "i0" then E.Zero else a in
          let at_one = value [ ("i0", false) ] a in
          let endpoint = if pick state 4 = 0 then not at_one else at_one in
          line "c%d : p %s ≣ %s" d (render a) (if endpoint then "y" else "x");
          line "c%d = refl" d
      | _ ->
          (* A path whose boundary Agda checks: p (e i) is a path from x to
             y when e is i0 at i0 and i1 at i1. *)
          let a = random state [ "i" ] 3 in
          let forward = pick state 2 = 0 in
          line "q%d : %s" d (if forward then "x ≡ y" else "y ≡ x");
          line "q%d i = p %s" d (render a)
    done;
    Buffer.contents buffer
  in
  let source name body =
    "{-# OPTIONS --cubical #-}\nmodule " ^ name ^ " where\n"
    ^ {|open import Agda.Primitive.Cubical
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Equality renaming (_≡_ to _≣_)
module _ {A : Set} {x y : A} (p : x ≡ y) where
|}
    ^ String.concat ""
        (List.map
           (fun l -> if l = "" then "" else "  " ^ l ^ "\n")
           (String.split_on_char '\n' body))
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "C%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_INTERVAL_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_INTERVAL_SEED") in
          let count = int_of_string (Sys.getenv "AGX_INTERVAL_COUNT") in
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
        "RARRARAAAAAARARRARRRARARRARARRRRRRARARRARRARARRRAAARRARAAAARRAARARARAARRRAARRARRRARRRARRARRRRAAARRAARAAARRARRRAARAARRARAARRAARRARRRRRRARRRRAARARRARRRARRRRRARAARRRRRRRRRRRRRRRRARRRARRARRRRARRARRRARARAARRARRRAARAAARRAAAARRRARRRRAARRAARARRRARARARRARRRRRRRRARAARRRRAAARAARARRARRARAAARAARRARRRRARARAARAARARRRAARRRRRARRARRRRRRAAARRRAARRARRRRRRAAAARRRRRRAARRAARAARRARRAAAARRRRARRRARRARARARRRRARRRRRRARRRRARRAAARAARRRAARRAARRRRAAARRARARRAAARRARARRARRRAARRRARRRRAARRRARAARRARRRRRRARAARRARARRAARRRRRARRAARRRARRRRRARRRARRARARARRAARAAARRARRRRRRRRRRAARRRRRARARRRARRRRARRRRRRRRARARAAAARRAAAARARAAAAARRRARRRRRRRRAARAARRRRRRARAAARARARRRRARRARARRAARRARRARRRARAARRRARRAARARARRRARAARAARRARRRRRRRAARARRRAAARARRRRRRRRRRAARARRRRRRARARRRARRRRAAARAAARRRARRRRRRARRARRRARRARRRRAARRRRRRRARARRRRRRRRRAAARRARARRAARARARARRAARRRRARARAARRRRARRARRRRRRRARRARAARRRRRARARRRRRARRRRRRRARARRARRRRAAARARRRRARRRAARARARRRRARRRARRRRARRRRRAARAARRRRRRRRRRRRARRRARRRRARRRRRRRRRRARRRRARARRRAARRRRRRAAARRRARARAARARAARRRRRAARAARRAARRRRARAARRRRRRAAAARRAARRRARARAARRARAARRRRARARRAARRAARRAARRRARARARRAARRRAAAAARRRRRARRRAAAARRRRRRRRRARARRARRAARAARRRARRARRARRRARRRRRRAARRRRARAARRAARARRRRARARAARRRRRARRRARARRARRAARARRARRAARARRRRRARARRRRRRRARRRARARRARRARARRRAARRRRRAARRRRRRARRAARARRARRRRRRRRRRRRRRRARRAARRRRARRRAARRARRAARRARAAARAAAARARRRRRRAARRRARARRARRAARRAARRARRRRAAARRRRAAARARARARRRARRRRRARRRRAARRRARARRRARARRAAARRARRRRARRRAARRARRRRRRRRAARAAAARRAARRRRRARARRRARRARARARARRRARRRRAARARRRARRRARRARRAARRRRRRRRAARAARRRRARRAARRRRRARRRARARRAAAARRARARAARRARRRRRRAAAAARRRRRRRAARARRRRRAAARRRARRARRARRRRRRRRAAARARAARRARAAAARARRAARARRARARARRRRRRRARRARRARRRRRRRRRRARRRRRRRRARRAARRRAARRRRRRARRRRRRRRRRRARAARARAARRRARARRARRAARARAAAARRRRRAARRAAARRRRRAAARARRRRARARARRRRARRAARRRAARRAARRRRRRARRAARAARAAAARRAARRRRRARAARAAAARRARARRRRRRAAARRAARARRARAAARRARARRAARRAARRRARRRRARRARRRRRRRAAARRRRRRRRARRRRAAARAAARRARRARRRRARRRRRRRRRRAARARAAAAARARRRARRRRRRRRAARRRAARRRRRARAARRRARRAARARARRRRARRRRRRRRRRRRRRRARRRRARRRRARARRRRRRRAAARRARAARRRAARARARRAAARAARRRRARRARRRRARRRARAARRAAARRAAARRARAARRRAAARRARRRRRRRRRRRRAARRRRARRRARRRRRRARRRARARAAARRRRRRRRRRRRRRARARRRRRRRARRARRRARARARRRRAARAARRRRAARRAARRRRARRRRARRRRRRRARRRRRRARARARRRAARARAARRAAARRRRAARAAAARARAAARARRARRRAARRRAAARAARRRRRRRRRRRARRRARARAAARRRRARAAARRAARAAARRARARRRARRRRARAARRRRRARRRRAAARRRRAARRRARRRRRARRAAARAAARRRARRRRRRARRRRRRARARRRRRARRRARRRRRARRRAAAAARRARRRRARRARRRARRRRRRRRRRRARAAAAARRARAAAARRRRARRRRRRRRRRRARRRARRAARRRARARRAARRRARRARRARRARAARRAARAAARRRAARARARRRRAAARRRRRARRARARARRRRRRRARRRAAARAARAARARARRAAARRAARARRARRRAAAAAARRRRRRARARRRRRARRRRRRRRRRRRRRRRARRRARAARARRARARRRRRRRAAARRRARAARRARARRRRARARAARARAAARRRRARRRRRRARARRAAAAARRRARARRARRARAARARARARRARRRARRRRRARARRAARRRARRAAARRARRRARRARARAARARRARRRRRRAAARRRRRRRRRARRRRRARAARRRRRRAARARRARRARRRRARRRRAAARRRRRRAAARAAARRRARARRARRARARRARRAARARAARRRRRARRARRRRARRARRARRRRAAARRRRRRARRRRARRRRARAARAAAAARRRRAAAARARRRRRAARARAARRRRRRRRARAAAARRARRRRRRRRRRRARRAAARRRRRAARARRRRARARRRARRAARRRARRARRAAARRRAAARARARARARRRRARRRRARARAAARRRAARRARARAAAARRRRRRRRRARRRRRRRRAARRRRARARRARAAARRAR"
      in
      it "should compare generated interval expressions as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"4195f54f5369ddf2dbf7d2a5ff42d0ec"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "C%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
