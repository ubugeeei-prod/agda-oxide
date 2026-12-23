let describe = Test.describe
let accepts, check, rejects = Source_cases.(accepts, check, rejects)

let () =
  describe "indices" @@ fun it ->
  Index_fields_test.register it;
  it "should project a function result at a dependent pair index" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let law eq rhs =
        Printf.sprintf
          {|open import Agda.Builtin.Sigma using (Σ; _,_; fst)
law : (P : ℕ → Set) (f : ℕ → Σ ℕ P) (i x : ℕ) (a : P x) →
      %s → P (fst (f i))
law P f i x a refl = %s
|}
          eq rhs
      in
      accepts ~options (law "f i ≡ (x , a)" "a");
      rejects ~options (law "(x , a) ≡ f i" "x") "!=<");
  it "should refine an eta field at a constant constructor function" (fun () ->
      let source ?(eta = "") equation result =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
record P : Set where
%s  constructor pair
  field f : Bool → Bool
        tag : Bool
open P
law : (p : P) → %s → %s
law p refl = refl
|}
          eta equation result
      in
      let equation = "f p ≡ (λ _ → true)" in
      let result = "p ≡ pair (λ _ → true) (tag p)" in
      accepts ~bare:true (source equation result);
      accepts ~bare:true (source "(λ _ → true) ≡ f p" result);
      rejects ~bare:true
        (source equation "p ≡ pair (λ _ → false) (tag p)")
        "!=<";
      rejects ~bare:true
        (source ~eta:"  no-eta-equality\n" equation result)
        "cannot decide whether the constructor refl applies";
      rejects ~bare:true
        (source "f p ≡ (λ _ → f p true)" result)
        "cannot decide whether the constructor refl applies";
      rejects ~bare:true
        (source "f p ≡ f p" "p ≡ p")
        "cannot eliminate the reflexive equation");
  it "should infer an implicit under the refined constant field" (fun () ->
      let source value =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma
data _≡_ {X : Set} : X → X → Set where
 instance refl : {x : X} → x ≡ x
infix 0 _≡_
data Empty : Set where
Pair = Σ (Bool → Bool) (λ f → f true ≡ f false)
ones : Bool → Bool
ones = λ _ → true
outer : (p : Pair) → ((true ≡ fst p true) → Empty) → fst p ≡ ones → Empty
outer = law
 where
  module _ (p : Pair) where
   alias = fst p
   law : ((%s ≡ alias true) → Empty) → alias ≡ ones → Empty
   law d refl = d refl
|}
          value
      in
      accepts ~bare:true (source "true");
      rejects ~bare:true (source "false") "!=<");
  it "should permit reflexive index deletion only at a strict split without K"
    (fun () ->
      let options = "{-# OPTIONS --safe --two-level --without-K #-}\n" in
      let family sort =
        "data Eq (A : Set) (x : A) : A → " ^ sort ^ " where\n"
        ^ "  r : Eq A x x\nelim : {A : Set} {x : A} → Eq A x x → ℕ\n"
        ^ "elim r = 0\n"
      in
      accepts ~options (family "SSet");
      rejects ~options (family "Set") "cannot eliminate the reflexive equation");
  it "should check the instantiated index before accepting payload injectivity"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let data = "data D (n : ℕ) : ℕ → Set where\n  c : ℕ → D n n\n" in
      accepts ~options
        (data
       ^ {|
inj : {x y : ℕ} → _≡_ {A = D zero zero} (c x) (c y) → x ≡ y
inj refl = refl
|}
        );
      rejects ~options
        (data
       ^ {|
inj : {n x y : ℕ} → _≡_ {A = D n n} (c x) (c y) → x ≡ y
inj refl = refl
|}
        )
        "cannot apply constructor injectivity without K");
  it "should skip the arguments that an inner constructor's indices fix"
    (fun () ->
      (* [n] occurs in [suc n] and as the hidden argument of [_∷_], which
         the type of [xs] fixes. Pinned Agda 2.8.0 accepts [here-injective]
         and rejects [pair-injective], whose [m] is repeated in plain
         positions. *)
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let vectors =
        {|
data Vec (A : Set) : ℕ → Set where
  []  : Vec A zero
  _∷_ : {n : ℕ} → A → Vec A n → Vec A (suc n)

data Any {A : Set} (P : A → Set) : {n : ℕ} → Vec A n → Set where
  here  : ∀ {n x} {xs : Vec A n} → P x → Any P (x ∷ xs)
  there : ∀ {n x} {xs : Vec A n} → Any P xs → Any P (x ∷ xs)
|}
      in
      accepts ~options
        (vectors
       ^ {|
here-injective : ∀ {A : Set} {P : A → Set} {n x xs} {p q : P x} →
                 here {P = P} {n = n} {xs = xs} p ≡ here q → p ≡ q
here-injective refl = refl
|}
        );
      rejects ~options
        {|
data Pair : ℕ → ℕ → Set where
  pair : (m n : ℕ) → ℕ → Pair (suc m) (suc (m + n))

pair-injective : ∀ {m n a b} → pair m n a ≡ pair m n b → a ≡ b
pair-injective refl = refl
|}
        "cannot eliminate the reflexive equation");
  it "should use the path in a nested index to determine an earlier index"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      accepts ~options
        {|
data At {A : Set} (x : A) : A → Set where
  at : ∀ {y} → x ≡ y → At x y

data Mark {A : Set} {x : A} : (y : A) → At x y → A → Set where
  marked : Mark x (at refl) x

unique : ∀ {A : Set} {x y u v : A} {witness : At x y} →
         Mark y witness u → Mark y witness v → u ≡ v
unique marked marked = refl
|});
  it "should refuse a reflexive path hidden in a nested index" (fun () ->
      rejects ~options:"{-# OPTIONS --safe --without-K #-}\n"
        {|
data At {A : Set} (x : A) : A → Set where
  at : ∀ {y} → y ≡ y → At x y

data Mark {A : Set} {x : A} : (y : A) → At x y → Set where
  marked : Mark x (at refl)

stuck : ∀ {A : Set} {x : A} (P : Mark x (at refl) → Set) →
        P marked → (p : Mark x (at refl)) → P p
stuck P base marked = base
|}
        "cannot eliminate the reflexive equation x = x without K");
  it "should ensure that conflict and cycle rule a case out" (fun () ->
      accepts
        {|
zero≢suc : ∀ {n} → zero ≡ suc n → ⊥
zero≢suc ()
suc≢zero : ∀ {n} → suc n ≡ zero → ⊥
suc≢zero ()
[]≢∷ : ∀ {x : ℕ} {xs} → [] ≡ x ∷ xs → ⊥
[]≢∷ ()
n≢suc-n : ∀ n → n ≡ suc n → ⊥
n≢suc-n n ()
literal : 2 ≡ 3 → ⊥
literal ()
|};
      rejects "f : ∀ n → n ≡ n → ⊥\nf n ()\n" "not absurd";
      rejects "f : zero ≡ zero → ⊥\nf ()\n" "not absurd");
  it "should rule out a cycle only through constructors" (fun () ->
      let pred = "pred : ℕ → ℕ\npred zero = zero\npred (suc m) = m\n" in
      accepts
        (pred
       ^ {|
peeled : ∀ n → suc n ≡ suc (suc n) → ⊥
peeled n ()
mixed : ∀ n (xs : List ℕ) → xs ≡ pred n ∷ xs → ⊥
mixed n xs ()
reduced : ∀ n → n ≡ 1 + n → ⊥
reduced n ()
|}
        );
      (* n = 1 solves this equation, so an absurd pattern would prove ⊥. *)
      rejects
        (pred ^ "never : ∀ n → n ≡ suc (pred n) → ⊥\nnever n ()\n")
        "n occurs in suc (pred n)";
      rejects
        (pred ^ "never : ∀ n → n ≡ suc (suc (pred n)) → ⊥\nnever n ()\n")
        "n occurs in suc (suc (pred n))";
      rejects
        {|
data Tree : Set where
  leaf : Tree
  node : (ℕ → Tree) → Tree

never : ∀ t → t ≡ node (λ _ → t) → ⊥
never t ()
|}
        "t occurs in node (λ _ → t)");
  it "should leave equations through record constructors undecided" (fun () ->
      let box =
        "record Box : Set where\n\
        \  constructor box\n\
        \  field\n\
        \    unbox : ℕ\n\
         open Box\n"
      in
      (* Pinned Agda expands b and finds a cycle. The cycle rule here follows
         only datatype constructors, so it leaves this equation undecided. *)
      rejects
        (box ^ "eta : ∀ b → b ≡ box (suc (unbox b)) → ⊥\neta b ()\n")
        "b occurs in box (suc (b .unbox))";
      rejects
        (box
       ^ {|
predBox : ℕ → Box
predBox zero = box zero
predBox (suc m) = box m
never : ∀ n → n ≡ suc (unbox (predBox n)) → ⊥
never n ()
|}
        )
        "n occurs in suc (predBox n .unbox)";
      (* Eta makes this equation reflexive, so refl applies. *)
      rejects
        (box ^ "same : ∀ b → b ≡ box (unbox b) → ⊥\nsame b ()\n")
        "b occurs in box (b .unbox)");
  it "should use a later equality to decide an absurd record pattern" (fun () ->
      let record =
        {|
record ZeroOnly (n : ℕ) : Set where
  field
    evidence : n ≡ 0
|}
      in
      accepts
        (record
       ^ {|
absurd-first : ∀ {n} → .{{ZeroOnly n}} → n ≡ 1 → ⊥
absurd-first {{()}} refl

equality-first : ∀ {n} → n ≡ 1 → ZeroOnly n → ⊥
equality-first refl ()
|}
        );
      rejects
        (record
       ^ {|
inhabited : ∀ {n} → ZeroOnly n → n ≡ 0 → ⊥
inhabited () refl
|})
        "not absurd";
      (* Agda scope checks the right-hand side of an absurd clause, warns,
         and ignores it. *)
      accepts (record ^ "absurd : ZeroOnly 1 → ℕ\nabsurd () = Set\n");
      rejects
        (record ^ "absurd : ZeroOnly 1 → ℕ\nabsurd () = unknown\n")
        "not in scope: unknown";
      rejects
        (record
       ^ {|
absurd : ZeroOnly 1 → ℕ
absurd ()
  where
    unchecked : ℕ
|})
        "unsupported: an absurd clause with auxiliary declarations");
  it "should retain the guards on eta and dependent record fields" (fun () ->
      rejects
        {|
record NoEta (n : ℕ) : Set where
  no-eta-equality
  field
    evidence : n ≡ 0

bad : ∀ {n} → NoEta n → n ≡ 1 → ⊥
bad () refl
|}
        "not absurd";
      rejects
        {|
record Coinductive (n : ℕ) : Set where
  coinductive
  field
    evidence : n ≡ 0

bad : ∀ {n} → Coinductive n → n ≡ 1 → ⊥
bad () refl
|}
        "pattern matching on coinductive types is not allowed";
      rejects
        {|
record Dependent (n : ℕ) : Set where
  field
    index : ℕ
    evidence : index ≡ n

bad : ∀ {n} → Dependent n → n ≡ 1 → ⊥
bad () refl
|}
        "not absurd");
  it "should find an empty field after inhabited fields in nested eta records"
    (fun () ->
      let nested carrier =
        "record R : Set where\n  field\n    n : ℕ\n    result : " ^ carrier
        ^ "\nrecord Box : Set where\n  field\n    n : ℕ\n    r : R\n"
        ^ "f : Box → ℕ\nf ()\n"
      in
      accepts (nested "⊥");
      rejects (nested "ℕ") "not absurd");
  it "should refine a projected record field with a constructor that has fields"
    (fun () ->
      (* Agda 2.8.0 accepts each case and rejects the last body. *)
      let source =
        {|open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
data Tm : Set where
  rfl : Tm
  ne : Tm → Tm
data Id : Tm → Set where
  rflₙ : Id rfl
  neₙ : (t : Tm) → Id (ne t)
data View : (t : Tm) → Id t → Set where
  rfl₌ : View rfl rflₙ
  ne₌ : (t : Tm) → View (ne t) (neₙ t)
data Tag : Tm → Set where
  rflv : Tag rfl
  nev : (t : Tm) → Tag (ne t)
P : Set
P = Σ Tm (λ t → Σ (Id t) (λ _ → Tm))
Q : Set
Q = Σ Tm (λ _ → Σ Tm (λ _ → Tm))
view : (p : P) → View (fst p) (fst (snd p)) → Tm
view (t , rest) = λ where
  rfl₌ → rfl
  (ne₌ u) → u
nested : (q : Q) → Tag (fst (snd q)) → Σ Tm (λ x → x ≡ fst (snd q))
nested q rflv = rfl , refl
nested q (nev t) = ne t , refl
|}
      in
      accepts source;
      rejects
        (source
       ^ "bad : (q : Q) → Tag (fst (snd q)) → fst (snd q) ≡ rfl\n\
          bad q rflv = refl\n\
          bad q (nev t) = refl\n")
        "!=<");
  it "should infer implicits after a split fixes two fields of a nested pair"
    (fun () ->
      (* The split refines [p] to [(rfl , (rflₙ , p.snd.snd))]. Agda
         2.8.0 accepts this module. *)
      accepts
        {|open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
data Tm : Set where
  rfl : Tm
  ne : Tm → Tm
data Id : Tm → Set where
  rflₙ : Id rfl
  neₙ : (t : Tm) → Id (ne t)
data View : (t : Tm) → Id t → Set where
  rfl₌ : View rfl rflₙ
  ne₌ : (t : Tm) → View (ne t) (neₙ t)
id : {A : Set} → A → A
id x = x
P : Set
P = Σ Tm (λ t → Σ (Id t) (λ _ → Tm))
g : (p : P) → View (fst p) (fst (snd p)) → Tm
g p = λ where
  rfl₌ → id (snd (snd p))
  (ne₌ u) → id u
h : (p : P) → View (fst p) (fst (snd p)) → snd (snd p) ≡ snd (snd p)
h p = λ where
  rfl₌ → id refl
  (ne₌ u) → refl
|});
  it "should report a resource limit when the next record needs a deeper split"
    (fun () ->
      let boxes =
        "record End : Set where\nrecord Box (A : Set) : Set where\n"
        ^ "  field get : A\n"
      in
      let rec box n carrier =
        if n = 0 then carrier else "Box (" ^ box (n - 1) carrier ^ ")"
      in
      let nested depth carrier =
        boxes ^ "elim : " ^ box depth carrier ^ " → ⊥\nelim ()\n"
      in
      accepts (nested 31 "⊥");
      accepts (nested 32 "⊥");
      rejects (nested 32 "End") "not absurd";
      (* An omitted branch starts the same search on its argument. *)
      accepts
        (boxes ^ "data D : Set where\n  ok : D\n  bad : " ^ box 32 "⊥"
       ^ " → D\nelim : D → ℕ\nelim ok = 0\n");
      List.iter
        (fun depth ->
          match check (nested depth "⊥") with
          | Error diagnostic ->
              Test.assert_eq ~expected:Check.Resource diagnostic.kind
          | Ok _ -> Test.fail "record emptiness exceeded the depth budget")
        [ 33; 34 ]);
  it "should keep a record field with a stuck equation potentially inhabited"
    (fun () ->
      rejects
        {|
record Box (A : Set) : Set where
  field get : A
bad : (f : ℕ → ℕ) (n m : ℕ) → Box (f n ≡ f m) → ℕ
bad f n m ()
|}
        "not absurd");
  it "should allow an absurd IsOne pattern only on the empty face" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let interval = "open import Agda.Primitive.Cubical\n" in
      accepts ~options (interval ^ "f : IsOne i0 → ℕ\nf ()\n");
      rejects ~options
        (interval ^ "f : IsOne i1 → ℕ\nf ()\n")
        "cannot match on a value of type IsOne i1";
      rejects ~options
        (interval ^ "f : {i : I} → IsOne i → ℕ\nf ()\n")
        "cannot match on a value of type IsOne i:";
      rejects ~options
        (interval ^ "postulate T : I → Set\nf : T i0 → ℕ\nf ()\n")
        "cannot match on a value of type T i0");
  it "should split a proof field only for a propositional result" (fun () ->
      let options = "{-# OPTIONS --prop #-}\n" in
      let proofs =
        {|
data P : Prop where
  proof : P
data Q : Prop where
  pack : P → Q
|}
      in
      accepts ~options (proofs ^ "unpack : Q → P\nunpack (pack proof) = proof\n");
      rejects ~options
        (proofs ^ "bad : Q → ℕ\nbad (pack proof) = 0\n")
        "cannot split on a datatype in Prop");
  Index_unification_test.register it;
  Index_equations_test.register it
