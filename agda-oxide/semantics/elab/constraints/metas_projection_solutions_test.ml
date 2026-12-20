let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a projected selector's discriminant" (fun () ->
      let source branches =
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
Pair = Σ ℕ (λ _ → ℕ)
pick : Pair → Pair → ℕ → Pair
|}
        ^ branches
        ^ {|
example : (a b : Pair) (n : ℕ) → fst (pick a b _) ≡ fst (pick a b n)
example a b n = refl
|}
      in
      accepts (source "pick a b zero = a\npick a b (suc n) = b");
      rejects
        (source "pick a b zero = zero , zero\npick a b (suc n) = n , n")
        "unsolved metavariable");
  it "should infer arguments of stuck calls through the same projected field"
    (fun () ->
      let options =
        "{-# OPTIONS --safe --without-K --lossy-unification #-}\n"
      in
      let source lhs rhs proof =
        {|
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
split : ℕ → ℕ → Σ ℕ (λ a → a ≡ a)
split zero y = y , refl
split (suc x) zero = x , refl
split (suc x) (suc y) = split x y
example : (n m : ℕ) → split |}
        ^ lhs ^ " .fst ≡ split " ^ rhs ^ " .fst\nexample n m = " ^ proof ^ "\n"
      in
      let direct = source "_ _" "n m" "refl" in
      accepts ~options direct;
      accepts ~options (source "n m" "_ _" "refl");
      accepts ~options (source "n m" "n m" "split _ _ .snd");
      rejects direct "unsolved metavariable";
      rejects ~options (source "_ zero" "n m" "refl") "unsolved metavariable";
      rejects ~options (source "_ _" "n m" "zero") "!=");
  it "should index exposed holes without expanding a rigid partial call twice"
    (fun () ->
      let example argument =
        {|{-# OPTIONS --safe --cubical --lossy-unification #-}
module Relay where
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat using (Nat; suc; zero)
data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree
grow : Nat → Tree → Tree
grow zero x = x
grow (suc n) x = node (grow n x) (grow n x)
left : Tree → Tree → Tree
left t _ = t
relay : Tree → Tree → Tree
relay t = left t
data Box : (Tree → Tree) → Set where
  box : (t : Tree → Tree) → Box t
take : {t : Tree → Tree} → Box t → Nat
take _ = zero
example : Tree → Nat
example x = take (box (|}
        ^ argument ^ "))\n"
      in
      let source = Source.of_string (example "relay (grow 9 x)") in
      let check eval_mode =
        let run max_steps =
          Check.run ~eval_mode ~max_steps ~path:"Relay.agda" source
        in
        (match run 2262 with
        | Ok checked -> Test.assert_eq ~expected:10 (Check.declarations checked)
        | Error diagnostic -> Test.failf "%s" diagnostic.message);
        match run 2261 with
        | Error diagnostic ->
            Test.assert_eq ~expected:Check.Resource diagnostic.kind
        | Ok _ -> Test.fail "the solution must still be checked"
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ];
      rejects ~bare:true (example "left _") "unsolved metavariable";
      rejects ~bare:true (example "(λ z → z) _") "unsolved metavariable";
      rejects ~bare:true (example "relay zero") "Nat !=< Tree");
  it "should prune a neutral argument using a partially applied map's image"
    (fun () ->
      let program image point =
        {|{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
cong : ∀ {x y : Nat} (f : Nat → Nat) → x ≡ y → f x ≡ f y
cong f refl = refl
block : Nat → Nat → Nat
block zero n = n
block (suc x) n = block x n
act : Nat → (Nat → Nat) → Nat
act zero f = f zero
act (suc n) f = act n f
lift : (Nat → Nat) → Nat → Nat
lift f zero = zero
lift f (suc x) = f x
map : Nat → (Nat → Nat) → Nat → Nat
map n f x = |}
        ^ image
        ^ {|
test : (n t : Nat) (f : Nat → Nat) →
  block (act t (lift (map n f))) (|}
        ^ point ^ {|) ≡
  block (act t (lift (map n f))) (|} ^ point
        ^ {|)
test n t f = cong (λ z → block (act t (lift _)) z) refl
|}
      in
      let constant = "block (f x) (f x)" and neutral = "block n (f n)" in
      accepts ~bare:true (program constant neutral);
      rejects ~bare:true
        (program "block (f x) n" neutral)
        "unsolved metavariable";
      rejects ~bare:true (program constant "suc n") "unsolved metavariable");
  it "should use a partial constructor's result to check supplied field erasure"
    (fun () ->
      let source erasure domain expected test =
        {|{-# OPTIONS --erasure #-}
module test where
data N : Set where z : N
record Key (A : Set) : Set where
  constructor key
  field |}
        ^ erasure ^ "tag : A\n"
        ^ "data D (A : Set) : Set where\n  mk : Key N → " ^ domain ^ " → D A\n"
        ^ "postulate\n  @0 secret : N\n  F : (" ^ expected ^ " → D N) → N\n"
        ^ {|data P (@0 n : N) : Set where
  reveal : N → P n
postulate witness : (n : N) → P n
|}
        ^ test
      in
      let global = "example : P (F (mk (key secret)))\nexample = witness _\n" in
      let local =
        "example : (@0 n : N) → P (F (mk (key n)))\nexample n = witness _\n"
      in
      accepts ~bare:true (source "@0 " "A" "N" global);
      accepts ~bare:true (source "@0 " "A" "N" local);
      accepts ~bare:true (source "@0 " "N → A" "N → N" global);
      accepts ~bare:true (source "@0 " "@0 A" "@0 N" global);
      rejects ~bare:true (source "" "A" "N" global) "erasure constraint";
      rejects ~bare:true (source "" "A" "N" local) "unsolved metavariable";
      rejects ~bare:true (source "@0 " "{x : A}" "N" global) "!=<";
      rejects ~bare:true (source "@0 " "A" "Key N" global) "!=<");
  it "should inherit erasure along a nested record solution" (fun () ->
      let source index =
        {|{-# OPTIONS --erasure #-}
module test where
data N : Set where z : N
record Inner : Set where
  constructor inner
  field
    val : N
    @0 proof : N
record Key : Set where
  constructor key
  field
    @0 tag : N
    payload : Inner
postulate F : Key → N
data P (@0 n : N) : Set where p : P n
data Box : Set where
  pack : {k : Key} → P |}
        ^ index ^ " → Box\n"
      in
      let copy arg =
        "copy : Box → Box\ncopy (pack v) = (λ f → f " ^ arg ^ ") pack\n"
      in
      let indexed = source "(F k)" in
      accepts ~bare:true (indexed ^ copy "v");
      rejects ~bare:true (indexed ^ copy "z") "!=<";
      rejects ~bare:true (source "z" ^ copy "v") "unsolved metavariable";
      rejects ~bare:true
        (indexed
       ^ {|
data Src : Set where
  src : {@0 k : Key} → P (F k) → Src
copy : Src → Box
copy (src v) = (λ f → f v) pack
|}
        )
        "unsolved metavariable");
  it "should type the variables of an inverted clause" (fun () ->
      (* As [Relation.Nary.∃⟨_⟩]: [Arrows _n _as (Set _r)] is inverted
         through its [suc] clause twice and its [zero] clause once. The
         clause's pattern variables become the fields of [_as], whose types
         come from [Sets]: the last is the unit [Lift] and the levels of
         the others are those of [A] and [B]. [⨆ _n _ls = lzero] is a
         blocked call compared with zero and is inverted too. *)
      let definitions =
        {|
open import Agda.Primitive
open import Agda.Builtin.Unit renaming (⊤ to ⊤₀)
open import Agda.Builtin.Sigma

|}
        ^ {|record Lift {a} ℓ (A : Set a) : Set (a ⊔ ℓ) where
  constructor lift
  field lower : A

⊤ : {ℓ : Level} → Set ℓ
⊤ {ℓ} = Lift ℓ ⊤₀

_×_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
A × B = Σ A (λ _ → B)

Levels : ℕ → Set
Levels zero = ⊤
Levels (suc n) = Level × Levels n

⨆ : ∀ n → Levels n → Level
⨆ zero _ = lzero
⨆ (suc n) (l , ls) = l ⊔ ⨆ n ls

Sets : ∀ n (ls : Levels n) → Set (lsuc (⨆ n ls))
Sets zero _ = ⊤
Sets (suc n) (l , ls) = Set l × Sets n ls

Arrows : ∀ n {r ls} → Sets n ls → Set r → Set (r ⊔ ⨆ n ls)
Arrows zero _ b = b
Arrows (suc n) (a , as) b = a → Arrows n as b

_⇉_ : ∀ {n ls r} → Sets n ls → Set r → Set (r ⊔ (⨆ n ls))
_⇉_ = Arrows _

Satisfiable : ∀ {i l} {I : Set i} → (I → Set l) → Set (i ⊔ l)
Satisfiable {I = I} P = Σ I P

quantₙ : ∀ {r} → (∀ {i l} {I : Set i} → (I → Set l) → Set (i ⊔ l)) →
         ∀ n {ls} {as : Sets n ls} →
         Arrows n as (Set r) → Set (r ⊔ (⨆ n ls))
quantₙ Q zero     f = f
quantₙ Q (suc n)  f = Q (λ x → quantₙ Q n (f x))

∃⟨_⟩ : ∀ {n ls r} {as : Sets n ls} → as ⇉ Set r → Set (r ⊔ (⨆ n ls))
∃⟨_⟩ = quantₙ Satisfiable _

|}
      in
      accepts
        (definitions
       ^ {|postulate
  A : Set
  R : A → A → Set

T : Set
T = ∃⟨ R ⟩

module _ {a} {B : Set a} (S : B → B → Set) where
  U : Set a
  U = ∃⟨ S ⟩
|}
        );
      rejects
        (definitions
       ^ "postulate\n  A : Set\n  P : A → A\n\nT : Set\nT = ∃⟨ P ⟩\n")
        "!=<");
  it "should compare an inverted field with an outer variable's type" (fun () ->
      (* As [Data.List.Fresh]'s [∀[ R ⇒ S on f ]]: inverting [Arrows]
         solves a field of [_as] under the binder [x] with the metavariable
         of the generalized [R.A], made outside it. Its type [Set R.a]
         fixes the level field of [_ls]. *)
      let definitions =
        {|
open import Agda.Primitive
open import Agda.Builtin.Sigma

record ⊤ {ℓ : Level} : Set ℓ where
  constructor tt

_×_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
A × B = Σ A (λ _ → B)

Levels : ℕ → Set
Levels zero = ⊤
Levels (suc n) = Level × Levels n

⨆ : ∀ n → Levels n → Level
⨆ zero _ = lzero
⨆ (suc n) (l , ls) = l ⊔ ⨆ n ls

Sets : ∀ n (ls : Levels n) → Set (lsuc (⨆ n ls))
Sets zero _ = ⊤
Sets (suc n) (l , ls) = Set l × Sets n ls

Arrows : ∀ n {r ls} → Sets n ls → Set r → Set (r ⊔ ⨆ n ls)
Arrows zero _ b = b
Arrows (suc n) (a , as) b = a → Arrows n as b

postulate
  ∀[_] : ∀ {n ls r} {as : Sets n ls} → Arrows n as (Set r) →
         Set (lsuc r ⊔ ⨆ n ls)

Rel : ∀ {a} → Set a → (ℓ : Level) → Set (a ⊔ lsuc ℓ)
Rel A ℓ = A → A → Set ℓ

|}
      in
      accepts
        (definitions
       ^ {|private
  variable
    a r : Level
    A : Set a
    R : Rel A r

h : (x : A) → ∀[ R ] → Set
h x all = ⊤

module _ (x : A) (all : ∀[ R ]) where
  g : Set
  g = ⊤
|}
        );
      rejects
        (definitions
       ^ "postulate\n\
         \  N : Set\n\n\
          private\n\
         \  variable\n\
         \    A : Set\n\
         \    P : A → N\n\n\
          h : (x : A) → ∀[ P ] → Set\n\
          h x all = ⊤\n")
        "!=<");
  it "should check a definition again once a later use solves its signature"
    (fun () ->
      (* As [Reflection.AST.Term.lit-injective]: [lit] is an overloaded
         constructor, so the signature leaves the type of [x] and both sides
         open, and matching [refl] is stuck. Upstream postpones checking the
         definition. The forward declared [_≟_] keeps the mutual block open
         until its clause uses [lit-injective] at [Lit], and the definition
         is then checked. Without that block, or without such a use before
         it ends, the definition stays stuck. *)
      let prefix =
        {|
data Lit : Set where
  nat : ℕ → Lit

data Sort : Set where
  lit : ℕ → Sort

data Term : Set where
  lit : Lit → Term
  sort : Sort → Term

data Dec (A : Set) : Set where
  yes : A → Dec A
  no : (A → ℕ) → Dec A

map′ : {A B : Set} → (A → B) → (B → A) → Dec A → Dec B
map′ f g (yes a) = yes (f a)
map′ f g (no h) = no (λ b → h (g b))

cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

postulate _≟-Lit_ : (l l′ : Lit) → Dec (l ≡ l′)
|}
      and injective =
        {|
lit-injective : ∀ {x y} → lit x ≡ lit y → x ≡ y
lit-injective refl = refl
|}
      and decide =
        {|
lit l ≟ lit l′ = map′ (cong lit) lit-injective (l ≟-Lit l′)
_ ≟ _ = no (λ _ → 0)
|}
      and declaration = "\n_≟_ : (t u : Term) → Dec (t ≡ u)\n" in
      accepts (prefix ^ declaration ^ injective ^ decide);
      (* Another forward declaration keeps the block open after [_≟_]:
         the definition is checked once its signature is solved, and a
         declaration that solves nothing leaves it waiting. *)
      accepts
        (prefix ^ declaration ^ "\nother : ℕ\n" ^ injective
       ^ "\nunrelated : ℕ\nunrelated = 0\n" ^ decide ^ "\nother = 1\n");
      List.iter
        (fun source -> rejects source "cannot decide whether the constructor")
        [
          prefix ^ injective ^ declaration ^ decide;
          (* The block ends without a use that solves the signature. *)
          prefix ^ declaration ^ injective
          ^ "\nlit l ≟ lit l′ = no (λ _ → 1)\n_ ≟ _ = no (λ _ → 0)\n";
          prefix ^ injective
          ^ "\n\
             use : (l l′ : Lit) → lit l ≡ lit l′ → l ≡ l′\n\
             use l l′ p = lit-injective p\n";
        ];
      (* The clauses are checked again in the scope they are written in:
         a name that is declared, or opened, later in the block stays out
         of them, as upstream rejects both with NotInScope. *)
      let stuck =
        {|
lit-injective : ∀ {x y} → lit x ≡ lit y → x ≡ y
lit-injective refl = later
|}
      and later = "later : {A : Set} {x : A} → x ≡ x\nlater = refl\n" in
      List.iter
        (fun source -> rejects source "not in scope: later")
        [
          prefix ^ declaration ^ stuck ^ later ^ decide;
          prefix
          ^ "\n\
             module M where\n\
            \  later : {A : Set} {x : A} → x ≡ x\n\
            \  later = refl\n" ^ declaration ^ stuck ^ "\nopen M\n" ^ decide;
        ]);
  it "should infer sibling projections through two motive arguments" (fun () ->
      let source eta left right =
        {|
open import Agda.Builtin.Nat
module M (R : Nat → Nat → Set) (choose : (n m : Nat) → R n m) where
  record Pair : Set where
|}
        ^ eta
        ^ {|
    field fst snd : Nat
  open Pair
  apply : {P : Nat → Nat → Set} → ((x y : Nat) → P x y) → (x y : Nat) → P x y
  apply f x y = f x y
  infer : (x y : Pair) → R (|}
        ^ left ^ ") (" ^ right
        ^ {|)
  infer x y = apply (λ _ _ → choose _ _) (snd x) (snd y)
|}
      in
      accepts (source "" "fst x" "fst y");
      accepts (source "" "fst y" "fst x");
      rejects (source "" "snd x" "fst y") "unsolved metavariable";
      rejects
        (source "    no-eta-equality" "fst x" "fst y")
        "unsolved metavariable");
  it "should prune only unused nested fields from a binary motive" (fun () ->
      let source eta left right =
        {|
open import Agda.Builtin.Nat
record Pair (A B : Set) : Set where
|}
        ^ eta
        ^ {|
  field fst : A
        snd : B
open Pair
module M (R : Nat → Nat → Set) (choose : (n m : Nat) → R n m) where
  apply : {P : Nat → Nat → Set} → ((x y : Nat) → P x y) → (x y : Nat) → P x y
  apply f x y = f x y
  D = Pair Nat (Pair Nat Nat)
  infer : (x y : D) → R (|}
        ^ left ^ " + fst y) (suc (" ^ right
        ^ {| (snd y)))
  infer x y = apply (λ _ _ → choose _ _) (snd (snd x)) (snd (snd y))
|}
      in
      accepts (source "" "fst x" "fst");
      rejects (source "" "snd (snd x)" "fst") "unsolved metavariable";
      rejects (source "" "fst x" "snd") "unsolved metavariable";
      rejects (source "  no-eta-equality" "fst x" "fst") "unsolved metavariable");
  it "should check nested field use on both sides of a function type" (fun () ->
      let source index =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
Pair = Σ Set (λ _ → Σ Set (λ _ → Set))
module M (R : Set → Set) (choose : (A : Set) → R A) where
  apply : {P : Set → Set} → ((x : Set) → P x) → (x : Set) → P x
  apply f x = f x
  infer : (x : Pair) → R (|}
        ^ index ^ {|)
  infer x = apply (λ _ → choose _) (snd (snd x))
|}
      in
      accepts (source "fst x → Nat");
      accepts (source "Nat → fst (snd x)");
      rejects (source "snd (snd x) → Nat") "unsolved metavariable";
      rejects (source "Nat → snd (snd x)") "unsolved metavariable");
  it "should expand a projected record metavariable" (fun () ->
      (* After [Product 1], the last clause sees [n] as a successor, so
         [Sets n _ls] unfolds to the projections [_ls .fst] and
         [_ls .snd]. Comparing them expands [_ls] into a pair, and the
         level [⨆ n (_ls .snd)] waits until the pair is solved. *)
      accepts
        ({|
open import Agda.Primitive
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit renaming (⊤ to ⊤₀)
record ⊤ {ℓ} : Set ℓ where
  constructor tt
_×_ : ∀ {a b} → Set a → Set b → Set (a ⊔ b)
A × B = Σ A (λ _ → B)
Levels : ℕ → Set
Levels zero = ⊤₀
Levels (suc n) = Level × Levels n
⨆ : ∀ n → Levels n → Level
⨆ zero _ = lzero
⨆ (suc n) (l , ls) = l ⊔ ⨆ n ls
Sets : ∀ n (ls : Levels n) → Set (lsuc (⨆ n ls))
Sets zero _ = ⊤
Sets (suc n) (l , ls) = Set l × Sets n ls
|}
       ^ {|
Product : ∀ n {ls} → Sets n ls → Set (⨆ n ls)
Product 0 _ = ⊤
Product 1 (a , _) = a
Product (suc n) (a , as) = a × Product n as
|}
        ));
  it "should expand a projected function into a record by its fields" (fun () ->
      (* The equivalence of [?D] is a function into a record. Comparing the
         products projects it under binders, and its fields solve once it
         is the record of field functions. *)
      let category =
        {|
record IsE {A : Set} (R : A → A → Set) : Set where
  field
    refl′ : ∀ {x} → R x x

record Pair (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

record Cat : Set₁ where
  field
    Obj : Set
    Hom : Obj → Obj → Set
    Eq : ∀ {a b} → Hom a b → Hom a b → Set
    equiv : ∀ {a b} → IsE (Eq {a} {b})

Prod : Cat → Cat → Cat
Prod C D = record
  { Obj = Pair (Cat.Obj C) (Cat.Obj D)
  ; Hom = λ a b → Pair (Cat.Hom C (Pair.fst a) (Pair.fst b))
                       (Cat.Hom D (Pair.snd a) (Pair.snd b))
  ; Eq = λ f g → Pair (Cat.Eq C (Pair.fst f) (Pair.fst g))
                      (Cat.Eq D (Pair.snd f) (Pair.snd g))
  ; equiv = record
    { refl′ = IsE.refl′ (Cat.equiv C) , IsE.refl′ (Cat.equiv D) }
  }

record Fun (C D : Cat) : Set where
  field
    F₀ : Cat.Obj C → Cat.Obj D

pair : ∀ {C D₁ D₂} → Fun C D₁ → Fun C D₂ → Fun C (Prod D₁ D₂)
pair F G = record { F₀ = λ x → Fun.F₀ F x , Fun.F₀ G x }

idF : ∀ {C} → Fun C C
idF = record { F₀ = λ x → x }

const : ∀ {C D} → Cat.Obj D → Fun C D
const d = record { F₀ = λ _ → d }
|}
      in
      accepts
        (category
       ^ {|
constˡ : ∀ {C D} → Cat.Obj C → Fun D (Prod C D)
constˡ c = pair (const c) idF
|}
        );
      (* Nothing determines the first category here. *)
      rejects
        (category
       ^ {|
loose : ∀ {D} → Fun D (Prod _ D)
loose = pair (const _) idF
|})
        "unsolved");
  it "should apply a variable whose type waits on a non-pattern metavariable"
    (fun () ->
      (* Pinned Agda 2.8.0 accepts [fresh] and rejects the others. The type
         of [k] is a metavariable over [v] and [k]'s first argument, so
         [k (suc n)] has a type that cannot be solved until [Ran] fixes it. *)
      let code =
        {|
data Code : Set where
  out : ℕ → Code
record Ran (k : ℕ → ℕ → Code) (v : ℕ) : Set where
  field
    runs : k v v ≡ out v
|}
      in
      accepts
        (code
       ^ "fresh : ∀ v k n → k (suc n) n ≡ out n → Ran k v → Ran k v\n\
          fresh v k n eq r = r\n");
      (* Solved later to a type that is no function type, it is an error. *)
      rejects
        (code
       ^ "record Run (k : ℕ → Code) (v : ℕ) : Set where\n\
         \  field\n\
         \    runs : k v ≡ out v\n\
          wrong : ∀ v k n → k (suc n) n ≡ out n → Run k v → Run k v\n\
          wrong v k n eq r = r\n")
        "Code !=< Nat → Code";
      (* Never solved, it stays unsolved. *)
      rejects
        (code
       ^ "loose : ∀ v k n → k (suc n) n ≡ out (v + n) → ℕ\nloose v k n eq = n\n"
        )
        "unsolved";
      rejects "bad : (k : ℕ) → ℕ\nbad k = k 1\n"
        "Nat is not a function type, but it is applied");
  it "should wait for something else to give an applied variable its type"
    (fun () ->
      (* Pinned Agda 2.8.0 postpones [p n] until the type of [p] is known:
         it rejects a module where nothing else determines that type, with
         UnsolvedConstraints, and checks the waiting application once it
         is. A lambda refines its type to a function type at once. *)
      let code = "data P : Set where\n  a b : P\n" in
      List.iter
        (fun body -> rejects (code ^ body) "unsolved")
        [
          "f : ∀ (n : ℕ) p → p n ≡ a → ℕ\nf n p e = n\n";
          "f : ∀ p (n : ℕ) → p n ≡ a → ℕ\nf p n e = n\n";
          "f : ∀ (q : ℕ → P) p n → (∀ m → q m ≡ p m) → q n ≡ p n\n\
           f q p n r = r n\n";
        ];
      accepts
        (code
       ^ "f : ∀ p (n : ℕ) → p n ≡ a → (q : ℕ → P) → p ≡ q → ℕ\n\
          f p n e q r = n\n\
          g : ∀ (q : ℕ → P) p (n : ℕ) → p ≡ q → p n ≡ a → ℕ\n\
          g q p n r e = n\n\
          h : ∀ p → p ≡ (λ n → n) → p 0 ≡ 0 → ℕ\n\
          h p e e′ = 0\n");
      rejects
        (code
       ^ "f : ∀ p (n : ℕ) → p n ≡ a → (q : P) → p ≡ q → ℕ\nf p n e q r = n\n")
        "P !=< Nat → P";
      rejects
        (code
       ^ "f : ∀ p (n : ℕ) → p n ≡ a → (q : P → P) → p ≡ q → ℕ\n\
          f p n e q r = n\n")
        "P → P !=< Nat → P";
      (* The implicit argument of [_∘′_] is created where [k] and [m] are
         bound. Agda's occurs check prunes them from it when the type of
         [k] is solved with a function type over it. Pinned Agda 2.8.0
         accepts [f] and leaves that argument unsolved in [g]. *)
      let fold =
        {|
fold : {A : Set} → A → (A → A) → ℕ → A
fold z s zero = z
fold z s (suc n) = s (fold z s n)
_∘′_ : {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘′ g) x = f (g x)
|}
      in
      accepts
        (fold
       ^ "f : ∀ (z : ℕ) (s : ℕ → ℕ) {k} m → fold k (s ∘′_) m z ≡ z → ℕ\n\
          f z s m e = m\n");
      rejects
        (fold
       ^ "g : ∀ (z : ℕ) (s : ℕ → ℕ) {k} m → fold k (_∘′_ {B = ℕ} s) m ≡ k → ℕ\n\
          g z s m e = m\n")
        "unsolved")
