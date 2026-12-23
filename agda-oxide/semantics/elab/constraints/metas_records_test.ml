let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer the unique function into an eta record" (fun () ->
      let declarations =
        {|
record Unit : Set where
  constructor unit
record Lift (A : Set) : Set where
  constructor lift
  field lower : A
|}
      in
      accepts
        (declarations
       ^ {|
value : (n : ℕ) → Lift Unit
value = _
law : Lift.lower (value 0) ≡ unit
law = refl
|}
        );
      rejects
        (declarations ^ "value : (n : ℕ) → Lift ℕ\nvalue = _\n")
        "unsolved metavariable";
      rejects
        (declarations ^ "value : (n : ℕ) → Lift Unit\nvalue = {! !}\n")
        "unsolved goal");
  it "should ensure that a metavariable of a record type is its constructor"
    (fun () ->
      let unit =
        {|
open import Agda.Builtin.Unit using (⊤; tt)
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
|}
      in
      (* A record without fields has one value, so nothing is left to infer. *)
      accepts
        (unit
       ^ {|
f : ⊤ → ℕ
f _ = 1
a : ℕ
a = f _
b : ⊤ × ⊤
b = _
c : ℕ × ⊤
c = 3 , _
g : {x : ⊤} → ℕ → ℕ
g n = n
d : g 2 ≡ 2
d = refl
e : ⊤ × (⊤ × ⊤) → ℕ
e _ = 0
h : e _ ≡ 0
h = refl
|}
        );
      (* A field that is not such a record is still unknown. *)
      rejects (unit ^ "c : ℕ × ⊤\nc = _\n") "unsolved metavariable";
      (* Without eta-equality a value is not determined by its fields. *)
      rejects
        {|
record Unit : Set where
  no-eta-equality
  constructor unit
f : Unit → ℕ
f _ = 1
a : ℕ
a = f _
|}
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
        "unsolved")
