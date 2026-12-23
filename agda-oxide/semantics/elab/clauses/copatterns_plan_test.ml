let accepts, rejects = Source_cases.(accepts, rejects)
let pair = Copatterns_sources_test.pair

let register it =
  let sigma =
    {|
record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    π₁ : A
    π₂ : B π₁
open Σ
T : Bool → Set
T true = ℕ
T false = Bool
|}
  in
  it "should distinguish supplied, inferred and missing record fields"
    (fun () ->
      let source clauses =
        {|
record Evidence : Set where
  field
    value : ℕ
    {{flag}} : Bool
open Evidence
instance
  fallback : Bool
  fallback = false

given : Evidence
|}
        ^ clauses
      in
      accepts
        (source
           "given .value = 1\n\
            given .flag = true\n\
            explicit : flag given ≡ true\n\
            explicit = refl\n");
      accepts
        (source
           "given .value = 1\ninferred : flag given ≡ false\ninferred = refl\n");
      rejects (source "given .flag = true\n") "no clause defines the field";
      rejects (source "given .value = 1\ngiven .flag = 0\n") "!=<");
  it "should ensure that a function is defined by the fields of its result"
    (fun () ->
      (* Written before the function or after it, the projection is the same. *)
      accepts
        (pair
       ^ {|
before : ℕ → ℕ × Bool
fst (before n) = suc n
snd (before n) = true
after : ℕ → ℕ × Bool
after n .fst = suc n
after n .snd = true
a : fst (before 2) ≡ 3
a = refl
b : after 2 .snd ≡ true
b = refl
c : ∀ n → before n ≡ (suc n , true)
c n = refl
d : ∀ n → before n ≡ after n
d n = refl
constant : ℕ × Bool
fst constant = 0
snd constant = false
e : constant ≡ (0 , false)
e = refl
|}
        ));
  it "should ensure that a later field sees the fields given before it"
    (fun () ->
      accepts
        (sigma ^ "dep : Bool → Σ Bool T\nπ₁ (dep b) = true\nπ₂ (dep b) = 5\n");
      (* A field is known to the clauses that follow all of its own. *)
      rejects
        (sigma ^ "dep : Bool → Σ Bool T\nπ₂ (dep b) = 5\nπ₁ (dep b) = true\n")
        "unsolved constraint";
      rejects
        (sigma
       ^ {|
dep : Bool → Σ Bool T
π₁ (dep true) = true
π₂ (dep false) = 5
π₁ (dep false) = true
π₂ (dep true) = 5
|}
        )
        "unsolved constraint");
  it "should ensure that every field must be defined and belong to the result"
    (fun () ->
      rejects
        (pair ^ "p : ℕ → ℕ × Bool\nfst (p n) = suc n\n")
        "incomplete pattern matching: no clause defines the field snd of p";
      rejects
        (pair ^ "p : ℕ → ℕ\nfst (p n) = suc n\n")
        "p cannot be defined by projections: its result type Nat is not a \
         record type";
      rejects
        (pair ^ sigma ^ "p : ℕ → ℕ × Bool\nπ₁ (p n) = true\nsnd (p n) = true\n")
        "π₁ is not a field of the record type Nat × Bool";
      rejects (pair ^ "fst (p n) = 1\n") "missing type signature for p")
