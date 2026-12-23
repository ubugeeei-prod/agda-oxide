let accepts, rejects = Source_cases.(accepts, rejects)
let pair = Copatterns_sources_test.pair

let register it =
  it "should check every outer branch before accepting a path field" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source bad =
        let body n = if n = bad then "zero" else "x" in
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Cubical.Path using (_≡_)
record R : Set where
  field run : Nat → Nat
open R using (run)
id : R
run id x = x
test : (n m : Nat) → id ≡ id
run (test zero zero i) x = %s
run (test zero (suc m) i) x = %s
run (test (suc n) zero i) x = %s
run (test (suc zero) (suc m) i) x = %s
run (test (suc (suc n)) (suc m) i) x = %s
|}
          (body 1) (body 2) (body 3) (body 4) (body 5)
      in
      accepts ~options ~bare:true (source 0);
      for branch = 1 to 5 do
        rejects ~options ~bare:true (source branch) "at the endpoint i0"
      done);
  it "should check both endpoints of a path defined by projections" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let path last =
        pair
        ^ {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
postulate rise : zero ≡p 1
line : (p : zero ≡p zero) → (zero , zero) ≡p (zero , zero)
line p i .fst = p i
line p i .snd = |}
        ^ last ^ "\n"
      in
      accepts ~options (path "zero");
      rejects ~options (path "suc zero") "at the endpoint i0";
      rejects ~options (path "rise i") "at the endpoint i1";
      rejects ~options (path "primIMax i i0") "!=<");
  it "should check projections after applying a path between functions"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let program body =
        pair
        ^ {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
postulate rise : zero ≡p 1
f g : ℕ → ℕ × ℕ
f x = x , zero
g x = x , 1
line : f ≡p g
line i x .fst = x
line i x .snd = |}
        ^ body ^ "\n"
      in
      accepts ~options (program "rise i");
      rejects ~options (program "zero") "at the endpoint i1";
      rejects ~options (program "1") "at the endpoint i0";
      rejects ~options (program "x") "at the endpoint i0");
  it "should settle implicit carriers after the dependent path fields"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let line carrier element =
        {|
record Point : Set₁ where
  constructor point
  field
    Carrier : Set
    elem : Carrier
open Point
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
choose : {X : Set} → Set
choose {X} = |}
        ^ carrier
        ^ {|
p : point Bool true ≡p point Bool true
p i .Carrier = choose
p i .elem = |}
        ^ element ^ "\n"
      in
      accepts ~options (line "X" "true");
      rejects ~options (line "X" "false") "at the endpoint i0";
      rejects ~options (line "Bool" "true") "unsolved metavariable");
  it "should check all four edges of a projected square" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let square body =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
record R : Set where
  constructor box
  field value : ℕ
open R
base : box zero ≡p box zero
base i = box zero
square : (p : zero ≡p zero) → base ≡p base
square p i j .value = |}
        ^ body ^ "\n"
      in
      accepts ~options (square "zero");
      rejects ~options (square "p i") "at the endpoint i0";
      rejects ~options (square "p j") "at the endpoint i0";
      rejects ~options (square "p (primIMin i j)") "at the endpoint i1");
  it "should select a sibling after a path projection and an argument"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let program first second =
        pair
        ^ {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
point : (ℕ → ℕ × ℕ) × ℕ
point = (λ n → n , n) , zero
line : point ≡p point
line i .fst n .fst = |}
        ^ first ^ "\nline i .fst n .snd = " ^ second ^ "\nline i .snd = zero\n"
      in
      let sibling = "line i .fst n .fst" in
      accepts ~options
        (program "n" sibling
       ^ "ok : (i : I) → line i .fst 2 .snd ≡p 2\nok i j = 2\n");
      rejects ~options (program "suc n" sibling) "at the endpoint i0";
      rejects ~options
        (program "n" "line i .fst n .snd")
        "termination checking failed");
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
  it "should refute a missing field only at impossible indices" (fun () ->
      let options extra =
        "{-# OPTIONS --safe --erasure --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch " ^ extra ^ " #-}\n"
      in
      let source domain =
        {|open import Agda.Builtin.Nat using (Nat; zero; suc)
private variable @0 n : Nat
data Fin : @0 Nat → Set where
  fz : Fin (suc n)
  fs : Fin n → Fin (suc n)
record R : Set where
  field
    value : Nat
    missing : |}
        ^ domain ^ " → Nat\nr : R\nr .R.value = zero\n"
      in
      let check = options ""
      and missing = "no clause defines the field missing" in
      accepts ~bare:true ~options:check (source "Fin zero");
      rejects ~bare:true ~options:check (source "Fin (suc zero)") missing;
      rejects ~bare:true ~options:check (source "(k : Nat) → Fin k") missing;
      rejects ~bare:true
        ~options:(options "--no-infer-absurd-clauses")
        (source "Fin zero") missing);
  it "should ensure that a missing field is covered by an empty argument"
    (fun () ->
      (* Every value of [Lift ⊥] holds a [⊥], so [f] and [g] need no
         clause; with a type that has values they do. *)
      let record_ =
        {|
record Lift (A : Set) : Set where
  field lower : A
record R : Set₁ where
  field
    A : Set
    f : A → ℕ
    g : ∀ {a : A} → f a ≡ f a
open R
|}
      in
      accepts (record_ ^ "r : R\nr .A = Lift ⊥\n");
      rejects ~options:"{-# OPTIONS --no-infer-absurd-clauses #-}\n"
        (record_ ^ "r : R\nr .A = Lift ⊥\n")
        "no clause defines the field f of r";
      (* The empty part can be a later field, and a later argument. *)
      accepts
        {|
record Pair (A B : Set) : Set where
  field
    fst : A
    snd : B
record S : Set₁ where
  field
    A : Set
    h : (ℕ → ℕ) → A → ℕ
open S
s : S
s .A = Pair ℕ ⊥
|};
      rejects
        (record_ ^ "r : R\nr .A = ℕ\n")
        "incomplete pattern matching: no clause defines the field f of r");
  it "should ensure that a qualified projection copy names its projection"
    (fun () ->
      (* [R.x] after [open M ℕ] is a copy that still projects. *)
      accepts
        {|
module M (A : Set) where
  record R : Set where
    field x : A
open M ℕ
r : R
r .R.x = 3
t : R.x r ≡ 3
t = refl
|});
  it "should ensure that fields match, recurse, and use with" (fun () ->
      accepts
        (pair
       ^ {|
count : ℕ → ℕ × Bool
fst (count zero) = 0
fst (count (suc n)) = fst (count n)
snd (count zero) = true
snd (count (suc n)) = false
a : count 3 ≡ (0 , false)
a = refl
choose : ℕ → ℕ × Bool
fst (choose n) with n
... | zero = 1
... | suc m = m
snd (choose n) = true
b : fst (choose 0) ≡ 1
b = refl
c : fst (choose 5) ≡ 4
c = refl
|}
        );
      (* The clauses of the fields may alternate. *)
      accepts
        (pair
       ^ {|
flip : Bool → ℕ × Bool
fst (flip true) = 1
snd (flip true) = false
fst (flip false) = 0
snd (flip false) = true
a : flip false ≡ (0 , true)
a = refl
|}
        ))
