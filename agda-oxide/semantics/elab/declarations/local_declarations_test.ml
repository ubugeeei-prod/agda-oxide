let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a local copattern domain from a later record" (fun () ->
      let program first body extra =
        Printf.sprintf
          {|
record Op (A : Set) : Set where
  field apply : A → A

record Bundle (A : Set) : Set where
  field op : Op A

bundle : Bundle ℕ
bundle = later
  where
  early : Op _
  %s
  Op.apply early (suc n) = %s
  %s
  later : Bundle _
  Bundle.op later = early
|}
          first body extra
      in
      let zero = "Op.apply early zero = zero" in
      accepts
        (program zero "n" ""
       ^ "ok : Op.apply (Bundle.op bundle) 3 ≡ 2\nok = refl\n");
      rejects (program "" "n" "") "incomplete pattern matching";
      rejects (program zero "ℕ" "") "Set !=<";
      rejects
        (program zero "hidden n" "hidden : ℕ → ℕ\n  hidden n = n")
        "not in scope: hidden");
  it "should let the enclosing use determine a local copattern record"
    (fun () ->
      let program name type_ rhs where_ body =
        Printf.sprintf
          {|open import Agda.Builtin.Sigma using (Σ; _,_)

record Rel {A : Set} : Set₁ where
  no-eta-equality
  field rel : A → A → Set
  go : A → A → Set
  go = rel

Pair : Set
Pair = Σ ℕ (λ _ → ℕ)

%s : %s
%s = %s %s
  r : Rel
  r .Rel.rel (a , b) (c , d) = %s
|}
          name type_ name rhs where_ body
      in
      let relation = "a + d ≡ c + b" and pairs = "Pair → Pair → Set" in
      let computes name =
        Printf.sprintf "\nok : %s (1 , 2) (3 , 0) ≡ (1 ≡ 5)\nok = refl\n" name
      in
      accepts
        (program "plain" pairs "Rel.go r" "where" relation ^ computes "plain");
      accepts
        (program "named" pairs "Rel.go r" "module M where" relation
        ^ computes "named");
      accepts
        (program "later" pairs "Rel.go r" "module M where" relation
        ^ "  unused : ℕ\n  unused = zero\n" ^ computes "later");
      rejects
        (program "stuck" "Set₁" "Set" "where" relation)
        "cannot match on a value of type";
      rejects
        (program "stuck" "Set₁" "Set" "module M where" relation)
        "cannot match on a value of type";
      rejects (program "wrong" pairs "Rel.go r" "module M where" "a") "!=< Set");
  it "should infer projected path domains from a later local use" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source ?(second = "J (λ { one q → refl ≡ q }) refl p i") boundary =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data One : Set where
  one : One
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} i = x
J : {A : Set} {x : A} (P : (y : A) → x ≡ y → Set) → P x refl → {y : A} (p : x ≡ y) → P y p
J P d p = primTransp (λ i → P (p i) (λ j → p (primIMin i j))) i0 d
data Other : Set where
  one : Other
pt : One
pt = one
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
Box : {A : Set} → A → Set
Box x = Σ ⊤ (λ _ → x ≡ x)
law : (p : Box pt) → |}
        ^ boundary ^ "\nlaw = use where\n  f : (p : Box one) → " ^ boundary
        ^ {|
  f (tt , p) i .fst = tt
|}
        ^ (if second = "" then "" else "  f (tt , p) i .snd = " ^ second ^ "\n")
        ^ "  use : (p : Box pt) → " ^ boundary ^ "\n  use = f\n"
      in
      accepts ~bare:true ~options (source "(tt , refl) ≡ p");
      rejects ~bare:true ~options
        (source ~second:"" "(tt , refl) ≡ p")
        "no clause defines the field snd";
      rejects ~bare:true ~options
        (source ~second:"use (tt , p) i .snd" "(tt , refl) ≡ p")
        "not in scope: use";
      rejects ~bare:true ~options
        (source "p ≡ (tt , refl)")
        "at the endpoint i0");
  it "should infer a local function from the enclosing application" (fun () ->
      let local use clauses =
        {|
apply : {A : Set} → (A → A) → A → A
apply f x = f x

test : ℕ
test = |}
        ^ use ^ {|
  where
  d : _
  |} ^ clauses ^ "\n"
      in
      let used = local "apply d 0" in
      accepts
        (used "d zero = suc zero\n  d (suc a) = a"
        ^ "ok : test ≡ 1\nok = refl\n");
      rejects (used "d a = ℕ") "Set !=< Nat";
      rejects (used "d a b = a") "too many arguments";
      rejects (used "d a = _") "unsolved metavariable";
      rejects (local "0" "d a = a") "too many arguments";
      rejects (used "d a = d a") "termination checking failed";
      rejects
        (used "d a = later a\n  later : ℕ → ℕ\n  later x = x")
        "not in scope: later");
  it "should check both endpoints of a local path inferred from its use"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let path body =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
use : zero ≡ zero → Nat
use _ = zero
test : zero ≡ suc zero → Nat
test p = use path
  where
  path : _
  path i = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true ~options (path "zero");
      rejects ~bare:true ~options (path "suc zero") "at the endpoint i0";
      rejects ~bare:true ~options (path "p i") "at the endpoint i1")
