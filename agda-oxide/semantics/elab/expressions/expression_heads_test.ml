let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should insert trailing hidden arguments once a local head has a type"
    (fun () ->
      let prefix =
        {|
open import Agda.Builtin.Equality using (_≡_; refl)
S : Set → Set
S A = {x y : A} → (p q : x ≡ y) → p ≡ q
postulate
  C : Set
  c : C
  take : S C → C
  run : {X : Set} → (X → C) → (X → C) → C
|}
      in
      accepts
        (prefix
       ^ {|
test : C
test = run (λ f → take (f {_})) (λ (s : S C) → take s)
same : test ≡ run (λ (f : S C) → take f) (λ (s : S C) → take s)
same = refl
|}
        );
      rejects
        (prefix
       ^ {|
test : C
test = run (λ f → take (f {_})) (λ (s : C → C) → s c)

|})
        "unexpected hidden argument");
  it "should retain overloaded constructor heads inside parentheses" (fun () ->
      let source result head value =
        {|module tpbase where
data N : Set where z : N
data Pair : Set where _,_ : N → N → Pair
data Other : Set where _,_ : N → Pair → Other
data Id (A : Set) : Set where wrap : A → Id A
postulate map : ∀ {A B} → (A → B) → Id A → Id B
f : (x : N) → Id |}
        ^ result ^ "\nf x = map (" ^ head ^ " x) (wrap " ^ value ^ ")\n"
      in
      accepts ~bare:true (source "Pair" "(_,_)" "z");
      accepts ~bare:true (source "Pair" "((_,_))" "z");
      accepts ~bare:true (source "Other" "(_,_)" "(z , z)");
      rejects ~bare:true (source "Pair" "(_,_)" "(z , z)") "no constructor";
      rejects ~bare:true (source "N" "(_,_)" "z") "no constructor";
      rejects ~bare:true (source "Pair" "(_,_)" "_") "unsolved metavariable")
