let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should preserve the goal and dependent proof of an operator macro"
    (fun () ->
      let source endpoint result rhs expected =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection using (Term; TC; bindTC; inferType; unify; arg; def; var; con; lit; nat; typeError; strErr)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)

Family : Nat → Set
Family _ = Nat

inspect : Term → Term → Term → TC ⊤
inspect (def (quote _≡_)
          (_ ∷ _ ∷ arg _ (var 2 []) ∷ arg _ (con (quote suc) (arg _ (var 1 []) ∷ [])) ∷ []))
        (def (quote Family) (arg _ (var 2 []) ∷ [])) hole =
  unify hole (lit (nat 7))
inspect _ _ _ = typeError (strErr "unexpected shape" ∷ [])
macro
  _≈:_ : Term → Term → Term → TC ⊤
  (t ≈: _) h = bindTC (inferType h) λ goal → bindTC (inferType t) λ ty → inspect ty goal h

keep : Nat → Nat
keep x = x

f : ∀ {m n : Nat} → m ≡ suc %s → Family %s
f eq = %s

test : f {1} {0} refl ≡ %d
test = refl
|}
          endpoint result rhs expected
      in
      let direct endpoint result = source endpoint result "eq ≈: zero" 7 in
      accepts ~bare:true (direct "n" "m");
      rejects ~bare:true (direct "n" "n") "unexpected shape";
      rejects ~bare:true (direct "m" "m") "unexpected shape";
      rejects ~bare:true
        (source "n" "m" "keep (eq ≈: zero)" 7)
        "withheld reflection";
      rejects ~bare:true (source "n" "m" "eq ≈: zero" 8) "!=<");
  it "should retain the unreduced endpoints of a named equality" (fun () ->
      let source endpoints =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection using (Term; TC; bindTC; inferType; unify; arg; def; var; con; lit; nat; typeError; strErr)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)

lhs rhs : Nat
lhs = 1
rhs = suc zero
equal : %s
equal = refl

inspect : Term → Term → TC ⊤
inspect (def (quote _≡_)
          (_ ∷ _ ∷ arg _ (def (quote lhs) []) ∷ arg _ (def (quote rhs) []) ∷ [])) hole =
  unify hole (lit (nat 7))
inspect _ _ = typeError (strErr "unexpected shape" ∷ [])
macro
  read : Term → Term → TC ⊤
  read t h = bindTC (inferType t) λ ty → inspect ty h

test : Nat
test = read equal
law : test ≡ 7
law = refl
|}
          endpoints
      in
      accepts ~bare:true (source "lhs ≡ rhs");
      rejects ~bare:true (source "rhs ≡ lhs") "unexpected shape");
  it "should preserve a checked definition until normalisation is requested"
    (fun () ->
      let source expected normal pattern answer =
        Printf.sprintf
          {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit
open import Agda.Builtin.Bool
open import Agda.Builtin.List
open import Agda.Builtin.Equality
record Bundle : Set where
  constructor pack
  field element : Nat
sample : Bundle
sample = pack 7
macro
  inspect : Term → TC ⊤
  inspect h = bindTC (%s (checkType (def (quote sample) []) (quoteTerm %s))) λ where
    %s → unify h (lit (nat 7))
    _ → typeError []
answer : Nat
answer = inspect
law : answer ≡ %d
law = refl
|}
          normal expected pattern answer
      in
      let direct expected = source expected "" "(def (quote sample) [])" in
      accepts ~bare:true (direct "Bundle" 7);
      accepts ~bare:true
        (source "Bundle" "withNormalisation true"
           "(con (quote pack) (arg _ (lit (nat 7)) ∷ []))" 7);
      rejects ~bare:true (direct "Nat" 7) "Bundle !=< Nat";
      rejects ~bare:true (direct "Bundle" 8) "!=<")
