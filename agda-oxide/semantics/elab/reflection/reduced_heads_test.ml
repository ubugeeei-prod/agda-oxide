let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "reduced heads" @@ fun it ->
  it "should reduce a solved macro hole to its nullary constructor" (fun () ->
      let source constructor =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module test where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using
  (Term; TC; con; unify; reduce; bindTC; returnTC; typeError; strErr)

inspect : Term → TC ⊤
inspect (con (quote true) []) = returnTC tt
inspect _ = typeError (strErr "wrong constructor" ∷ [])

macro
  solve : Term → TC ⊤
  solve h = bindTC (unify h (con (quote %s) [])) λ _ →
            bindTC (reduce h) inspect

result : Bool
result = solve

sound : result ≡ true
sound = refl
|}
          constructor
      in
      accepts ~bare:true (source "true");
      rejects ~bare:true (source "false") "wrong constructor");
  it "should infer and reduce a parameterized projection on a named receiver"
    (fun () ->
      let source receiver expected =
        Metaprograms_sources_test.generating
        ^ Printf.sprintf
            {|
record Pair (A : Set) : Set where
  constructor pair
  field first : A
sample : Pair ℕ
sample = pair 9
applyP : Pair ℕ → Pair ℕ
applyP p = p
argT : Term
argT = def (quote sample) []
readT : Term
readT = def (quote Pair.first) (vArg %s ∷ [])
setup : Name → TC ⊤
setup n = bindTC (inferType readT) λ where
  (def _ []) → bindTC (reduce readT) λ where
    (lit (nat 9)) → bindTC (declareDef (vArg n) natT) λ _ →
      defineFun n (clause [] [] (lit (nat 9)) ∷ [])
    _ → typeError []
  _ → typeError []
unquoteDecl answer = setup answer
ok : answer ≡ %d
ok = refl
|}
            receiver expected
      in
      accepts (source "argT" 9);
      accepts (source "(def (quote applyP) (vArg argT ∷ []))" 9);
      rejects (source "argT" 8) "!=<");
  it "should expose a module argument only after reducing an equality"
    (fun () ->
      let source argument inspect =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module AppliedMark where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (_∷_; [])
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; def; con; arg; bindTC; inferType; reduce; unify; typeError; strErr)

module M (p : Nat) where
  mark : Nat → Nat
  mark x = x
  {-# NOINLINE mark #-}

  inspect : Term → Term → TC ⊤
  inspect (def (quote _≡_)
            (_ ∷ _ ∷ arg _ (def (quote mark)
              (arg _ (lit (nat 1)) ∷ arg _ (lit (nat 3)) ∷ [])) ∷ _ ∷ [])) h =
    unify h (con (quote refl) [])
  inspect _ _ = typeError (strErr "missing mark" ∷ [])

  macro
    solve : Term → TC ⊤
    solve h = bindTC (inferType h) λ t → %s

module P = M 0
module Q = M %s
test : Q.mark 3 ≡ 3
test = P.solve
|}
          inspect argument
      in
      let reduce = "bindTC (reduce t) λ d → inspect d h" in
      accepts ~bare:true (source "1" reduce);
      rejects ~bare:true (source "2" reduce) "missing mark";
      rejects ~bare:true (source "1" "inspect t h") "missing mark")
