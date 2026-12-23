let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "monadic quotation" @@ fun it ->
  it "should reflect the inferred levels of a partial application" (fun () ->
      accepts ~bare:true
        {|
module Test where
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Reflection using (Term)
open import Agda.Primitive using (Level; lzero)
open import Agda.Builtin.Equality
private
  variable
    a b : Level
    A : Set a
    B : Set b
map : (A → B) → List A → List B
map f [] = []
map f (x ∷ xs) = f x ∷ map f xs
t : Term
t = quoteTerm (map suc)
same : t ≡ quoteTerm (map {lzero} {Nat} {lzero} {Nat} suc)
same = refl
|});
  let inspect computation shape =
    Printf.sprintf
      {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Unit
inspect : Term → Term → TC ⊤
inspect (%s) h = unify h (lit (nat 7))
inspect _ _ = typeError (strErr "wrong index" ∷ [])
f : ℕ → ℕ → ℕ
f a b = unquote λ h → bindTC (%s) λ t → inspect t h
ok : f 2 5 ≡ 7
ok = refl
|}
      shape computation
  in
  it "should discard unused tactic captures before rebasing a local let"
    (fun () ->
      let operand = "quoteTC (let x = a in x)" in
      accepts (inspect operand "var 1 []");
      rejects (inspect operand "var 0 []") "wrong index";
      accepts
        (inspect "quoteTC (let x = suc b in x)"
           "con (quote suc) (arg _ (var 0 []) ∷ [])"));
  it "should keep the quoteTC hole out of the reflected context" (fun () ->
      accepts (inspect "quoteTC b" "var 0 []");
      accepts
        (inspect "quoteTC (λ (x : ℕ) → x)" "lam visible (abs _ (var 0 []))");
      rejects (inspect "quoteTC b" "var 1 []") "wrong index");
  let addition left right =
    Printf.sprintf
      "lam visible (abs _ (lam visible (abs _ (def (quote _+_) (arg _ (var %d \
       []) ∷ arg _ (var %d []) ∷ [])))))"
      left right
  in
  it "should shift only the free variables under quoted lambdas" (fun () ->
      (* The reflected context is y, x, b, a in de Bruijn order. *)
      let check body local outer =
        inspect ("quoteTC (λ (x y : ℕ) → " ^ body ^ ")") (addition local outer)
      in
      accepts (check "x + a" 1 3);
      accepts (check "y + b" 0 2);
      rejects (check "x + a" 0 3) "wrong index";
      rejects (check "x + a" 1 2) "wrong index");
  it "should contract an eta expansion inside a quoted operand" (fun () ->
      let contracted =
        "lam visible (abs _ (def (quote _+_) (arg _ (var 2 []) ∷ [])))"
      in
      List.iter
        (fun computation ->
          accepts (inspect computation contracted);
          rejects (inspect computation (addition 3 0)) "wrong index")
        [
          "quoteTC (λ (x z : ℕ) → a + z)";
          "bindTC (returnTC (λ (z : ℕ) → a + z)) λ k → quoteTC (λ (x : ℕ) → k)";
        ]);
  it "should preserve a returned lambda's own binder under a new lambda"
    (fun () ->
      (* Substituting k under x puts z at index zero and shifts a past
         both lambdas and the other argument b. *)
      let captured argument =
        Printf.sprintf
          "bindTC (returnTC (λ (z : ℕ) → z + %s)) λ k → quoteTC (λ (x : ℕ) → k)"
          argument
      in
      accepts (inspect (captured "a") (addition 0 3));
      accepts (inspect (captured "b") (addition 0 2));
      rejects (inspect (captured "a") (addition 1 3)) "wrong index";
      rejects (inspect (captured "a") (addition 0 2)) "wrong index")
