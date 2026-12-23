let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "solved terms" @@ fun it ->
  it "should quote a predecessor inferred by matching a natural literal"
    (fun () ->
      let source predecessor =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection
postulate
  At : Nat → Set
  use : {n : Nat} → At (suc n) → Nat
  p : At 2
pattern v x = arg (arg-info visible (modality relevant quantity-ω)) x
pattern h x = arg (arg-info hidden (modality relevant quantity-ω)) x
test : quoteTerm (use p) ≡ def (quote use) (h (%s) ∷ v (def (quote p) []) ∷ [])
test = refl
|}
          predecessor
      in
      accepts ~bare:true (source "lit (nat 1)");
      rejects ~bare:true
        (source "con (quote suc) (v (con (quote zero) []) ∷ [])")
        "!=<");
  it "should preserve constructor syntax from a lifted let instance" (fun () ->
      let source number =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection
record Box : Set where
  constructor box
  field n : Nat
read : {A : Set} → ⦃ b : Box ⦄ → A → Nat
read ⦃ b ⦄ _ = Box.n b
open import Agda.Builtin.Unit using (⊤)
macro
  keep : Term → Term → TC ⊤
  keep t h = bindTC (quoteTC t) (unify h)
quoted : Nat → Term
quoted n =
  let instance b : Box
               b = box (suc zero)
  in keep (read n)
pattern v x = arg (arg-info visible (modality relevant quantity-ω)) x
pattern h x = arg (arg-info hidden (modality relevant quantity-ω)) x
pattern i x = arg (arg-info instance′ (modality relevant quantity-ω)) x
check : quoted zero ≡ def (quote read) (h (def (quote Nat) []) ∷ i (con (quote box) (v (%s) ∷ [])) ∷ v (var 0 []) ∷ [])
check = refl
|}
          number
      in
      accepts ~bare:true
        (source "con (quote suc) (v (con (quote zero) []) ∷ [])");
      rejects ~bare:true (source "lit (nat 1)") "!=<");
  let let_prefix =
    {|
{-# OPTIONS --safe --without-K #-}
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
open import Agda.Builtin.Unit

kind : Term → Nat
kind (def _ _) = 1
kind (con _ _) = 2
kind (var i _) = 3 + i
kind (lit _) = 0
kind _ = 8
macro
  see : Nat → Term → TC ⊤
  see n h = bindTC (quoteTC n) λ t → unify h (lit (nat (kind t)))
|}
  in
  it "should quote let values by their syntax instead of a lifted name"
    (fun () ->
      let test operand expected =
        Printf.sprintf
          {|
term : kind (quoteTerm (%s)) ≡ %d
term = refl
tc : see (%s) ≡ %d
tc = refl
|}
          operand expected operand expected
      in
      List.iter
        (fun (operand, expected) ->
          accepts ~bare:true (let_prefix ^ test operand expected))
        [
          ("let x = 1 in x", 0);
          ("let x = 1; y = suc x in y", 2);
          ("let x = 1 + 2 in x", 1);
          ("let f x = suc x in f 3", 2);
        ];
      rejects ~bare:true
        (let_prefix
       ^ "wrong : kind (quoteTerm (let x = 1 in x)) ≡ 1\nwrong = refl\n")
        "!=<";
      rejects ~bare:true
        (let_prefix ^ "wrong : see (let x = 1 in x) ≡ 1\nwrong = refl\n")
        "!=<";
      accepts ~bare:true
        (let_prefix
       ^ {|
original : quoteTerm (let x = 1 + 2 in x) ≡ quoteTerm (1 + 2)
original = refl
scoped : (n : Nat) → quoteTerm (let x = n in λ (y : Nat) → x) ≡ quoteTerm (λ (y : Nat) → n)
scoped n = refl
applied : (n : Nat) → quoteTerm (let f : Nat → Nat; f x = x + n in f 1) ≡ quoteTerm (1 + n)
applied n = refl
|}
        ));
  it "should charge the expanded occurrences of a shared let value" (fun () ->
      let run depth =
        let declarations =
          String.concat "; "
            (List.init depth (fun n ->
                 Printf.sprintf "x%d = x%d + x%d" (n + 1) n n))
        in
        let source =
          Printf.sprintf
            "test : Term\ntest = quoteTerm (let x0 = 1; %s in x%d)\n"
            declarations depth
        in
        Check.run ~max_steps:100_000 (Source.of_string (let_prefix ^ source))
      in
      ignore (Result.get_ok (run 3));
      Test.assert_eq ~expected:Check.Resource (Result.get_error (run 18)).kind);
  it "should quote what unquote builds in the form it was written" (fun () ->
      (* Agda 2.8.0 accepts the first file and rejects the second: unquote
         builds [suc (suc zero)] from constructors, not the literal. *)
      let header =
        "open import Agda.Builtin.Reflection\n\
         open import Agda.Builtin.Unit\n\
         give : Term → Term → TC ⊤\n\
         give t hole = unify hole t\n\
         take : Term → Term → TC ⊤\n\
         take t hole = unify t hole\n"
      in
      accepts
        (header
       ^ "two : Term\n\
          two = quoteTerm (suc (suc zero))\n\
          a : quoteTerm (unquote (give two)) ≡ two\n\
          a = refl\n\
          b : quoteTerm (unquote (take two)) ≡ two\n\
          b = refl\n\
          c : quoteTerm (unquote (λ h → catchTC (bindTC (unify h two) λ _ → \
          typeError []) (unify h (lit (nat 2))))) ≡ lit (nat 2)\n\
          c = refl\n");
      rejects
        (header
       ^ "back : quoteTerm (unquote (give (quoteTerm (suc (suc zero))))) ≡ lit \
          (nat 2)\n\
          back = refl\n")
        "!=<";
      (* Agda 2.8.0 reflects the hidden argument as [suc zero], which the
         value [1] that agx solved it with cannot tell. *)
      rejects
        (header
       ^ "idN : {n : ℕ} → n ≡ n → ℕ\n\
          idN _ = 0\n\
          t : Term\n\
          t = quoteTerm (idN (refl {x = suc zero}))\n")
        "unsupported: quoteTerm of a solved metavariable whose solution holds \
         a natural number")
