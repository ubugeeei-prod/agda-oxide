let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  let indexed =
    {|
data Indexed (x : ℕ) : Set where
  tag : Indexed x
mark : (x : ℕ) → Indexed x
mark x = tag
|}
  in
  it "should abstract overlapping with expressions from right to left"
    (fun () ->
      let source expressions result =
        indexed ^ "test : (x : ℕ) → Indexed (suc x)\ntest x with " ^ expressions
        ^ "\n... | m | n = mark " ^ result ^ "\n"
      in
      accepts (source "suc x | x" "(suc n)");
      rejects (source "suc x | x" "m") "!=<";
      accepts (source "x | suc x" "n");
      rejects (source "x | suc x" "(suc m)") "!=<");
  it "should generalize later parameters and keep earlier equation endpoints"
    (fun () ->
      accepts
        (indexed
       ^ {|
test : (x : ℕ) → Indexed (suc x) → Indexed x
test x p with suc x in eq | x
... | m | n = mark n
  where
  argument : Indexed (suc n)
  argument = p
  endpoint : suc x ≡ m
  endpoint = eq
|}
        ));
  it "should abstract a later equation over the earlier pattern" (fun () ->
      let source endpoint =
        indexed
        ^ {|
test : (x : ℕ) → Indexed (suc x)
test x with x | suc x in eq
... | m | n = mark n
  where
  check : suc |}
        ^ endpoint ^ " ≡ n\n  check = eq\n"
      in
      accepts (source "m");
      rejects (source "x") "!=<");
  let not = "not : Bool → Bool\nnot true = false\nnot false = true\n" in
  it "should ensure that later arguments are generalized too" (fun () ->
      accepts
        (not
       ^ {|
lemma : (f : ℕ → Bool) (n : ℕ) → f n ≡ true → not (f n) ≡ false
lemma f n p with f n
lemma f n p | true = refl
lemma f n () | false
|}
        ));
  it "should ensure that an abstraction that breaks a type is rejected"
    (fun () ->
      rejects
        {|
postulate
  A : Set
  f : A → A
  P : (x : A) → f x ≡ x → Set
bad : (x : A) (p : f x ≡ x) → P x p → A
bad x p q with f x
... | y = y
|}
        "the type of the generated with-function is not well-formed");
  it "should abstract a tag without changing a discarded witness" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source =
        {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Sigma using (Σ; _,_)

pack : (b : Bool) → Σ Bool (λ x → b ≡ x)
pack b = b , (λ _ → b)

flip : Bool → Bool
flip true = false
flip false = true

choose : Bool → Bool
choose b with pack (flip b)
... | true , _ = true
... | false , _ = false

law : (b : Bool) → choose b ≡ flip b
law b with flip b
... | true = λ _ → true
... | false = λ _ → false
|}
      in
      accepts ~bare:true ~options source;
      rejects ~bare:true ~options
        (source ^ "\nbad : choose true ≡ true\nbad = λ _ → true\n")
        "true != false";
      rejects ~bare:true ~options
        (source
       ^ {|
bad : Bool → Bool
bad b with pack (flip b)
... | true , p = p
... | false , _ = false
|}
        )
        "!=<")
