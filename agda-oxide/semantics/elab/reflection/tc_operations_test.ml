let accepts, rejects = Source_cases.(accepts, rejects)
let run = Metaprograms_sources_test.run

let register it =
  it "should quote a named instance without unfolding its numeric field"
    (fun () ->
      let source name =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType; arg)

record Source : Set where
  field value : Nat
open Source {{...}} using (value)
instance
  source : Source
  source = record { value = zero }
f : ∀ {a} {A : Set a} {{s : Source}} → A → A
f n = n
macro
  inspect : Term → Term → TC ⊤
  inspect (def _ (_ ∷ _ ∷ arg _ (def (quote %s) []) ∷ _ ∷ [])) h = unify h (con (quote refl) [])
  inspect _ h = typeError (strErr "wrong instance" ∷ [])
test : zero ≡ zero
test = inspect (f zero)
|}
          name
      in
      accepts ~bare:true (source "source");
      rejects ~bare:true (source "f") "wrong instance");
  it "should check the terms that a tactic unifies" (fun () ->
      rejects (run "unify h (lit (string \"three\"))") "!=<";
      rejects (run "unify h unknown") "unsolved";
      rejects (run "returnTC tt") "unsolved";
      rejects (run "unify h (var 0 [])") "a reflected variable is out of scope";
      rejects
        (run "unify h (def (quote zero) [])")
        "def applied to a constructor";
      rejects
        (run "unify h (con (quote ℕ) [])")
        "con applied to a name that is no constructor";
      rejects (run "unify (lit (nat 1)) (lit (nat 2))") "1 != 2")
