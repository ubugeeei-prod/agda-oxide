let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should identify hidden eta records only when every field agrees"
    (fun () ->
      let source ?(eta = "") ?(extra = "")
          ?(family = "(i : Nat) → Σ (A R i) (B R i)") body =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; _⊔_; lsuc)
open import Agda.Builtin.Sigma
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat
record F (p : Level) : Set (lsuc p) where
%s  field
    A : Nat → Set p
    B : ∀ i → A i → Set p
%sopen F
private variable
  p : Level
  R : F p
T : F p → Set p
T R = %s
private variable
  X Y : T R
test : {F' : F p} → T F' → T F' → Set p
test x y = x ≡ y
law : test X Y → test Y X
%s
|}
          eta extra family body
      in
      let law = "law refl = refl" in
      accepts ~bare:true (source law);
      accepts ~bare:true
        (source ~family:"(i : Nat) → Nat → Σ (A R i) (B R i)" law);
      rejects ~bare:true (source "law a = refl") "!=<";
      rejects ~bare:true (source ~extra:"    extra : Nat\n" law) "unsolved";
      rejects ~bare:true (source ~eta:"  no-eta-equality\n" law) "unsolved";
      rejects ~bare:true
        (source ~family:"Σ (A R zero) (B R zero)" law)
        "unsolved")
