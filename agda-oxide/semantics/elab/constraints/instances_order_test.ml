let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should compare incoherent globals in their defining modules" (fun () ->
      let modules =
        [
          ( "Early",
            {|module Early where
open import Agda.Builtin.Bool
instance
  early : Bool
  early = true
  {-# INCOHERENT early #-}
|}
          );
          ( "Late",
            {|module Late where
open import Agda.Builtin.Bool
id : Bool → Bool
id b = b
keep : Bool → Bool → Bool
keep x y = x
instance
  late : Bool
  late = false
  {-# INCOHERENT late #-}
|}
          );
        ]
      in
      let source imports value =
        imports
        ^ {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
auto : {A : Set} → ⦃ A ⦄ → A
auto ⦃ x ⦄ = x
picked : auto {Bool} ≡ |}
        ^ value ^ {|
picked = refl
|}
      in
      let early = "open import Early\nopen import Late" in
      let late = "open import Late\nopen import Early" in
      accepts ~modules ~bare:true (source early "true");
      accepts ~modules ~bare:true (source late "true");
      rejects ~modules ~bare:true (source late "false")
        "true ≡ true !=< true ≡ false")
