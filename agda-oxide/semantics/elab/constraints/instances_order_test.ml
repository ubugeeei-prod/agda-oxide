let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should ignore binders introduced after instance registration" (fun () ->
      accepts ~bare:true
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Equality
instance
  early : Bool
  early = true
  late : Bool
  late = false
  {-# INCOHERENT late #-}
pick : Bool → Bool → Bool → Bool → Bool
pick a b c d = a
{-# INCOHERENT early #-}
auto : {A : Set} → ⦃ A ⦄ → A
auto ⦃ x ⦄ = x
picked : auto {Bool} ≡ true
picked = refl
|});
  it "should count local binders when ordering incoherent globals" (fun () ->
      let modules =
        [
          ( "Early",
            {|module Early where
open import Agda.Builtin.Bool
postulate p q : Bool
instance
  early : Bool
  early = true
  {-# INCOHERENT early #-}
|}
          );
          ( "Late",
            {|module Late where
open import Agda.Builtin.Bool
pick : Bool → Bool → Bool → Bool → Bool → Bool → Bool
pick a b c d e f = a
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
        ^ value ^ "\npicked = refl\n"
      in
      List.iter
        (fun imports ->
          accepts ~modules ~bare:true (source imports "true");
          rejects ~modules ~bare:true (source imports "false")
            "true ≡ true !=< true ≡ false")
        [
          "open import Early\nopen import Late";
          "open import Late\nopen import Early";
        ]);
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
