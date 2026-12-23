let header =
  String.concat "\n"
    [
      "open import Agda.Builtin.Unit";
      "open import Agda.Builtin.Reflection";
      "open import Agda.Builtin.String";
      "vArg : {A : Set} → A → Arg A";
      "vArg = arg (arg-info visible (modality relevant quantity-ω))";
      "";
    ]

let run tactic = header ^ "x : ℕ\nx = unquote (λ h → " ^ tactic ^ ")\n"

(* The operations of the monad with a pattern for a visible argument. *)
let operations =
  header
  ^ "pattern vArg′ x = arg (arg-info visible (modality relevant quantity-ω)) x\n"

let generating =
  header
  ^ "open import Agda.Builtin.Sigma\n\
     hArg : {A : Set} → A → Arg A\n\
     hArg = arg (arg-info hidden (modality relevant quantity-ω))\n\
     natT : Term\n\
     natT = def (quote ℕ) []\n"

let clause1 telescope patterns body =
  "(clause (" ^ telescope ^ ") (" ^ patterns ^ ") (" ^ body ^ ") ∷ [])"

let define name clauses =
  name ^ " : ℕ → ℕ\nunquoteDef " ^ name ^ " = defineFun " ^ name ^ " " ^ clauses
  ^ "\n"

let declared name =
  "unquoteDecl " ^ name
  ^ " = bindTC (quoteTC (ℕ → ℕ)) λ t → bindTC (declareDef (vArg " ^ name
  ^ ") t) λ _ → "

let identity = clause1 "(\"n\" , vArg natT) ∷ []" "vArg (var 0) ∷ []" "var 0 []"

(* A reversal for paths and for another relation. *)
let reversal =
  {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Reflection
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.List
open import Agda.Builtin.Unit
record Sym (R : Bool → Bool → Set) : Set where
  field reverse : ∀ {x y} → R x y → R y x
open Sym ⦃ ... ⦄
instance
  paths : Sym _≡_
  paths = record { reverse = rev } where
    postulate rev : ∀ {x y : Bool} → x ≡ y → y ≡ x
  other : Sym (λ _ _ → Bool)
  other = record { reverse = λ b → b }
|}
