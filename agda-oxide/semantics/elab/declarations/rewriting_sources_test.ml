let rejects = Source_cases.rejects
let rewriting = "{-# OPTIONS --rewriting #-}\n"
let fatal = "{-# OPTIONS --rewriting --warning=error #-}\n"
let relation = "open import Agda.Builtin.Equality.Rewrite\n"

(* The prelude renames, which --warning=error refuses. *)
let fatal_rejects body fragment =
  rejects ~bare:true ~options:fatal
    ("module test where\n\
      open import Agda.Builtin.Nat\n\
      open import Agda.Builtin.Equality\n\
      open import Agda.Builtin.List\n\
      ℕ : Set\n\
      ℕ = Nat\n" ^ relation ^ body)
    fragment
