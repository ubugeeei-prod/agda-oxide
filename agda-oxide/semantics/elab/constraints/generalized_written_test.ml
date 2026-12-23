let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep the written name of a variable solved to a dependency"
    (fun () ->
      (* [q] comes first, so [m] is solved to the [m] made for [q]'s type;
         the argument is still named [m]. *)
      accepts
        {|
data Arrow : ℕ → ℕ → Set where
  arrow : ∀ m n → Arrow m n

variable
  m n : ℕ
  q : Arrow m n

pick : q ≡ arrow m n → ℕ
pick {m = m} _ = m

t : pick {q = arrow 2 3} refl ≡ 2
t = refl
|});
  it "should keep written universe levels distinct from fixed levels" (fun () ->
      let source level domain =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level)
variable b : Level
module D (a : Level) (F : Set %s → Set a) where
  postulate
    law : (Q : Set %s) → F Q
|}
          level domain
      in
      accepts ~bare:true (source "a" "a");
      List.iter
        (fun level ->
          rejects ~bare:true (source level "b")
            "a written universe level cannot be fixed")
        [ "a"; "" ])
