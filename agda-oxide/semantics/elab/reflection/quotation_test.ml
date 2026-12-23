let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "quotation" @@ fun it ->
  it
    "should report declared, copied and renamed fixities with stable name \
     identity" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
module A where
  infixr 5 _⊖_
  _⊖_ : Set → Set → Set
  x ⊖ y = y
open A renaming (_⊖_ to infixl 8.5 _⊘_)
p : primQNameFixity (quote _⊘_) ≡ fixity left-assoc (related 8.5)
p = refl
q : primQNameFixity (quote A._⊖_) ≡ fixity right-assoc (related 5.0)
q = refl
module B = A
r : primQNameFixity (quote B._⊖_) ≡ fixity right-assoc (related 5.0)
r = refl
s : primQNameFixity (quote Name) ≡ fixity non-assoc unrelated
s = refl
t : quote A._⊖_ ≡ quote _⊘_
t = refl
infix 20 _⊡_
_⊡_ : Set → Set → Set
A ⊡ B = A
u : primQNameFixity (quote _⊡_) ≡ fixity non-assoc (related 20.0)
u = refl
|});
  it "should retain the first quoted fixity across repeated openings" (fun () ->
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
module A where
  infixr 5 _⊖_
  _⊖_ : Set → Set → Set
  x ⊖ y = y
open A renaming (_⊖_ to infixl 8.5 _⊘_)
open A renaming (_⊖_ to infixr 6 _⊘_)
p : primQNameFixity (quote _⊘_) ≡ fixity left-assoc (related 8.5)
p = refl
|});
  it "should distinguish undeclared precedence from an explicit level twenty"
    (fun () ->
      rejects ~bare:true
        {|
module test where
open import Agda.Builtin.Reflection
open import Agda.Builtin.Equality
p : primQNameFixity (quote Name) ≡ fixity non-assoc (related 20.0)
p = refl
|}
        "!=")
