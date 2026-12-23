let register it =
  it "should specialize the list result of string decomposition to characters"
    (fun () ->
      Source_cases.accepts ~bare:true
        {|module Demo where
open import Agda.Builtin.String using (String; primStringToList)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.List using (List)
chars : String → List Char
chars = primStringToList
|};
      Source_cases.rejects ~bare:true
        {|module Demo where
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.List using (List)
primitive primStringToList : String → List String
|}
        "primStringToList does not have the type of the primitive")
