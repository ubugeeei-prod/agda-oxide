let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)
let reversal = Metaprograms_sources_test.reversal

let () =
  describe "path applications" @@ fun it ->
  it "should use the result path to check a reflected reversal argument"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source endpoint =
        reversal
        ^ {|
macro
  inspect : Term → TC ⊤
  inspect h = unify h (def (quote reverse)
    (arg (arg-info visible (modality relevant quantity-ω))
         (lam visible (abs "i" (con (quote true) []))) ∷ []))
goal : true ≡ |}
        ^ endpoint ^ {|
goal = inspect
|}
      in
      accepts ~bare:true ~options (source "true");
      rejects ~bare:true ~options (source "false") "true != false")
