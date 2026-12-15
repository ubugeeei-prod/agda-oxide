let require, equal_int, failf = Test.(require, equal_int, failf)
let accepts, check, rejects = Source_cases.(accepts, check, rejects)

let register it =
  let diagnostic body =
    match check body with
    | Error diagnostic -> diagnostic
    | Ok _ -> failf "accepted:\n%s" body
  in
  it "should use a refined first projection when inferring the second's type"
    (fun () ->
      let declaration =
        {|
open import Agda.Builtin.Sigma

module _ {I : Set} {A : I → Set}
         (R : {i j : I} → A i → A j → Set)
         (g : {i : I} {x y : A i} → R {i} {i} x y → R {i} {i} x y) where
  f : {x y : Σ I A} → fst x ≡ fst y → R (snd x) (snd y) → R (snd x) (snd y)
|}
      in
      accepts (declaration ^ "  f refl p = g p\n");
      accepts
        (declaration ^ "  f {x} {y} refl p = g {x = snd x} {y = snd y} p\n");
      rejects (declaration ^ "  f q p = g p\n") "!=<";
      rejects
        (declaration ^ "  f {x} {y} refl p = g {x = snd y} {y = snd x} p\n")
        "!=<");
  it "should ensure that diagnostics point at the offending token" (fun () ->
      let found = diagnostic "x : ℕ\nx = missing\n" in
      equal_int ~expected:8 found.line;
      equal_int ~expected:5 found.column;
      equal_int ~expected:7 found.length;
      require (found.kind = Check.Typing) "the wrong category";
      require (found.file = None) "a failure in the checked source named a file");
  it "should ensure that unsupported constructs are named" (fun () ->
      rejects "macro\n  postulate m : ℕ\n" "unsupported")
