let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)
let header, run = Metaprograms_sources_test.(header, run)

let () =
  describe "metaprogram runs" @@ fun it ->
  it "should retry level bounds from nested catchTC and roll back conflicts"
    (fun () ->
      let source first second result =
        header
        ^ {|
open import Agda.Primitive using (Level; _⊔_; lsuc; lzero)
first : Term → Term → TC ⊤
first x y = catchTC (unify (def (quote _⊔_) (vArg x ∷ vArg y ∷ [])) x) (typeError [])
macro
  solve : Term → TC ⊤
  solve h =
    catchTC
      (bindTC (checkType unknown (def (quote Level) [])) λ x →
       bindTC (checkType unknown (def (quote Level) [])) λ y →
       bindTC (first x y) λ _ →
       bindTC (unify x |}
        ^ first ^ {|) λ _ →
       bindTC (unify y |} ^ second
        ^ {|) λ _ →
       unify h (lit (nat 1)))
      (unify h (lit (nat 2)))
test : solve ≡ |}
        ^ result ^ "\ntest = refl\n"
      in
      let zero = "(def (quote lzero) [])" in
      let one = "(def (quote lsuc) (vArg " ^ zero ^ " ∷ []))" in
      accepts (source zero zero "1");
      accepts (source zero one "2");
      rejects (source zero one "1") "!=<";
      rejects (source one "unknown" "1") "unsolved");
  it "should roll back a constant candidate for a variable family" (fun () ->
      accepts
        (header
       ^ {|
data Shape : (Set → Set) → Set₁ where
  constant : {B : Set} → Shape (λ _ → B)
  varying : Shape (λ X → X)
macro
  choose : Term → TC ⊤
  choose hole =
    catchTC
      (bindTC (checkType unknown unknown) λ temporary →
       bindTC (unify temporary (lit (nat 4))) λ _ →
       unify (con (quote constant) []) hole)
      (unify hole (con (quote varying) []))
value : Shape (λ X → X)
value = choose
ok : value ≡ varying
ok = refl
|}
        ));
  it "should discard temporary holes and solutions before the handler"
    (fun () ->
      accepts
        (run
           {|catchTC
  (bindTC (checkType unknown unknown) λ temporary →
   bindTC (unify temporary (lit (nat 1))) λ _ →
   bindTC (unify h temporary) λ _ → typeError [])
  (bindTC (checkType unknown unknown) λ replacement →
   bindTC (unify replacement (lit (nat 2))) λ _ →
   unify h replacement)|}
        ^ "ok : x ≡ 2\nok = refl\n"))
