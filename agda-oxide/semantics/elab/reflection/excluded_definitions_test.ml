let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)
let header = Metaprograms_sources_test.header

let () =
  describe "excluded definitions" @@ fun it ->
  it "should scope excluded proper projections and restore the caller's setting"
    (fun () ->
      let program names =
        header
        ^ {|
open import Agda.Builtin.Sigma using (Σ; _,_)
record Box : Set where
  constructor box
  field value other : ℕ

checkName : Σ Bool (λ _ → List Name) → TC ⊤
checkName (false , n ∷ []) with primQNameEquality n (quote Box.value)
... | true = returnTC tt
... | false = typeError (strErr "wrong field" ∷ [])
checkName _ = typeError []

checkDefault : Σ Bool (λ _ → List Name) → TC ⊤
checkDefault (false , []) = returnTC tt
checkDefault _ = typeError []

inside : TC ⊤
inside = bindTC (bindTC askReduceDefs checkName) λ _ →
  bindTC (withReduceDefs (false , []) (bindTC askReduceDefs checkDefault)) λ _ →
  bindTC askReduceDefs checkName

get : ℕ
get = Box.value (box 7 9)

macro
  supply : Term → TC ⊤
  supply h = bindTC (withReduceDefs (false , |}
        ^ names
        ^ {|)
    (bindTC inside λ _ → bindTC (normalise (def (quote get) [])) (unify h)))
    λ _ → bindTC askReduceDefs checkDefault
answer : supply ≡ 7
answer = refl
|}
      in
      accepts (program "quote Box.value ∷ quote Box.value ∷ []");
      rejects (program "quote Box.other ∷ []") "wrong field";
      rejects
        (program "quote Box.value ∷ quote get ∷ []")
        "restricted definition reduction";
      rejects
        (program "quote Box.value ∷ quote Box.other ∷ []")
        "the order of multiple excluded projections");
  it "should expose and reapply the default definition reduction setting"
    (fun () ->
      let source action =
        header
        ^ {|
open import Agda.Builtin.Sigma using (Σ; _,_)

seven : ℕ
seven = 7

expect : Term → Term → TC ⊤
expect (lit (nat 7)) h = unify h (lit (nat 7))
expect _ _ = typeError []

inspect : Σ Bool (λ _ → List Name) → Term → TC ⊤
inspect (false , []) h = bindTC (normalise (def (quote seven) [])) (λ v → expect v h)
inspect _ h = typeError []

macro
  supply : Term → TC ⊤
  supply h = bindTC askReduceDefs λ options →
    |}
        ^ action
        ^ {|
value : ℕ
value = supply
result : value ≡ 7
result = refl
|}
      in
      accepts (source "withReduceDefs options (inspect options h)");
      accepts
        (source
           "withReduceDefs (false , []) (bindTC askReduceDefs λ current → \
            inspect current h)");
      accepts
        (source
           "catchTC (withReduceDefs options (bindTC (unify h (lit (nat 9))) λ \
            _ → typeError [])) (inspect options h)");
      let restricted action =
        rejects (source action) "unsupported: restricted definition reduction"
      in
      restricted "withReduceDefs (true , []) (inspect options h)";
      restricted "withReduceDefs (false , quote seven ∷ []) (inspect options h)";
      restricted
        "catchTC (withReduceDefs (false , quote seven ∷ []) (inspect options \
         h)) (inspect options h)")
