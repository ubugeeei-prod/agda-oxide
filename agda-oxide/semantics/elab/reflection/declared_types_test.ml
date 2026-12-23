let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "declared types" @@ fun it ->
  it
    "should quote a declaration argument and its inferred type without \
     unfolding" (fun () ->
      let source quoted argument result =
        Metaprograms_sources_test.generating
        ^ Printf.sprintf
            {|
value : ℕ
value = 9
through : ℕ → ℕ
through x = x
setup : {A : Set} → Name → A → TC ⊤
setup {A} n x = bindTC (quoteTC %s) λ where
  (def _ _) → bindTC (declareDef (vArg n) natT) λ _ →
    defineFun n (clause [] [] (lit (nat 1)) ∷ [])
  _ → typeError []
unquoteDecl answer = setup answer %s
ok : answer ≡ %d
ok = refl
|}
            quoted argument result
      in
      List.iter
        (fun argument ->
          accepts (source "x" argument 1);
          accepts (source "A" argument 1))
        [ "value"; "(through value)" ];
      rejects (source "A" "value" 0) "!=<")
