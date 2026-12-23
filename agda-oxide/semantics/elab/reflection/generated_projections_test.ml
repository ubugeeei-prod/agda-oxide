let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)
let generating = Metaprograms_sources_test.generating

let () =
  describe "generated projections" @@ fun it ->
  it "should retain the arguments between generated projections" (fun () ->
      let nested ?(extra = "") ?(field = "Inner.value") ?(hidden = false) index
          =
        let domain, arg, operand =
          if hidden then ("{n : ℕ}", "hArg", "{5}") else ("ℕ", "vArg", "5")
        in
        generating
        ^ Printf.sprintf
            {|
record Inner : Set where
  field value : ℕ → ℕ
record Box : Set where
  field get : %s → Inner
slot : Σ String (λ _ → Arg Term)
slot = "_" , vArg natT
box : ℕ → Box
unquoteDef box = defineFun box
  (clause (%sslot ∷ slot ∷ slot ∷ [])
    (vArg (var 2) ∷ vArg (proj (quote Box.get)) ∷ %s (var 1) ∷
     vArg (proj (quote %s)) ∷ vArg (var 0) ∷ [])
    (var %d []) ∷ [])
ok : Inner.value (Box.get (box 3) %s) 7 ≡ 5
ok = refl
|}
            domain extra arg field index operand
      in
      accepts (nested 1);
      accepts (nested ~hidden:true 1);
      rejects (nested 0) "7 ≡ 5";
      rejects (nested 2) "3 ≡ 3";
      rejects (nested ~extra:"slot ∷ " 1) "Missing bindings";
      rejects (nested ~field:"Box.get" 1) "is not a field";
      rejects (nested ~field:"zero" 1) "not a field");
  it "should check generated projections in the result record" (fun () ->
      let record =
        generating
        ^ {|
record Inner : Set where
  field value : ℕ
record Outer : Set where
  field inner : Inner
        first : ℕ
out : Outer
unquoteDef out = bindTC (quoteTC ((λ (n : ℕ) → n) 4)) λ term → defineFun out
  (clause [] (vArg (proj (quote Outer.first)) ∷ []) (lit (nat 3))
|}
      in
      let nested field body =
        record
        ^ "  ∷ clause [] (vArg (proj (quote Outer.inner)) ∷ vArg (proj (quote "
        ^ field ^ ")) ∷ []) (" ^ body ^ ") ∷ [])\n"
      in
      accepts
        (nested "Inner.value" "term"
        ^ "ok : Inner.value (Outer.inner out) ≡ 4\nok = refl\n");
      rejects (record ^ "  ∷ [])\n") "no clause defines the field inner";
      rejects (nested "Inner.value" "lit (string \"bad\")") "!=<";
      rejects (nested "Outer.first" "term") "is not a field";
      rejects (nested "zero" "term") "not a field")
