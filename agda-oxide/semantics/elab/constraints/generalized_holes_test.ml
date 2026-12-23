let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should keep a forward signature's holes in their original telescope"
    (fun () ->
      let group =
        {|
variable A : Set
f : _ → A
g : ∀ x → f {A = A} x ≡ f {A = A} x
f x = x
g x = refl
|}
      in
      accepts (group ^ "ok : f true ≡ true\nok = refl\n");
      rejects (group ^ "bad : ℕ\nbad = f true\n") "Bool !=< Nat")
