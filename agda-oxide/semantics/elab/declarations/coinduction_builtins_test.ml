let register it =
  it "should require the delay constructor before its matching eliminator"
    (fun () ->
      Source_cases.rejects ~bare:true
        {|module Demo where
postulate
  Delay : ∀ {a} (A : Set a) → Set a
  force : ∀ {a} {A : Set a} → Delay A → A
{-# BUILTIN INFINITY Delay #-}
{-# BUILTIN FLAT force #-}
|}
        "the builtin SHARP must be bound before FLAT");
  it "should require the delay constructor to return the bound family"
    (fun () ->
      let source result =
        Printf.sprintf
          {|module Demo where
postulate
  Delay : ∀ {a} (A : Set a) → Set a
  later : ∀ {a} {A : Set a} → A → %s
{-# BUILTIN INFINITY Delay #-}
{-# BUILTIN SHARP later #-}
|}
          result
      in
      Source_cases.accepts ~bare:true (source "Delay A");
      Source_cases.rejects ~bare:true (source "A")
        "the builtin SHARP does not have the type Agda gives it")
