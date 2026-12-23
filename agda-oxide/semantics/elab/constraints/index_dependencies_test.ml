let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should reject cyclic dependencies through the types of index variables"
    (fun () ->
      let family =
        {|
data Family (A : Set) (M : A → Set) : Set → Set where
  pack : (x : A) → Family A M (M x)
|}
      in
      accepts
        (family
       ^ {|
good : (A B : Set) (M : A → Set) → Family A M B → A
good A .(M x) M (pack x) = x
|}
        );
      rejects
        (family
       ^ {|
bad : (A : Set) (M : A → Set) → Family A M A → A
bad .(M x) M (pack x) = x
|}
        )
        "M x depends on A through a variable type")
