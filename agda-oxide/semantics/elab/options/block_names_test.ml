let assert_eq = Test.assert_eq

let register it ~warnings =
  it "should report fixities for names that the block does not declare"
    (fun () ->
      assert_eq ~expected:(Ok [ "[UnknownNamesInFixityDecl]" ])
        (warnings "infixl 5 _+_\n");
      assert_eq ~expected:(Ok [])
        (warnings "infixl 5 _+_\npostulate _+_ : Set → Set → Set\n"));
  it "should read the names of nested blocks and completed records" (fun () ->
      assert_eq ~expected:(Ok [])
        (warnings
           "infixl 5 _+_ _*_\n\
            private\n\
           \  postulate _+_ : Set → Set → Set\n\
            record R : Set₁ where\n\
           \  constructor _*_\n\
           \  field a b : Set\n"))
