module Support = Erase_support_test

let describe = Test.describe
let assert_eq, fail = Test.(assert_eq, fail)

let run () =
  describe "erased argument classification" @@ fun it ->
  let lower, definition, header = Support.(lower, definition, header) in
  it "should erase a point-free definition at its named function type"
    (fun () ->
      let program =
        lower ~roots:[ "main" ]
          (header
         ^ {|Word : Set
Word = Nat

Operation : Set
Operation = Word → Word

Entry : Set
Entry = Operation

main : Entry
main = suc
|}
          )
      in
      let main = definition program "main" in
      (match (main.parameters, main.body) with
      | ( [ argument ],
          Erase.Return
            (Erase.Construct (Erase.Natural_suc, [ Erase.Local local ])) ) ->
          assert_eq ~expected:argument local
      | _ -> fail "expected the successor to take a natural argument");
      let exported = List.hd (Erase.exports program) in
      assert_eq
        ~expected:(Erase.Ty_function ([ Erase.Ty_natural ], Erase.Ty_natural))
        exported.ty);
  it "should pass the argument of a point-free applied signature" (fun () ->
      let program =
        lower ~roots:[ "main" ]
          (header
         ^ {|Unary : Set → Set → Set
Unary A B = A → B

main : Unary Nat Nat
main = suc
|}
          )
      in
      let main = definition program "main" in
      (match (main.parameters, main.body) with
      | ( [ argument ],
          Erase.Return
            (Erase.Construct (Erase.Natural_suc, [ Erase.Local local ])) ) ->
          assert_eq ~expected:argument local
      | _ -> fail "expected the successor to take a natural argument");
      let exported = List.hd (Erase.exports program) in
      assert_eq
        ~expected:(Erase.Ty_function ([ Erase.Ty_natural ], Erase.Ty_natural))
        exported.ty);
  it "should keep a scalar after an exhausted telescope probe" (fun () ->
      let program =
        lower ~roots:[ "main" ]
          (header
         ^ {|Iterate : Nat → Set → Set
Iterate zero A = A
Iterate (suc n) A = Iterate n A

main : Iterate 2048 Nat
main = 5
|}
          )
      in
      let main = definition program "main" in
      assert_eq ~expected:[] main.parameters;
      assert_eq ~expected:(Erase.Return (Erase.Literal (Erase.Natural "5")))
        main.body)
