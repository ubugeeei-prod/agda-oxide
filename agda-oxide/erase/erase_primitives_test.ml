module Support = Erase_support_test

let describe = Test.describe
let assert_eq, fail = Test.(assert_eq, fail)

let run () =
  describe "lowered primitives" @@ fun it ->
  let lower, refused, definition, header =
    Support.(lower, refused, definition, header)
  in
  it "should name character properties and read list tags" (fun () ->
      let program =
        lower
          (header
         ^ "open import Agda.Builtin.Bool using (Bool)\n\
            open import Agda.Builtin.Char using (Char; primIsHexDigit)\n\
            open import Agda.Builtin.List using (List)\n\
            open import Agda.Builtin.String using (String; primStringFromList)\n\
            hex : Char → Bool\n\
            hex = primIsHexDigit\n\
            pack : List Char → String\n\
            pack = primStringFromList\n")
      in
      let operation name =
        match (definition program name).body with
        | Erase.Return (Erase.Primitive (op, _)) -> op
        | _ -> fail "expected a primitive"
      in
      assert_eq ~expected:(Erase.Char_property "isHexDigit") (operation "hex");
      assert_eq
        ~expected:(Erase.String_from_list { nil = 0; cons = 1 })
        (operation "pack"));
  it "should refuse a Float primitive that no backend computes" (fun () ->
      assert_eq
        ~expected:
          "the Float primitive Agda.Builtin.Float.primFloatSin is not compiled"
        (refused
           (header
          ^ "open import Agda.Builtin.Float using (Float; primFloatSin)\n\
             sine : Float → Float\n\
             sine x = primFloatSin x\n")))
