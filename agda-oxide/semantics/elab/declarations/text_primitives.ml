(* The primitives on characters, strings and machine words. *)

let install, builtin = Intrinsic_request.(install, builtin)
let arrow, set_zero = Signature_terms.(arrow, set_zero)

let install_text request signature operation =
  install request signature (Term.Text_operation operation)

let convert request ~source ~target operation =
  install request
    (arrow (builtin request source) (builtin request target))
    operation

let convert_text request ~source ~target operation =
  convert request ~source ~target (Term.Text_operation operation)

let character_test request property =
  install_text request
    (arrow (builtin request "CHAR") (Intrinsic_request.boolean request))
    (Term.Char_property property)

(* A comparison of two values of the builtin type [role]. *)
let equality request role operation =
  let operand = builtin request role in
  install_text request
    (arrow operand @@ arrow operand (Intrinsic_request.boolean request))
    operation

let append request =
  let string = builtin request "STRING" in
  install_text request (arrow string @@ arrow string string) Term.String_append

let to_list request =
  let constructors, chars = Intrinsic_shapes.char_list request in
  install_text request
    (arrow (builtin request "STRING") chars)
    (Term.String_to_list constructors)

let from_list request =
  let constructors, chars = Intrinsic_shapes.char_list request in
  install_text request
    (arrow chars (builtin request "STRING"))
    (Term.String_from_list constructors)

(* [String → Maybe (Σ Char (λ _ → String))] *)
let uncons request =
  let pair = Intrinsic_shapes.pair request in
  let string = builtin request "STRING" in
  let head_and_tail =
    Intrinsic_shapes.pair_type request (builtin request "CHAR") string
  in
  let nothing, just, result =
    Intrinsic_shapes.container request "MAYBE" ~present_fields:1 head_and_tail
  in
  install_text request (arrow string result)
    (Term.String_uncons { nothing; just; pair })

let show_integer request =
  let positive = Intrinsic_request.builtin_id request "INTEGERPOS" in
  let negative = Intrinsic_request.builtin_id request "INTEGERNEGSUC" in
  convert_text request ~source:"INTEGER" ~target:"STRING"
    (Term.Show_int { positive; negative })

let define (request : Intrinsic_request.t) =
  let injective = Injectivity_primitives.define request in
  let convert = convert request and convert_text = convert_text request in
  match request.name with
  | "primCharType" ->
      Some (install request set_zero (Term.Text_type Term.Character_type))
  | "primStringType" ->
      Some (install request set_zero (Term.Text_type Term.String_type))
  | "primWord64Type" -> Some (install request set_zero Term.Word_type)
  | "primWord64ToNat" ->
      Some
        (convert ~source:"WORD64" ~target:"NATURAL"
           (Term.Word_operation Term.Word_to_nat))
  | "primWord64FromNat" ->
      Some
        (convert ~source:"NATURAL" ~target:"WORD64"
           (Term.Word_operation Term.Word_from_nat))
  | "primWord64ToNatInjective" -> Some (injective Term.Word_to_nat_injective)
  | "primCharToNat" ->
      Some (convert_text ~source:"CHAR" ~target:"NATURAL" Term.Char_to_nat)
  | "primCharToNatInjective" -> Some (injective Term.Char_to_nat_injective)
  | "primNatToChar" ->
      Some (convert_text ~source:"NATURAL" ~target:"CHAR" Term.Nat_to_char)
  | "primCharEquality" -> Some (equality request "CHAR" Term.Char_equal)
  | "primIsLower" -> Some (character_test request Term.Lower)
  | "primIsDigit" -> Some (character_test request Term.Digit)
  | "primIsAlpha" -> Some (character_test request Term.Alpha)
  | "primIsSpace" -> Some (character_test request Term.Space)
  | "primIsAscii" -> Some (character_test request Term.Ascii)
  | "primIsLatin1" -> Some (character_test request Term.Latin1)
  | "primIsPrint" -> Some (character_test request Term.Print)
  | "primIsHexDigit" -> Some (character_test request Term.Hex_digit)
  | "primToUpper" ->
      Some (convert_text ~source:"CHAR" ~target:"CHAR" Term.Char_upper)
  | "primToLower" ->
      Some (convert_text ~source:"CHAR" ~target:"CHAR" Term.Char_lower)
  | "primShowChar" ->
      Some (convert_text ~source:"CHAR" ~target:"STRING" Term.Show_char)
  | "primShowString" ->
      Some (convert_text ~source:"STRING" ~target:"STRING" Term.Show_string)
  | "primShowNat" ->
      Some (convert_text ~source:"NATURAL" ~target:"STRING" Term.Show_nat)
  | "primShowInteger" -> Some (show_integer request)
  | "primStringToList" -> Some (to_list request)
  | "primStringToListInjective" ->
      Some (injective Term.String_to_list_injective)
  | "primStringFromList" -> Some (from_list request)
  | "primStringFromListInjective" ->
      Some (injective Term.String_from_list_injective)
  | "primStringUncons" -> Some (uncons request)
  | "primStringAppend" -> Some (append request)
  | "primStringEquality" -> Some (equality request "STRING" Term.String_equal)
  | "primFloatToWord64Injective" ->
      Some (injective Term.Float_to_word_injective)
  | "primMetaToNatInjective" -> Some (injective Term.Meta_to_nat_injective)
  | "primQNameToWord64sInjective" ->
      Some (injective Term.Name_to_words_injective)
  | _ -> None
