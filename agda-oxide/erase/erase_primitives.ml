module Ir = Erase_ir
module Context = Erase_context
module Relevance = Erase_relevance

let refuse, constructor_tag = Context.(refuse, constructor_tag)

(* {1 Primitives of the runtime} *)

(* The name of the Haskell predicate that the property is specified by. *)
let property_name = function
  | Term.Lower -> "isLower"
  | Term.Digit -> "isDigit"
  | Term.Alpha -> "isAlpha"
  | Term.Space -> "isSpace"
  | Term.Ascii -> "isAscii"
  | Term.Latin1 -> "isLatin1"
  | Term.Print -> "isPrint"
  | Term.Hex_digit -> "isHexDigit"

(* A primitive that reads a value inspects its datatype. *)
let inspect_argument ctx constructor =
  Context.inspect ctx (Context.datatype_of ctx constructor)

let text_operation ctx (operation : Term.text_operation) : Ir.primitive =
  let tag = constructor_tag ctx in
  match operation with
  | Term.Char_to_nat -> Ir.Char_to_nat
  | Term.Nat_to_char -> Ir.Nat_to_char
  | Term.Char_equal -> Ir.Char_equal
  | Term.Char_property property -> Ir.Char_property (property_name property)
  | Term.Char_upper -> Ir.Char_upper
  | Term.Char_lower -> Ir.Char_lower
  | Term.Show_char -> Ir.Show_char
  | Term.Show_string -> Ir.Show_string
  | Term.String_to_list { nil; cons } ->
      Ir.String_to_list { nil = tag nil; cons = tag cons }
  | Term.String_from_list { nil; cons } ->
      inspect_argument ctx nil;
      Ir.String_from_list { nil = tag nil; cons = tag cons }
  | Term.String_uncons { nothing; just; pair } ->
      let pair_data =
        match Context.definition ctx pair with
        | _, Term.Constructor info -> info.datatype
        | _ -> refuse "string pair constructor"
      in
      Ir.String_uncons
        {
          nothing = tag nothing;
          just = tag just;
          pair = Relevance.(retained (record_fields ctx pair_data));
        }
  | Term.String_append -> Ir.String_append
  | Term.String_equal -> Ir.String_equal
  | Term.Show_nat -> Ir.Show_nat
  | Term.Show_int { positive; _ } ->
      inspect_argument ctx positive;
      Ir.Show_int { positive = tag positive }

let float_operation = function
  | Term.Float_equal -> Some Ir.Float_equal
  | Term.Float_less -> Some Ir.Float_less
  | Term.Float_le -> Some Ir.Float_le
  | Term.Float_infinite -> Some Ir.Float_infinite
  | Term.Float_nan -> Some Ir.Float_nan
  | Term.Float_negative_zero -> Some Ir.Float_negative_zero
  | Term.Float_safe_integer -> Some Ir.Float_safe_integer
  | Term.Float_add -> Some Ir.Float_add
  | Term.Float_sub -> Some Ir.Float_sub
  | Term.Float_mul -> Some Ir.Float_mul
  | Term.Float_div -> Some Ir.Float_div
  | Term.Float_negate -> Some Ir.Float_negate
  | Term.Float_sqrt -> Some Ir.Float_sqrt
  | Term.Float_from_nat -> Some Ir.Float_from_nat
  | _ -> None

(* {1 Classification} *)

let classify ctx id type_ (primitive : Term.primitive) : Context.classification
    =
  let arity = Relevance.pi_count type_ in
  let op op =
    let mask = Relevance.telescope_mask ctx arity type_ in
    Context.Builtin_op { arity; mask; op }
  in
  let refuse_primitive kind =
    refuse ("the " ^ kind ^ " " ^ Context.name ctx id ^ " is not compiled")
  in
  match primitive with
  | Term.Level_type | Term.Level_zero | Term.Level_suc | Term.Level_max
  | Term.Text_type _ | Term.Word_type | Term.Interval_type ->
      Context.Type_like
  | Term.Strict Term.Force -> op Ir.Force
  | Term.Strict (Term.Force_lemma refl)
  | Term.Erase_equality refl
  | Term.Conversion_injective (_, refl) ->
      Context.Proof { arity; refl }
  | Term.Text_operation operation -> op (text_operation ctx operation)
  | Term.Word_operation Term.Word_to_nat -> op Ir.Word_to_nat
  | Term.Word_operation Term.Word_from_nat -> op Ir.Word_from_nat
  | Term.Float_operation operation -> (
      match float_operation operation with
      | Some operation -> op operation
      | None -> refuse_primitive "Float primitive")
  | _ -> refuse_primitive "primitive"

(* {1 Builtin arithmetic} *)

let builtin_op = function
  | Term.Nat_plus -> Ir.Nat_add
  | Term.Nat_minus -> Ir.Nat_sub
  | Term.Nat_times -> Ir.Nat_mul
  | Term.Nat_equal -> Ir.Nat_equal
  | Term.Nat_less -> Ir.Nat_less
  | Term.Nat_div_helper -> Ir.Nat_div_helper
  | Term.Nat_mod_helper -> Ir.Nat_mod_helper
