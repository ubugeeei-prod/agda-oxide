(* The property modules postulate that a conversion between primitive types
   is injective. The evidence is about one checked conversion, so its
   operation and type must be the ones the program declared before. *)

let fail, builtin = Intrinsic_request.(fail, builtin)

type conversion = {
  label : string;  (** the conversion's name in diagnostics *)
  role : string;  (** the builtin under which it is bound *)
  operation : Term.primitive;
  source : Term.term;
  target : Term.term;
}

let conversion request injectivity =
  match injectivity with
  | Term.Word_to_nat_injective ->
      {
        label = "Word64";
        role = "WORD64TONAT";
        operation = Term.Word_operation Term.Word_to_nat;
        source = builtin request "WORD64";
        target = builtin request "NATURAL";
      }
  | Term.Char_to_nat_injective ->
      {
        label = "Char";
        role = "CHARTONAT";
        operation = Term.Text_operation Term.Char_to_nat;
        source = builtin request "CHAR";
        target = builtin request "NATURAL";
      }
  | Term.String_to_list_injective ->
      let constructors, chars = Intrinsic_shapes.char_list request in
      {
        label = "String-to-List";
        role = "STRINGTOLIST";
        operation = Term.Text_operation (Term.String_to_list constructors);
        source = builtin request "STRING";
        target = chars;
      }
  | Term.String_from_list_injective ->
      let constructors, chars = Intrinsic_shapes.char_list request in
      {
        label = "List-to-String";
        role = "STRINGFROMLIST";
        operation = Term.Text_operation (Term.String_from_list constructors);
        source = chars;
        target = builtin request "STRING";
      }
  | Term.Float_to_word_injective ->
      let word = builtin request "WORD64" in
      {
        label = "Float";
        role = "primFloatToWord64";
        operation =
          Term.Float_operation
            (Term.Float_to_word (Intrinsic_shapes.optional request));
        source = builtin request "FLOAT";
        target = Intrinsic_shapes.maybe_type request word;
      }
  | Term.Meta_to_nat_injective ->
      {
        label = "Meta";
        role = "primMetaToNat";
        operation = Term.Unevaluated;
        source = builtin request "AGDAMETA";
        target = builtin request "NATURAL";
      }
  | Term.Name_to_words_injective ->
      let word = builtin request "WORD64" in
      {
        label = "Name";
        role = "primQNameToWord64s";
        operation = Term.Name_to_words;
        source = builtin request "QNAME";
        target = Intrinsic_shapes.pair_type request word word;
      }

let checked_conversion (request : Intrinsic_request.t) conversion =
  let { label; role; operation; source; target } = conversion in
  let e = request.state in
  match Session.builtin e role with
  | Some id
    when (Term.global e.core id).Term.definition = Term.Primitive operation
         && Intrinsic_request.has_type request id
              (Signature_terms.arrow source target) ->
      id
  | _ ->
      fail request (request.name ^ " needs the checked " ^ label ^ " conversion")

(* [(x y : source) → convert x ≡ convert y → x ≡ y] *)
let define request injectivity =
  let var, zero, apply = Signature_terms.(var, zero, apply) in
  let arrow = Signature_terms.arrow in
  let conversion = conversion request injectivity in
  let id = checked_conversion request conversion in
  let equality, refl = Intrinsic_request.identity request in
  let equal carrier left right =
    apply (Term.Def equality) [ zero; carrier; left; right ]
  in
  let convert argument = apply (Term.Def id) [ argument ] in
  Intrinsic_request.install request
    (arrow conversion.source @@ arrow conversion.source
    @@ arrow (equal conversion.target (convert (var 1)) (convert (var 0)))
    @@ equal conversion.source (var 2) (var 1))
    (Term.Conversion_injective (injectivity, refl))
