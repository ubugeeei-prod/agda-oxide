let primitive e token name expected =
  let builtin_id name =
    match Session.builtin e name with
    | Some id -> id
    | None -> Session.fail e token ("primitive needs the " ^ name ^ " builtin")
  in
  let known name = Core.Def (builtin_id name) in
  let bool () =
    ignore (builtin_id "TRUE");
    ignore (builtin_id "FALSE");
    known "BOOL"
  in
  let arrow domain codomain = Core.Pi (Core.explicit "", domain, codomain) in
  let validate expected_type definition =
    if
      not
        (Core.convertible e.Session.core 0 expected
           (Core.eval e.core [] expected_type))
    then Session.fail e token (name ^ " does not have the type of the primitive");
    Core.Primitive definition
  in
  let operation kind type_ = validate type_ (Core.Text_operation kind) in
  let property property =
    operation (Core.Char_property property) (arrow (known "CHAR") (bool ()))
  in
  let char_case kind =
    let char = known "CHAR" in
    operation kind (arrow char char)
  in
  let hidden name domain body =
    Core.Pi
      ( { (Core.explicit name) with Core.visibility = Core.Implicit },
        domain,
        body )
  in
  let level = Core.Def Core.level_type in
  let set index = Core.Sort (Core.Universe (Core.Var index)) in
  let quantify_item body = hidden "a" level (hidden "A" (set 0) body) in
  let has_type id type_ =
    Core.convertible e.core 0 (Core.global e.core id).Core.type_value
      (Core.eval e.core [] type_)
  in
  (* [element_container] checked the datatype and both constructor types at
     binding time. Specialize the optional level argument to zero. *)
  let container name fields element =
    let data = builtin_id name in
    let info = Core.datatype_info e.core data in
    let malformed () =
      Session.fail e token ("primitive needs the standard " ^ name ^ " shape")
    in
    match info.Core.constructors with
    | [| first; second |] when info.indices = 0 && not info.record ->
        let absent, present =
          if (Core.constructor_info e.core first).Core.fields = 0 then
            (first, second)
          else (second, first)
        in
        if
          (Core.constructor_info e.core absent).Core.fields <> 0
          || (Core.constructor_info e.core present).Core.fields <> fields
        then malformed ();
        let head =
          match info.parameters with
          | 1 -> Core.Def data
          | 2 -> Core.App (Core.Def data, Core.Def Core.level_zero)
          | _ -> malformed ()
        in
        (absent, present, Core.App (head, element))
    | _ -> malformed ()
  in
  let char_list () =
    let nil, cons, chars = container "LIST" 2 (known "CHAR") in
    ({ Core.nil; Core.cons }, chars)
  in
  let optional () =
    let none, some, _ = container "MAYBE" 1 (known "FLOAT") in
    { Core.none; Core.some }
  in
  let injective conversion =
    let label, conversion_key, operation, source, target =
      match conversion with
      | Core.Word_to_nat_injective ->
          ( "Word64",
            "WORD64TONAT",
            Core.Word_operation Core.Word_to_nat,
            known "WORD64",
            known "NATURAL" )
      | Core.Char_to_nat_injective ->
          ( "Char",
            "CHARTONAT",
            Core.Text_operation Core.Char_to_nat,
            known "CHAR",
            known "NATURAL" )
      | Core.String_to_list_injective ->
          let constructors, chars = char_list () in
          ( "String-to-List",
            "STRINGTOLIST",
            Core.Text_operation (Core.String_to_list constructors),
            known "STRING",
            chars )
      | Core.String_from_list_injective ->
          let constructors, chars = char_list () in
          ( "List-to-String",
            "STRINGFROMLIST",
            Core.Text_operation (Core.String_from_list constructors),
            chars,
            known "STRING" )
      | Core.Float_to_word_injective ->
          let maybe =
            Core.App
              ( Core.App (known "MAYBE", Core.Def Core.level_zero),
                known "WORD64" )
          in
          ( "Float",
            "primFloatToWord64",
            Core.Float_operation (Core.Float_to_word (optional ())),
            known "FLOAT",
            maybe )
      | Core.Meta_to_nat_injective ->
          ( "Meta",
            "primMetaToNat",
            Core.Unevaluated,
            known "AGDAMETA",
            known "NATURAL" )
      | Core.Name_to_words_injective ->
          let sigma = known "SIGMA" and zero = Core.Def Core.level_zero in
          let word = known "WORD64" in
          ( "Name",
            "primQNameToWord64s",
            Core.Unevaluated,
            known "QNAME",
            Core.App
              ( Core.App (Core.App (Core.App (sigma, zero), zero), word),
                Core.Lam (Core.explicit "_", word) ) )
    in
    let conversion_id =
      match Session.builtin e conversion_key with
      | Some id
        when (Core.global e.core id).Core.definition = Core.Primitive operation
             && has_type id (arrow source target) ->
          id
      | _ ->
          Session.fail e token
            (name ^ " needs the checked " ^ label ^ " conversion")
    in
    let equality, refl = Builtin_signatures.primitive_identity e token name in
    let eq carrier left right =
      let apply argument function_ = Core.App (function_, argument) in
      Core.Def equality
      |> apply (Core.Def Core.level_zero)
      |> apply carrier |> apply left |> apply right
    in
    let convert index = Core.App (Core.Def conversion_id, Core.Var index) in
    let evidence = eq target (convert 1) (convert 0) in
    let result = eq source (Core.Var 2) (Core.Var 1) in
    validate
      (arrow source (arrow source (arrow evidence result)))
      (Core.Conversion_injective (conversion, refl))
  in
  let sigma_pair () =
    let sigma = builtin_id "SIGMA" in
    let info = Core.datatype_info e.core sigma in
    let product a b item family =
      Core.App
        (Core.App (Core.App (Core.App (Core.Def sigma, a), b), item), family)
    in
    let constructor_type =
      hidden "a" level
        (hidden "b" level
           (hidden "A" (set 1)
              (hidden "B"
                 (arrow (Core.Var 0) (set 2))
                 (arrow (Core.Var 1)
                    (arrow
                       (Core.App (Core.Var 1, Core.Var 0))
                       (product (Core.Var 5) (Core.Var 4) (Core.Var 3)
                          (Core.Var 2)))))))
    in
    let pair =
      match info.Core.constructors with
      | [| pair |]
        when info.record && info.parameters = 4 && info.indices = 0
             && (Core.constructor_info e.core pair).Core.fields = 2
             && has_type pair constructor_type ->
          pair
      | _ -> Session.fail e token "primitive needs the standard SIGMA shape"
    in
    (pair, product)
  in
  let uncons_type () =
    let pair, product = sigma_pair () in
    let zero = Core.Def Core.level_zero and string = known "STRING" in
    let payload =
      product zero zero (known "CHAR") (Core.Lam (Core.explicit "", string))
    in
    let nothing, just, result = container "MAYBE" 1 payload in
    ({ Core.nothing; Core.just; Core.pair }, arrow string result)
  in
  let reduction () =
    let reduce op = Core.Float_operation op in
    let comparison op =
      ignore (bool ());
      reduce op
    in
    let integers () =
      {
        Core.pos = builtin_id "INTEGERPOS";
        Core.negsuc = builtin_id "INTEGERNEGSUC";
      }
    in
    let round mode =
      reduce (Core.Float_round (mode, integers (), optional ()))
    in
    match name with
    | "primQNameFixity" ->
        Core.Name_operation
          (Core.Name_fixity
             {
               make = builtin_id "FIXITYFIXITY";
               left_assoc = builtin_id "ASSOCLEFT";
               right_assoc = builtin_id "ASSOCRIGHT";
               non_assoc = builtin_id "ASSOCNON";
               related = builtin_id "PRECRELATED";
               unrelated = builtin_id "PRECUNRELATED";
             })
    | "primFloatEquality" -> comparison Core.Float_equal
    | "primFloatLess" -> comparison Core.Float_less
    | "primFloatInequality" -> comparison Core.Float_le
    | "primFloatIsInfinite" -> comparison Core.Float_infinite
    | "primFloatIsNaN" -> comparison Core.Float_nan
    | "primFloatIsNegativeZero" -> comparison Core.Float_negative_zero
    | "primFloatIsSafeInteger" -> comparison Core.Float_safe_integer
    | "primFloatPlus" -> reduce Core.Float_add
    | "primFloatMinus" -> reduce Core.Float_sub
    | "primFloatTimes" -> reduce Core.Float_mul
    | "primFloatDiv" -> reduce Core.Float_div
    | "primFloatNegate" -> reduce Core.Float_negate
    | "primFloatSqrt" -> reduce Core.Float_sqrt
    | "primFloatExp" -> reduce (Core.Float_function Core.Exp)
    | "primFloatLog" -> reduce (Core.Float_function Core.Log)
    | "primFloatSin" -> reduce (Core.Float_function Core.Sin)
    | "primFloatCos" -> reduce (Core.Float_function Core.Cos)
    | "primFloatTan" -> reduce (Core.Float_function Core.Tan)
    | "primFloatASin" -> reduce (Core.Float_function Core.Asin)
    | "primFloatACos" -> reduce (Core.Float_function Core.Acos)
    | "primFloatATan" -> reduce (Core.Float_function Core.Atan)
    | "primFloatSinh" -> reduce (Core.Float_function Core.Sinh)
    | "primFloatCosh" -> reduce (Core.Float_function Core.Cosh)
    | "primFloatTanh" -> reduce (Core.Float_function Core.Tanh)
    | "primFloatASinh" -> reduce (Core.Float_function Core.Asinh)
    | "primFloatACosh" -> reduce (Core.Float_function Core.Acosh)
    | "primFloatATanh" -> reduce (Core.Float_function Core.Atanh)
    | "primFloatPow" -> reduce (Core.Float_binary Core.Pow)
    | "primFloatATan2" -> reduce (Core.Float_binary Core.Atan2)
    | "primNatToFloat" -> reduce Core.Float_from_nat
    | "primIntToFloat" -> reduce (Core.Float_from_int (integers ()))
    | "primFloatToWord64" -> reduce (Core.Float_to_word (optional ()))
    | "primFloatRound" -> round Core.Nearest_even
    | "primFloatFloor" -> round Core.Floor
    | "primFloatCeiling" -> round Core.Ceiling
    | "primFloatDecode" ->
        reduce
          (Core.Float_decode (integers (), optional (), fst (sigma_pair ())))
    | "primFloatEncode" -> reduce (Core.Float_encode (integers (), optional ()))
    | "primFloatToRatio" ->
        reduce (Core.Float_to_ratio (integers (), fst (sigma_pair ())))
    | _ -> Core.Unevaluated
  in
  match name with
  | "primIMin" | "primIMax" ->
      let interval = known "INTERVAL" in
      validate
        (arrow interval (arrow interval interval))
        (if name = "primIMin" then Core.Interval_min else Core.Interval_max)
  | "primINeg" ->
      let interval = known "INTERVAL" in
      let names : Core.interval_names =
        {
          Core.zero = builtin_id "IZERO";
          Core.one = builtin_id "IONE";
          Core.min = builtin_id "primIMin";
          Core.max = builtin_id "primIMax";
        }
      in
      validate (arrow interval interval) (Core.Interval_negation names)
  | "primCharType" | "primStringType" ->
      validate (Core.Sort (Core.Universe (Core.Def Core.level_zero)))
        (Core.Text_type
           (if name = "primCharType" then Core.Character_type
            else Core.String_type))
  | "primWord64Type" ->
      validate (Core.Sort (Core.Universe (Core.Def Core.level_zero)))
        Core.Word_type
  | "primWord64ToNat" ->
      validate
        (arrow (known "WORD64") (known "NATURAL"))
        (Core.Word_operation Core.Word_to_nat)
  | "primWord64FromNat" ->
      validate
        (arrow (known "NATURAL") (known "WORD64"))
        (Core.Word_operation Core.Word_from_nat)
  | "primWord64ToNatInjective" -> injective Core.Word_to_nat_injective
  | "primCharToNat" ->
      operation Core.Char_to_nat (arrow (known "CHAR") (known "NATURAL"))
  | "primCharToNatInjective" -> injective Core.Char_to_nat_injective
  | "primNatToChar" ->
      operation Core.Nat_to_char (arrow (known "NATURAL") (known "CHAR"))
  | "primCharEquality" ->
      let char = known "CHAR" in
      operation Core.Char_equal (arrow char (arrow char (bool ())))
  | "primIsLower" -> property Core.Lower
  | "primIsDigit" -> property Core.Digit
  | "primIsAlpha" -> property Core.Alpha
  | "primIsSpace" -> property Core.Space
  | "primIsAscii" -> property Core.Ascii
  | "primIsLatin1" -> property Core.Latin1
  | "primIsPrint" -> property Core.Print
  | "primIsHexDigit" -> property Core.Hex_digit
  | "primToUpper" -> char_case Core.Char_upper
  | "primToLower" -> char_case Core.Char_lower
  | "primShowChar" ->
      operation Core.Show_char (arrow (known "CHAR") (known "STRING"))
  | "primShowString" ->
      let string = known "STRING" in
      operation Core.Show_string (arrow string string)
  | "primStringToList" ->
      let constructors, chars = char_list () in
      operation (Core.String_to_list constructors)
        (arrow (known "STRING") chars)
  | "primStringToListInjective" -> injective Core.String_to_list_injective
  | "primStringFromList" ->
      let constructors, chars = char_list () in
      operation (Core.String_from_list constructors)
        (arrow chars (known "STRING"))
  | "primStringFromListInjective" -> injective Core.String_from_list_injective
  | "primFloatToWord64Injective" -> injective Core.Float_to_word_injective
  | "primMetaToNatInjective" -> injective Core.Meta_to_nat_injective
  | "primQNameToWord64sInjective" -> injective Core.Name_to_words_injective
  | "primEraseEquality" ->
      if Options.without_k e.options then (
        if Options.safe e.options then
          Session.fail_warning e token SafeFlagWithoutKFlagPrimEraseEquality
            "Cannot use primEraseEquality with safe and without-K flags.";
        Session.warn e token WithoutKFlagPrimEraseEquality
          "Using primEraseEquality with the without-K flag is inconsistent.");
      let equality, refl = Builtin_signatures.primitive_identity e token name in
      let eq depth =
        List.fold_left
          (fun head index -> Core.App (head, Core.Var index))
          (Core.Def equality)
          [ depth + 3; depth + 2; depth + 1; depth ]
      in
      validate
        (quantify_item
           (hidden "x" (Core.Var 0)
              (hidden "y" (Core.Var 1) (arrow (eq 0) (eq 1)))))
        (Core.Erase_equality refl)
  | "primStringUncons" ->
      let constructors, type_ = uncons_type () in
      operation (Core.String_uncons constructors) type_
  | "primStringAppend" ->
      let string = known "STRING" in
      operation Core.String_append (arrow string (arrow string string))
  | "primStringEquality" ->
      let string = known "STRING" in
      operation Core.String_equal (arrow string (arrow string (bool ())))
  | "primShowNat" ->
      operation Core.Show_nat (arrow (known "NATURAL") (known "STRING"))
  | "primShowInteger" ->
      let positive = builtin_id "INTEGERPOS" in
      let negative = builtin_id "INTEGERNEGSUC" in
      operation
        (Core.Show_int { positive; negative })
        (arrow (known "INTEGER") (known "STRING"))
  | "primQNameEquality" | "primQNameLess" ->
      let name_type = known "QNAME" in
      validate
        (arrow name_type (arrow name_type (bool ())))
        (Core.Name_operation
           (if name = "primQNameEquality" then Core.Name_equal
            else Core.Name_less))
  | "primShowQName" ->
      validate
        (arrow (known "QNAME") (known "STRING"))
        (Core.Name_operation Core.Show_name)
  | "primSubOut" ->
      (* Only the embedded Agda.Builtin.Cubical.Sub declares it. *)
      if not (String.equal e.qualifier "Agda.Builtin.Cubical.Sub") then
        Session.fail e token
          (name ^ " is declared only by Agda.Builtin.Cubical.Sub");
      Core.Primitive (Core.Sub_out (builtin_id "SUBIN"))
  | "prim^glueU" | "prim^unglueU" | "primFaceForall" | "primGlue" | "prim^glue"
  | "prim^unglue" ->
      Builtin_signatures.require_embedded e token name
        (match name with
        | "primGlue" | "prim^glue" | "prim^unglue" ->
            "Agda.Builtin.Cubical.Glue"
        | _ -> "Agda.Builtin.Cubical.HCompU");
      let transport = builtin_id "primTransp" in
      let names =
        match (Core.global e.core transport).Core.definition with
        | Core.Primitive (Core.Kan (Core.Transport, names)) -> names
        | _ -> Session.fail e token "expected the cubical transport primitive"
      in
      let operation =
        match name with
        | "prim^glueU" -> Core.Glue_universe transport
        | "primGlue" -> (
            let sigma = Core.datatype_info e.core (builtin_id "SIGMA") in
            let proof =
              match Scope.find e.scope "isEquiv" with
              | Some { entity = Session.Global { id; _ }; _ } -> (
                  match Session.datatype_of e id with
                  | Some
                      { Core.record = true; Core.projections = [| proof |]; _ }
                    ->
                      proof
                  | _ -> Session.fail e token "expected the isEquiv record")
              | _ -> Session.fail e token "missing isEquiv for primGlue"
            in
            match sigma.Core.projections with
            | [| fst; snd |] ->
                Core.Glue_type
                  {
                    Core.equiv_fun = builtin_id "EQUIVFUN";
                    Core.fst;
                    Core.snd;
                    Core.proof;
                  }
            | _ ->
                Session.fail e token "primGlue needs the standard SIGMA shape")
        | "prim^glue" -> Core.Glue (builtin_id "EQUIVFUN")
        | "prim^unglue" ->
            Core.Unglue
              {
                equiv_fun = builtin_id "EQUIVFUN";
                glue = builtin_id "prim^glue";
              }
        | "prim^unglueU" ->
            Core.Unglue_universe { transport; glue = builtin_id "prim^glueU" }
        | _ -> Core.Face_forall
      in
      Core.Primitive (Core.Kan (operation, names))
  | "primPOr" | "primTransp" | "primHComp" | "primComp" ->
      (* Only the embedded Agda.Primitive.Cubical declares these, with
         upstream's types. *)
      ignore (builtin_id "ISONE");
      if not (String.equal e.qualifier "Agda.Primitive.Cubical") then
        Session.fail e token
          (name ^ " is declared only by Agda.Primitive.Cubical");
      let endpoints : Core.interval_names =
        {
          Core.zero = builtin_id "IZERO";
          Core.one = builtin_id "IONE";
          Core.min = builtin_id "primIMin";
          Core.max = builtin_id "primIMax";
        }
      in
      let names () =
        {
          Core.interval = builtin_id "INTERVAL";
          Core.endpoints;
          Core.negation = builtin_id "primINeg";
        }
      in
      Core.Primitive
        (match name with
        | "primPOr" -> Core.Partial_union endpoints
        | "primTransp" -> Core.Kan (Core.Transport, names ())
        | "primHComp" -> Core.Kan (Core.Homogeneous_composition, names ())
        | _ ->
            (* [primComp] reduces to [primHComp] and [primTransp], which
               Agda.Primitive.Cubical declares after it. Its applications
               stay stuck until [complete_composition] names them. *)
            Core.Unevaluated)
  | _ -> (
      match Builtin_signatures.builtin_signature e token name with
      | Some type_ -> validate type_ (reduction ())
      | None -> Builtin_signatures.strict_primitive e token name expected)

(* Once Agda.Primitive.Cubical has declared [primTransp] and then
   [primHComp] as [composition], [primComp] reduces to them. *)
let complete_composition e names ~composition =
  match (Session.builtin e "primComp", Session.builtin e "primTransp") with
  | Some id, Some transport ->
      (Core.global e.Session.core id).Core.definition <-
        Core.Primitive
          (Core.Kan (Core.Composition { transport; composition }, names))
  | _ -> ()
