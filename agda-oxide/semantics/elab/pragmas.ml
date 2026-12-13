open Core
open Session

let pragma_body e token =
  let text = text e token in
  if String.length text < 6 || not (String.ends_with ~suffix:"#-}" text) then
    fail e token "malformed pragma";
  String.sub text 3 (String.length text - 6)

let pragma_words body =
  body
  |> String.map (function '\n' | '\r' | '\t' -> ' ' | c -> c)
  |> String.split_on_char ' '
  |> List.filter (fun word -> word <> "")

(* A function bound to an arithmetic builtin computes on literals by the
   kernel's own arithmetic. That agrees with its clauses only if they define
   the same function, so the binding is refused unless the function has the
   builtin's type and satisfies its defining equations on open terms. The
   equations cover every constructor form and recurse structurally, so they
   determine the function on all numerals. *)
let verify_builtin e token kind id =
  let core = e.core in
  let need name =
    match builtin e name with
    | Some id -> id
    | None -> fail e token ("this builtin needs the builtin " ^ name ^ " first")
  in
  let nat = need "NATURAL" in
  let zero = Core.eval core [] (Con (need "ZERO")) in
  let suc value =
    Core.apply core (Core.eval core [] (Con (need "SUC"))) value
  in
  let call id arguments =
    List.fold_left (Core.apply core) (Core.eval core [] (Def id)) arguments
  in
  let f left right = call id [ left; right ] in
  let m = VRigid (0, []) and n = VRigid (1, []) in
  let same = Core.convertible core 2 in
  (* The equations are built only once the type is known to fit: applying a
     function of another type to two arguments need not make sense. *)
  let check result satisfies_equations =
    let type_ =
      Pi
        (Core.explicit "_", Def nat, Pi (Core.explicit "_", Def nat, Def result))
    in
    if
      not
        (Core.convertible core 0 (Core.global core id).type_value
           (Core.eval core [] type_))
    then fail e token "this function does not have the type of the builtin";
    if not (satisfies_equations ()) then
      fail e token
        "this function does not satisfy the defining equations of the builtin"
  in
  let boolean name = Core.eval core [] (Con (need name)) in
  match kind with
  | Nat_plus ->
      check nat (fun () ->
          (same (f zero n) n && same (f (suc m) n) (suc (f m n)))
          || (same (f m zero) m && same (f m (suc n)) (suc (f m n))))
  | Nat_minus ->
      check nat (fun () ->
          (* If the second argument is blocked by matching on the first,
             checking the two constructor forms establishes the same base. *)
          (same (f n zero) n
          || (same (f zero zero) zero && same (f (suc n) zero) (suc n)))
          && same (f zero (suc m)) zero
          && same (f (suc n) (suc m)) (f n m))
  | Nat_times ->
      let plus = need "NATPLUS" in
      let step result summand smaller =
        same result (call plus [ summand; smaller ])
        || same result (call plus [ smaller; summand ])
      in
      check nat (fun () ->
          (same (f zero n) zero && step (f (suc m) n) n (f m n))
          || (same (f m zero) zero && step (f m (suc n)) m (f m n)))
  | Nat_equal ->
      let true_ = boolean "TRUE" and false_ = boolean "FALSE" in
      check (need "BOOL") (fun () ->
          same (f zero zero) true_
          && same (f zero (suc n)) false_
          && same (f (suc m) zero) false_
          && same (f (suc m) (suc n)) (f m n))
  | Nat_less ->
      let true_ = boolean "TRUE" and false_ = boolean "FALSE" in
      check (need "BOOL") (fun () ->
          same (f zero zero) false_
          && same (f (suc m) zero) false_
          && same (f zero (suc n)) true_
          && same (f (suc m) (suc n)) (f m n))
  | Nat_div_helper | Nat_mod_helper ->
      (* On four literals the kernel divides instead of running the clauses. *)
      let k = VRigid (0, []) and m = VRigid (1, []) in
      let n = VRigid (2, []) and j = VRigid (3, []) in
      let g k m n j = call id [ k; m; n; j ] in
      let arrow codomain = Pi (Core.explicit "_", Def nat, codomain) in
      if
        not
          (Core.convertible core 0 (Core.global core id).type_value
             (Core.eval core [] (arrow (arrow (arrow (arrow (Def nat)))))))
      then fail e token "this function does not have the type of the builtin";
      let equations =
        if kind = Nat_div_helper then
          [
            (g k m zero j, k);
            (g k m (suc n) zero, g (suc k) m n m);
            (g k m (suc n) (suc j), g k m n j);
          ]
        else
          [
            (g k m zero j, k);
            (g k m (suc n) zero, g zero m n m);
            (g k m (suc n) (suc j), g (suc k) m n j);
          ]
      in
      List.iter
        (fun (left, right) ->
          if not (Core.convertible core 4 left right) then
            fail e token
              "this function does not satisfy the defining equations of the \
               builtin")
        equations

let primitive_identity e token name =
  match (builtin e "EQUALITY", standard_equality e) with
  | None, _ -> fail e token (name ^ " needs the EQUALITY builtin")
  | Some _, None -> fail e token (name ^ " needs the standard equality type")
  | Some _, Some identity -> identity

(* Primitive declarations install kernel operations only after checking their
   complete dependent types. *)
let strict_primitive e token name type_ =
  let core = e.core in
  let level = Def level_type in
  let set index = Sort (Universe (Var index)) in
  let hidden name domain body =
    Pi ({ (explicit name) with visibility = Implicit }, domain, body)
  in
  let explicit_pi name domain body = Pi (explicit name, domain, body) in
  let apply fn arguments =
    List.fold_left (fun fn argument -> App (fn, argument)) fn arguments
  in
  let has_type actual expected =
    Core.convertible core 0 actual (Core.eval core [] expected)
  in
  let dependent_function result =
    hidden "a" level
      (hidden "b" level
         (hidden "A" (set 1)
            (hidden "B"
               (explicit_pi "y" (Var 0) (set 2))
               (explicit_pi "x" (Var 1)
                  (explicit_pi "f"
                     (explicit_pi "y" (Var 2) (App (Var 2, Var 0)))
                     result)))))
  in
  let result = App (Var 2, Var 1) in
  let strict, expected =
    match name with
    | "primForce" -> (Force, dependent_function result)
    | "primForceLemma" ->
        let force =
          match Scope.find e.scope "primForce" with
          | Some
              {
                entity =
                  Global { id; prefix = 0; parameters = 0; reexported = false };
                _;
              }
            when (Core.global core id).definition = Primitive (Strict Force) ->
              Def id
          | _ -> fail e token "primForceLemma needs primForce in scope"
        in
        let equality, refl = primitive_identity e token name in
        let lhs = apply force [ Var 5; Var 4; Var 3; Var 2; Var 1; Var 0 ] in
        let rhs = App (Var 0, Var 1) in
        ( Force_lemma refl,
          dependent_function (apply (Def equality) [ Var 4; result; lhs; rhs ])
        )
    | _ -> unsupported e token ("primitive " ^ name)
  in
  if not (has_type type_ expected) then
    fail e token (name ^ " does not have the type of the primitive");
  Primitive (Strict strict)

(* Signatures of floating-point and reflection primitives, including the
   ones which stay neutral during evaluation. *)
let builtin_signature e token name =
  let known name =
    match builtin e name with
    | Some id -> Def id
    | None -> fail e token ("primitive needs the " ^ name ^ " builtin")
  in
  let arrow domain codomain = Pi (Core.explicit "", domain, codomain) in
  let zero = Def Core.level_zero in
  let maybe item = App (App (known "MAYBE", zero), item) in
  let pair first second =
    App
      ( App (App (App (known "SIGMA", zero), zero), first),
        Lam (Core.explicit "_", second) )
  in
  let integer () = known "INTEGER" in
  let float_function name =
    let float = known "FLOAT" in
    let unary result = arrow float result
    and binary result = arrow float (arrow float result) in
    match name with
    | "primFloatInequality" | "primFloatEquality" | "primFloatLess" ->
        Some (binary (known "BOOL"))
    | "primFloatIsInfinite" | "primFloatIsNaN" | "primFloatIsNegativeZero"
    | "primFloatIsSafeInteger" ->
        Some (unary (known "BOOL"))
    | "primFloatToWord64" -> Some (unary (maybe (known "WORD64")))
    | "primNatToFloat" -> Some (arrow (known "NATURAL") float)
    | "primIntToFloat" -> Some (arrow (integer ()) float)
    | "primFloatRound" | "primFloatFloor" | "primFloatCeiling" ->
        Some (unary (maybe (integer ())))
    | "primFloatToRatio" -> Some (unary (pair (integer ()) (integer ())))
    | "primRatioToFloat" -> Some (arrow (integer ()) (arrow (integer ()) float))
    | "primFloatDecode" -> Some (unary (maybe (pair (integer ()) (integer ()))))
    | "primFloatEncode" ->
        Some (arrow (integer ()) (arrow (integer ()) (maybe float)))
    | "primShowFloat" -> Some (unary (known "STRING"))
    | "primFloatPlus" | "primFloatMinus" | "primFloatTimes" | "primFloatDiv"
    | "primFloatPow" | "primFloatATan2" ->
        Some (binary float)
    | _ -> Some (unary float)
  in
  match name with
  | "primFloatInequality" | "primFloatEquality" | "primFloatLess"
  | "primFloatIsInfinite" | "primFloatIsNaN" | "primFloatIsNegativeZero"
  | "primFloatIsSafeInteger" | "primFloatToWord64" | "primNatToFloat"
  | "primIntToFloat" | "primFloatRound" | "primFloatFloor" | "primFloatCeiling"
  | "primFloatToRatio" | "primRatioToFloat" | "primFloatDecode"
  | "primFloatEncode" | "primShowFloat" | "primFloatPlus" | "primFloatMinus"
  | "primFloatTimes" | "primFloatDiv" | "primFloatPow" | "primFloatATan2"
  | "primFloatNegate" | "primFloatSqrt" | "primFloatExp" | "primFloatLog"
  | "primFloatSin" | "primFloatCos" | "primFloatTan" | "primFloatASin"
  | "primFloatACos" | "primFloatATan" | "primFloatSinh" | "primFloatCosh"
  | "primFloatTanh" | "primFloatASinh" | "primFloatACosh" | "primFloatATanh" ->
      float_function name
  | "primQNameFixity" -> Some (arrow (known "QNAME") (known "FIXITY"))
  | "primQNameToWord64s" ->
      Some (arrow (known "QNAME") (pair (known "WORD64") (known "WORD64")))
  | "primMetaEquality" | "primMetaLess" ->
      let meta = known "AGDAMETA" in
      Some (arrow meta (arrow meta (known "BOOL")))
  | "primShowMeta" -> Some (arrow (known "AGDAMETA") (known "STRING"))
  | "primMetaToNat" -> Some (arrow (known "AGDAMETA") (known "NATURAL"))
  | _ -> None

(* Upstream's types of the Kan operations. Their declarations in
   Agda.Primitive.Cubical leave the type of an unused interval binder open;
   upstream solves it by comparing with these. Only that module can declare
   them. *)
let kan_type e token name =
  let kan = name = "primHComp" || name = "primTransp" || name = "primComp" in
  if kan && not (String.equal e.qualifier "Agda.Primitive.Cubical") then
    fail e token (name ^ " is declared only by Agda.Primitive.Cubical");
  let known name =
    match builtin e name with
    | Some id -> Def id
    | None -> fail e token ("primitive needs the " ^ name ^ " builtin")
  in
  let pi visibility name domain body =
    Pi ({ (Core.explicit name) with visibility }, domain, body)
  in
  let explicit = pi Explicit and implicit = pi Implicit in
  let interval () = known "INTERVAL" in
  let partial level face type_ =
    App (App (App (known "PARTIAL", level), face), type_)
  in
  let family () =
    (* ℓ : I → Level and A : (i : I) → Set (ℓ i). *)
    explicit "A"
      (explicit "i" (interval ()) (Sort (Universe (App (Var 1, Var 0)))))
  in
  match name with
  | "primHComp" ->
      Some
        (implicit "ℓ" (Def Core.level_type)
           (implicit "A" (Sort (Universe (Var 0)))
              (implicit "φ" (interval ())
                 (explicit "u"
                    (explicit "i" (interval ())
                       (partial (Var 3) (Var 1) (Var 2)))
                    (explicit "a" (Var 2) (Var 3))))))
  | "primTransp" ->
      Some
        (implicit "ℓ"
           (explicit "_" (interval ()) (Def Core.level_type))
           (family ()
              (explicit "φ" (interval ())
                 (explicit "a"
                    (App (Var 1, known "IZERO"))
                    (App (Var 2, known "IONE"))))))
  | "primComp" ->
      Some
        (implicit "ℓ"
           (explicit "_" (interval ()) (Def Core.level_type))
           (family ()
              (implicit "φ" (interval ())
                 (explicit "u"
                    (explicit "i" (interval ())
                       (partial
                          (App (Var 3, Var 0))
                          (Var 1)
                          (App (Var 2, Var 0))))
                    (explicit "a"
                       (App (Var 2, known "IZERO"))
                       (App (Var 3, known "IONE")))))))
  | _ -> None

let require_embedded e token name module_name =
  match Library.find module_name with
  | Some source
    when String.equal e.qualifier module_name
         && String.equal source (Source.bytes (Lex.source e.tokens)) ->
      ()
  | _ -> fail e token (name ^ " is declared only by " ^ module_name)

let primitive e token name expected =
  let builtin_id name =
    match builtin e name with
    | Some id -> id
    | None -> fail e token ("primitive needs the " ^ name ^ " builtin")
  in
  let known name = Def (builtin_id name) in
  let bool () =
    ignore (builtin_id "TRUE");
    ignore (builtin_id "FALSE");
    known "BOOL"
  in
  let arrow domain codomain = Pi (Core.explicit "", domain, codomain) in
  let validate expected_type definition =
    if
      not
        (Core.convertible e.core 0 expected (Core.eval e.core [] expected_type))
    then fail e token (name ^ " does not have the type of the primitive");
    Primitive definition
  in
  let operation kind type_ = validate type_ (Text_operation kind) in
  let property property =
    operation (Char_property property) (arrow (known "CHAR") (bool ()))
  in
  let char_case kind =
    let char = known "CHAR" in
    operation kind (arrow char char)
  in
  let hidden name domain body =
    Pi ({ (Core.explicit name) with visibility = Implicit }, domain, body)
  in
  let level = Def Core.level_type in
  let set index = Sort (Universe (Var index)) in
  let quantify_item body = hidden "a" level (hidden "A" (set 0) body) in
  let has_type id type_ =
    Core.convertible e.core 0 (Core.global e.core id).type_value
      (Core.eval e.core [] type_)
  in
  (* [element_container] checked the datatype and both constructor types at
     binding time. Specialize the optional level argument to zero. *)
  let container name fields element =
    let data = builtin_id name in
    let info = Core.datatype_info e.core data in
    let malformed () =
      fail e token ("primitive needs the standard " ^ name ^ " shape")
    in
    match info.constructors with
    | [| first; second |] when info.indices = 0 && not info.record ->
        let absent, present =
          if (Core.constructor_info e.core first).fields = 0 then (first, second)
          else (second, first)
        in
        if
          (Core.constructor_info e.core absent).fields <> 0
          || (Core.constructor_info e.core present).fields <> fields
        then malformed ();
        let head =
          match info.parameters with
          | 1 -> Def data
          | 2 -> App (Def data, Def Core.level_zero)
          | _ -> malformed ()
        in
        (absent, present, App (head, element))
    | _ -> malformed ()
  in
  let char_list () =
    let nil, cons, chars = container "LIST" 2 (known "CHAR") in
    ({ nil; cons }, chars)
  in
  let optional () =
    let none, some, _ = container "MAYBE" 1 (known "FLOAT") in
    { none; some }
  in
  let injective conversion =
    let label, conversion_key, operation, source, target =
      match conversion with
      | Word_to_nat_injective ->
          ( "Word64",
            "WORD64TONAT",
            Word_operation Word_to_nat,
            known "WORD64",
            known "NATURAL" )
      | Char_to_nat_injective ->
          ( "Char",
            "CHARTONAT",
            Text_operation Char_to_nat,
            known "CHAR",
            known "NATURAL" )
      | String_to_list_injective ->
          let constructors, chars = char_list () in
          ( "String-to-List",
            "STRINGTOLIST",
            Text_operation (String_to_list constructors),
            known "STRING",
            chars )
      | String_from_list_injective ->
          let constructors, chars = char_list () in
          ( "List-to-String",
            "STRINGFROMLIST",
            Text_operation (String_from_list constructors),
            chars,
            known "STRING" )
      | Float_to_word_injective ->
          let maybe =
            App (App (known "MAYBE", Def Core.level_zero), known "WORD64")
          in
          ( "Float",
            "primFloatToWord64",
            Float_operation (Float_to_word (optional ())),
            known "FLOAT",
            maybe )
      | Meta_to_nat_injective ->
          ( "Meta",
            "primMetaToNat",
            Unevaluated,
            known "AGDAMETA",
            known "NATURAL" )
      | Name_to_words_injective ->
          let sigma = known "SIGMA" and zero = Def Core.level_zero in
          let word = known "WORD64" in
          ( "Name",
            "primQNameToWord64s",
            Unevaluated,
            known "QNAME",
            App
              ( App (App (App (sigma, zero), zero), word),
                Lam (Core.explicit "_", word) ) )
    in
    let conversion_id =
      match builtin e conversion_key with
      | Some id
        when (Core.global e.core id).definition = Primitive operation
             && has_type id (arrow source target) ->
          id
      | _ -> fail e token (name ^ " needs the checked " ^ label ^ " conversion")
    in
    let equality, refl = primitive_identity e token name in
    let eq carrier left right =
      let apply argument function_ = App (function_, argument) in
      Def equality
      |> apply (Def Core.level_zero)
      |> apply carrier |> apply left |> apply right
    in
    let convert index = App (Def conversion_id, Var index) in
    let evidence = eq target (convert 1) (convert 0) in
    let result = eq source (Var 2) (Var 1) in
    validate
      (arrow source (arrow source (arrow evidence result)))
      (Conversion_injective (conversion, refl))
  in
  let sigma_pair () =
    let sigma = builtin_id "SIGMA" in
    let info = Core.datatype_info e.core sigma in
    let product a b item family =
      App (App (App (App (Def sigma, a), b), item), family)
    in
    let constructor_type =
      hidden "a" level
        (hidden "b" level
           (hidden "A" (set 1)
              (hidden "B"
                 (arrow (Var 0) (set 2))
                 (arrow (Var 1)
                    (arrow
                       (App (Var 1, Var 0))
                       (product (Var 5) (Var 4) (Var 3) (Var 2)))))))
    in
    let pair =
      match info.constructors with
      | [| pair |]
        when info.record && info.parameters = 4 && info.indices = 0
             && (Core.constructor_info e.core pair).fields = 2
             && has_type pair constructor_type ->
          pair
      | _ -> fail e token "primitive needs the standard SIGMA shape"
    in
    (pair, product)
  in
  let uncons_type () =
    let pair, product = sigma_pair () in
    let zero = Def Core.level_zero and string = known "STRING" in
    let payload =
      product zero zero (known "CHAR") (Lam (Core.explicit "", string))
    in
    let nothing, just, result = container "MAYBE" 1 payload in
    ({ nothing; just; pair }, arrow string result)
  in
  let reduction () =
    let reduce op = Float_operation op in
    let comparison op =
      ignore (bool ());
      reduce op
    in
    let integers () =
      { pos = builtin_id "INTEGERPOS"; negsuc = builtin_id "INTEGERNEGSUC" }
    in
    let round mode = reduce (Float_round (mode, integers (), optional ())) in
    match name with
    | "primQNameFixity" ->
        Name_operation
          (Name_fixity
             {
               make = builtin_id "FIXITYFIXITY";
               left_assoc = builtin_id "ASSOCLEFT";
               right_assoc = builtin_id "ASSOCRIGHT";
               non_assoc = builtin_id "ASSOCNON";
               related = builtin_id "PRECRELATED";
               unrelated = builtin_id "PRECUNRELATED";
             })
    | "primFloatEquality" -> comparison Float_equal
    | "primFloatLess" -> comparison Float_less
    | "primFloatInequality" -> comparison Float_le
    | "primFloatIsInfinite" -> comparison Float_infinite
    | "primFloatIsNaN" -> comparison Float_nan
    | "primFloatIsNegativeZero" -> comparison Float_negative_zero
    | "primFloatIsSafeInteger" -> comparison Float_safe_integer
    | "primFloatPlus" -> reduce Float_add
    | "primFloatMinus" -> reduce Float_sub
    | "primFloatTimes" -> reduce Float_mul
    | "primFloatDiv" -> reduce Float_div
    | "primFloatNegate" -> reduce Float_negate
    | "primFloatSqrt" -> reduce Float_sqrt
    | "primNatToFloat" -> reduce Float_from_nat
    | "primIntToFloat" -> reduce (Float_from_int (integers ()))
    | "primFloatToWord64" -> reduce (Float_to_word (optional ()))
    | "primFloatRound" -> round Nearest_even
    | "primFloatFloor" -> round Floor
    | "primFloatCeiling" -> round Ceiling
    | "primFloatDecode" ->
        reduce (Float_decode (integers (), optional (), fst (sigma_pair ())))
    | "primFloatEncode" -> reduce (Float_encode (integers (), optional ()))
    | "primFloatToRatio" ->
        reduce (Float_to_ratio (integers (), fst (sigma_pair ())))
    | _ -> Unevaluated
  in
  match name with
  | "primIMin" | "primIMax" ->
      let interval = known "INTERVAL" in
      validate
        (arrow interval (arrow interval interval))
        (if name = "primIMin" then Interval_min else Interval_max)
  | "primINeg" ->
      let interval = known "INTERVAL" in
      let names : interval_names =
        {
          zero = builtin_id "IZERO";
          one = builtin_id "IONE";
          min = builtin_id "primIMin";
          max = builtin_id "primIMax";
        }
      in
      validate (arrow interval interval) (Interval_negation names)
  | "primCharType" | "primStringType" ->
      validate (Sort (Universe (Def Core.level_zero)))
        (Text_type
           (if name = "primCharType" then Character_type else String_type))
  | "primWord64Type" ->
      validate (Sort (Universe (Def Core.level_zero))) Word_type
  | "primWord64ToNat" ->
      validate
        (arrow (known "WORD64") (known "NATURAL"))
        (Word_operation Word_to_nat)
  | "primWord64FromNat" ->
      validate
        (arrow (known "NATURAL") (known "WORD64"))
        (Word_operation Word_from_nat)
  | "primWord64ToNatInjective" -> injective Word_to_nat_injective
  | "primCharToNat" ->
      operation Char_to_nat (arrow (known "CHAR") (known "NATURAL"))
  | "primCharToNatInjective" -> injective Char_to_nat_injective
  | "primNatToChar" ->
      operation Nat_to_char (arrow (known "NATURAL") (known "CHAR"))
  | "primCharEquality" ->
      let char = known "CHAR" in
      operation Char_equal (arrow char (arrow char (bool ())))
  | "primIsLower" -> property Lower
  | "primIsDigit" -> property Digit
  | "primIsAlpha" -> property Alpha
  | "primIsSpace" -> property Space
  | "primIsAscii" -> property Ascii
  | "primIsLatin1" -> property Latin1
  | "primIsPrint" -> property Print
  | "primIsHexDigit" -> property Hex_digit
  | "primToUpper" -> char_case Char_upper
  | "primToLower" -> char_case Char_lower
  | "primShowChar" ->
      operation Show_char (arrow (known "CHAR") (known "STRING"))
  | "primShowString" ->
      let string = known "STRING" in
      operation Show_string (arrow string string)
  | "primStringToList" ->
      let constructors, chars = char_list () in
      operation (String_to_list constructors) (arrow (known "STRING") chars)
  | "primStringToListInjective" -> injective String_to_list_injective
  | "primStringFromList" ->
      let constructors, chars = char_list () in
      operation (String_from_list constructors) (arrow chars (known "STRING"))
  | "primStringFromListInjective" -> injective String_from_list_injective
  | "primFloatToWord64Injective" -> injective Float_to_word_injective
  | "primMetaToNatInjective" -> injective Meta_to_nat_injective
  | "primQNameToWord64sInjective" -> injective Name_to_words_injective
  | "primEraseEquality" ->
      if Options.without_k e.options then (
        if Options.safe e.options then
          fail_warning e token SafeFlagWithoutKFlagPrimEraseEquality
            "Cannot use primEraseEquality with safe and without-K flags.";
        warn e token WithoutKFlagPrimEraseEquality
          "Using primEraseEquality with the without-K flag is inconsistent.");
      let equality, refl = primitive_identity e token name in
      let eq depth =
        List.fold_left
          (fun head index -> App (head, Var index))
          (Def equality)
          [ depth + 3; depth + 2; depth + 1; depth ]
      in
      validate
        (quantify_item
           (hidden "x" (Var 0) (hidden "y" (Var 1) (arrow (eq 0) (eq 1)))))
        (Erase_equality refl)
  | "primStringUncons" ->
      let constructors, type_ = uncons_type () in
      operation (String_uncons constructors) type_
  | "primStringAppend" ->
      let string = known "STRING" in
      operation String_append (arrow string (arrow string string))
  | "primStringEquality" ->
      let string = known "STRING" in
      operation String_equal (arrow string (arrow string (bool ())))
  | "primShowNat" ->
      operation Show_nat (arrow (known "NATURAL") (known "STRING"))
  | "primShowInteger" ->
      let positive = builtin_id "INTEGERPOS" in
      let negative = builtin_id "INTEGERNEGSUC" in
      operation
        (Show_int { positive; negative })
        (arrow (known "INTEGER") (known "STRING"))
  | "primQNameEquality" | "primQNameLess" ->
      let name_type = known "QNAME" in
      validate
        (arrow name_type (arrow name_type (bool ())))
        (Name_operation
           (if name = "primQNameEquality" then Name_equal else Name_less))
  | "primShowQName" ->
      validate
        (arrow (known "QNAME") (known "STRING"))
        (Name_operation Show_name)
  | "primSubOut" ->
      (* Only the embedded Agda.Builtin.Cubical.Sub declares it. *)
      if not (String.equal e.qualifier "Agda.Builtin.Cubical.Sub") then
        fail e token (name ^ " is declared only by Agda.Builtin.Cubical.Sub");
      Primitive (Sub_out (builtin_id "SUBIN"))
  | "prim^glueU" | "prim^unglueU" | "primFaceForall" | "primGlue" | "prim^glue"
  | "prim^unglue" ->
      require_embedded e token name
        (match name with
        | "primGlue" | "prim^glue" | "prim^unglue" ->
            "Agda.Builtin.Cubical.Glue"
        | _ -> "Agda.Builtin.Cubical.HCompU");
      let transport = builtin_id "primTransp" in
      let names =
        match (Core.global e.core transport).definition with
        | Primitive (Kan (Transport, names)) -> names
        | _ -> fail e token "expected the cubical transport primitive"
      in
      let operation =
        match name with
        | "prim^glueU" -> Glue_universe transport
        | "primGlue" -> (
            let sigma = Core.datatype_info e.core (builtin_id "SIGMA") in
            let proof =
              match Scope.find e.scope "isEquiv" with
              | Some { entity = Global { id; _ }; _ } -> (
                  match datatype_of e id with
                  | Some { record = true; projections = [| proof |]; _ } ->
                      proof
                  | _ -> fail e token "expected the isEquiv record")
              | _ -> fail e token "missing isEquiv for primGlue"
            in
            match sigma.projections with
            | [| fst; snd |] ->
                Glue_type { equiv_fun = builtin_id "EQUIVFUN"; fst; snd; proof }
            | _ -> fail e token "primGlue needs the standard SIGMA shape")
        | "prim^glue" -> Glue (builtin_id "EQUIVFUN")
        | "prim^unglue" ->
            Unglue
              {
                equiv_fun = builtin_id "EQUIVFUN";
                glue = builtin_id "prim^glue";
              }
        | "prim^unglueU" ->
            Unglue_universe { transport; glue = builtin_id "prim^glueU" }
        | _ -> Face_forall
      in
      Primitive (Kan (operation, names))
  | "primPOr" | "primTransp" | "primHComp" | "primComp" ->
      (* Only the embedded Agda.Primitive.Cubical declares these, with
         upstream's types. *)
      ignore (builtin_id "ISONE");
      if not (String.equal e.qualifier "Agda.Primitive.Cubical") then
        fail e token (name ^ " is declared only by Agda.Primitive.Cubical");
      let endpoints : interval_names =
        {
          zero = builtin_id "IZERO";
          one = builtin_id "IONE";
          min = builtin_id "primIMin";
          max = builtin_id "primIMax";
        }
      in
      let names () =
        {
          interval = builtin_id "INTERVAL";
          endpoints;
          negation = builtin_id "primINeg";
        }
      in
      Primitive
        (match name with
        | "primPOr" -> Partial_union endpoints
        | "primTransp" -> Kan (Transport, names ())
        | "primHComp" -> Kan (Homogeneous_composition, names ())
        | _ ->
            (* [primComp] reduces to [primHComp] and [primTransp], which
               Agda.Primitive.Cubical declares after it. Its applications
               stay stuck until [complete_composition] names them. *)
            Unevaluated)
  | _ -> (
      match builtin_signature e token name with
      | Some type_ -> validate type_ (reduction ())
      | None -> strict_primitive e token name expected)

(* Once Agda.Primitive.Cubical has declared [primTransp] and then
   [primHComp] as [composition], [primComp] reduces to them. *)
let complete_composition e names ~composition =
  match (builtin e "primComp", builtin e "primTransp") with
  | Some id, Some transport ->
      (Core.global e.core id).definition <-
        Primitive (Kan (Composition { transport; composition }, names))
  | _ -> ()

(* Agda's own condition on an EQUALITY binding, from [bindBuiltinEquality]:
   a datatype whose type ends in [(x y : A) → Set _], with one constructor
   that takes at most one argument of the last parameter's type and relates
   the last variable in scope to itself. *)
let equality_problem e id (info : Core.datatype) =
  let core = e.core in
  let rec telescope size domains value =
    match Core.force core value with
    | VPi (_, domain, body) ->
        telescope (size + 1) (domain :: domains)
          (Core.instantiate core body (VRigid (size, [])))
    | target -> (size, domains, target)
  in
  let variable level value =
    match Core.force core value with
    | VRigid (found, []) -> found = level
    | _ -> false
  in
  let size, domains, _ = telescope 0 [] (Core.global core id).type_value in
  match domains with
  | last :: previous :: _
    when variable (size - 3) previous && variable (size - 3) last -> (
      if info.record then
        Some "EQUALITY must be a data type with a single constructor"
      else
        let size, domains, target =
          telescope 0 [] (Core.global core info.constructors.(0)).type_value
        in
        let arguments_fit =
          match size - info.parameters with
          | 0 -> true
          | 1 -> variable (size - 2) (List.hd domains)
          | _ -> false
        in
        match target with
        | VDef (_, spine) when arguments_fit -> (
            (* A spine lists the last argument first. *)
            match spine with
            | EApp right :: EApp left :: _
              when variable (size - 1) left && variable (size - 1) right ->
                None
            | _ -> Some "wrong type of constructor of EQUALITY")
        | _ -> Some "wrong type of constructor of EQUALITY")
  | _ -> Some "the type of EQUALITY must be a polymorphic relation"

(* LIST and MAYBE: [D {a} (A : Set a) : Set a] as in Agda.Builtin, or
   [D (A : Set) : Set]. Each of [bodies] gives a constructor's type below the
   parameters from [D] applied to them under a number of further binders; the
   element type is [Var 0] directly below the parameters. *)
let element_container e id (info : Core.datatype) constructors bodies =
  let core = e.core in
  let hidden name domain body =
    Pi ({ (Core.explicit name) with visibility = Implicit }, domain, body)
  in
  let set index = Sort (Universe (Var index)) in
  let set_zero = Sort (Universe (Def Core.level_zero)) in
  let level = Def Core.level_type in
  let has_type id expected =
    Core.convertible core 0 (Core.global core id).type_value
      (Core.eval core [] expected)
  in
  let shape =
    match info.parameters with
    | 2 ->
        Some
          ( hidden "a" level (Pi (Core.explicit "A", set 0, set 1)),
            (fun body -> hidden "a" level (hidden "A" (set 0) body)),
            fun under -> App (App (Def id, Var (under + 1)), Var under) )
    | 1 ->
        Some
          ( Pi (Core.explicit "A", set_zero, set_zero),
            (fun body -> hidden "A" set_zero body),
            fun under -> App (Def id, Var under) )
    | _ -> None
  in
  match shape with
  | Some (datatype_type, quantify, applied) ->
      info.indices = 0 && (not info.record) && has_type id datatype_type
      && List.for_all2
           (fun constructor body ->
             has_type constructor (quantify (body applied)))
           (Array.to_list constructors)
           bodies
  | None -> false

(* Agda binds each builtin once in a session: among the module and
   everything it imports, and among the modules that the session checked
   before it, which it sees although it does not import them. A session
   therefore never holds two bindings of a builtin, and the kernel folds
   every literal by the one binding. Agda checks each builtin once, before
   anything relies on it. agx binds only the builtins whose shape it checks
   completely and refuses the others. *)
(* Musical coinduction. Agda binds three postulates and then redefines them:
   [∞] becomes a coinductive record without eta whose constructor is [♯_]
   and whose one field is [♭], so [♭ (♯ x)] reduces to [x]. An application
   [♯ e] is checked as a fresh definition by copatterns (see
   [Expression]), so [e] is not evaluated until it is forced. *)
let musical e token builtin name bind has_type =
  let core = e.core in
  let id =
    match Scope.find e.scope name with
    | Some { entity = Global { id; _ }; _ }
      when (Core.global core id).definition = Axiom ->
        id
    | _ -> fail e token ("the builtin " ^ builtin ^ " must be a postulate")
  in
  let known required =
    match Session.builtin e required with
    | Some id -> id
    | None ->
        fail e token
          (Printf.sprintf "the builtin %s must be bound before %s" required
             builtin)
  in
  let hidden name = { (Core.explicit name) with visibility = Implicit } in
  let level = Def Core.level_type in
  let set level = Sort (Universe level) in
  let infinity inf level content = App (App (Def inf, level), content) in
  let check expected =
    if not (has_type id expected) then
      fail e token
        (Printf.sprintf "the builtin %s does not have the type Agda gives it"
           builtin)
  in
  match builtin with
  | "INFINITY" ->
      check
        (Pi (hidden "a", level, Pi (Core.explicit "A", set (Var 0), set (Var 1))));
      bind builtin id
  | "SHARP" ->
      let inf = known "INFINITY" in
      check
        (Pi
           ( hidden "a",
             level,
             Pi
               ( hidden "A",
                 set (Var 0),
                 Pi (Core.explicit "x", Var 0, infinity inf (Var 2) (Var 1)) )
           ));
      (Core.global core inf).definition <-
        Datatype
          {
            parameters = 2;
            indices = 0;
            constructors = [| id |];
            record = true;
            eta = false;
            projections = [||];
            transport_parameters = [||];
            irrelevant = [||];
            positive = [| true; true |];
            defined = true;
          };
      (Core.global core id).definition <-
        Constructor
          {
            datatype = inf;
            ordinal = 0;
            parameters = 2;
            fields = 1;
            index_fields = None;
          };
      Ids.replace e.session.coinductive inf ();
      Ids.replace e.session.unmatchable inf ();
      bind builtin id
  | _ ->
      let inf = known "INFINITY" in
      ignore (known "SHARP");
      check
        (Pi
           ( hidden "a",
             level,
             Pi
               ( hidden "A",
                 set (Var 0),
                 Pi (Core.explicit "x", infinity inf (Var 1) (Var 0), Var 1) )
           ));
      let info = Option.get (datatype_of e inf) in
      (Core.global core id).definition <-
        Function
          {
            tree = Some (Bind (Bind (Bind (Body (Proj (Var 0, 0, id))))));
            constant = None;
            builtin = None;
          };
      info.projections <- [| id |];
      info.irrelevant <- [| false |];
      Ids.replace e.session.fields id (inf, 0);
      Ids.replace e.session.field_names id ();
      bind builtin id

(* The builtins of Agda.Primitive.Cubical. Upstream binds them only under a
   cubical mode, and it loads that module before every cubical module, so
   binding them anywhere else repeats the binding. agx embeds that module
   verbatim, so the postulates it binds have upstream's types. *)
let cubical_builtin e token kind =
  if Options.cubical e.options = `None then
    fail e token ("the " ^ kind ^ " builtin needs --cubical or --erased-cubical");
  let home =
    if kind = "SUB" || kind = "SUBIN" then "Agda.Builtin.Cubical.Sub"
    else "Agda.Primitive.Cubical"
  in
  if not (String.equal e.qualifier home) then
    fail e token
      ("Duplicate binding for built-in thing " ^ kind ^ ", previous binding to "
     ^ home);
  if Interface.bound e.session.view kind <> None then
    fail e token ("duplicate binding for builtin " ^ kind)

let cubical_known e token kind name =
  match builtin e name with
  | Some id -> id
  | None -> fail e token (kind ^ " needs the " ^ name ^ " builtin")

(* Conversion compares partial elements and paths by these builtins. *)
let bind_faces (core : Core.t) kind id =
  let faces = core.faces in
  match kind with
  | "IZERO" ->
      core.faces <-
        { faces with endpoints = { faces.endpoints with zero = id } }
  | "IONE" ->
      core.faces <- { faces with endpoints = { faces.endpoints with one = id } }
  | "ISONE" -> core.faces <- { faces with is_one = id }
  | "PATHP" -> core.faces <- { faces with path = id }
  | _ -> ()

(* The builtins that introduce their names: the sort [IUniv], the interval
   [I], its endpoints, [IsOne], and the partial element types. *)
let interval_builtin e token kind name =
  cubical_builtin e token kind;
  fresh e token name Definition;
  let add type_ definition =
    let id =
      Core.add_global e.core ~name:(qualified e name) ~type_
        ~type_value:(Core.eval e.core [] type_)
        definition
    in
    declare e name (global_entity id 0 0);
    bind_faces e.core kind id;
    happened e (Interface.Bound (kind, id))
  in
  let known name = Def (cubical_known e token kind name) in
  let hidden name domain body =
    Pi ({ (Core.explicit name) with visibility = Implicit }, domain, body)
  in
  let explicit name domain body = Pi (Core.explicit name, domain, body) in
  (* [Partial φ A] and [PartialP φ A] are [.(o : IsOne φ) → A] and
     [.(o : IsOne φ) → A o], as upstream [primPartial'] and
     [primPartialP'] compute them. *)
  let partial ~dependent =
    let is_one = known "ISONE" in
    let proof = { (Core.explicit "o") with irrelevant = true } in
    let family =
      if dependent then Pi (proof, App (is_one, Var 0), Sort (Universe (Var 2)))
      else Sort (Universe (Var 1))
    in
    let codomain =
      if dependent then App (Var 1, App (Def Core.erased, Var 0)) else Var 1
    in
    add
      (hidden "a" (Def Core.level_type)
         (explicit "φ" (known "INTERVAL")
            (explicit "A" family (Sort (Strict (Var 2))))))
      (Function
         {
           tree =
             Some
               (Bind
                  (Bind
                     (Bind (Body (Pi (proof, App (is_one, Var 1), codomain))))));
           constant = None;
           builtin = None;
         })
  in
  match kind with
  | "CUBEINTERVALUNIV" -> declare e name (Sort_name Interval_universe_name)
  | "INTERVAL" -> add (Sort Interval_universe) (Primitive Interval_type)
  | "IZERO" -> add (known "INTERVAL") (Primitive Interval_zero)
  | "IONE" -> add (known "INTERVAL") (Primitive Interval_one)
  | "ISONE" ->
      add
        (Pi
           ( Core.explicit "_",
             known "INTERVAL",
             Sort (Strict (Def Core.level_zero)) ))
        Axiom
  | "PARTIAL" -> partial ~dependent:false
  | "SUB" ->
      (* [Sub : {ℓ} (A : Set ℓ) (φ : I) → Partial φ A → SSet ℓ]. *)
      add
        (hidden "ℓ" (Def Core.level_type)
           (explicit "A" (Sort (Universe (Var 0)))
              (explicit "φ" (known "INTERVAL")
                 (explicit "u"
                    (App (App (App (known "PARTIAL", Var 2), Var 0), Var 1))
                    (Sort (Strict (Var 3)))))))
        Axiom
  | _ -> partial ~dependent:true

(* The builtins of Agda.Primitive.Cubical that name its postulates. The
   simple ones are checked against upstream's types. *)
let cubical_postulate e token kind name =
  cubical_builtin e token kind;
  let id =
    match Scope.find e.scope name with
    | Some { entity = Global { id; _ }; _ }
      when (Core.global e.core id).definition = Axiom ->
        id
    | _ -> fail e token (kind ^ " needs a postulate")
  in
  let known name = Def (cubical_known e token kind name) in
  let is_one phi = App (known "ISONE", phi) in
  let interval = known "INTERVAL" in
  let explicit name domain body = Pi (Core.explicit name, domain, body) in
  let join left right = App (App (known "primIMax", left), right) in
  let expected =
    match kind with
    | "ITISONE" -> Some (is_one (known "IONE"))
    | "ISONE1" | "ISONE2" ->
        let side = if kind = "ISONE1" then Var 1 else Var 0 in
        Some
          (explicit "i" interval
             (explicit "j" interval
                (explicit "_" (is_one side) (is_one (join (Var 2) (Var 1))))))
    | "SUBIN" ->
        (* [{ℓ} {A : Set ℓ} {φ : I} (x : A) → Sub A φ (λ _ → x)]. *)
        let implicit name domain body =
          Pi ({ (Core.explicit name) with visibility = Implicit }, domain, body)
        in
        let constant =
          Lam ({ (Core.explicit "_") with irrelevant = true }, Var 1)
        in
        Some
          (implicit "ℓ" (Def Core.level_type)
             (implicit "A" (Sort (Universe (Var 0)))
                (implicit "φ" interval
                   (explicit "x" (Var 1)
                      (App
                         ( App (App (App (known "SUB", Var 3), Var 2), Var 1),
                           constant ))))))
    | "PATHP" ->
        let set index = Sort (Universe (Var index)) in
        let at index endpoint = App (Var index, known endpoint) in
        Some
          (Pi
             ( { (Core.explicit "a") with visibility = Implicit },
               Def Core.level_type,
               explicit "A"
                 (explicit "_" interval (set 1))
                 (explicit "_" (at 0 "IZERO")
                    (explicit "_" (at 1 "IONE") (set 3))) ))
    | _ -> None
  in
  (match expected with
  | Some expected
    when not
           (Core.convertible e.core 0 (Core.global e.core id).type_value
              (Core.eval e.core [] expected)) ->
      fail e token (kind ^ " does not have the type of the builtin")
  | _ -> ());
  happened e (Interface.Bound (kind, id));
  if kind = "PATHP" then (
    let () = bind_faces e.core kind id in
    (* As in Agda's builtinPathPHook, the family occurs strictly
       positively. Neither endpoint inherits that polarity. *)
    let () =
      Ids.replace e.session.occurrences id
        [| Unused; Strict_pos; Mixed; Mixed |]
    in
    (* The hidden primitive of path application:
       [{ℓ} {A : I → Set ℓ} {x : A i0} {y : A i1} → PathP A x y → (r : I) →
       A r]. *)
    let implicit name domain body =
      Pi ({ (Core.explicit name) with visibility = Implicit }, domain, body)
    in
    let at index endpoint = App (Var index, known endpoint) in
    let path = App (App (App (App (Def id, Var 3), Var 2), Var 1), Var 0) in
    let type_ =
      implicit "ℓ" (Def Core.level_type)
        (implicit "A"
           (explicit "_" interval (Sort (Universe (Var 1))))
           (implicit "x" (at 0 "IZERO")
              (implicit "y" (at 1 "IONE")
                 (explicit "p" path
                    (explicit "r" interval (App (Var 4, Var 0)))))))
    in
    let apply =
      Core.add_global e.core
        ~name:(qualified e "PathP.apply")
        ~type_
        ~type_value:(Core.eval e.core [] type_)
        (Primitive Path_apply)
    in
    e.core.faces <- { e.core.faces with path_elim = apply };
    happened e (Interface.Bound ("PATHAPPLY", apply)))

let builtin_module e = String.starts_with ~prefix:"<builtin>/" e.path

(* The datatypes of Agda.Builtin.Reflection and the builtins of their
   constructors. *)
let reflection_data =
  [
    ("ASSOC", [ "ASSOCLEFT"; "ASSOCRIGHT"; "ASSOCNON" ]);
    ("PRECEDENCE", [ "PRECRELATED"; "PRECUNRELATED" ]);
    ("FIXITY", [ "FIXITYFIXITY" ]);
    ("HIDING", [ "VISIBLE"; "HIDDEN"; "INSTANCE" ]);
    ("RELEVANCE", [ "RELEVANT"; "IRRELEVANT" ]);
    ("QUANTITY", [ "QUANTITY-0"; "QUANTITY-ω" ]);
    ("MODALITY", [ "MODALITY-CONSTRUCTOR" ]);
    ("ARGINFO", [ "ARGARGINFO" ]);
    ("ARG", [ "ARGARG" ]);
    ("AGDABLOCKER", [ "AGDABLOCKERANY"; "AGDABLOCKERALL"; "AGDABLOCKERMETA" ]);
    ("ABS", [ "ABSABS" ]);
    ( "AGDALITERAL",
      [
        "AGDALITNAT";
        "AGDALITWORD64";
        "AGDALITFLOAT";
        "AGDALITCHAR";
        "AGDALITSTRING";
        "AGDALITQNAME";
        "AGDALITMETA";
      ] );
    ( "AGDATERM",
      [
        "AGDATERMVAR";
        "AGDATERMCON";
        "AGDATERMDEF";
        "AGDATERMMETA";
        "AGDATERMLAM";
        "AGDATERMEXTLAM";
        "AGDATERMPI";
        "AGDATERMSORT";
        "AGDATERMLIT";
        "AGDATERMUNSUPPORTED";
      ] );
    ( "AGDASORT",
      [
        "AGDASORTSET";
        "AGDASORTLIT";
        "AGDASORTPROP";
        "AGDASORTPROPLIT";
        "AGDASORTINF";
        "AGDASORTUNSUPPORTED";
      ] );
    ( "AGDAPATTERN",
      [
        "AGDAPATCON";
        "AGDAPATDOT";
        "AGDAPATVAR";
        "AGDAPATLIT";
        "AGDAPATPROJ";
        "AGDAPATABSURD";
      ] );
    ("AGDACLAUSE", [ "AGDACLAUSECLAUSE"; "AGDACLAUSEABSURD" ]);
    ( "AGDADEFINITION",
      [
        "AGDADEFINITIONFUNDEF";
        "AGDADEFINITIONDATADEF";
        "AGDADEFINITIONRECORDDEF";
        "AGDADEFINITIONDATACONSTRUCTOR";
        "AGDADEFINITIONPOSTULATE";
        "AGDADEFINITIONPRIMITIVE";
      ] );
    ( "AGDAERRORPART",
      [
        "AGDAERRORPARTSTRING";
        "AGDAERRORPARTTERM";
        "AGDAERRORPARTPATT";
        "AGDAERRORPARTNAME";
      ] );
  ]

(* The postulated operations of the TC monad that Agda 2.8.0 declares. *)
let reflection_operations =
  [
    "AGDATCMRETURN";
    "AGDATCMBIND";
    "AGDATCMUNIFY";
    "AGDATCMTYPEERROR";
    "AGDATCMINFERTYPE";
    "AGDATCMCHECKTYPE";
    "AGDATCMNORMALISE";
    "AGDATCMREDUCE";
    "AGDATCMCATCHERROR";
    "AGDATCMQUOTETERM";
    "AGDATCMUNQUOTETERM";
    "AGDATCMQUOTEOMEGATERM";
    "AGDATCMGETCONTEXT";
    "AGDATCMEXTENDCONTEXT";
    "AGDATCMINCONTEXT";
    "AGDATCMFRESHNAME";
    "AGDATCMDECLAREDEF";
    "AGDATCMDECLAREPOSTULATE";
    "AGDATCMDECLAREDATA";
    "AGDATCMDEFINEDATA";
    "AGDATCMDEFINEFUN";
    "AGDATCMGETTYPE";
    "AGDATCMGETDEFINITION";
    "AGDATCMBLOCK";
    "AGDATCMCOMMIT";
    "AGDATCMISMACRO";
    "AGDATCMPRAGMAFOREIGN";
    "AGDATCMPRAGMACOMPILE";
    "AGDATCMWITHNORMALISATION";
    "AGDATCMWITHRECONSTRUCTED";
    "AGDATCMWITHEXPANDLAST";
    "AGDATCMWITHREDUCEDEFS";
    "AGDATCMASKNORMALISATION";
    "AGDATCMASKRECONSTRUCTED";
    "AGDATCMASKEXPANDLAST";
    "AGDATCMASKREDUCEDEFS";
    "AGDATCMFORMATERRORPARTS";
    "AGDATCMDEBUGPRINT";
    "AGDATCMNOCONSTRAINTS";
    "AGDATCMWORKONTYPES";
    "AGDATCMRUNSPECULATIVE";
    "AGDATCMGETINSTANCES";
    "AGDATCMSOLVEINSTANCES";
    "AGDATCMCHECKFROMSTRING";
    "AGDATCMEXEC";
  ]

(* Sized types. The size builtins have no definition: the pragma declares
   the name, as Agda's [bindBuiltinNoDef] does, with the type Agda gives it.
   [SizeUniv] is the sort itself; the others are postulates, so sizes are
   rigid and only the size comparisons of [Sizes] relate them. *)
let sized e token builtin name bind =
  let core = e.core in
  if not (Options.sized_types e.options) then
    fail e token
      ("Option --sized-types needed to declare size BUILTIN " ^ builtin);
  let known required =
    match Session.builtin e required with
    | Some id -> Def id
    | None ->
        fail e token
          (Printf.sprintf "the builtin %s must be bound before %s" required
             builtin)
  in
  let arrow domain codomain = Pi (Core.explicit "_", domain, codomain) in
  let size_universe = Sort Size_universe in
  let type_, definition =
    match builtin with
    | "SIZEUNIV" ->
        ( Sort (Omega 0),
          Function
            {
              tree = None;
              constant = Some (VSort VSize_universe);
              builtin = None;
            } )
    | "SIZE" -> (size_universe, Axiom)
    | "SIZELT" -> (arrow (known "SIZE") size_universe, Axiom)
    | "SIZESUC" -> (arrow (known "SIZE") (known "SIZE"), Axiom)
    | "SIZEINF" -> (known "SIZE", Axiom)
    | _ -> (arrow (known "SIZE") (arrow (known "SIZE") (known "SIZE")), Axiom)
  in
  fresh e token name Definition;
  let id =
    Core.add_global core ~name:(qualified e name) ~type_
      ~type_value:(Core.eval core [] type_) definition
  in
  if e.root then e.session.definitions <- e.session.definitions + 1;
  bind builtin id;
  declare e name (global_entity id 0 0)

let bind_builtin e token builtin name =
  let core = e.core in
  (* The reflection machinery trusts the shapes of these builtins, so only
     the embedded Agda.Builtin modules, whose declarations are Agda's, may
     bind them. *)
  let reflection_outside () =
    unsupported e token
      ("builtin " ^ builtin ^ " outside the embedded Agda.Builtin modules")
  in
  let once builtin ~own ~session =
    if own || (session && not (Session.library_module e)) then
      fail e token ("duplicate binding for builtin " ^ builtin);
    if session then raise (Duplicate_builtin builtin)
  in
  let bind builtin id =
    once builtin
      ~own:(Interface.bound e.session.view builtin <> None)
      ~session:(Session.builtin e builtin <> None);
    happened e (Interface.Bound (builtin, id))
  in
  let set_zero = Sort (Universe (Def Core.level_zero)) in
  let arrow domain codomain = Pi (Core.explicit "_", domain, codomain) in
  let has_type id expected =
    Core.convertible core 0 (Core.global core id).type_value
      (Core.eval core [] expected)
  in
  let function_ kind =
    match Scope.find e.scope name with
    | Some { entity = Global { id; _ }; _ } -> (
        match (Core.global core id).definition with
        | Function fn ->
            verify_builtin e token kind id;
            bind builtin id;
            fn.builtin <- Some kind
        | _ -> fail e token "this builtin must be a defined function")
    | _ -> fail e token ("not in scope: " ^ name)
  in
  let constructor () =
    match Scope.find e.scope name with
    | Some { entity = Constructors [ { constructor = id; _ } ]; _ } -> id
    | _ -> fail e token ("expected a constructor: " ^ name)
  in
  let datatype () =
    match Scope.find e.scope name with
    | Some { entity = Global { id; _ }; _ } when datatype_of e id <> None ->
        (id, Option.get (datatype_of e id))
    | _ -> fail e token ("expected a datatype: " ^ name)
  in
  (* A datatype builtin with [count] constructors, which Agda orders by their
     numbers of fields before giving them their roles. *)
  let data count =
    let id, info = datatype () in
    if info.record || Array.length info.constructors <> count then
      fail e token
        (Printf.sprintf "%s needs exactly %s constructors" builtin
           (if count = 2 then "two" else string_of_int count));
    let constructors = Array.copy info.constructors in
    Array.stable_sort
      (fun left right ->
        Int.compare (constructor_of e left).fields
          (constructor_of e right).fields)
      constructors;
    (id, info, constructors)
  in
  let closed (info : Core.datatype) id =
    info.parameters = 0 && info.indices = 0 && has_type id set_zero
  in
  (* Agda's inductiveCheck inspects the reduced head of a type
     synonym. Keep the original name for INTEGER. Its representation
     alone grants neither integer constructor a primitive role. *)
  let integer_alias () =
    match Scope.find e.scope name with
    | Some { entity = Global { id; prefix = 0; parameters = 0; _ }; _ }
      when (match Core.global core id with
           | {
            definition = Function { tree = Some _; builtin = None; _ };
            sealed = false;
            _;
           } ->
               true
           | _ -> false)
           && has_type id set_zero -> (
        match Core.force core (Core.eval core [] (Def id)) with
        | VDef (data, spine) when not (Core.global core data).sealed -> (
            match datatype_of e data with
            | Some
                {
                  defined = true;
                  record = false;
                  constructors = [| _; _ |];
                  parameters;
                  indices;
                  _;
                }
              when List.compare_length_with spine (parameters + indices) = 0
                   && List.for_all
                        (function EApp _ -> true | EProj _ -> false)
                        spine ->
                Some id
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  (* Agda.Primitive is preloaded even with --no-import-sorts. *)
  let preloaded previous =
    fail e token
      ("Duplicate binding for built-in thing " ^ builtin
     ^ ", previous binding to " ^ previous)
  in
  match builtin with
  | "TYPE" -> preloaded "Set"
  | "PROP" -> preloaded "Prop"
  | "STRICTSET" -> preloaded "SSet"
  | "SETOMEGA" -> preloaded "Setω"
  | "PROPOMEGA" -> preloaded "Propω"
  | "STRICTSETOMEGA" -> preloaded "SSetω"
  | "LEVELUNIV" -> preloaded "LevelUniv"
  | "LEVEL" -> preloaded "Agda.Primitive.Level"
  | "LEVELZERO" -> preloaded "Agda.Primitive.lzero"
  | "LEVELSUC" -> preloaded "Agda.Primitive.lsuc"
  | "LEVELMAX" -> preloaded "Agda.Primitive._⊔_"
  | "INFINITY" | "SHARP" | "FLAT" -> musical e token builtin name bind has_type
  | "SIZEUNIV" | "SIZE" | "SIZELT" | "SIZESUC" | "SIZEINF" | "SIZEMAX" ->
      sized e token builtin name bind
  | "FROMNAT" | "FROMNEG" | "FROMSTRING" -> (
      let kind =
        match builtin with
        | "FROMNAT" -> Interface.From_nat
        | "FROMNEG" -> Interface.From_neg
        | _ -> Interface.From_string
      in
      match Scope.find e.scope name with
      | Some { entity = Global { id; prefix = 0; parameters = 0; _ }; _ } ->
          once builtin
            ~own:(Interface.literal_converter e.session.view kind >= 0)
            ~session:(Interface.literal_converter e.session.loaded kind >= 0);
          note_literal_name e id name;
          happened e (Interface.Literal_converter (kind, id))
      | Some { entity = Global _; _ } ->
          unsupported e token "a literal converter with module parameters"
      | _ -> fail e token ("expected a defined name: " ^ name))
  | "NATURAL" ->
      let id, info, constructors = data 2 in
      let zero = constructors.(0) and suc = constructors.(1) in
      let nat = Def id in
      if
        not (closed info id && has_type zero nat && has_type suc (arrow nat nat))
      then
        fail e token
          "NATURAL needs zero and successor constructors of a datatype in Set";
      bind "NATURAL" id;
      bind "ZERO" zero;
      bind "SUC" suc;
      Core.bind_naturals core ~zero ~suc;
      happened e (Interface.Naturals { zero; suc })
  | "NATPLUS" -> function_ Nat_plus
  | "NATMINUS" -> function_ Nat_minus
  | "NATTIMES" -> function_ Nat_times
  | "NATEQUALS" -> function_ Nat_equal
  | "NATLESS" -> function_ Nat_less
  | "NATDIVSUCAUX" -> function_ Nat_div_helper
  | "NATMODSUCAUX" -> function_ Nat_mod_helper
  | "INTEGER" -> (
      match integer_alias () with
      | Some id -> bind builtin id
      | None ->
          let id, info = datatype () in
          let nat =
            match Session.builtin e "NATURAL" with
            | Some nat -> nat
            | None -> fail e token "INTEGER needs the NATURAL builtin"
          in
          if
            info.parameters <> 0 || info.indices <> 0 || info.record
            || Array.length info.constructors <> 2
            || (not (has_type id set_zero))
            || not
                 (Array.for_all
                    (fun constructor ->
                      has_type constructor (arrow (Def nat) (Def id)))
                    info.constructors)
          then fail e token "INTEGER needs two constructors from NATURAL";
          bind builtin id)
  | "INTEGERPOS" | "INTEGERNEGSUC" ->
      let id = constructor () in
      (match Session.builtin e "INTEGER" with
      | Some integer when (constructor_of e id).datatype = integer -> ()
      | _ -> fail e token (builtin ^ " needs a constructor of INTEGER"));
      let other =
        if builtin = "INTEGERPOS" then "INTEGERNEGSUC" else "INTEGERPOS"
      in
      if Session.builtin e other = Some id then
        fail e token "INTEGERPOS and INTEGERNEGSUC need different constructors";
      bind builtin id
  | "CHAR" | "STRING" | "WORD64" -> (
      let primitive =
        if builtin = "WORD64" then Word_type
        else
          Text_type (if builtin = "CHAR" then Character_type else String_type)
      in
      match Scope.find e.scope name with
      | Some { entity = Global { id; _ }; _ } -> (
          match Core.force core (Core.eval core [] (Def id)) with
          | VDef (id, [])
            when (Core.global core id).definition = Primitive primitive ->
              bind builtin id
          | _ when (Core.global core id).definition = Axiom ->
              if not (has_type id set_zero) then
                fail e token (builtin ^ " needs a postulate of type Set");
              bind builtin id
          | _ -> fail e token (builtin ^ " needs its primitive type"))
      | _ -> fail e token ("expected a type: " ^ name))
  | "BOOL" ->
      let id, info, constructors = data 2 in
      if
        not
          (closed info id
          && Array.for_all
               (fun constructor -> has_type constructor (Def id))
               constructors)
      then fail e token "BOOL needs exactly two constant constructors in Set";
      bind builtin id
  | "TRUE" | "FALSE" ->
      let id = constructor () in
      let other = if builtin = "TRUE" then "FALSE" else "TRUE" in
      (match Session.builtin e "BOOL" with
      | Some bool when (constructor_of e id).datatype = bool -> ()
      | _ -> fail e token (builtin ^ " needs a constructor of BOOL"));
      if Session.builtin e other = Some id then
        fail e token "TRUE and FALSE need different constructors";
      bind builtin id;
      let value = builtin = "TRUE" in
      Core.bind_boolean core ~value id;
      happened e (Interface.Boolean { value; constructor = id })
  | "LIST" ->
      let id, info, constructors = data 2 in
      let element = Var 0 in
      if
        not
          (element_container e id info constructors
             [
               (fun applied -> applied 0);
               (fun applied -> arrow element (arrow (applied 1) (applied 2)));
             ])
      then
        fail e token
          "LIST needs [] : List A and _∷_ : A → List A → List A for List {a} \
           (A : Set a) : Set a or List (A : Set) : Set";
      bind builtin id
  | "MAYBE" ->
      let id, info, constructors = data 2 in
      if
        not
          (element_container e id info constructors
             [
               (fun applied -> applied 0);
               (fun applied -> arrow (Var 0) (applied 1));
             ])
      then
        fail e token
          "MAYBE needs nothing : Maybe A and just : A → Maybe A for Maybe {a} \
           (A : Set a) : Set a or Maybe (A : Set) : Set";
      bind builtin id
  | "UNIT" ->
      let id, info = datatype () in
      (match info.constructors with
      | [| unit |]
        when info.record && closed info id && (constructor_of e unit).fields = 0
        ->
          ()
      | _ -> fail e token "UNIT needs a record type in Set with no fields");
      bind builtin id
  | "SIGMA" ->
      let id, info = datatype () in
      let hidden name domain body =
        Pi ({ (Core.explicit name) with visibility = Implicit }, domain, body)
      in
      let level = Def Core.level_type in
      let set index = Sort (Universe (Var index)) in
      let sigma_type =
        hidden "a" level
          (hidden "b" level
             (Pi
                ( Core.explicit "A",
                  set 1,
                  Pi
                    ( Core.explicit "B",
                      arrow (Var 0) (set 2),
                      Sort
                        (Universe (App (App (Def Core.level_max, Var 3), Var 2)))
                    ) )))
      in
      (match info.constructors with
      | [| pair |]
        when info.record && info.parameters = 4 && info.indices = 0
             && (constructor_of e pair).fields = 2
             && has_type id sigma_type ->
          ()
      | _ ->
          fail e token
            "SIGMA needs a record type with two fields of type {a b : Level} \
             (A : Set a) → (A → Set b) → Set (a ⊔ b)");
      bind builtin id
  | "EQUALITY" -> (
      let id, info = datatype () in
      if Array.length info.constructors <> 1 then
        fail e token "EQUALITY needs a datatype with exactly one constructor";
      match equality_problem e id info with
      | Some problem -> fail e token problem
      | None ->
          bind builtin id;
          bind "REFL" info.constructors.(0))
  | "CUBEINTERVALUNIV" | "INTERVAL" | "IZERO" | "IONE" | "ISONE" | "PARTIAL"
  | "PARTIALP" | "SUB" ->
      interval_builtin e token builtin name
  | "IO" -> (
      (* Type checking never runs an action, so the postulate needs no
         behaviour here: binding it only records which one it is. Agda
         checks the name against [Set → Set] after inserting its hidden
         arguments, so a level-polymorphic postulate is accepted too. *)
      let set level = Sort (Universe level) in
      let monomorphic =
        Pi
          ( Core.explicit "_",
            set (Def Core.level_zero),
            set (Def Core.level_zero) )
      in
      let polymorphic =
        Pi
          ( { (Core.explicit "a") with visibility = Implicit },
            Def Core.level_type,
            Pi (Core.explicit "_", set (Var 0), set (Var 1)) )
      in
      match Scope.find e.scope name with
      | Some { entity = Global { id; _ }; _ }
        when (Core.global core id).definition = Axiom ->
          if not (has_type id monomorphic || has_type id polymorphic) then
            fail e token "IO needs a postulate of type Set → Set";
          bind builtin id
      | _ -> fail e token "The argument to BUILTIN IO must be a postulated name"
      )
  | "ITISONE" | "ISONE1" | "ISONE2" | "ISONEEMPTY" | "PATHP" | "SUBIN" ->
      cubical_postulate e token builtin name
  | "TRANSPPROOF" | "EQUIV" | "EQUIVFUN" | "EQUIVPROOF" -> (
      require_embedded e token builtin
        (if builtin = "TRANSPPROOF" then "Agda.Builtin.Cubical.HCompU"
         else "Agda.Builtin.Cubical.Equiv");
      match Scope.find e.scope name with
      | Some { entity = Global { id; _ }; _ } ->
          bind builtin id;
          if builtin = "TRANSPPROOF" then core.transp_proof <- true
      | _ -> fail e token ("not in scope: " ^ name))
  | "PATH" -> (
      (* Agda.Builtin.Cubical.Path, embedded verbatim, defines [_≡_] as
         [PathP (λ i → A)]. *)
      if Options.cubical e.options = `None then
        fail e token "the PATH builtin needs --cubical or --erased-cubical";
      if not (String.equal e.qualifier "Agda.Builtin.Cubical.Path") then
        unsupported e token "a PATH builtin outside Agda.Builtin.Cubical.Path";
      match Scope.find e.scope name with
      | Some { entity = Global { id; _ }; _ } -> bind builtin id
      | _ -> fail e token ("not in scope: " ^ name))
  (* The shape is checked first, so that a binding outside the embedded
     modules is refused only when Agda would accept it. *)
  | _ when List.mem_assoc builtin reflection_data ->
      let id, info = datatype () in
      let constructors = List.assoc builtin reflection_data in
      if
        info.record
        || Array.length info.constructors <> List.length constructors
      then
        fail e token
          (Printf.sprintf "%s needs a datatype with exactly %d constructors"
             builtin (List.length constructors));
      if not (builtin_module e) then reflection_outside ();
      bind builtin id
  | _
    when List.exists
           (fun (_, constructors) -> List.mem builtin constructors)
           reflection_data -> (
      let parent, _ =
        List.find
          (fun (_, constructors) -> List.mem builtin constructors)
          reflection_data
      in
      let candidates =
        match Scope.find e.scope name with
        | Some { entity = Constructors uses; _ } -> constructor_ids uses
        | _ -> []
      in
      match
        List.filter
          (fun id ->
            Some (constructor_of e id).datatype = Session.builtin e parent)
          candidates
      with
      | [ id ] ->
          if not (builtin_module e) then reflection_outside ();
          bind builtin id
      | _ -> fail e token (builtin ^ " needs a constructor of " ^ parent))
  (* Nothing computes by these types, so any postulate in Set will do, as in
     Agda. *)
  | "QNAME" | "AGDAMETA" | "FLOAT" -> (
      match Scope.find e.scope name with
      | Some { entity = Global { id; _ }; _ }
        when (Core.global core id).definition = Axiom && has_type id set_zero ->
          bind builtin id
      | _ -> fail e token (builtin ^ " needs a postulate of type Set"))
  | _ when builtin = "AGDATCM" || List.mem builtin reflection_operations -> (
      match Scope.find e.scope name with
      | Some { entity = Global { id; _ }; _ }
        when (Core.global core id).definition = Axiom ->
          if not (builtin_module e) then reflection_outside ();
          bind builtin id
      | _ -> fail e token (builtin ^ " needs a postulate"))
  | _ -> unsupported e token ("builtin " ^ builtin)

let refuse_unsupported e token =
  Option.iter
    (fun option -> unsupported e token ("option " ^ option))
    (Options.unsupported e.options)

(* The options of a module come from the flags of the library file that owns
   it and then from the OPTIONS pragmas that begin its file, applied in order.
   Agda refuses an unsafe setting under --safe after each of them, so a later
   pragma cannot take it back. Problems with the library file are reported at
   the start of the module. *)
let file_options e ~library (leading : Parse.declaration list) =
  let library_flags =
    match (library : Session.library) with
    | No_library -> false
    | Library_error message -> fail e 0 message
    | Library { file; flags } ->
        (match Options.apply e.options flags with
        | Ok (options, warnings) ->
            List.iter
              (fun (warning, message) -> warn e 0 warning message)
              warnings;
            e.options <- options
        | Error message -> fail e 0 ("[OptionError] " ^ file ^ ": " ^ message));
        Option.iter (fail e 0) (Options.unsafe e.options);
        flags <> []
  in
  let rec apply last = function
    | { Parse.decl = Parse.Pragma; token } :: rest -> (
        match pragma_words (pragma_body e token) with
        | "OPTIONS" :: words ->
            (match Options.apply e.options words with
            | Ok (options, warnings) ->
                List.iter
                  (fun (warning, message) -> warn e token warning message)
                  warnings;
                e.options <- options
            | Error message -> fail e token ("[OptionError] " ^ message));
            e.leading_options <- token :: e.leading_options;
            Option.iter (fail e token) (Options.unsafe e.options);
            apply (Some token) rest
        | _ -> apply last rest)
    | _ -> last
  in
  (match apply None leading with
  | Some token -> refuse_unsupported e token
  | None -> if library_flags then refuse_unsupported e 0);
  Option.iter
    (fun (warning, token) ->
      unsupported e token
        ("--warning=error, as agx does not decide the warning "
       ^ Warnings.name warning))
    (Warning_triggers.refusal e.options e.tokens)

(* Pragmas that --safe forbids outside Agda's builtin modules, with Agda's
   errors. *)
let unsafe_pragma = function
  | "COMPILE" ->
      Some "[PragmaCompiled] COMPILE pragma not allowed in safe mode."
  | ( "ETA" | "INJECTIVE" | "NON_COVERING" | "NO_POSITIVITY_CHECK"
    | "NO_UNIVERSE_CHECK" | "NON_TERMINATING" | "POLARITY" | "TERMINATING" ) as
    word ->
      let warning =
        match word with
        | "ETA" -> "SafeFlagEta"
        | "INJECTIVE" -> "SafeFlagInjective"
        | "NON_COVERING" -> "SafeFlagNoCoverageCheck"
        | "NO_POSITIVITY_CHECK" -> "SafeFlagNoPositivityCheck"
        | "NO_UNIVERSE_CHECK" -> "SafeFlagNoUniverseCheck"
        | "NON_TERMINATING" -> "SafeFlagNonTerminating"
        | "POLARITY" -> "SafeFlagPolarity"
        | _ -> "SafeFlagTerminating"
      in
      Some ("[" ^ warning ^ "] Cannot use " ^ word ^ " pragma with safe flag.")
  | _ -> None

let rec pragma_token tokens index =
  if Lex.is_trivia (Lex.kind tokens index) then pragma_token tokens (index + 1)
  else index

let warning_message e token kind tokens message =
  if
    Lex.has_errors tokens
    || Lex.kind tokens message <> Lex.String
    || Lex.kind tokens (pragma_token tokens (message + 1)) <> Lex.End
  then fail e token (kind ^ " expects one string literal");
  match Lex.literal tokens message with
  | Ok (Lex.Text message) -> message
  | Ok (Lex.Scalar _) -> fail e token (kind ^ " expects a string")
  | Error message -> fail e token (kind ^ ": " ^ message)

let import_warning e token body =
  let tokens = Lex.scan (Source.of_string body) in
  let message = pragma_token tokens (pragma_token tokens 0 + 1) in
  Interface.warn_on_import e.session.view
    (warning_message e token "WARNING_ON_IMPORT" tokens message)

let pragma_name e token kind tokens =
  let rec name path index =
    if Lex.kind tokens index <> Lex.Name then
      fail e token (kind ^ " expects a name");
    let component = Lex.text tokens index in
    let next = pragma_token tokens (index + 1) in
    if Lex.kind tokens next = Lex.Dot then
      name (component :: path) (pragma_token tokens (next + 1))
    else (List.rev path, component, next)
  in
  name [] (pragma_token tokens (pragma_token tokens 0 + 1))

let usage_warning e ctx token body =
  let tokens = Lex.scan (Source.of_string body) in
  let path, name, message = pragma_name e token "WARNING_ON_USAGE" tokens in
  let message = warning_message e token "WARNING_ON_USAGE" tokens message in
  Interface.note_usage_warning e.session.view;
  if path = [] && Context.lookup ctx name >= 0 then
    warn e token UselessPragma ("Not a defined name: " ^ name)
  else
    let entry =
      Option.bind (Scope.find_module e.scope path) (fun scope ->
          Scope.find scope name)
    in
    let rec attach = function
      | Global { id; _ } -> Interface.warn_on_usage e.session.view id message
      | Constructors uses ->
          List.iter
            (fun { constructor; _ } ->
              Interface.warn_on_usage e.session.view constructor message)
            uses
      | Synonym candidates ->
          List.iter
            (fun synonym ->
              Interface.warn_on_usage e.session.view synonym.synonym_warning_id
                message)
            candidates
      | Ambiguous fields
        when Option.is_some (field_candidates e (Ambiguous fields)) ->
          List.iter attach fields
      | _ -> ()
    in
    match entry with
    | Some entry -> attach entry.entity
    | None ->
        warn e token NotInScope
          ("Not in scope: " ^ String.concat "." (path @ [ name ]))

let injective_for_inference e ctx token body =
  let tokens = Lex.scan (Source.of_string body) in
  let path, name, last = pragma_name e token "INJECTIVE_FOR_INFERENCE" tokens in
  if Lex.has_errors tokens || Lex.kind tokens last <> Lex.End then
    fail e token "INJECTIVE_FOR_INFERENCE expects one name";
  let expects () =
    warn e token PragmaExpectsDefinedSymbol
      "Target of INJECTIVE_FOR_INFERENCE pragma should be a defined symbol"
  in
  if path = [] && Context.lookup ctx name >= 0 then expects ()
  else
    let entry =
      Option.bind (Scope.find_module e.scope path) (fun scope ->
          if scope.ambiguous then fail e token "ambiguous module name";
          Scope.find scope name)
    in
    match entry with
    | Some { entity = Global { id; _ }; _ }
      when Option.is_some (projection_site e id) ->
        expects ()
    | Some { entity = Global { id; _ }; _ } -> (
        match (Core.global e.core id).definition with
        | Function { builtin = None; _ } ->
            Interface.mark_for_inference e.core ~loaded:e.session.loaded
              e.session.view id;
            update_call_inference e
        | _ ->
            warn e token UselessPragma
              "INJECTIVE_FOR_INFERENCE directive only applies to functions")
    | Some { entity = Constructors _ | Synonym _; _ } -> expects ()
    | Some _ -> unsupported e token ("INJECTIVE_FOR_INFERENCE for " ^ name)
    | None ->
        warn e token NotInScope
          ("Not in scope: " ^ String.concat "." (path @ [ name ]))

(* Agda's [NOT_PROJECTION_LIKE]: the function is never made projection-like,
   nor is a copy that applying a module makes of it. Also clear eligibility
   when the pragma follows an already checked definition. *)
let not_projection_like e ctx token name =
  let expects () =
    warn e token PragmaExpectsUnambiguousProjectionOrFunction
      "Target of NOT_PROJECTION_LIKE pragma should be a function or projection"
  in
  if (not (String.contains name '.')) && Context.lookup ctx name >= 0 then
    expects ()
  else
    match Scope.find e.scope name with
    | None when not (String.contains name '.') ->
        warn e token NotInScope ("Not in scope: " ^ name)
    | Some { entity = Global { id; _ }; _ } -> (
        match (Core.global e.core id).definition with
        | Function _ when Ids.mem e.session.fields id ->
            unsupported e token "NOT_PROJECTION_LIKE for a record projection"
        | Function _ ->
            Ids.replace e.session.not_projection_like id ();
            (Core.global e.core id).projection_status <- Core.No_projection
        | _ ->
            warn e token UselessPragma
              "NOT_PROJECTION_LIKE directive only applies to functions")
    | Some { entity = Constructors _ | Synonym _; _ } -> expects ()
    | _ -> unsupported e token ("NOT_PROJECTION_LIKE for " ^ name)

let is_catchall e token = pragma_words (pragma_body e token) = [ "CATCHALL" ]

let non_terminating_signature e =
  (not (Options.safe e.options))
  && e.pending = [] && e.nesting = 0 && e.group = [] && e.sealing = Transparent
  && (not e.shadowing) && e.instance_block = None

let invalid_catchall e token =
  warn e token InvalidCatchallPragma
    "The CATCHALL pragma can only precede a function clause."

let pragma e (ctx : Context.t) token =
  let body = pragma_body e token in
  let words = pragma_words body in
  (match words with
  | word :: _ when Options.safe e.options && not (builtin_module e) ->
      Option.iter (fail e token) (unsafe_pragma word)
  | _ -> ());
  match words with
  | [ "CATCHALL" ] -> invalid_catchall e token
  (* The file's leading OPTIONS pragmas are already applied. Agda ignores the
     others with a benign warning. *)
  | "OPTIONS" :: _ ->
      if not (List.mem token e.leading_options) then
        warn e token UselessPragma
          "OPTIONS pragma only allowed at beginning of file, before top module \
           declaration"
  | [ "BUILTIN"; ("CHAR" | "STRING" | "WORD64"); _ ] when ctx.level <> 0 ->
      fail e token "The BUILTIN pragma cannot appear inside a bound context"
  | [ "BUILTIN"; "REWRITE"; name ] -> Rewriting.bind_relation e token name
  | [ "BUILTIN"; builtin; name ] -> bind_builtin e token builtin name
  | "POLARITY" :: _ ->
      (* The block's pragmas were read before its declarations, and a
         postulate reads its polarities when it is declared. *)
      ()
  | "REWRITE" :: names -> Rewriting.add_rules e ctx token names
  | [ (("INLINE" | "NOINLINE") as word); name ]
    when not (String.contains name '.') -> (
      (* Inlining changes which calls termination and positivity inspect.
         Ordinary reduction keeps the same definition. *)
      match Scope.find e.scope name with
      | None -> warn e token NotInScope ("Not in scope: " ^ name)
      | Some { entity = Global { id; _ }; _ } -> (
          match (Core.global e.core id).definition with
          | Function _ ->
              if word = "INLINE" then Ids.replace e.session.inline id ()
              else Ids.remove e.session.inline id
          | _ ->
              warn e token UselessPragma
                (word
               ^ " directive only works on functions or constructors of \
                  records that allow copattern matching"))
      | Some { entity = Constructors [ { constructor = id; _ } ]; _ }
        when match (Core.global e.core id).definition with
             | Constructor { datatype; _ } ->
                 Ids.mem e.session.coinductive datatype
             | _ -> false ->
          (* Agda turns a clause that returns such a constructor into
             copattern clauses, which can make a call guarded. *)
          unsupported e token "INLINE on a coinductive constructor"
      (* Agda decides by the kind of constructor or name. *)
      | Some _ -> undecided e token UselessPragma)
  | [ "ETA"; name ] -> (
      (* Upstream's [EtaPragma]: eta for a coinductive record is unsafe,
         as expanding a value of it need not stop, and matching on the
         record stays forbidden. Any other target only warns. *)
      let useless message = warn e token UselessPragma message in
      let no_record () =
        useless "ETA pragma is only applicable to coinductive records"
      in
      match Scope.find e.scope name with
      | Some { entity = Global { id; _ }; _ }
        when Ids.mem e.session.coinductive id
             && Session.builtin e "INFINITY" <> Some id -> (
          match datatype_of e id with
          | Some _ when Ids.mem e.session.eta_refused id ->
              useless "ETA pragma conflicts with no-eta-equality declaration"
          | Some info -> info.eta <- true
          | None -> no_record ())
      | Some { entity = Global _; _ } -> no_record ()
      | Some { entity = Constructors _; _ } ->
          warn e token PragmaExpectsDefinedSymbol
            "Target of ETA pragma should be a defined symbol"
      | Some _ ->
          undecided e token UselessPragma;
          undecided e token PragmaExpectsDefinedSymbol
      | None -> warn e token NotInScope ("Not in scope: " ^ name))
  | "INJECTIVE_FOR_INFERENCE" :: _ -> injective_for_inference e ctx token body
  | [ "NOT_PROJECTION_LIKE"; name ] -> not_projection_like e ctx token name
  | "WARNING_ON_IMPORT" :: _ -> import_warning e token body
  | "WARNING_ON_USAGE" :: _ -> usage_warning e ctx token body
  | "DISPLAY" :: head :: _ ->
      (* Agda scope checks the head of a display form's left-hand side; the
         rest of the form, which agx ignores, can raise other warnings. *)
      if
        head.[0] <> '('
        && (not (String.contains head '.'))
        && Scope.find e.scope head = None
      then warn e token NotInScope ("Not in scope: " ^ head)
      else (
        undecided e token UselessPragma;
        undecided e token InvalidDisplayForm;
        undecided e token UnusedVariablesInDisplayForm)
  | ("INLINE" | "NOINLINE" | "STATIC" | "COMPILE") :: _ ->
      (* Agda resolves the name, which may not be in scope or not name a
         definition of the right kind. *)
      List.iter (undecided e token)
        [
          NotInScope;
          UselessPragma;
          PragmaExpectsUnambiguousProjectionOrFunction;
          PragmaCompileWrongName;
        ]
  | ("FOREIGN" | "DISPLAY") :: _ -> ()
  | (("OVERLAPPABLE" | "OVERLAPPING" | "OVERLAPS" | "INCOHERENT") as word)
    :: names ->
      let mode : overlap =
        match word with
        | "OVERLAPPABLE" -> Overlappable
        | "OVERLAPPING" -> Overlapping
        | "OVERLAPS" -> Overlaps
        | _ -> Incoherent
      in
      List.iter
        (fun name ->
          match Scope.find e.scope name with
          | Some { entity = Global { id; _ }; _ } ->
              (* Agda only warns about a pragma for a definition of another
                 module or for one that is no instance, and ignores it. *)
              let own =
                e.qualifier = ""
                || String.starts_with ~prefix:(e.qualifier ^ ".")
                     (Core.global e.core id).name
              in
              if own && Instances.is_instance e id then
                if Ids.mem e.session.overlap id then
                  fail e token ("duplicate overlap pragma for " ^ name)
                else Ids.replace e.session.overlap id mode
              else undecided e token UselessPragma
          | Some { entity = Constructors _; _ } ->
              warn e token UselessPragma
                (word ^ " pragma can only be applied to instances")
          | Some _ -> undecided e token UselessPragma
          | None -> warn e token NotInScope ("Not in scope: " ^ name))
        names
  | word :: _ -> unsupported e token ("pragma " ^ word)
  | [] -> fail e token "empty pragma"
