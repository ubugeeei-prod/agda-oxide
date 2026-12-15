let pragma_body e token =
  let text = Session.text e token in
  if String.length text < 6 || not (String.ends_with ~suffix:"#-}" text) then
    Session.fail e token "malformed pragma";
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
  let core = e.Session.core in
  let need name =
    match Session.builtin e name with
    | Some id -> id
    | None ->
        Session.fail e token
          ("this builtin needs the builtin " ^ name ^ " first")
  in
  let nat = need "NATURAL" in
  let zero = Core.eval core [] (Core.Con (need "ZERO")) in
  let suc value =
    Core.apply core (Core.eval core [] (Core.Con (need "SUC"))) value
  in
  let call id arguments =
    List.fold_left (Core.apply core) (Core.eval core [] (Core.Def id)) arguments
  in
  let f left right = call id [ left; right ] in
  let m = Core.VRigid (0, []) and n = Core.VRigid (1, []) in
  let same = Core.convertible core 2 in
  (* The equations are built only once the type is known to fit: applying a
     function of another type to two arguments need not make sense. *)
  let check result satisfies_equations =
    let type_ =
      Core.Pi
        ( Core.explicit "_",
          Core.Def nat,
          Core.Pi (Core.explicit "_", Core.Def nat, Core.Def result) )
    in
    if
      not
        (Core.convertible core 0 (Core.global core id).Core.type_value
           (Core.eval core [] type_))
    then
      Session.fail e token "this function does not have the type of the builtin";
    if not (satisfies_equations ()) then
      Session.fail e token
        "this function does not satisfy the defining equations of the builtin"
  in
  let boolean name = Core.eval core [] (Core.Con (need name)) in
  match kind with
  | Core.Nat_plus ->
      check nat (fun () ->
          (same (f zero n) n && same (f (suc m) n) (suc (f m n)))
          || (same (f m zero) m && same (f m (suc n)) (suc (f m n))))
  | Core.Nat_minus ->
      check nat (fun () ->
          (* If the second argument is blocked by matching on the first,
             checking the two constructor forms establishes the same base. *)
          (same (f n zero) n
          || (same (f zero zero) zero && same (f (suc n) zero) (suc n)))
          && same (f zero (suc m)) zero
          && same (f (suc n) (suc m)) (f n m))
  | Core.Nat_times ->
      let plus = need "NATPLUS" in
      let step result summand smaller =
        same result (call plus [ summand; smaller ])
        || same result (call plus [ smaller; summand ])
      in
      check nat (fun () ->
          (same (f zero n) zero && step (f (suc m) n) n (f m n))
          || (same (f m zero) zero && step (f m (suc n)) m (f m n)))
  | Core.Nat_equal ->
      let true_ = boolean "TRUE" and false_ = boolean "FALSE" in
      check (need "BOOL") (fun () ->
          same (f zero zero) true_
          && same (f zero (suc n)) false_
          && same (f (suc m) zero) false_
          && same (f (suc m) (suc n)) (f m n))
  | Core.Nat_less ->
      let true_ = boolean "TRUE" and false_ = boolean "FALSE" in
      check (need "BOOL") (fun () ->
          same (f zero zero) false_
          && same (f (suc m) zero) false_
          && same (f zero (suc n)) true_
          && same (f (suc m) (suc n)) (f m n))
  | Core.Nat_div_helper | Core.Nat_mod_helper ->
      (* On four literals the kernel divides instead of running the clauses. *)
      let k = Core.VRigid (0, []) and m = Core.VRigid (1, []) in
      let n = Core.VRigid (2, []) and j = Core.VRigid (3, []) in
      let g k m n j = call id [ k; m; n; j ] in
      let arrow codomain =
        Core.Pi (Core.explicit "_", Core.Def nat, codomain)
      in
      if
        not
          (Core.convertible core 0 (Core.global core id).Core.type_value
             (Core.eval core [] (arrow (arrow (arrow (arrow (Core.Def nat)))))))
      then
        Session.fail e token
          "this function does not have the type of the builtin";
      let equations =
        if kind = Core.Nat_div_helper then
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
            Session.fail e token
              "this function does not satisfy the defining equations of the \
               builtin")
        equations

let primitive_identity e token name =
  match (Session.builtin e "EQUALITY", Session.standard_equality e) with
  | None, _ -> Session.fail e token (name ^ " needs the EQUALITY builtin")
  | Some _, None ->
      Session.fail e token (name ^ " needs the standard equality type")
  | Some _, Some identity -> identity

(* Primitive declarations install kernel operations only after checking their
   complete dependent types. *)
let strict_primitive e token name type_ =
  let core = e.Session.core in
  let level = Core.Def Core.level_type in
  let set index = Core.Sort (Core.Universe (Core.Var index)) in
  let hidden name domain body =
    Core.Pi
      ( { (Core.explicit name) with Core.visibility = Core.Implicit },
        domain,
        body )
  in
  let explicit_pi name domain body =
    Core.Pi (Core.explicit name, domain, body)
  in
  let apply fn arguments =
    List.fold_left (fun fn argument -> Core.App (fn, argument)) fn arguments
  in
  let has_type actual expected =
    Core.convertible core 0 actual (Core.eval core [] expected)
  in
  let dependent_function result =
    hidden "a" level
      (hidden "b" level
         (hidden "A" (set 1)
            (hidden "B"
               (explicit_pi "y" (Core.Var 0) (set 2))
               (explicit_pi "x" (Core.Var 1)
                  (explicit_pi "f"
                     (explicit_pi "y" (Core.Var 2)
                        (Core.App (Core.Var 2, Core.Var 0)))
                     result)))))
  in
  let result = Core.App (Core.Var 2, Core.Var 1) in
  let strict, expected =
    match name with
    | "primForce" -> (Core.Force, dependent_function result)
    | "primForceLemma" ->
        let force =
          match Scope.find e.scope "primForce" with
          | Some
              {
                entity =
                  Session.Global
                    { id; prefix = 0; parameters = 0; reexported = false };
                _;
              }
            when (Core.global core id).Core.definition
                 = Core.Primitive (Core.Strict Core.Force) ->
              Core.Def id
          | _ -> Session.fail e token "primForceLemma needs primForce in scope"
        in
        let equality, refl = primitive_identity e token name in
        let lhs =
          apply force
            [
              Core.Var 5;
              Core.Var 4;
              Core.Var 3;
              Core.Var 2;
              Core.Var 1;
              Core.Var 0;
            ]
        in
        let rhs = Core.App (Core.Var 0, Core.Var 1) in
        ( Core.Force_lemma refl,
          dependent_function
            (apply (Core.Def equality) [ Core.Var 4; result; lhs; rhs ]) )
    | _ -> Session.unsupported e token ("primitive " ^ name)
  in
  if not (has_type type_ expected) then
    Session.fail e token (name ^ " does not have the type of the primitive");
  Core.Primitive (Core.Strict strict)

(* Signatures of floating-point and reflection primitives, including the
   ones which stay neutral during evaluation. *)
let builtin_signature e token name =
  let known name =
    match Session.builtin e name with
    | Some id -> Core.Def id
    | None -> Session.fail e token ("primitive needs the " ^ name ^ " builtin")
  in
  let arrow domain codomain = Core.Pi (Core.explicit "", domain, codomain) in
  let zero = Core.Def Core.level_zero in
  let maybe item = Core.App (Core.App (known "MAYBE", zero), item) in
  let pair first second =
    Core.App
      ( Core.App (Core.App (Core.App (known "SIGMA", zero), zero), first),
        Core.Lam (Core.explicit "_", second) )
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
  if kan && not (String.equal e.Session.qualifier "Agda.Primitive.Cubical") then
    Session.fail e token (name ^ " is declared only by Agda.Primitive.Cubical");
  let known name =
    match Session.builtin e name with
    | Some id -> Core.Def id
    | None -> Session.fail e token ("primitive needs the " ^ name ^ " builtin")
  in
  let pi visibility name domain body =
    Core.Pi ({ (Core.explicit name) with Core.visibility }, domain, body)
  in
  let explicit = pi Core.Explicit and implicit = pi Core.Implicit in
  let interval () = known "INTERVAL" in
  let partial level face type_ =
    Core.App (Core.App (Core.App (known "PARTIAL", level), face), type_)
  in
  let family () =
    (* ℓ : I → Level and A : (i : I) → Set (ℓ i). *)
    explicit "A"
      (explicit "i" (interval ())
         (Core.Sort (Core.Universe (Core.App (Core.Var 1, Core.Var 0)))))
  in
  match name with
  | "primHComp" ->
      Some
        (implicit "ℓ" (Core.Def Core.level_type)
           (implicit "A" (Core.Sort (Core.Universe (Core.Var 0)))
              (implicit "φ" (interval ())
                 (explicit "u"
                    (explicit "i" (interval ())
                       (partial (Core.Var 3) (Core.Var 1) (Core.Var 2)))
                    (explicit "a" (Core.Var 2) (Core.Var 3))))))
  | "primTransp" ->
      Some
        (implicit "ℓ"
           (explicit "_" (interval ()) (Core.Def Core.level_type))
           (family ()
              (explicit "φ" (interval ())
                 (explicit "a"
                    (Core.App (Core.Var 1, known "IZERO"))
                    (Core.App (Core.Var 2, known "IONE"))))))
  | "primComp" ->
      Some
        (implicit "ℓ"
           (explicit "_" (interval ()) (Core.Def Core.level_type))
           (family ()
              (implicit "φ" (interval ())
                 (explicit "u"
                    (explicit "i" (interval ())
                       (partial
                          (Core.App (Core.Var 3, Core.Var 0))
                          (Core.Var 1)
                          (Core.App (Core.Var 2, Core.Var 0))))
                    (explicit "a"
                       (Core.App (Core.Var 2, known "IZERO"))
                       (Core.App (Core.Var 3, known "IONE")))))))
  | _ -> None

let require_embedded e token name module_name =
  match Library.find module_name with
  | Some source
    when String.equal e.Session.qualifier module_name
         && String.equal source (Source.bytes (Lex.source e.tokens)) ->
      ()
  | _ -> Session.fail e token (name ^ " is declared only by " ^ module_name)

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
    let equality, refl = primitive_identity e token name in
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
      let equality, refl = primitive_identity e token name in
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
      require_embedded e token name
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
      match builtin_signature e token name with
      | Some type_ -> validate type_ (reduction ())
      | None -> strict_primitive e token name expected)

(* Once Agda.Primitive.Cubical has declared [primTransp] and then
   [primHComp] as [composition], [primComp] reduces to them. *)
let complete_composition e names ~composition =
  match (Session.builtin e "primComp", Session.builtin e "primTransp") with
  | Some id, Some transport ->
      (Core.global e.Session.core id).Core.definition <-
        Core.Primitive
          (Core.Kan (Core.Composition { transport; composition }, names))
  | _ -> ()

(* Agda's own condition on an EQUALITY binding, from [bindBuiltinEquality]:
   a datatype whose type ends in [(x y : A) → Set _], with one constructor
   that takes at most one argument of the last parameter's type and relates
   the last variable in scope to itself. *)
let equality_problem e id (info : Core.datatype) =
  let core = e.Session.core in
  let rec telescope size domains value =
    match Core.force core value with
    | Core.VPi (_, domain, body) ->
        telescope (size + 1) (domain :: domains)
          (Core.instantiate core body (Core.VRigid (size, [])))
    | target -> (size, domains, target)
  in
  let variable level value =
    match Core.force core value with
    | Core.VRigid (found, []) -> found = level
    | _ -> false
  in
  let size, domains, _ = telescope 0 [] (Core.global core id).Core.type_value in
  match domains with
  | last :: previous :: _
    when variable (size - 3) previous && variable (size - 3) last -> (
      if info.Core.record then
        Some "EQUALITY must be a data type with a single constructor"
      else
        let size, domains, target =
          telescope 0 []
            (Core.global core info.constructors.(0)).Core.type_value
        in
        let arguments_fit =
          match size - info.parameters with
          | 0 -> true
          | 1 -> variable (size - 2) (List.hd domains)
          | _ -> false
        in
        match target with
        | Core.VDef (_, spine) when arguments_fit -> (
            (* A spine lists the last argument first. *)
            match spine with
            | Core.EApp right :: Core.EApp left :: _
              when let right = Core.force_operand e.Session.core right in
                   let left = Core.force_operand e.Session.core left in
                   variable (size - 1) left && variable (size - 1) right ->
                None
            | _ -> Some "wrong type of constructor of EQUALITY")
        | _ -> Some "wrong type of constructor of EQUALITY")
  | _ -> Some "the type of EQUALITY must be a polymorphic relation"

(* LIST and MAYBE: [D {a} (A : Set a) : Set a] as in Agda.Builtin, or
   [D (A : Set) : Set]. Each of [bodies] gives a constructor's type below the
   parameters from [D] applied to them under a number of further binders; the
   element type is [Var 0] directly below the parameters. *)
let element_container e id (info : Core.datatype) constructors bodies =
  let core = e.Session.core in
  let hidden name domain body =
    Core.Pi
      ( { (Core.explicit name) with Core.visibility = Core.Implicit },
        domain,
        body )
  in
  let set index = Core.Sort (Core.Universe (Core.Var index)) in
  let set_zero = Core.Sort (Core.Universe (Core.Def Core.level_zero)) in
  let level = Core.Def Core.level_type in
  let has_type id expected =
    Core.convertible core 0 (Core.global core id).Core.type_value
      (Core.eval core [] expected)
  in
  let shape =
    match info.Core.parameters with
    | 2 ->
        Some
          ( hidden "a" level (Core.Pi (Core.explicit "A", set 0, set 1)),
            (fun body -> hidden "a" level (hidden "A" (set 0) body)),
            fun under ->
              Core.App
                (Core.App (Core.Def id, Core.Var (under + 1)), Core.Var under)
          )
    | 1 ->
        Some
          ( Core.Pi (Core.explicit "A", set_zero, set_zero),
            (fun body -> hidden "A" set_zero body),
            fun under -> Core.App (Core.Def id, Core.Var under) )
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
  let core = e.Session.core in
  let id =
    match Scope.find e.scope name with
    | Some { entity = Session.Global { id; _ }; _ }
      when (Core.global core id).Core.definition = Core.Axiom ->
        id
    | _ ->
        Session.fail e token ("the builtin " ^ builtin ^ " must be a postulate")
  in
  let known required =
    match Session.builtin e required with
    | Some id -> id
    | None ->
        Session.fail e token
          (Printf.sprintf "the builtin %s must be bound before %s" required
             builtin)
  in
  let hidden name =
    { (Core.explicit name) with Core.visibility = Core.Implicit }
  in
  let level = Core.Def Core.level_type in
  let set level = Core.Sort (Core.Universe level) in
  let infinity inf level content =
    Core.App (Core.App (Core.Def inf, level), content)
  in
  let check expected =
    if not (has_type id expected) then
      Session.fail e token
        (Printf.sprintf "the builtin %s does not have the type Agda gives it"
           builtin)
  in
  match builtin with
  | "INFINITY" ->
      check
        (Core.Pi
           ( hidden "a",
             level,
             Core.Pi (Core.explicit "A", set (Core.Var 0), set (Core.Var 1)) ));
      bind builtin id
  | "SHARP" ->
      let inf = known "INFINITY" in
      check
        (Core.Pi
           ( hidden "a",
             level,
             Core.Pi
               ( hidden "A",
                 set (Core.Var 0),
                 Core.Pi
                   ( Core.explicit "x",
                     Core.Var 0,
                     infinity inf (Core.Var 2) (Core.Var 1) ) ) ));
      (Core.global core inf).Core.definition <-
        Core.Datatype
          {
            Core.parameters = 2;
            Core.indices = 0;
            Core.constructors = [| id |];
            Core.record = true;
            Core.eta = false;
            Core.projections = [||];
            Core.transport_parameters = [||];
            Core.irrelevant = [||];
            Core.positive = [| true; true |];
            Core.defined = true;
          };
      (Core.global core id).Core.definition <-
        Core.Constructor
          {
            Core.datatype = inf;
            Core.ordinal = 0;
            Core.parameters = 2;
            Core.fields = 1;
            Core.index_fields = None;
          };
      Session.Ids.replace e.session.coinductive inf ();
      Session.Ids.replace e.session.unmatchable inf ();
      bind builtin id
  | _ ->
      let inf = known "INFINITY" in
      ignore (known "SHARP");
      check
        (Core.Pi
           ( hidden "a",
             level,
             Core.Pi
               ( hidden "A",
                 set (Core.Var 0),
                 Core.Pi
                   ( Core.explicit "x",
                     infinity inf (Core.Var 1) (Core.Var 0),
                     Core.Var 1 ) ) ));
      let info = Option.get (Session.datatype_of e inf) in
      (Core.global core id).Core.definition <-
        Core.Function
          {
            Core.tree =
              Some
                (Core.Bind
                   (Core.Bind
                      (Core.Bind (Core.Body (Core.Proj (Core.Var 0, 0, id))))));
            Core.constant = None;
            Core.builtin = None;
          };
      info.Core.projections <- [| id |];
      info.irrelevant <- [| false |];
      Session.Ids.replace e.session.fields id (inf, 0);
      Session.Ids.replace e.session.field_names id ();
      bind builtin id

(* The builtins of Agda.Primitive.Cubical. Upstream binds them only under a
   cubical mode, and it loads that module before every cubical module, so
   binding them anywhere else repeats the binding. agx embeds that module
   verbatim, so the postulates it binds have upstream's types. *)
let cubical_builtin e token kind =
  if Options.cubical e.Session.options = `None then
    Session.fail e token
      ("the " ^ kind ^ " builtin needs --cubical or --erased-cubical");
  let home =
    if kind = "SUB" || kind = "SUBIN" then "Agda.Builtin.Cubical.Sub"
    else "Agda.Primitive.Cubical"
  in
  if not (String.equal e.qualifier home) then
    Session.fail e token
      ("Duplicate binding for built-in thing " ^ kind ^ ", previous binding to "
     ^ home);
  if Interface.bound e.session.view kind <> None then
    Session.fail e token ("duplicate binding for builtin " ^ kind)

let cubical_known e token kind name =
  match Session.builtin e name with
  | Some id -> id
  | None -> Session.fail e token (kind ^ " needs the " ^ name ^ " builtin")

(* Conversion compares partial elements and paths by these builtins. *)
let bind_faces (core : Core.t) kind id =
  let faces = core.Core.faces in
  match kind with
  | "IZERO" ->
      core.faces <-
        {
          faces with
          Core.endpoints = { faces.Core.endpoints with Core.zero = id };
        }
  | "IONE" ->
      core.faces <-
        { faces with Core.endpoints = { faces.endpoints with Core.one = id } }
  | "ISONE" -> core.faces <- { faces with Core.is_one = id }
  | "PATHP" -> core.faces <- { faces with Core.path = id }
  | _ -> ()

(* The builtins that introduce their names: the sort [IUniv], the interval
   [I], its endpoints, [IsOne], and the partial element types. *)
let interval_builtin e token kind name =
  cubical_builtin e token kind;
  Session.fresh e token name Session.Definition;
  let add type_ definition =
    let id =
      Core.add_global e.Session.core ~name:(Session.qualified e name) ~type_
        ~type_value:(Core.eval e.core [] type_)
        definition
    in
    Session.declare e name (Session.global_entity id 0 0);
    bind_faces e.core kind id;
    Session.happened e (Interface.Bound (kind, id))
  in
  let known name = Core.Def (cubical_known e token kind name) in
  let hidden name domain body =
    Core.Pi
      ( { (Core.explicit name) with Core.visibility = Core.Implicit },
        domain,
        body )
  in
  let explicit name domain body = Core.Pi (Core.explicit name, domain, body) in
  (* [Partial φ A] and [PartialP φ A] are [.(o : IsOne φ) → A] and
     [.(o : IsOne φ) → A o], as upstream [primPartial'] and
     [primPartialP'] compute them. *)
  let partial ~dependent =
    let is_one = known "ISONE" in
    let proof = { (Core.explicit "o") with Core.irrelevant = true } in
    let family =
      if dependent then
        Core.Pi
          ( proof,
            Core.App (is_one, Core.Var 0),
            Core.Sort (Core.Universe (Core.Var 2)) )
      else Core.Sort (Core.Universe (Core.Var 1))
    in
    let codomain =
      if dependent then
        Core.App (Core.Var 1, Core.App (Core.Def Core.erased, Core.Var 0))
      else Core.Var 1
    in
    add
      (hidden "a" (Core.Def Core.level_type)
         (explicit "φ" (known "INTERVAL")
            (explicit "A" family (Core.Sort (Core.Strict (Core.Var 2))))))
      (Core.Function
         {
           Core.tree =
             Some
               (Core.Bind
                  (Core.Bind
                     (Core.Bind
                        (Core.Body
                           (Core.Pi
                              (proof, Core.App (is_one, Core.Var 1), codomain))))));
           Core.constant = None;
           Core.builtin = None;
         })
  in
  match kind with
  | "CUBEINTERVALUNIV" ->
      Session.declare e name (Session.Sort_name Session.Interval_universe_name)
  | "INTERVAL" ->
      add (Core.Sort Core.Interval_universe) (Core.Primitive Core.Interval_type)
  | "IZERO" -> add (known "INTERVAL") (Core.Primitive Core.Interval_zero)
  | "IONE" -> add (known "INTERVAL") (Core.Primitive Core.Interval_one)
  | "ISONE" ->
      add
        (Core.Pi
           ( Core.explicit "_",
             known "INTERVAL",
             Core.Sort (Core.Strict (Core.Def Core.level_zero)) ))
        Core.Axiom
  | "PARTIAL" -> partial ~dependent:false
  | "SUB" ->
      (* [Sub : {ℓ} (A : Set ℓ) (φ : I) → Partial φ A → SSet ℓ]. *)
      add
        (hidden "ℓ" (Core.Def Core.level_type)
           (explicit "A" (Core.Sort (Core.Universe (Core.Var 0)))
              (explicit "φ" (known "INTERVAL")
                 (explicit "u"
                    (Core.App
                       ( Core.App
                           (Core.App (known "PARTIAL", Core.Var 2), Core.Var 0),
                         Core.Var 1 ))
                    (Core.Sort (Core.Strict (Core.Var 3)))))))
        Core.Axiom
  | _ -> partial ~dependent:true

(* The builtins of Agda.Primitive.Cubical that name its postulates. The
   simple ones are checked against upstream's types. *)
let cubical_postulate e token kind name =
  cubical_builtin e token kind;
  let id =
    match Scope.find e.Session.scope name with
    | Some { entity = Session.Global { id; _ }; _ }
      when (Core.global e.core id).Core.definition = Core.Axiom ->
        id
    | _ -> Session.fail e token (kind ^ " needs a postulate")
  in
  let known name = Core.Def (cubical_known e token kind name) in
  let is_one phi = Core.App (known "ISONE", phi) in
  let interval = known "INTERVAL" in
  let explicit name domain body = Core.Pi (Core.explicit name, domain, body) in
  let join left right = Core.App (Core.App (known "primIMax", left), right) in
  let expected =
    match kind with
    | "ITISONE" -> Some (is_one (known "IONE"))
    | "ISONE1" | "ISONE2" ->
        let side = if kind = "ISONE1" then Core.Var 1 else Core.Var 0 in
        Some
          (explicit "i" interval
             (explicit "j" interval
                (explicit "_" (is_one side)
                   (is_one (join (Core.Var 2) (Core.Var 1))))))
    | "SUBIN" ->
        (* [{ℓ} {A : Set ℓ} {φ : I} (x : A) → Sub A φ (λ _ → x)]. *)
        let implicit name domain body =
          Core.Pi
            ( { (Core.explicit name) with Core.visibility = Core.Implicit },
              domain,
              body )
        in
        let constant =
          Core.Lam
            ({ (Core.explicit "_") with Core.irrelevant = true }, Core.Var 1)
        in
        Some
          (implicit "ℓ" (Core.Def Core.level_type)
             (implicit "A" (Core.Sort (Core.Universe (Core.Var 0)))
                (implicit "φ" interval
                   (explicit "x" (Core.Var 1)
                      (Core.App
                         ( Core.App
                             ( Core.App
                                 (Core.App (known "SUB", Core.Var 3), Core.Var 2),
                               Core.Var 1 ),
                           constant ))))))
    | "PATHP" ->
        let set index = Core.Sort (Core.Universe (Core.Var index)) in
        let at index endpoint = Core.App (Core.Var index, known endpoint) in
        Some
          (Core.Pi
             ( { (Core.explicit "a") with Core.visibility = Core.Implicit },
               Core.Def Core.level_type,
               explicit "A"
                 (explicit "_" interval (set 1))
                 (explicit "_" (at 0 "IZERO")
                    (explicit "_" (at 1 "IONE") (set 3))) ))
    | _ -> None
  in
  (match expected with
  | Some expected
    when not
           (Core.convertible e.core 0 (Core.global e.core id).Core.type_value
              (Core.eval e.core [] expected)) ->
      Session.fail e token (kind ^ " does not have the type of the builtin")
  | _ -> ());
  Session.happened e (Interface.Bound (kind, id));
  if kind = "PATHP" then (
    let () = bind_faces e.core kind id in
    (* As in Agda's builtinPathPHook, the family occurs strictly
       positively. Neither endpoint inherits that polarity. *)
    let () =
      Session.Ids.replace e.session.occurrences id
        [| Session.Unused; Session.Strict_pos; Session.Mixed; Session.Mixed |]
    in
    (* The hidden primitive of path application:
       [{ℓ} {A : I → Set ℓ} {x : A i0} {y : A i1} → PathP A x y → (r : I) →
       A r]. *)
    let implicit name domain body =
      Core.Pi
        ( { (Core.explicit name) with Core.visibility = Core.Implicit },
          domain,
          body )
    in
    let at index endpoint = Core.App (Core.Var index, known endpoint) in
    let path =
      Core.App
        ( Core.App
            ( Core.App (Core.App (Core.Def id, Core.Var 3), Core.Var 2),
              Core.Var 1 ),
          Core.Var 0 )
    in
    let type_ =
      implicit "ℓ" (Core.Def Core.level_type)
        (implicit "A"
           (explicit "_" interval (Core.Sort (Core.Universe (Core.Var 1))))
           (implicit "x" (at 0 "IZERO")
              (implicit "y" (at 1 "IONE")
                 (explicit "p" path
                    (explicit "r" interval (Core.App (Core.Var 4, Core.Var 0)))))))
    in
    let apply =
      Core.add_global e.core
        ~name:(Session.qualified e "PathP.apply")
        ~type_
        ~type_value:(Core.eval e.core [] type_)
        (Core.Primitive Core.Path_apply)
    in
    e.core.faces <- { e.core.faces with Core.path_elim = apply };
    Session.happened e (Interface.Bound ("PATHAPPLY", apply)))

let builtin_module e = String.starts_with ~prefix:"<builtin>/" e.Session.path

(* The field types of Agda.Builtin.Reflection. Resolve names at the role
   pragma, after the mutually recursive datatypes have been bound. *)
type reflection_field =
  | Builtin of string
  | Container of string * reflection_field
  | Pair of reflection_field * reflection_field

type reflection_shape =
  | Wrapper of string * string
  | Closed of (string * reflection_field list) list

let reflection_data =
  let enum names = Closed (List.map (fun name -> (name, [])) names) in
  let list t = Container ("LIST", t) and arg t = Container ("ARG", t) in
  let nat = Builtin "NATURAL"
  and name = Builtin "QNAME"
  and meta = Builtin "AGDAMETA" in
  let term = Builtin "AGDATERM" and pattern = Builtin "AGDAPATTERN" in
  let clause = Builtin "AGDACLAUSE" and literal = Builtin "AGDALITERAL" in
  let arguments = list (arg term) and abstraction = Container ("ABS", term) in
  let telescope = list (Pair (Builtin "STRING", arg term)) in
  let patterns = list (arg pattern) in
  let blockers = list (Builtin "AGDABLOCKER") in
  [
    ("ASSOC", enum [ "ASSOCLEFT"; "ASSOCRIGHT"; "ASSOCNON" ]);
    ( "PRECEDENCE",
      Closed [ ("PRECRELATED", [ Builtin "FLOAT" ]); ("PRECUNRELATED", []) ] );
    ( "FIXITY",
      Closed [ ("FIXITYFIXITY", [ Builtin "ASSOC"; Builtin "PRECEDENCE" ]) ] );
    ("HIDING", enum [ "VISIBLE"; "HIDDEN"; "INSTANCE" ]);
    ("RELEVANCE", enum [ "RELEVANT"; "IRRELEVANT" ]);
    ("QUANTITY", enum [ "QUANTITY-0"; "QUANTITY-ω" ]);
    ( "MODALITY",
      Closed
        [
          ("MODALITY-CONSTRUCTOR", [ Builtin "RELEVANCE"; Builtin "QUANTITY" ]);
        ] );
    ( "ARGINFO",
      Closed [ ("ARGARGINFO", [ Builtin "HIDING"; Builtin "MODALITY" ]) ] );
    ("ARG", Wrapper ("ARGARG", "ARGINFO"));
    ( "AGDABLOCKER",
      Closed
        [
          ("AGDABLOCKERANY", [ blockers ]);
          ("AGDABLOCKERALL", [ blockers ]);
          ("AGDABLOCKERMETA", [ meta ]);
        ] );
    ("ABS", Wrapper ("ABSABS", "STRING"));
    ( "AGDALITERAL",
      Closed
        [
          ("AGDALITNAT", [ nat ]);
          ("AGDALITWORD64", [ Builtin "WORD64" ]);
          ("AGDALITFLOAT", [ Builtin "FLOAT" ]);
          ("AGDALITCHAR", [ Builtin "CHAR" ]);
          ("AGDALITSTRING", [ Builtin "STRING" ]);
          ("AGDALITQNAME", [ name ]);
          ("AGDALITMETA", [ meta ]);
        ] );
    ( "AGDATERM",
      Closed
        [
          ("AGDATERMVAR", [ nat; arguments ]);
          ("AGDATERMCON", [ name; arguments ]);
          ("AGDATERMDEF", [ name; arguments ]);
          ("AGDATERMMETA", [ meta; arguments ]);
          ("AGDATERMLAM", [ Builtin "HIDING"; abstraction ]);
          ("AGDATERMEXTLAM", [ list clause; arguments ]);
          ("AGDATERMPI", [ arg term; abstraction ]);
          ("AGDATERMSORT", [ Builtin "AGDASORT" ]);
          ("AGDATERMLIT", [ literal ]);
          ("AGDATERMUNSUPPORTED", []);
        ] );
    ( "AGDASORT",
      Closed
        [
          ("AGDASORTSET", [ term ]);
          ("AGDASORTLIT", [ nat ]);
          ("AGDASORTPROP", [ term ]);
          ("AGDASORTPROPLIT", [ nat ]);
          ("AGDASORTINF", [ nat ]);
          ("AGDASORTUNSUPPORTED", []);
        ] );
    ( "AGDAPATTERN",
      Closed
        [
          ("AGDAPATCON", [ name; patterns ]);
          ("AGDAPATDOT", [ term ]);
          ("AGDAPATVAR", [ nat ]);
          ("AGDAPATLIT", [ literal ]);
          ("AGDAPATPROJ", [ name ]);
          ("AGDAPATABSURD", [ nat ]);
        ] );
    ( "AGDACLAUSE",
      Closed
        [
          ("AGDACLAUSECLAUSE", [ telescope; patterns; term ]);
          ("AGDACLAUSEABSURD", [ telescope; patterns ]);
        ] );
    ( "AGDADEFINITION",
      Closed
        [
          ("AGDADEFINITIONFUNDEF", [ list clause ]);
          ("AGDADEFINITIONDATADEF", [ nat; list name ]);
          ("AGDADEFINITIONRECORDDEF", [ name; list (arg name) ]);
          ("AGDADEFINITIONDATACONSTRUCTOR", [ name; Builtin "QUANTITY" ]);
          ("AGDADEFINITIONPOSTULATE", []);
          ("AGDADEFINITIONPRIMITIVE", []);
        ] );
    ( "AGDAERRORPART",
      Closed
        [
          ("AGDAERRORPARTSTRING", [ Builtin "STRING" ]);
          ("AGDAERRORPARTTERM", [ term ]);
          ("AGDAERRORPARTPATT", [ pattern ]);
          ("AGDAERRORPARTNAME", [ name ]);
        ] );
  ]

(* A wrapper's only constructor is checked with its parameter telescope
   when binding the parent. *)
let reflection_roles =
  List.concat_map
    (function
      | parent, Wrapper (role, _) -> [ (role, (parent, None)) ]
      | parent, Closed roles ->
          List.map (fun (role, fields) -> (role, (parent, Some fields))) roles)
    reflection_data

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
  let core = e.Session.core in
  if not (Options.sized_types e.options) then
    Session.fail e token
      ("Option --sized-types needed to declare size BUILTIN " ^ builtin);
  let known required =
    match Session.builtin e required with
    | Some id -> Core.Def id
    | None ->
        Session.fail e token
          (Printf.sprintf "the builtin %s must be bound before %s" required
             builtin)
  in
  let arrow domain codomain = Core.Pi (Core.explicit "_", domain, codomain) in
  let size_universe = Core.Sort Core.Size_universe in
  let type_, definition =
    match builtin with
    | "SIZEUNIV" ->
        ( Core.Sort (Core.Omega 0),
          Core.Function
            {
              Core.tree = None;
              Core.constant = Some (Core.VSort Core.VSize_universe);
              Core.builtin = None;
            } )
    | "SIZE" -> (size_universe, Core.Axiom)
    | "SIZELT" -> (arrow (known "SIZE") size_universe, Core.Axiom)
    | "SIZESUC" -> (arrow (known "SIZE") (known "SIZE"), Core.Axiom)
    | "SIZEINF" -> (known "SIZE", Core.Axiom)
    | _ ->
        (arrow (known "SIZE") (arrow (known "SIZE") (known "SIZE")), Core.Axiom)
  in
  Session.fresh e token name Session.Definition;
  let id =
    Core.add_global core ~name:(Session.qualified e name) ~type_
      ~type_value:(Core.eval core [] type_) definition
  in
  if e.root then e.session.definitions <- e.session.definitions + 1;
  bind builtin id;
  Session.declare e name (Session.global_entity id 0 0)

(* Reflected arguments and abstractions store one closed annotation before
   the payload. The constructor quantifies both parameters implicitly. *)
let reflection_container e token builtin id (info : Core.datatype) annotation =
  let field =
    match Session.builtin e annotation with
    | Some id -> Core.Def id
    | None -> Session.fail e token (builtin ^ " needs " ^ annotation)
  in
  let arrow domain body = Core.Pi (Core.explicit "_", domain, body) in
  if
    not
      (info.defined && info.parameters = 2
      && element_container e id info info.constructors
           [ (fun applied -> arrow field (arrow (Core.Var 1) (applied 2))) ])
  then
    Session.fail e token
      (builtin ^ " needs a universe-polymorphic wrapper with a " ^ annotation
     ^ " field")

let reflection_field e token builtin field =
  let known name =
    match Session.builtin e name with
    | Some id -> id
    | None -> Session.fail e token (builtin ^ " needs " ^ name)
  in
  let zero = Core.Def Core.level_zero in
  let rec resolve = function
    | Builtin name -> Core.Def (known name)
    | Container (name, item) ->
        let id = known name in
        (* LIST also admits a monomorphic declaration. *)
        let head =
          if (Core.datatype_info e.Session.core id).Core.parameters = 1 then
            Core.Def id
          else Core.App (Core.Def id, zero)
        in
        Core.App (head, resolve item)
    | Pair (left, right) ->
        let sigma =
          Core.App (Core.App (Core.Def (known "SIGMA"), zero), zero)
        in
        Core.App
          ( Core.App (sigma, resolve left),
            Core.Lam (Core.explicit "_", resolve right) )
  in
  resolve field

(* A TC postulate fixes both the universe arguments consumed by the
   interpreter and the type of its result. Check the whole signature,
   including for operations that cannot yet be executed. *)
let reflection_operation e token builtin =
  let field = reflection_field e token builtin in
  let list t = Container ("LIST", t) and arg t = Container ("ARG", t) in
  let nat = Builtin "NATURAL" and name = Builtin "QNAME" in
  let term = Builtin "AGDATERM" and unit = Builtin "UNIT" in
  let bool = Builtin "BOOL" and string = Builtin "STRING" in
  let errors = list (Builtin "AGDAERRORPART") in
  let telescope = list (Pair (string, arg term)) in
  let reduce_defs = Pair (bool, list name) in
  let level = Core.Def Core.level_type and zero = Core.Def Core.level_zero in
  let var n = Core.Var n in
  let set n = Core.Sort (Core.Universe (var n)) in
  let hidden domain body =
    Core.Pi
      ( { (Core.explicit "_") with Core.visibility = Core.Implicit },
        domain,
        body )
  in
  let arrow domain body = Core.Pi (Core.explicit "_", domain, body) in
  let args fields body =
    List.fold_right (fun item body -> arrow (field item) body) fields body
  in
  let tc l a = Core.App (Core.App (field (Builtin "AGDATCM"), l), a) in
  let plain fields result = args fields (tc zero (field result)) in
  (* Under {a : Level} {A : Set a} and [n] further binders. *)
  let poly body = hidden level (hidden (set 0) body) in
  let action n = tc (var (n + 1)) (var n) in
  let under fields =
    let n = List.length fields in
    poly (args fields (arrow (action n) (action (n + 1))))
  in
  match builtin with
  | "AGDATCM" -> hidden level (arrow (set 0) (set 1))
  | "AGDATCMRETURN" -> poly (arrow (var 0) (action 1))
  | "AGDATCMBIND" ->
      (* {a b} {A : Set a} {B : Set b} → TC A → (A → TC B) → TC B *)
      let result = tc (var 4) (var 2) in
      let continuation = arrow (var 2) result in
      hidden level
        (hidden level
           (hidden (set 1)
              (hidden (set 1)
                 (arrow (tc (var 3) (var 1)) (arrow continuation result)))))
  | "AGDATCMUNIFY" -> plain [ term; term ] unit
  | "AGDATCMTYPEERROR" -> poly (arrow (field errors) (action 1))
  | "AGDATCMINFERTYPE" | "AGDATCMNORMALISE" | "AGDATCMREDUCE" ->
      plain [ term ] term
  | "AGDATCMCHECKTYPE" -> plain [ term; term ] term
  | "AGDATCMCATCHERROR" -> poly (arrow (action 0) (arrow (action 1) (action 2)))
  | "AGDATCMQUOTETERM" -> poly (arrow (var 0) (plain [] term))
  | "AGDATCMUNQUOTETERM" -> poly (arrow (field term) (action 1))
  | "AGDATCMQUOTEOMEGATERM" ->
      hidden (Core.Sort (Core.Omega 0)) (arrow (var 0) (plain [] term))
  | "AGDATCMGETCONTEXT" -> plain [] telescope
  | "AGDATCMEXTENDCONTEXT" -> under [ string; arg term ]
  | "AGDATCMINCONTEXT" -> under [ telescope ]
  | "AGDATCMFRESHNAME" -> plain [ string ] name
  | "AGDATCMDECLAREDEF" | "AGDATCMDECLAREPOSTULATE" ->
      plain [ arg name; term ] unit
  | "AGDATCMDECLAREDATA" -> plain [ name; nat; term ] unit
  | "AGDATCMDEFINEDATA" ->
      plain [ name; list (Pair (name, Pair (Builtin "QUANTITY", term))) ] unit
  | "AGDATCMDEFINEFUN" -> plain [ name; list (Builtin "AGDACLAUSE") ] unit
  | "AGDATCMGETTYPE" -> plain [ name ] term
  | "AGDATCMGETDEFINITION" -> plain [ name ] (Builtin "AGDADEFINITION")
  | "AGDATCMBLOCK" -> poly (arrow (field (Builtin "AGDABLOCKER")) (action 1))
  | "AGDATCMCOMMIT" | "AGDATCMSOLVEINSTANCES" -> plain [] unit
  | "AGDATCMISMACRO" -> plain [ name ] bool
  | "AGDATCMPRAGMAFOREIGN" -> plain [ string; string ] unit
  | "AGDATCMPRAGMACOMPILE" -> plain [ string; name; string ] unit
  | "AGDATCMWITHNORMALISATION" | "AGDATCMWITHRECONSTRUCTED"
  | "AGDATCMWITHEXPANDLAST" ->
      under [ bool ]
  | "AGDATCMWITHREDUCEDEFS" -> under [ reduce_defs ]
  | "AGDATCMASKNORMALISATION" | "AGDATCMASKRECONSTRUCTED"
  | "AGDATCMASKEXPANDLAST" ->
      plain [] bool
  | "AGDATCMASKREDUCEDEFS" -> plain [] reduce_defs
  | "AGDATCMFORMATERRORPARTS" -> plain [ errors ] string
  | "AGDATCMDEBUGPRINT" -> plain [ string; nat; errors ] unit
  | "AGDATCMNOCONSTRAINTS" | "AGDATCMWORKONTYPES" -> under []
  | "AGDATCMRUNSPECULATIVE" ->
      let sigma = Core.App (Core.App (field (Builtin "SIGMA"), var 1), zero) in
      let pair =
        Core.App
          (Core.App (sigma, var 0), Core.Lam (Core.explicit "_", field bool))
      in
      poly (arrow (tc (var 1) pair) (action 1))
  | "AGDATCMGETINSTANCES" -> plain [ Builtin "AGDAMETA" ] (list term)
  | "AGDATCMCHECKFROMSTRING" -> plain [ string; term ] term
  | "AGDATCMEXEC" ->
      plain [ string; list string; string ] (Pair (nat, Pair (string, string)))
  | _ -> Session.unsupported e token ("builtin " ^ builtin)

let bind_builtin e token builtin name =
  let core = e.Session.core in
  let once builtin ~own ~session =
    if own || (session && not (Session.library_module e)) then
      Session.fail e token ("duplicate binding for builtin " ^ builtin);
    if session then raise (Session.Duplicate_builtin builtin)
  in
  let bind builtin id =
    once builtin
      ~own:(Interface.bound e.session.view builtin <> None)
      ~session:(Session.builtin e builtin <> None);
    (match e.Session.navigation with
    | None -> ()
    | Some m -> Resolutions.pragma_name m token name (Resolutions.Global id));
    Session.happened e (Interface.Bound (builtin, id))
  in
  let set_zero = Core.Sort (Core.Universe (Core.Def Core.level_zero)) in
  let arrow domain codomain = Core.Pi (Core.explicit "_", domain, codomain) in
  let has_type id expected =
    Core.convertible core 0 (Core.global core id).Core.type_value
      (Core.eval core [] expected)
  in
  let function_ kind =
    match Scope.find e.scope name with
    | Some { entity = Session.Global { id; _ }; _ } -> (
        match (Core.global core id).Core.definition with
        | Core.Function fn ->
            verify_builtin e token kind id;
            bind builtin id;
            fn.Core.builtin <- Some kind
        | _ -> Session.fail e token "this builtin must be a defined function")
    | _ -> Session.fail e token ("not in scope: " ^ name)
  in
  let constructor () =
    match Scope.find e.scope name with
    | Some
        { entity = Session.Constructors [ { Session.constructor = id; _ } ]; _ }
      ->
        id
    | _ -> Session.fail e token ("expected a constructor: " ^ name)
  in
  let datatype () =
    match Scope.find e.scope name with
    | Some { entity = Session.Global { id; _ }; _ }
      when Session.datatype_of e id <> None ->
        (id, Option.get (Session.datatype_of e id))
    | _ -> Session.fail e token ("expected a datatype: " ^ name)
  in
  (* A datatype builtin with [count] constructors, which Agda orders by their
     numbers of fields before giving them their roles. *)
  let data count =
    let id, info = datatype () in
    if info.Core.record || Array.length info.constructors <> count then
      Session.fail e token
        (Printf.sprintf "%s needs exactly %s constructors" builtin
           (if count = 2 then "two" else string_of_int count));
    let constructors = Array.copy info.constructors in
    Array.stable_sort
      (fun left right ->
        Int.compare (Session.constructor_of e left).Core.fields
          (Session.constructor_of e right).Core.fields)
      constructors;
    (id, info, constructors)
  in
  let closed (info : Core.datatype) id =
    info.Core.parameters = 0 && info.indices = 0 && has_type id set_zero
  in
  (* Agda's inductiveCheck inspects the reduced head of a type
     synonym. Keep the original name for INTEGER. Its representation
     alone grants neither integer constructor a primitive role. *)
  let integer_alias () =
    match Scope.find e.scope name with
    | Some { entity = Session.Global { id; prefix = 0; parameters = 0; _ }; _ }
      when (match Core.global core id with
           | {
            Core.definition =
              Core.Function { Core.tree = Some _; Core.builtin = None; _ };
            Core.sealed = false;
            _;
           } ->
               true
           | _ -> false)
           && has_type id set_zero -> (
        match Core.force core (Core.eval core [] (Core.Def id)) with
        | Core.VDef (data, spine) when not (Core.global core data).Core.sealed
          -> (
            match Session.datatype_of e data with
            | Some
                {
                  Core.defined = true;
                  Core.record = false;
                  Core.constructors = [| _; _ |];
                  Core.parameters;
                  Core.indices;
                  _;
                }
              when List.compare_length_with spine (parameters + indices) = 0
                   && List.for_all
                        (function Core.EApp _ -> true | Core.EProj _ -> false)
                        spine ->
                Some id
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  (* Agda.Primitive is preloaded even with --no-import-sorts. *)
  let preloaded previous =
    Session.fail e token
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
      | Some
          { entity = Session.Global { id; prefix = 0; parameters = 0; _ }; _ }
        ->
          once builtin
            ~own:(Interface.literal_converter e.session.view kind >= 0)
            ~session:(Interface.literal_converter e.session.loaded kind >= 0);
          Session.note_literal_name e id name;
          Session.happened e (Interface.Literal_converter (kind, id))
      | Some { entity = Session.Global _; _ } ->
          Session.unsupported e token
            "a literal converter with module parameters"
      | _ -> Session.fail e token ("expected a defined name: " ^ name))
  | "NATURAL" ->
      let id, info, constructors = data 2 in
      let zero = constructors.(0) and suc = constructors.(1) in
      let nat = Core.Def id in
      if
        not (closed info id && has_type zero nat && has_type suc (arrow nat nat))
      then
        Session.fail e token
          "NATURAL needs zero and successor constructors of a datatype in Set";
      bind "NATURAL" id;
      bind "ZERO" zero;
      bind "SUC" suc;
      Core.bind_naturals core ~zero ~suc;
      Session.happened e (Interface.Naturals { zero; suc })
  | "NATPLUS" -> function_ Core.Nat_plus
  | "NATMINUS" -> function_ Core.Nat_minus
  | "NATTIMES" -> function_ Core.Nat_times
  | "NATEQUALS" -> function_ Core.Nat_equal
  | "NATLESS" -> function_ Core.Nat_less
  | "NATDIVSUCAUX" -> function_ Core.Nat_div_helper
  | "NATMODSUCAUX" -> function_ Core.Nat_mod_helper
  | "INTEGER" -> (
      match integer_alias () with
      | Some id -> bind builtin id
      | None ->
          let id, info = datatype () in
          let nat =
            match Session.builtin e "NATURAL" with
            | Some nat -> nat
            | None -> Session.fail e token "INTEGER needs the NATURAL builtin"
          in
          if
            info.Core.parameters <> 0 || info.indices <> 0 || info.record
            || Array.length info.constructors <> 2
            || (not (has_type id set_zero))
            || not
                 (Array.for_all
                    (fun constructor ->
                      has_type constructor (arrow (Core.Def nat) (Core.Def id)))
                    info.constructors)
          then
            Session.fail e token "INTEGER needs two constructors from NATURAL";
          bind builtin id)
  | "INTEGERPOS" | "INTEGERNEGSUC" ->
      let id = constructor () in
      (match Session.builtin e "INTEGER" with
      | Some integer when (Session.constructor_of e id).Core.datatype = integer
        ->
          ()
      | _ -> Session.fail e token (builtin ^ " needs a constructor of INTEGER"));
      let other =
        if builtin = "INTEGERPOS" then "INTEGERNEGSUC" else "INTEGERPOS"
      in
      if Session.builtin e other = Some id then
        Session.fail e token
          "INTEGERPOS and INTEGERNEGSUC need different constructors";
      bind builtin id
  | "CHAR" | "STRING" | "WORD64" -> (
      let primitive =
        if builtin = "WORD64" then Core.Word_type
        else
          Core.Text_type
            (if builtin = "CHAR" then Core.Character_type else Core.String_type)
      in
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ } -> (
          match Core.force core (Core.eval core [] (Core.Def id)) with
          | Core.VDef (id, [])
            when (Core.global core id).Core.definition
                 = Core.Primitive primitive ->
              bind builtin id
          | _ when (Core.global core id).Core.definition = Core.Axiom ->
              if not (has_type id set_zero) then
                Session.fail e token (builtin ^ " needs a postulate of type Set");
              bind builtin id
          | _ -> Session.fail e token (builtin ^ " needs its primitive type"))
      | _ -> Session.fail e token ("expected a type: " ^ name))
  | "BOOL" ->
      let id, info, constructors = data 2 in
      if
        not
          (closed info id
          && Array.for_all
               (fun constructor -> has_type constructor (Core.Def id))
               constructors)
      then
        Session.fail e token
          "BOOL needs exactly two constant constructors in Set";
      bind builtin id
  | "TRUE" | "FALSE" ->
      let id = constructor () in
      let other = if builtin = "TRUE" then "FALSE" else "TRUE" in
      (match Session.builtin e "BOOL" with
      | Some bool when (Session.constructor_of e id).Core.datatype = bool -> ()
      | _ -> Session.fail e token (builtin ^ " needs a constructor of BOOL"));
      if Session.builtin e other = Some id then
        Session.fail e token "TRUE and FALSE need different constructors";
      bind builtin id;
      let value = builtin = "TRUE" in
      Core.bind_boolean core ~value id;
      Session.happened e (Interface.Boolean { value; constructor = id })
  | "LIST" ->
      let id, info, constructors = data 2 in
      let element = Core.Var 0 in
      if
        not
          (element_container e id info constructors
             [
               (fun applied -> applied 0);
               (fun applied -> arrow element (arrow (applied 1) (applied 2)));
             ])
      then
        Session.fail e token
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
               (fun applied -> arrow (Core.Var 0) (applied 1));
             ])
      then
        Session.fail e token
          "MAYBE needs nothing : Maybe A and just : A → Maybe A for Maybe {a} \
           (A : Set a) : Set a or Maybe (A : Set) : Set";
      bind builtin id
  | "UNIT" ->
      let id, info = datatype () in
      (match info.Core.constructors with
      | [| unit |]
        when info.record && closed info id
             && (Session.constructor_of e unit).Core.fields = 0 ->
          ()
      | _ ->
          Session.fail e token "UNIT needs a record type in Set with no fields");
      bind builtin id
  | "SIGMA" ->
      let id, info = datatype () in
      let hidden name domain body =
        Core.Pi
          ( { (Core.explicit name) with Core.visibility = Core.Implicit },
            domain,
            body )
      in
      let level = Core.Def Core.level_type in
      let set index = Core.Sort (Core.Universe (Core.Var index)) in
      let sigma_type =
        hidden "a" level
          (hidden "b" level
             (Core.Pi
                ( Core.explicit "A",
                  set 1,
                  Core.Pi
                    ( Core.explicit "B",
                      arrow (Core.Var 0) (set 2),
                      Core.Sort
                        (Core.Universe
                           (Core.App
                              ( Core.App (Core.Def Core.level_max, Core.Var 3),
                                Core.Var 2 ))) ) )))
      in
      (match info.Core.constructors with
      | [| pair |]
        when info.record && info.parameters = 4 && info.indices = 0
             && (Session.constructor_of e pair).Core.fields = 2
             && has_type id sigma_type ->
          ()
      | _ ->
          Session.fail e token
            "SIGMA needs a record type with two fields of type {a b : Level} \
             (A : Set a) → (A → Set b) → Set (a ⊔ b)");
      bind builtin id
  | "EQUALITY" -> (
      let id, info = datatype () in
      if Array.length info.Core.constructors <> 1 then
        Session.fail e token
          "EQUALITY needs a datatype with exactly one constructor";
      match equality_problem e id info with
      | Some problem -> Session.fail e token problem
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
      let set level = Core.Sort (Core.Universe level) in
      let monomorphic =
        Core.Pi
          ( Core.explicit "_",
            set (Core.Def Core.level_zero),
            set (Core.Def Core.level_zero) )
      in
      let polymorphic =
        Core.Pi
          ( { (Core.explicit "a") with Core.visibility = Core.Implicit },
            Core.Def Core.level_type,
            Core.Pi (Core.explicit "_", set (Core.Var 0), set (Core.Var 1)) )
      in
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ }
        when (Core.global core id).Core.definition = Core.Axiom ->
          if not (has_type id monomorphic || has_type id polymorphic) then
            Session.fail e token "IO needs a postulate of type Set → Set";
          bind builtin id
      | _ ->
          Session.fail e token
            "The argument to BUILTIN IO must be a postulated name")
  | "ITISONE" | "ISONE1" | "ISONE2" | "ISONEEMPTY" | "PATHP" | "SUBIN" ->
      cubical_postulate e token builtin name
  | "TRANSPPROOF" | "EQUIV" | "EQUIVFUN" | "EQUIVPROOF" -> (
      require_embedded e token builtin
        (if builtin = "TRANSPPROOF" then "Agda.Builtin.Cubical.HCompU"
         else "Agda.Builtin.Cubical.Equiv");
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ } ->
          bind builtin id;
          if builtin = "TRANSPPROOF" then core.Core.transp_proof <- true
      | _ -> Session.fail e token ("not in scope: " ^ name))
  | "PATH" -> (
      (* Agda.Builtin.Cubical.Path, embedded verbatim, defines [_≡_] as
         [PathP (λ i → A)]. *)
      if Options.cubical e.options = `None then
        Session.fail e token
          "the PATH builtin needs --cubical or --erased-cubical";
      if not (String.equal e.qualifier "Agda.Builtin.Cubical.Path") then
        Session.unsupported e token
          "a PATH builtin outside Agda.Builtin.Cubical.Path";
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ } -> bind builtin id
      | _ -> Session.fail e token ("not in scope: " ^ name))
  | _ when List.mem_assoc builtin reflection_data ->
      let id, info = datatype () in
      let shape = List.assoc builtin reflection_data in
      let count =
        match shape with Wrapper _ -> 1 | Closed roles -> List.length roles
      in
      if info.Core.record || Array.length info.constructors <> count then
        Session.fail e token
          (Printf.sprintf "%s needs a datatype with exactly %d constructors"
             builtin count);
      (if not (builtin_module e) then
         match shape with
         | Wrapper (_, annotation) ->
             reflection_container e token builtin id info annotation
         | Closed roles ->
             if not (info.defined && closed info id) then
               Session.fail e token (builtin ^ " needs a closed datatype in Set");
             let arities =
               Array.to_list info.constructors
               |> List.map (fun c -> (Session.constructor_of e c).Core.fields)
             in
             let expected =
               List.map (fun (_, fields) -> List.length fields) roles
             in
             if List.sort Int.compare arities <> List.sort Int.compare expected
             then
               Session.unsupported e token
                 (builtin ^ " has unexpected constructor arities"));
      bind builtin id
  | _ when List.mem_assoc builtin reflection_roles -> (
      let parent, signature = List.assoc builtin reflection_roles in
      let candidates =
        match Scope.find e.scope name with
        | Some { entity = Session.Constructors uses; _ } ->
            Session.constructor_ids uses
        | _ -> []
      in
      match
        List.filter
          (fun id ->
            Some (Session.constructor_of e id).Core.datatype
            = Session.builtin e parent)
          candidates
      with
      | [ id ] ->
          (match signature with
          | Some signature when not (builtin_module e) ->
              let info = Session.constructor_of e id in
              let fields =
                List.map (reflection_field e token builtin) signature
              in
              if
                info.fields <> List.length fields
                || not
                     (has_type id
                        (List.fold_right arrow fields (Core.Def info.datatype)))
              then
                Session.fail e token
                  (builtin ^ " needs its declared constructor type")
          | _ -> ());
          bind builtin id
      | _ -> Session.fail e token (builtin ^ " needs a constructor of " ^ parent)
      )
  (* Nothing computes by these types, so any postulate in Set will do, as in
     Agda. *)
  | "QNAME" | "AGDAMETA" | "FLOAT" -> (
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ }
        when (Core.global core id).Core.definition = Core.Axiom
             && has_type id set_zero ->
          bind builtin id
      | _ -> Session.fail e token (builtin ^ " needs a postulate of type Set"))
  | _ when builtin = "AGDATCM" || List.mem builtin reflection_operations -> (
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ }
        when (Core.global core id).Core.definition = Core.Axiom ->
          if not (has_type id (reflection_operation e token builtin)) then
            Session.fail e token
              (builtin ^ " needs its type-checking monad signature");
          bind builtin id
      | _ -> Session.fail e token (builtin ^ " needs a postulate"))
  | _ -> Session.unsupported e token ("builtin " ^ builtin)

let refuse_unsupported e token =
  Option.iter
    (fun option -> Session.unsupported e token ("option " ^ option))
    (Options.unsupported e.Session.options)

(* The options of a module come from the flags of the library file that owns
   it and then from the OPTIONS pragmas that begin its file, applied in order.
   Agda refuses an unsafe setting under --safe after each of them, so a later
   pragma cannot take it back. Problems with the library file are reported at
   the start of the module. *)
let file_options e ~library (leading : Parse.declaration list) =
  let library_flags =
    match (library : Session.library) with
    | Session.No_library -> false
    | Session.Library_error message -> Session.fail e 0 message
    | Session.Library { file; flags } ->
        (match Options.apply e.Session.options flags with
        | Ok (options, warnings) ->
            List.iter
              (fun (warning, message) -> Session.warn e 0 warning message)
              warnings;
            e.options <- options
        | Error message ->
            Session.fail e 0 ("[OptionError] " ^ file ^ ": " ^ message));
        Option.iter (Session.fail e 0) (Options.unsafe e.options);
        flags <> []
  in
  let rec apply last = function
    | { Parse.decl = Parse.Pragma; token } :: rest -> (
        match pragma_words (pragma_body e token) with
        | "OPTIONS" :: words ->
            (* [--html-syntax] is Ag2O's own: the lexer has already read it
               and turned on markup, and it changes nothing else. It is
               only an option of a file's leading pragmas; a library file
               or a later pragma that names it gets Agda's treatment. *)
            let words =
              List.filter (fun word -> word <> "--html-syntax") words
            in
            (match Options.apply e.options words with
            | Ok (options, warnings) ->
                List.iter
                  (fun (warning, message) ->
                    Session.warn e token warning message)
                  warnings;
                e.options <- options
            | Error message -> Session.fail e token ("[OptionError] " ^ message));
            e.leading_options <- token :: e.leading_options;
            Option.iter (Session.fail e token) (Options.unsafe e.options);
            apply (Some token) rest
        | _ -> apply last rest)
    | _ -> last
  in
  (match apply None leading with
  | Some token -> refuse_unsupported e token
  | None -> if library_flags then refuse_unsupported e 0);
  Option.iter
    (fun (warning, token) ->
      Session.unsupported e token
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
  then Session.fail e token (kind ^ " expects one string literal");
  match Lex.literal tokens message with
  | Ok (Lex.Text message) -> message
  | Ok (Lex.Scalar _) -> Session.fail e token (kind ^ " expects a string")
  | Error message -> Session.fail e token (kind ^ ": " ^ message)

let import_warning e token body =
  let tokens = Lex.scan (Source.of_string body) in
  let message = pragma_token tokens (pragma_token tokens 0 + 1) in
  Interface.warn_on_import e.Session.session.view
    (warning_message e token "WARNING_ON_IMPORT" tokens message)

let pragma_name e token kind tokens =
  let rec name path index =
    if Lex.kind tokens index <> Lex.Name then
      Session.fail e token (kind ^ " expects a name");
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
  Interface.note_usage_warning e.Session.session.view;
  if path = [] && Context.lookup ctx name >= 0 then
    Session.warn e token UselessPragma ("Not a defined name: " ^ name)
  else
    let entry =
      Option.bind (Scope.find_module e.scope path) (fun scope ->
          Scope.find scope name)
    in
    let rec attach = function
      | Session.Global { id; _ } ->
          Interface.warn_on_usage e.session.view id message
      | Session.Constructors uses ->
          List.iter
            (fun { Session.constructor; _ } ->
              Interface.warn_on_usage e.session.view constructor message)
            uses
      | Session.Synonym candidates ->
          List.iter
            (fun synonym ->
              Interface.warn_on_usage e.session.view
                synonym.Session.synonym_warning_id message)
            candidates
      | Session.Ambiguous fields
        when Option.is_some
               (Session.field_candidates e (Session.Ambiguous fields)) ->
          List.iter attach fields
      | _ -> ()
    in
    match entry with
    | Some entry -> attach entry.entity
    | None ->
        Session.warn e token NotInScope
          ("Not in scope: " ^ String.concat "." (path @ [ name ]))

let injective_for_inference e ctx token body =
  let tokens = Lex.scan (Source.of_string body) in
  let path, name, last = pragma_name e token "INJECTIVE_FOR_INFERENCE" tokens in
  if Lex.has_errors tokens || Lex.kind tokens last <> Lex.End then
    Session.fail e token "INJECTIVE_FOR_INFERENCE expects one name";
  let expects () =
    Session.warn e token PragmaExpectsDefinedSymbol
      "Target of INJECTIVE_FOR_INFERENCE pragma should be a defined symbol"
  in
  if path = [] && Context.lookup ctx name >= 0 then expects ()
  else
    let entry =
      Option.bind (Scope.find_module e.Session.scope path) (fun scope ->
          if scope.ambiguous then Session.fail e token "ambiguous module name";
          Scope.find scope name)
    in
    match entry with
    | Some { entity = Session.Global { id; _ }; _ }
      when Option.is_some (Session.projection_site e id) ->
        expects ()
    | Some { entity = Session.Global { id; _ }; _ } -> (
        match (Core.global e.core id).Core.definition with
        | Core.Function { Core.builtin = None; _ } ->
            Interface.mark_for_inference e.core ~loaded:e.session.loaded
              e.session.view id;
            Session.update_call_inference e
        | _ ->
            Session.warn e token UselessPragma
              "INJECTIVE_FOR_INFERENCE directive only applies to functions")
    | Some { entity = Session.Constructors _ | Session.Synonym _; _ } ->
        expects ()
    | Some _ ->
        Session.unsupported e token ("INJECTIVE_FOR_INFERENCE for " ^ name)
    | None ->
        Session.warn e token NotInScope
          ("Not in scope: " ^ String.concat "." (path @ [ name ]))

(* Agda's [NOT_PROJECTION_LIKE]: the function is never made projection-like,
   nor is a copy that applying a module makes of it. Also clear eligibility
   when the pragma follows an already checked definition. *)
let not_projection_like e ctx token name =
  let expects () =
    Session.warn e token PragmaExpectsUnambiguousProjectionOrFunction
      "Target of NOT_PROJECTION_LIKE pragma should be a function or projection"
  in
  if (not (String.contains name '.')) && Context.lookup ctx name >= 0 then
    expects ()
  else
    match Scope.find e.Session.scope name with
    | None when not (String.contains name '.') ->
        Session.warn e token NotInScope ("Not in scope: " ^ name)
    | Some { entity = Session.Global { id; _ }; _ } -> (
        match (Core.global e.core id).Core.definition with
        | Core.Function _ when Session.Ids.mem e.session.fields id ->
            Session.unsupported e token
              "NOT_PROJECTION_LIKE for a record projection"
        | Core.Function _ ->
            Session.Ids.replace e.session.not_projection_like id ();
            (Core.global e.core id).Core.projection_status <- Core.No_projection
        | _ ->
            Session.warn e token UselessPragma
              "NOT_PROJECTION_LIKE directive only applies to functions")
    | Some { entity = Session.Constructors _ | Session.Synonym _; _ } ->
        expects ()
    | _ -> Session.unsupported e token ("NOT_PROJECTION_LIKE for " ^ name)

let is_catchall e token = pragma_words (pragma_body e token) = [ "CATCHALL" ]

let non_terminating_signature e =
  (not (Options.safe e.Session.options))
  && e.pending = [] && e.nesting = 0 && e.group = []
  && e.sealing = Session.Transparent
  && (not e.shadowing) && e.instance_block = None

let invalid_catchall e token =
  Session.warn e token InvalidCatchallPragma
    "The CATCHALL pragma can only precede a function clause."

let pragma e (ctx : Context.t) token =
  let body = pragma_body e token in
  let words = pragma_words body in
  (match words with
  | word :: _ when Options.safe e.Session.options && not (builtin_module e) ->
      Option.iter (Session.fail e token) (unsafe_pragma word)
  | _ -> ());
  match words with
  | [ "CATCHALL" ] -> invalid_catchall e token
  (* The file's leading OPTIONS pragmas are already applied. Agda ignores the
     others with a benign warning. *)
  | "OPTIONS" :: _ ->
      if not (List.mem token e.leading_options) then
        Session.warn e token UselessPragma
          "OPTIONS pragma only allowed at beginning of file, before top module \
           declaration"
  | [ "BUILTIN"; ("CHAR" | "STRING" | "WORD64" | "REWRITE"); _ ]
    when ctx.level <> 0 ->
      Session.fail e token
        "The BUILTIN pragma cannot appear inside a bound context"
  (* Agda resolves the pragma argument, but the enclosing datatype
     already owns the binding. Never replace it with this name. *)
  | [ "BUILTIN"; (("REFL" | "ZERO" | "SUC" | "NIL" | "CONS") as old); name ] ->
      if ctx.level <> 0 then
        Session.unsupported e token "a legacy builtin in a bound context";
      (match Scope.find e.scope name with
      | Some { entity = Session.Global _ | Session.Constructors (_ :: _); _ } ->
          ()
      | Some _ -> Session.unsupported e token "a legacy builtin on an alias"
      | None -> Session.fail e token ("not in scope: " ^ name));
      let owner =
        match old with
        | "REFL" -> "EQUALITY"
        | "ZERO" | "SUC" -> "NATURAL"
        | _ -> "LIST"
      in
      Session.warn e token OldBuiltin
        ("Builtin " ^ old ^ " no longer exists. It is now bound by BUILTIN "
       ^ owner)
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
      | None -> Session.warn e token NotInScope ("Not in scope: " ^ name)
      | Some { entity = Session.Global { id; _ }; _ } -> (
          match (Core.global e.core id).Core.definition with
          | Core.Function _ ->
              if word = "INLINE" then Session.Ids.replace e.session.inline id ()
              else Session.Ids.remove e.session.inline id
          | _ ->
              Session.warn e token UselessPragma
                (word
               ^ " directive only works on functions or constructors of \
                  records that allow copattern matching"))
      | Some
          {
            entity = Session.Constructors [ { Session.constructor = id; _ } ];
            _;
          }
        when match (Core.global e.core id).Core.definition with
             | Core.Constructor { Core.datatype; _ } ->
                 Session.Ids.mem e.session.coinductive datatype
             | _ -> false ->
          (* Agda turns a clause that returns such a constructor into
             copattern clauses, which can make a call guarded. *)
          Session.unsupported e token "INLINE on a coinductive constructor"
      (* Agda decides by the kind of constructor or name. *)
      | Some _ -> Session.undecided e token UselessPragma)
  | [ "ETA"; name ] -> (
      (* Upstream's [EtaPragma]: eta for a coinductive record is unsafe,
         as expanding a value of it need not stop, and matching on the
         record stays forbidden. Any other target only warns. *)
      let useless message = Session.warn e token UselessPragma message in
      let no_record () =
        useless "ETA pragma is only applicable to coinductive records"
      in
      match Scope.find e.scope name with
      | Some { entity = Session.Global { id; _ }; _ }
        when Session.Ids.mem e.session.coinductive id
             && Session.builtin e "INFINITY" <> Some id -> (
          match Session.datatype_of e id with
          | Some _ when Session.Ids.mem e.session.eta_refused id ->
              useless "ETA pragma conflicts with no-eta-equality declaration"
          | Some info -> info.Core.eta <- true
          | None -> no_record ())
      | Some { entity = Session.Global _; _ } -> no_record ()
      | Some { entity = Session.Constructors _; _ } ->
          Session.warn e token PragmaExpectsDefinedSymbol
            "Target of ETA pragma should be a defined symbol"
      | Some _ ->
          Session.undecided e token UselessPragma;
          Session.undecided e token PragmaExpectsDefinedSymbol
      | None -> Session.warn e token NotInScope ("Not in scope: " ^ name))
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
      then Session.warn e token NotInScope ("Not in scope: " ^ head)
      else (
        Session.undecided e token UselessPragma;
        Session.undecided e token InvalidDisplayForm;
        Session.undecided e token UnusedVariablesInDisplayForm)
  | ("INLINE" | "NOINLINE" | "STATIC" | "COMPILE") :: _ ->
      (* Agda resolves the name, which may not be in scope or not name a
         definition of the right kind. *)
      List.iter
        (Session.undecided e token)
        [
          NotInScope;
          UselessPragma;
          PragmaExpectsUnambiguousProjectionOrFunction;
          PragmaCompileWrongName;
        ]
  | ("FOREIGN" | "DISPLAY") :: _ -> ()
  | (("OVERLAPPABLE" | "OVERLAPPING" | "OVERLAPS" | "INCOHERENT") as word)
    :: names ->
      let mode : Session.overlap =
        match word with
        | "OVERLAPPABLE" -> Session.Overlappable
        | "OVERLAPPING" -> Session.Overlapping
        | "OVERLAPS" -> Session.Overlaps
        | _ -> Session.Incoherent
      in
      List.iter
        (fun name ->
          match Scope.find e.scope name with
          | Some { entity = Session.Global { id; _ }; _ } ->
              (* Agda only warns about a pragma for a definition of another
                 module or for one that is no instance, and ignores it. *)
              let own =
                e.qualifier = ""
                || String.starts_with ~prefix:(e.qualifier ^ ".")
                     (Core.global e.core id).Core.name
              in
              if own && Instances.is_instance e id then
                if Session.Ids.mem e.session.overlap id then
                  Session.fail e token ("duplicate overlap pragma for " ^ name)
                else Session.Ids.replace e.session.overlap id mode
              else Session.undecided e token UselessPragma
          | Some { entity = Session.Constructors _; _ } ->
              Session.warn e token UselessPragma
                (word ^ " pragma can only be applied to instances")
          | Some _ -> Session.undecided e token UselessPragma
          | None -> Session.warn e token NotInScope ("Not in scope: " ^ name))
        names
  | word :: _ -> Session.unsupported e token ("pragma " ^ word)
  | [] -> Session.fail e token "empty pragma"
