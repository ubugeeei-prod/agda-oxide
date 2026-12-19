(* The evaluator uses the equivalence's first projection and the centre
   and contraction of each fiber. Check those fields at fresh arguments,
   without relying on source names or assuming that contractibility is Σ. *)
let checked_glue_names (e : Session.state) token =
  let core = e.core in
  let id = Builtin_signatures.cubical_id e token in
  let app = Builtin_signatures.cubical_application e token in
  let malformed () =
    Session.unsupported e token
      "primGlue needs a checked equivalence with contractible fibers"
  in
  let require condition = if not condition then malformed () in
  let fresh i = Term.VRigid (i, []) in
  let rigid count = List.init count fresh in
  let call fn args =
    List.fold_left (Eval.apply core) (Eval.eval core [] (Term.Def fn)) args
  in
  let apply_projection ty arg =
    Term.tick core;
    match Eval.force core ty with
    | Term.VPi (_, _, body) -> Eval.instantiate core body arg
    | _ -> malformed ()
  in
  let fields count type_ self =
    match Eval.force core type_ with
    | Term.VDef (record, spine) -> (
        match Session.datatype_of e record with
        | Some info
          when info.record && info.defined && info.indices = 0
               && (not (Session.Ids.mem e.session.coinductive record))
               && Array.length info.projections = count
               && List.length spine = info.parameters
               && List.for_all
                    (function Term.EApp _ -> true | _ -> false)
                    spine ->
            let params = Session.arguments_of_spine e spine in
            let field n =
              let projection = info.projections.(n) in
              require
                (not
                   (Term.irrelevant_field info n
                   || Session.Ids.mem e.session.erased projection));
              let signature = (Term.global core projection).Term.type_value in
              ( projection,
                apply_projection
                  (List.fold_left apply_projection signature params)
                  self )
            in
            (record, field)
        | _ -> malformed ())
    | _ -> malformed ()
  in
  let explicit ty =
    match Eval.force core ty with
    | Term.VPi (binder, domain, closure)
      when binder.visibility = Term.Explicit
           && (not binder.erased) && not binder.irrelevant ->
        (domain, closure)
    | _ -> malformed ()
  in
  let equal depth actual expected =
    require (Unify.convertible core depth actual expected)
  in
  let extend = id "EQUIVPROOF" in
  let w = fresh 4 and y = fresh 5 in
  let sigma, pair = fields 2 (call (id "EQUIV") (rigid 4)) w in
  require (sigma = id "SIGMA");
  let fst, map = pair 0 and snd, witness = pair 1 in
  let src, output = explicit map in
  equal 5 src (fresh 2);
  equal 6 (Eval.instantiate core output y) (fresh 3);
  let equiv_fun = id "EQUIVFUN" in
  equal 5 (call equiv_fun (rigid 5)) (Eval.project core w 0 fst);
  let _, evidence = fields 1 witness (Eval.project core w 1 snd) in
  let proof, proof_type = evidence 0 in
  let dst, contractible = explicit proof_type in
  equal 5 dst (fresh 3);
  let result = Eval.instantiate core contractible y in
  let _, contraction = fields 2 result (fresh 6) in
  let centre, fiber = contraction 0 and _, paths_type = contraction 1 in
  (* a b A B w y p, then x under the fiber lambda. *)
  let eval depth term =
    let env =
      List.init depth (fun i -> { Term.operand_raw = fresh (depth - i - 1) })
    in
    Eval.eval core env term
  in
  let image = Term.App (Term.Proj (Term.Var 3, 0, fst), Term.Var 0) in
  let path = app "PATH" [ Term.Var 6; Term.Var 4; image; Term.Var 2 ] in
  let expected =
    app "SIGMA"
      [ Term.Var 6; Term.Var 5; Term.Var 4; Term.Lam (Term.explicit "x", path) ]
  in
  equal 7 fiber (eval 7 expected);
  let domain, codomain = explicit paths_type in
  equal 7 domain fiber;
  let path =
    call (id "PATH")
      [
        call Term.level_max [ fresh 0; fresh 1 ];
        fiber;
        Eval.project core (fresh 6) 0 centre;
        fresh 7;
      ]
  in
  equal 8 (Eval.instantiate core codomain (fresh 7)) path;
  (* The endpoint transport rule uses this computation on a neutral
     equivalence. A witness with the right type alone need not reduce. *)
  let zero = call (id "IZERO") [] and partial = fresh 6 in
  let level = call Term.level_max [ fresh 0; fresh 1 ] in
  let extension = call extend (rigid 6 @ [ zero; partial ]) in
  let value =
    call (id "primSubOut") [ level; fiber; zero; partial; extension ]
  in
  let contract =
    Eval.apply core (Eval.project core (Eval.project core w 1 snd) 0 proof) y
  in
  equal 7 value (Eval.project core contract 0 centre);
  (* Only the endpoint equation was established. The uniform-face
     optimization additionally depends on the extension's open walls. *)
  { Term.equiv_fun; fst; snd; proof; centre; uniform_paths = None }

let primitive e token name expected =
  let builtin_id name =
    match Session.builtin e name with
    | Some id -> id
    | None -> Session.fail e token ("primitive needs the " ^ name ^ " builtin")
  in
  let known name = Term.Def (builtin_id name) in
  let bool () =
    ignore (builtin_id "TRUE");
    ignore (builtin_id "FALSE");
    known "BOOL"
  in
  let arrow domain codomain = Term.Pi (Term.explicit "", domain, codomain) in
  let validate expected_type definition =
    if
      not
        (Unify.convertible e.Session.core 0 expected
           (Eval.eval e.core [] expected_type))
    then Session.fail e token (name ^ " does not have the type of the primitive");
    Term.Primitive definition
  in
  let operation kind type_ = validate type_ (Term.Text_operation kind) in
  let property property =
    operation (Term.Char_property property) (arrow (known "CHAR") (bool ()))
  in
  let char_case kind =
    let char = known "CHAR" in
    operation kind (arrow char char)
  in
  let hidden name domain body =
    Term.Pi
      ( { (Term.explicit name) with Term.visibility = Term.Implicit },
        domain,
        body )
  in
  let level = Term.Def Term.level_type in
  let set index = Term.Sort (Term.Universe (Term.Var index)) in
  let quantify_item body = hidden "a" level (hidden "A" (set 0) body) in
  let has_type id type_ =
    Unify.convertible e.core 0 (Term.global e.core id).Term.type_value
      (Eval.eval e.core [] type_)
  in
  (* [element_container] checked the datatype and both constructor types at
     binding time. Specialize the optional level argument to zero. *)
  let container name fields element =
    let data = builtin_id name in
    let info = Term.datatype_info e.core data in
    let malformed () =
      Session.fail e token ("primitive needs the standard " ^ name ^ " shape")
    in
    match info.Term.constructors with
    | [| first; second |] when info.indices = 0 && not info.record ->
        let absent, present =
          if (Term.constructor_info e.core first).Term.fields = 0 then
            (first, second)
          else (second, first)
        in
        if
          (Term.constructor_info e.core absent).Term.fields <> 0
          || (Term.constructor_info e.core present).Term.fields <> fields
        then malformed ();
        let head =
          match info.parameters with
          | 1 -> Term.Def data
          | 2 -> Term.App (Term.Def data, Term.Def Term.level_zero)
          | _ -> malformed ()
        in
        (absent, present, Term.App (head, element))
    | _ -> malformed ()
  in
  let char_list () =
    let nil, cons, chars = container "LIST" 2 (known "CHAR") in
    ({ Term.nil; Term.cons }, chars)
  in
  let optional () =
    let none, some, _ = container "MAYBE" 1 (known "FLOAT") in
    { Term.none; Term.some }
  in
  let injective conversion =
    let label, conversion_key, operation, source, target =
      match conversion with
      | Term.Word_to_nat_injective ->
          ( "Word64",
            "WORD64TONAT",
            Term.Word_operation Term.Word_to_nat,
            known "WORD64",
            known "NATURAL" )
      | Term.Char_to_nat_injective ->
          ( "Char",
            "CHARTONAT",
            Term.Text_operation Term.Char_to_nat,
            known "CHAR",
            known "NATURAL" )
      | Term.String_to_list_injective ->
          let constructors, chars = char_list () in
          ( "String-to-List",
            "STRINGTOLIST",
            Term.Text_operation (Term.String_to_list constructors),
            known "STRING",
            chars )
      | Term.String_from_list_injective ->
          let constructors, chars = char_list () in
          ( "List-to-String",
            "STRINGFROMLIST",
            Term.Text_operation (Term.String_from_list constructors),
            chars,
            known "STRING" )
      | Term.Float_to_word_injective ->
          let maybe =
            Term.App
              ( Term.App (known "MAYBE", Term.Def Term.level_zero),
                known "WORD64" )
          in
          ( "Float",
            "primFloatToWord64",
            Term.Float_operation (Term.Float_to_word (optional ())),
            known "FLOAT",
            maybe )
      | Term.Meta_to_nat_injective ->
          ( "Meta",
            "primMetaToNat",
            Term.Unevaluated,
            known "AGDAMETA",
            known "NATURAL" )
      | Term.Name_to_words_injective ->
          let sigma = known "SIGMA" and zero = Term.Def Term.level_zero in
          let word = known "WORD64" in
          ( "Name",
            "primQNameToWord64s",
            Term.Name_to_words,
            known "QNAME",
            Term.App
              ( Term.App (Term.App (Term.App (sigma, zero), zero), word),
                Term.Lam (Term.explicit "_", word) ) )
    in
    let conversion_id =
      match Session.builtin e conversion_key with
      | Some id
        when (Term.global e.core id).Term.definition = Term.Primitive operation
             && has_type id (arrow source target) ->
          id
      | _ ->
          Session.fail e token
            (name ^ " needs the checked " ^ label ^ " conversion")
    in
    let equality, refl = Builtin_signatures.primitive_identity e token name in
    let eq carrier left right =
      let apply argument function_ = Term.App (function_, argument) in
      Term.Def equality
      |> apply (Term.Def Term.level_zero)
      |> apply carrier |> apply left |> apply right
    in
    let convert index = Term.App (Term.Def conversion_id, Term.Var index) in
    let evidence = eq target (convert 1) (convert 0) in
    let result = eq source (Term.Var 2) (Term.Var 1) in
    validate
      (arrow source (arrow source (arrow evidence result)))
      (Term.Conversion_injective (conversion, refl))
  in
  let sigma_pair () =
    let sigma = builtin_id "SIGMA" in
    let info = Term.datatype_info e.core sigma in
    let product a b item family =
      Term.App
        (Term.App (Term.App (Term.App (Term.Def sigma, a), b), item), family)
    in
    let constructor_type =
      hidden "a" level
        (hidden "b" level
           (hidden "A" (set 1)
              (hidden "B"
                 (arrow (Term.Var 0) (set 2))
                 (arrow (Term.Var 1)
                    (arrow
                       (Term.App (Term.Var 1, Term.Var 0))
                       (product (Term.Var 5) (Term.Var 4) (Term.Var 3)
                          (Term.Var 2)))))))
    in
    let pair =
      match info.Term.constructors with
      | [| pair |]
        when info.record && info.parameters = 4 && info.indices = 0
             && (Term.constructor_info e.core pair).Term.fields = 2
             && has_type pair constructor_type ->
          pair
      | _ -> Session.fail e token "primitive needs the standard SIGMA shape"
    in
    (pair, product)
  in
  let uncons_type () =
    let pair, product = sigma_pair () in
    let zero = Term.Def Term.level_zero and string = known "STRING" in
    let payload =
      product zero zero (known "CHAR") (Term.Lam (Term.explicit "", string))
    in
    let nothing, just, result = container "MAYBE" 1 payload in
    ({ Term.nothing; Term.just; Term.pair }, arrow string result)
  in
  let reduction () =
    let reduce op = Term.Float_operation op in
    let comparison op =
      ignore (bool ());
      reduce op
    in
    let integers () =
      {
        Term.pos = builtin_id "INTEGERPOS";
        Term.negsuc = builtin_id "INTEGERNEGSUC";
      }
    in
    let round mode =
      reduce (Term.Float_round (mode, integers (), optional ()))
    in
    match name with
    | "primQNameFixity" ->
        Term.Name_operation
          (Term.Name_fixity
             {
               make = builtin_id "FIXITYFIXITY";
               left_assoc = builtin_id "ASSOCLEFT";
               right_assoc = builtin_id "ASSOCRIGHT";
               non_assoc = builtin_id "ASSOCNON";
               related = builtin_id "PRECRELATED";
               unrelated = builtin_id "PRECUNRELATED";
             })
    | "primFloatEquality" -> comparison Term.Float_equal
    | "primFloatLess" -> comparison Term.Float_less
    | "primFloatInequality" -> comparison Term.Float_le
    | "primFloatIsInfinite" -> comparison Term.Float_infinite
    | "primFloatIsNaN" -> comparison Term.Float_nan
    | "primFloatIsNegativeZero" -> comparison Term.Float_negative_zero
    | "primFloatIsSafeInteger" -> comparison Term.Float_safe_integer
    | "primFloatPlus" -> reduce Term.Float_add
    | "primFloatMinus" -> reduce Term.Float_sub
    | "primFloatTimes" -> reduce Term.Float_mul
    | "primFloatDiv" -> reduce Term.Float_div
    | "primFloatNegate" -> reduce Term.Float_negate
    | "primFloatSqrt" -> reduce Term.Float_sqrt
    | "primFloatExp" -> reduce (Term.Float_function Term.Exp)
    | "primFloatLog" -> reduce (Term.Float_function Term.Log)
    | "primFloatSin" -> reduce (Term.Float_function Term.Sin)
    | "primFloatCos" -> reduce (Term.Float_function Term.Cos)
    | "primFloatTan" -> reduce (Term.Float_function Term.Tan)
    | "primFloatASin" -> reduce (Term.Float_function Term.Asin)
    | "primFloatACos" -> reduce (Term.Float_function Term.Acos)
    | "primFloatATan" -> reduce (Term.Float_function Term.Atan)
    | "primFloatSinh" -> reduce (Term.Float_function Term.Sinh)
    | "primFloatCosh" -> reduce (Term.Float_function Term.Cosh)
    | "primFloatTanh" -> reduce (Term.Float_function Term.Tanh)
    | "primFloatASinh" -> reduce (Term.Float_function Term.Asinh)
    | "primFloatACosh" -> reduce (Term.Float_function Term.Acosh)
    | "primFloatATanh" -> reduce (Term.Float_function Term.Atanh)
    | "primFloatPow" -> reduce (Term.Float_binary Term.Pow)
    | "primFloatATan2" -> reduce (Term.Float_binary Term.Atan2)
    | "primNatToFloat" -> reduce Term.Float_from_nat
    | "primIntToFloat" -> reduce (Term.Float_from_int (integers ()))
    | "primFloatToWord64" -> reduce (Term.Float_to_word (optional ()))
    | "primFloatRound" -> round Term.Nearest_even
    | "primFloatFloor" -> round Term.Floor
    | "primFloatCeiling" -> round Term.Ceiling
    | "primFloatDecode" ->
        reduce
          (Term.Float_decode (integers (), optional (), fst (sigma_pair ())))
    | "primFloatEncode" -> reduce (Term.Float_encode (integers (), optional ()))
    | "primFloatToRatio" ->
        reduce (Term.Float_to_ratio (integers (), fst (sigma_pair ())))
    | "primQNameToWord64s" -> Term.Name_to_words
    | _ -> Term.Unevaluated
  in
  match name with
  | "primIMin" | "primIMax" ->
      let interval = known "INTERVAL" in
      validate
        (arrow interval (arrow interval interval))
        (if name = "primIMin" then Term.Interval_min else Term.Interval_max)
  | "primINeg" ->
      let interval = known "INTERVAL" in
      let names : Term.interval_names =
        {
          Term.zero = builtin_id "IZERO";
          Term.one = builtin_id "IONE";
          Term.min = builtin_id "primIMin";
          Term.max = builtin_id "primIMax";
        }
      in
      validate (arrow interval interval) (Term.Interval_negation names)
  | "primCharType" | "primStringType" ->
      validate (Term.Sort (Term.Universe (Term.Def Term.level_zero)))
        (Term.Text_type
           (if name = "primCharType" then Term.Character_type
            else Term.String_type))
  | "primWord64Type" ->
      validate (Term.Sort (Term.Universe (Term.Def Term.level_zero)))
        Term.Word_type
  | "primWord64ToNat" ->
      validate
        (arrow (known "WORD64") (known "NATURAL"))
        (Term.Word_operation Term.Word_to_nat)
  | "primWord64FromNat" ->
      validate
        (arrow (known "NATURAL") (known "WORD64"))
        (Term.Word_operation Term.Word_from_nat)
  | "primWord64ToNatInjective" -> injective Term.Word_to_nat_injective
  | "primCharToNat" ->
      operation Term.Char_to_nat (arrow (known "CHAR") (known "NATURAL"))
  | "primCharToNatInjective" -> injective Term.Char_to_nat_injective
  | "primNatToChar" ->
      operation Term.Nat_to_char (arrow (known "NATURAL") (known "CHAR"))
  | "primCharEquality" ->
      let char = known "CHAR" in
      operation Term.Char_equal (arrow char (arrow char (bool ())))
  | "primIsLower" -> property Term.Lower
  | "primIsDigit" -> property Term.Digit
  | "primIsAlpha" -> property Term.Alpha
  | "primIsSpace" -> property Term.Space
  | "primIsAscii" -> property Term.Ascii
  | "primIsLatin1" -> property Term.Latin1
  | "primIsPrint" -> property Term.Print
  | "primIsHexDigit" -> property Term.Hex_digit
  | "primToUpper" -> char_case Term.Char_upper
  | "primToLower" -> char_case Term.Char_lower
  | "primShowChar" ->
      operation Term.Show_char (arrow (known "CHAR") (known "STRING"))
  | "primShowString" ->
      let string = known "STRING" in
      operation Term.Show_string (arrow string string)
  | "primStringToList" ->
      let constructors, chars = char_list () in
      operation (Term.String_to_list constructors)
        (arrow (known "STRING") chars)
  | "primStringToListInjective" -> injective Term.String_to_list_injective
  | "primStringFromList" ->
      let constructors, chars = char_list () in
      operation (Term.String_from_list constructors)
        (arrow chars (known "STRING"))
  | "primStringFromListInjective" -> injective Term.String_from_list_injective
  | "primFloatToWord64Injective" -> injective Term.Float_to_word_injective
  | "primMetaToNatInjective" -> injective Term.Meta_to_nat_injective
  | "primQNameToWord64sInjective" -> injective Term.Name_to_words_injective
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
          (fun head index -> Term.App (head, Term.Var index))
          (Term.Def equality)
          [ depth + 3; depth + 2; depth + 1; depth ]
      in
      validate
        (quantify_item
           (hidden "x" (Term.Var 0)
              (hidden "y" (Term.Var 1) (arrow (eq 0) (eq 1)))))
        (Term.Erase_equality refl)
  | "primStringUncons" ->
      let constructors, type_ = uncons_type () in
      operation (Term.String_uncons constructors) type_
  | "primStringAppend" ->
      let string = known "STRING" in
      operation Term.String_append (arrow string (arrow string string))
  | "primStringEquality" ->
      let string = known "STRING" in
      operation Term.String_equal (arrow string (arrow string (bool ())))
  | "primShowNat" ->
      operation Term.Show_nat (arrow (known "NATURAL") (known "STRING"))
  | "primShowInteger" ->
      let positive = builtin_id "INTEGERPOS" in
      let negative = builtin_id "INTEGERNEGSUC" in
      operation
        (Term.Show_int { positive; negative })
        (arrow (known "INTEGER") (known "STRING"))
  | "primQNameEquality" | "primQNameLess" ->
      let name_type = known "QNAME" in
      validate
        (arrow name_type (arrow name_type (bool ())))
        (Term.Name_operation
           (if name = "primQNameEquality" then Term.Name_equal
            else Term.Name_less))
  | "primShowQName" ->
      validate
        (arrow (known "QNAME") (known "STRING"))
        (Term.Name_operation Term.Show_name)
  | "primSubOut" ->
      (* Only the embedded Agda.Builtin.Cubical.Sub declares it. *)
      Builtin_signatures.require_embedded e token name
        "Agda.Builtin.Cubical.Sub";
      Term.Primitive (Term.Sub_out (builtin_id "SUBIN"))
  | "prim^glueU" | "prim^unglueU" | "primFaceForall" | "primGlue" | "prim^glue"
  | "prim^unglue" ->
      let owner =
        match name with
        | "primGlue" | "prim^glue" | "prim^unglue" ->
            "Agda.Builtin.Cubical.Glue"
        | _ -> "Agda.Builtin.Cubical.HCompU"
      in
      let embedded = String.equal e.qualifier owner in
      if embedded then Builtin_signatures.require_embedded e token name owner
      else (
        if Options.cubical e.options = `None then
          Session.fail e token (name ^ " requires cubical mode");
        if Interface.bound e.session.view name <> None then
          Session.fail e token ("duplicate binding for primitive " ^ name));
      let transport = Builtin_signatures.cubical_id e token "primTransp" in
      let names =
        match (Term.global e.core transport).Term.definition with
        | Term.Primitive (Term.Kan (Term.Transport, names)) -> names
        | _ -> Session.fail e token "expected the cubical transport primitive"
      in
      let operation =
        match name with
        | "prim^glueU" -> Term.Glue_universe transport
        | "primGlue" when not embedded ->
            Term.Glue_type (checked_glue_names e token)
        | "primGlue" -> (
            let sigma = Term.datatype_info e.core (builtin_id "SIGMA") in
            let proof =
              match Scope.find e.scope "isEquiv" with
              | Some { entity = Session.Global { id; _ }; _ } -> (
                  match Session.datatype_of e id with
                  | Some
                      { Term.record = true; Term.projections = [| proof |]; _ }
                    ->
                      proof
                  | _ -> Session.fail e token "expected the isEquiv record")
              | _ -> Session.fail e token "missing isEquiv for primGlue"
            in
            match sigma.Term.projections with
            | [| fst; snd |] ->
                Term.Glue_type
                  {
                    Term.equiv_fun = builtin_id "EQUIVFUN";
                    Term.fst;
                    Term.snd;
                    Term.proof;
                    Term.centre = fst;
                    Term.uniform_paths = Some snd;
                  }
            | _ ->
                Session.fail e token "primGlue needs the standard SIGMA shape")
        | "prim^glue" ->
            Term.Glue (Builtin_signatures.cubical_id e token "EQUIVFUN")
        | "prim^unglue" ->
            Term.Unglue
              {
                equiv_fun = Builtin_signatures.cubical_id e token "EQUIVFUN";
                glue = Builtin_signatures.cubical_id e token "prim^glue";
              }
        | "prim^unglueU" ->
            Term.Unglue_universe
              {
                transport;
                glue = Builtin_signatures.cubical_id e token "prim^glueU";
              }
        | _ -> Term.Face_forall
      in
      let primitive = Term.Kan (operation, names) in
      if embedded then Term.Primitive primitive
      else
        let required =
          match operation with
          | Term.Face_forall ->
              let interval =
                Term.Def (Builtin_signatures.cubical_id e token "INTERVAL")
              in
              arrow (arrow interval interval) interval
          | Term.Glue_universe _ ->
              Builtin_signatures.glue_universe_type e token ~introduction:true
          | Term.Unglue_universe _ ->
              Builtin_signatures.glue_universe_type e token ~introduction:false
          | Term.Glue_type _ -> Builtin_signatures.glue_type e token `Formation
          | Term.Glue _ -> Builtin_signatures.glue_type e token `Introduction
          | Term.Unglue _ -> Builtin_signatures.glue_type e token `Elimination
          | _ -> raise (Term.Internal "cubical primitive")
        in
        validate required primitive
  | "primPOr" | "primTransp" | "primHComp" | "primComp" ->
      (* Only the embedded Agda.Primitive.Cubical declares these, with
         upstream's types. *)
      ignore (builtin_id "ISONE");
      if not (String.equal e.qualifier "Agda.Primitive.Cubical") then
        Session.fail e token
          (name ^ " is declared only by Agda.Primitive.Cubical");
      let endpoints : Term.interval_names =
        {
          Term.zero = builtin_id "IZERO";
          Term.one = builtin_id "IONE";
          Term.min = builtin_id "primIMin";
          Term.max = builtin_id "primIMax";
        }
      in
      let names () =
        {
          Term.interval = builtin_id "INTERVAL";
          Term.endpoints;
          Term.negation = builtin_id "primINeg";
        }
      in
      Term.Primitive
        (match name with
        | "primPOr" -> Term.Partial_union endpoints
        | "primTransp" -> Term.Kan (Term.Transport, names ())
        | "primHComp" -> Term.Kan (Term.Homogeneous_composition, names ())
        | _ ->
            (* [primComp] reduces to [primHComp] and [primTransp], which
               Agda.Primitive.Cubical declares after it. Its applications
               stay stuck until [complete_composition] names them. *)
            Term.Unevaluated)
  | _ -> (
      match Builtin_signatures.builtin_signature e token name with
      | Some type_ -> validate type_ (reduction ())
      | None -> Builtin_signatures.strict_primitive e token name expected)

(* Once Agda.Primitive.Cubical has declared [primTransp] and then
   [primHComp] as [composition], [primComp] reduces to them. *)
let complete_composition e names ~composition =
  match (Session.builtin e "primComp", Session.builtin e "primTransp") with
  | Some id, Some transport ->
      (Term.global e.Session.core id).Term.definition <-
        Term.Primitive
          (Term.Kan (Term.Composition { transport; composition }, names))
  | _ -> ()
