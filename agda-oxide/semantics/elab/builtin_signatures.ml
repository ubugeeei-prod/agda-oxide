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
