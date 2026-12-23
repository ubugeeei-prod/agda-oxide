(* The primitives of Agda.Builtin.Float, each with its type and operation. *)

let install, builtin = Intrinsic_request.(install, builtin)
let arrow = Signature_terms.arrow
let maybe_type, pair_type = Intrinsic_shapes.(maybe_type, pair_type)

let install_float request signature operation =
  install request signature (Term.Float_operation operation)

let unary request operation =
  let float = builtin request "FLOAT" in
  install_float request (arrow float float) operation

let elementary request fn = unary request (Term.Float_function fn)

let binary request operation =
  let float = builtin request "FLOAT" in
  install_float request (arrow float @@ arrow float float) operation

(* A test of [arity] numbers. *)
let test request ~arity operation =
  let float = builtin request "FLOAT" in
  let bool = Intrinsic_request.boolean request in
  let operands = List.init arity (fun _ -> float) in
  install_float request (List.fold_right arrow operands bool) operation

(* Rounding has no result for infinities and NaN. *)
let round request mode =
  let float = builtin request "FLOAT" in
  let signature =
    arrow float (maybe_type request (builtin request "INTEGER"))
  in
  let integers = Intrinsic_shapes.integers request in
  install_float request signature
    (Term.Float_round (mode, integers, Intrinsic_shapes.optional request))

let to_word request =
  let float = builtin request "FLOAT" in
  let signature = arrow float (maybe_type request (builtin request "WORD64")) in
  install_float request signature
    (Term.Float_to_word (Intrinsic_shapes.optional request))

let from_natural request =
  let float = builtin request "FLOAT" in
  install_float request
    (arrow (builtin request "NATURAL") float)
    Term.Float_from_nat

let from_integer request =
  let float = builtin request "FLOAT" in
  let signature = arrow (builtin request "INTEGER") float in
  install_float request signature
    (Term.Float_from_int (Intrinsic_shapes.integers request))

(* The mantissa and exponent. *)
let decode request =
  let float = builtin request "FLOAT" and int = builtin request "INTEGER" in
  let signature =
    arrow float (maybe_type request (pair_type request int int))
  in
  let integers = Intrinsic_shapes.integers request in
  let optional = Intrinsic_shapes.optional request in
  install_float request signature
    (Term.Float_decode (integers, optional, Intrinsic_shapes.pair request))

let encode request =
  let float = builtin request "FLOAT" and int = builtin request "INTEGER" in
  let signature = arrow int @@ arrow int (maybe_type request float) in
  let integers = Intrinsic_shapes.integers request in
  install_float request signature
    (Term.Float_encode (integers, Intrinsic_shapes.optional request))

let to_ratio request =
  let float = builtin request "FLOAT" and int = builtin request "INTEGER" in
  let signature = arrow float (pair_type request int int) in
  let integers = Intrinsic_shapes.integers request in
  install_float request signature
    (Term.Float_to_ratio (integers, Intrinsic_shapes.pair request))

let from_ratio request =
  let float = builtin request "FLOAT" and int = builtin request "INTEGER" in
  install request (arrow int @@ arrow int float) Term.Unevaluated

let show request =
  let float = builtin request "FLOAT" in
  install request (arrow float (builtin request "STRING")) Term.Unevaluated

let define (request : Intrinsic_request.t) =
  match request.name with
  | "primFloatEquality" -> Some (test request ~arity:2 Term.Float_equal)
  | "primFloatLess" -> Some (test request ~arity:2 Term.Float_less)
  | "primFloatInequality" -> Some (test request ~arity:2 Term.Float_le)
  | "primFloatIsInfinite" -> Some (test request ~arity:1 Term.Float_infinite)
  | "primFloatIsNaN" -> Some (test request ~arity:1 Term.Float_nan)
  | "primFloatIsNegativeZero" ->
      Some (test request ~arity:1 Term.Float_negative_zero)
  | "primFloatIsSafeInteger" ->
      Some (test request ~arity:1 Term.Float_safe_integer)
  | "primFloatPlus" -> Some (binary request Term.Float_add)
  | "primFloatMinus" -> Some (binary request Term.Float_sub)
  | "primFloatTimes" -> Some (binary request Term.Float_mul)
  | "primFloatDiv" -> Some (binary request Term.Float_div)
  | "primFloatPow" -> Some (binary request (Term.Float_binary Term.Pow))
  | "primFloatATan2" -> Some (binary request (Term.Float_binary Term.Atan2))
  | "primFloatNegate" -> Some (unary request Term.Float_negate)
  | "primFloatSqrt" -> Some (unary request Term.Float_sqrt)
  | "primFloatExp" -> Some (elementary request Term.Exp)
  | "primFloatLog" -> Some (elementary request Term.Log)
  | "primFloatSin" -> Some (elementary request Term.Sin)
  | "primFloatCos" -> Some (elementary request Term.Cos)
  | "primFloatTan" -> Some (elementary request Term.Tan)
  | "primFloatASin" -> Some (elementary request Term.Asin)
  | "primFloatACos" -> Some (elementary request Term.Acos)
  | "primFloatATan" -> Some (elementary request Term.Atan)
  | "primFloatSinh" -> Some (elementary request Term.Sinh)
  | "primFloatCosh" -> Some (elementary request Term.Cosh)
  | "primFloatTanh" -> Some (elementary request Term.Tanh)
  | "primFloatASinh" -> Some (elementary request Term.Asinh)
  | "primFloatACosh" -> Some (elementary request Term.Acosh)
  | "primFloatATanh" -> Some (elementary request Term.Atanh)
  | "primFloatRound" -> Some (round request Term.Nearest_even)
  | "primFloatFloor" -> Some (round request Term.Floor)
  | "primFloatCeiling" -> Some (round request Term.Ceiling)
  | "primFloatToWord64" -> Some (to_word request)
  | "primNatToFloat" -> Some (from_natural request)
  | "primIntToFloat" -> Some (from_integer request)
  | "primFloatDecode" -> Some (decode request)
  | "primFloatEncode" -> Some (encode request)
  | "primFloatToRatio" -> Some (to_ratio request)
  | "primRatioToFloat" -> Some (from_ratio request)
  | "primShowFloat" -> Some (show request)
  | _ -> None
