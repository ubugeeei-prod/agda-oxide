(* Dispatch each [BUILTIN] pragma to the check of its role. agx binds only
   the builtins whose shape it checks completely and refuses the others. *)

(* Agda.Primitive is preloaded even with --no-import-sorts. *)
let refuse_preloaded (request : Builtin_request.t) previous =
  Builtin_request.fail request
    ("Duplicate binding for built-in thing " ^ request.builtin
   ^ ", previous binding to " ^ previous)

(* Nothing computes by these types, so any postulate in [Set] will do, as in
   Agda. *)
let opaque_type request =
  let otherwise =
    request.Builtin_request.builtin ^ " needs a postulate of type Set"
  in
  let id = Builtin_request.postulate request ~otherwise in
  if not (Builtin_request.has_type request id Signature_terms.set_zero) then
    Builtin_request.fail request otherwise;
  Builtin_request.bind request id

(* Type checking never runs an action, so binding the postulate only records
   which one it is. Agda checks the name against [Set → Set] after inserting
   its hidden arguments, so a level-polymorphic postulate is accepted too. *)
let io request =
  let var, set, set_zero = Signature_terms.(var, set, set_zero) in
  let arrow, implicit, level = Signature_terms.(arrow, implicit, level) in
  let id =
    Builtin_request.postulate request
      ~otherwise:"The argument to BUILTIN IO must be a postulated name"
  in
  let has_type = Builtin_request.has_type request id in
  if
    not
      (has_type (arrow set_zero set_zero)
      || has_type (implicit "a" level @@ arrow (set (var 0)) @@ set (var 1)))
  then Builtin_request.fail request "IO needs a postulate of type Set → Set";
  Builtin_request.bind request id

let bind_reflection request =
  let module Reflection = Reflection_builtins in
  let builtin = request.Builtin_request.builtin in
  match
    ( List.assoc_opt builtin Reflection.data,
      List.assoc_opt builtin Reflection.roles )
  with
  | Some shape, _ -> Reflection.bind_data request shape
  | None, Some role -> Reflection.bind_role request role
  | None, None when Reflection.is_operation builtin ->
      Reflection.bind_operation request
  | None, None ->
      Session.unsupported request.state request.token ("builtin " ^ builtin)

let bind_builtin state token builtin name =
  let module Arithmetic = Arithmetic_builtins in
  let module Coinduction = Coinduction_builtins in
  let module Datatypes = Builtin_datatypes in
  let module Equivalence = Equivalence_builtins in
  let module Interval = Interval_builtins in
  let module Literals = Literal_builtins in
  let module Sizes = Size_builtins in
  let request = { Builtin_request.state; token; builtin; name } in
  match builtin with
  (* Universes and levels *)
  | "TYPE" -> refuse_preloaded request "Set"
  | "PROP" -> refuse_preloaded request "Prop"
  | "STRICTSET" -> refuse_preloaded request "SSet"
  | "SETOMEGA" -> refuse_preloaded request "Setω"
  | "PROPOMEGA" -> refuse_preloaded request "Propω"
  | "STRICTSETOMEGA" -> refuse_preloaded request "SSetω"
  | "LEVELUNIV" -> refuse_preloaded request "LevelUniv"
  | "LEVEL" -> refuse_preloaded request "Agda.Primitive.Level"
  | "LEVELZERO" -> refuse_preloaded request "Agda.Primitive.lzero"
  | "LEVELSUC" -> refuse_preloaded request "Agda.Primitive.lsuc"
  | "LEVELMAX" -> refuse_preloaded request "Agda.Primitive._⊔_"
  (* Coinduction and sizes *)
  | "INFINITY" -> Coinduction.infinity request
  | "SHARP" -> Coinduction.sharp request
  | "FLAT" -> Coinduction.flat request
  | "SIZEUNIV" -> Sizes.declare request Sizes.Size_universe
  | "SIZE" -> Sizes.declare request Sizes.Size
  | "SIZELT" -> Sizes.declare request Sizes.Smaller_size
  | "SIZESUC" -> Sizes.declare request Sizes.Successor
  | "SIZEINF" -> Sizes.declare request Sizes.Infinity
  | "SIZEMAX" -> Sizes.declare request Sizes.Maximum
  (* Literals *)
  | "FROMNAT" -> Literals.converter request Interface.From_nat
  | "FROMNEG" -> Literals.converter request Interface.From_neg
  | "FROMSTRING" -> Literals.converter request Interface.From_string
  | "NATURAL" -> Literals.natural request
  | "INTEGER" -> Literals.integer request
  | "INTEGERPOS" | "INTEGERNEGSUC" -> Literals.integer_constructor request
  | "BOOL" -> Literals.boolean request
  | "TRUE" -> Literals.truth_value request true
  | "FALSE" -> Literals.truth_value request false
  | "CHAR" ->
      Literals.primitive_type request (Term.Text_type Term.Character_type)
  | "STRING" ->
      Literals.primitive_type request (Term.Text_type Term.String_type)
  | "WORD64" -> Literals.primitive_type request Term.Word_type
  | "QNAME" | "AGDAMETA" | "FLOAT" -> opaque_type request
  (* Arithmetic *)
  | "NATPLUS" -> Arithmetic.bind_function request Term.Nat_plus
  | "NATMINUS" -> Arithmetic.bind_function request Term.Nat_minus
  | "NATTIMES" -> Arithmetic.bind_function request Term.Nat_times
  | "NATEQUALS" -> Arithmetic.bind_function request Term.Nat_equal
  | "NATLESS" -> Arithmetic.bind_function request Term.Nat_less
  | "NATDIVSUCAUX" -> Arithmetic.bind_function request Term.Nat_div_helper
  | "NATMODSUCAUX" -> Arithmetic.bind_function request Term.Nat_mod_helper
  (* Datatypes *)
  | "LIST" -> Datatypes.list request
  | "MAYBE" -> Datatypes.maybe request
  | "UNIT" -> Datatypes.unit request
  | "SIGMA" -> Datatypes.sigma request
  | "EQUALITY" -> Datatypes.equality request
  | "IO" -> io request
  (* Cubical *)
  | "CUBEINTERVALUNIV" -> Interval.interval_universe request
  | "INTERVAL" -> Interval.interval request
  | "IZERO" -> Interval.interval_zero request
  | "IONE" -> Interval.interval_one request
  | "ISONE" -> Interval.is_one request
  | "ITISONE" -> Interval.one_is_one request
  | "ISONE1" -> Interval.maximum_is_one request ~side:(Term.Var 1)
  | "ISONE2" -> Interval.maximum_is_one request ~side:(Term.Var 0)
  | "ISONEEMPTY" -> Interval.empty_system request
  | "PARTIAL" -> Interval.partial request
  | "PARTIALP" -> Interval.dependent_partial request
  | "SUB" -> Interval.sub request
  | "SUBIN" -> Interval.sub_in request
  | "PATHP" -> Interval.path request
  | "PATH" -> Equivalence.homogeneous_path request
  | "EQUIV" -> Equivalence.equivalence request `Relation
  | "EQUIVFUN" -> Equivalence.equivalence request `Forward
  | "EQUIVPROOF" -> Equivalence.equivalence request `Proof
  | "TRANSPPROOF" -> Equivalence.transport_proof request
  | _ -> bind_reflection request
