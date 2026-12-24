(* Give the interface a structural signature independent of Dune's alias. *)
module Values = struct
  type visibility = Explicit | Implicit | Instance
  type associativity = Left_assoc | Right_assoc | Non_assoc
  type declared_fixity = associativity * float

  (* A copied name has a fresh stamp and a semantic target. The global count
   at the copy places the stamp in the same ordering as defined names. *)
  type name =
    | Defined_name of int
    | Refixed_name of int * declared_fixity
    | Copied_name of {
        target : int;
        stamp : int;
        before_global : int;
        spelling : string;
        erased : bool;
        refixed : declared_fixity option;
      }

  let name_target = function
    | Defined_name id | Refixed_name (id, _) | Copied_name { target = id; _ } ->
        id

  let[@zero_alloc strict] compare_names left right =
    match (left, right) with
    | Copied_name left, Copied_name right -> left.stamp - right.stamp
    | name, Copied_name alias ->
        if name_target name < alias.before_global then -1 else 1
    | Copied_name alias, name ->
        if name_target name < alias.before_global then 1 else -1
    | _ -> name_target left - name_target right

  (* Text offsets mark UTF-8 suffixes. Word limbs are unsigned 32-bit values
   stored as tagged integers so checked import snapshots can serialize them.
   A name literal, Agda's [quote x], identifies a global or a copy. A metavariable
   literal names a metavariable to a running metaprogram. *)
  module Wide = Natural

  type literal =
    | Nat of int
    | Text of string * int
    | Character of int
    | Word of { high : int; low : int }
    | Name of name
    | Metavariable of int
    | Wide_nat of Wide.t
    | Float of float

  let text bytes = Text (bytes, 0)

  let word_text ~high ~low =
    Int64.logor (Int64.shift_left (Int64.of_int high) 32) (Int64.of_int low)
    |> Printf.sprintf "%Lu"

  let text_contents bytes start =
    if start = 0 then bytes
    else String.sub bytes start (String.length bytes - start)

  let[@zero_alloc strict] equal_text left left_start right right_start =
    if left_start = 0 && right_start = 0 then String.equal left right
    else
      let length = String.length left - left_start in
      length = String.length right - right_start
      && (left == right
         || Source.equal_slice (Source.of_string left) ~start:left_start
              (Source.of_string right) ~other_start:right_start ~length)

  (* Agda compares denotations via Maybe Word64. NaNs share the absent
   representation and the sign bit distinguishes the two zeros. *)
  let[@zero_alloc strict] (compare_floats @ portable) x y =
    if Float.is_nan x then if Float.is_nan y then 0 else -1
    else if Float.is_nan y then 1
    else Int64.unsigned_compare (Int64.bits_of_float x) (Int64.bits_of_float y)

  let float_text x =
    if Float.is_nan x then "NaN"
    else if Float.is_infinite x then if x < 0. then "-Infinity" else "Infinity"
    else Printf.sprintf "%.17g" x

  let equal_literals left right =
    match (left, right) with
    | Float x, Float y -> compare_floats x y = 0
    | Wide_nat left, Wide_nat right -> Wide.compare left right = 0
    | Nat left, Nat right
    | Character left, Character right
    | Metavariable left, Metavariable right ->
        left = right
    | Name left, Name right -> compare_names left right = 0
    | Text (left, left_start), Text (right, right_start) ->
        equal_text left left_start right right_start
    | Word left, Word right -> left.high = right.high && left.low = right.low
    | _ -> false

  let[@zero_alloc strict] (compare_literals @ portable) left right =
    match (left, right) with
    | Float x, Float y -> compare_floats x y
    | Wide_nat left, Wide_nat right -> Wide.compare left right
    | Nat left, Nat right
    | Character left, Character right
    | Metavariable left, Metavariable right ->
        left - right
    | Name left, Name right -> compare_names left right
    | Text (left, left_start), Text (right, right_start) ->
        let length = String.length left - left_start in
        let order = length - (String.length right - right_start) in
        if order <> 0 then order
        else if left == right then 0
        else
          let common =
            Source.common_prefix (Source.of_string left) ~start:left_start
              (Source.of_string right) ~other_start:right_start ~length
          in
          if common = length then 0
          else if common < 0 then left_start - right_start
          else
            Char.code (String.unsafe_get left (left_start + common))
            - Char.code (String.unsafe_get right (right_start + common))
    | Word left, Word right ->
        let order = left.high - right.high in
        if order <> 0 then order else left.low - right.low
    | Metavariable _, _ -> 1
    | _, Metavariable _ -> -1
    | Name _, _ -> 1
    | _, Name _ -> -1
    | Word _, _ -> 1
    | _, Word _ -> -1
    | Float _, _ -> 1
    | _, Float _ -> -1
    | Nat _, _ -> -1
    | _, Nat _ -> 1
    | Wide_nat _, _ | Text _, Character _ -> -1
    | _, Wide_nat _ | Character _, Text _ -> 1

  (* [erased] marks quantity 0, written [@0] or [@erased]: the argument is not
   available at run time. [tactic] is the metaprogram of a function type's
   [@(tactic t)] domain, of type [Term → TC ⊤], scoped like the domain. In a
   [VPi] it is a term in the environment of the codomain's closure. The
   elaborator runs it to solve an omitted argument; conversion ignores it.
   [flat] marks the cohesion [@♭]: the argument may only use flat variables. *)
  type binder = {
    name : string;
    visibility : visibility;
    irrelevant : bool;
    erased : bool;
    flat : bool;
    tactic : term option;
    transport_levels : transport_levels;
  }

  (* Both level terms are scoped like the domain, outside the Pi binder. *)
  and transport_levels =
    | Unknown_levels
    | Closed_levels of int * int
    | Open_levels of term * term

  and term =
    | Var of int
    | Def of int
    | Con of int
    | Meta of int
    | Lam of binder * term
    | Pi of binder * term * term
    | App of term * term
    | Proj of term * int * int
    | Sort of sort
    | Lit of literal

  (* [Strict] and [Strict_omega] are the strict universes [SSet ℓ] and
   [SSetω], and [Interval_universe] is [IUniv], the sort of the cubical
   interval. Decision 0496 records their rules. [Proposition_omega n] is
   [Propω n]. [Size_universe] is [SizeUniv], the sort of sizes under
   --sized-types: nothing but sizes lives in it, a function type from sizes
   has the sort of its codomain, and its own sort is Setω. *)
  and sort =
    | Universe of term
    | Proposition of term
    | Omega of int
    | Strict of term
    | Strict_omega of int
    | Proposition_omega of int
    | Interval_universe
    | Level_universe
    | Size_universe

  type value =
    | VRigid of int * spine
    | VFlex of int * spine
    | VDef of int * spine
    | VBlocked of int * spine * int
    | VCall of int * spine * value
    (* The reduct of a call, computed when first forced. Only the result
       of a [VCall] that a session retains is pending. *)
    | VPending of pending
    | VCon of int * operand list
    | VLam of binder * closure
    | VPi of binder * value * closure
    | VSort of vsort
    | VLit of literal
    | VLevel of int * (value * int) list
    (* A checked direct function projection of a transported record.
     The spine holds the four transport arguments, the projection and
     any subsequent eliminations, newest first. *)
    | VField_transport of int * spine

  and vsort =
    | VUniverse of value
    | VProposition of value
    | VOmega of int
    | VStrict of value
    | VStrict_omega of int
    | VProposition_omega of int
    | VInterval_universe
    | VLevel_universe
    | VSize_universe

  and pending = {
    callee : int;
    arguments : spine;
    reduct : (int * value) option Atomic.t;
  }

  and spine = elim list
  and elim = EApp of operand | EProj of int * int
  and closure = { env : operand list; body : term }

  (* An application argument, a closure environment cell or a constructor
   field. Today it always holds a value. Observe one through
   [Eval.force_operand] or [Eval.read_cell]. Reading [operand_raw]
   directly is reserved for code that keeps the operand unobserved, such
   as moving it to another operand position, or that treats any value it
   does not recognise conservatively. Decision 1353 records the plan. *)
  and operand = { operand_raw : value } [@@unboxed]

  type tree =
    | Body of term
    | Bind of tree
    | Bound of term * tree
    | Split of {
        slot : int;
        data : int;
        branches : (int * tree) option iarray;
        (* Forced shapes of existing slots, by branch and de Bruijn index.
         Used by termination checking and inverse-head construction. *)
        index_refinements : (int * term) list iarray option;
      }
    | Split_literal of {
        slot : int;
        cases : (literal * tree) iarray;
        fallback : tree;
      }
    | Unreachable
    (* A definition by copatterns of a record without eta or of a path
     through a record. Projecting field [i] runs [fields.(i)] on the same
     arguments, or gives the erased value where that is [erased].
     Conversion can expose all fields only for a record with eta. *)
    | Copattern of { record : int; fields : int iarray }

  type builtin =
    | Nat_plus
    | Nat_minus
    | Nat_times
    | Nat_equal
    | Nat_less
    | Nat_div_helper
    | Nat_mod_helper

  type strict = Force | Force_lemma of int
  type text_kind = Character_type | String_type
  type word_operation = Word_to_nat | Word_from_nat
  type float_rounding = Nearest_even | Floor | Ceiling

  (* The elementary functions Agda's Float primitives take from GHC's Double
   instances: libm for the unary ones and [**], and the class default of
   [atan2]. *)
  type float_function =
    | Exp
    | Log
    | Sin
    | Cos
    | Tan
    | Asin
    | Acos
    | Atan
    | Sinh
    | Cosh
    | Tanh
    | Asinh
    | Acosh
    | Atanh

  type float_binary = Pow | Atan2
  type integer_constructors = { pos : int; negsuc : int }
  type optional_constructors = { none : int; some : int }

  type float_operation =
    | Float_equal
    | Float_less
    | Float_le
    | Float_infinite
    | Float_nan
    | Float_negative_zero
    | Float_safe_integer
    | Float_add
    | Float_sub
    | Float_mul
    | Float_div
    | Float_negate
    | Float_sqrt
    | Float_function of float_function
    | Float_binary of float_binary
    | Float_from_nat
    | Float_from_int of integer_constructors
    | Float_to_word of optional_constructors
    | Float_round of
        float_rounding * integer_constructors * optional_constructors
    | Float_decode of integer_constructors * optional_constructors * int
    | Float_encode of integer_constructors * optional_constructors
    | Float_to_ratio of integer_constructors * int

  type injective_conversion =
    | Word_to_nat_injective
    | Char_to_nat_injective
    | String_to_list_injective
    | String_from_list_injective
    | Float_to_word_injective
    | Meta_to_nat_injective
    | Name_to_words_injective

  type character_property =
    | Lower
    | Digit
    | Alpha
    | Space
    | Ascii
    | Latin1
    | Print
    | Hex_digit

  type char_list = { nil : int; cons : int }
  type string_split = { nothing : int; just : int; pair : int }

  type text_operation =
    | Char_to_nat
    | Nat_to_char
    | Char_equal
    | Char_property of character_property
    | Char_upper
    | Char_lower
    | Show_char
    | Show_string
    | String_to_list of char_list
    | String_from_list of char_list
    | String_uncons of string_split
    | String_append
    | String_equal
    | Show_nat
    | Show_int of { positive : int; negative : int }

  (* The interval's endpoints and connections, which negation produces. *)
  type interval_names = { zero : int; one : int; min : int; max : int }

  (* Operations on name literals, [primQNameEquality], [primQNameLess], and
   [primShowQName]. *)
  type name_operation =
    | Name_equal
    | Name_less
    | Show_name
    | Name_fixity of {
        make : int;
        left_assoc : int;
        right_assoc : int;
        non_assoc : int;
        related : int;
        unrelated : int;
      }

  (* Checked projections used by transport through a glued type. *)
  type glue_names = {
    equiv_fun : int;
    fst : int;
    snd : int;
    proof : int;
    centre : int;
    (* Present only for extensions with a known open-face computation. *)
    uniform_paths : int option;
  }

  (* The Kan operations of Cubical Agda. [transp] and [hcomp] reduce for the
   type formers that decisions 0607 and 0608 list. [primComp] reduces to the
   [primHComp] and [primTransp] that it names, as decision 0621 records. *)
  type kan_operation =
    | Transport
    | Homogeneous_composition
    | Composition of { transport : int; composition : int }
    | Glue_universe of int
    | Unglue_universe of { transport : int; glue : int }
    | Face_forall
    | Glue_type of glue_names
    | Glue of int
    | Unglue of { equiv_fun : int; glue : int }

  (* The globals that a Kan operation's reductions build terms from: the
   interval type and its operations. *)
  type kan_names = {
    interval : int;
    endpoints : interval_names;
    negation : int;
  }

  type primitive =
    | Level_type
    | Level_zero
    | Level_suc
    | Level_max
    | Strict of strict
    | Text_type of text_kind
    | Text_operation of text_operation
    | Word_type
    | Word_operation of word_operation
    | Float_operation of float_operation
    | Conversion_injective of injective_conversion * int
    | Erase_equality of int
    (* The cubical interval [I], its endpoints, and its De Morgan operations. *)
    | Interval_type
    | Interval_zero
    | Interval_one
    | Interval_min
    | Interval_max
    (* Negation moves inwards, so it names the operations it produces. *)
    | Interval_negation of interval_names
    | Name_operation of name_operation
    (* A primitive of Agda whose type is checked but whose computation agx does
     not implement, such as the floating-point operations. Its applications
     stay stuck like those of a postulate, so it can only make conversion
     incomplete. *)
    | Unevaluated
    (* [primPOr]: the union of two partial elements, which picks the one
     whose face is [i1]. *)
    | Partial_union of interval_names
    | Kan of kan_operation * kan_names
    (* The application [p r] of a path [p : PathP A x y], with the arguments
     [ℓ A x y p r]. At an endpoint it is [x] or [y], whatever [p] is, and
     upstream calls it [IApply]. *)
    | Path_apply
    (* [primSubOut], which needs the postulate [inS] that it undoes. *)
    | Sub_out of int
    (* The actual words are private to Agda. A projection on a quoted
       name nevertheless denotes a fixed word. *)
    | Name_to_words

  type function_ = {
    mutable tree : tree option;
    mutable constant : value option;
    mutable builtin : builtin option;
  }

  type field_transport =
    | Needs_filler
    | Type_parameter of int
    | Family_parameter of { position : int; first_level : term }
    | Independent_field of { level : term; domain : term }
    (* Explicit no-eta records without pattern matching compute on
       projections. An enclosing dependency may disappear further down. *)
    | Copattern_filler
    | Copattern_field of { level : term; domain : term }

  type datatype = {
    parameters : int;
    indices : int;
    mutable constructors : int array;
    mutable record : bool;
    mutable eta : bool;
    mutable projections : int array;
    (* Direct parameter positions count from zero. Independent field
     types and levels are open over the projection telescope. *)
    mutable transport_parameters : field_transport array;
    (* For a record, which fields are irrelevant. All values of such a field
     are equal, so its projection is the one erased value. *)
    mutable irrelevant : bool array;
    mutable positive : bool array;
    mutable defined : bool;
  }

  type constructor = {
    datatype : int;
    ordinal : int;
    parameters : int;
    fields : int;
    (* One entry per de Bruijn field of a certified linear pattern.
     [Some [||]] certifies closed indices of a nullary constructor. *)
    index_fields : bool array option;
  }

  type definition =
    | Axiom
    | Function of function_
    | Datatype of datatype
    | Constructor of constructor
    | Primitive of primitive

  (* A finished call, kept for later equal calls. *)
  type call_read = {
    callee : int;
    inputs : value list;
    output : value;
    call_depth : int;
    call_bound : int;
  }
end

module type S = module type of Values
