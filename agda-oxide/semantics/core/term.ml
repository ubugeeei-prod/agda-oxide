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
   elaborator runs it to solve an omitted argument; conversion ignores it. *)
type binder = {
  name : string;
  visibility : visibility;
  irrelevant : bool;
  erased : bool;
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
  | Float_round of float_rounding * integer_constructors * optional_constructors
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
type glue_names = { equiv_fun : int; fst : int; snd : int; proof : int }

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
type kan_names = { interval : int; endpoints : interval_names; negation : int }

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
  | Function_field of { level : term; domain : term }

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

(* Which environment cells each leaf of a case tree reads, for a function
   with a clause that discards an argument. It mirrors the nodes that
   [Eval.run] passes without evaluating a term or observing more than a
   constructor. [reads] is a mask by de Bruijn index, or [-1] for every
   cell. [Demand_stop] stands for any other node, where every argument is
   evaluated as before. Decision 1323 records the scheme. *)
type demand =
  | Demand_body of { body : term; reads : int }
  | Demand_bind of demand
  | Demand_alias of { index : int; rest : demand }
  | Demand_split of { slot : int; branches : (int * demand) option iarray }
  | Demand_stop

(* [discards] marks, by position in call order, each argument that some
   leaf neither splits on nor reads. [arity] counts the leading binders:
   a call with fewer arguments is stuck at once. [source] is the tree the
   plan describes. *)
type demand_plan = {
  source : tree;
  demand : demand;
  discards : int;
  arity : int;
}

type demand_sites = Sites_unknown | Sites_absent | Sites_present

(* These shapes are disjoint. Keep only the immutable tree evidence here.
   Native handles and promotion counters belong to a single evaluator. *)
type call_plan =
  | Ordinary_call
  | Demand_call of demand_plan
  | Pair_member of { owner : int; source : tree; sibling : tree }
  | Field_call of {
      after_first : tree;
      remaining_binders : int;
      field : int;
      projection : int;
    }
  | Family_call of { source : tree; data : int; no : int; yes : int }
  | Pair_call of {
      source : tree;
      arity : int;
      record : int;
      first : int;
      second : int;
    }

exception Unbounded_reads

(* The cells [term] reads under [depth] binders, as a mask by de Bruijn
   index. A tactic, an index past the mask or exhausting the shared node
   budget [remaining] reads every cell. *)
let term_reads remaining depth term =
  let rec visit depth mask term =
    decr remaining;
    if !remaining < 0 then raise Unbounded_reads;
    match term with
    | Var index when index >= depth ->
        let slot = index - depth in
        if slot >= Sys.int_size - 2 then raise Unbounded_reads
        else mask lor (1 lsl slot)
    | Var _ | Def _ | Con _ | Meta _ | Lit _ -> mask
    | Lam (binder, body) -> visit (depth + 1) (bound depth mask binder) body
    | Pi (binder, domain, body) ->
        visit (depth + 1) (visit depth (bound depth mask binder) domain) body
    | App (fn, argument) -> visit depth (visit depth mask fn) argument
    | Proj (record, _, _) -> visit depth mask record
    | Sort (Universe level | Proposition level | Strict level) ->
        visit depth mask level
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ->
        mask
  and bound depth mask binder =
    match (binder.tactic, binder.transport_levels) with
    | Some _, _ -> raise Unbounded_reads
    | None, Open_levels (domain, codomain) ->
        visit depth (visit depth mask domain) codomain
    | None, (Unknown_levels | Closed_levels _) -> mask
  in
  match visit depth 0 term with mask -> mask | exception Unbounded_reads -> -1

(* [origins] gives, for each cell by de Bruijn index, the call position of
   the argument it holds, or [-1] for a constructor field. [observed] marks
   the positions split on along this path. *)
let demand_plan source =
  let budget = ref 65_536 in
  let reads term = term_reads budget 0 term in
  let rec origin index = function
    | o :: rest -> if index = 0 then o else origin (index - 1) rest
    | [] -> -1
  in
  let rec unread_args mask observed index acc = function
    | [] -> acc
    | o :: rest ->
        let read =
          mask = -1 || (index < Sys.int_size - 2 && mask land (1 lsl index) <> 0)
        in
        let acc =
          if o >= 0 && (not read) && observed land (1 lsl o) = 0 then
            acc lor (1 lsl o)
          else acc
        in
        unread_args mask observed (index + 1) acc rest
  in
  let rec visit origins size next observed tree =
    decr budget;
    if !budget <= 0 then #(Demand_stop, 0)
    else
      match tree with
      | Body body ->
          let reads = reads body in
          #(Demand_body { body; reads }, unread_args reads observed 0 0 origins)
      | Bind rest ->
          if next >= Sys.int_size - 2 then #(Demand_stop, 0)
          else
            let #(rest, discards) =
              visit (next :: origins) (size + 1) (next + 1) observed rest
            in
            #(Demand_bind rest, discards)
      | Bound (Var index, rest) when index < size ->
          let #(rest, discards) =
            visit
              (origin index origins :: origins)
              (size + 1) next observed rest
          in
          #(Demand_alias { index; rest }, discards)
      | Split { slot; branches; _ } when slot >= 0 && slot < size ->
          let o = origin (size - 1 - slot) origins in
          let observed = if o >= 0 then observed lor (1 lsl o) else observed in
          let discards = ref 0 in
          let branches =
            Iarray.map
              (function
                | None -> None
                | Some (count, subtree) ->
                    let rec fields count origins =
                      if count = 0 then origins
                      else fields (count - 1) (-1 :: origins)
                    in
                    let #(demand, d) =
                      visit (fields count origins) (size + count) next observed
                        subtree
                    in
                    discards := !discards lor d;
                    Some (count, demand))
              branches
          in
          #(Demand_split { slot; branches }, !discards)
      | Bound _ | Split _ | Split_literal _ | Unreachable | Copattern _ ->
          #(Demand_stop, 0)
  in
  let #(demand, discards) = visit [] 0 0 0 source in
  let rec arity count = function
    | Bind rest -> arity (count + 1) rest
    | _ -> count
  in
  if discards = 0 then Ordinary_call
  else Demand_call { source; demand; discards; arity = arity 0 source }

let compile_call = function
  | Bind
      (Split
        {
          slot = 0;
          data;
          branches = [: Some (0, Body (Def no)); Some (0, Body (Def yes)) :];
          _;
        }) as source ->
      Family_call { source; data; no; yes }
  | Bind after_first as source ->
      let rec scan remaining_binders = function
        | Bind next when remaining_binders < 31 ->
            scan (remaining_binders + 1) next
        | Body (Proj (Var 0, field, projection)) ->
            Field_call { after_first; remaining_binders; field; projection }
        | _ -> demand_plan source
      in
      scan 0 after_first
  | _ -> Ordinary_call

(* [Projection_at n] stores the zero-based principal argument of a
   proper projection or one retained by applying a module. *)
type projection_status =
  | No_projection
  | Projection_candidate
  | Projection_at of int

type global = {
  mutable call_plan : call_plan;
  (* Declaration-site eligibility for the projection-like shape test.
     The importing module may use different options from the defining one. *)
  mutable projection_status : projection_status;
  (* Only a checked [λ ()] helper, never an ordinary absurd clause or a
     braced pattern lambda. Its printed name carries no such evidence. *)
  mutable absurd_lambda : bool;
  name : string;
  mutable declared_fixity : declared_fixity option;
  mutable type_ : term;
  mutable type_value : value;
  mutable definition : definition;
  (* An abstract or opaque definition outside the scope that may unfold it.
     Its clauses are withheld, so its applications wait for them as for an
     undefined function, and conversion treats them as stuck for good. A
     sealed datatype keeps its constructors but has no eta-equality. *)
  mutable sealed : bool;
  (* Whether a leaf of this function calls a [Demand_call] function with
     an operand that costs work at a discardable position, found when the
     evaluator first runs a leaf. Only evaluation speed depends on it. *)
  mutable demand_sites : demand_sites;
}

(* A frozen metavariable stands for something that is settled otherwise and
   may no longer be solved: an equation that would need to solve it waits. *)
type meta = {
  mutable solution : value option;
  origin : int;
  (* Where this metavariable belongs: its own number, or that of the one it
     stands in for, which narrowing or an eta expansion replaced. A
     declaration owns the metavariables born after its start. *)
  mutable birth : int;
  mutable frozen : bool;
  (* Between two metavariables, one that is kept is the one left unsolved:
     the other is solved to it. *)
  mutable kept : bool;
  (* An underscore checked in an irrelevant position can use evidence from
     the other side of a conversion. *)
  mutable irrelevant_goal : bool;
  (* A level that can default to zero if nothing requires a larger value.
     Its arity gives the number of variables over which zero is closed. *)
  mutable default_level_arity : int;
}

(* The left-hand side of a rewrite rule, Agda's non-linear patterns
   restricted to the first-order fragment that agx accepts. A variable is a
   level of the rule's telescope, bound by its first occurrence; a repeated
   occurrence is compared with that binding, and its flag tells whether the
   variable's type is a datatype without eta, at which distinct neutral
   values are not convertible. An application
   pattern matches a stuck application of the same definition, or a
   constructor with its fields, to exactly as many arguments. A literal is
   compared after the variables are bound, as Agda compares a term pattern.
   Decision 0567 records the fragment. *)
type rewrite_pattern =
  | Rewrite_variable of int
  | Rewrite_repeat of int * bool
  | Rewrite_application of int * rewrite_pattern list
  | Rewrite_literal of literal

(* [proof] is the rule's name, [head] the symbol it rewrites, and [rhs] the
   right-hand side over the [variables] of its telescope. Agda makes the head
   not injective only in the signature of the module that defines it, so
   [uninvertible] holds when the rule was declared in that module. *)
type rewrite_rule = {
  proof : int;
  head : int;
  uninvertible : bool;
  patterns : rewrite_pattern list;
  arity : int;
  variables : int;
  rhs : term;
}

(* The rules that reduction uses: [heads] is sorted, and [rules.(i)] holds
   the rules of [heads.(i)], newest first, which is the order Agda tries
   them in. *)
type rewriting = {
  heads : int iarray;
  rules : rewrite_rule list iarray;
  constructor_heads : bool;
}

let no_rewriting =
  {
    heads = Iarray.of_list [];
    rules = Iarray.of_list [];
    constructor_heads = false;
  }

(* [inversion] is the inversion depth at which the equation was postponed;
   a retry resumes there, as upstream's constraints keep their context. A
   [guarded] equation waits until its left side is no longer a
   metavariable, even where unification could solve that metavariable: Agda
   postpones an application whose function type is a metavariable until
   something else determines it. *)
type postponed = {
  level : int;
  left : value;
  right : value;
  origin : int;
  inversion : int;
  arguments : int;
  guarded : bool;
}

type resource = Steps | Depth | Globals | Metas | Literal

exception Mismatch
exception Invalid_function_sort
exception Resource_exhausted of resource
exception Internal of string

(* Operand syntax kept while running a metaprogram. A computation's value
   identifies the application that built it. A continuation's environment
   cell identifies the particular binding that received an operand. *)
type operand_key =
  | Application_operand of value
  | Bound_operand of operand list

type operand_capture = {
  quotation : int;
  omega_quotation : int option;
  return : int option;
  mutable operands : (operand_key * closure) option array;
  mutable next_operand : int;
}

(* Cubical operations used by conversion to restrict partial elements
   and reconstruct compositions. Each identifier is [-1] until bound. *)
type faces = {
  is_one : int;
  path : int;
  path_elim : int;
  union : int;
  transport : int;
  hcomp : int;
  endpoints : interval_names;
}

let no_faces =
  {
    is_one = -1;
    path_elim = -1;
    union = -1;
    transport = -1;
    hcomp = -1;
    path = -1;
    endpoints = { zero = -1; one = -1; min = -1; max = -1 };
  }

(* Acceleration state belongs to one evaluator and starts empty on a fork. *)
type eval_mode = Reference | Cached | Native | Projection

type family_plan = {
  tree : tree;
  mutable calls : int;
  mutable native : Word_select.t option;
}

type family_cache = {
  mode : eval_mode;
  slots : family_plan option array;
  mutable hits : int;
  mutable native_hits : int;
}

(* Active during a single conversion or operand evaluation. A transport
   outside either scope can borrow the subtree bounds alone. *)
type evaluation_scope = {
  mutable opening_at : int;
  mutable bounds_at : int;
  mutable reading_line : bool;
  mutable capture_after : int;
  mutable flexible_scrutinee : value or_null;
  mutable captures : (value * value) list array;
  lines : (value * int * value) option array;
  mutable line_count : int;
  mutable bounds : (value array * int array) option;
  mutable nonvariant : (int * tree * int) option array;
}

type projection_source = Argument of int | Constructor_field of int
type projection_arm = { arity : int; fields : int; result : projection_source }

type projection_plan = {
  argument : int;
  datatype : int;
  arms : projection_arm option iarray;
}

type projection_cache = {
  trees : tree array;
  plans : projection_plan option array;
  mutable reductions : int;
}

type evaluation_cache =
  | Uncached
  | Families of family_cache
  | Projections of projection_cache

let evaluation_cache = function
  | Reference -> Uncached
  | Projection ->
      Projections
        {
          trees = Array.make 256 Unreachable;
          plans = Array.make 256 None;
          reductions = 0;
        }
  | (Native | Cached) as mode ->
      Families { mode; slots = Array.make 16 None; hits = 0; native_hits = 0 }

let evaluation_scope () =
  {
    opening_at = -1;
    bounds_at = -1;
    reading_line = false;
    capture_after = -1;
    flexible_scrutinee = Null;
    captures = [||];
    lines = Array.make 4 None;
    line_count = 0;
    bounds = None;
    nonvariant = [||];
  }

let fresh_evaluation_cache = function
  | Uncached -> Uncached
  | Families cache -> evaluation_cache cache.mode
  | Projections _ -> evaluation_cache Projection

module Inference_ids = Set.MakePortable (Int)

type call_inference = Unique | Marked of Inference_ids.t | Lossy

let infer_arguments mode id =
  match mode with
  | Unique -> false
  | Marked ids -> Inference_ids.mem id ids
  | Lossy -> true

type t = {
  evaluation : evaluation_cache;
  scope : evaluation_scope;
  mutable globals : global array;
  mutable global_count : int;
  max_globals : int;
  mutable metas : meta array;
  mutable meta_count : int;
  max_metas : int;
  mutable postponed : postponed list;
  mutable solved : int;
  mutable solution_trail : (int * value option) list option;
  mutable preserved_meta_scopes : int list;
  mutable signature_mark : int;
  mutable operand_capture : operand_capture option;
  mutable fuel : int;
  mutable depth : int;
  max_depth : int;
  mutable origin : int;
  mutable nat_zero : int;
  mutable nat_suc : int;
  mutable bool_true : int;
  mutable bool_false : int;
  mutable level_universe : bool;
  mutable omega_in_omega : bool;
  mutable call_inference : call_inference;
  mutable faces : faces;
  mutable transp_proof : bool;
  (* Every rewrite rule checked in this state, by number, and the rules of
     the modules that the module being checked sees. *)
  mutable rewrite_rules : rewrite_rule array;
  mutable rewrite_rule_count : int;
  mutable rewriting : rewriting;
  (* Upstream's [eInjectivityDepth] and [--inversion-max-depth]: how many
     inversions enclose the current comparison, and how many may. *)
  mutable inversion_depth : int;
  (* Each ordinary elimination argument opens its own comparison problem
     inside the original constraint. *)
  mutable argument_depth : int;
  mutable max_inversion_depth : int;
  (* How many function leaves with demand sites enclose the current
     evaluation. Only then does an application look for a [Demand_call]
     head before evaluating an operand. *)
  mutable demand_depth : int;
}

let level_type = 0
let level_zero = 1
let level_suc = 2
let level_max = 3
let erased = 4

(* What a stuck match waits for: a metavariable (its index, from 0), nothing
   that can change ([rigid]), or the clauses of a function that has none yet.
   The last names that function, so the match is run again exactly when it is
   defined. *)
let rigid = -1
let undefined id = -(id + 2)
let undefined_function blocker = -(blocker + 2)
let is_undefined blocker = blocker <= -2
let unknown_level = 1 lsl 40

(* Fillers for the unused part of a store. They are made anew for each store:
   a record with mutable fields shared by every state would be shared by every
   domain that checks. *)
let dummy_global () =
  {
    name = "";
    declared_fixity = None;
    call_plan = Ordinary_call;
    projection_status = No_projection;
    absurd_lambda = false;
    type_ = Var 0;
    type_value = VLit (Nat 0);
    definition = Axiom;
    sealed = false;
    demand_sites = Sites_unknown;
  }

let dummy_meta () =
  {
    solution = None;
    origin = 0;
    birth = 0;
    frozen = false;
    kept = false;
    irrelevant_goal = false;
    default_level_arity = -1;
  }

let zero_level = VLevel (0, [])
let set_zero = VSort (VUniverse zero_level)

let explicit name =
  {
    name;
    visibility = Explicit;
    irrelevant = false;
    erased = false;
    tactic = None;
    transport_levels = Unknown_levels;
  }

(* Tactics and the two levels live outside the bound variable.
   A binder with no scoped terms is shared. *)
let map_binder_terms (f @ local) binder =
  match (binder.tactic, binder.transport_levels) with
  | None, (Unknown_levels | Closed_levels _) -> binder
  | tactic, levels ->
      let tactic = match tactic with None -> None | Some t -> Some (f t) in
      let transport_levels =
        match levels with
        | Open_levels (d, c) -> Open_levels (f d, f c)
        | _ -> levels
      in
      { binder with tactic; transport_levels }

let binder_uses (test @ local) binder =
  (match binder.tactic with None -> false | Some t -> test t)
  ||
  match binder.transport_levels with
  | Open_levels (d, c) -> test d || test c
  | Unknown_levels | Closed_levels _ -> false

(* Small de Bruijn indices are shared: quotation and metavariable terms build
   them constantly, and terms are immutable. *)
let shared_variables = Iarray.init 64 (fun index -> Var index)

let var index =
  if index >= 0 && index < 64 then Iarray.get shared_variables index
  else Var index

let add_global st ~name ~type_ ~type_value definition =
  if st.global_count = st.max_globals then raise (Resource_exhausted Globals);
  if st.global_count = Array.length st.globals then (
    let capacity = max 64 (2 * Array.length st.globals) in
    let globals = Array.make (min capacity st.max_globals) (dummy_global ()) in
    Array.blit st.globals 0 globals 0 st.global_count;
    st.globals <- globals);
  let id = st.global_count in
  st.globals.(id) <-
    {
      name;
      declared_fixity = None;
      call_plan = Ordinary_call;
      projection_status = No_projection;
      absurd_lambda = false;
      type_;
      type_value;
      definition;
      sealed = false;
      demand_sites = Sites_unknown;
    };
  st.global_count <- id + 1;
  id

(* Upstream's default for [--inversion-max-depth]. *)
let default_max_inversion_depth = 50

let create ?(eval_mode = Reference) ?(max_steps = 100_000_000)
    ?(max_depth = 20_000) ?(max_globals = 4_000_000) ?(max_metas = 16_000_000)
    () =
  if max_steps < 0 || max_depth < 0 || max_globals < 5 || max_metas < 0 then
    invalid_arg "Core.create: invalid resource limit";
  let st =
    {
      evaluation = evaluation_cache eval_mode;
      scope = evaluation_scope ();
      globals = [||];
      global_count = 0;
      max_globals;
      metas = [||];
      meta_count = 0;
      max_metas;
      postponed = [];
      solved = 0;
      solution_trail = None;
      preserved_meta_scopes = [];
      signature_mark = 0;
      operand_capture = None;
      fuel = max_steps;
      depth = 0;
      max_depth;
      origin = 0;
      nat_zero = -1;
      nat_suc = -1;
      bool_true = -1;
      bool_false = -1;
      level_universe = false;
      omega_in_omega = false;
      call_inference = Unique;
      faces = no_faces;
      transp_proof = false;
      rewrite_rules = [||];
      rewrite_rule_count = 0;
      rewriting = no_rewriting;
      inversion_depth = 0;
      argument_depth = 0;
      max_inversion_depth = default_max_inversion_depth;
      demand_depth = 0;
    }
  in
  let level = Def level_type in
  let set = Sort (Universe (Def level_zero)) in
  let arrow domain codomain = Pi (explicit "_", domain, codomain) in
  let level_value = VDef (level_type, []) in
  let closure body = { env = []; body } in
  let add name type_ type_value primitive =
    ignore (add_global st ~name ~type_ ~type_value (Primitive primitive))
  in
  add "Level" (Sort Level_universe) (VSort VLevel_universe) Level_type;
  add "lzero" level level_value Level_zero;
  add "lsuc" (arrow level level)
    (VPi (explicit "_", level_value, closure level))
    Level_suc;
  add "_⊔_"
    (arrow level (arrow level level))
    (VPi (explicit "_", level_value, closure (arrow level level)))
    Level_max;
  (* The canonical stand-in for every irrelevant argument. It is never
     inspected, so its recorded type is unused. *)
  ignore
    (add_global st ~name:"_" ~type_:set
       ~type_value:(VSort (VUniverse zero_level)) Axiom);
  st

(* A new owner gets fresh writable entries. Terms, values, and checked case
   trees are immutable and keep their sharing. *)
let fork st ~fuel =
  let copy_definition = function
    | Function { tree; constant; builtin } ->
        Function { tree; constant; builtin }
    | Datatype data ->
        Datatype
          {
            parameters = data.parameters;
            indices = data.indices;
            constructors = Array.copy data.constructors;
            record = data.record;
            eta = data.eta;
            projections = Array.copy data.projections;
            transport_parameters = Array.copy data.transport_parameters;
            irrelevant = Array.copy data.irrelevant;
            positive = Array.copy data.positive;
            defined = data.defined;
          }
    | Constructor constructor ->
        Constructor
          {
            datatype = constructor.datatype;
            ordinal = constructor.ordinal;
            parameters = constructor.parameters;
            fields = constructor.fields;
            index_fields = Option.map Array.copy constructor.index_fields;
          }
    | (Axiom | Primitive _) as definition -> definition
  in
  let globals = Array.copy st.globals in
  for id = 0 to st.global_count - 1 do
    let original = globals.(id) in
    globals.(id) <-
      { original with definition = copy_definition original.definition }
  done;
  let metas = Array.copy st.metas in
  for id = 0 to st.meta_count - 1 do
    let meta = metas.(id) in
    metas.(id) <- { meta with solution = meta.solution }
  done;
  {
    evaluation = fresh_evaluation_cache st.evaluation;
    scope = evaluation_scope ();
    globals;
    global_count = st.global_count;
    max_globals = st.max_globals;
    metas;
    meta_count = st.meta_count;
    max_metas = st.max_metas;
    postponed = st.postponed;
    solved = st.solved;
    solution_trail = st.solution_trail;
    preserved_meta_scopes = st.preserved_meta_scopes;
    signature_mark = st.signature_mark;
    operand_capture = None;
    fuel;
    depth = st.depth;
    max_depth = st.max_depth;
    origin = st.origin;
    nat_zero = st.nat_zero;
    nat_suc = st.nat_suc;
    bool_true = st.bool_true;
    bool_false = st.bool_false;
    level_universe = st.level_universe;
    omega_in_omega = st.omega_in_omega;
    call_inference = st.call_inference;
    faces = st.faces;
    transp_proof = st.transp_proof;
    rewrite_rules = Array.copy st.rewrite_rules;
    rewrite_rule_count = st.rewrite_rule_count;
    rewriting = st.rewriting;
    inversion_depth = st.inversion_depth;
    argument_depth = st.argument_depth;
    max_inversion_depth = st.max_inversion_depth;
    demand_depth = 0;
  }

let bind_naturals st ~zero ~suc =
  st.nat_zero <- zero;
  st.nat_suc <- suc

let bind_boolean st ~value id =
  if value then st.bool_true <- id else st.bool_false <- id

let add_rewrite_rule st rule =
  let count = st.rewrite_rule_count in
  if count = Array.length st.rewrite_rules then (
    let rules = Array.make (max 8 (2 * count)) rule in
    Array.blit st.rewrite_rules 0 rules 0 count;
    st.rewrite_rules <- rules);
  st.rewrite_rules.(count) <- rule;
  st.rewrite_rule_count <- count + 1;
  count

let rewrite_rule st number =
  if number < 0 || number >= st.rewrite_rule_count then
    raise (Internal "unknown rewrite rule");
  st.rewrite_rules.(number)

(* Take the newest-first list in scope. Insert oldest first so the rules of
   each head are tried newest first. *)
let activate_rewrite_rules st numbers =
  let rules = List.rev_map (rewrite_rule st) numbers in
  let heads =
    List.sort_uniq Int.compare (List.map (fun rule -> rule.head) rules)
    |> Array.of_list
  in
  let table = Array.make (Array.length heads) [] in
  let rec position id lower upper =
    let middle = lower + ((upper - lower) / 2) in
    if heads.(middle) = id then middle
    else if heads.(middle) < id then position id (middle + 1) upper
    else position id lower middle
  in
  List.iter
    (fun rule ->
      let index = position rule.head 0 (Array.length heads) in
      table.(index) <- rule :: table.(index))
    rules;
  st.rewriting <-
    {
      heads = Iarray.init (Array.length heads) (Array.get heads);
      rules = Iarray.init (Array.length table) (Array.get table);
      constructor_heads =
        Array.exists
          (fun id ->
            match st.globals.(id).definition with
            | Constructor _ -> true
            | _ -> false)
          heads;
    }

(* The current table represents [previous]. A single added rule for its only
   head can share the whole old rule list. The table remains immutable for
   any saved views that reduce with the old list. *)
let extend_rewrite_rules st ~previous numbers =
  let current = st.rewriting in
  match numbers with
  | number :: tail when tail == previous && Iarray.length current.heads = 1 ->
      let rule = rewrite_rule st number in
      if rule.head = Iarray.unsafe_get current.heads 0 then
        let rules =
          Iarray.of_list [ rule :: Iarray.unsafe_get current.rules 0 ]
        in
        st.rewriting <- { current with rules }
      else activate_rewrite_rules st numbers
  | _ -> activate_rewrite_rules st numbers

(* The rules of a head, newest first. Without rules this is one load and
   one comparison. *)
let[@inline] rewrite_rules_for st id =
  let { heads; rules; _ } = st.rewriting in
  if Iarray.length heads = 0 then []
  else
    let rec find lower upper =
      if lower >= upper then []
      else
        let middle = lower + ((upper - lower) / 2) in
        let head = Iarray.unsafe_get heads middle in
        if head = id then Iarray.unsafe_get rules middle
        else if head < id then find (middle + 1) upper
        else find lower middle
    in
    find 0 (Iarray.length heads)

(* Whether conversion may no longer invert a function, as Agda's
   [setNotInjective] decides. *)
let rewrite_uninvertible st id =
  List.exists (fun rule -> rule.uninvertible) (rewrite_rules_for st id)

let global st id =
  if id < 0 || id >= st.global_count then raise (Internal "unknown global");
  st.globals.(id)

let global_count st = st.global_count
let remaining_steps st = st.fuel

let projection_hits st =
  match st.evaluation with
  | Projections cache -> cache.reductions
  | Uncached | Families _ -> 0

let depth st = st.depth
let restore_depth st depth = st.depth <- depth

let tick st =
  if st.fuel = 0 then raise (Resource_exhausted Steps);
  st.fuel <- st.fuel - 1

let charge st steps =
  if steps > st.fuel then (
    st.fuel <- 0;
    raise (Resource_exhausted Steps));
  st.fuel <- st.fuel - steps

let enter st =
  if st.depth >= st.max_depth then raise (Resource_exhausted Depth);
  st.depth <- st.depth + 1

let fresh_meta_born ?(default_level_arity = -1) st birth =
  if st.meta_count = st.max_metas then raise (Resource_exhausted Metas);
  if st.meta_count = Array.length st.metas then (
    let capacity = max 64 (2 * Array.length st.metas) in
    let metas = Array.make (min capacity st.max_metas) (dummy_meta ()) in
    Array.blit st.metas 0 metas 0 st.meta_count;
    st.metas <- metas);
  let id = st.meta_count in
  st.metas.(id) <-
    {
      solution = None;
      origin = st.origin;
      birth = (if birth < 0 then st.meta_count else birth);
      frozen = false;
      kept = false;
      irrelevant_goal = false;
      default_level_arity;
    };
  st.meta_count <- id + 1;
  id

let fresh_meta st = fresh_meta_born st (-1)
let meta_count st = st.meta_count
let meta_origin st id = st.metas.(id).origin
let meta_birth st id = st.metas.(id).birth

(* The metavariables from [first] on stand in for parts of [meta]. *)
let adopt_metas st ~first meta =
  let birth = st.metas.(meta).birth in
  for id = first to st.meta_count - 1 do
    if st.metas.(id).birth > birth then st.metas.(id).birth <- birth
  done

let meta_solved st id = st.metas.(id).solution <> None
let meta_frozen st id = st.metas.(id).frozen
let mark_default_level st id arity = st.metas.(id).default_level_arity <- arity
let freeze_meta st id = st.metas.(id).frozen <- true
let keep_meta st id = st.metas.(id).kept <- true
let mark_irrelevant_goal st id = st.metas.(id).irrelevant_goal <- true
let set_origin st origin = st.origin <- origin
let origin st = st.origin
let postponed st = st.postponed
let solved_count st = st.solved

(* Keep a placeholder in the scope where its written term will be checked. *)
let preserve_meta_scope st id (check @ local) =
  let scopes = st.preserved_meta_scopes in
  st.preserved_meta_scopes <- id :: scopes;
  match check () with
  | result ->
      st.preserved_meta_scopes <- scopes;
      result
  | exception error ->
      st.preserved_meta_scopes <- scopes;
      raise error

(* Environments of record-heavy signatures are deep. Skip four cells per
   iteration and finish within the last four. *)
let[@zero_alloc] rec lookup env index =
  match env with
  | _ :: _ :: _ :: _ :: rest when index >= 4 -> lookup rest (index - 4)
  | value :: rest -> (
      if index = 0 then value
      else
        match rest with
        | value :: rest -> (
            if index = 1 then value
            else
              match rest with
              | value :: rest -> (
                  if index = 2 then value
                  else
                    match rest with
                    | value :: _ when index = 3 -> value
                    | _ -> raise (Internal "unbound variable"))
              | [] -> raise (Internal "unbound variable"))
        | [] -> raise (Internal "unbound variable"))
  | [] -> raise (Internal "unbound variable")

let spine_of arguments =
  List.rev_map (fun value -> EApp { operand_raw = value }) arguments

let constructor_info st id =
  match st.globals.(id).definition with
  | Constructor info -> info
  | _ -> raise (Internal "expected a constructor")

let datatype_info st id =
  match st.globals.(id).definition with
  | Datatype info -> info
  | _ -> raise (Internal "expected a datatype")

let irrelevant_field (info : datatype) field =
  field < Array.length info.irrelevant && info.irrelevant.(field)

let eta_record st data =
  match st.globals.(data).definition with
  | Datatype { record = true; eta = true; _ } -> true
  | _ -> false

(* Always narrow a result that fits. Literal equality and ordering can then
   distinguish the two representations by their tags alone. *)
let natural_of_wide n =
  match Wide.to_int n with Some n -> Nat n | None -> Wide_nat n

let widen = function
  | Nat n when n >= 0 -> Wide.of_int n
  | Wide_nat n -> n
  | _ -> raise (Internal "expected a natural literal")

let natural_result = function
  | Some n -> natural_of_wide n
  | None -> raise (Resource_exhausted Literal)

let natural_zero = function Nat 0 -> true | _ -> false
let one = Wide.of_int 1

let natural_pred = function
  | Nat n when n > 0 -> Nat (n - 1)
  | Wide_nat n -> natural_of_wide (Wide.sub n one)
  | _ -> raise (Internal "expected a positive natural literal")

let natural_add a b =
  match (a, b) with
  | Nat x, Nat y when x <= max_int - y -> Nat (x + y)
  | _ -> natural_result (Wide.add (widen a) (widen b))

let natural_sub a b =
  match (a, b) with
  | Nat x, Nat y -> Nat (max 0 (x - y))
  | _ -> natural_of_wide (Wide.sub (widen a) (widen b))

let natural_mul a b =
  match (a, b) with
  | Nat x, Nat y when x = 0 || y <= max_int / x -> Nat (x * y)
  | _ -> natural_result (Wide.mul (widen a) (widen b))

let natural_div_mod n m =
  (* The divisor is suc m. Avoid constructing it when it exceeds n. *)
  if compare_literals n m <= 0 then (Nat 0, n)
  else
    match (n, m) with
    | Nat n, Nat m -> (Nat (n / (m + 1)), Nat (n mod (m + 1)))
    | _ -> (
        match Wide.div_mod (widen n) (widen (natural_add m (Nat 1))) with
        | Some (q, r) -> (natural_of_wide q, natural_of_wide r)
        | None -> raise (Internal "zero successor"))

let checked_add left right =
  if left > max_int - right then raise (Resource_exhausted Literal);
  left + right

let checked_mul left right =
  if left <> 0 && right > max_int / left then raise (Resource_exhausted Literal);
  left * right

let rec field_at fields index =
  (* Constructor fields are stored newest first. *)
  match fields with
  | value :: rest -> if index = 0 then value else field_at rest (index - 1)
  | [] -> raise (Internal "missing constructor field")

let rec free_in index = function
  | Var other -> index = other
  | Def _ | Con _ | Meta _ | Lit _ -> false
  | Lam (_, body) -> free_in (index + 1) body
  | Pi (binder, domain, body) ->
      binder_uses (free_in index) binder
      || free_in index domain
      || free_in (index + 1) body
  | App (fn, argument) -> free_in index fn || free_in index argument
  | Proj (record, _, _) -> free_in index record
  | Sort (Universe level | Proposition level | Strict level) ->
      free_in index level
  | Sort
      ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
      | Level_universe | Size_universe ) ->
      false

(* Under a binder, the same interval starts one index later. *)
let[@zero_alloc strict] rec free_in_range bound count (term @ local) =
  match term with
  | Var index -> index >= bound && index - bound < count
  | Def _ | Con _ | Meta _ | Lit _
  | Sort
      ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
      | Level_universe | Size_universe ) ->
      false
  | Lam (_, body) -> free_in_range (bound + 1) count body
  | Pi (binder, domain, body) ->
      (match binder.tactic with
      | Some tactic -> free_in_range bound count tactic
      | None -> false)
      || (match binder.transport_levels with
         | Open_levels (d, c) ->
             free_in_range bound count d || free_in_range bound count c
         | _ -> false)
      || free_in_range bound count domain
      || free_in_range (bound + 1) count body
  | App (fn, argument) ->
      free_in_range bound count fn || free_in_range bound count argument
  | Proj (record, _, _) -> free_in_range bound count record
  | Sort (Universe level | Proposition level | Strict level) ->
      free_in_range bound count level

let[@zero_alloc strict] free_in_prefix count (term @ local) =
  count > 0 && free_in_range 0 count term

(* Record the syntactic uses of a long Pi telescope once per application.
   A slot at level [i] is a variable at index [level - 1 - i]. Variables
   bound inside one domain cannot refer to later telescope slots. *)
type occurrence = Absent | Under_meta | Rigid_use | Unindexed

type telescope_uses = {
  mutable suffix : term;
  mutable position : int;
  occurrences : occurrence array;
}

let index_telescope body =
  let exception Limit in
  let rec length n = function
    | Pi (_, _, rest) -> if n >= 32768 then raise Limit else length (n + 1) rest
    | _ -> n
  in
  try
    let count = length 1 body in
    if count < 8 then None
    else
      let occurrences = Array.make count Absent in
      let left = ref 262144 in
      (* Return true exactly for a metavariable head with zero or more
       applications. A projection ends that spine. *)
      let rec visit bound level rigid t =
        if !left = 0 then raise Limit;
        decr left;
        match t with
        | Var index ->
            let i = level - 1 - index in
            if i >= 0 && i < bound then
              if rigid then occurrences.(i) <- Rigid_use
              else if occurrences.(i) = Absent then
                occurrences.(i) <- Under_meta;
            false
        | Meta _ -> true
        | App (fn, arg) ->
            let meta = visit bound level rigid fn in
            ignore (visit bound level (rigid && not meta) arg);
            meta
        | Pi (binder, domain, body) ->
            domain_uses bound level rigid binder domain;
            ignore (visit bound (level + 1) rigid body);
            false
        | Lam (_, body) ->
            ignore (visit bound (level + 1) rigid body);
            false
        | Proj (record, _, _)
        | Sort (Universe record | Proposition record | Strict record) ->
            ignore (visit bound level rigid record);
            false
        | Def _ | Con _ | Lit _ | Sort _ -> false
      and domain_uses bound level rigid binder domain =
        ignore
          (binder_uses
             (fun t ->
               ignore (visit bound level rigid t);
               false)
             binder);
        ignore (visit bound level rigid domain)
      in
      let rec scan level = function
        | Pi (binder, domain, body) ->
            domain_uses level level true binder domain;
            scan (level + 1) body
        | result -> ignore (visit level level true result)
      in
      scan 1 body;
      Some { suffix = body; position = 0; occurrences }
  with Limit -> None

let telescope_uses type_ arguments =
  match (arguments, type_) with
  | ( _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _,
      VPi (_, _, { body = Pi _ as body; _ }) ) ->
      index_telescope body
  | _ -> None

(* Hidden arguments can skip slots. Reduction can also expose an unrelated
   telescope. Trust only an identical suffix, and only advance the cursor. *)
let indexed_occurrence uses body =
  match uses with
  | None -> Unindexed
  | Some uses ->
      let rec seek () =
        if uses.suffix == body then uses.occurrences.(uses.position)
        else
          match uses.suffix with
          | Pi (_, _, next) ->
              uses.suffix <- next;
              uses.position <- uses.position + 1;
              seek ()
          | _ -> Unindexed
      in
      seek ()

let uses_argument uses body =
  match indexed_occurrence uses body with
  | Absent -> false
  | Under_meta | Rigid_use -> true
  | Unindexed -> free_in 0 body

(* In the codomain [B x], checking the operand can solve B to a constant
   family. Inspect only the current solution and its supplied applications.
   A projection or a missing lambda leaves the dependency unknown. *)
let codomain_needs_argument ?uses st (closure : closure) =
  (* Spend one unit per node. A negative result also covers syntax outside
     the binder-free fragment, which uses ordinary evaluation. *)
  let rec remaining budget = function
    | _ when budget <= 0 -> -1
    | Var 0 | Lam _ | Pi _ | Sort _ -> -1
    | Var _ | Def _ | Con _ | Lit _ | Meta _ -> budget - 1
    | Proj (record, _, _) -> remaining (budget - 1) record
    | App (fn, arg) -> remaining (remaining (budget - 1) fn) arg
  in
  let rec ignores_last binders body spine =
    match (body, spine) with
    | _, [] -> remaining 256 body >= 0
    | Lam (_, inner), EApp _ :: rest when binders > 0 ->
        ignores_last (binders - 1) inner rest
    | _ -> false
  in
  match closure.body with
  | App (Var i, Var 0) when i > 0 && i <= 32 && st.operand_capture = None -> (
      (* Conservative: an unrecognised cell counts as used. *)
      match (lookup closure.env (i - 1)).operand_raw with
      | VFlex (id, spine) -> (
          match st.metas.(id).solution with
          | Some (VLam (_, family)) -> not (ignores_last 32 family.body spine)
          | _ -> true)
      | VLam (_, family) -> not (ignores_last 0 family.body [])
      | _ -> true)
  | body -> uses_argument uses body

(* Whether the variable occurs outside the arguments of metavariables. An
   occurrence among those arguments may be gone once the metavariable is
   solved; one outside them stays. *)
let rec free_rigidly index = function
  | Var other -> index = other
  | Def _ | Con _ | Meta _ | Lit _ -> false
  | Lam (_, body) -> free_rigidly (index + 1) body
  | Pi (binder, domain, body) ->
      binder_uses (free_rigidly index) binder
      || free_rigidly index domain
      || free_rigidly (index + 1) body
  | App _ as application ->
      (not (applies_metavariable application)) && rigid_spine index application
  | Proj (record, _, _) -> free_rigidly index record
  | Sort (Universe level | Proposition level | Strict level) ->
      free_rigidly index level
  | Sort
      ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
      | Level_universe | Size_universe ) ->
      false

(* Once the head is rigid, every prefix has the same head. *)
and rigid_spine index = function
  | App (fn, arg) -> rigid_spine index fn || free_rigidly index arg
  | head -> free_rigidly index head

and applies_metavariable = function
  | Meta _ -> true
  | App (fn, _) -> applies_metavariable fn
  | _ -> false

(* Structural equality of terms up to the names of binders. *)
let rec equal_terms left right =
  match (left, right) with
  | Var left, Var right
  | Def left, Def right
  | Con left, Con right
  | Meta left, Meta right ->
      left = right
  | Lit left, Lit right -> equal_literals left right
  | Lam (left_binder, left), Lam (right_binder, right) ->
      left_binder.visibility = right_binder.visibility && equal_terms left right
  | Pi (left_binder, left_domain, left), Pi (right_binder, right_domain, right)
    ->
      left_binder.visibility = right_binder.visibility
      && left_binder.irrelevant = right_binder.irrelevant
      && left_binder.erased = right_binder.erased
      && equal_terms left_domain right_domain
      && equal_terms left right
  | App (left_fn, left), App (right_fn, right) ->
      equal_terms left_fn right_fn && equal_terms left right
  | Proj (left, left_field, _), Proj (right, right_field, _) ->
      left_field = right_field && equal_terms left right
  | Sort (Universe left), Sort (Universe right)
  | Sort (Proposition left), Sort (Proposition right)
  | Sort (Strict left), Sort (Strict right) ->
      equal_terms left right
  | Sort (Omega left), Sort (Omega right)
  | Sort (Strict_omega left), Sort (Strict_omega right)
  | Sort (Proposition_omega left), Sort (Proposition_omega right) ->
      left = right
  | Sort Interval_universe, Sort Interval_universe
  | Sort Level_universe, Sort Level_universe ->
      true
  | Sort Size_universe, Sort Size_universe -> true
  | _ -> false

let rec spine_view arguments = function
  | App (fn, argument) -> spine_view (argument :: arguments) fn
  | head -> (head, arguments)

let short_name name =
  match String.rindex_opt name '.' with
  | Some index when index + 1 < String.length name ->
      String.sub name (index + 1) (String.length name - index - 1)
  | _ -> name
