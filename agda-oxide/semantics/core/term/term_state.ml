include Term_values.Values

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

(* What a checked call with closed arguments may skip. Elaboration records
   a function once its group has passed termination checking. A function
   whose result type has exactly one constructor, without fields, also
   records that constructor and the number of arguments before the result.
   Whether every definition it can reach is checked is confirmed or
   refuted at an epoch of [retractions]. *)
type canonical =
  | Unchecked
  | Terminating
  | Single_result of {
      arity : int;
      constructor : int;
      mutable confirmed : int;
      mutable refuted : int;
    }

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

(* [Projection_at n] stores the zero-based principal argument of a
   proper projection or one retained by applying a module. *)
type projection_status =
  | No_projection
  | Pattern_projection  (** A field introduced by a local record pattern. *)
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
  mutable canonical : canonical;
}

(* The weak head of a solution applied to the [arity] variables of its own
   context. It stays valid while [of_solution] is the solution and no
   retraction happened after [epoch]. Lossy and unique inference retain
   calls differently, so each reads only its own entries. *)
type meta_instance = {
  of_solution : value;
  arity : int;
  epoch : int;
  lossy : bool;
  forced : value;
}

(* A frozen metavariable stands for something that is settled otherwise and
   may no longer be solved: an equation that would need to solve it waits. *)
(* What the syntax of a solution tells besides its value. It can be the
   predecessor that inverting a natural literal determined, or the name that
   a tactic gave a proof that takes long to compute. *)
type solution_syntax = Plain_solution | Literal_predecessor | Named_proof

type meta = {
  mutable solution : value option;
  mutable instance : meta_instance option;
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
  mutable syntax : solution_syntax;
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
   A lambda matches a function through its application to a fresh local. Under
   lambdas, a local pattern matches one of those locals, and an abstraction
   binds a variable applied to distinct locals. Both name a local by its de
   Bruijn index. Decision 0567 records the first-order fragment. *)
type rewrite_pattern =
  | Rewrite_variable of int
  | Rewrite_repeat of int * bool
  | Rewrite_opaque_repeat of int * int
  | Rewrite_application of int * rewrite_pattern list
  | Rewrite_function of int * rewrite_pattern list
  | Rewrite_projection of int * int * int
  | Rewrite_literal of literal
  | Rewrite_closed_record of term
  | Rewrite_lambda of rewrite_pattern
  | Rewrite_local of int * rewrite_pattern list
  | Rewrite_abstraction of int * int list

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

(* The type of the first field in a pair filler can recur at the
   same interval level with a new extent, base and argument. Keep
   only the parts of its function transport that are fixed there. *)
type function_line = {
  source_line : value;
  coordinate : int;
  transport_id : int;
  kan : kan_names;
  domain_line : operand;
  domain_level : operand;
  result_level : value;
  filler_body : term;
  result_line : value;
}

module Inference_ids = Set.MakePortable (Int)

type call_inference = Unique | Marked of Inference_ids.t | Lossy

(* The value of a definition without arguments. *)
type constant_read = {
  constant_id : int;
  constant_tree : tree;
  constant_epoch : int;
  constant_completed : int;
  constant_inference : call_inference;
  constant_retains : bool;
  constant_value : value;
}

(* Stable pairs need no solutions. For a pair that read a solution,
   both the assignment count and the rollback epoch must still match. *)
type capture_pair =
  | Stable_capture of value * value
  | Solved_capture of value * value * int * int

(* An ordered comparison with no pending or solution effects. *)
type transport_read = {
  base_left : value;
  base_right : value;
  base_level : int;
  base_origin : int;
  base_inversion : int;
  base_solved : int;
  base_epoch : int;
  base_metas : int;
  base_pending : postponed list;
  base_bound : int;
  base_window : int;
  mutable base_budget : int;
}

type delayed_trial = {
  trial_input : transport_read;
  trial_callee : int;
  trial_position : int;
  trial_depth : int;
  trial_arguments : int;
}

(* Active during a single conversion or operand evaluation. A transport
   outside either scope can borrow the subtree bounds alone. *)
type evaluation_scope = {
  (* Only globals below this boundary may appear in a folded solution
     for a meta born at or after the corresponding meta boundary. *)
  mutable completed_globals : int;
  mutable completed_metas : int;
  (* Every meta below [settled_metas] is either solved and unfrozen, or
     frozen without a solution. The latter are listed in [settled_open],
     newest first. A write to a meta below the boundary lowers it. *)
  mutable settled_metas : int;
  mutable settled_open : int list;
  mutable reducing : bool;
  mutable call_reads : call_read or_null array;
  (* Expensive lossy calls shared by the reductions of one declaration.
     They stay valid while [retained_at] equals the retraction count:
     assignments only add solutions and definitions, and consumers force
     what they read. Decision 2331. *)
  mutable retained : call_read or_null array;
  mutable retained_at : int;
  (* Calls made while a transport line is read back, valid at the same
     count. Their results keep no call names. *)
  mutable line_calls : call_read or_null array;
  (* Values of definitions without arguments, one per bucket, shared by the
     reads of one declaration while their [constant_epoch] equals the
     retraction count. *)
  mutable constants : constant_read or_null array;
  (* Those with large values, across declarations. Types of finished
     definitions hold these values too, so both stay one object. Dropped when
     a definition that they can mention is sealed or unsealed. *)
  mutable kept_constants : constant_read or_null array;
  (* The newest of them, whose names can stand for their values. *)
  mutable large_constants : constant_read list;
  (* The same for values that are constructor applications. *)
  mutable large_constructions : constant_read list;
  mutable opening_at : int;
  mutable bounds_at : int;
  mutable reading_line : bool;
  (* A stuck call is reading a definition's type for a path endpoint.
     Calls stuck while that type evaluates do not read their own. *)
  mutable reading_endpoint : bool;
  mutable undeferred : int;
  generation : int;
  mutable argument_reads : int;
  mutable capture_after : int;
  mutable flexible_scrutinee : value or_null;
  mutable captures : capture_pair list array;
  mutable body_pairs : term array;
  lines : (value * int * value) option array;
  mutable line_count : int;
  mutable function_lines : (int * int * function_line or_null array) or_null;
  mutable bounds : (value array * int array) option;
  (* At most one full table for the current post-solve state. *)
  mutable solved_bounds : (int * int * (value array * int array)) or_null;
  mutable nonvariant : (int * tree * int) option array;
  field_groups : (int * tree * int * int) option array;
  mutable family_parameters : (int * datatype * int) option array;
  mutable depth_bound : int;
  mutable transport_reads : transport_read list or_null;
  mutable call_checks : transport_read list or_null;
  mutable delayed_trials : delayed_trial list;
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

(* Each store and each fork of one gets its own scope and generation. A
   reduct kept for a pending call is reused only by the generation that
   computed it. *)
let generations = Atomic.make 0

let evaluation_scope () =
  {
    completed_globals = 0;
    completed_metas = 0;
    settled_metas = 0;
    settled_open = [];
    reducing = false;
    call_reads = [||];
    retained = [||];
    retained_at = -1;
    line_calls = [||];
    constants = [||];
    large_constants = [];
    large_constructions = [];
    kept_constants = [||];
    opening_at = -1;
    bounds_at = -1;
    reading_line = false;
    reading_endpoint = false;
    undeferred = -1;
    generation = Atomic.fetch_and_add generations 1 + 1;
    argument_reads = 0;
    capture_after = -1;
    flexible_scrutinee = Null;
    captures = [||];
    body_pairs = [||];
    lines = Array.make 4 None;
    line_count = 0;
    function_lines = Null;
    bounds = None;
    solved_bounds = Null;
    nonvariant = [||];
    field_groups = Array.make 8 None;
    family_parameters = [||];
    depth_bound = 255;
    transport_reads = Null;
    call_checks = Null;
    delayed_trials = [];
  }

let fresh_evaluation_cache = function
  | Uncached -> Uncached
  | Families cache -> evaluation_cache cache.mode
  | Projections _ -> evaluation_cache Projection

let infer_arguments mode id =
  match mode with
  | Unique -> false
  | Marked ids -> Inference_ids.mem id ids
  | Lossy -> true

type glue_extension = {
  unglue : int;
  sub_out : int;
  equiv_proof : int;
  sigma : int;
  pair : int;
}

type universe_kit = {
  witness : int;
  unglue_u : int;
  sub_in : int;
  fibre_point : int;
  fibre_path : int;
  extension : glue_extension option;
}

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
  (* Counts the rollbacks that undid a solution or discarded a
     metavariable. A cached instance from an earlier count is stale. *)
  mutable retractions : int;
  (* The metavariables that may hold an instance, for release. *)
  mutable instanced : int list;
  mutable preserved_meta_scopes : int list;
  mutable signature_mark : int;
  mutable operand_capture : operand_capture option;
  mutable fuel : int;
  mutable max_steps : int;
  mutable depth : int;
  max_depth : int;
  mutable origin : int;
  mutable nat_zero : int;
  mutable nat_suc : int;
  mutable size_suc : int;
  mutable size_inf : int;
  mutable bool_true : int;
  mutable bool_false : int;
  mutable level_universe : bool;
  mutable omega_in_omega : bool;
  mutable call_inference : call_inference;
  (* Whether evaluation retains definition calls when no argument is
     inferred from them. Conversion can then compare two calls by their
     arguments before unfolding them. *)
  mutable retain_calls : bool;
  mutable faces : faces;
  mutable transp_proof : bool;
  mutable universe_kit : universe_kit option;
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
  (* Use Unify_trials.observed_arguments for decisions and postponed
     equations. Direct access is for stack bookkeeping only. *)
  mutable argument_depth : int;
  mutable max_inversion_depth : int;
  (* How many function leaves with demand sites enclose the current
     evaluation. Only then does an application look for a [Demand_call]
     head before evaluating an operand. *)
  mutable demand_depth : int;
}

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
    canonical = Unchecked;
  }

let dummy_meta () =
  {
    solution = None;
    instance = None;
    origin = 0;
    birth = 0;
    frozen = false;
    kept = false;
    irrelevant_goal = false;
    syntax = Plain_solution;
    default_level_arity = -1;
  }

let release_instances st =
  List.iter
    (fun meta -> if meta < st.meta_count then st.metas.(meta).instance <- None)
    st.instanced;
  st.instanced <- [];
  st.scope.retained <- [||];
  st.scope.line_calls <- [||];
  st.scope.retained_at <- -1;
  if Array.length st.scope.constants > 0 then st.scope.constants <- [||]

(* Withholding a definition can make a cached reduction unfold what the
   current scope may no longer see. *)
let withhold_definitions st = st.retractions <- st.retractions + 1

(* Call when definition [id] is sealed or unsealed. A value saved when only
   older definitions were complete cannot have unfolded [id]. *)
let drop_kept_constants st id =
  let scope = st.scope in
  let stays read = read.constant_completed <= id in
  Array.iteri
    (fun i entry ->
      match entry with
      | This read when not (stays read) -> scope.kept_constants.(i) <- Null
      | _ -> ())
    scope.kept_constants;
  scope.large_constants <- List.filter stays scope.large_constants;
  scope.large_constructions <- List.filter stays scope.large_constructions

let rec drop_settled_open boundary = function
  | id :: rest when id >= boundary -> drop_settled_open boundary rest
  | rest -> rest

(* Call before changing the solution or frozen flag of [id]. *)
let[@inline] unsettle_meta st id =
  let scope = st.scope in
  if id < scope.settled_metas then (
    scope.settled_metas <- id;
    scope.settled_open <- drop_settled_open id scope.settled_open)

let freeze_meta st id =
  unsettle_meta st id;
  st.metas.(id).frozen <- true

let retract st trail ~count =
  unsettle_meta st count;
  List.iter
    (fun (meta, previous) ->
      unsettle_meta st meta;
      let cell = st.metas.(meta) in
      cell.solution <- previous;
      if Option.is_none previous then cell.syntax <- Plain_solution)
    trail;
  if trail <> [] || st.meta_count > count then (
    st.retractions <- st.retractions + 1;
    if st.meta_count > count then
      Array.fill st.metas count (st.meta_count - count) (dummy_meta ()));
  st.meta_count <- count

let bind_naturals st ~zero ~suc =
  st.nat_zero <- zero;
  st.nat_suc <- suc

let bind_boolean st ~value id =
  if value then st.bool_true <- id else st.bool_false <- id

(* Small de Bruijn indices are shared: quotation and metavariable terms build
   them constantly, and terms are immutable. *)
let shared_variables = Iarray.init 64 (fun index -> Var index)

let var index =
  if index >= 0 && index < 64 then Iarray.get shared_variables index
  else Var index
