@@ portable

(** Core syntax, values, literals and definitions. *)

include Term_values.S

(** Call plans describe the arguments a compiled case tree may discard. *)

type demand =
  | Demand_body of { body : term; reads : int }
  | Demand_bind of demand
  | Demand_alias of { index : int; rest : demand }
  | Demand_split of { slot : int; branches : (int * demand) option iarray }
  | Demand_stop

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

val term_reads : int ref -> int -> term -> int
val demand_plan : tree -> call_plan
val compile_call : tree -> call_plan

(** Global declarations, metavariables and rewrites. *)

type projection_status =
  | No_projection
  | Pattern_projection  (** A field introduced by a local record pattern. *)
  | Projection_candidate
  | Projection_at of int

type global = {
  mutable call_plan : call_plan;
  mutable projection_status : projection_status;
  mutable absurd_lambda : bool;
  name : string;
  mutable declared_fixity : declared_fixity option;
  mutable type_ : term;
  mutable type_value : value;
  mutable definition : definition;
  mutable sealed : bool;
  mutable demand_sites : demand_sites;
  mutable canonical : canonical;
}

type meta_instance = {
  of_solution : value;
  arity : int;
  epoch : int;
  lossy : bool;
  forced : value;
}

type solution_syntax = Plain_solution | Literal_predecessor | Named_proof

type meta = {
  mutable solution : value option;
  mutable instance : meta_instance option;
  origin : int;
  mutable birth : int;
  mutable frozen : bool;
  mutable kept : bool;
  mutable irrelevant_goal : bool;
  mutable syntax : solution_syntax;
  mutable default_level_arity : int;
}

type rewrite_pattern =
  | Rewrite_variable of int
  | Rewrite_repeat of int * bool
  | Rewrite_opaque_repeat of int * int
  | Rewrite_application of int * rewrite_pattern list
  | Rewrite_function of int * rewrite_pattern list
  | Rewrite_projection of int * (int * int) list
  | Rewrite_literal of literal
  | Rewrite_closed_record of term
  | Rewrite_lambda of rewrite_pattern
  | Rewrite_local of int * rewrite_pattern list
  | Rewrite_abstraction of int * int list

type rewrite_rule = {
  proof : int;
  head : int;
  uninvertible : bool;
  patterns : rewrite_pattern list;
  arity : int;
  variables : int;
  rhs : term;
}

type rewriting = {
  heads : int iarray;
  rules : rewrite_rule list iarray;
  constructor_heads : bool;
}

val no_rewriting : rewriting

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

(** Captured operands, face names and evaluation caches. *)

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

type faces = {
  is_one : int;
  path : int;
  path_elim : int;
  union : int;
  transport : int;
  hcomp : int;
  endpoints : interval_names;
}

val no_faces : faces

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

type call_read = {
  callee : int;
  inputs : value list;
  output : value;
  call_depth : int;
  call_bound : int;
}

module Inference_ids : module type of Set.MakePortable (Int)

type call_inference = Unique | Marked of Inference_ids.t | Lossy

type constant_read = {
  constant_id : int;
  constant_tree : tree;
  constant_epoch : int;
  constant_completed : int;
  constant_inference : call_inference;
  constant_retains : bool;
  constant_value : value;
}

type capture_pair =
  | Stable_capture of value * value
  | Solved_capture of value * value * int * int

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

type evaluation_scope = {
  mutable completed_globals : int;
  mutable completed_metas : int;
  mutable settled_metas : int;
  mutable settled_open : int list;
  mutable reducing : bool;
  mutable call_reads : call_read or_null array;
  mutable retained : call_read or_null array;
  mutable retained_at : int;
  mutable line_calls : call_read or_null array;
  mutable constants : constant_read or_null array;
  mutable kept_constants : constant_read or_null array;
  mutable large_constants : constant_read list;
  mutable large_constructions : constant_read list;
  mutable opening_at : int;
  mutable bounds_at : int;
  mutable reading_line : bool;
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

val evaluation_cache : eval_mode -> evaluation_cache
val evaluation_scope : unit -> evaluation_scope
val fresh_evaluation_cache : evaluation_cache -> evaluation_cache
val infer_arguments : call_inference -> Inference_ids.elt -> bool

(** The embedded transport proof and the operations on its fibre. *)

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

(** A single checking session owns these mutable tables and resource limits. *)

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
  mutable retractions : int;
  mutable instanced : int list;
  mutable preserved_meta_scopes : int list;
  mutable signature_mark : int;
  mutable operand_capture : operand_capture option;
  mutable fuel : int;
  mutable max_steps : int;
      (** The steps each module's own check may take. [fuel] counts what remains
          of them for the module being checked. *)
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
  mutable retain_calls : bool;
  mutable faces : faces;
  mutable transp_proof : bool;
  mutable universe_kit : universe_kit option;
  mutable rewrite_rules : rewrite_rule array;
  mutable rewrite_rule_count : int;
  mutable rewriting : rewriting;
  mutable inversion_depth : int;
  (* Record semantic reads with Unify_trials.observed_arguments. *)
  mutable argument_depth : int;
  mutable max_inversion_depth : int;
  mutable demand_depth : int;
}

val level_type : int
val level_zero : int
val level_suc : int
val level_max : int
val erased : int
val rigid : int
val undefined : int -> int
val undefined_function : int -> int
val is_undefined : int -> bool
val unknown_level : int
val dummy_global : unit -> global @@ stateless
val dummy_meta : unit -> meta @@ stateless
val zero_level : value
val set_zero : value
val explicit : string -> binder @@ stateless
val map_binder_terms : (term -> term) @ local -> binder -> binder @@ stateless
val binder_uses : (term -> bool) @ local -> binder -> bool
val shared_variables : term iarray
val var : int -> term

val add_global :
  t -> name:string -> type_:term -> type_value:value -> definition -> int

val default_max_inversion_depth : int

val create :
  ?eval_mode:eval_mode ->
  ?max_steps:int ->
  ?max_depth:int ->
  ?max_globals:int ->
  ?max_metas:int ->
  unit ->
  t

val fork : t -> fuel:int -> t
val bind_naturals : t -> zero:int -> suc:int -> unit @@ stateless
val bind_boolean : t -> value:bool -> int -> unit @@ stateless
val add_rewrite_rule : t -> rewrite_rule -> int
val rewrite_rule : t -> int -> rewrite_rule
val activate_rewrite_rules : t -> int list -> unit
val extend_rewrite_rules : t -> previous:int list -> int list -> unit
val rewrite_rules_for : t -> int -> rewrite_rule list
val rewrite_uninvertible : t -> int -> bool

(** Look up a global by its dense identifier. Unknown identifiers raise
    [Internal]. *)

val global : t -> int -> global
val global_count : t -> int @@ stateless
val remaining_steps : t -> int @@ stateless
val projection_hits : t -> int @@ stateless
val depth : t -> int @@ stateless
val restore_depth : t -> int -> unit @@ stateless

(** Charge a step or raise [Resource_exhausted Steps] without underflow. *)

val tick : t -> unit
val charge : t -> int -> unit

val attempt : t -> steps:int -> (unit -> 'a) -> 'a option
(** Run within a limit of [steps]. [None] when the limit ended the run. The
    steps stay charged and the depth is restored. Any other exception passes. *)

val enter : t -> unit
val fresh_meta_born : ?default_level_arity:int -> t -> int -> int
val fresh_meta : t -> int

val retract : t -> (int * value option) list -> count:int -> unit
(** Restore the solutions recorded in a trail and discard the metavariables from
    [count] on. Either change makes every cached instance stale. *)

val release_instances : t -> unit
(** Drop every cached instance and retained call, releasing the values they
    retain. *)

val unsettle_meta : t -> int -> unit
(** Lower [settled_metas] to at most the given meta. Every write to a solution
    or frozen flag must call this first. *)

val drop_kept_constants : t -> int -> unit

val withhold_definitions : t -> unit
(** Record that a definition was withheld or replaced. Like a retraction, it
    makes every cached instance and retained call stale. *)

val meta_count : t -> int @@ stateless
val meta_origin : t -> int -> int
val meta_birth : t -> int -> int
val adopt_metas : t -> first:int -> int -> unit
val meta_solved : t -> int -> bool
val meta_frozen : t -> int -> bool
val mark_default_level : t -> int -> int -> unit
val freeze_meta : t -> int -> unit
val keep_meta : t -> int -> unit
val mark_irrelevant_goal : t -> int -> unit
val set_origin : t -> int -> unit @@ stateless
val origin : t -> int @@ stateless
val postponed : t -> postponed list @@ stateless
val solved_count : t -> int @@ stateless

val preserve_meta_scope :
  ('a : value_or_null). t -> int -> (unit -> 'a) @ local -> 'a

val lookup : ('a : value_or_null). 'a list -> int -> 'a [@@zero_alloc]
val spine_of : value list -> elim list
val constructor_info : t -> int -> constructor
val datatype_info : t -> int -> datatype
val irrelevant_field : datatype -> int -> bool
val eta_record : t -> int -> bool
val natural_of_wide : Wide.t -> literal
val widen : literal -> Wide.t
val natural_result : Wide.t option -> literal
val natural_zero : literal -> bool @@ stateless
val one : Wide.t
val natural_pred : literal -> literal
val natural_add : literal -> literal -> literal
val natural_sub : literal -> literal -> literal
val natural_mul : literal -> literal -> literal
val natural_div_mod : literal -> literal -> literal * literal
val checked_add : int -> int -> int
val checked_mul : int -> int -> int
val field_at : ('a : value_or_null). 'a list -> int -> 'a

(** Occurrences use de Bruijn indices. The range checks also accept local terms. *)

val expands_within : limit:int -> term -> bool
(** Whether a term has at most [limit] nodes, counting a shared part at every
    place where it occurs. *)

val free_in : int -> term -> bool
val free_in_range : int -> int -> term @ local -> bool [@@zero_alloc strict]
val free_in_prefix : int -> term @ local -> bool [@@zero_alloc strict]

(** Index a long telescope once and consume suffixes in binder order. *)

type occurrence = Absent | Under_meta | Rigid_use | Unindexed

type telescope_uses = {
  mutable suffix : term;
  mutable position : int;
  occurrences : occurrence array;
}

val index_telescope : term -> telescope_uses option

val telescope_uses :
  ('a : value_or_null). value -> 'a list -> telescope_uses option

val indexed_occurrence : telescope_uses option -> term -> occurrence
val uses_argument : telescope_uses option -> term -> bool
val codomain_needs_argument : ?uses:telescope_uses -> t -> closure -> bool
val free_rigidly : int -> term -> bool
val rigid_spine : int -> term -> bool
val applies_metavariable : term -> bool
val equal_terms : term -> term -> bool
val spine_view : term list -> term -> term * term list @@ stateless
val short_name : String.t -> String.t

type spine4 =
  | Applied4 of
      term @@ global
      * term @@ global
      * term @@ global
      * term @@ global
      * term @@ global
  | Short_spine

val spine4 : term -> spine4 @ local
[@@zero_alloc]
(** [spine4 t] peels the last four arguments of [t] in source order. Match
    [Applied4 (Def id, a, b, c, d)] for an exact global call. Each term can
    outlive the local view. *)
