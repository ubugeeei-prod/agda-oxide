@@ portable

(** Check tactics, macros and unquoted declarations in the caller's session. *)

exception Failed of string
exception Commit_after_definition

val run_tactic :
  result:(Term.closure * Term.value) option ->
  Session.state ->
  Session.ctx ->
  int ->
  Term.value ->
  Term.term ->
  Term.value ->
  unit

val unquote :
  Session.state ->
  Session.ctx ->
  int ->
  Parse.expr Mixfix.tree ->
  Term.value ->
  Term.term

val macro :
  Session.state ->
  Session.ctx ->
  int ->
  Session.entity ->
  Parse.expr Mixfix.tree list ->
  Term.value option ->
  Term.term * Term.value

val declarations :
  ?before_final_clauses:(Session.ctx -> unit) ->
  Session.state ->
  Session.ctx ->
  int ->
  Parse.unquote ->
  int list ->
  Parse.expr ->
  unit

(** Interpreter state and operations. *)

val commit_error : string

type generation = {
  reserved : (int, int option) Hashtbl.t;
  definable : (int, unit) Hashtbl.t;
  mutable told : int list;
  mutable dirty : bool;
  mutable scoped : (int * int) list;
  mutable next_key : int;
  tactic : bool;
  mutable data : (int * int list) option;
}

type clause_scope = {
  slots : int option array;
  base : int;
  outer : Session.ctx;
}

type quotation_origin =
  | Instance_body of Session.ctx
  | Product_component of Session.ctx
  | Other_context
  | Original_context
  | Inferred_hole
  | Restricted_application of int * Term.term

type exclusions =
  | No_exclusions
  | One_exclusion of int
  | Several_exclusions
  | Functions of int list

type hole = Term.term * Term.value * Session.ctx * Term.term option
(** Checked term, type, scope and original local type syntax. *)

type local_hole =
  | Domain of int
  | Index of int * int * Session.obligation
  | Pattern of Session.obligation * Session.obligation
  | Telescope of Term.value * Term.term * int * Session.obligation list
      (** [Pattern] records both fresh branch goals of a checked constructor
          split. [Telescope] tracks the withheld result, field signature, meta
          limit and obligations of a normalised constructor inquiry. These
          entries can only discharge their original goals on rollback of the
          same trial. *)

type run = {
  excluded : exclusions;
  strict : bool;
  speculating : bool;
  e : Session.state;
  token : int;
  kit : Quotation.kit;
  holes : hole Session.Generated.t ref;
  queried : (int * int option) ref;
  local_domains : local_hole Session.Generated.t ref;
  unit : int;
  operations : (int * string) list;
  pattern_lambda : int Lazy.t;
  withheld : bool ref;
  stand_ins :
    (int, Term.term * Term.term Lazy.t * int * quotation_origin) Hashtbl.t;
  normalising : bool ref;
  origin : Session.ctx;
  inserted : int list;
  generation : generation Lazy.t;
  owns_trials : bool;
  catching : int ref;
  handled : bool;
  clause : clause_scope option;
}

val withhold :
  ?inferred_hole:bool ->
  run ->
  Session.ctx ->
  Term.value ->
  Term.value Lazy.t ->
  Term.value

val withheld_value : run -> Term.value
val need : Session.state -> int -> string -> int
val view : run -> Term.value -> Term.value

val non_canonical :
  ('a : value_or_null). run -> ?value:Term.value -> string -> 'a

val reverse_arguments :
  run -> Term.value list -> Term.elim list -> Term.value list

val arguments : run -> Term.elim list -> Term.value list
val items : run -> Term.value -> Term.value list
val natural : run -> Term.value -> int
val declared_or_reserved : run -> Term.value -> int
val name : run -> Term.value -> int
val visibility : run -> Term.value -> Term.visibility
val argument_info : run -> Term.value -> Term.visibility
val variable : run -> Session.ctx -> int -> int option
val short_name : string -> string
val placeholder : int -> Parse.expr @@ stateless
val projection : run -> int -> Term.value -> int option

val define_projected :
  run ->
  Session.ctx ->
  Session.Ids.key ->
  String.t ->
  ((Parse.expr Mixfix.tree list * (int * Parse.expr Mixfix.tree list) list)
  * Parse.expr option)
  list ->
  unit

val unreflect :
  ?infer:bool -> run -> Session.ctx -> Term.value -> Term.value -> Term.term

val pattern_lambda :
  run ->
  Session.ctx ->
  Term.value list ->
  Term.value list ->
  Term.value ->
  Term.term

val text_of : run -> Term.value -> String.t
val type_of : run -> Session.ctx -> Term.value -> Term.term * Term.vsort
val argument : run -> Term.value -> Operators.argument
val stand_in : run -> Term.value -> Parse.expr

val apply :
  infer:bool ->
  run ->
  Session.ctx ->
  Term.term ->
  Term.value ->
  Term.value ->
  Term.value ->
  Term.term

val telescope_names : run -> Term.value -> String.t array

val clause_node :
  run ->
  generation ->
  Term.value ->
  (Parse.expr Mixfix.tree list * (int * Parse.expr Mixfix.tree list) list)
  * Session.node

val new_generation : tactic:bool -> generation
val generating : run -> string -> generation
val reserve : Session.state -> string -> int
val spelling_of : run -> int -> string

val declare_definition :
  run -> postulate:bool -> Term.value -> Term.value -> unit

type continuation =
  | Done
  | Then of Term.value * continuation
  | Final_local of (Session.ctx -> unit)

val define_function :
  run -> Term.value -> Term.value list -> continuation -> unit

val message_part : run -> Context.t -> Term.value -> String.t
val message : run -> Context.t -> Term.value -> string

val debug_print :
  run -> Context.t -> Term.value -> Term.value -> Term.value -> unit

val recoverable : Session.diagnostic -> bool

type returned =
  | Evaluated of Term.value
  | With_operand of Term.value * Term.closure

val returned_value : returned -> Term.value @@ stateless
val reflect_hole : run -> Context.t -> Term.term -> Term.value -> Term.value
val wake_branch : Session.state -> unit
val reduced_path : run -> Session.ctx -> Term.value -> Term.value option
val sigma_pair : run -> int
val exclusions : run -> Term.value -> exclusions
val run : run -> Session.ctx -> Term.value -> continuation -> returned
val unconstrained : run -> Session.ctx -> Term.value -> returned
val can_reflect : run -> Term.value -> bool

val quote_value :
  run ->
  Session.ctx ->
  normalising:bool ->
  Term.value ->
  Term.value Lazy.t ->
  Term.value

val inferred : run -> Session.ctx -> Term.value -> Term.term * Term.value
val sort_of : run -> Session.ctx -> Term.value -> Term.value
val reflected_sort : run -> Session.ctx -> Term.term -> Term.value

val context_entry :
  run -> Session.ctx -> Term.value -> Term.value -> Term.binder * Term.value

val boolean : run -> Term.value -> bool
val bool_value : run -> bool -> Term.value
val definition : run -> Session.ctx -> Session.Ids.key -> Term.value
val mentions_stand_in : run -> Term.value -> bool
val mentions_level : Session.state -> Term.value -> int -> bool
val proceed : run -> Session.ctx -> Term.value -> continuation -> returned
val proceed_result : run -> Session.ctx -> returned -> continuation -> returned
val context : run -> Session.ctx -> Term.term
val unify : run -> Session.ctx -> Term.value -> Term.value -> unit
val remember : run -> Session.ctx -> Term.term -> Term.term -> unit

val settle_new :
  run -> Session.obligation list -> Session.constructor_obligation list -> unit

val catch : run -> Session.ctx -> Term.value -> Term.value -> returned
val start : Session.state -> Session.ctx -> int -> run

val capture_operands :
  ('a : value_or_null). Session.state -> (unit -> 'a) @ local -> 'a

val check_generated : run -> generation -> unit

val run_on_hole :
  run ->
  Session.ctx ->
  (Term.value -> Term.value) @ local ->
  Term.term ->
  Term.value ->
  unit

val tc_unit : Session.state -> int -> Term.term
