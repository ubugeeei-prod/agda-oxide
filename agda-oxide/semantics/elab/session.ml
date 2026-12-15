module Names = Scope.Names
module Ids = Interface.Ids

(* Spellings declared in the current block, searched on every declaration. *)
module Spellings = Set.MakePortable (String)

type ctx = Context.t

(* A coinductive path can occur in a local definition. Its field
   observations must wait for termination of the enclosing group. *)
module Record_boundary = struct
  type t = {
    outer : ctx;
    later : int;
    family : Core.value;
    body : Core.term;
    left : Core.value;
    right : Core.value;
    record : int;
    info : Core.datatype;
    auxiliaries : int array;
    (* Field helpers whose two endpoints were checked in their with-branches. *)
    by_clause : int list;
  }
end

type universe =
  | Set_name
  | Prop_name
  | Omega_name
  | Level_universe_name
  (* [IUniv], bound by the CUBEINTERVALUNIV builtin. *)
  | Interval_universe_name
  (* [SSet] and [SSetω], which agx refuses. *)
  | Strict_name
  | Strict_omega_name
  | Prop_omega_name

type pattern =
  | P_var of string * int
  | P_wild
  | P_con of int list * arg_pattern list * int
  | P_forced of int list * arg_pattern list * int
  | P_literal of Core.literal * int
  | P_dot of Parse.expr
  | P_absurd of int
  | P_as of string * int * pattern

and arg_pattern = {
  visibility : Core.visibility;
  argument : string option;
  pattern : pattern;
  origin : int;
}

(* A global takes its first [prefix] arguments from the context it is used
   in. The next [parameters] belong to the lexical modules that own the
   name at this point. A re-export from an unapplied module can take further
   arguments belonging to that module, after the lexical ones. *)
type entity =
  | Global of { id : int; prefix : int; parameters : int; reexported : bool }
  | Constructors of scoped_constructor list
  | Generalizable of int
  | Sort_name of universe
  | Notation of notation
  | Synonym of synonym list
  | Ambiguous of entity list
  | Erased_alias of entity
      (** A copied name available in compile-time positions. The target retains
          its identity when inspecting types and patterns. *)

(* A notation from a [syntax] declaration. It is in scope under an operator
   name made of its parts, and stands for [target] applied to arguments taken
   from its holes: for each argument, the holes that name variables bound in
   it, and the hole that holds it. Holes are numbered in the order of the
   notation. *)
(* A constructor, and for one that an application of its module copies,
   the copy of its datatype there: the parameters that application fixes. *)
and scoped_constructor = { constructor : int; fixed : entity option }

(* Each argument of a notation: its visibility, its name, the holes of its
   binders and the hole of its body. A binder written [_] has the index
   [anonymous_binder]. *)
and notation = {
  target_name : string;
  target : entity;
  plan : (Parse.visibility * string option * int list * int) list;
}

(* A pattern synonym: the pattern it stands for, resolved where it was
   declared, with a variable for each parameter. A hidden parameter may be
   left out where the synonym is used. *)
and synonym = {
  synonym_warning_id : int;
  synonym_name : string;
  parameters : (string * Core.visibility) list;
  stands_for : pattern;
}

(* The plan index of a notation binder written [_]. *)
let anonymous_binder = -1
let constructor_ids uses = List.map (fun use -> use.constructor) uses

let plain_constructors ids =
  Constructors (List.map (fun constructor -> { constructor; fixed = None }) ids)

let global_entity id prefix parameters =
  Global { id; prefix; parameters; reexported = false }

let alias_target = function Erased_alias entity -> entity | entity -> entity

let erase_alias = function
  | Erased_alias _ as entity -> entity
  | entity -> Erased_alias entity

type diagnostic = {
  path : string;
  source : Source.t;
  start : int;
  length : int;
  line : int;
  column : int;
  message : string;
}

exception Error of diagnostic

(* A module of Agda's own library bound a builtin that a module the session
   checked earlier, but that it does not import, had bound. Agda loads its
   library precompiled and reports the binding where the module is imported. *)
exception Duplicate_builtin of string

type generalizable = {
  variable : string;
  variable_tokens : Lex.t;
  variable_path : string;
  variable_scope : entity Scope.t;
  variable_level : int;
  variable_names : string list;
  variable_telescope : Core.term Lazy.t list;
  variable_type : Parse.expr;
  variable_binder : Core.binder;
}

(* Who can see through an abstract or opaque definition. *)
type seal_owner =
  (* Abstract in this module of this file: visible to the abstract
     definitions of the module and of its submodules in the same file. As
     Agda compares modules by their names' identities, a separate file
     named as a child module is no submodule. *)
  | Abstract_in of { file : string; module_ : string }
  (* Opaque in this block: visible to the blocks that unfold it. *)
  | Opaque_in of int
  (* A checked case tree available to code generation only. *)
  | Non_terminating

(* A sealed definition, and what it withholds while it is sealed: the case
   tree of a function, or the eta-equality of a record. *)
type seal = { owner : seal_owner; withheld : Core.tree option; eta : bool }

(* What the definitions declared here are sealed as. *)
type sealing = Transparent | Sealing_abstract | Sealing_opaque of int

(* Which sealed definitions the current check may unfold: the abstract ones
   of this module and its parents, those of the blocks that an opaque block
   unfolds ([-1] for none), or, for termination checking, every one. *)
type unfolding = { abstract : bool; block : int; everything : bool }

(* How a type former's argument relates the types it builds (Agda's
   polarities): a larger argument gives a larger type, a smaller one, only
   an equal one, or the argument is unused. *)
type polarity = Covariant | Contravariant | Invariant | Nonvariant

(* How an argument of a definition occurs in it, as the positivity checker
   computes it (Agda's [Occurrence]): in arbitrary positions, only
   negatively, positively but not strictly, strictly positively, strictly
   positively under a datatype constructor or [∞], or not at all. *)
type occurrence =
  | Mixed
  | Just_neg
  | Just_pos
  | Strict_pos
  | Guard_pos
  | Unused

(* A comparison [left ≤ right] of sizes that waits for metavariables, in the
   context it was made in. *)
type size_constraint = {
  size_ctx : ctx;
  size_left : Core.value;
  size_right : Core.value;
  size_token : int;
}

type size_domain_check = {
  domain_ctx : ctx;
  domain_type : Core.value;
  domain_token : int;
}

type module_state = Checking | Checked of entity Scope.t Interface.t
type goal = { goal_core : Core.t; goal_ctx : ctx; goal_type : Core.value }
type import_error = Import_limit of string | Import_read of string

(* [Field_overlap] marks the projection of an [overlap] instance field. *)
type overlap =
  | Overlappable
  | Overlapping
  | Overlaps
  | Incoherent
  | Field_overlap

(* The library file that owns a module, as the caller found it. Its [flags]
   apply before the module's own pragmas. A library file that could not be
   read or parsed, or that may not own the module, is an error with Agda's
   message, reported where the module is checked. *)
type library =
  | No_library
  | Library of { file : string; flags : string list }
  | Library_error of string

type import =
  | Missing
  | Loaded of string * Source.t * library
  | Conflicting_sources of string * string
  | Refused of import_error

type loader = string -> import
type let_value = Inline_let | Pattern_let

type session = {
  core : Core.t;
  default_options : Options.t;
  primitives : entity Scope.t;
  set_id : int;
  modules : (string, module_state) Hashtbl.t;
  (* The builtins and instances of every module loaded so far, and those that
     the imports of the module being checked bring. *)
  loaded : entity Scope.t Interface.view;
  mutable view : entity Scope.t Interface.view;
  mutable interfaces : int;
  mutable generalizables : generalizable array;
  mutable generalizable_count : int;
  mutable definitions : int;
  (* Root debugPrint messages in reverse order and their storage charge.
     Imported interfaces and their snapshots never publish this output. *)
  mutable debug_trace : string list * int;
  (* Negative usage-warning identities keep synonyms distinct from globals. *)
  mutable next_synonym_warning_id : int;
  (* Modules entered so far, numbered so that two of one name differ. *)
  mutable section_count : int;
  mutable next_copied_name : int;
  literal_names : Spellings.t Ids.t;
  irrelevant : unit Ids.t;
  (* Erasing depth at the introduction of each irrelevant lambda pattern
     variable represented by a local definition. *)
  irrelevant_lambda : int Ids.t;
  (* The functions of [macro] blocks: an application of one runs it on its
     arguments, quoted, and a hole. *)
  macros : unit Ids.t;
  (* Erased definitions, constructors, and projections ([@0]): usable only
     where nothing runs. *)
  erased : unit Ids.t;
  (* For the projection of a record field, the record and the field's index. *)
  fields : (int * int) Ids.t;
  (* For a definition in a parameterized module, how many leading arguments
     are the parameters of its module, which a reference from inside the
     module supplies from the context. *)
  module_parameters : int Ids.t;
  (* Type names made by applying a module, and the record each applies. *)
  applied_records : int Ids.t;
  (* By the id of a definition that applying a module made, the definition
     it copies, and -1 for other ids. Every application makes copies, so the
     table is dense and grows with the ids. *)
  mutable applied_copies : int array;
  (* The definitions that name a field: a projection, or what applying a
     module made of one. Such names may be shared. *)
  field_names : unit Ids.t;
  (* What applying a module made of a projection before its record value
     was given. It still projects, as the original projection does: the
     original, and how many arguments the copy takes before the record
     value. *)
  field_origins : (int * int) Ids.t;
  (* Copies made by applying a module under --no-projection-like. Agda's
     [makeProjection] never makes them projection-like, so their parameters
     are not read off the type of a principal argument. *)
  not_projection_like : unit Ids.t;
  (* What applying a module made of a field from a given record value where
     the context holds the value of a record, and how many arguments it takes
     before that value. Agda treats it as projection-like: it projects from
     that record. *)
  field_scoped : (int * int) Ids.t;
  (* Copies of a projection that were given a variable for the record
     value: they no longer take it. *)
  bound_copies : unit Ids.t;
  (* Copies that still project take the context hidden. The module they
     were copied into takes its parameters as the context binds them: by
     such a copy, its type closed that way. *)
  section_types : Core.term Ids.t;
  (* By datatype or record type, the modules open where it was declared, as
     [sections] holds them. *)
  datatype_sections : (int * int) list Ids.t;
  (* By the name of a module, the modules open where it ended, its own
     first. An application of the module reads off them which parameters of
     a datatype declared around it the application gives. *)
  module_sections : (string, (int * int) list) Hashtbl.t;
  (* Functions marked INLINE. Termination looks through their definitions,
     and positivity exposes applications that they forward directly. *)
  inline : unit Ids.t;
  (* The private functions that stand for let variables. Only simple
     definitions stay readable while their group is checked. *)
  let_values : let_value Ids.t;
  (* How instances marked by OVERLAPPABLE, OVERLAPPING, OVERLAPS, or
     INCOHERENT take part in resolving overlap. *)
  overlap : overlap Ids.t;
  (* Records declared [no-eta-equality] without [pattern]: no clause can
     match on their constructor. *)
  unmatchable : unit Ids.t;
  (* Datatypes with interval boundaries. Ordinary case splitting cannot
     discharge the extra face equations of their path constructors. *)
  higher_inductive : unit Ids.t;
  (* Coinductive records, and [∞] once SHARP is bound: they have no eta
     unless an ETA pragma asks, no clause matches on them, and their
     recursive projections guard corecursive calls. *)
  coinductive : unit Ids.t;
  (* Fields whose types mention a definition in the record's cyclic
     component of the completed positivity graph. *)
  guarding_projections : unit Ids.t;
  (* Coinductive records declared [no-eta-equality]: an ETA pragma leaves
     them without eta. *)
  eta_refused : unit Ids.t;
  (* Records declared [inductive], or recursive. One in Prop is split only
     into Prop, as a datatype is: recursion on it would decide proofs. *)
  inductive_records : unit Ids.t;
  (* Under --sized-types, the polarities of the arguments of datatypes and
     records, computed when a comparison first needs them. *)
  polarities : polarity array Ids.t;
  (* How each argument of a datatype, record, or function occurs in its
     definition (Agda's [defArgOccurrences]). A mutual group stores those of
     its members when it is checked; other functions get theirs when an
     occurrence first passes through them. *)
  occurrences : occurrence array Ids.t;
  (* Level metavariables of the sorts of types left to be inferred, such as
     the type of an unannotated binder: upstream's sort metavariables, which
     a universe check does not solve. Such a type may turn out to be a
     size type, whose sort SizeUniv is no [Set ℓ]; the level is then that of
     a function from sizes, zero ([funSort SizeUniv b = b]). *)
  open_sorts : unit Ids.t;
  (* For a metavariable that stands for a generalizable variable: over how
     many variables it was made, and its type. Such a metavariable is never
     solved once it has become an argument, so its type cannot be read off
     a solution. *)
  kept_types : (int * Core.value) Ids.t;
  (* For a datatype, how many of its first parameters were not written but
     come from generalizable variables in the types of those that were. *)
  generalized : int Ids.t;
  (* Abstract and opaque definitions. *)
  seals : seal Ids.t;
  (* For each opaque block, the blocks whose definitions it unfolds: itself,
     those that its parent unfolds, and those that its unfolding clauses
     name, transitively. *)
  unfoldings : int list Ids.t;
  (* For an instance metavariable that search solved, over how many
     variables it was made and the term the search found. Its solution is a
     value, in which the instance is already unfolded; the termination
     checker reads the term, as Agda's clause holds it. *)
  instance_terms : (int * Core.term) Ids.t;
  (* The names of metavariables that stand for generalizable variables, as
     Agda shows them: [m], or [xs.n.1] for one their types leave open. *)
  meta_names : string Ids.t;
  (* Projections of fields declared [field instance p : P]. Agda declares
     the projection an instance; it takes the record explicitly, so it is a
     candidate only where applying the record module gives its value. *)
  instance_projections : unit Ids.t;
  (* The instances registered for a class, each with the number of
     variables the module that declares it takes from the context: Agda's
     [freeVarsToApply] applies it to them within the module. *)
  instance_prefixes : int Ids.t;
  (* For a definition by copatterns of an eta record, the record and the
     functions that define its fields, as the copattern tree of a lazy
     record holds them. *)
  copattern_fields : (int * int array) Ids.t;
  (* The sealed definitions that the current check sees through. *)
  mutable shown : int list;
  (* The metavariables that stand for the generalizable variables of the
     signature just generalized, with how many variables each was made over
     and its type. Until they are bound, their instance fields are
     candidates, as those of the bound variables are in Agda. *)
  mutable bound_generalized : (int * int * Core.value * Core.binder) list;
}

type catchall = Unmarked | Marked of int | Needed of int

type node = {
  token : int;
  mutable catchall : catchall;
  patterns : arg_pattern list;
  with_patterns : pattern list;
  rewrites : Parse.expr list;
  using_ : (Parse.expr * Parse.expr) list;
  withs : Parse.with_expr list;
  body : Parse.expr option;
  where_ : Parse.where_block option;
  mutable children : node list;
  mutable used : bool;
}

type binding = { name : string; slot : int; token : int }

type rhs = {
  node : node;
  rewrites : Parse.expr list;
  inline_names : (string * int) list;
}

type trailing_arguments =
  | As_written
  (* A let binding abbreviates a lambda, so its clause binds only the
     hidden arguments before its last pattern. *)
  | Let_binding
  | Forward of { first_slot : int; expected : Core.value }

type row = {
  rhs : rhs;
  active : (pattern * int) list;
  bindings : binding list;
  dots : (Parse.expr * int) list;
  rest : arg_pattern list;
  trailing : trailing_arguments;
  (* The case tree split a position where the clause has no constructor,
     literal, or dot pattern: Agda's clause is not exact there. *)
  inexact : bool;
  (* This source row explicitly matched a quantity-zero constructor. *)
  erased_pattern : bool;
}

type exposed = {
  exposed_slot : int;
  exposed_visibility : Core.visibility;
  exposed_name : string;
}

type path_boundary = {
  interval_slot : int;
  (* After with-abstraction the endpoint already takes every parent
     argument. Only apply arguments introduced beyond this telescope. *)
  abstracted_at : int option;
  at_zero : Core.value;
  at_one : Core.value;
}

type problem = {
  ctx : ctx;
  flexible : int;
  target : Core.value;
  rows : row list;
  exposed : exposed list;
  inherited : binding list;
  owner : int;
  owner_token : int;
  (* The interval slots that clauses bind for a path type, with the
     endpoints the type requires at [i0] and [i1]. *)
  boundaries : path_boundary list;
}

(* A clause body checked once under the clause's own patterns, as Agda's
   [checkClause] does before coverage. [checked_ctx] is the clause's
   left-hand side context and [checked_exposed] its arguments there. The
   problem it came from had [checked_base] slots and [checked_base_exposed]
   arguments. [checked_bindings] are the slots of its pattern variables. Case-tree leaves instantiate [checked_tree] for their own
   refinement of these patterns (decision 1351). *)
type checked_clause = {
  checked_node : node;
  checked_ctx : ctx;
  checked_bindings : binding list;
  checked_target : Core.value;
  checked_exposed : exposed list;
  checked_base : int;
  checked_base_exposed : int;
  checked_tree : Core.tree;
}

(* Whether the single-row compile reached the clause's leaf, and what the
   body checked there produced. [own_commit] keeps the metavariable
   solutions of the left-hand side when the leaf is reached. *)
type own_context = {
  mutable own_reached : bool;
  mutable own_result : checked_clause option;
  own_commit : unit -> unit;
}

type clause_mode =
  | Complete
  (* Check one clause's body in its own left-hand side context. *)
  | Own_context of int * own_context
  | Partial of int
  (* Check one clause for a forced constructor before coverage can refine it. *)
  | Check_forced of int
  (* The rest of an absurd clause of the owner, checked alone after the
     case tree closed it at its first absurd pattern. *)
  | Absurd_rest of int
  (* Extended lambda clauses share a source token. The decision tree
     keeps each original node when it specializes a row. *)
  | Uses_clause_functions of {
      owner : int;
      parameters : int;
      initial_level : int;
      helpers : (node * int) list;
    }

type eta_policy = Fixed_eta | Infer_eta | Infer_eta_with_pattern

(* A datatype or record completed in the open positivity group: the token
   of its definition, the type token of each constructor for diagnostics,
   whether a record declared its inductivity, and each constructor's type as
   written, before elaboration unfolded the functions in it. Upstream reads
   the written type, so a function of the group stays opaque there. A
   record keeps no such array: it stores its field types as written. *)
type positivity_member = {
  member : int;
  member_token : int;
  origins : int array;
  inductive : bool;
  eta_policy : eta_policy;
  written : Core.term array;
}

type obligation_mode = Compile_time | Run_time | Run_time_with_erasure

type obligation = {
  obligation_ctx : ctx;
  obligation_meta : Core.value;
  obligation_type : Core.value;
  obligation_token : int;
  obligation_mode : obligation_mode;
  obligation_irrelevant : bool;
  (* The type of an unannotated binder, as in [∀ i → …]. Upstream gives it
     a sort metavariable, so under Cubical Agda it may be the interval. *)
  obligation_binder : bool;
  (* A signature can discard a Pi sort. An omitted domain still has
     to be a type, but its sort need not be a finite Set level. *)
  obligation_unused_sort : bool;
}

type scoped_instance = {
  instance_id : int;
  instance_prefix : int;
  instance_name : string option;
  instance_head : int;
  instance_irrelevant : bool;
      (** A candidate whose value is irrelevant serves only irrelevant goals. *)
}

(* An instance argument whose search waits for its goal or candidates to be
   known better. Its metavariable is solved by the candidate the search
   settles on; the depth counts the searches that led to it. *)
type instance_obligation = {
  instance_ctx : ctx;
  instance_token : int;
  instance_meta : Core.value;
  instance_goal : Core.value;
  instance_relevant : bool;
  instance_depth : int;
  instance_path : string;
  instance_tokens : Lex.t;
  instance_scope : entity Scope.t;
  instance_scoped : scoped_instance list;
  instance_erasing : int;
  instance_compile_time : int;
  mutable instance_reason : string;
  (* Asked for while a signature is generalized; searched after. *)
  instance_deferred : bool;
}

type constructor_operand = {
  constructor_visibility : Core.visibility;
  constructor_name : string option;
  constructor_tree : Parse.expr Mixfix.tree;
  constructor_binders : Parse.expr list;
}

type constructor_head =
  | Direct_constructor of constructor_use
  | Synonym_constructor of int * synonym * Parse.expr Mixfix.tree

and constructor_operands =
  | Bare_constructor of constructor_use
  | Written_constructor of {
      head : constructor_head;
      operands : constructor_operand list;
      operand_scope : entity Scope.t;
      operand_fixities : Mixfix.fixity Names.t;
      operand_notations : (Core.term Lazy.t list * Mixfix.notation) list;
      operand_erasing : int;
      operand_compile_time : int;
      (* The instances in scope, for a candidate with an instance
         argument. *)
      operand_instances : scoped_instance list;
    }
  (* A lambda with clauses that matches on an argument of a type still to
     be found waits here as well, as Agda postpones it. *)
  | Postponed_lambda of {
      lambda : Parse.expr;
      lambda_scope : entity Scope.t;
      lambda_fixities : Mixfix.fixity Names.t;
      lambda_notations : (Core.term Lazy.t list * Mixfix.notation) list;
      lambda_erasing : int;
      lambda_compile_time : int;
    }
  (* A record expression whose written fields match several records waits
     for its type, as Agda's [guessRecordType] postpones it. *)
  | Postponed_record of postponed_record
  | Postponed_projection of {
      projection_receiver : Core.term;
      projection_receiver_type : Core.value;
      projection_candidates : entity list;
      projection_last : int;
      projection_erasing : int;
      projection_compile_time : int;
    }

and postponed_record = {
  record : Parse.expr;
  record_scope : entity Scope.t;
  record_fixities : Mixfix.fixity Names.t;
  record_notations : (Core.term Lazy.t list * Mixfix.notation) list;
  record_erasing : int;
}

and constructor_use = Written_use of int | Synonym_use of int

type constructor_obligation = {
  constructor_ctx : ctx;
  constructor_meta : int;
  constructor_placeholder : Core.value;
  constructor_type : Core.value;
  constructor_token : int;
  constructor_candidates : int list;
  constructor_operands : constructor_operands;
}

(* While a signature is elaborated, a generalizable variable it mentions is
   a metavariable over the context the signature stands in. Those that are
   still unsolved when the signature is done become hidden arguments. The
   variables that the type of such a variable mentions are its own: [A] and
   [B] of type [Set a] each have a level. *)
type generalization = {
  outer : ctx;
  token : int;
  (* The first metavariable made for the signature. *)
  mark : int;
  (* The variables the signature, or the type now being elaborated, names. *)
  mutable instances : (int * Core.value * Core.value) list;
  (* A parameter telescope retains the first local spelling of a renamed
     variable. The declaration's own environment still uses its old names. *)
  telescope_aliases : (int * string) list;
  (* Every metavariable made, newest first: its name and type. *)
  mutable created : (int * string * Core.value) list;
  (* Non-default binders, keyed by the variable's own metavariable. *)
  mutable annotated_variables : (int * Core.binder) list;
  (* The variable whose type is being elaborated, [""] for the signature. *)
  mutable owner : string;
  (* Lifted local definitions can capture this signature's metavariables. *)
  mutable captured_references : (int, unit) Hashtbl.t option;
}

(* A definition whose clauses could not decide a split while its signature
   still had open metavariables. As upstream's postponed [CheckFunDef], it
   is checked again once a later declaration solves some of them, and at
   the end of its block at the latest. [open_before] counts the open
   metavariables of its signature. As upstream's closure of the postponed
   check, [written_in] keeps the scope where its clauses are written, so
   that names declared or opened later in the block stay out of them. *)
type written_scope = {
  scope_names : entity Scope.t;
  scope_fixities : Mixfix.fixity Names.t;
  scope_instances : scoped_instance list;
}

and postponed_definition = {
  definition : int;
  definition_ctx : ctx;
  written_in : written_scope;
  definition_token : int;
  clauses : node list;
  trailing : trailing_arguments;
  open_before : int;
  stuck : int * string;
}

(* Direct imports of a file share a qualified scope. Record only paths
   still pointing to that file alone when updating their bindings. *)
type file_aliases = {
  qualified_view : entity Scope.t;
  alias_paths : string list list;
}

(* Opening two definitions can give the same infix name two fixities.
   A successful parse selects one exact binding at that source token. *)
type infix_pair = {
  combined : entity Scope.entry;
  earlier : entity Scope.entry;
  later : entity Scope.entry;
  selections : entity Ids.t;
}

module Generated = Map.MakePortable (Int)

type generated =
  | Generated_term of (ctx -> Core.value -> Core.term)
  | Generated_pattern of pattern

(* Completed branches visible while compiling a direct path clause.
   The owner still has no installed case tree. *)
type point_split = {
  owner_id : int;
  data_id : int;
  arity : int;
  points : (int * Core.tree) option array;
}

type state = {
  session : session;
  hooks : hooks;
  core : Core.t;
  path : string;
  tokens : Lex.t;
  has_imports_or_pragmas : bool;
  mutable scope : entity Scope.t;
  mutable exports : entity Scope.t;
  mutable file_scope : bool;
  mutable file_aliases : file_aliases Names.t;
  mutable fixities : Mixfix.fixity Names.t;
  (* The POLARITY pragmas of the innermost block, Agda's [scopePolarities]:
     the occurrences each declares for a name the block declares. A
     postulate of that name reads them when it is declared. *)
  mutable polarity_pragmas : occurrence list Names.t;
  (* [syntax] declarations of this block whose target is declared later. *)
  mutable delayed_syntax : delayed_syntax list;
  (* During a record telescope, a field's notation belongs to its slot. *)
  mutable field_notations : (Core.term Lazy.t list * Mixfix.notation) list;
  mutable pending : (int * int) list;
  (* Cumulative level constraints can be solved across a mutual block. *)
  mutable cumulative_mutual : int option;
  (* Enclosing definitions while checking their copattern clauses. *)
  mutable active_copatterns : int list;
  mutable group : (int * int) list;
  (* Defined slots in a lifted function's parameter prefix. These are
     substitutions in Agda's clause telescope, so they supply no size-change
     argument. Retain them only until this group is checked. *)
  mutable termination_captures : (int * Core.value option Iarray.t) list;
  (* The captured prefix of the current source where declarations. *)
  mutable where_prefix : int;
  mutable coinductive_faces : (int * Record_boundary.t) list;
  mutable defined : string list;
  mutable declared : Spellings.t;
  mutable private_ : bool;
  (* The module's OPTIONS pragmas, set before its first declaration. *)
  mutable options : Options.t;
  (* The OPTIONS pragmas that begin the file, which set its options. *)
  mutable leading_options : int list;
  (* The warnings reported so far, newest first. *)
  mutable warnings : Warnings.report list;
  mutable user_warning_sites : string list Ids.t option;
  (* Overloaded constructors resolve during type checking. Their warnings use
     the attachments from the complete module, including later pragmas. *)
  mutable deferred_usages : (int * int) list;
  mutable qualifier : string;
  (* The modules open here, innermost first: each module's number and the
     context level its parameters end at. *)
  mutable sections : (int * int) list;
  (* Where a constructor that a module application copies is written: its
     first token, and the constructors that name can stand for there. *)
  fixed_constructors : (int, scoped_constructor list) Hashtbl.t;
  mutable nesting : int;
  mutable auxiliaries : int;
  (* Keep source order and binder names only while checking a quoteTerm.
     Case trees retain the checked bodies but erase this syntax. *)
  mutable quoted_patterns : arg_pattern list list Ids.t option;
  (* Preserve the unreduced checked domain of module variables for
     inferType. A refined context no longer has the same binding cell. *)
  mutable parameter_domains : (Core.operand list * Core.closure) list;
  with_parents : int Ids.t;
  mutable point_split : point_split option;
  mutable obligations : obligation list;
  (* Size comparisons that wait for metavariables. Copies of the state share
     them, as Agda's constraint store is shared. *)
  size_constraints : size_constraint list ref;
  size_domain_checks : size_domain_check list ref;
  mutable constructor_obligations : constructor_obligation list;
  mutable scoped_instances : scoped_instance list;
  mutable instance_obligations : instance_obligation list;
  (* Within an application, as in Agda, instance search waits until the
     whole application has been checked against its type. *)
  mutable instance_postponing : int;
  (* While the declarations of a top-level instance block are checked: its
     nesting. A signature there registers its instance at once, as Agda's
     does, so that later definitions of the block can use it. *)
  mutable instance_block : int option;
  (* The instances registered that way, so that none is registered twice. *)
  mutable instance_declared : int list;
  (* The terms that unquote put in its holes, by metavariable: the hole, the
     term, and the size of its context. The core keeps a solution as a
     value, which has lost the term's form, such as [suc zero] for the
     literal [1]; quoteTerm reads the term. *)
  mutable unquoted : (int * (Core.term * Core.term * int)) list;
  (* Terms and patterns indexed by their [Parse.Generated] key while
     the unquoting declaration is being checked. *)
  mutable generated : generated Generated.t;
  (* While the declarations of a macro block are checked: its nesting. *)
  mutable macro_block : int option;
  mutable erasing : int;
  (* Above zero in compile-time mode, where erased variables and definitions
     can be used: in types, erased arguments, and erased definitions. *)
  mutable compile_time : int;
  (* Within the clauses of an irrelevant definition, which can use other
     irrelevant definitions but not irrelevant variables. *)
  mutable irrelevant_body : bool;
  (* A dotted let value can use previously bound pattern variables. *)
  mutable captured_patterns : int;
  mutable deferred : (int * int * int) list;
  (* Definitions of the current declaration block that wait for their
     signatures; [None] where a definition cannot wait. *)
  mutable postponed_definitions : postponed_definition list option;
  (* Collect checked modules until the function's case tree is complete.
     Constructor order does not determine source scope. *)
  mutable clause_modules : (int * string option * entity Scope.t * bool) list;
  mutable clause_mode : clause_mode;
  (* The clause bodies already checked in their own contexts for the case
     trees being compiled, innermost first. *)
  mutable checked_clauses : checked_clause list;
  (* Where definitions can learn their types from the enclosing clause. *)
  mutable defer_local_types : bool;
  (* Datatype headers a mutual block declared ahead of their declarations. *)
  mutable headers : int list;
  (* The mutual group that strict positivity checks as a whole: the first
     global it created, its completed datatypes and records with the tokens
     of their definitions and constructor types and whether a record
     declared its inductivity, and how many enclosing blocks set open
     declarations aside. *)
  mutable positivity_start : int;
  mutable positivity_group : positivity_member list;
  mutable positivity_hold : int;
  (* Inside let, a definition may reuse the name of a variable in scope. *)
  mutable shadowing : bool;
  (* The scope around the innermost let block: a let-bound function sees
     there, not itself, what its own name stands for. *)
  mutable let_outer : entity Scope.t;
  (* In the module of a record after its fields: the record whose value the
     context holds, and the slot of that value. *)
  mutable field_record : (int * int) option;
  (* While the function types of a signature are formed: the sort of the
     whole type is not asked for, only that it is a type. *)
  mutable sorts_unused : bool;
  mutable generalizing : generalization option;
  (* The first token of operator trees, by the token of their first part.
     Checking an operator chain asks for it at every level. *)
  mutable first_tokens : (Parse.expr Mixfix.tree * int) option array;
  mutable infix_pairs : infix_pair list;
  mutable sealing : sealing;
  mutable unfolding : unfolding;
  root : bool;
  (* Where editor navigation records what names resolve to, when asked. *)
  navigation : Resolutions.module_ option;
}

(* Elaboration stages that depend on later ones call through the state, so no
   stage needs a global forward reference. *)
and hooks = {
  local_block_term :
    'a. state -> ctx -> Parse.declaration list -> (ctx -> 'a) -> 'a;
  (* A where block on a clause: scoped over its body, or over the
     expressions of its with-abstraction. *)
  local_block : 'a. state -> ctx -> Parse.declaration list -> (ctx -> 'a) -> 'a;
  named_where :
    'a.
    state ->
    public:bool ->
    defer_export:bool ->
    outer:int ->
    ctx ->
    Parse.where_module ->
    (ctx -> 'a) ->
    'a;
  extended_lambda : state -> ctx -> Parse.expr -> Core.value -> Core.term;
  (* Run [unquote tactic] against a type: the term it puts in its hole. *)
  unquote :
    state -> ctx -> int -> Parse.expr Mixfix.tree -> Core.value -> Core.term;
  (* Run a tactic, a value of type [Term → TC ⊤], on a metavariable of a
     type: Agda's [unquoteTactic]. *)
  run_tactic :
    state -> ctx -> int -> Core.value -> Core.term -> Core.value -> unit;
  (* Apply a macro to the arguments it takes, as Agda's [checkApplication]
     does: against [expected] when it is given. The term, its type, and the
     arguments that are left. *)
  macro :
    state ->
    ctx ->
    Parse.expr ->
    Parse.expr Mixfix.tree list ->
    Core.value option ->
    Core.term * Core.value * Parse.expr Mixfix.tree list;
  with_abstraction : state -> problem -> ctx -> rhs -> Core.tree;
  rewriting : state -> problem -> ctx -> Parse.expr -> rhs -> Core.tree;
  load : state -> int -> warning_token:int -> string -> entity Scope.t;
  solve : (goal -> Parse.expr -> Core.term option) option;
  (* The metavariable for a generalizable variable, and its type. *)
  generalize : state -> int -> Core.value * Core.value;
  (* Close a lifted body and its types over the current signature's
     generalizable variables. Pass these arguments after the outer slots. *)
  capture_signature :
    state ->
    ctx ->
    generalization ->
    Core.term ->
    Core.term * (Core.term -> Core.term) * Core.term list;
  resolve_constructor : state -> constructor_obligation -> bool;
  (* Check a postponed lambda as it stands. *)
  force_lambda : state -> constructor_obligation -> unit;
  (* Search again for a postponed instance: [true] once it is solved. *)
  resolve_instance : state -> final:bool -> instance_obligation -> bool;
  (* Expand the record metavariables that two types project: [true] when
     one was expanded. *)
  expand_projected : state -> ctx -> Core.value -> Core.value -> bool;
  (* Put a [syntax] declaration in scope once its target is. *)
  syntax : state -> Parse.declaration -> unit;
}

and delayed_syntax = { target : string; declaration : Parse.declaration }

type unification =
  | Unified of ctx
  | Impossible
  | Stuck of string
  | Needs_generalization of string

let fail e token message =
  let position = Lex.token e.tokens token in
  raise
    (Error
       {
         path = e.path;
         source = Lex.source e.tokens;
         start = position.#start;
         length = position.#length;
         line = position.#line;
         column = position.#column;
         message;
       })

let text e token = Lex.text e.tokens token
let unsupported e token feature = fail e token ("unsupported: " ^ feature)

(* Editor navigation. Each resolution of a written name is recorded with
   what it stands for; recording never changes what checking does. Only a
   caller that asks for the index records anything. Without it, each hook
   tests the state's option once and allocates nothing: a target is built
   only inside the recording branch. *)
let navigating e = match e.navigation with None -> false | Some _ -> true

let note e ~first ~last target =
  match e.navigation with
  | None -> ()
  | Some m -> Resolutions.use m ~first ~last target

let note_global e token id =
  match e.navigation with
  | None -> ()
  | Some m -> Resolutions.use m ~first:token ~last:token (Resolutions.Global id)

let note_module_name e ~first ~last name =
  match e.navigation with
  | None -> ()
  | Some m -> Resolutions.use m ~first ~last (Resolutions.Module name)

let note_literal e ~first ~last builtin id =
  match e.navigation with
  | None -> ()
  | Some m -> Resolutions.use m ~first ~last (Resolutions.Literal (builtin, id))

let rec navigation_target e = function
  | Global { id; _ } -> Some (Resolutions.Global id)
  | Constructors [ { constructor; _ } ] -> Some (Resolutions.Global constructor)
  | Constructors uses ->
      Some
        (Resolutions.Constructors (List.map (fun use -> use.constructor) uses))
  | Generalizable index -> Some (Resolutions.Generalizable index)
  | Sort_name Set_name -> Some (Resolutions.Global e.session.set_id)
  | Sort_name _ -> None
  | Notation notation -> navigation_target e notation.target
  | Ambiguous (entity :: _) | Erased_alias entity -> navigation_target e entity
  | Ambiguous [] | Synonym _ -> None

(* The name written at [token], the last component of a qualified one. *)
let note_entity e token entity =
  match e.navigation with
  | None -> ()
  | Some m -> (
      match (entity, navigation_target e entity) with
      | _, Some target -> Resolutions.use m ~first:token ~last:token target
      | Sort_name _, None ->
          Resolutions.use m ~first:token ~last:token
            (Resolutions.Sort (text e token))
      | _, None -> ())

(* A token that binds a variable: a pattern variable, or a name in a
   lambda, function type, or telescope. *)
let note_binder e token =
  match e.navigation with None -> () | Some m -> Resolutions.binder m token

let note_binders e (bindings : Parse.binding list) =
  match e.navigation with
  | None -> ()
  | Some m ->
      List.iter
        (fun (binding : Parse.binding) ->
          List.iter (Resolutions.binder m) binding.names)
        bindings

(* The constructors a pattern names at [token]. *)
let note_constructors e token uses =
  match e.navigation with
  | None -> ()
  | Some _ -> note_entity e token (Constructors uses)

(* A definition put in scope without [declare], such as a record field:
   its site is the token [fresh] saw for it. *)
let note_declaration e ~module_name name id =
  match e.navigation with
  | None -> ()
  | Some m ->
      Resolutions.declared m ~module_name name [ id ] (Resolutions.Global id)

(* The modules that the components of a qualified name select. *)
let note_components e (expr : Parse.expr) =
  match e.navigation with
  | None -> ()
  | Some m ->
      let rec follow scope token =
        if token < expr.last then
          match Scope.find_module scope [ text e token ] with
          | Some nested ->
              if nested.Scope.identity <> "" then
                Resolutions.use m ~first:token ~last:token
                  (Resolutions.Module nested.identity);
              follow nested (token + 2)
          | None -> ()
      in
      follow e.scope expr.first

(* The other parts of a mixfix operator written with its first part at
   [token]. *)
let note_parts e token name =
  match e.navigation with
  | None -> ()
  | Some m -> Resolutions.operator_parts m ~origin:token name

let note_module e (name : Parse.expr) (contents : _ Scope.t) =
  if contents.Scope.identity <> "" then
    note_module_name e ~first:name.first ~last:name.last contents.identity

let fail_warning e token warning message =
  fail e token ("[" ^ Warnings.name warning ^ "] " ^ message)

(* Agda's [warning]: under --warning=error a warning that is enabled stops the
   check with Agda's text. Otherwise it is kept, and shown at the end if the
   module's final options enable it. *)
let warn e token warning message =
  if Warnings.fatal (Options.warning_mode e.options) warning then
    fail_warning e token warning message
  else
    (* A clause reached by several cases is checked once by Agda. *)
    let report = { Warnings.warning; token; message } in
    if not (List.mem report e.warnings) then e.warnings <- report :: e.warnings

let warn_user e token message =
  let mode = Options.warning_mode e.options in
  if Warnings.enabled mode UserWarning then
    let sites =
      match e.user_warning_sites with
      | Some sites -> sites
      | None ->
          let sites = Ids.create 8 in
          e.user_warning_sites <- Some sites;
          sites
    in
    let reported = Option.value (Ids.find_opt sites token) ~default:[] in
    if not (List.mem message reported) then (
      (* A single message can be emitted at many source positions. *)
      Core.charge e.core (String.length message + 1);
      if Warnings.fatal mode UserWarning then
        fail_warning e token UserWarning message;
      Ids.replace sites token (message :: reported);
      e.warnings <-
        { Warnings.warning = UserWarning; token; message } :: e.warnings)

let warn_named_use e token id =
  match Interface.usage_warning e.session.view id with
  | None -> ()
  | Some message -> warn_user e token message

let warn_entity_use e token entity =
  match alias_target entity with
  | Global { id; _ } -> warn_named_use e token id
  | Synonym [ synonym ] -> warn_named_use e token synonym.synonym_warning_id
  | _ -> ()

let warn_overloaded_constructor e token ids id =
  match ids with
  | _ :: _ :: _
    when e.has_imports_or_pragmas
         && Warnings.enabled (Options.warning_mode e.options) UserWarning ->
      Core.tick e.core;
      e.deferred_usages <- (token, id) :: e.deferred_usages
  | _ -> ()

let warn_constructor_use e use ids id =
  match (use, ids) with
  | Written_use token, [ _ ] -> warn_named_use e token id
  | (Written_use token | Synonym_use token), _ ->
      warn_overloaded_constructor e token ids id

(* Here Agda may raise a warning that agx does not decide. Under
   --warning=error that could stop Agda, so the module is refused. *)
let undecided e token warning =
  if Warnings.fatal (Options.warning_mode e.options) warning then
    unsupported e token
      ("--warning=error, as agx does not decide the warning "
     ^ Warnings.name warning ^ " here")

let bind e ctx name binder type_ = Context.bind e.core ctx name binder type_

let define e ctx name binder type_ value =
  Context.define e.core ctx name binder type_ value

let eval e ctx term = Context.eval e.core ctx term
let quote e ctx value = Context.quote e.core ctx value

let render_term e names term =
  let projections : Core.projection_style =
    if Options.postfix_projections e.options then Core.Postfix else Core.Prefix
  in
  Core.print ~projections
    ~meta_name:(fun meta ->
      (* Agda shows a variable that another one's type brought by its own
         name: [A] for the [xs.A] of [xs : List A]. *)
      Option.map
        (fun name ->
          match String.rindex_opt name '.' with
          | Some dot when dot + 1 < String.length name ->
              String.sub name (dot + 1) (String.length name - dot - 1)
          | _ -> name)
        (Ids.find_opt e.session.meta_names meta))
    e.core names term

let show_term e ctx term = render_term e (Context.display ctx) term
let show e ctx value = show_term e ctx (quote e ctx value)

(* Untyped metavariables have no quantity obligation. Exclude erased
   variables from their scope in run-time mode. *)
let fresh_meta e ctx =
  if e.compile_time > 0 then Context.fresh_meta e.core ctx
  else Context.fresh_meta e.core (Context.without_erased ctx)

(* Check [f] in compile-time mode when [erased]. *)
let erased_position e erased f =
  if erased then (
    e.compile_time <- e.compile_time + 1;
    Fun.protect ~finally:(fun () -> e.compile_time <- e.compile_time - 1) f)
  else f ()

(* Inspect a reference before unfolding can hide its declared quantity.
   A projection path crosses every intermediate field. The arguments
   of a section reference are checked under their own modalities. *)
let rec erased_reference e = function
  | Core.Def id | Core.Con id -> Ids.mem e.session.erased id
  | Core.App (fn, _) -> erased_reference e fn
  | Core.Proj (record, _, id) ->
      Ids.mem e.session.erased id || erased_reference e record
  | _ -> false

let refresh e ctx value = Context.refresh e.core ctx value

let refine e ctx ~flexible slot value =
  Context.refine e.core ctx ~flexible slot value

let mentions e ctx slot value = Context.mentions e.core ctx slot value

let rec reverse_arguments e values = function
  | [] -> values
  | Core.EApp value :: spine ->
      reverse_arguments e (Core.force_operand e.core value :: values) spine
  | Core.EProj _ :: _ -> raise (Core.Internal "projection")

let arguments_of_spine e spine = reverse_arguments e [] spine

let instantiate_pi e type_ argument =
  match Core.force e.core type_ with
  | Core.VPi (_, _, closure) -> Core.instantiate e.core closure argument
  | _ -> raise (Core.Internal "expected a function type")

let capture_reference g id =
  let references =
    match g.captured_references with
    | Some references -> references
    | None ->
        let references = Hashtbl.create 16 in
        g.captured_references <- Some references;
        references
  in
  Hashtbl.add references id ()

(* A let value in a signature must expose the variables that will become
   hidden arguments of the signature. *)
let capture_let_value e id =
  match e.generalizing with
  | Some ({ created = _ :: _; _ } as generalizing) when e.shadowing ->
      capture_reference generalizing id
  | _ -> ()

let reference_with_type e ctx id prefix type_value =
  let prefix = min prefix ctx.Context.level in
  let term = ref (Core.Def id) in
  let type_ = ref type_value in
  for slot = 0 to prefix - 1 do
    term := Core.App (!term, Core.Var (ctx.level - 1 - slot));
    type_ := instantiate_pi e !type_ (Context.slot_value e.core ctx slot)
  done;
  let term =
    match e.generalizing with
    | Some { captured_references = Some references; _ }
      when Hashtbl.mem references id ->
        (* Expose captured metavariables before the signature abstracts them.
           A reference to the wrapper alone would retain the frozen metas. *)
        quote e ctx (eval e ctx !term)
    | _ -> !term
  in
  (term, !type_)

let global_reference e ctx id prefix =
  reference_with_type e ctx id prefix (Core.global e.core id).Core.type_value

(* A lifted helper takes the section's parameters, then generalized
   arguments from its signature, then the local variables. *)
let signature_reference e ctx id prefix arguments =
  let reference = fst (global_reference e ctx id prefix) in
  let applied =
    List.fold_left (fun fn arg -> Core.App (fn, arg)) reference arguments
  in
  let rec locals fn count =
    if count = 0 then fn
    else locals (Core.App (fn, Core.Var (count - 1))) (count - 1)
  in
  locals applied (ctx.Context.level - prefix)

(* A definition of a module as the module takes its parameters: a copy that
   still projects with the context's own visibilities. *)
let section_reference e ctx id prefix =
  match Ids.find_opt e.session.section_types id with
  | Some closed ->
      reference_with_type e ctx id prefix (Core.eval e.core [] closed)
  | None -> global_reference e ctx id prefix

let close_section e ctx ~prefix body =
  {
    Scope.closed_type = Context.close ctx body;
    prefix;
    arity = ctx.Context.level - prefix;
    sections = List.map fst e.sections;
  }

let declared_section e ctx ~prefix contents =
  Scope.with_telescope contents
    (Some
       (close_section e ctx ~prefix
          (Core.Sort (Core.Universe (Core.Def Core.level_zero)))))

let datatype_of e id =
  match (Core.global e.core id).Core.definition with
  | Core.Datatype info -> Some info
  | _ -> None

let record_origin e id =
  match (Core.global e.core id).Core.definition with
  | Core.Datatype { Core.record = true; Core.defined = true; _ } -> Some id
  | Core.Function _ -> Ids.find_opt e.session.applied_records id
  | _ -> None

let constructor_of e id =
  match (Core.global e.core id).Core.definition with
  | Core.Constructor info -> info
  | _ -> raise (Core.Internal "expected a constructor")

(* Scope access. *)

let components e (expr : Parse.expr) =
  let rec collect token =
    if token > expr.last then [] else text e token :: collect (token + 2)
  in
  collect expr.first

let qualifier e (expr : Parse.expr) =
  let rec follow scope token =
    if token >= expr.last then Some scope
    else
      match Scope.find_module scope [ text e token ] with
      | None -> None
      | Some nested -> follow nested (token + 2)
  in
  follow e.scope expr.first

(* The module a name stands for where it is opened or applied. Where several
   modules go by the name, it stands for none of them: Agda's
   AmbiguousModule. *)
let opened_module e (name : Parse.expr) =
  let path = components e name in
  match Scope.find_module e.scope path with
  | Some contents when contents.Scope.ambiguous ->
      fail e name.first
        ("ambiguous module name "
        ^ Parse.name_text e.tokens name
        ^ ": several modules go by this name")
  | Some contents ->
      let direct = Scope.direct contents in
      Option.iter (note_module e name) direct;
      direct
  | None -> None

let find_entry e (expr : Parse.expr) =
  if expr.first = expr.last then Scope.find e.scope (text e expr.first)
  else
    match qualifier e expr with
    | None -> None
    | Some scope -> Scope.find scope (text e expr.last)

let find_entity e expr =
  Option.map
    (fun (entry : entity Scope.entry) -> entry.entity)
    (find_entry e expr)

let entry_names (entry : entity Scope.entry) =
  match entry.quoted with
  | _ :: _ as names -> names
  | [] -> (
      match alias_target entry.entity with
      | Global { id; _ } -> [ Core.Defined_name id ]
      | Constructors uses ->
          List.map (fun use -> Core.Defined_name use.constructor) uses
      | _ -> [])

let merge_constructor_entries (left : entity Scope.entry)
    (right : entity Scope.entry) before after =
  let uses, quoted =
    if left.quoted = [] && right.quoted = [] then
      (before @ List.filter (fun use -> not (List.mem use before)) after, [])
    else
      let existing = entry_names left in
      let quoted =
        existing
        @ List.filter
            (fun name ->
              not
                (List.exists
                   (fun other -> Core.compare_names name other = 0)
                   existing))
            (entry_names right)
      in
      let use name =
        let id = Core.name_target name in
        match
          List.find_opt (fun use -> use.constructor = id) (before @ after)
        with
        | Some use -> use
        | None -> { constructor = id; fixed = None }
      in
      (List.map use quoted, quoted)
  in
  {
    Scope.entity = Constructors uses;
    fixity = Scope.merge_fixity left.fixity right.fixity;
    quoted;
  }

(* A numeric suffix belongs to the last identifier part of a mixfix name.
   ASCII and subscript digits are separate suffix forms. Cap the level before
   constructing its chain of level successors. *)
let max_sort_suffix = 1_000_000

let suffix_digit name index width =
  let byte = Char.code name.[index] in
  if width = 1 then if byte >= 0x30 && byte <= 0x39 then byte - 0x30 else -1
  else if
    index >= 2 && byte >= 0x80 && byte <= 0x89
    && name.[index - 1] = '\x82'
    && name.[index - 2] = '\xe2'
  then byte - 0x80
  else -1

let rec numeric_suffix name width index place level =
  let digit = if index < 0 then -1 else suffix_digit name index width in
  if digit < 0 then
    let after_base = index + 1 in
    if after_base = 0 || name.[after_base - 1] = '_' then None
    else
      let base = String.sub name 0 after_base in
      let base =
        if name.[String.length name - 1] = '_' then base ^ "_" else base
      in
      Some (base, level)
  else
    let overflow = max_sort_suffix + 1 in
    numeric_suffix name width (index - width)
      (Int.min overflow (place * 10))
      (Int.min overflow (level + (place * digit)))

type suffixed_sort = Suffixed_sort of universe * int | Ambiguous_sort

let suffixed_sort scope name =
  let last = String.length name - 1 in
  let last = if last >= 0 && name.[last] = '_' then last - 1 else last in
  if last < 1 then None
  else
    let width = if suffix_digit name last 1 >= 0 then 1 else 3 in
    if suffix_digit name last width < 0 then None
    else
      match numeric_suffix name width last 1 0 with
      | None -> None
      | Some (base, level) -> (
          let sort = function
            | Sort_name
                (( Set_name | Prop_name | Omega_name | Prop_omega_name
                 | Strict_name | Strict_omega_name ) as universe) ->
                Some universe
            | _ -> None
          in
          match Scope.find scope base with
          | None -> None
          | Some { entity = Ambiguous candidates; _ } -> (
              match List.filter_map sort candidates with
              | [] -> None
              | [ universe ] -> Some (Suffixed_sort (universe, level))
              | _ -> Some Ambiguous_sort)
          | Some entry ->
              Option.map
                (fun universe -> Suffixed_sort (universe, level))
                (sort entry.entity))

(* A name that more than one opened module brings stands for none of them,
   and using it is an error. *)
let ambiguous e token candidates =
  let names =
    List.filter_map
      (fun entity ->
        match alias_target entity with
        | Global { id; _ } | Constructors ({ constructor = id; _ } :: _) ->
            Some (Core.global e.core id).Core.name
        | _ -> None)
      candidates
  in
  fail e token
    ("ambiguous name: "
    ^
    match List.sort_uniq String.compare names with
    | [] | [ _ ] -> "more than one opening brings it"
    | names -> "it could be " ^ String.concat " or " names)

(* What a name stands for in a pattern. Only constructors and pattern
   synonyms count there: a name that is ambiguous between other things is a
   variable, and one that could be a constructor is that constructor. *)
let pattern_entity e token = function
  | Some (Ambiguous candidates) -> (
      match
        List.filter_map
          (fun entity ->
            match alias_target entity with
            | (Constructors _ | Synonym _) as target -> Some target
            | _ -> None)
          candidates
      with
      | [] -> None
      | [ found ] -> Some found
      | _ -> ambiguous e token candidates)
  | Some (Erased_alias entity) -> Some entity
  | found -> found

(* Whether a declared signature still waits for its definition. *)
let is_pending e id =
  List.exists (fun (other, _) -> Int.equal other id) e.pending

let pending_fixity e name =
  match Names.find_opt name e.fixities with
  | Some fixity -> fixity
  | None -> Mixfix.default_fixity

let mixfix_fixity associativity level =
  let associativity =
    match associativity with
    | Parse.Left -> Mixfix.Left
    | Parse.Right -> Mixfix.Right
    | Parse.Non -> Mixfix.Non
  in
  { Mixfix.associativity; level }

(* The fixities declared in one block, including its nested [private],
   [mutual], and similar blocks, over those of the enclosing blocks. As in
   Agda's [plusFixities], a name of the block takes at most one fixity
   declaration and at most one [syntax] declaration; one declaration may
   list a name twice. *)
let declared_fixities e initial (declarations : Parse.declaration list) =
  let fixed = Hashtbl.create 8 and notated = Hashtbl.create 8 in
  let once table token =
    let name = text e token in
    if Hashtbl.mem table name then
      fail e token ("multiple fixity or syntax declarations for " ^ name);
    Hashtbl.replace table name ()
  in
  let rec block initial declarations =
    List.fold_left
      (fun fixities (declaration : Parse.declaration) ->
        match declaration.decl with
        | Parse.Fixity { associativity; level; names } ->
            let fixity = mixfix_fixity associativity level in
            List.iter (once fixed)
              (List.sort_uniq
                 (fun left right -> String.compare (text e left) (text e right))
                 names);
            List.fold_left
              (fun fixities name -> Names.add (text e name) fixity fixities)
              fixities names
        | Parse.Syntax { name; _ } ->
            once notated name;
            fixities
        | Parse.Block (_, inner) -> block fixities inner
        | _ -> fixities)
      initial declarations
  in
  block initial declarations

let merge_synonyms added existing =
  if added == existing then added
  else
    added @ List.filter (fun synonym -> not (List.memq synonym added)) existing

let add_overloads (entry : entity Scope.entry) previous =
  match (entry.entity, previous) with
  | ( Constructors added,
      Some ({ Scope.entity = Constructors existing; _ } as other) ) ->
      merge_constructor_entries entry other added existing
  | Synonym added, Some { Scope.entity = Synonym existing; fixity; _ } ->
      {
        Scope.entity = Synonym (added @ existing);
        fixity = Scope.merge_fixity entry.fixity fixity;
        quoted = [];
      }
  | _ -> entry

let reflected_fixity (fixity : Mixfix.fixity) =
  let assoc =
    match fixity.associativity with
    | Mixfix.Left -> Core.Left_assoc
    | Mixfix.Right -> Core.Right_assoc
    | Mixfix.Non -> Core.Non_assoc
  in
  (assoc, fixity.level)

let declare ?(hide = true) e name entity =
  let fixity = Names.find_opt name e.fixities in
  let entry =
    Scope.entry entity (Option.value ~default:Mixfix.default_fixity fixity)
  in
  (match fixity with
  | None -> ()
  | Some fixity -> (
      let recorded = Some (reflected_fixity fixity) in
      let record id =
        (Core.global e.core id).Core.declared_fixity <- recorded
      in
      match entity with
      | Global { id; _ } -> record id
      | Constructors constructors ->
          List.iter (fun use -> record use.constructor) constructors
      | _ -> ()));
  (match entity with
  | Global { id; prefix; _ }
    when prefix > 0 && not (Ids.mem e.session.module_parameters id) ->
      Ids.replace e.session.module_parameters id prefix
  | _ -> ());
  (match entity with
  | Constructors _ | Synonym _ ->
      let previous = Scope.find e.scope name in
      let visible = add_overloads entry previous in
      e.scope <- Scope.add e.scope name visible;
      if not e.private_ then
        (* A public binding joins only the already exported overloads.
           Most declarations share the visible and exported binding. *)
        let published = Scope.find e.exports name in
        let entry =
          match (previous, published) with
          | Some left, Some right when left == right -> visible
          | _ -> add_overloads entry published
        in
        e.exports <- Scope.add e.exports name entry
  | _ ->
      e.scope <- Scope.add e.scope name entry;
      if not e.private_ then e.exports <- Scope.add e.exports name entry);
  if hide then e.defined <- name :: e.defined;
  e.declared <- Spellings.add name e.declared;
  (match e.navigation with
  | None -> ()
  | Some m -> (
      let module_name = e.qualifier in
      match (entity, navigation_target e entity) with
      | Generalizable index, _ ->
          Resolutions.generalizable m ~module_name name index
      | Global { id; _ }, Some target ->
          Resolutions.declared m ~module_name name [ id ] target
      | Constructors uses, Some target ->
          Resolutions.declared m ~module_name name
            (List.map (fun use -> use.constructor) uses)
            target
      | _ -> ()));
  if e.delayed_syntax <> [] then
    let ready, waiting =
      List.partition
        (fun delayed -> String.equal delayed.target name)
        e.delayed_syntax
    in
    if ready <> [] then (
      (* The notation is exported with its target. *)
      e.delayed_syntax <- waiting;
      List.iter (fun delayed -> e.hooks.syntax e delayed.declaration) ready)

(* The projection a field name projects with, if it still projects, and how
   many arguments it takes before the record value: a projection, or what
   applying a module made of one before its record value was given. *)
let projection_site e id =
  match Ids.find_opt e.session.fields id with
  | Some (record, _) ->
      Option.map
        (fun (info : Core.datatype) -> (id, info.Core.parameters))
        (datatype_of e record)
  | None -> Ids.find_opt e.session.field_origins id

(* How many parameters of a datatype's constructors the context supplies,
   as Agda's [getDefFreeVars] counts them: those of the innermost module that
   is open both where the datatype was declared and here. *)
let shared_parameters e ctx datatype =
  let rec innermost = function
    | [] -> 0
    | (section, level) :: outer ->
        if List.exists (fun (open_, _) -> open_ = section) e.sections then level
        else innermost outer
  in
  let declared =
    Option.value ~default:[] (Ids.find_opt e.session.datatype_sections datatype)
  in
  min (innermost declared) ctx.Context.level

let projection_origin e id = Option.map fst (projection_site e id)

(* A name that only fields share is an overloaded projection, as in Agda's
   scope checker: the candidates are told apart where the name is used. *)
let field_candidates e = function
  | Ambiguous candidates
    when List.for_all
           (fun entity ->
             match alias_target entity with
             | Global { id; _ } -> Ids.mem e.session.field_names id
             | _ -> false)
           candidates ->
      Some candidates
  | _ -> None

(* What a declaration gives a name to. *)
type naming = Definition | Constructor | Field | Pattern_synonym

(* A declaration cannot take a name that already stands for something where
   it is written, including names brought in by opening a module.
   Constructors, pattern synonyms, and fields can share a name with
   others of their kind. A let may shadow bindings from outside the let. *)
let fresh e token name naming =
  let found = Scope.find e.scope name in
  let shared =
    match (found, naming) with
    | Some { entity = Constructors _; _ }, Constructor -> true
    | Some { entity = Synonym _; _ }, Pattern_synonym -> true
    | Some { entity = Global { id; _ }; _ }, Field ->
        Ids.mem e.session.field_names id
    | Some { entity = Ambiguous _ as entity; _ }, Field ->
        Option.is_some (field_candidates e entity)
    | _ -> false
  in
  let taken =
    match found with
    | None -> (not e.shadowing) && Option.is_some (suffixed_sort e.scope name)
    | Some { entity = Notation _; _ } -> false
    | Some _ -> not e.shadowing
  in
  if (not shared) && (taken || Spellings.mem name e.declared) then
    fail e token ("duplicate definition of " ^ name);
  match e.navigation with
  | None -> ()
  | Some m -> Resolutions.fresh m name token

let qualified e name =
  if e.qualifier = "" then name else e.qualifier ^ "." ^ name

let named_entity e ctx (atom : Parse.expr) =
  match atom.form with
  | Parse.Ident
    when atom.first <> atom.last || Context.lookup ctx (text e atom.first) < 0
    ->
      find_entity e atom
  | _ -> None

(* The record fields that a name can project, in a clause head or after a
   dot. A name bound in the context, or declared again as a function, is not
   a field. An overloaded projection gives each projection it can stand
   for; the record type it projects from chooses among them. *)
let fields_of_entity e entity =
  match Option.map alias_target entity with
  | Some (Global { id; _ }) when Ids.mem e.session.fields id -> [ id ]
  (* A copy that still projects, as [Initial.⊥] after [open Init (Sets o)],
     is its original projection. *)
  | Some (Global { id; _ }) when Option.is_some (projection_origin e id) ->
      [ Option.get (projection_origin e id) ]
  | Some entity -> (
      match field_candidates e entity with
      | Some candidates ->
          List.fold_left
            (fun found entity ->
              match alias_target entity with
              | Global { id; _ } -> (
                  match projection_origin e id with
                  | Some origin when not (List.mem origin found) ->
                      origin :: found
                  | _ -> found)
              | _ -> found)
            [] candidates
          |> List.rev
      | None -> [])
  | None -> []

let fields_of e ctx atom = fields_of_entity e (named_entity e ctx atom)

let field_of e ctx (atom : Parse.expr) =
  match named_entity e ctx atom with
  | Some entity -> (
      match alias_target entity with
      | Global { id; _ } when Ids.mem e.session.fields id -> Some (id, entity)
      | _ -> None)
  | None -> None

(* The candidates of an overloaded projection written after a dot. *)
let overloaded_field e ctx (atom : Parse.expr) =
  Option.bind (named_entity e ctx atom) (field_candidates e)

(* A name for what applying a module made of a record field. *)
let copied_field e ctx atom =
  match Option.map alias_target (named_entity e ctx atom) with
  | Some (Global { id; prefix; _ })
    when Ids.mem e.session.field_names id && not (Ids.mem e.session.fields id)
    ->
      Some (id, prefix)
  | _ -> None

(* The position includes the surrounding module's parameters. Read it
   from the closed telescope, before the context supplies its prefix. *)
let copied_field_visibility e id prefix =
  let rec principal position = function
    | Core.Pi (binder, _, _) when position = 0 -> binder.Core.visibility
    | Core.Pi (_, _, rest) ->
        Core.tick e.core;
        principal (position - 1) rest
    | _ -> Core.Explicit
  in
  match Ids.find_opt e.session.field_origins id with
  | Some (_, position) when position >= prefix ->
      principal position (Core.global e.core id).Core.type_
  | _ -> Core.Explicit

let builtin e name =
  Interface.builtin ~loaded:e.session.loaded e.session.view name

let interval_type e token =
  match builtin e "INTERVAL" with
  | Some id -> Core.VDef (id, [])
  | None -> fail e token "this needs the INTERVAL builtin"

(* Recover the substitution for a completed point branch. A further split
   or a field count mismatch leaves the application neutral. *)
let point_leaf e data branch args =
  let rec leaf env = function
    | Core.Bound (Core.Var i, rest) ->
        Core.tick e.core;
        leaf (List.nth env i :: env) rest
    | Core.Body term -> Some (env, term)
    | _ -> None
  in
  match args with
  | value :: _ -> (
      match Core.spine_view [] value with
      | Core.Con id, fields -> (
          let info = Core.constructor_info e.core id in
          if info.Core.datatype <> data then None
          else
            match branch info.ordinal with
            | Some (n, tree) when n = info.fields && List.length fields = n ->
                leaf (List.rev_append fields args) tree
            | _ -> None)
      | _ -> None)
  | _ -> None

(* Termination and with-abstraction may only follow a generated helper.
   Never unfold an arbitrary point body during those walks. *)
let point_with e owner data branch args =
  match point_leaf e data branch args with
  | Some (_, term) as leaf -> (
      match Core.spine_view [] term with
      | Core.Def helper, _ when Ids.find_opt e.with_parents helper = Some owner
        ->
          leaf
      | _ -> None)
  | None -> None

(* A written operand in a path clause can name a completed point of the
   same function. Evaluate just that leaf for the dependent codomain.
   The original call stays in the checked term for termination and the
   owner remains unavailable to recursive reduction. *)
let argument_value e ctx term =
  match e.point_split with
  | None -> eval e ctx term
  | Some { owner_id; data_id; arity; points } -> (
      match Core.spine_view [] term with
      | Core.Def id, args
        when id = owner_id
             && List.compare_length_with args arity = 0
             && not (Ids.mem e.session.seals id) -> (
          Core.charge e.core arity;
          match point_leaf e data_id (Array.get points) (List.rev args) with
          | Some (env, body) ->
              Core.eval e.core
                (List.map
                   (fun term -> { Core.operand_raw = eval e ctx term })
                   env)
                body
          | None -> eval e ctx term)
      | _ -> eval e ctx term)

(* [PathP A x y] as its arguments [(ℓ, A, x, y)]. *)
let path_type e value =
  match Core.force e.core value with
  | Core.VDef
      (id, [ Core.EApp y; Core.EApp x; Core.EApp family; Core.EApp level ])
    when builtin e "PATHP" = Some id ->
      let y = Core.force_operand e.core y in
      let x = Core.force_operand e.core x in
      let family = Core.force_operand e.core family in
      let level = Core.force_operand e.core level in
      Some (level, family, x, y)
  | _ -> None

(* The application [p r] of a path [p : PathP A x y], given the quoted
   arguments of its type. *)
let path_application e token (level, family, x, y) path point =
  match builtin e "PATHAPPLY" with
  | Some id ->
      List.fold_left
        (fun fn argument -> Core.App (fn, argument))
        (Core.Def id)
        [ level; family; x; y; path; point ]
  | None -> fail e token "path application needs the PATHP builtin"

let library_module e =
  String.starts_with ~prefix:"Agda.Builtin." e.qualifier
  || String.equal e.qualifier "Agda.Primitive"

(* Agda accepts any polymorphic relation with one reflexivity constructor as
   EQUALITY. Primitives that state equations build [_≡_ {a} {A} x y] and
   require the shape of Agda.Builtin.Equality. Abstraction separately
   checks a small equality with no universe parameter for rewrite and with.
   The universe-polymorphic shape is
   [_≡_ {a} {A : Set a} (x : A) : A → Set a] with [refl : x ≡ x]. *)
let standard_equality e =
  match (builtin e "EQUALITY", builtin e "REFL") with
  | Some equality, Some refl ->
      let core = e.core in
      let hidden name domain body =
        Core.Pi
          ( { (Core.explicit name) with Core.visibility = Core.Implicit },
            domain,
            body )
      in
      let set index = Core.Sort (Core.Universe (Core.Var index)) in
      let level = Core.Def Core.level_type in
      let equality_type =
        hidden "a" level
          (hidden "A" (set 0)
             (Core.Pi
                ( Core.explicit "x",
                  Core.Var 0,
                  Core.Pi (Core.explicit "y", Core.Var 1, set 3) )))
      in
      let refl_type =
        hidden "a" level
          (hidden "A" (set 0)
             (hidden "x" (Core.Var 0)
                (List.fold_left
                   (fun fn arg -> Core.App (fn, arg))
                   (Core.Def equality)
                   [ Core.Var 2; Core.Var 1; Core.Var 0; Core.Var 0 ])))
      in
      let has_type id expected =
        Core.convertible core 0 (Core.global core id).Core.type_value
          (Core.eval core [] expected)
      in
      let data = Core.datatype_info core equality in
      let info = Core.constructor_info core refl in
      if
        (not data.Core.record) && data.parameters = 3 && data.indices = 1
        && data.constructors = [| refl |]
        && info.Core.datatype = equality
        && info.fields = 0
        && has_type equality equality_type
        && has_type refl refl_type
      then Some (equality, refl)
      else None
  | _ -> None

let note_literal_name e id name =
  let names =
    match Ids.find_opt e.session.literal_names id with
    | Some names -> names
    | None -> Spellings.of_list []
  in
  Ids.replace e.session.literal_names id (Spellings.add name names)

let literal_converter e kind =
  let id = Interface.literal_converter e.session.view kind in
  if id < 0 || kind = Interface.From_neg then id
  else
    match Ids.find_opt e.session.literal_names id with
    | Some names
      when Spellings.exists
             (fun name ->
               Core.tick e.core;
               match Scope.find e.scope name with
               | Some { entity = Global { id = found; _ }; _ } -> found = id
               | _ -> false)
             names ->
        id
    | _ -> -1

let update_call_inference e =
  let ids = Interface.inference_marks e.session.view in
  e.core.call_inference <-
    (if Options.lossy_unification e.options then Core.Lossy
     else if
       Options.require_unique_meta_solutions e.options
       || Core.Inference_ids.is_empty ids
     then Core.Unique
     else Core.Marked ids)

let happened e event =
  (match (event, e.navigation) with
  | Interface.Bound (builtin, id), Some m ->
      Resolutions.bound_builtin m.Resolutions.recorder builtin id
  | _ -> ());
  let view = e.session.view in
  let before = Interface.rewrite_rules view in
  let marks = Interface.inference_marks view in
  Interface.happened ~loaded:e.session.loaded view event;
  if marks != Interface.inference_marks view then update_call_inference e;
  (* Reduction uses the rewrite rules that the module sees: its own and
     those of its imports, transitively, as Agda's signature holds them. *)
  let after = Interface.rewrite_rules view in
  if before != after then
    Core.extend_rewrite_rules e.core ~previous:before after

let add_rewrite_rules e = function
  | [] -> ()
  | rules ->
      let view = e.session.view in
      let before = Interface.rewrite_rules view in
      List.iter
        (fun rule ->
          let number = Core.add_rewrite_rule e.core rule in
          Interface.happened ~loaded:e.session.loaded view (Rewrite_rule number))
        rules;
      Core.extend_rewrite_rules e.core ~previous:before
        (Interface.rewrite_rules view)

(* Checked equality with an Agda-style mismatch report. *)
(* A metavariable of a record type with eta is a tuple of its fields. Agda
   compares a projection of it by expanding it, so a comparison that fails
   on one is tried again once it is expanded. *)
let unify e ctx token inferred expected =
  Core.set_origin e.core token;
  let mismatch () =
    fail e token
      (Printf.sprintf "%s !=< %s" (show e ctx inferred) (show e ctx expected))
  in
  try
    Core.equate_types e.core
      ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
      ctx.Context.level inferred expected
  with Core.Mismatch -> (
    if not (e.hooks.expand_projected e ctx inferred expected) then mismatch ()
    else
      try
        Core.equate_types e.core
          ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
          ctx.level inferred expected
      with Core.Mismatch -> mismatch ())

(* Abstract and opaque definitions. Outside the scope that may unfold it, a
   sealed function withholds its case tree and a sealed record its
   eta-equality. Switching scopes discloses and withholds them, so evaluation
   and conversion need not ask. *)

let concrete = { abstract = false; block = -1; everything = false }

let within ~module_ qualifier =
  let length = String.length module_ in
  String.equal qualifier module_
  || String.length qualifier > length
     && String.starts_with ~prefix:module_ qualifier
     && qualifier.[length] = '.'

let shows e (seal : seal) =
  let unfolding = e.unfolding in
  match seal.owner with
  | Non_terminating -> false
  | _ when unfolding.everything -> true
  | Abstract_in { file; module_ } ->
      unfolding.abstract && String.equal file e.path
      && within ~module_ e.qualifier
  | Opaque_in block -> (
      unfolding.block >= 0
      &&
      match Ids.find_opt e.session.unfoldings unfolding.block with
      | Some blocks -> List.mem block blocks
      | None -> false)

let withhold e id (seal : seal) =
  let global = Core.global e.core id in
  if not global.Core.sealed then (
    (match global.definition with
    | Core.Function fn ->
        Ids.replace e.session.seals id { seal with withheld = fn.Core.tree };
        fn.tree <- None
    | Core.Datatype info ->
        Ids.replace e.session.seals id { seal with eta = info.Core.eta };
        info.eta <- false
    | _ -> ());
    global.sealed <- true)

let disclose e id (seal : seal) =
  let global = Core.global e.core id in
  if global.Core.sealed then (
    (match global.definition with
    | Core.Function fn -> fn.Core.tree <- seal.withheld
    | Core.Datatype info -> info.Core.eta <- seal.eta
    | _ -> ());
    Ids.replace e.session.seals id { seal with withheld = None };
    global.sealed <- false)

(* Withhold what the current scope may not see. *)
let conceal e =
  let session = e.session in
  if session.shown <> [] then
    session.shown <-
      List.filter
        (fun id ->
          match Ids.find_opt session.seals id with
          | None -> false
          | Some seal ->
              shows e seal
              ||
              (withhold e id seal;
               false))
        session.shown

(* Make the sealed definitions agree with the current scope. *)
let reveal e =
  conceal e;
  let unfolding = e.unfolding in
  if unfolding.abstract || unfolding.block >= 0 || unfolding.everything then
    let session = e.session in
    let found =
      Ids.fold
        (fun id seal found ->
          if (Core.global e.core id).Core.sealed && shows e seal then
            (id, seal) :: found
          else found)
        session.seals []
    in
    List.iter
      (fun (id, seal) ->
        disclose e id seal;
        session.shown <- id :: session.shown)
      found

let with_unfolding e unfolding f =
  let outer = e.unfolding in
  if outer = unfolding then f ()
  else (
    e.unfolding <- unfolding;
    reveal e;
    Fun.protect
      ~finally:(fun () ->
        e.unfolding <- outer;
        reveal e)
      f)

(* A new definition is sealed as its block says. It starts out visible, and
   the next change of scope withholds it where it is not. *)
let seal e id =
  let owner =
    match e.sealing with
    | Transparent -> None
    | Sealing_abstract ->
        Some (Abstract_in { file = e.path; module_ = e.qualifier })
    | Sealing_opaque block -> Some (Opaque_in block)
  in
  match owner with
  | None -> ()
  | Some owner ->
      Ids.replace e.session.seals id { owner; withheld = None; eta = false };
      e.session.shown <- id :: e.session.shown

let record_copy session copy member =
  let copies = session.applied_copies in
  let length = Array.length copies in
  if copy >= length then (
    let grown = Array.make (max (copy + 1) (2 * length)) (-1) in
    Array.blit copies 0 grown 0 length;
    session.applied_copies <- grown);
  session.applied_copies.(copy) <- member

let copied_from session id =
  if id < Array.length session.applied_copies then session.applied_copies.(id)
  else -1

let install e id tree =
  let global = Core.global e.core id in
  match global.Core.definition with
  | Core.Function fn ->
      if global.sealed then
        let seal = Ids.find e.session.seals id in
        Ids.replace e.session.seals id { seal with withheld = Some tree }
      else (
        fn.Core.tree <- Some tree;
        global.call_plan <- Core.compile_call tree)
  | _ -> raise (Core.Internal "installing a tree on a non-function")

(* A function of the type [closed], already closed over the context. *)
let add_closed_function e name closed =
  let id =
    Core.add_global e.core ~name:(qualified e name) ~type_:closed
      ~type_value:(Core.eval e.core [] closed)
      (Core.Function
         { Core.tree = None; Core.constant = None; Core.builtin = None })
  in
  if e.root then e.session.definitions <- e.session.definitions + 1;
  seal e id;
  id

(* A function taking every slot of [ctx] first, as the slot is bound. *)
let add_function e ctx name type_ =
  add_closed_function e name (Context.close ctx type_)

(* Whether a term has a metavariable that is still to be solved. One that
   stands for a generalizable variable is not: it is what it will stay. *)
let rec term_has_meta e = function
  | Core.Meta meta -> not (Ids.mem e.session.kept_types meta)
  | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
  | Core.Sort
      ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
      | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
      false
  | Core.Lam (_, body) -> term_has_meta e body
  | Core.Pi (_, domain, body) -> term_has_meta e domain || term_has_meta e body
  | Core.App (fn, argument) -> term_has_meta e fn || term_has_meta e argument
  | Core.Proj (record, _, _) -> term_has_meta e record
  | Core.Sort (Core.Universe level | Core.Proposition level | Core.Strict level)
    ->
      term_has_meta e level

let sort_has_meta e level = function
  | Core.VUniverse value | Core.VProposition value | Core.VStrict value ->
      term_has_meta e (Core.quote e.core level value)
  | Core.VOmega _ | Core.VStrict_omega _ | Core.VProposition_omega _
  | Core.VInterval_universe | Core.VLevel_universe | Core.VSize_universe ->
      false

(* A level metavariable created outside a function binder cannot acquire
   a dependency on it. Keep the level equation available to inference in
   that case. A term mentioning the binder may still become independent. *)
let open_codomain_level e ctx = function
  | Core.VUniverse level | Core.VProposition level | Core.VStrict level ->
      let term = Core.quote e.core (ctx.Context.level + 1) level in
      term_has_meta e term && Core.free_in 0 term
  | Core.VOmega _ | Core.VStrict_omega _ | Core.VProposition_omega _
  | Core.VInterval_universe | Core.VLevel_universe | Core.VSize_universe ->
      false

(* The type of a neutral value, read from its head and eliminations. Lambdas
   and constructors have no inferable type here. *)
let rec type_of e ctx value =
  match Core.force e.core value with
  | Core.VRigid (variable, spine) -> (
      if variable >= ctx.Context.level then None
      else
        let type_ = Context.slot_type ctx variable in
        match List.rev spine with
        | [] -> Some type_
        | Core.EProj _ :: _ as fields ->
            (* A partial record refinement keeps unsolved fields neutral.
               Their types still depend on the solved fields of this slot. *)
            spine_type e type_ (Context.slot_value e.core ctx variable) fields
        | arguments -> spine_type e type_ (Core.VRigid (variable, [])) arguments
      )
  | Core.VDef (id, _) when id = Core.erased -> None
  | Core.VDef (id, spine) | Core.VBlocked (id, spine, _) ->
      spine_type e (Core.global e.core id).Core.type_value
        (Core.eval e.core [] (Core.Def id))
        (List.rev spine)
  | Core.VSort sort -> Some (Core.VSort (Core.successor_sort e.core sort))
  | Core.VLevel _ -> Some (Core.VDef (Core.level_type, []))
  | Core.VLit (Core.Nat _ | Core.Wide_nat _) ->
      Option.map (fun nat -> Core.VDef (nat, [])) (builtin e "NATURAL")
  | Core.VLit (Core.Text _) ->
      Option.map (fun id -> Core.VDef (id, [])) (builtin e "STRING")
  | Core.VLit (Core.Character _) ->
      Option.map (fun id -> Core.VDef (id, [])) (builtin e "CHAR")
  | Core.VLit (Core.Word _) ->
      Option.map (fun id -> Core.VDef (id, [])) (builtin e "WORD64")
  | Core.VLit (Core.Float _) ->
      Option.map (fun id -> Core.VDef (id, [])) (builtin e "FLOAT")
  | Core.VLit (Core.Name _) ->
      Option.map (fun id -> Core.VDef (id, [])) (builtin e "QNAME")
  | Core.VLit (Core.Metavariable _) ->
      Option.map (fun id -> Core.VDef (id, [])) (builtin e "AGDAMETA")
  | Core.VPi (binder, domain, closure) -> (
      match Option.map (Core.force e.core) (type_of e ctx domain) with
      | Some (Core.VSort domain_sort) -> (
          let inner = bind e ctx "" binder domain in
          let codomain =
            Core.instantiate e.core closure (Core.VRigid (ctx.level, []))
          in
          match Option.map (Core.force e.core) (type_of e inner codomain) with
          | Some (Core.VSort codomain_sort)
            when open_codomain_level e ctx codomain_sort ->
              None
          | Some (Core.VSort codomain_sort) -> (
              try
                Some
                  (Core.VSort
                     (Core.pi_sort e.core ctx.level domain_sort codomain_sort))
              with Core.Invalid_function_sort -> None)
          | _ -> None)
      | _ -> None)
  | Core.VFlex (meta, spine) -> (
      match Ids.find_opt e.session.kept_types meta with
      | Some (arity, type_) when List.length spine >= arity ->
          (* The metavariable over the variables it was made over, then
             whatever it is applied to beyond those. *)
          let own = List.rev spine in
          spine_type e type_
            (Core.VFlex (meta, List.rev (Context.take arity own)))
            (Context.drop arity own)
      | _ -> None)
  | Core.VCall _ | Core.VField_transport _ -> assert false
  | Core.VLam _ | Core.VCon _ -> None

and spine_type e type_ head = function
  | [] -> Some type_
  | Core.EApp argument :: rest -> (
      let argument = Core.force_operand e.core argument in
      match Core.force e.core type_ with
      | Core.VPi (_, _, closure) ->
          spine_type e
            (Core.instantiate e.core closure argument)
            (Core.apply e.core head argument)
            rest
      | _ -> None)
  | Core.EProj (field, projection) :: rest -> (
      match Core.force e.core type_ with
      | Core.VDef (data, spine) -> (
          match datatype_of e data with
          | Some ({ Core.record = true; _ } as info) -> (
              let parameters =
                Context.take info.Core.parameters (arguments_of_spine e spine)
              in
              let constructor =
                ref
                  (List.fold_left (instantiate_pi e)
                     (Core.global e.core info.constructors.(0)).Core.type_value
                     parameters)
              in
              for index = 0 to field - 1 do
                constructor :=
                  instantiate_pi e !constructor
                    (Core.project e.core head index info.projections.(index))
              done;
              match Core.force e.core !constructor with
              | Core.VPi (_, domain, _) ->
                  spine_type e domain
                    (Core.project e.core head field projection)
                    rest
              | _ -> None)
          | _ -> None)
      | _ -> None)

(* Whether a type lives in [Prop ℓ] or [Propω]. A function type has the
   kind of its codomain's sort, and the sort of any other type is read from
   the type of its head. An unknown sort is not Prop. *)
let rec proposition e ctx type_ =
  match Core.force e.core type_ with
  | Core.VPi (binder, domain, closure) ->
      proposition e
        (bind e ctx "" binder domain)
        (Core.instantiate e.core closure (Core.VRigid (ctx.Context.level, [])))
  | value -> (
      match Option.map (Core.force e.core) (type_of e ctx value) with
      | Some (Core.VSort (Core.VProposition _ | Core.VProposition_omega _)) ->
          true
      | _ -> false)

(* Whether a domain of the sort [sort] is in Prop, so its argument is
   irrelevant. While a signature is formed the sort of a function type is
   not computed, so that of a function domain is read from the type. *)
let proposition_domain e ctx sort domain =
  match sort with
  | Core.VProposition _ | Core.VProposition_omega _ -> true
  | Core.VUniverse _ | Core.VStrict _ | Core.VStrict_omega _
  | Core.VInterval_universe | Core.VLevel_universe | Core.VSize_universe ->
      false
  | Core.VOmega _ -> e.sorts_unused && proposition e ctx domain
