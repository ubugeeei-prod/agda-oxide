include Session_entities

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
  | Forward of { first_slot : int; expected : Term.value }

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
  exposed_visibility : Term.visibility;
  exposed_name : string;
  retained_at : int option;
}

type path_boundary = {
  interval_slot : int;
  (* After with-abstraction the endpoint already takes every parent
     argument. Only apply arguments introduced beyond this telescope. *)
  abstracted_at : int option;
  at_zero : Term.value;
  at_one : Term.value;
}

type problem = {
  ctx : ctx;
  flexible : int;
  target : Term.value;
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
  checked_target : Term.value;
  checked_exposed : exposed list;
  checked_base : int;
  checked_base_exposed : int;
  checked_tree : Term.tree;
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
  written : Term.term array;
}

type obligation_mode = Compile_time | Run_time | Run_time_with_erasure

type obligation = {
  obligation_ctx : ctx;
  obligation_meta : Term.value;
  obligation_type : Term.value;
  obligation_token : int;
  obligation_mode : obligation_mode;
  obligation_irrelevant : bool;
  (* The type of an unannotated binder, as in [∀ i → …]. Upstream gives it
     a sort metavariable, so under Cubical Agda it may be the interval. *)
  obligation_binder : bool;
  (* A signature can discard a Pi sort. An omitted domain still has
     to be a type, but its sort need not be a finite Set level. *)
  obligation_unused_sort : bool;
  (* Completed field checks. Keep only the store generation, retraction
     count, completed global prefix, depth and a path or sibling mask. *)
  mutable obligation_field : (int * int * int * int * int) or_null;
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
  instance_meta : Term.value;
  instance_goal : Term.value;
  instance_relevant : bool;
  instance_depth : int;
  instance_path : string;
  instance_tokens : Lex.t;
  instance_scope : entity Scope.t;
  instance_sections : (int * int) list;
  instance_scoped : scoped_instance list;
  instance_erasing : int;
  instance_compile_time : int;
  mutable instance_reason : string;
  (* The instance, once only its comparison with the solution is left. *)
  mutable instance_found : Term.term option;
  (* Asked for while a signature is generalized; searched after. *)
  instance_deferred : bool;
}

(* The state of the elaborator that decides how source text reads. Syntax
   that waits keeps the state of the place where it is written, so that
   names, fixities and instances declared since stay out of it. *)
type lexical_state = {
  lexical_scope : entity Scope.t;
  lexical_fixities : Mixfix.fixity Names.t;
  lexical_notations : (Term.term Lazy.t list * Mixfix.notation) list;
  lexical_erasing : int;
  lexical_compile_time : int;
  lexical_instances : scoped_instance list;
}

type constructor_operand = {
  constructor_visibility : Term.visibility;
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
      (* Heads incompatible with the written operands are absent here.
         The expected type still selects from the original constructors. *)
      trial_candidates : int list;
      operands : constructor_operand list;
      (* Its instances are for a candidate with an instance argument. *)
      operands_in : lexical_state;
    }
  (* A lambda with clauses that matches on an argument of a type still to
     be found waits here as well, as Agda postpones it. *)
  | Postponed_lambda of {
      lambda : Parse.expr;
      lambda_tree : Parse.expr Mixfix.tree option;
      lambda_in : lexical_state;
      lambda_operand : (int * Term.term * Term.value) option;
    }
  (* A record expression matching several records or an update whose
     base has an unknown type waits for the record type. *)
  | Postponed_record of postponed_record
  | Postponed_projection of postponed_projection

and postponed_record = {
  record : Parse.expr;
  record_base : Term.term option;
  record_in : lexical_state;
}

and postponed_projection = {
  projection_receiver : Term.term;
  projection_receiver_type : Term.value;
  projection_candidates : entity list;
  projection_last : int;
  projection_checked : bool;
  projection_erasing : int;
  projection_compile_time : int;
}

and constructor_use = Written_use of int | Synonym_use of int

type constructor_obligation = {
  constructor_ctx : ctx;
  constructor_meta : int;
  constructor_placeholder : Term.value;
  constructor_type : Term.value;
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
  mutable instances : (int * Term.value * Term.value) list;
  (* A parameter telescope retains the first local spelling of a renamed
     variable. The declaration's own environment still uses its old names. *)
  telescope_aliases : (int * string) list;
  (* Every metavariable made, newest first: its name and type. *)
  mutable created : (int * string * Term.value) list;
  (* Non-default binders, keyed by the variable's own metavariable. *)
  mutable annotated_variables : (int * Term.binder) list;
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
  | Generated_term of (ctx -> Term.value -> Term.term)
  | Generated_pattern of pattern

(* Completed branches visible while compiling a direct path clause.
   The owner still has no installed case tree. *)
type point_split = {
  owner_id : int;
  data_id : int;
  arity : int;
  points : (int * Term.tree) option array;
}

(* A search of the whole source for the names of a usage: whether one
   occurs, and the steps the search took. *)
type source_scan = {
  scanned : Interface.usage;
  mentioned : bool;
  charged : int;
}

type pending_constructor_sort = {
  holes : int * int;
  origin : int;
  depth : int;
  actual : Term.vsort;
  expected : Term.vsort;
}

module Binder_tokens = Set.MakePortable (Int)
module Instance_positions = Map.MakePortable (Int)

type instance_block = {
  block_nesting : int;
  block_local : bool;  (** In a where block, whose instances have a scope. *)
}

type state = {
  session : session;
  hooks : hooks;
  core : Term.t;
  path : string;
  tokens : Lex.t;
  has_imports_or_pragmas : bool;
  mutable binder_tokens : Binder_tokens.t;
  mutable binder_count : int;
  mutable instance_positions : int Instance_positions.t;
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
  mutable field_notations : (Term.term Lazy.t list * Mixfix.notation) list;
  mutable pending : (int * int) list;
  (* Cumulative level constraints can be solved across a mutual block. *)
  mutable cumulative_mutual : int option;
  (* Constructor universes waiting for a later mutual signature. *)
  mutable mutual_sorts : pending_constructor_sort list option;
  (* Enclosing definitions while checking their copattern clauses. *)
  mutable active_copatterns : int list;
  mutable group : (int * int) list;
  (* Defined slots in a lifted function's parameter prefix. These are
     substitutions in Agda's clause telescope, so they supply no size-change
     argument. Retain them only until this group is checked. *)
  mutable termination_captures : (int * Term.value option Iarray.t) list;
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
  (* The root's searches of its whole source for names that warn on use,
     newest first: a check resumed after an edit repeats them on its own
     source. *)
  mutable source_scans : source_scan list;
  mutable qualifier : string;
  (* The modules open here, innermost first: each module's number and the
     context level its parameters end at. *)
  mutable sections : (int * int) list;
  (* Where a constructor that a module application copies is written: its
     first token, and the constructors that name can stand for there. *)
  fixed_constructors : (int, scoped_constructor list) Hashtbl.t;
  mutable nesting : int;
  (* The nesting of a body whose definition can wait for its uses, or -1. *)
  mutable awaiting_body : int;
  mutable auxiliaries : int;
  (* Keep source order and binder names only while checking a quoteTerm.
     Case trees retain the checked bodies but erase this syntax. *)
  mutable quoted_patterns : arg_pattern list list Ids.t option;
  (* Preserve the unreduced checked domain of module variables for
     inferType. A refined context no longer has the same binding cell. *)
  mutable parameter_domains : (Term.operand list * Term.closure) list;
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
  (* While the declarations of an instance block outside let are checked: its
     nesting. A signature there registers its instance at once, as Agda's
     does, so that later definitions of the block can use it. *)
  mutable instance_block : instance_block option;
  (* Names whose instance visibility is already handled, including
     reflected definitions that explicitly chose ordinary visibility. *)
  mutable instance_declared : int list;
  (* The terms that unquote put in its holes, by metavariable: the hole, the
     term, and the size of its context. The core keeps a solution as a
     value, which has lost the term's form, such as [suc zero] for the
     literal [1]; quoteTerm reads the term. *)
  mutable unquoted : (int * (Term.term * Term.term * int)) list;
  (* Terms and patterns indexed by their [Parse.Generated] key while
     the unquoting declaration is being checked. *)
  mutable generated : generated Generated.t;
  (* While the declarations of a macro block are checked: its nesting. *)
  mutable macro_block : int option;
  mutable erasing : int;
  (* Above zero in compile-time mode, where erased variables and definitions
     can be used: in types, erased arguments, and erased definitions. *)
  mutable compile_time : int;
  (* While the constructors of a flat argument are compared with its indices.
     Only such an equation can solve a flat variable. *)
  mutable flat_equations : bool;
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
  (* Expose the written telescope only during the check of its clause body. *)
  mutable clause_source : problem or_null;
  (* A direct tactic operand and the partial application that expects it. *)
  mutable operand_goal : (int * Term.term * Term.value) option;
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
  (* Whether a pragma exempts the open group. *)
  mutable positivity_exempt : bool;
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
  mutable non_terminating_body : bool;
  mutable unfolding : unfolding;
  root : bool;
  (* Where editor navigation records what names resolve to, when asked. *)
  navigation : Resolutions.module_ option;
}

(* Elaboration stages that depend on later ones call through the state, so no
   stage needs a global forward reference. *)
(* An editor check's observers: each goal left open with its metavariable,
   the parenthesized expression that starts at [probe_token], with its
   context, expected type and elaborated term, and each equation about a
   goal left waiting, such as a Cubical boundary. *)
and interaction = {
  goal : goal -> Parse.expr -> int -> unit;
  probe_token : int;
  probe : goal -> Term.term -> unit;
  waiting : Term.postponed -> unit;
}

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
  extended_lambda : state -> ctx -> Parse.expr -> Term.value -> Term.term;
  (* Run [unquote tactic] against a type: the term it puts in its hole. *)
  unquote :
    state -> ctx -> int -> Parse.expr Mixfix.tree -> Term.value -> Term.term;
  (* Run a tactic, a value of type [Term → TC ⊤], on a metavariable of a
     type: Agda's [unquoteTactic]. *)
  run_tactic :
    result:(Term.closure * Term.value) option ->
    state ->
    ctx ->
    int ->
    Term.value ->
    Term.term ->
    Term.value ->
    unit;
  (* Apply a macro to the arguments it takes, as Agda's [checkApplication]
     does: check the result against [expected] after applying any
   arguments beyond the macro's own telescope. *)
  macro :
    state ->
    ctx ->
    int ->
    entity ->
    Parse.expr Mixfix.tree list ->
    Term.value option ->
    Term.term * Term.value;
  with_abstraction : state -> problem -> ctx -> rhs -> Term.tree;
  rewriting : state -> problem -> ctx -> Parse.expr -> rhs -> Term.tree;
  load : state -> int -> warning_token:int -> string -> entity Scope.t;
  solve : (goal -> Parse.expr -> Term.term option) option;
  (* Editor checks only: an unsolved goal of the root module becomes a
     frozen metavariable, reported with its number, and checking continues. *)
  interact : interaction option;
  (* The metavariable for a generalizable variable, and its type. *)
  generalize : state -> int -> Term.value * Term.value;
  (* Make the metavariables for the variables of an application that waits.
     Their order in the source is the order of the hidden arguments. *)
  generalize_tree : state -> ctx -> Parse.expr Mixfix.tree -> unit;
  (* Close a lifted body and its types over the current signature's
     generalizable variables. Pass these arguments after the outer slots. *)
  capture_signature :
    state ->
    ctx ->
    generalization ->
    Term.term ->
    Term.term * (Term.term -> Term.term) * Term.term list;
  resolve_constructor : state -> constructor_obligation -> bool;
  (* Check a postponed lambda as it stands. *)
  force_lambda : state -> constructor_obligation -> unit;
  (* Search again for a postponed instance: [true] once it is solved. *)
  resolve_instance : state -> final:bool -> instance_obligation -> bool;
  (* Expand the record metavariables that two types project: [true] when
     one was expanded. *)
  expand_projected : state -> ctx -> Term.value -> Term.value -> bool;
  (* Put a [syntax] declaration in scope once its target is. *)
  syntax : state -> Parse.declaration -> unit;
}

and delayed_syntax = { target : string; declaration : Parse.declaration }

type unification =
  | Unified of ctx
  | Impossible
  | Stuck of string
  | Needs_generalization of string
