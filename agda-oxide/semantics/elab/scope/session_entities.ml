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
    family : Term.value;
    body : Term.term;
    left : Term.value;
    right : Term.value;
    record : int;
    info : Term.datatype;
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
  | P_literal of Term.literal * int
  | P_dot of Parse.expr
  | P_absurd of int
  | P_as of string * int * pattern

and arg_pattern = {
  visibility : Term.visibility;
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

(* A constructor, and for one that an application of its module copies,
   the copy of its datatype there: the parameters that application fixes. *)
and scoped_constructor = { constructor : int; fixed : entity option }

(* A notation from a [syntax] declaration. It is in scope under an operator
   name made of its parts, and stands for [target] applied to arguments taken
   from its holes: for each argument, the holes that name variables bound in
   it, and the hole that holds it. Holes are numbered in the order of the
   notation.

   Each argument of a notation: its visibility, its name, the holes of its
   binders and the hole of its body. A binder written [_] has the index
   [anonymous_binder]. *)
and notation = {
  target_name : string;
  target : entity;
  plan : (Parse.visibility * string option * int list * int) list;
}

(* A pattern synonym: the pattern it stands for, resolved where it was
   declared, with a variable for each parameter. A hidden parameter may be
   left out where the synonym is used. [copies] holds its constructors that
   an application of their module fixed there. *)
and synonym = {
  synonym_warning_id : int;
  synonym_name : string;
  parameters : (string * Term.visibility) list;
  stands_for : pattern;
  copies : scoped_constructor list;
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

(* The macro at this token inspects a goal that the use of the definition
   being checked can still determine. *)
exception Open_macro_goal of int

(* A module of Agda's own library bound a builtin that a module the session
   checked earlier, but that it does not import, had bound. Agda loads its
   library precompiled and reports the binding where the module is imported. *)
exception Duplicate_builtin of string

type generalizable = {
  variable : string;
  variable_tokens : Lex.t;
  variable_path : string;
  variable_scope : entity Scope.t;
  variable_section : int;
  variable_level : int;
  variable_names : string list;
  variable_telescope : Term.term Lazy.t list;
  variable_type : Parse.expr;
  variable_binder : Term.binder;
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
type seal = { owner : seal_owner; withheld : Term.tree option; eta : bool }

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
  size_left : Term.value;
  size_right : Term.value;
  size_token : int;
}

type size_domain_check = {
  domain_ctx : ctx;
  domain_type : Term.value;
  domain_token : int;
}

type module_state = Checking | Checked of entity Scope.t Interface.t

(* An interaction point as a proof search sees it: the checker state, the
   typed local context, the expected type, and the names in scope there. *)
type goal = {
  goal_core : Term.t;
  goal_ctx : ctx;
  goal_type : Term.value;
  goal_scope : entity Scope.t;
}

type import_error = Import_limit of string | Import_read of string

(* [Field_overlap] marks the projection of an [overlap] instance field. *)
type overlap =
  | Overlappable
  | Overlapping
  | Overlaps
  | Incoherent of int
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

type instance_registration =
  | Named_instance
  | Reflected_instance
  | Anonymous_instance of { prefix : int; section : int }

type kept_type = { kept_level : int; kept_arity : int; kept_type : Term.value }

type session = {
  core : Term.t;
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
  (* Edges from checked DISPLAY heads to the names used to print them. *)
  display_targets : int list Ids.t;
  (* Copies made by applying a module under --no-projection-like. Agda's
     [makeProjection] never makes them projection-like, so their parameters
     are not read off the type of a principal argument. *)
  not_projection_like : unit Ids.t;
  (* Definitions under a TERMINATING pragma. Their group skips the
     termination check; they reduce as ordinary definitions. *)
  assumed_terminating : unit Ids.t;
  (* Set while an unquoteDecl or a mutual block under a TERMINATING pragma
     is checked. Each group that closes meanwhile skips the check. *)
  mutable terminating_scope : bool;
  (* What applying a module made of a field from a given record value where
     the context holds the value of a record, and how many arguments it takes
     before that value. Agda treats it as projection-like: it projects from
     that record. *)
  field_scoped : (int * int) Ids.t;
  (* A projection opened on a variable captures the record in its local
     telescope. Store the telescope width to locate actual field arguments. *)
  bound_copies : int Ids.t;
  (* Copies that still project take the context hidden. The module they
     were copied into takes its parameters as the context binds them: by
     such a copy, its type closed that way. *)
  section_types : Term.term Ids.t;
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
  (* Datatypes with interval boundaries. Preserve the declaring mode even
     across imports. An erased cubical split needs the checked line shape
     of an erased cubical declaration. *)
  higher_inductive : [ `Full | `Erased ] Ids.t;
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
  (* A generalized metavariable's type, ambient level and actual application
     arity. A refined or defined context slot can count toward its level
     without becoming an argument. *)
  kept_types : kept_type Ids.t;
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
  instance_terms : (int * Term.term) Ids.t;
  (* Original checked telescopes for reflection of constructor fields. *)
  constructor_signatures : Term.term Ids.t;
  (* The names of metavariables that stand for generalizable variables, as
     Agda shows them: [m], or [xs.n.1] for one their types leave open. *)
  meta_names : string Ids.t;
  (* Projections of fields declared [field instance p : P]. Agda declares
     the projection an instance; it takes the record explicitly, so it is a
     candidate only where applying the record module gives its value. *)
  instance_projections : unit Ids.t;
  (* Registered global instances. An anonymous name is visible in its
     declaring section and descendants. Its prefix is the number of module
     parameters already supplied by the context. *)
  instance_registrations : instance_registration Ids.t;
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
  mutable bound_generalized : (int * int * Term.value * Term.binder) list;
}

let add_generalizable session variable =
  let index = session.generalizable_count in
  if index = Array.length session.generalizables then (
    let grown = Array.make (max 16 (2 * index)) variable in
    Array.blit session.generalizables 0 grown 0 index;
    session.generalizables <- grown);
  session.generalizables.(index) <- variable;
  session.generalizable_count <- index + 1;
  Generalizable index
