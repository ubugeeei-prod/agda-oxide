@@ portable

(** The Agda pragma options of one module.

    A module's [OPTIONS] pragmas are parsed in order into one immutable value,
    with the option semantics of pinned Agda 2.8.0. The value then answers the
    questions the checker asks: what [--safe] forbids, which settings agx cannot
    honour, and whether an imported module was checked with compatible options. *)

type t : immutable_data

val default : t
(** The options of a module without [OPTIONS] pragmas. *)

val initial : safe:bool -> rewriting:bool -> t
(** Defaults for the whole check, before library flags and source pragmas. *)

val apply :
  t -> string list -> (t * (Warnings.name * string) list, string) result
(** Apply the words of one [OPTIONS] pragma, left to right. An unrecognized,
    removed, or malformed option is an error, with Agda's message. A renamed
    option or a problem with a [-W] flag is a warning, with Agda's text, in the
    order of the words. Agda raises these under the mode before the pragma. *)

val warning_mode : t -> Warnings.mode
(** Which warnings are reported and whether they are errors, after the options
    that govern warnings, such as [--no-termination-check], have applied. *)

val unsafe : t -> string option
(** Agda's [SafeFlagPragma] error when the options include [--safe] and a
    setting that it forbids. Agda asks after every [OPTIONS] pragma, so a later
    pragma cannot take back an unsafe setting. *)

val unsupported : t -> string option
(** The first setting whose effect agx does not implement. A module with such a
    setting is refused, not checked under weaker assumptions. *)

val incompatible_import : current:t -> imported:t -> string -> string option
(** Agda's [InfectiveImport] or [CoInfectiveImport] error for importing the
    named module, checked with [imported], into a module checked with [current]. *)

val safe : t -> bool

val has_verbosity : t -> bool
(** Whether an explicit [-v] or [--verbose] setting was supplied. *)

val verbose : t -> string -> int -> bool
(** [verbose options key level] compares a nonnegative debug level against the
    most specific configured prefix of [key], defaulting to level one. Both dots
    and colons separate components. At most 64 distinct settings of up to 1024
    bytes each are supported. *)

val two_level : t -> bool
val cumulativity : t -> bool

val omega_in_omega : t -> bool
(** Whether the strict universes [SSet] and [SSetω] are enabled. *)

val cubical : t -> [ `None | `Full | `Erased ]
(** Which variant of Cubical Agda the module uses. Either variant turns on
    [--two-level] by default. *)

val without_k : t -> bool
val guardedness : t -> bool

val auto_inline : t -> bool
(** Whether to inline nonduplicating single bodies with unused parameters. *)

val level_universe : t -> bool
val lossy_unification : t -> bool
val require_unique_meta_solutions : t -> bool
val universe_polymorphism : t -> bool

val import_sorts : t -> bool
(** Whether to bring [Agda.Primitive] and its default sort names into scope. *)

val cubical_compatible : t -> bool
val sized_types : t -> bool
val postfix_projections : t -> bool
val irrelevant_projections : t -> bool

val hidden_argument_puns : t -> bool
(** Whether bare unqualified hidden patterns select their argument by name. *)

val prop : t -> bool

(** Whether [Prop ℓ] and [Propω] can be formed, [--prop]. *)

val cohesion : t -> bool
(** Whether [@♭] and [@flat] annotations may be written, [--cohesion]. *)

val flat_split : t -> bool
(** Whether a pattern may split a flat argument, [--flat-split]. *)

val erasure : t -> bool
(** Whether [@0] and [@erased] annotations may be written, [--erasure]. *)

val erase_record_parameters : t -> bool
(** Erase the parameters of the record module, including its enclosing modules. *)

val erased_matches : t -> bool
(** Whether a match on an erased argument with one case is allowed without K,
    [--erased-matches]. *)

val projection_like : t -> bool
(** Whether a copy made by applying a module may become projection-like, as
    Agda's [makeProjection] decides with [--projection-like]. *)

val rewriting : t -> bool
(** Whether rewrite rules may be declared and are used, [--rewriting]. *)

val termination_check : t -> bool
(** Whether recursive definitions are termination checked. Agda's
    [--no-termination-check] skips the check, and definitions then unfold as if
    they had passed it. *)

val positivity_check : t -> bool
(** Whether a datatype that is not strictly positive is an error. Agda's
    [--no-positivity-check] still computes occurrences and record recursion. *)

val qualified_instances : t -> bool
(** Whether instances in scope only under a qualified name are candidates. *)

val infer_absurd_clauses : t -> bool
(** Whether coverage may discharge missing clauses with an empty telescope. *)

val backtracking_instance_search : t -> bool
(** Whether a candidate's instance arguments are searched for before it is
    accepted, [--backtracking-instance-search]. *)

val instance_search_depth : t -> int
(** The bound on nested instance searches, [--instance-search-depth]. *)

val inversion_max_depth : t -> int
(** The bound on nested inversions of a function's clauses,
    [--inversion-max-depth]. *)

val termination_depth : t -> int
(** How far the termination checker counts a decrease or an increase,
    [--termination-depth] (default 1). *)
