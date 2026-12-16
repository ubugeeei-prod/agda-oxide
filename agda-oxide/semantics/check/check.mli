@@ portable

type t

type import_error = Elab.import_error =
  | Import_limit of string
  | Import_read of string

type library = Elab.library =
  | No_library
  | Library of { file : string; flags : string list }
      (** The flags of the library file that owns the module, which apply before
          its own [OPTIONS] pragmas. *)
  | Library_error of string
      (** Agda's error for a library file that could not be read or parsed, or
          that may not own the module. *)

type import = Elab.import =
  | Missing
  | Loaded of string * Source.t * library
  | Conflicting_sources of string * string
  | Refused of import_error

type loader = string -> import
(** Resolve a module to an owned source snapshot. Only [Missing] falls back to
    the embedded library. *)

val module_name : path:string -> Parse.t -> string
(** The written name, or the file's basename without its extension for an
    anonymous or omitted module header. *)

val import_roots : path:string -> includes:string list -> Parse.t -> string list
(** Search the checked module's root before the explicit include directories. *)

val resolve_import : roots:string list -> read:loader -> loader
(** Search the roots for [.agda] first, then [.lagda], [.lagda.md] and
    [.lagda.tex]. Probe the other formats in the chosen root for ambiguous
    sources. [read] receives each candidate file path and a refused read stops
    the lookup. *)

type kind =
  | Lexical
  | Syntax
  | Typing
  | Resource
  | Import_error of import_error

type diagnostic = {
  kind : kind;
  source : Source.t option;
      (** The exact source snapshot that owns the byte range, including imports. *)
  file : string option;
      (** The imported module's path when the failure is not in the checked
          source itself. Positions then refer to that file. *)
  start : int;
  length : int;
  line : int;
  column : int;
  message : string;
}

type navigation
(** The names a check resolved, kept with the checked session until
    [navigation_index] prints them. *)

val navigation_index : navigation -> Navigation.t
(** Print the recorded resolutions into a plain index on the first call and
    return the same index afterwards. Printing has its own step allowance and
    restores the session's counters, so the check's results are unchanged. *)

val navigation_highlights : navigation -> Navigation.highlight list
(** The kind of each recorded occurrence in source order, computed on the first
    call without printing any type. *)

val navigation_global :
  navigation -> int -> (Navigation.kind * Navigation.site option) option
(** What kind of declaration a global id of the recorded check is, and its
    declaration site when a checked source declares it. [None] when nothing was
    recorded or the id is unknown. *)

val navigation_remaining_steps : navigation -> int option
(** The checking steps left when the recorded check stopped. *)

val after : earlier:navigation list -> navigation -> navigation
(** Combine checks of versions of one source that keep every byte position,
    oldest first in [earlier]: an occurrence the latest check did not record
    comes from the latest earlier check that did. *)

val no_navigation : unit -> navigation
(** Nothing resolved, as for a source that did not parse. *)

val run :
  ?eval_mode:Term.eval_mode ->
  ?library:library ->
  ?max_bytes:int ->
  ?max_steps:int ->
  ?safe:bool ->
  ?rewriting:bool ->
  ?solve:(Elab.goal -> Parse.expr -> Term.term option) ->
  ?navigate:(navigation -> unit) ->
  ?path:string ->
  ?load:loader ->
  Source.t ->
  (t, diagnostic) result
(** Scan, parse, and check one source, owned by [library] (none by default).
    [navigate] receives what checking resolved once, before the result is
    returned: every name resolved before checking stopped, or nothing when the
    source did not scan or parse. Recording it does not change the result.
    Imports resolve through [load] first and then through the embedded builtin
    library; without a loader no file is read. Budgets default to 16 MiB of
    source and 100M kernel steps. The step budget applies to each module's own
    check: the source and every import have [max_steps] each, and the steps of
    an import are not charged to its importer. Checker exhaustion produces
    [Resource], with [file] naming an import that exhausted its own budget;
    refused import reads produce [Import_error]. [safe] and [rewriting] apply
    before library flags on every module. They cannot both be enabled. *)

val from_syntax :
  ?eval_mode:Term.eval_mode ->
  ?library:library ->
  ?max_steps:int ->
  ?safe:bool ->
  ?rewriting:bool ->
  ?solve:(Elab.goal -> Parse.expr -> Term.term option) ->
  ?interact:Elab.interaction ->
  ?navigate:(navigation -> unit) ->
  ?path:string ->
  ?load:loader ->
  Parse.t ->
  (t, diagnostic) result
(** Check an existing source-owned syntax tree without lexing or parsing again.
    [navigate] is as for [run]. With [interact], an editor check: each goal of
    the checked source that [solve] does not fill becomes a frozen metavariable,
    reported with its number, and checking continues past it. Such a check can
    succeed with open goals, so its result must never be reported as a
    successful check of the source. *)

type import_cache : value mod contended portable

val import_cache :
  ?eval_mode:Term.eval_mode ->
  ?safe:bool ->
  ?rewriting:bool ->
  unit ->
  import_cache
(** A bounded registry for one batch of source checks, with room for eight
    names. At capacity, a new name replaces the oldest one checked only once. *)

val from_syntax_cached :
  ?library:library ->
  import_cache ->
  max_steps:int ->
  path:string ->
  load:loader ->
  speculate:(unit -> loader * (unit -> loader)) ->
  Parse.t ->
  (t, diagnostic) result
(** Reuse a checked leading import when its transitive source snapshots match.
    The leading import is the first declaration after the OPTIONS pragmas that
    begin the source: one before the header, or the first in the body of a
    module without parameters. [speculate] supplies a loader with the same byte
    accounting as [load] and a rewind operation that restores the original byte
    allowance and replays the observed prefix on a fresh check. *)

type serial_import_cache

val serial_import_cache :
  ?eval_mode:Term.eval_mode ->
  ?safe:bool ->
  ?rewriting:bool ->
  unit ->
  serial_import_cache
(** An owned cache for one sequential batch, with room for eight keys and one
    large prefix. At capacity, a new demand can replace the oldest key seen only
    once. *)

val from_syntax_serial :
  ?library:library ->
  serial_import_cache ->
  max_steps:int ->
  path:string ->
  load:loader ->
  speculate:(unit -> loader * (unit -> loader)) ->
  Parse.t ->
  (t, diagnostic) result
(** Reuse the same validated import prefix in a caller-ordered batch. The cache
    and results belong to its calling domain. *)

(** {1 Editor rechecks}

    An editor checks the same document again after every edit. Its leading
    imports usually stay the same, so a recheck can restore the checked imports
    instead of elaborating them again. *)

type editor_imports
(** An owned cache of checked import prefixes for one editor session and its
    calling domain. Each prefix is the checker state after a root's leading
    imports: the imports without module arguments that follow the root's OPTIONS
    pragmas, continuing into the body of a module without parameters. *)

type editor_limits = {
  max_prefixes : int;
  max_steps : int;  (** Kernel steps that the retained imports took. *)
  max_entries : int;  (** Retained kernel globals and metavariables. *)
  max_bytes : int;  (** Source bytes of the retained imports. *)
  max_inputs : int;  (** Recorded module loads in one prefix. *)
  max_checkpoints : int;
      (** Checkpoints between top-level declarations, over every file. *)
  max_checkpoint_entries : int;
      (** Kernel globals and metavariables that the checkpoints hold. *)
}
(** Bounds on everything the cache retains, summed over its prefixes and
    checkpoints. A checkpoint records at most [max_inputs] loads and [max_bytes]
    of loaded source. *)

val default_editor_limits : editor_limits
(** Eight prefixes, 16M steps, 1M kernel entries, 32 MiB of source, and 4096
    loads per prefix; eight checkpoints holding 1M kernel entries. *)

val editor_imports :
  ?eval_mode:Term.eval_mode ->
  ?safe:bool ->
  ?rewriting:bool ->
  ?limits:editor_limits ->
  unit ->
  editor_imports
(** An empty cache whose checks use these session options. *)

exception Cancelled
(** An editor check stopped by its [interrupt]. *)

val from_syntax_editor :
  ?library:library ->
  ?further:bool ->
  ?interrupt:(unit -> bool) ->
  editor_imports ->
  max_steps:int ->
  ?navigate:(navigation -> unit) ->
  path:string ->
  load:loader ->
  speculate:(unit -> loader * (unit -> loader)) ->
  Parse.t ->
  (t, diagnostic) result
(** Check as [from_syntax], restoring a private copy of the checked leading
    imports when the cache holds them. A prefix is found by the root's library
    and the spelling of its tokens up to its last leading import, without
    comments and whitespace. It is used only when every module it loaded
    resolves through [speculate]'s loader to the same path, library, and bytes,
    in the original order, and the budget covers the recorded steps of each of
    its modules. The restored check charges nothing for the imports, as a check
    of every import with its own budget would. A changed input removes the
    prefix and the check records it again. A check without a usable prefix
    records the state after its last leading import once each of them has been
    checked, so a failed, exhausted, or interrupted import is never kept. The
    least recently used prefixes make room for a new one; one larger than the
    limits is not kept. [speculate]'s rewind restores the byte accounting of
    [load] before checking from scratch.

    The cache also keeps checkpoints of each file between its top-level
    declarations. A check resumes from the deepest checkpoint whose file agrees
    with its own up to there and in everything the root computes from its whole
    file, when every module that the checkpoint's check loaded resolves through
    [speculate]'s loader as before and the budget covers the steps before it. A
    resumed check returns what a check from the start returns. A check takes a
    checkpoint before the first top-level declaration that changed since the
    file's last check and spaced ones before it; a [further] check, such as one
    of error recovery's checks of a blanked text, takes none. Each check tests
    [interrupt] between two of the root's top-level declarations and raises
    [Cancelled] when it holds. *)

type editor_statistics = {
  prefixes : int;
  retained_steps : int;
  retained_entries : int;
  retained_bytes : int;
  hits : int;  (** Checks that restored a prefix. *)
  captures : int;  (** Prefixes recorded. *)
  invalidations : int;  (** Prefixes removed because an input changed. *)
  evictions : int;  (** Prefixes removed to make room. *)
  refusals : int;  (** Prefixes that could not be kept. *)
  checkpoints : int;  (** Checkpoints kept. *)
  resumed : int;  (** Checks that resumed from a checkpoint. *)
  checkpoints_taken : int;  (** Checkpoints taken. *)
}

val editor_statistics : editor_imports -> editor_statistics
(** What the cache retains and how often it was used. *)

val builtin_source : string -> string option
(** The embedded source of a builtin module. *)

val declarations : t -> int
(** Definitions published by the checked source, excluding its imports. *)

val debug_messages : t -> string list
(** Root module reflection messages selected by verbosity, in evaluation order.
    This bounded trace is independent of warnings and import caching. *)

val warnings : t -> diagnostic list
(** The warnings that checking the source reported, in order, each named as Agda
    names it. They do not make the check fail: under [--warning=error] an
    enabled warning is a [Typing] failure instead. *)

val syntax : t -> Parse.t
val remaining_steps : t -> int

module Hir : sig
  val source_bytes : t -> int

  val module_name : t -> (string * int * int) option
  (** Borrowed source bytes, start, and length of the written module name. *)

  val first_definition : int
  val global_count : t -> int
  val global_name : t -> int -> string

  val rewriting_active : t -> bool
  (** Whether the checked module has any active rewrite rules. *)

  val rewrites : t -> int -> bool
  (** Whether a checked head has active rewrite rules. *)

  val rewrites_boolean : t -> false_:int -> true_:int -> bool
  (** Whether either constructor has an active rewrite rule in the checked
      environment. *)

  val definition : t -> int -> Term.term * Term.definition @ shared
  (** Inspect the read-only checked arena in declaration order. *)

  val compiled_definition : t -> int -> Term.term * Term.definition
  (** As [definition], but with the clauses of abstract and opaque definitions.
      A compiler runs them; only conversion must not unfold them. *)

  val natural_constructors : t -> (int * int) option
  (** The constructors bound to [BUILTIN ZERO] and [BUILTIN SUC], which natural
      literals inhabit. *)

  val boolean_constructors : t -> (int * int) option
  (** The constructors bound to [BUILTIN FALSE] and [BUILTIN TRUE]. *)

  val meta_term : t -> int -> Term.term option
  (** The closed solution of a metavariable read back as a term, or [None] when
      it is unsolved or reading it back exhausts its budget. *)

  val normal_form : t -> steps:int -> Term.term -> Term.value option
  (** Evaluate a closed term with the reference evaluator and force every
      constructor field, within [steps] kernel steps. [None] means the budget
      ran out. Used to compare compiled programs with the checker. *)

  val pi_type :
    t ->
    steps:int ->
    Term.term ->
    ((Term.binder * Term.value * Term.value) option, [ `Exhausted ]) result
  (** Expose the outer binder, domain and codomain of a closed function type.
      The codomain is evaluated with a fresh rigid variable at level zero. Each
      reduction gets [steps] kernel steps. [Ok None] means evaluation did not
      expose a function type. *)

  val meta : t -> int -> int * bool * bool * Term.value option
  (** Origin token, frozen flag, kept flag, and current solution. *)
end

val scan :
  ?path:string -> ?max_bytes:int -> Source.t -> (Lex.t, diagnostic) result
(** Use the source format indicated by [path]. The byte limit covers the entire
    input, including prose. *)

val parse : Lex.t -> (Parse.t, diagnostic) result
val lexical_diagnostic : Lex.t -> diagnostic option

val resource_diagnostic : string -> diagnostic
(** A [Resource] failure that has no source position. *)

val eval_hits : t -> int * int
(** Cached family reductions and the subset whose native candidate was
    confirmed. *)

val projection_hits : t -> int
(** Completed constructor splits returning a local value in projection mode. *)
