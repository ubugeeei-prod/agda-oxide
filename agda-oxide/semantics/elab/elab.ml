type diagnostic = Session.diagnostic = {
  path : string;
  source : Source.t;
  start : int;
  length : int;
  line : int;
  column : int;
  message : string;
}

exception Error = Session.Error

type import_error = Session.import_error =
  | Import_limit of string
  | Import_read of string

type library = Session.library =
  | No_library
  | Library of { file : string; flags : string list }
  | Library_error of string

type import = Session.import =
  | Missing
  | Loaded of string * Source.t * library
  | Conflicting_sources of string * string
  | Refused of import_error

type loader = Session.loader

exception Import_failed of import_error

type goal = Session.goal
type session = Session.session

(* Modules and files. *)

let add_sort name universe scope =
  Scope.add scope name
    (Scope.entry (Session.Sort_name universe) Mixfix.default_fixity)

let add_set set_id scope =
  let set =
    Scope.entry (Session.Sort_name Session.Set_name) Mixfix.default_fixity
  in
  Scope.add scope "Set" { set with quoted = [ Core.Defined_name set_id ] }

let primitive_module set_id =
  let add scope name entity fixity =
    Scope.add scope name (Scope.entry entity fixity)
  in
  let scope =
    Scope.empty () |> add_set set_id
    |> add_sort "Setω" Session.Omega_name
    |> add_sort "SSet" Session.Strict_name
    |> add_sort "SSetω" Session.Strict_omega_name
  in
  let scope =
    scope
    |> add_sort "Prop" Session.Prop_name
    |> add_sort "Propω" Session.Prop_omega_name
  in
  let scope =
    add scope "Level"
      (Session.global_entity Core.level_type 0 0)
      Mixfix.default_fixity
  in
  let scope =
    add scope "LevelUniv" (Session.Sort_name Session.Level_universe_name)
      Mixfix.default_fixity
  in
  let scope =
    add scope "lzero"
      (Session.global_entity Core.level_zero 0 0)
      Mixfix.default_fixity
  in
  let scope =
    add scope "lsuc"
      (Session.global_entity Core.level_suc 0 0)
      Mixfix.default_fixity
  in
  add scope "_⊔_"
    (Session.global_entity Core.level_max 0 0)
    { Mixfix.associativity = Mixfix.Left; level = 6.0 }

(* The core reserves entries through [erased]. Set follows them before
   the first definition from a source file. *)
let first_definition = Core.erased + 2

let session ?eval_mode ?max_steps ?max_depth ?(safe = false)
    ?(rewriting = false) () =
  let core = Core.create ?eval_mode ?max_steps ?max_depth () in
  (* Agda's PrimitiveSort has a stable QName and a type even though
     ordinary sort applications elaborate directly to Sort. *)
  let set_id =
    let type_ =
      Core.Sort
        (Core.Universe
           (Core.App (Core.Def Core.level_suc, Core.Def Core.level_zero)))
    in
    let set = Core.VSort (Core.VUniverse Core.zero_level) in
    Core.add_global core ~name:"Agda.Primitive.Set" ~type_
      ~type_value:(Core.VSort (Core.VUniverse (Operators.closed_level 1)))
      (Core.Function
         { Core.tree = None; Core.constant = Some set; Core.builtin = None })
  in
  assert (Core.global_count core = first_definition);
  {
    Session.core;
    Session.set_id;
    Session.default_options = Options.initial ~safe ~rewriting;
    Session.primitives =
      Scope.identify (primitive_module set_id) "Agda.Primitive";
    Session.modules = Hashtbl.create 64;
    Session.loaded = Interface.view ();
    Session.view = Interface.view ();
    Session.interfaces = 0;
    Session.generalizables = [||];
    Session.generalizable_count = 0;
    Session.definitions = 0;
    Session.debug_trace = ([], 0);
    Session.next_synonym_warning_id = -1;
    Session.section_count = 0;
    Session.next_copied_name = 0;
    Session.irrelevant = Session.Ids.create 16;
    Session.irrelevant_lambda = Session.Ids.create 1;
    Session.macros = Session.Ids.create 4;
    Session.erased = Session.Ids.create 16;
    Session.generalized = Session.Ids.create 16;
    Session.kept_types = Session.Ids.create 16;
    Session.literal_names = Session.Ids.create 4;
    Session.fields = Session.Ids.create 64;
    Session.module_parameters = Session.Ids.create 64;
    Session.applied_records = Session.Ids.create 8;
    Session.applied_copies = [||];
    Session.field_names = Session.Ids.create 64;
    Session.field_origins = Session.Ids.create 16;
    Session.not_projection_like = Session.Ids.create 8;
    Session.field_scoped = Session.Ids.create 8;
    Session.bound_copies = Session.Ids.create 8;
    Session.section_types = Session.Ids.create 8;
    Session.datatype_sections = Session.Ids.create 64;
    Session.module_sections = Hashtbl.create 64;
    Session.inline = Session.Ids.create 16;
    Session.let_values = Session.Ids.create 8;
    Session.overlap = Session.Ids.create 8;
    Session.unmatchable = Session.Ids.create 8;
    Session.higher_inductive = Session.Ids.create 8;
    Session.seals = Session.Ids.create 16;
    Session.unfoldings = Session.Ids.create 8;
    Session.instance_terms = Session.Ids.create 16;
    Session.meta_names = Session.Ids.create 16;
    Session.instance_projections = Session.Ids.create 4;
    Session.instance_prefixes = Session.Ids.create 64;
    Session.copattern_fields = Session.Ids.create 8;
    Session.shown = [];
    Session.bound_generalized = [];
    Session.coinductive = Session.Ids.create 8;
    Session.guarding_projections = Session.Ids.create 8;
    Session.eta_refused = Session.Ids.create 8;
    Session.inductive_records = Session.Ids.create 8;
    Session.polarities = Session.Ids.create 8;
    Session.occurrences = Session.Ids.create 64;
    Session.open_sorts = Session.Ids.create 8;
  }

(* Definitions of the checked file itself, without its imports. *)
let definitions session = session.Session.definitions
let debug_messages session = List.rev (fst session.Session.debug_trace)

(* Goals, as seen by a proof search. *)
let goal_names goal = goal.Session.goal_ctx.names

let goal_visibility goal =
  match Core.force goal.Session.goal_core goal.goal_type with
  | Core.VPi (binder, _, _) -> Some binder.Core.visibility
  | _ -> None

let goal_accepts goal index =
  index >= 0
  && index < goal.Session.goal_ctx.level
  && Core.convertible goal.goal_core goal.goal_ctx.level
       (List.nth goal.goal_ctx.types index)
       goal.goal_type

let goal_enter goal name =
  match Core.force goal.Session.goal_core goal.goal_type with
  | Core.VPi (binder, domain, closure) ->
      let ctx = goal.goal_ctx in
      {
        goal with
        Session.goal_ctx =
          Context.bind goal.goal_core ctx name { binder with Core.name } domain;
        Session.goal_type =
          Core.instantiate goal.goal_core closure
            (Core.VRigid (ctx.Context.level, []));
      }
  | _ -> invalid_arg "Elab.goal_enter: the goal is not a function type"

let core (session : session) = session.Session.core

(* A definition with what it withholds outside its scope. *)
let withheld_definition (session : session) id =
  let global = Core.global session.Session.core id in
  match (global.Core.definition, Session.Ids.find_opt session.seals id) with
  | Core.Function fn, Some seal when global.sealed ->
      Core.Function { fn with Core.tree = seal.Session.withheld }
  | Core.Datatype info, Some seal when global.sealed ->
      Core.Datatype { info with Core.eta = seal.Session.eta }
  | definition, _ -> definition

module Import_snapshot : sig @@ portable
  type t : immutable_data
  type serial

  val capture : session -> max_steps:int -> t option
  val fits : t -> max_steps:int -> bool
  val restore : t -> max_steps:int -> session option

  val capture_serial :
    session -> max_steps:int -> allow_large:bool -> serial option

  val is_large : serial -> bool
  val serial_fits : serial -> max_steps:int -> bool
  val restore_serial : serial -> max_steps:int -> session option

  val capture_forked : session -> max_steps:int -> serial option
  (** A structural checkpoint of any size, for a cache that bounds what it
      retains itself. Refused where [capture_serial] refuses, except that a
      cheap import is kept too. *)

  val serial_steps : serial -> int
  (** The kernel steps that a restoration charges. *)

  val serial_entries : serial -> int
  (** Kernel globals and metavariables that the checkpoint holds. *)
end = struct
  type t = { image : string; steps : int }

  type serial =
    | Encoded of t
    | Forked of { state : session; steps : int; large : bool }

  let fork (state : session) ~fuel =
    {
      Session.core = Core.fork state.Session.core ~fuel;
      Session.default_options = state.default_options;
      Session.primitives = state.primitives;
      Session.set_id = state.set_id;
      Session.modules = Hashtbl.copy state.modules;
      Session.loaded = Interface.fork state.loaded;
      Session.view = Interface.view ();
      Session.interfaces = state.interfaces;
      Session.generalizables = Array.copy state.generalizables;
      Session.generalizable_count = state.generalizable_count;
      Session.definitions = state.definitions;
      Session.debug_trace = ([], 0);
      Session.next_synonym_warning_id = state.next_synonym_warning_id;
      Session.section_count = state.section_count;
      Session.next_copied_name = state.next_copied_name;
      Session.literal_names = Session.Ids.copy state.literal_names;
      Session.irrelevant = Session.Ids.copy state.irrelevant;
      Session.irrelevant_lambda = Session.Ids.copy state.irrelevant_lambda;
      Session.macros = Session.Ids.copy state.macros;
      Session.erased = Session.Ids.copy state.erased;
      Session.fields = Session.Ids.copy state.fields;
      Session.module_parameters = Session.Ids.copy state.module_parameters;
      Session.applied_records = Session.Ids.copy state.applied_records;
      Session.applied_copies = Array.copy state.applied_copies;
      Session.field_names = Session.Ids.copy state.field_names;
      Session.field_origins = Session.Ids.copy state.field_origins;
      Session.not_projection_like = Session.Ids.copy state.not_projection_like;
      Session.field_scoped = Session.Ids.copy state.field_scoped;
      Session.bound_copies = Session.Ids.copy state.bound_copies;
      Session.section_types = Session.Ids.copy state.section_types;
      Session.datatype_sections = Session.Ids.copy state.datatype_sections;
      Session.module_sections = Hashtbl.copy state.module_sections;
      Session.inline = Session.Ids.copy state.inline;
      Session.let_values = Session.Ids.copy state.let_values;
      Session.overlap = Session.Ids.copy state.overlap;
      Session.unmatchable = Session.Ids.copy state.unmatchable;
      Session.higher_inductive = Session.Ids.copy state.higher_inductive;
      Session.coinductive = Session.Ids.copy state.coinductive;
      Session.guarding_projections = Session.Ids.copy state.guarding_projections;
      Session.eta_refused = Session.Ids.copy state.eta_refused;
      Session.inductive_records = Session.Ids.copy state.inductive_records;
      Session.polarities = Session.Ids.copy state.polarities;
      Session.occurrences = Session.Ids.copy state.occurrences;
      Session.open_sorts = Session.Ids.copy state.open_sorts;
      Session.kept_types = Session.Ids.copy state.kept_types;
      Session.generalized = Session.Ids.copy state.generalized;
      Session.seals = Session.Ids.copy state.seals;
      Session.unfoldings = Session.Ids.copy state.unfoldings;
      Session.instance_terms = Session.Ids.copy state.instance_terms;
      Session.meta_names = Session.Ids.copy state.meta_names;
      Session.instance_projections = Session.Ids.copy state.instance_projections;
      Session.instance_prefixes = Session.Ids.copy state.instance_prefixes;
      Session.copattern_fields = Session.Ids.copy state.copattern_fields;
      Session.shown = state.shown;
      Session.bound_generalized = [];
    }

  let capture_with ?(min_steps = 1_024) (session : session) ~max_steps capture =
    let steps = max_steps - Core.remaining_steps session.Session.core in
    if
      session.core.depth <> 0
      || session.core.postponed <> []
      || Option.is_some session.core.solution_trail
      || session.core.preserved_meta_scopes <> []
      || session.core.signature_mark <> 0
      || Option.is_some session.core.operand_capture
      || session.definitions <> 0 || steps < min_steps
    then None
    else
      try
        let modules = Hashtbl.copy session.modules in
        Hashtbl.filter_map_inplace
          (fun _ -> function
            | Session.Checking -> None
            | Session.Checked _ as state -> Some state)
          modules;
        let saved : session =
          {
            session with
            Session.modules;
            Session.view = Interface.view ();
            Session.debug_trace = ([], 0);
          }
        in
        Some (capture saved steps)
      with Failure _ | Invalid_argument _ | Out_of_memory | Stack_overflow ->
        None

  let encode (state : session) limit finish =
    let state =
      {
        state with
        Session.core =
          {
            state.core with
            Core.evaluation =
              Core.fresh_evaluation_cache state.Session.core.evaluation;
            Core.scope = Core.evaluation_scope ();
          };
      }
    in
    let buffer = Bytes.create limit in
    (* Images stay in this process. Preserve sharing, with suspended
       computations refused by the closure-free encoder. *)
    let length = Marshal.to_buffer buffer 0 limit state [] in
    finish buffer length

  let encoded state steps =
    let image =
      encode state
        (2 * 1024 * 1024)
        (fun buffer length -> Bytes.sub_string buffer 0 length)
    in
    { image; steps }

  let capture session ~max_steps = capture_with session ~max_steps encoded

  let ready_to_share (state : session) =
    Array.for_all
      (fun variable ->
        List.for_all Lazy.is_val variable.Session.variable_telescope)
      state.Session.generalizables

  let capture_serial session ~max_steps ~allow_large =
    capture_with session ~max_steps (fun state steps ->
        let entries =
          Core.global_count state.Session.core + Core.meta_count state.core
        in
        let large = steps > 65_536 || entries > 4_096 in
        let fits =
          (not large) || (allow_large && steps <= 524_288 && entries <= 65_536)
        in
        if fits && ready_to_share state then
          Forked { state = fork state ~fuel:state.core.fuel; steps; large }
        else Encoded (encoded state steps))

  let entries (state : session) =
    Core.global_count state.Session.core + Core.meta_count state.core

  (* [capture_with] keeps [Failure] and allocation failures from escaping;
     a state that cannot be shared yet is refused rather than encoded. *)
  let capture_forked session ~max_steps =
    Option.join
      (capture_with ~min_steps:0 session ~max_steps (fun state steps ->
           if ready_to_share state then
             Some
               (Forked
                  {
                    state = fork state ~fuel:state.core.fuel;
                    steps;
                    large = steps > 65_536 || entries state > 4_096;
                  })
           else None))

  let serial_steps = function
    | Encoded { steps; _ } | Forked { steps; _ } -> steps

  let serial_entries = function
    | Encoded _ -> 0
    | Forked { state; _ } -> entries state

  let is_large = function Encoded _ -> false | Forked { large; _ } -> large
  let fits snapshot ~max_steps = snapshot.steps <= max_steps

  let serial_fits snapshot ~max_steps =
    match snapshot with
    | Encoded image -> fits image ~max_steps
    | Forked { steps; _ } -> steps <= max_steps

  let restore snapshot ~max_steps =
    if not (fits snapshot ~max_steps) then None
    else
      match (Marshal.from_string snapshot.image 0 : session) with
      | session ->
          session.Session.core.fuel <- max_steps - snapshot.steps;
          Some session
      | exception (Failure _ | Invalid_argument _ | Out_of_memory) -> None

  let restore_serial snapshot ~max_steps =
    match snapshot with
    | Encoded image -> restore image ~max_steps
    | Forked { state; steps; _ } when steps <= max_steps -> (
        try Some (fork state ~fuel:(max_steps - steps))
        with Out_of_memory -> None)
    | Forked _ -> None
end

let source_error path tokens token message =
  let position = Lex.token tokens token in
  Error
    {
      path;
      source = Lex.source tokens;
      start = position.#start;
      length = position.#length;
      line = position.#line;
      column = position.#column;
      message;
    }

let written_module_name file =
  match Parse.header file with
  | Some ({ form = Parse.Underscore; _ }, _) | None -> None
  | Some (name, _) -> Some name

let inferred_module_name path =
  let file = Filename.basename path in
  match Lex.source_suffix file with
  | Some suffix -> Filename.chop_suffix file suffix
  | None -> Filename.remove_extension file

let root_name ~path file =
  match written_module_name file with
  | Some name -> Parse.name_text (Parse.tokens file) name
  | None -> inferred_module_name path

let check_inferred_module_name path tokens name =
  (* A file contributes one module name component. Read it with the same
     lexer that reads components in a written module header. *)
  let spelling = Lex.scan (Source.of_string name) in
  let rec first_name index =
    let kind = Lex.kind spelling index in
    if Lex.is_trivia kind then first_name (index + 1) else kind = Lex.Name
  in
  if
    Lex.has_errors spelling
    || Lex.significant_count spelling <> 1
    || not (first_name 0)
  then
    raise
      (source_error path tokens 0
         "the file name cannot be used as an inferred module name")

(* Check one module in a fresh state. The state carries the stages that
   earlier stages reach indirectly: local blocks, pattern-matching lambdas,
   with and rewrite, and loading of imported modules. *)
let rec check_source session ~load ~solve ~observe ~navigation ~root ~library
    ~path ~name tokens (file : Parse.t) =
  let hooks =
    {
      Session.local_block_term =
        (fun e ctx declarations continue ->
          Declarations.local_block ~shadowing:true ~defer_types:true e ctx
            declarations continue);
      Session.local_block =
        (fun e ctx declarations continue ->
          Declarations.local_block ~shadowing:false ~defer_types:true e ctx
            declarations continue);
      Session.named_where = Declarations.named_where;
      Session.extended_lambda = Declarations.extended_lambda;
      Session.unquote = Metaprograms.unquote;
      Session.run_tactic = Metaprograms.run_tactic;
      Session.macro = Metaprograms.macro;
      Session.with_abstraction = Auxiliary.with_;
      Session.rewriting = Auxiliary.rewrite;
      Session.load = load_module ~load ~solve ~observe ~navigation;
      Session.solve;
      Session.generalize = Generalization.instance;
      Session.capture_signature = Generalization.capture_signature;
      Session.resolve_constructor = Expression.resolve_constructor;
      Session.force_lambda = Expression.force_lambda;
      Session.resolve_instance = Instances.resolve_obligation;
      Session.expand_projected = Metas.expand_projected;
      Session.syntax = Declarations.syntax;
    }
  in
  let e =
    {
      Session.session;
      Session.hooks;
      Session.core = session.Session.core;
      Session.path;
      Session.tokens;
      Session.has_imports_or_pragmas = file.has_imports_or_pragmas;
      Session.scope = Scope.empty ();
      Session.exports = Scope.empty ();
      Session.file_scope = true;
      Session.file_aliases = Scope.no_names ();
      Session.fixities = Scope.no_names ();
      Session.polarity_pragmas = Scope.no_names ();
      Session.delayed_syntax = [];
      Session.field_notations = [];
      Session.pending = [];
      Session.active_copatterns = [];
      Session.group = [];
      cumulative_mutual = None;
      termination_captures = [];
      where_prefix = 0;
      Session.coinductive_faces = [];
      Session.defined = [];
      Session.declared = Session.Spellings.of_list [];
      Session.private_ = false;
      Session.options = session.default_options;
      Session.leading_options = [];
      Session.warnings = [];
      Session.user_warning_sites = None;
      Session.deferred_usages = [];
      Session.qualifier = name;
      Session.sections = [];
      Session.fixed_constructors = Hashtbl.create 8;
      Session.nesting = 0;
      Session.auxiliaries = 0;
      Session.quoted_patterns = None;
      Session.parameter_domains = [];
      Session.with_parents = Session.Ids.create 8;
      Session.point_split = None;
      Session.obligations = [];
      Session.size_constraints = ref [];
      Session.size_domain_checks = ref [];
      Session.constructor_obligations = [];
      Session.scoped_instances = [];
      Session.instance_obligations = [];
      Session.instance_postponing = 0;
      Session.instance_block = None;
      Session.instance_declared = [];
      Session.unquoted = [];
      Session.generated = Session.Generated.of_list [];
      Session.macro_block = None;
      Session.erasing = 0;
      Session.compile_time = 0;
      Session.irrelevant_body = false;
      Session.captured_patterns = 0;
      Session.deferred = [];
      Session.postponed_definitions = None;
      Session.clause_modules = [];
      Session.clause_mode = Session.Complete;
      Session.checked_clauses = [];
      Session.defer_local_types = false;
      Session.headers = [];
      Session.positivity_start = Core.global_count session.core;
      Session.positivity_group = [];
      Session.positivity_hold = 0;
      Session.shadowing = false;
      Session.let_outer = Scope.empty ();
      Session.field_record = None;
      Session.sorts_unused = false;
      Session.generalizing = None;
      Session.first_tokens = [||];
      Session.infix_pairs = [];
      Session.sealing = Session.Transparent;
      Session.unfolding = Session.concrete;
      Session.root;
      Session.navigation =
        Option.map
          (fun recorder ->
            let header =
              Option.map
                (fun ((name : Parse.expr), _) -> (name.first, name.last))
                (Parse.header file)
            in
            Resolutions.module_ recorder ~root ~path ~name ~header tokens)
          navigation;
    }
  in
  (* Reject conflicting invocation flags before a file can override them. *)
  if root && Options.rewriting e.options && Options.safe e.options then
    Option.iter (Session.fail e 0) (Options.unsafe e.options);
  Pragmas.file_options e ~library
    (match Parse.header file with
    | Some _ -> Parse.preamble file
    | None -> Parse.declarations file);
  e.Session.core.level_universe <- Options.level_universe e.options;
  e.core.omega_in_omega <- Options.omega_in_omega e.options;
  Session.update_call_inference e;
  e.core.max_inversion_depth <- Options.inversion_max_depth e.options;
  (if Options.import_sorts e.options then
     (* The implicit open gives access to the full qualified module and only
       opens [Set], under --prop [Prop], and under --two-level [SSet]. *)
     let scope = add_set session.set_id e.scope in
     let scope =
       if Options.prop e.options then add_sort "Prop" Session.Prop_name scope
       else scope
     in
     let scope =
       if Options.two_level e.options then
         add_sort "SSet" Session.Strict_name scope
       else scope
     in
     e.scope <-
       Scope.add_module scope [ "Agda"; "Primitive" ] session.primitives);
  (* Agda's [AttributeKindNotEnabled]: erasure annotations need --erasure. *)
  (match Parse.first_erasure file with
  | Some token when not (Options.erasure e.options) ->
      raise
        (source_error path tokens token
           "[AttributeKindNotEnabled] The `@0` annotation is only accepted \
            with the --erasure option.")
  | Some _ | None -> ());
  Declaration_warnings.check e file;
  ignore (Declarations.declarations e (Context.empty ()) (Parse.preamble file));
  e.declared <- Session.Spellings.of_list [];
  let ctx =
    match Parse.header file with
    | Some (_, params) ->
        let mark = Core.meta_count e.core in
        let ctx =
          Telescopes.bind_parameters ~generalize:true ~infer_generalized:true
            ~patterns:true
            ~local:(Declarations.telescope_declaration e)
            e (Context.empty ()) params
        in
        (* A parameter written without a type, as [{o ℓ e}], may get its
           type from the body: what the telescope leaves open is due when
           the module ends, as for a module declared inside a file. *)
        Metas.finish_declaration ~defer:true e mark;
        let limit = Core.meta_count e.core in
        if limit > mark then
          e.deferred <- (-(mark + 2), mark, limit) :: e.deferred;
        ctx
    | None -> Context.empty ()
  in
  e.session.section_count <- e.session.section_count + 1;
  e.sections <- [ (e.session.section_count, ctx.Context.level) ];
  (* Agda's scope checker reports a clause without a signature before it
     type-checks any declaration of the file, so an error of an earlier
     declaration of this file gives way to it. The scope checker has by
     then checked the modules imported above the clause, whose errors stay
     first. The search runs only once the file has failed. *)
  (try ignore (Declarations.declarations e ctx (Parse.declarations file))
   with
   | Session.Error diagnostic as error
   when String.equal diagnostic.path e.path
   -> (
     match Declaration_warnings.clause_without_signature e file with
     | Some (clause : Parse.clause)
       when diagnostic.start < (Lex.token e.tokens clause.lhs.first).#start ->
         (* Name the clause as checking it in order would: an operator
            imported above can be its head. *)
         let head = clause.lhs.first in
         let name, head =
           match Patterns.lhs_root (Patterns.lhs e ctx clause) with
           | Some root -> root
           | None | (exception Session.Error _) -> (Session.text e head, head)
         in
         Session.fail e head ("missing type signature for " ^ name)
     | Some _ | None -> raise error));
  (match e.deferred with
  | [] -> ()
  | deferred ->
      e.deferred <- [];
      Metas.finish_declaration e (Core.meta_count e.core)
        ~also:(List.map (fun (_, first, last) -> (first, last)) deferred));
  (match e.pending with
  | (_, missing) :: _ ->
      Session.fail e missing ("missing definition of " ^ Session.text e missing)
  | [] -> ());
  (match e.coinductive_faces with
  | [] -> ()
  | (head, _) :: _ -> Session.fail e head "unchecked coinductive path boundary");
  Positivity.close ~force:true e;
  if
    e.instance_obligations <> []
    || !(e.size_domain_checks) <> []
    || List.exists Metas.needs_erasure_check e.obligations
  then (
    Metas.finish_declaration e (Core.meta_count e.core);
    match e.instance_obligations with
    | [] -> ()
    | _ -> raise (Core.Internal "unverified instances at module exit"));
  (* Agda's [applyFlagsToTCWarnings]: only the warnings that the final
     options enable are shown. *)
  List.iter
    (fun (token, id) -> Session.warn_named_use e token id)
    (List.rev e.deferred_usages);
  let mode = Options.warning_mode e.options in
  Hashtbl.replace e.session.module_sections e.qualifier e.sections;
  let exports = Scope.identify (Imports.retag 0 e.exports) e.qualifier in
  let exports = Session.declared_section e ctx ~prefix:0 exports in
  ( exports,
    e.options,
    List.rev e.warnings
    |> List.filter (fun (report : Warnings.report) ->
           Warnings.enabled mode report.warning) )

(* A module is checked with a view of its own, which starts with nothing and
   receives what its imports bring. *)
and check_module session ~load ~solve ~observe ~navigation ~root ~library ~path
    ~name tokens file =
  let outer = session.Session.view in
  let first = Core.global_count session.core in
  let view = Interface.view () in
  Interface.imported_globals view ~first:0 ~limit:first;
  let core = session.core in
  let before = Core.remaining_steps core in
  let pending = Core.postponed core in
  let origin = Core.origin core in
  (* The imported module shares the core but reduces sorts in its own mode. *)
  let level_universe = core.Core.level_universe in
  let omega_in_omega = core.omega_in_omega in
  let call_inference = core.call_inference in
  let rewriting = core.rewriting in
  core.rewriting <- Core.no_rewriting;
  let max_inversion_depth = core.max_inversion_depth in
  core.postponed <- [];
  Core.set_origin core 0;
  session.view <- view;
  let scope, options, warnings =
    Fun.protect
      (fun () ->
        let checked =
          check_source session ~load ~solve ~observe ~navigation ~root ~library
            ~path ~name tokens file
        in
        (match Core.postponed core with
        | [] -> ()
        | equation :: _ ->
            raise
              (source_error path tokens equation.Core.origin
                 "unsolved module equation"));
        checked)
      ~finally:(fun () ->
        session.view <- outer;
        core.postponed <- pending;
        core.level_universe <- level_universe;
        core.omega_in_omega <- omega_in_omega;
        (* After the check, the root module's rules stay in use. *)
        if not root then (
          core.call_inference <- call_inference;
          core.rewriting <- rewriting);
        core.max_inversion_depth <- max_inversion_depth;
        Core.set_origin core origin)
  in
  let steps = before - Core.remaining_steps core in
  if not root then
    Interface.imported_globals outer ~first ~limit:(Core.global_count core);
  Interface.spend outer steps;
  let id = session.interfaces in
  session.interfaces <- id + 1;
  Interface.finish ~loaded:session.loaded view ~id ~path
    ~source:(Lex.source tokens) ~scope ~options ~warnings ~steps

and load_module ~load ~solve ~observe ~navigation e token ~warning_token name =
  let session = e.Session.session in
  let import (interface : Session.entity Scope.t Interface.t) =
    (* Upstream skips this check for its always-available primitive
       modules. *)
    if name <> "Agda.Primitive.Cubical" then
      Option.iter (Session.fail e token)
        (Options.incompatible_import ~current:e.options
           ~imported:interface.options name);
    (match Interface.conflict session.Session.view interface with
    | Some builtin ->
        Session.fail e token
          ("duplicate binding for builtin " ^ builtin
         ^ " through the import of " ^ name)
    | None -> ());
    Session.happened e (Interface.Imported (name, interface));
    (* Cache the imported check before charging for this source occurrence. *)
    Option.iter (fun observe -> observe name session) observe;
    Option.iter (Session.warn_user e warning_token) interface.import_warning;
    if interface.undecided_usage_warning then
      Session.undecided e warning_token UserWarning;
    interface.scope
  in
  match Hashtbl.find_opt session.modules name with
  | Some (Session.Checked interface) -> import interface
  | Some Session.Checking ->
      Session.fail e token ("cyclic module dependency through " ^ name)
  | None -> (
      if String.equal name "Agda.Primitive" then (
        Option.iter (fun observe -> observe name session) observe;
        session.primitives)
      else
        match load name with
        | Missing -> Session.fail e token ("module not found: " ^ name)
        | Conflicting_sources (first, other) ->
            Session.fail e token
              (Printf.sprintf
                 "[AmbiguousTopLevelModuleName] ambiguous module name %s: %s \
                  and %s"
                 name first other)
        | Refused error -> raise (Import_failed error)
        | Loaded (path, source, library) ->
            Hashtbl.replace session.modules name Session.Checking;
            let tokens = Lex.scan_literate ~path source in
            (if Lex.has_errors tokens then
               let message =
                 match Lex.diagnostics tokens with
                 | { error = Lex.Invalid_literate; _ } :: _ ->
                     "invalid or missing literate Agda code block"
                 | _ -> "source contains lexical errors"
               in
               raise (source_error path tokens 0 message));
            let file =
              try Parse.parse tokens
              with Parse.Error { token; message } ->
                raise (source_error path tokens token message)
            in
            (match written_module_name file with
            | Some header ->
                let declared = Parse.name_text tokens header in
                if not (String.equal declared name) then
                  Session.fail e token
                    (Printf.sprintf "%s declares the module %s instead of %s"
                       path declared name)
            | None when Option.is_some (Lex.source_suffix path) ->
                let inferred = inferred_module_name path in
                check_inferred_module_name path tokens inferred;
                if not (String.equal inferred name) then
                  Session.fail e token
                    (Printf.sprintf
                       "%s has the inferred module name %s instead of %s" path
                       inferred name)
            | None -> ());
            let interface =
              try
                check_module session ~load ~solve ~observe:None ~navigation
                  ~root:false ~library ~path ~name tokens file
              with
              | Session.Duplicate_builtin builtin
              when e.root || not (Session.library_module e)
              ->
                Session.fail e token
                  ("duplicate binding for builtin " ^ builtin
                 ^ " through the import of " ^ name)
            in
            Hashtbl.replace session.modules name (Session.Checked interface);
            (* What the imported module defined belongs to no group of this
               one. *)
            if e.positivity_group = [] then
              e.positivity_start <- Core.global_count session.core;
            import interface)

(* An OPTIONS pragma before the header sets only the root's own options. Its
   imports are checked with their own options, and importing one compares
   them with the root's at the import itself. *)
let options_pragma tokens ({ decl; token } : Parse.declaration) =
  match decl with
  | Parse.Pragma -> (
      match Pragmas.pragma_words (Lex.text tokens token) with
      | "{-#" :: "OPTIONS" :: _ -> true
      | _ -> false)
  | _ -> false

(* The first declaration after the leading OPTIONS pragmas, if the session
   holds only imports when it is reached. An import written before the header
   comes before the module's parameters. One in the body comes after them, so
   the module must have none. *)
let leading_import file =
  let tokens = Parse.tokens file in
  let rec after_options = function
    | declaration :: rest when options_pragma tokens declaration ->
        after_options rest
    | rest -> rest
  in
  let first =
    match (after_options (Parse.preamble file), Parse.header file) with
    | declaration :: _, Some _ -> Some declaration
    | [], Some (_, []) -> List.nth_opt (Parse.declarations file) 0
    | _ -> None
  in
  match first with
  | Some { decl = Parse.Import { name; arguments = []; _ }; _ } ->
      let name = Parse.name_text tokens name in
      if String.equal name "Agda.Primitive" then None else Some name
  | _ -> None

(* The imports that an editor recheck can restore at once: the run of
   imports without module arguments that follows the OPTIONS pragmas at the
   start of the file, before any other declaration. The run continues from
   the preamble into the body of a module without parameters, whose header
   binds nothing, and a file without a header begins with its body. Each
   import of the run is observed in order, and after the last one the
   session holds only checked imports and what the root itself did up to
   there, which its first [tokens] tokens determine: they end with the last
   import's last significant token. *)
type import_prefix = { imports : string list; tokens : int }

let import_prefix file =
  let tokens = Parse.tokens file in
  let rec after_options = function
    | declaration :: rest when options_pragma tokens declaration ->
        after_options rest
    | rest -> rest
  in
  (* The leading imports and the declaration after them, if any. *)
  let rec imports names = function
    | [] -> (List.rev names, None)
    | ({ decl = Parse.Import { name; arguments = []; _ }; _ } :
        Parse.declaration)
      :: rest ->
        imports (Parse.name_text tokens name :: names) rest
    | declaration :: _ -> (List.rev names, Some declaration)
  in
  let names, next =
    match Parse.header file with
    | None -> imports [] (after_options (Parse.declarations file))
    | Some (_, parameters) -> (
        match
          (imports [] (after_options (Parse.preamble file)), parameters)
        with
        | (before, None), [] ->
            let after, next = imports [] (Parse.declarations file) in
            (before @ after, next)
        | (before, None), _ :: _ -> (
            match Parse.declarations file with
            | [] -> (before, None)
            | next :: _ -> (before, Some next))
        | prefix, _ -> prefix)
  in
  (* Up to the last significant token before the next declaration. *)
  let limit =
    match next with Some { token; _ } -> token | None -> Lex.count tokens
  in
  let rec last token =
    if token < 0 then 0
    else if Lex.is_trivia (Lex.kind tokens token) then last (token - 1)
    else token + 1
  in
  match names with
  | [] -> { imports = []; tokens = 0 }
  | _ :: _ -> { imports = names; tokens = last (limit - 1) }

(* The module A.B.C belongs in a file with stem A/B/C. Standard input
   and in-memory documents have no source suffix to match. *)
let matches_file_name ~path name =
  let rec matches path = function
    | [] -> true
    | component :: rest ->
        String.equal (Filename.basename path) component
        && matches (Filename.dirname path) rest
  in
  match Lex.source_suffix path with
  | None -> true
  | Some suffix ->
      matches
        (Filename.chop_suffix path suffix)
        (List.rev (String.split_on_char '.' name))

let check session ~load ?solve ?observe ?navigation ?(library = No_library)
    ~path (file : Parse.t) =
  let tokens = Parse.tokens file in
  let name = root_name ~path file in
  session.Session.debug_trace <- ([], 0);
  (match written_module_name file with
  | Some header when not (matches_file_name ~path name) ->
      raise
        (source_error path tokens header.first
           (Printf.sprintf "the module name %s does not match the file name %s"
              name path))
  | None when Option.is_some (Lex.source_suffix path) ->
      check_inferred_module_name path tokens name
  | Some _ | None -> ());
  Hashtbl.replace session.Session.modules name Session.Checking;
  let interface =
    check_module session ~load ~solve ~observe ~navigation ~root:true ~library
      ~path ~name tokens file
  in
  Hashtbl.replace session.modules name (Session.Checked interface);
  session.core.level_universe <- Options.level_universe interface.options;
  session.core.omega_in_omega <- Options.omega_in_omega interface.options;
  session.core.max_inversion_depth <-
    Options.inversion_max_depth interface.options;
  interface.warnings

(* What kind of definition a global is, for navigation and highlighting. *)
let global_kind (session : session) id =
  let global = Core.global session.Session.core id in
  if id = session.set_id then Navigation.Sort
  else if Session.Ids.mem session.macros id then Navigation.Macro
  else if
    Session.Ids.mem session.fields id || Session.Ids.mem session.field_names id
  then Navigation.Field
  else
    match global.Core.definition with
    | Core.Axiom -> Navigation.Postulate
    | Core.Function _ -> Navigation.Function
    | Core.Datatype info ->
        if info.Core.record then Navigation.Record else Navigation.Datatype
    | Core.Constructor _ -> Navigation.Constructor
    | Core.Primitive _ -> Navigation.Primitive

(* The kind of each recorded occurrence, without printing anything: what a
   highlighter needs after every check. A name is from the library when an
   embedded builtin module or the kernel declares it, and an occurrence is a
   declaration when it is the name's own site in the root module. *)
let highlights (session : session) (recorder : Resolutions.t) =
  let root_path =
    match recorder.Resolutions.root with
    | Some (_, _, path) -> path
    | None -> ""
  in
  let library (site : Navigation.site option) =
    match site with
    | Some site -> Option.is_some (Navigation.builtin_module ~path:site.path)
    | None -> true
  in
  let declaration start (site : Navigation.site option) =
    match site with
    | Some site -> site.site_start = start && String.equal site.path root_path
    | None -> false
  in
  let global start id =
    let site = Resolutions.Ints.find_opt recorder.sites id in
    (global_kind session id, library site, declaration start site)
  in
  Resolutions.Ints.fold
    (fun start (length, target) highlights ->
      let kind, library, declaration =
        match target with
        | Resolutions.Global id -> global start id
        | Resolutions.Constructors (id :: _) -> global start id
        | Resolutions.Constructors [] -> (Navigation.Constructor, false, false)
        | Resolutions.Local _ -> (Navigation.Variable, false, false)
        | Resolutions.Generalizable index ->
            ( Navigation.Generalizable,
              false,
              declaration start
                (Resolutions.Ints.find_opt recorder.generalizable_sites index)
            )
        | Resolutions.Module name ->
            let site = Hashtbl.find_opt recorder.module_sites name in
            (Navigation.Module, library site, declaration start site)
        | Resolutions.Sort _ -> (Navigation.Sort, true, false)
        | Resolutions.Literal _ -> (Navigation.Literal, false, false)
      in
      {
        Navigation.offset = start;
        width = length;
        role = kind;
        library;
        declaration;
      }
      :: highlights)
    recorder.uses []
  |> List.sort (fun (left : Navigation.highlight) right ->
         Int.compare left.offset right.offset)

(* The index of what the root module's names resolved to, with every symbol
   printed now: the index keeps no part of the session. Printing has its own
   step allowance, after which the checker's counters are restored, so
   building the index leaves the check's results as they were. Printed text
   is bounded per symbol and in all. *)
let navigation (session : session) (recorder : Resolutions.t) =
  let core = session.Session.core in
  let fuel = core.Core.fuel and depth = core.depth in
  let remaining = ref (4 * 1024 * 1024) in
  let truncated = ref recorder.Resolutions.truncated in
  let bounded text =
    let text =
      let limit = Utf8.prefix_length text ~limit:2048 in
      if limit = String.length text then text else String.sub text 0 limit ^ "…"
    in
    if String.length text > !remaining then (
      truncated := true;
      None)
    else (
      remaining := !remaining - String.length text;
      Some text)
  in
  let print names term =
    match
      Core.print
        ~meta_name:(fun meta -> Session.Ids.find_opt session.meta_names meta)
        core names term
    with
    | text -> bounded text
    | exception
        ( Core.Resource_exhausted _ | Core.Internal _ | Invalid_argument _
        | Not_found | Failure _ | Stack_overflow ) ->
        None
  in
  let module_of qualified =
    match String.rindex_opt qualified '.' with
    | Some dot when dot > 0 -> Some (String.sub qualified 0 dot)
    | _ -> None
  in
  let kind = global_kind session in
  (* A source without a header or a file has no module name of its own:
     its names are shown unqualified. *)
  let anonymous =
    match recorder.root with
    | Some (_, name, _) when String.length name > 0 && name.[0] = '<' ->
        Some (name ^ ".")
    | Some _ | None -> None
  in
  let shown qualified =
    match anonymous with
    | Some prefix when String.starts_with ~prefix qualified ->
        String.sub qualified (String.length prefix)
          (String.length qualified - String.length prefix)
    | Some prefix when String.equal prefix (qualified ^ ".") -> ""
    | Some _ | None -> qualified
  in
  let shown_module = function
    | Some name when Option.is_some anonymous && shown name = "" -> None
    | Some name -> Some (shown name)
    | None -> None
  in
  let globals = Resolutions.Ints.create 64 in
  let global id =
    match Resolutions.Ints.find_opt globals id with
    | Some symbol -> symbol
    | None ->
        let entry = Core.global core id in
        let site = Resolutions.Ints.find_opt recorder.sites id in
        let symbol =
          {
            Navigation.name = Core.short_name entry.Core.name;
            qualified = shown entry.name;
            kind = kind id;
            type_ =
              (* Read back the value, so that solved metavariables of the
                 signature show their solutions. *)
              (match Core.quote core 0 entry.type_value with
              | term -> print [] term
              | exception
                  ( Core.Resource_exhausted _ | Core.Internal _
                  | Invalid_argument _ | Not_found | Failure _ | Stack_overflow
                    ) ->
                  print [] entry.type_);
            module_name =
              shown_module
                (match site with
                | Some site -> Some site.Navigation.site_module
                | None -> module_of entry.name);
            builtins =
              Option.value
                (Resolutions.Ints.find_opt recorder.builtins id)
                ~default:[];
            site;
          }
        in
        Resolutions.Ints.replace globals id symbol;
        symbol
  in
  let root_module =
    match recorder.root with
    | Some (_, name, _) -> shown_module (Some name)
    | None -> None
  in
  let written start length =
    match recorder.root with
    | Some (tokens, _, _) ->
        Option.value ~default:""
          (Source.slice (Lex.source tokens) ~start ~length)
    | None -> ""
  in
  (* Uses of one binder in one context share the printed type. *)
  let local_types = Resolutions.Ints.create 64 in
  let local_type site (local : Resolutions.local) =
    let key =
      match site with Some site -> site.Navigation.site_start | None -> -1
    in
    let known =
      Option.value (Resolutions.Ints.find_opt local_types key) ~default:[]
    in
    match
      List.find_opt
        (fun ((other : Resolutions.local), _) ->
          other.type_ == local.type_
          && other.binders == local.binders
          && other.level = local.level)
        known
    with
    | Some (_, text) -> text
    | None ->
        let text =
          match Core.quote core local.level local.type_ with
          | term ->
              print
                (List.map
                   (fun (binder : Core.binder) -> binder.Core.name)
                   local.binders)
                term
          | exception
              ( Core.Resource_exhausted _ | Core.Internal _ | Invalid_argument _
              | Not_found | Failure _ | Stack_overflow ) ->
              None
        in
        (* Keep a few recent contexts per binder, so the search is short. *)
        let recent = List.filteri (fun index _ -> index < 7) known in
        Resolutions.Ints.replace local_types key ((local, text) :: recent);
        text
  in
  let binders =
    Resolutions.binder_sites recorder
      (Resolutions.Ints.fold
         (fun start (_, target) uses ->
           match target with
           | Resolutions.Local local -> (start, local.name) :: uses
           | _ -> uses)
         recorder.uses [])
  in
  let symbol start length = function
    | Resolutions.Global id -> global id
    | Resolutions.Constructors ids ->
        let candidates = List.map global ids in
        let first = List.hd candidates in
        {
          first with
          Navigation.type_ = None;
          qualified =
            String.concat " or "
              (List.map
                 (fun (symbol : Navigation.symbol) -> symbol.qualified)
                 candidates);
        }
    | Resolutions.Local local ->
        let site = Resolutions.Ints.find_opt binders start in
        {
          Navigation.name = local.name;
          qualified = local.name;
          kind = Navigation.Variable;
          type_ = local_type site local;
          module_name = root_module;
          builtins = [];
          site;
        }
    | Resolutions.Generalizable index ->
        let variable = session.Session.generalizables.(index) in
        let type_ =
          let tokens = variable.Session.variable_tokens in
          let first = Lex.token tokens variable.variable_type.first
          and last = Lex.token tokens variable.variable_type.last in
          Option.bind
            (Source.slice (Lex.source tokens) ~start:first.#start
               ~length:(last.#start + last.#length - first.#start))
            bounded
        in
        let site =
          Resolutions.Ints.find_opt recorder.generalizable_sites index
        in
        {
          Navigation.name = variable.variable;
          qualified = variable.variable;
          kind = Navigation.Generalizable;
          type_;
          module_name =
            Option.map (fun site -> site.Navigation.site_module) site;
          builtins = [];
          site;
        }
    | Resolutions.Module name ->
        {
          Navigation.name = Core.short_name name;
          qualified = name;
          kind = Navigation.Module;
          type_ = None;
          module_name = Some name;
          builtins = [];
          site = Hashtbl.find_opt recorder.module_sites name;
        }
    | Resolutions.Sort name ->
        {
          Navigation.name;
          qualified = "Agda.Primitive." ^ name;
          kind = Navigation.Sort;
          type_ = None;
          module_name = Some "Agda.Primitive";
          builtins = [];
          site = None;
        }
    | Resolutions.Literal (builtin, id) ->
        let type_symbol = global id in
        {
          Navigation.name = written start length;
          qualified = "";
          kind = Navigation.Literal;
          type_ = Some type_symbol.name;
          module_name = type_symbol.module_name;
          builtins = [ builtin ];
          site = type_symbol.site;
        }
  in
  core.fuel <- 1_000_000;
  let occurrences =
    Fun.protect
      ~finally:(fun () ->
        core.fuel <- fuel;
        core.depth <- depth)
      (fun () ->
        Resolutions.Ints.fold
          (fun start (length, target) occurrences ->
            { Navigation.start; length; symbol = symbol start length target }
            :: occurrences)
          recorder.uses [])
  in
  let source_length =
    match recorder.root with
    | Some (tokens, _, _) -> Source.length (Lex.source tokens)
    | None -> 0
  in
  Navigation.build ~source_length ~truncated:!truncated occurrences
