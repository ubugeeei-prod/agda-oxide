open Core
open Context
open Session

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
  Scope.add scope name (Scope.entry (Sort_name universe) Mixfix.default_fixity)

let add_set set_id scope =
  let set = Scope.entry (Sort_name Set_name) Mixfix.default_fixity in
  Scope.add scope "Set" { set with quoted = [ Defined_name set_id ] }

let primitive_module set_id =
  let add scope name entity fixity =
    Scope.add scope name (Scope.entry entity fixity)
  in
  let scope =
    Scope.empty () |> add_set set_id
    |> add_sort "Setω" Omega_name
    |> add_sort "SSet" Strict_name
    |> add_sort "SSetω" Strict_omega_name
  in
  let scope =
    scope |> add_sort "Prop" Prop_name |> add_sort "Propω" Prop_omega_name
  in
  let scope =
    add scope "Level" (global_entity Core.level_type 0 0) Mixfix.default_fixity
  in
  let scope =
    add scope "LevelUniv" (Sort_name Level_universe_name) Mixfix.default_fixity
  in
  let scope =
    add scope "lzero" (global_entity Core.level_zero 0 0) Mixfix.default_fixity
  in
  let scope =
    add scope "lsuc" (global_entity Core.level_suc 0 0) Mixfix.default_fixity
  in
  add scope "_⊔_"
    (global_entity Core.level_max 0 0)
    { Mixfix.associativity = Mixfix.Left; level = 6.0 }

(* The core reserves entries through [erased]. Set follows them before
   the first definition from a source file. *)
let first_definition = Core.erased + 2

let session ?eval_mode ?max_steps ?max_depth ?(safe = false) () =
  let core = Core.create ?eval_mode ?max_steps ?max_depth () in
  (* Agda's PrimitiveSort has a stable QName and a type even though
     ordinary sort applications elaborate directly to Sort. *)
  let set_id =
    let type_ = Sort (Universe (App (Def level_suc, Def level_zero))) in
    let set = VSort (VUniverse zero_level) in
    Core.add_global core ~name:"Agda.Primitive.Set" ~type_
      ~type_value:(VSort (VUniverse (Operators.closed_level 1)))
      (Function { tree = None; constant = Some set; builtin = None })
  in
  assert (Core.global_count core = first_definition);
  {
    core;
    set_id;
    default_options = (if safe then Options.safe_defaults else Options.default);
    primitives = primitive_module set_id;
    modules = Hashtbl.create 64;
    loaded = Interface.view ();
    view = Interface.view ();
    interfaces = 0;
    generalizables = [||];
    generalizable_count = 0;
    definitions = 0;
    next_synonym_warning_id = -1;
    section_count = 0;
    next_copied_name = 0;
    irrelevant = Ids.create 16;
    macros = Ids.create 4;
    erased = Ids.create 16;
    generalized = Ids.create 16;
    kept_types = Ids.create 16;
    literal_names = Ids.create 4;
    fields = Ids.create 64;
    module_parameters = Ids.create 64;
    applied_records = Ids.create 8;
    applied_copies = [||];
    field_names = Ids.create 64;
    field_origins = Ids.create 16;
    not_projection_like = Ids.create 8;
    field_scoped = Ids.create 8;
    bound_copies = Ids.create 8;
    section_types = Ids.create 8;
    datatype_sections = Ids.create 64;
    module_sections = Hashtbl.create 64;
    inline = Ids.create 16;
    let_values = Ids.create 8;
    overlap = Ids.create 8;
    unmatchable = Ids.create 8;
    higher_inductive = Ids.create 8;
    seals = Ids.create 16;
    unfoldings = Ids.create 8;
    instance_terms = Ids.create 16;
    meta_names = Ids.create 16;
    instance_projections = Ids.create 4;
    instance_prefixes = Ids.create 64;
    copattern_fields = Ids.create 8;
    shown = [];
    bound_generalized = [];
    coinductive = Ids.create 8;
    guarding_projections = Ids.create 8;
    eta_refused = Ids.create 8;
    inductive_records = Ids.create 8;
    polarities = Ids.create 8;
    occurrences = Ids.create 64;
    open_sorts = Ids.create 8;
  }

(* Definitions of the checked file itself, without its imports. *)
let definitions session = session.definitions

(* Goals, as seen by a proof search. *)
let goal_names goal = goal.goal_ctx.names

let goal_visibility goal =
  match Core.force goal.goal_core goal.goal_type with
  | VPi (binder, _, _) -> Some binder.visibility
  | _ -> None

let goal_accepts goal index =
  index >= 0
  && index < goal.goal_ctx.level
  && Core.convertible goal.goal_core goal.goal_ctx.level
       (List.nth goal.goal_ctx.types index)
       goal.goal_type

let goal_enter goal name =
  match Core.force goal.goal_core goal.goal_type with
  | VPi (binder, domain, closure) ->
      let ctx = goal.goal_ctx in
      {
        goal with
        goal_ctx =
          Context.bind goal.goal_core ctx name { binder with name } domain;
        goal_type =
          Core.instantiate goal.goal_core closure (VRigid (ctx.level, []));
      }
  | _ -> invalid_arg "Elab.goal_enter: the goal is not a function type"

let core (session : session) = session.core

(* A definition with what it withholds outside its scope. *)
let withheld_definition (session : session) id =
  let global = Core.global session.core id in
  match (global.definition, Ids.find_opt session.seals id) with
  | Function fn, Some seal when global.sealed ->
      Function { fn with tree = seal.withheld }
  | Datatype info, Some seal when global.sealed ->
      Datatype { info with eta = seal.eta }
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
end = struct
  type t = { image : string; steps : int }

  type serial =
    | Encoded of t
    | Forked of { state : session; steps : int; large : bool }

  let fork (state : session) ~fuel =
    {
      core = Core.fork state.core ~fuel;
      default_options = state.default_options;
      primitives = state.primitives;
      set_id = state.set_id;
      modules = Hashtbl.copy state.modules;
      loaded = Interface.fork state.loaded;
      view = Interface.view ();
      interfaces = state.interfaces;
      generalizables = Array.copy state.generalizables;
      generalizable_count = state.generalizable_count;
      definitions = state.definitions;
      next_synonym_warning_id = state.next_synonym_warning_id;
      section_count = state.section_count;
      next_copied_name = state.next_copied_name;
      literal_names = Ids.copy state.literal_names;
      irrelevant = Ids.copy state.irrelevant;
      macros = Ids.copy state.macros;
      erased = Ids.copy state.erased;
      fields = Ids.copy state.fields;
      module_parameters = Ids.copy state.module_parameters;
      applied_records = Ids.copy state.applied_records;
      applied_copies = Array.copy state.applied_copies;
      field_names = Ids.copy state.field_names;
      field_origins = Ids.copy state.field_origins;
      not_projection_like = Ids.copy state.not_projection_like;
      field_scoped = Ids.copy state.field_scoped;
      bound_copies = Ids.copy state.bound_copies;
      section_types = Ids.copy state.section_types;
      datatype_sections = Ids.copy state.datatype_sections;
      module_sections = Hashtbl.copy state.module_sections;
      inline = Ids.copy state.inline;
      let_values = Ids.copy state.let_values;
      overlap = Ids.copy state.overlap;
      unmatchable = Ids.copy state.unmatchable;
      higher_inductive = Ids.copy state.higher_inductive;
      coinductive = Ids.copy state.coinductive;
      guarding_projections = Ids.copy state.guarding_projections;
      eta_refused = Ids.copy state.eta_refused;
      inductive_records = Ids.copy state.inductive_records;
      polarities = Ids.copy state.polarities;
      occurrences = Ids.copy state.occurrences;
      open_sorts = Ids.copy state.open_sorts;
      kept_types = Ids.copy state.kept_types;
      generalized = Ids.copy state.generalized;
      seals = Ids.copy state.seals;
      unfoldings = Ids.copy state.unfoldings;
      instance_terms = Ids.copy state.instance_terms;
      meta_names = Ids.copy state.meta_names;
      instance_projections = Ids.copy state.instance_projections;
      instance_prefixes = Ids.copy state.instance_prefixes;
      copattern_fields = Ids.copy state.copattern_fields;
      shown = state.shown;
      bound_generalized = [];
    }

  let capture_with (session : session) ~max_steps capture =
    let steps = max_steps - Core.remaining_steps session.core in
    if
      session.core.depth <> 0
      || session.core.postponed <> []
      || Option.is_some session.core.solution_trail
      || session.core.preserved_meta_scopes <> []
      || Option.is_some session.core.operand_capture
      || session.definitions <> 0 || steps < 1_024
    then None
    else
      try
        let modules = Hashtbl.copy session.modules in
        Hashtbl.filter_map_inplace
          (fun _ -> function
            | Checking -> None
            | Checked _ as state -> Some state)
          modules;
        let saved : session =
          { session with modules; view = Interface.view () }
        in
        Some (capture saved steps)
      with Failure _ | Invalid_argument _ | Out_of_memory | Stack_overflow ->
        None

  let encode (state : session) limit finish =
    let state =
      {
        state with
        core =
          {
            state.core with
            evaluation = Core.fresh_evaluation_cache state.core.evaluation;
            scope = Core.evaluation_scope ();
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
      (fun variable -> List.for_all Lazy.is_val variable.variable_telescope)
      state.generalizables

  let capture_serial session ~max_steps ~allow_large =
    capture_with session ~max_steps (fun state steps ->
        let entries =
          Core.global_count state.core + Core.meta_count state.core
        in
        let large = steps > 65_536 || entries > 4_096 in
        let fits =
          (not large) || (allow_large && steps <= 524_288 && entries <= 65_536)
        in
        if fits && ready_to_share state then
          Forked { state = fork state ~fuel:state.core.fuel; steps; large }
        else Encoded (encoded state steps))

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
          session.core.fuel <- max_steps - snapshot.steps;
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
let rec check_source session ~load ~solve ~observe ~root ~library ~path ~name
    tokens (file : Parse.t) =
  let hooks =
    {
      local_block_term =
        (fun e ctx declarations continue ->
          Declarations.local_block ~shadowing:true ~defer_types:true e ctx
            declarations continue);
      local_block =
        (fun e ctx declarations continue ->
          Declarations.local_block ~shadowing:false ~defer_types:true e ctx
            declarations continue);
      named_where = Declarations.named_where;
      extended_lambda = Declarations.extended_lambda;
      unquote = Metaprograms.unquote;
      run_tactic = Metaprograms.run_tactic;
      macro = Metaprograms.macro;
      with_abstraction = Auxiliary.with_;
      rewriting = Auxiliary.rewrite;
      load = load_module ~load ~solve ~observe;
      solve;
      generalize = Generalization.instance;
      capture_signature = Generalization.capture_signature;
      resolve_constructor = Expression.resolve_constructor;
      force_lambda = Expression.force_lambda;
      resolve_instance = Instances.resolve_obligation;
      expand_projected = Metas.expand_projected;
      syntax = Declarations.syntax;
    }
  in
  let e =
    {
      session;
      hooks;
      core = session.core;
      path;
      tokens;
      has_imports_or_pragmas = file.has_imports_or_pragmas;
      scope = Scope.empty ();
      exports = Scope.empty ();
      file_scope = true;
      file_aliases = Scope.no_names ();
      fixities = Scope.no_names ();
      polarity_pragmas = Scope.no_names ();
      delayed_syntax = [];
      field_notations = [];
      pending = [];
      active_copatterns = [];
      group = [];
      coinductive_faces = [];
      defined = [];
      declared = Spellings.of_list [];
      private_ = false;
      options = session.default_options;
      leading_options = [];
      warnings = [];
      user_warning_sites = None;
      deferred_usages = [];
      qualifier = name;
      sections = [];
      fixed_constructors = Hashtbl.create 8;
      nesting = 0;
      auxiliaries = 0;
      with_parents = Ids.create 8;
      point_split = None;
      obligations = [];
      size_constraints = ref [];
      size_domain_checks = ref [];
      constructor_obligations = [];
      scoped_instances = [];
      instance_obligations = [];
      instance_postponing = 0;
      instance_block = None;
      instance_declared = [];
      unquoted = [];
      generated = Generated.of_list [];
      macro_block = None;
      erasing = 0;
      compile_time = 0;
      irrelevant_body = false;
      deferred = [];
      postponed_definitions = None;
      clause_modules = [];
      clause_mode = Complete;
      defer_local_types = false;
      headers = [];
      positivity_start = Core.global_count session.core;
      positivity_group = [];
      positivity_hold = 0;
      shadowing = false;
      let_outer = Scope.empty ();
      field_record = None;
      sorts_unused = false;
      generalizing = None;
      first_tokens = [||];
      infix_pairs = [];
      sealing = Transparent;
      unfolding = concrete;
      root;
    }
  in
  Pragmas.file_options e ~library
    (match Parse.header file with
    | Some _ -> Parse.preamble file
    | None -> Parse.declarations file);
  e.core.level_universe <- Options.level_universe e.options;
  update_call_inference e;
  e.core.max_inversion_depth <- Options.inversion_max_depth e.options;
  (if Options.import_sorts e.options then
     (* The implicit open gives access to the full qualified module and only
       opens [Set], under --prop [Prop], and under --two-level [SSet]. *)
     let scope = add_set session.set_id e.scope in
     let scope =
       if Options.prop e.options then add_sort "Prop" Prop_name scope else scope
     in
     let scope =
       if Options.two_level e.options then add_sort "SSet" Strict_name scope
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
  e.declared <- Spellings.of_list [];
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
  e.sections <- [ (e.session.section_count, ctx.level) ];
  ignore (Declarations.declarations e ctx (Parse.declarations file));
  (match e.deferred with
  | [] -> ()
  | deferred ->
      e.deferred <- [];
      Metas.finish_declaration e (Core.meta_count e.core)
        ~also:(List.map (fun (_, first, last) -> (first, last)) deferred));
  (match e.pending with
  | (_, missing) :: _ ->
      fail e missing ("missing definition of " ^ text e missing)
  | [] -> ());
  (match e.coinductive_faces with
  | [] -> ()
  | (head, _) :: _ -> fail e head "unchecked coinductive path boundary");
  Positivity.close ~force:true e;
  if
    e.instance_obligations <> []
    || !(e.size_domain_checks) <> []
    || List.exists Metas.needs_erasure_check e.obligations
  then (
    Metas.finish_declaration e (Core.meta_count e.core);
    match e.instance_obligations with
    | [] -> ()
    | _ -> raise (Internal "unverified instances at module exit"));
  (* Agda's [applyFlagsToTCWarnings]: only the warnings that the final
     options enable are shown. *)
  List.iter
    (fun (token, id) -> warn_named_use e token id)
    (List.rev e.deferred_usages);
  let mode = Options.warning_mode e.options in
  Hashtbl.replace e.session.module_sections e.qualifier e.sections;
  let exports = Scope.identify (Imports.retag 0 e.exports) e.qualifier in
  let exports = declared_section e ctx ~prefix:0 exports in
  ( exports,
    e.options,
    List.rev e.warnings
    |> List.filter (fun (report : Warnings.report) ->
           Warnings.enabled mode report.warning) )

(* A module is checked with a view of its own, which starts with nothing and
   receives what its imports bring. *)
and check_module session ~load ~solve ~observe ~root ~library ~path ~name tokens
    file =
  let outer = session.view in
  let first = Core.global_count session.core in
  let view = Interface.view () in
  Interface.imported_globals view ~first:0 ~limit:first;
  let core = session.core in
  let before = Core.remaining_steps core in
  let pending = Core.postponed core in
  let origin = Core.origin core in
  (* The imported module shares the core but reduces sorts in its own mode. *)
  let level_universe = core.level_universe in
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
          check_source session ~load ~solve ~observe ~root ~library ~path ~name
            tokens file
        in
        (match Core.postponed core with
        | [] -> ()
        | equation :: _ ->
            raise
              (source_error path tokens equation.origin
                 "unsolved module equation"));
        checked)
      ~finally:(fun () ->
        session.view <- outer;
        core.postponed <- pending;
        core.level_universe <- level_universe;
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

and load_module ~load ~solve ~observe e token ~warning_token name =
  let session = e.session in
  let import (interface : entity Scope.t Interface.t) =
    (* Upstream skips this check for its always-available primitive
       modules. *)
    if name <> "Agda.Primitive.Cubical" then
      Option.iter (fail e token)
        (Options.incompatible_import ~current:e.options
           ~imported:interface.options name);
    (match Interface.conflict session.view interface with
    | Some builtin ->
        fail e token
          ("duplicate binding for builtin " ^ builtin
         ^ " through the import of " ^ name)
    | None -> ());
    happened e (Interface.Imported (name, interface));
    (* Cache the imported check before charging for this source occurrence. *)
    Option.iter (fun observe -> observe name session) observe;
    Option.iter (warn_user e warning_token) interface.import_warning;
    if interface.undecided_usage_warning then
      undecided e warning_token UserWarning;
    interface.scope
  in
  match Hashtbl.find_opt session.modules name with
  | Some (Checked interface) -> import interface
  | Some Checking -> fail e token ("cyclic module dependency through " ^ name)
  | None -> (
      if String.equal name "Agda.Primitive" then (
        Option.iter (fun observe -> observe name session) observe;
        session.primitives)
      else
        match load name with
        | Missing -> fail e token ("module not found: " ^ name)
        | Conflicting_sources (first, other) ->
            fail e token
              (Printf.sprintf
                 "[AmbiguousTopLevelModuleName] ambiguous module name %s: %s \
                  and %s"
                 name first other)
        | Refused error -> raise (Import_failed error)
        | Loaded (path, source, library) ->
            Hashtbl.replace session.modules name Checking;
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
                  fail e token
                    (Printf.sprintf "%s declares the module %s instead of %s"
                       path declared name)
            | None when Option.is_some (Lex.source_suffix path) ->
                let inferred = inferred_module_name path in
                check_inferred_module_name path tokens inferred;
                if not (String.equal inferred name) then
                  fail e token
                    (Printf.sprintf
                       "%s has the inferred module name %s instead of %s" path
                       inferred name)
            | None -> ());
            let interface =
              try
                check_module session ~load ~solve ~observe:None ~root:false
                  ~library ~path ~name tokens file
              with
              | Duplicate_builtin builtin
              when e.root || not (library_module e)
              ->
                fail e token
                  ("duplicate binding for builtin " ^ builtin
                 ^ " through the import of " ^ name)
            in
            Hashtbl.replace session.modules name (Checked interface);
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

let check session ~load ?solve ?observe ?(library = No_library) ~path
    (file : Parse.t) =
  let tokens = Parse.tokens file in
  let name = root_name ~path file in
  (match written_module_name file with
  | Some header when not (matches_file_name ~path name) ->
      raise
        (source_error path tokens header.first
           (Printf.sprintf "the module name %s does not match the file name %s"
              name path))
  | None when Option.is_some (Lex.source_suffix path) ->
      check_inferred_module_name path tokens name
  | Some _ | None -> ());
  Hashtbl.replace session.modules name Checking;
  let interface =
    check_module session ~load ~solve ~observe ~root:true ~library ~path ~name
      tokens file
  in
  Hashtbl.replace session.modules name (Checked interface);
  session.core.level_universe <- Options.level_universe interface.options;
  session.core.max_inversion_depth <-
    Options.inversion_max_depth interface.options;
  interface.warnings
