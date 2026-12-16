include Elab_session

let source_diagnostic path tokens token message =
  let position = Lex.token tokens token in
  {
    path;
    source = Lex.source tokens;
    start = position.#start;
    length = position.#length;
    line = position.#line;
    column = position.#column;
    message;
  }

let source_error path tokens token message =
  Error (source_diagnostic path tokens token message)

let exhausted_import path tokens origin resource =
  let token = if origin >= 0 && origin < Lex.count tokens then origin else 0 in
  Import_exhausted (resource, source_diagnostic path tokens token "")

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

(* Selecting a name for export does not use it as a term. The interface
   still carries usage warnings to downstream clients. Module arguments,
   parameters and even a single other declaration can contain a use. *)
let imports_only file =
  match Parse.header file with
  | Some (_, []) ->
      List.for_all
        (fun (declaration : Parse.declaration) ->
          match declaration.decl with
          | Import { arguments = []; _ } -> true
          | _ -> false)
        (Parse.declarations file)
      && List.for_all (options_pragma (Parse.tokens file)) (Parse.preamble file)
  | _ -> false

(* Check one module in a fresh state. The state carries the stages that
   earlier stages reach indirectly: local blocks, pattern-matching lambdas,
   with and rewrite, and loading of imported modules. *)
let rec check_source session ~load ~solve ~interact ~observe ~navigation ~root
    ~library ~path ~name tokens (file : Parse.t) =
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
      Session.load =
        load_module ~load ~solve ~observe ~navigation
          ~imports_only:(imports_only file);
      Session.solve;
      Session.interact;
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
      Session.positivity_start = Term.global_count session.core;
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
  Pragmas.file_options e ~library file;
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
  let module DeclWarnings = Declaration_warnings in
  DeclWarnings.check e file;
  ignore (Declarations.declarations e (Context.empty ()) (Parse.preamble file));
  e.declared <- Session.Spellings.of_list [];
  let ctx =
    match Parse.header file with
    | Some (_, params) ->
        let mark = Term.meta_count e.core in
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
        let limit = Term.meta_count e.core in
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
     match DeclWarnings.clause_without_signature e file with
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
      Metas.finish_declaration e (Term.meta_count e.core)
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
    Metas.finish_declaration e (Term.meta_count e.core);
    match e.instance_obligations with
    | [] -> ()
    | _ -> raise (Term.Internal "unverified instances at module exit"));
  (* Agda's [applyFlagsToTCWarnings]: only the warnings that the final
     options enable are shown. *)
  List.iter
    (fun (token, id) -> Session.warn_named_use e token id)
    (List.rev e.deferred_usages);
  Pragmas.finish_usage_warnings e;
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
   receives what its imports bring. It also gets a step budget of its own:
   what its imports spend is not charged to it, and what it spends is not
   charged to its importer. *)
and check_module session ~load ~solve ~interact ~observe ~navigation ~root
    ~library ~path ~name tokens file =
  let outer = session.Session.view in
  let first = Term.global_count session.core in
  let view = Interface.view () in
  Interface.imported_globals view ~first:0 ~limit:first;
  let core = session.core in
  let before = Term.remaining_steps core in
  core.fuel <- core.max_steps;
  let pending = Term.postponed core in
  let origin = Term.origin core in
  (* The imported module shares the core but reduces sorts in its own mode. *)
  let level_universe = core.Term.level_universe in
  let omega_in_omega = core.omega_in_omega in
  let call_inference = core.call_inference in
  let rewriting = core.rewriting in
  core.rewriting <- Term.no_rewriting;
  let max_inversion_depth = core.max_inversion_depth in
  core.postponed <- [];
  Term.set_origin core 0;
  session.view <- view;
  let scope, options, warnings =
    Fun.protect
      (fun () ->
        let checked =
          try
            check_source session ~load ~solve ~interact ~observe ~navigation
              ~root ~library ~path ~name tokens file
          with Term.Resource_exhausted resource when not root ->
            (* Name the import that ran out, at the last position its check
               recorded, rather than the importer. *)
            raise (exhausted_import path tokens (Term.origin core) resource)
        in
        (match Term.postponed core with
        | [] -> ()
        | equation :: _ ->
            raise
              (source_error path tokens equation.Term.origin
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
        Term.set_origin core origin)
  in
  let steps = core.max_steps - Term.remaining_steps core in
  (* The importer continues with what it had left. An exhausted import does
     not return here, so its importer fails too. *)
  if not root then (
    core.fuel <- before;
    Interface.imported_globals outer ~first ~limit:(Term.global_count core));
  let id = session.interfaces in
  session.interfaces <- id + 1;
  Interface.finish ~loaded:session.loaded view ~id ~path
    ~source:(Lex.source tokens) ~scope ~options ~warnings ~steps

and load_module ~load ~solve ~observe ~navigation ~imports_only e token
    ~warning_token name =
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
    (* An open import's selection leaves the full qualified scope
       available. A written mention could also introduce a new alias,
       so invalidate the spelling for clients even in a pure re-export. *)
    if Pragmas.possible_usage_warning e interface.usage then (
      Interface.note_usage_warning session.view None;
      if not imports_only then Session.undecided e warning_token UserWarning);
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
                check_module session ~load ~solve ~interact:None ~observe:None
                  ~navigation ~root:false ~library ~path ~name tokens file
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
              e.positivity_start <- Term.global_count session.core;
            import interface)
