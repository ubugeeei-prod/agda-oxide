let apply_module, fresh_module = Declaration_modules.(apply_module, fresh_module)

let ignore_anonymous, syntax, face_systems =
  Declaration_order.(ignore_anonymous, syntax, face_systems)

let interleave, later_syntax, declare_local_lambda =
  Declaration_order.(interleave, later_syntax, declare_local_lambda)

type frame = Declaration_order.frame = {
  outer_fixities : Mixfix.fixity Session.Names.t;
  outer_polarities : Session.occurrence list Session.Names.t;
  outer_delayed : Session.delayed_syntax list;
  outer_postponed : Session.postponed_definition list option;
  queued : Session.delayed_syntax list;
  frame_ctx : Session.ctx;
  frame_hidden : string list;
}

let rec declarations_hiding ?(keyword = false) ?(postulate_mode = `Ordinary)
    ?before_retry e ctx (list : Parse.declaration list) (on_anonymous @ local) =
  Declaration_order.check ~declare_one ~keyword ~postulate_mode ~before_retry e
    ctx list on_anonymous

and declarations e ctx list =
  fst (declarations_hiding e ctx list ignore_anonymous)

(* A module's own declarations, seen between any two of them by [boundary]
   or continued from one by [resume]. *)
and top_level ?boundary ?resume e ctx list =
  fst
    (Declaration_order.check ~declare_one ~keyword:false
       ~postulate_mode:`Ordinary ~before_retry:None ?boundary ?resume e ctx list
       ignore_anonymous)

and declare_one ?(postulate_mode = `Ordinary) ?before_final_clauses e ctx
    (declaration : Parse.declaration) =
  let module Blocks = Declaration_blocks in
  let module Modules = Declaration_modules in
  let token = declaration.token in
  match declaration.decl with
  | Parse.Clause _ -> raise (Term.Internal "clauses are grouped by the caller")
  | Parse.Fixity _ -> ()
  | Parse.Pragma -> Pragmas.pragma e ctx token
  | Parse.Unquote { kind; names; value } ->
      Metaprograms.declarations ?before_final_clauses e ctx token kind names
        value
  | Parse.Unfolding _ ->
      Session.fail e token
        "Unfolding declarations can only appear as the first declaration \
         immediately after `opaque`."
  | Parse.Signature { names; type_; irrelevant; visibility; erasure; tactic } ->
      Definitions.refuse_tactic e tactic;
      if visibility <> Parse.Explicit then
        Session.fail e token "only record fields can be declared hidden";
      let declared = Definitions.register_definition e ctx token in
      List.iter
        (fun name ->
          Definitions.declare_signature ~irrelevant
            ~erased:(Option.is_some erasure) ~declared e ctx ~postulate:false
            name type_)
        names
  | Parse.Block (kind, inner) -> (
      match kind with
      | Parse.Postulate ->
          forbid_postulates e token;
          postulates e ctx postulate_mode inner
      | Parse.Primitive -> Blocks.primitives e ctx token inner
      | Parse.Variable -> Blocks.variables e ctx inner
      | Parse.Private ->
          let private_ = e.private_ in
          e.private_ <- true;
          ignore (declarations_in_block e ctx inner);
          e.private_ <- private_
      | Parse.Mutual -> mutual e ctx inner
      | Parse.Interleaved -> (
          if e.pending <> [] then
            Session.fail e token
              "an interleaved mutual block cannot complete an earlier signature";
          ignore (declarations_in_block e ctx (interleave e inner));
          match e.pending with
          | [] -> ()
          | (_, missing) :: _ ->
              Session.fail e missing
                ("missing definition of " ^ Session.text e missing))
      | Parse.Macro -> macros e ctx inner
      | Parse.Overlap ->
          Session.unsupported e token "overlapping instance fields"
      | Parse.Abstract ->
          sealed_block e Session.Sealing_abstract (fun () ->
              ignore (declarations_in_block e ctx inner))
      | Parse.Opaque ->
          let rec clauses names (inner : Parse.declaration list) =
            match inner with
            | { decl = Parse.Unfolding more; _ } :: rest ->
                clauses (names @ more) rest
            | rest -> (names, rest)
          in
          let names, inner = clauses [] inner in
          let block = opaque_block e ctx names in
          sealed_block e (Session.Sealing_opaque block) (fun () ->
              ignore (declarations_in_block e ctx inner))
      | Parse.Instance_block -> instances e ctx token inner
      | Parse.Field ->
          Session.fail e token "a field block belongs in a record declaration")
  | (Parse.Data _ | Parse.Record _)
    when e.sealing = Session.Sealing_abstract && not e.unfolding.abstract ->
      (* Like upstream, an abstract datatype is checked where abstract
         definitions unfold, its signature included. *)
      Session.with_unfolding e { Session.concrete with Session.abstract = true }
        (fun () -> declare_one e ctx declaration)
  | Parse.Data { erasure; name; signature; _ }
  | Parse.Record { erasure; name; signature; _ }
    when e.compile_time = 0
         && (Option.is_some erasure
            || signature = None
               && Option.fold ~none:false
                    ~some:(Session.Ids.mem e.session.erased)
                    (Datatypes.existing_datatype e name)) ->
      (* A separate body inherits its header's quantity. *)
      Session.erased_position e true (fun () -> declare_one e ctx declaration)
  | Parse.Data { name; params; signature; constructors; _ } ->
      if Option.is_some constructors then fresh_module e name;
      Datatypes.data e ctx token name params signature constructors
  | Parse.Record { name; params; signature; body; _ } ->
      if Option.is_some body then fresh_module e name;
      Records.record
        ~body:(fun over ~prepare qualifier list ->
          (* A later record method can determine an earlier method's type. *)
          let mark = Term.meta_count e.core in
          enclosed e ~outer:ctx.level ~qualifier ~prepare over list
            (fun _ contents ->
              Metas.finish_declaration ~defer:e.defer_local_types e mark;
              contents))
        ~between:(fun fielded list ->
          let private_ = e.private_ and pending = e.pending in
          let hold = e.positivity_hold in
          if pending <> [] then e.positivity_hold <- hold + 1;
          e.private_ <- true;
          e.pending <- [];
          ignore (declarations e fielded list);
          (match e.pending with
          | (_, missing) :: _ ->
              Session.fail e missing
                ("missing definition of " ^ Session.text e missing)
          | [] -> ());
          e.positivity_hold <- hold;
          e.pending <- pending;
          e.private_ <- private_)
        e ctx token name params signature body
  | Parse.Record_constructor _ | Parse.Record_directive _ ->
      Session.fail e token "this directive belongs in a record declaration"
  | Parse.Module { erasure = Some _; _ }
  | Parse.Module_alias { erasure = Some _; _ }
    when e.compile_time = 0 ->
      Session.erased_position e true (fun () -> declare_one e ctx declaration)
  | Parse.Module { name; params; body; _ } -> (
      (match name with
      | Some name when name.first <> name.last ->
          Session.fail e name.first "local modules cannot have qualified names"
      | Some name -> fresh_module ~occurrence:true e name.first
      | None -> ());
      (* Agda's mkInstance stops at module boundaries. Only an explicit
         instance block inside the module marks its own signatures. *)
      match e.instance_block with
      | None -> module_ e ctx token name params body
      | Some _ as block ->
          e.instance_block <- None;
          Fun.protect
            ~finally:(fun () -> e.instance_block <- block)
            (fun () -> module_ e ctx token name params body))
  | Parse.Module_alias { opened; name; params; target; directive; _ } ->
      Modules.module_alias e ctx token ~opened ~name ~params ~target ~directive
  | Parse.Pattern_synonym { name; parameters; body } ->
      let spelling = Session.text e name in
      Session.fresh e name spelling Session.Pattern_synonym;
      let synonym_warning_id = e.session.next_synonym_warning_id in
      e.session.next_synonym_warning_id <- synonym_warning_id - 1;
      let synonym =
        {
          Session.synonym_warning_id;
          Session.synonym_name = spelling;
          Session.parameters =
            List.map
              (fun (parameter, visibility) ->
                (Session.text e parameter, Operators.visibility_of visibility))
              parameters;
          Session.stands_for = Patterns.pattern_of e ctx body;
        }
      in
      Synonyms.validate e token synonym;
      Session.declare e spelling (Session.Synonym [ synonym ])
  | Parse.Syntax _ -> syntax e declaration
  | Parse.Import { import_start; opened; name; arguments; alias; directive } ->
      Modules.import e ctx token ~import_start ~opened ~name ~arguments ~alias
        ~directive
  | Parse.Open { name; arguments; directive } ->
      Modules.open_module e ctx token ~name ~arguments ~directive

and sealed_block = Declaration_blocks.sealed_block
and opaque_block = Declaration_blocks.opaque_block
and opaque_original = Declaration_blocks.opaque_original

and declarations_in_block e ctx inner =
  (* Keyword blocks share the surrounding scope and pending signatures. The
     names they define hide variables after the block as well. *)
  let defined = e.Session.defined in
  e.defined <- [];
  let ctx, hidden =
    declarations_hiding ~keyword:true e ctx inner ignore_anonymous
  in
  e.defined <- hidden @ defined;
  ctx

and forbid_postulates = Declaration_blocks.forbid_postulates
and postulates = Declaration_blocks.postulates

and instances e ctx token (inner : Parse.declaration list) =
  let module Blocks = Declaration_blocks in
  let local = e.Session.nesting <> 0 && e.private_ in
  let inner = Blocks.instance_members e ~local inner in
  let pending = e.pending and defined = e.defined in
  e.defined <- [];
  let block = e.instance_block and declared = e.instance_declared in
  if not local then e.instance_block <- Some e.nesting;
  let _, names =
    Fun.protect
      ~finally:(fun () -> e.instance_block <- block)
      (fun () ->
        (* A preceding open can supply names to a postulate, and its
           name must remain out of scope for earlier clauses. *)
        declarations_hiding ~postulate_mode:`Instance_block e ctx inner
          (fun token id ->
            if local then
              Instances.register_scoped e ctx token None id ctx.Context.level
            else if not (List.mem id e.instance_declared) then
              (* An anonymous instance is no name in scope, and its
                 signature, if any, has already registered it. *)
              Instances.register ~prefix:ctx.level e token id))
  in
  Blocks.register_instances e ctx token ~local ~pending names;
  e.instance_declared <- declared;
  e.defined <- names @ defined

(* A [macro] block: function definitions that an application runs on its
   quoted arguments and a hole. Agda allows only functions in it. *)
and macros e ctx (inner : Parse.declaration list) =
  List.iter
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Parse.Signature _ | Parse.Clause _ -> ()
      | Parse.Pragma when Pragmas.is_catchall e declaration.token -> ()
      | _ ->
          Session.unsupported e declaration.token
            "a declaration other than a function in a macro block")
    inner;
  let block = e.Session.macro_block in
  e.macro_block <- Some e.nesting;
  Fun.protect
    ~finally:(fun () -> e.macro_block <- block)
    (fun () -> ignore (declarations_in_block e ctx inner))

and mutual e ctx (inner : Parse.declaration list) =
  (* As in Agda's [mkOldMutual], a module or a nested mutual block in a
     mutual block is refused: its position would be confusing. *)
  let rec refuse (declaration : Parse.declaration) =
    match declaration.decl with
    | Parse.Module _ ->
        Session.fail e declaration.token
          "module definitions in mutual blocks are not supported"
    | Parse.Block ((Parse.Mutual | Parse.Interleaved), _) ->
        Session.fail e declaration.token
          "mutual blocks in mutual blocks are not supported"
    | Parse.Block (_, inner) -> List.iter refuse inner
    | _ -> ()
  in
  List.iter refuse inner;
  (* Declare every signature and datatype header first, in source order, then
     check the rest: a body may use a name whose signature comes later. As
     Agda's nicifier distributes [private] and [abstract] over the
     declarations of such a block, the signatures and headers inside one take
     part too, declared with the block's access and sealing. *)
  let fixities = e.Session.fixities in
  e.fixities <- Session.declared_fixities e fixities inner;
  let rec header (declaration : Parse.declaration) =
    match declaration.decl with
    | Parse.Signature _ ->
        declare_one e ctx declaration;
        None
    | Parse.Clause
        {
          lhs = { form = Parse.Ident; first; last };
          rhs = Some _;
          where_ = None;
          withs = [];
          rewrites = [];
          using_ = [];
          with_patterns = [];
          catchall = None;
          _;
        }
      when first = last
           && e.sealing = Session.Transparent
           && Option.is_none (Scope.find e.scope (Session.text e first)) ->
        (* Agda gives a bare definition an inferred signature in an old
           mutual block. Earlier bodies can then constrain its type. *)
        Definitions.declare_signature e ctx ~postulate:false first
          { Parse.first; last; form = Parse.Underscore };
        Some declaration
    | Parse.Block (Parse.Postulate, signatures)
      when List.for_all
             (fun (d : Parse.declaration) ->
               match d.decl with Parse.Signature _ -> true | _ -> false)
             signatures ->
        (* A plain postulate block contributes signatures, not bodies.
           Leave blocks containing pragmas or instance actions in place. *)
        declare_one e ctx declaration;
        None
    | Parse.Data { erasure; name; params; signature = Some signature; _ }
    | Parse.Record { erasure; name; params; signature = Some signature; _ } ->
        let is_record =
          match declaration.decl with Parse.Record _ -> true | _ -> false
        in
        let id =
          Session.erased_position e (Option.is_some erasure) (fun () ->
              Datatypes.data_header ~is_record e ctx declaration.token name
                params signature)
        in
        e.headers <- id :: e.headers;
        Some declaration
    | Parse.Block (Parse.Private, inner) ->
        let private_ = e.private_ in
        e.private_ <- true;
        let inner = List.filter_map header inner in
        e.private_ <- private_;
        Some { declaration with decl = Parse.Block (Parse.Private, inner) }
    | Parse.Block (Parse.Abstract, inner) ->
        let kept = ref [] in
        sealed_block e Session.Sealing_abstract (fun () ->
            kept := List.filter_map header inner);
        let inner = !kept in
        Some { declaration with decl = Parse.Block (Parse.Abstract, inner) }
    (* A signature of a top-level instance block registers its instance as
       it is declared, so that a body before it in the block can use it. *)
    | Parse.Block (Parse.Instance_block, inner)
      when e.nesting = 0 && not e.private_ ->
        let block = e.instance_block in
        e.instance_block <- Some e.nesting;
        let inner =
          Fun.protect
            ~finally:(fun () -> e.instance_block <- block)
            (fun () -> List.filter_map header inner)
        in
        Some
          { declaration with decl = Parse.Block (Parse.Instance_block, inner) }
    | _ -> Some declaration
  in
  let check () =
    let rest = List.filter_map header inner in
    e.fixities <- fixities;
    Datatypes.with_mutual_sorts e (fun () ->
        ignore (declarations_in_block e (Context.hide e.defined ctx) rest))
  in
  if Options.cumulativity e.options then (
    let start = Term.meta_count e.core in
    let outer = e.cumulative_mutual in
    e.cumulative_mutual <- Some start;
    Fun.protect ~finally:(fun () -> e.cumulative_mutual <- outer) check;
    Metas.finish_declaration e start)
  else check ()

(* Check a module and pass its local context and exports to [finish] before
   leaving its scope. Exports are seen from a context of [outer] slots. *)
and enclosed :
    'a.
    Session.state ->
    outer:int ->
    ?qualifier:string ->
    ?prepare:(unit -> unit) ->
    ?before_retry:(Session.ctx -> unit) ->
    Session.ctx ->
    Parse.declaration list ->
    (Session.ctx -> Session.entity Scope.t -> 'a) ->
    'a =
 fun e ~outer ?qualifier ?(prepare = fun () -> ()) ?before_retry inner body
     finish ->
  let scope = e.Session.scope in
  let exports = e.exports in
  let pending = e.pending in
  let outer_qualifier = e.qualifier in
  let sections = e.sections in
  let defined = e.defined in
  let declared = e.declared in
  let private_ = e.private_ in
  let file_scope = e.file_scope in
  (* A mutual group open outside the module stays open inside it. *)
  let hold = e.positivity_hold in
  if pending <> [] then e.positivity_hold <- hold + 1;
  e.file_scope <- false;
  e.exports <- Scope.empty ();
  e.pending <- [];
  e.defined <- [];
  e.declared <- Session.Spellings.of_list [];
  e.private_ <- false;
  e.session.section_count <- e.session.section_count + 1;
  e.sections <- (e.session.section_count, inner.Context.level) :: sections;
  (match qualifier with
  | Some name ->
      e.qualifier <- Session.qualified e name;
      (* Abstract definitions are visible from submodules. *)
      if e.unfolding.abstract then Session.reveal e
  | None -> ());
  prepare ();
  let inner =
    fst (declarations_hiding ?before_retry e inner body ignore_anonymous)
  in
  (match e.pending with
  | (_, missing) :: _ ->
      Session.fail e missing ("missing definition of " ^ Session.text e missing)
  | [] -> ());
  (* A named module is one module wherever it is reached. *)
  let own =
    match qualifier with
    | Some _ ->
        Hashtbl.replace e.session.module_sections e.qualifier e.sections;
        Scope.identify (Imports.retag outer e.exports) e.qualifier
    | None -> Imports.retag outer e.exports
  in
  let result = finish inner own in
  e.positivity_hold <- hold;
  e.scope <- scope;
  e.exports <- exports;
  e.pending <- pending;
  e.sections <- sections;
  if not (String.equal e.qualifier outer_qualifier) then (
    e.qualifier <- outer_qualifier;
    if e.unfolding.abstract then Session.reveal e);
  e.defined <- defined;
  e.declared <- declared;
  e.private_ <- private_;
  e.file_scope <- file_scope;
  result

and telescope_declaration e ctx = function
  | Parse.Local_open opened ->
      declare_one e ctx opened;
      ctx
  | Local_let (_, declarations)
    when List.for_all
           (fun (decl : Parse.declaration) ->
             match decl.decl with Open _ -> true | _ -> false)
           declarations ->
      List.iter (declare_one e ctx) declarations;
      ctx
  | Local_let (_, declarations) ->
      List.iter
        (fun (decl : Parse.declaration) ->
          match decl.decl with
          | Open _ | Fixity _ | Signature _ | Clause _ | Module_alias _ -> ()
          | Block (Private, members)
            when List.for_all
                   (fun (member : Parse.declaration) ->
                     match member.decl with
                     | Module_alias _ -> true
                     | _ -> false)
                   members ->
              ()
          | _ ->
              Session.unsupported e decl.token
                "this declaration in a module telescope")
        declarations;
      (* Only the local scope and shadowing of names survive to the
         next parameter. The bindings add no module argument or export. *)
      let inner, scope =
        e.Session.hooks.local_block_term e ctx declarations (fun inner ->
            (inner, e.scope))
      in
      e.scope <- scope;
      inner

and module_ e ctx token name params body =
  let mark = Term.meta_count e.Session.core in
  let domains = e.parameter_domains in
  (* The names a pattern in the telescope binds are known inside the module
     and nowhere else. *)
  let scope = e.scope and exports = e.exports in
  let declared = e.declared in
  let inner =
    Telescopes.bind_parameters ~generalize:true ~infer_generalized:true
      ~patterns:true ~local:(telescope_declaration e) e ctx params
  in
  (* A parameter written without a type, as [{e}], may get its type from
     the body: what the telescope leaves open is due when the module ends. *)
  Metas.finish_declaration ~defer:true e mark;
  let limit = Term.meta_count e.core in
  let key = -(mark + 2) in
  if limit > mark then e.deferred <- (key, mark, limit) :: e.deferred;
  (* A module starts its own declarations, even inside a sealed clause's
     where block. Only a block inside that module seals its members. *)
  let sealing = e.sealing in
  e.sealing <- Session.Transparent;
  let contents =
    enclosed e ~outer:ctx.Context.level
      ?qualifier:
        (Option.map
           (fun (name : Parse.expr) -> Parse.name_text e.tokens name)
           name)
      inner body
      (fun _ contents ->
        match name with
        | None -> contents
        | Some _ -> Session.declared_section e inner ~prefix:ctx.level contents)
  in
  e.parameter_domains <- domains;
  e.sealing <- sealing;
  (let own, others =
     List.partition (fun (other, _, _) -> other = key) e.deferred
   in
   e.deferred <- others;
   if own <> [] then
     (* A where module is lifted into the enclosing clause. Its application
        in the right-hand side can still determine a parameter's type. *)
     Metas.finish_declaration ~defer:e.defer_local_types e
       (Term.meta_count e.core)
       ~also:(List.map (fun (_, first, last) -> (first, last)) own));
  e.scope <- scope;
  e.exports <- exports;
  e.declared <- declared;
  match name with
  | Some name ->
      let path = Session.components e name in
      let contents = Scope.name_module contents (Session.text e name.last) in
      Imports.install_file e path contents;
      if not e.private_ then
        e.exports <- Scope.add_module e.exports path contents
  | None -> Imports.merge_scope e token ~public:(not e.private_) contents

let export_clause_module = Declaration_modules.export_clause_module

let named_where e ~public ~defer_export ~outer ctx
    (module_ : Parse.where_module) continue =
  let name = Option.map (Session.text e) module_.module_name in
  (match name with
  | Some key
    when Scope.find_module e.Session.scope [ key ] <> None
         || defer_export
            && List.exists
                 (fun (_, found, _, _) -> found = name)
                 e.clause_modules ->
      Session.fail e module_.module_token
        ("duplicate definition of module " ^ key)
  | _ -> ());
  (* An anonymous module exports its public contents directly, even from a
     private parent. [enclosed] already excludes explicitly private names. *)
  let public = Option.is_none name || public in
  let shadowing = e.shadowing in
  let defer_local_types = e.defer_local_types in
  let where_prefix = e.where_prefix in
  e.shadowing <- false;
  e.defer_local_types <- true;
  e.where_prefix <- ctx.Context.level;
  e.nesting <- e.nesting + 1;
  let enclosing () =
    e.shadowing <- shadowing;
    e.defer_local_types <- defer_local_types;
    e.where_prefix <- where_prefix
  in
  (* As for an anonymous where block, the use in the right-hand side can
     determine the metavariables that a postponed helper waits for. *)
  let checked = ref None in
  let before_retry inner =
    if Option.is_none !checked then (
      enclosing ();
      checked := Some (continue inner);
      e.shadowing <- false;
      e.defer_local_types <- true;
      e.where_prefix <- ctx.Context.level)
  in
  let result, contents =
    enclosed e ~outer ?qualifier:name ~before_retry ctx module_.body
      (fun inner _ ->
        enclosing ();
        let result =
          match !checked with Some result -> result | None -> continue inner
        in
        let contents =
          export_clause_module e ~outer ctx module_.module_token e.exports
        in
        (result, contents))
  in
  e.nesting <- e.nesting - 1;
  if defer_export then
    e.clause_modules <-
      (module_.module_token, name, contents, public) :: e.clause_modules
  else Imports.install_where e module_.module_token name contents ~public;
  result

(* Local definitions are lifted over the whole context and stay private. *)
let local_block ~shadowing ~defer_types e ctx (list : Parse.declaration list)
    continue =
  let outer = e.Session.shadowing in
  let defer_local_types = e.defer_local_types in
  let where_prefix = e.where_prefix in
  let prefix = if shadowing then 0 else ctx.Context.level in
  e.shadowing <- shadowing;
  e.defer_local_types <- defer_local_types || defer_types;
  e.where_prefix <- prefix;
  let scope = e.scope in
  let exports = e.exports in
  let pending = e.pending in
  let defined = e.defined in
  let declared = e.declared in
  let private_ = e.private_ in
  let scoped_instances = e.scoped_instances in
  let let_outer = e.let_outer in
  if shadowing then e.let_outer <- scope;
  e.pending <- [];
  e.defined <- [];
  e.declared <- Session.Spellings.of_list [];
  e.private_ <- true;
  e.nesting <- e.nesting + 1;
  (* A use of a local record can determine a projected function's
     arity. A use of a system can similarly determine a level before
     checking overlaps substitutes endpoints into its metavariable.
     Check the enclosing expression once and still check every clause
     and the pending list before returning. *)
  let inner, checked =
    if shadowing || not defer_types then (declarations e ctx list, None)
    else
      let checked = ref None in
      let before_retry inner =
        if Option.is_none !checked then (
          e.defer_local_types <- defer_local_types;
          e.where_prefix <- where_prefix;
          checked := Some (continue inner);
          e.defer_local_types <- true;
          e.where_prefix <- prefix)
      in
      let inner, _ =
        declarations_hiding ~before_retry e ctx list ignore_anonymous
      in
      (inner, !checked)
  in
  (match e.pending with
  | (_, missing) :: _ ->
      Session.fail e missing ("missing definition of " ^ Session.text e missing)
  | [] -> ());
  e.shadowing <- outer;
  e.defer_local_types <- defer_local_types;
  e.where_prefix <- where_prefix;
  e.let_outer <- let_outer;
  let result =
    match checked with Some result -> result | None -> continue inner
  in
  e.nesting <- e.nesting - 1;
  e.scope <- scope;
  e.exports <- exports;
  e.pending <- pending;
  e.defined <- defined;
  e.declared <- declared;
  e.private_ <- private_;
  e.scoped_instances <- scoped_instances;
  result

let map_lambda_tree, lambda_reference, signature_lambda, extended_lambda =
  Declaration_lambdas.
    (map_lambda_tree, lambda_reference, signature_lambda, extended_lambda)
