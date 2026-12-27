(* Check one declaration at a time. [Declaration_order] decides when each one
   of a list is due. *)

let apply_module, fresh_module = Declaration_modules.(apply_module, fresh_module)

(* The members copied by an [open] or a module application are complete at
   once. If they waited for the next definition to close, it would matter
   which other modules had been loaded before. *)
let complete_copies (e : Session.state) =
  if
    e.group = [] && e.pending = [] && e.headers = [] && e.nesting = 0
    && e.positivity_group = []
  then (
    e.positivity_start <- Term.global_count e.core;
    Metas.remember_completed_group e)

let ignore_binding, require_definitions =
  Declaration_order.(ignore_binding, require_definitions)

let interleave = Block_grouping.interleave

module Frames = Block_frames

let signatures (e : Session.state) ctx token ~irrelevant ~visibility ~erasure
    ~tactic names type_ =
  Definitions.refuse_tactic e tactic;
  if visibility <> Parse.Explicit then
    Session.fail e token "only record fields can be declared hidden";
  let declared = Definitions.register_definition e ctx token in
  let erased = Option.is_some erasure in
  let declare name =
    Definitions.declare_signature ~irrelevant ~erased ~declared e ctx
      ~postulate:false name type_
  in
  List.iter declare names

let pattern_synonym (e : Session.state) ctx token ~name ~parameters body =
  let spelling = Session.text e name in
  Session.fresh e name spelling Session.Pattern_synonym;
  let synonym_warning_id = e.session.next_synonym_warning_id in
  e.session.next_synonym_warning_id <- synonym_warning_id - 1;
  let stands_for = Patterns.pattern_of e ctx body in
  let synonym =
    {
      Session.synonym_warning_id;
      synonym_name = spelling;
      parameters = Synonym_terms.parameters e parameters;
      stands_for;
      copies = Synonyms.copies e stands_for;
    }
  in
  Synonyms.validate e token synonym;
  Session.declare e spelling (Session.Synonym [ synonym ])

(* Agda allows only functions in a [macro] block. *)
let require_macro (e : Session.state) (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Signature _ | Parse.Clause _ -> ()
  | Parse.Pragma when Pragmas.is_catchall e declaration.token -> ()
  | _ ->
      Session.unsupported e declaration.token
        "a declaration other than a function in a macro block"

(* Whether a datatype belongs at compile time. A separate body inherits its
   header's quantity. *)
let is_erased_datatype (e : Session.state) ~erasure ~name signature =
  e.compile_time = 0
  && (Option.is_some erasure
     || Option.is_none signature
        &&
        match Datatypes.existing_datatype e name with
        | Some id -> Session.Ids.mem e.session.erased id
        | None -> false)

let is_open (declaration : Parse.declaration) =
  match declaration.decl with Parse.Open _ -> true | _ -> false

let rec declarations_hiding ?(keyword = false) ?(postulate_mode = `Ordinary)
    ?before_retry e ctx (list : Parse.declaration list) (on_binding @ local) =
  Declaration_order.check ~declare_one ~keyword ~postulate_mode ~before_retry e
    ctx list on_binding

and declarations e ctx list =
  fst (declarations_hiding e ctx list ignore_binding)

and local_declarations ~before_retry e ctx list =
  fst (declarations_hiding ?before_retry e ctx list ignore_binding)

(* A module's own declarations, seen between any two of them by [boundary]
   or continued from one by [resume]. *)
and top_level ?boundary ?resume e ctx list =
  fst
    (Declaration_order.check ~declare_one ~keyword:false
       ~postulate_mode:`Ordinary ~before_retry:None ?boundary ?resume e ctx list
       ignore_binding)

and declare_one ?(postulate_mode = `Ordinary) ?before_final_clauses
    (e : Session.state) ctx (declaration : Parse.declaration) =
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
      signatures e ctx token ~irrelevant ~visibility ~erasure ~tactic names
        type_
  | Parse.Block (kind, inner) -> block e ctx token ~postulate_mode kind inner
  | (Parse.Data _ | Parse.Record _)
    when e.sealing = Session.Sealing_abstract && not e.unfolding.abstract ->
      (* Like upstream, an abstract datatype is checked where abstract
         definitions unfold, its signature included. *)
      Session.with_unfolding e { Session.concrete with abstract = true }
        (fun () -> declare_one e ctx declaration)
  | Parse.Data { erasure; name; signature; _ }
  | Parse.Record { erasure; name; signature; _ }
    when is_erased_datatype e ~erasure ~name signature ->
      Session.erased_position e true (fun () -> declare_one e ctx declaration)
  | Parse.Data { name; params; signature; constructors; _ } ->
      if Option.is_some constructors then fresh_module e name;
      Datatypes.data e ctx token name params signature constructors
  | Parse.Record { name; params; signature; body; _ } ->
      if Option.is_some body then fresh_module e name;
      Records.record ~body:(record_body e ctx) ~between:(between_fields e) e ctx
        token name params signature body
  | Parse.Record_constructor _ | Parse.Record_directive _ ->
      Session.fail e token "this directive belongs in a record declaration"
  | Parse.Module { erasure = Some _; _ }
  | Parse.Module_alias { erasure = Some _; _ }
    when e.compile_time = 0 ->
      Session.erased_position e true (fun () -> declare_one e ctx declaration)
  | Parse.Module { name; params; body; _ } ->
      (match name with
      | Some name when name.first <> name.last ->
          Session.fail e name.first "local modules cannot have qualified names"
      | Some name -> fresh_module ~occurrence:true e name.first
      | None -> ());
      (* Agda's mkInstance stops at module boundaries. Only an explicit
         instance block inside the module marks its own signatures. *)
      Block_instances.within e None (fun () ->
          module_ e ctx token name params body)
  | Parse.Module_alias { opened; name; params; target; directive; _ } ->
      Declaration_modules.module_alias e ctx token ~opened ~name ~params ~target
        ~directive;
      complete_copies e
  | Parse.Pattern_synonym { name; parameters; body } ->
      pattern_synonym e ctx token ~name ~parameters body
  | Parse.Syntax _ -> Block_frames.syntax e declaration
  | Parse.Import { import_start; opened; name; arguments; alias; directive } ->
      Declaration_modules.import e ctx token ~import_start ~opened ~name
        ~arguments ~alias ~directive;
      complete_copies e
  | Parse.Open { name; arguments; directive } ->
      Declaration_modules.open_module e ctx token ~name ~arguments ~directive;
      complete_copies e

and block e ctx token ~postulate_mode kind inner =
  let check () = ignore (declarations_in_block e ctx inner) in
  match kind with
  | Parse.Postulate ->
      Signature_blocks.forbid_postulates e token;
      Signature_blocks.postulates e ctx postulate_mode inner
  | Parse.Primitive -> Signature_blocks.primitives e ctx token inner
  | Parse.Variable -> Signature_blocks.variables e ctx inner
  | Parse.Private ->
      let private_ = e.private_ in
      e.private_ <- true;
      check ();
      e.private_ <- private_
  | Parse.Mutual -> mutual e ctx inner
  | Parse.Interleaved ->
      if e.pending <> [] then
        Session.fail e token
          "an interleaved mutual block cannot complete an earlier signature";
      ignore (declarations_in_block e ctx (interleave e inner));
      require_definitions e
  | Parse.Macro ->
      List.iter (require_macro e) inner;
      let outer = e.macro_block in
      e.macro_block <- Some e.nesting;
      Fun.protect ~finally:(fun () -> e.macro_block <- outer) check
  | Parse.Overlap -> Session.unsupported e token "overlapping instance fields"
  | Parse.Abstract -> Sealed_blocks.check e Session.Sealing_abstract check
  | Parse.Opaque ->
      let names, inner = Sealed_blocks.split_unfolding inner in
      let block = Sealed_blocks.open_opaque e ctx names in
      Sealed_blocks.check e (Session.Sealing_opaque block) (fun () ->
          ignore (declarations_in_block e ctx inner))
  | Parse.Instance_block -> instances e ctx token inner
  | Parse.Field ->
      Session.fail e token "a field block belongs in a record declaration"

(* Keyword blocks share the surrounding scope and pending signatures. The
   names they define hide variables after the block as well. *)
and declarations_in_block (e : Session.state) ctx inner =
  let defined = e.defined in
  e.defined <- [];
  let ctx, hidden =
    declarations_hiding ~keyword:true e ctx inner ignore_binding
  in
  e.defined <- hidden @ defined;
  ctx

and instances (e : Session.state) ctx token inner =
  let local = e.nesting <> 0 && e.private_ in
  let inner = Block_instances.members e ~local inner in
  let pending = e.pending and defined = e.defined in
  e.defined <- [];
  let declared = e.instance_declared in
  let block =
    if e.shadowing then e.instance_block
    else Some { Session.block_nesting = e.nesting; block_local = local }
  in
  let _, names =
    Block_instances.within e block (fun () ->
        (* A preceding open can supply names to a postulate, and its
           name must remain out of scope for earlier clauses. *)
        declarations_hiding ~postulate_mode:`Instance_block e ctx inner
          (Block_instances.register_binding e ctx ~local))
  in
  Block_instances.register e ctx token ~local ~pending names;
  e.instance_declared <- declared;
  e.defined <- names @ defined

and mutual (e : Session.state) ctx inner =
  List.iter (Block_headers.refuse_nested e) inner;
  let fixities = e.fixities in
  e.fixities <- Session.declared_fixities e fixities inner;
  Block_headers.sharing_levels e (fun () ->
      let declare declaration = declare_one e ctx declaration in
      let rest = Block_headers.declare e ctx ~declare inner in
      e.fixities <- fixities;
      Datatypes.with_mutual_sorts e (fun () ->
          let ctx = Context.hide e.defined ctx in
          ignore (declarations_in_block e ctx rest)))

(* A record's own module, from its first field on. A later record method can
   determine an earlier method's type. *)
and record_body (e : Session.state) (ctx : Session.ctx) over ~prepare qualifier
    list =
  let mark = Term.meta_count e.core in
  Enclosed_modules.check e ~outer:ctx.level ~qualifier over
    ~declarations:(fun () ->
      prepare ();
      declarations e over list)
    (fun _ contents ->
      Metas.finish_declaration ~defer:e.defer_local_types e mark;
      contents)

(* Declarations between two fields are private to the record. *)
and between_fields (e : Session.state) fielded list =
  let private_ = e.private_ and pending = e.pending in
  let hold = e.positivity_hold in
  Enclosed_modules.hold_open_group e;
  e.private_ <- true;
  e.pending <- [];
  ignore (declarations e fielded list);
  require_definitions e;
  e.positivity_hold <- hold;
  e.pending <- pending;
  e.private_ <- private_

and telescope_declaration (e : Session.state) ctx = function
  | Parse.Local_open opened ->
      declare_one e ctx opened;
      ctx
  | Parse.Local_let (_, declarations) when List.for_all is_open declarations ->
      List.iter (declare_one e ctx) declarations;
      ctx
  | Parse.Local_let (_, declarations) ->
      List.iter
        (Local_declarations.require_telescope_declaration e)
        declarations;
      (* Only the local scope and shadowing of names survive to the
         next parameter. The bindings add no module argument or export. *)
      let inner, scope =
        e.hooks.local_block_term e ctx declarations (fun inner ->
            (inner, e.scope))
      in
      e.scope <- scope;
      inner

and module_ (e : Session.state) (ctx : Session.ctx) token name params body =
  let mark = Term.meta_count e.core in
  let domains = e.parameter_domains in
  (* The names a pattern in the telescope binds are known inside the module
     and nowhere else. *)
  let scope, exports, declared = (e.scope, e.exports, e.declared) in
  let inner =
    Telescopes.bind_parameters ~generalize:true ~infer_generalized:true
      ~patterns:true ~local:(telescope_declaration e) e ctx params
  in
  let parameters = Enclosed_modules.defer_parameters e mark in
  (* A module starts its own declarations, even inside a sealed clause's
     where block. Only a block inside that module seals its members. *)
  let sealing = e.sealing in
  e.sealing <- Session.Transparent;
  let qualifier = Option.map (Parse.name_text e.tokens) name in
  let contents =
    Enclosed_modules.check e ~outer:ctx.level ?qualifier inner
      ~declarations:(fun () -> declarations e inner body)
      (fun _ contents ->
        if Option.is_none name then contents
        else Session.declared_section e inner ~prefix:ctx.level contents)
  in
  e.parameter_domains <- domains;
  e.sealing <- sealing;
  Enclosed_modules.settle_parameters e parameters;
  e.scope <- scope;
  e.exports <- exports;
  e.declared <- declared;
  Enclosed_modules.install e token name contents

let named_where e ~public ~defer_export ~outer ctx module_ continue =
  Local_declarations.named_where ~declarations:local_declarations e ~public
    ~defer_export ~outer ctx module_ continue

let local_block ~shadowing e ctx list continue =
  Local_declarations.block ~declarations:local_declarations ~shadowing e ctx
    list continue

let extended_lambda = Declaration_lambdas.extended_lambda
