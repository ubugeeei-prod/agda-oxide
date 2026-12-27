include Session_state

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

let[@inline always] text e token = Lex.text e.tokens token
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
  (* Agda allocates name identifiers for local binders too. A postponed
     signature or a pattern retry must not count a binder twice. The
     persistent set keeps checkpoint forks independent. *)
  (if token >= 0 && token < Lex.count e.tokens then
     let tokens = Binder_tokens.add token e.binder_tokens in
     if tokens != e.binder_tokens then (
       e.binder_tokens <- tokens;
       e.binder_count <- e.binder_count + 1));
  match e.navigation with None -> () | Some m -> Resolutions.binder m token

let note_binders e (bindings : Parse.binding list) =
  List.iter
    (fun (binding : Parse.binding) -> List.iter (note_binder e) binding.names)
    bindings

let register_instance e ~copy id registration =
  Ids.replace e.session.instance_registrations id registration;
  (* A later overlap pragma must not count names bound in between.
     Keep the position of the first registration. *)
  if not (copy || Instance_positions.mem id e.instance_positions) then
    e.instance_positions <-
      Instance_positions.add id e.binder_count e.instance_positions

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
      Term.charge e.core (String.length message + 1);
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
      Term.tick e.core;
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

(* [read input] within a part of the remaining budget, or [Null] when that
   part is not enough. The steps of an abandoned attempt stay charged. *)
let within_steps core steps (read @ local) input =
  let saved = core.Term.fuel and depth = core.depth in
  let limit = min saved steps in
  core.fuel <- limit;
  match read input with
  | result ->
      core.fuel <- saved - (limit - core.fuel);
      This result
  | exception Term.Resource_exhausted Term.Steps when saved > limit ->
      core.fuel <- saved - limit;
      core.depth <- depth;
      Null
  | exception error ->
      core.fuel <- saved - (limit - core.fuel);
      raise error

(* Read back a type that is stored and evaluated again later. A large constant
   keeps its name. Its value written out would become a separate copy at each
   use, and two copies share nothing when they are compared. *)
let quote_type e (ctx : Context.t) value =
  Eval.quote_before e.core ~before:max_int ctx.level value

let render_term e names term =
  let projections : Print.projection_style =
    if Options.postfix_projections e.options then Print.Postfix
    else Print.Prefix
  in
  Print.print ~projections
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

(* Run [f] where the index equations come from a flat argument, or not. *)
let flat_equations e flat f =
  let outer = e.flat_equations in
  if flat = outer then f ()
  else (
    e.flat_equations <- flat;
    Fun.protect ~finally:(fun () -> e.flat_equations <- outer) f)

let lexical_state e =
  {
    lexical_scope = e.scope;
    lexical_fixities = e.fixities;
    lexical_notations = e.field_notations;
    lexical_erasing = e.erasing;
    lexical_compile_time = e.compile_time;
    lexical_instances = e.scoped_instances;
  }

let set_lexical_state e lexical =
  e.scope <- lexical.lexical_scope;
  e.fixities <- lexical.lexical_fixities;
  e.field_notations <- lexical.lexical_notations;
  e.erasing <- lexical.lexical_erasing;
  e.compile_time <- lexical.lexical_compile_time;
  e.scoped_instances <- lexical.lexical_instances

(* Check [f] where the lexical state was kept, then return to this one. *)
let in_lexical_state e lexical f =
  let outer = lexical_state e in
  set_lexical_state e lexical;
  Fun.protect ~finally:(fun () -> set_lexical_state e outer) f

(* Inspect a reference before unfolding can hide its declared quantity.
   A projection path crosses every intermediate field. The arguments
   of a section reference are checked under their own modalities. *)
let rec erased_reference e = function
  | Term.Def id | Term.Con id -> Ids.mem e.session.erased id
  | Term.App (fn, _) -> erased_reference e fn
  | Term.Proj (record, _, id) ->
      Ids.mem e.session.erased id || erased_reference e record
  | _ -> false

let refresh e ctx value = Context.refresh e.core ctx value

let refine e ctx ~flexible slot value =
  Context.refine e.core ctx ~flexible slot value

let mentions e ctx slot value = Context.mentions e.core ctx slot value

let rec reverse_arguments e values = function
  | [] -> values
  | Term.EApp value :: spine ->
      reverse_arguments e (Eval.force_operand e.core value :: values) spine
  | Term.EProj _ :: _ -> raise (Term.Internal "projection")

let arguments_of_spine e spine = reverse_arguments e [] spine

let instantiate_pi e type_ argument =
  match Eval.force e.core type_ with
  | Term.VPi (_, _, closure) -> Eval.instantiate e.core closure argument
  | _ -> raise (Term.Internal "expected a function type")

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

(* A local signature closes over the surrounding slots with a prefix of
   Pi binders. When opening that same prefix under the current context,
   the intermediate domains were already checked. Read only its result
   in exactly the environment that successive instantiations would build. *)
let instantiate_prefix e ctx prefix type_value =
  let body =
    if e.nesting > 0 then
      Eval.Application.telescope_body ~local_signature:true e.core type_value
        prefix
    else Null
  in
  match body with
  | This body ->
      Term.charge e.core (prefix - 1);
      let env = Context.drop (ctx.Context.level - prefix + 1) ctx.env in
      Eval.instantiate_body e.core env body
        (Context.slot_value e.core ctx (prefix - 1))
  | Null ->
      let type_ = ref type_value in
      for slot = 0 to prefix - 1 do
        type_ := instantiate_pi e !type_ (Context.slot_value e.core ctx slot)
      done;
      !type_

let reference_steps = 65_536

(* What [read] returns. When that takes long, the [name] of a value that holds
   no metavariable says the same. *)
let read_or_name e name value read =
  match Term.attempt e.core ~steps:reference_steps read with
  | Some term -> term
  | None -> if Value_graph.may_hold_meta e.core value then read () else name

let reference_with_type e ctx id prefix type_value =
  let prefix = min prefix ctx.Context.level in
  let term = ref (Term.Def id) in
  for slot = 0 to prefix - 1 do
    term := Term.App (!term, Term.Var (ctx.level - 1 - slot))
  done;
  let type_ = instantiate_prefix e ctx prefix type_value in
  let term =
    match e.generalizing with
    | Some { captured_references = Some references; _ }
      when Hashtbl.mem references id ->
        (* Expose captured metavariables before the signature abstracts them.
           A reference to the wrapper alone would retain the frozen metas. *)
        let value = eval e ctx !term in
        let read () =
          if e.core.call_inference = Term.Unique then
            Eval.quote_for_split e.core ctx.level value
          else quote e ctx value
        in
        read_or_name e !term value read
    | _ -> !term
  in
  (term, type_)

let global_reference e ctx id prefix =
  reference_with_type e ctx id prefix (Term.global e.core id).Term.type_value

(* A lifted helper takes the section's parameters, then generalized
   arguments from its signature, then the local variables. *)
let signature_reference e ctx id prefix arguments =
  let reference = fst (global_reference e ctx id prefix) in
  let applied =
    List.fold_left (fun fn arg -> Term.App (fn, arg)) reference arguments
  in
  let rec locals fn count =
    if count = 0 then fn
    else locals (Term.App (fn, Term.Var (count - 1))) (count - 1)
  in
  locals applied (ctx.Context.level - prefix)

(* A definition of a module as the module takes its parameters: a copy that
   still projects with the context's own visibilities. *)
let section_reference e ctx id prefix =
  match Ids.find_opt e.session.section_types id with
  | Some closed ->
      reference_with_type e ctx id prefix (Eval.eval e.core [] closed)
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
          (Term.Sort (Term.Universe (Term.Def Term.level_zero)))))

let datatype_of e id =
  match (Term.global e.core id).Term.definition with
  | Term.Datatype info -> Some info
  | _ -> None

let record_origin e id =
  match (Term.global e.core id).Term.definition with
  | Term.Datatype { Term.record = true; Term.defined = true; _ } -> Some id
  | Term.Function _ -> Ids.find_opt e.session.applied_records id
  | _ -> None

let constructor_of e id =
  match (Term.global e.core id).Term.definition with
  | Term.Constructor info -> info
  | _ -> raise (Term.Internal "expected a constructor")
