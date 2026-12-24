let rec flatten_instances (declarations : Parse.declaration list) =
  List.concat_map
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Parse.Block (Parse.Instance_block, inner) -> flatten_instances inner
      | _ -> [ declaration ])
    declarations

(* Without K, every index type must fit in the datatype's sort: matching on
   a small family indexed by a large type would otherwise decide equations
   between large values. A datatype in [Prop l] is compared as [Set l]. The
   sort cannot depend on the indices, so it is valid under all of them. *)
let index_sorts e inner token type_ sort =
  let sort =
    match sort with
    | Term.VProposition level -> Term.VUniverse level
    | sort -> sort
  in
  let rec check ctx type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, domain, closure) ->
        let index_sort =
          try Kernel.core_sort e ctx (Session.quote_type e ctx domain)
          with Kernel.Ill_typed reason ->
            Session.fail e token
              ("the sort of the index " ^ Session.show e ctx domain
             ^ " is not known: " ^ reason)
        in
        (* Size indices are allowed (Agda's [checkIndexSorts]). *)
        if
          (match index_sort with Term.VSize_universe -> false | _ -> true)
          && not (Unify.sort_leq e.core ctx.Context.level index_sort sort)
        then
          Session.fail e token
            ("without K, the index " ^ Session.show e ctx domain ^ " of sort "
            ^ Session.show e ctx (Term.VSort index_sort)
            ^ " does not fit in the datatype's sort "
            ^ Session.show e ctx (Term.VSort sort));
        check
          (Session.bind e ctx binder.Term.name binder domain)
          (Eval.instantiate e.core closure (Term.VRigid (ctx.level, [])))
    | _ -> ()
  in
  check inner type_

(* The constructors declared in [instance] blocks, by their name tokens. *)
let instance_constructors (declarations : Parse.declaration list) =
  List.concat_map
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Parse.Block (Parse.Instance_block, inner) ->
          List.concat_map
            (fun (declaration : Parse.declaration) ->
              match declaration.decl with
              | Parse.Signature { names; _ } -> names
              | _ -> [])
            (flatten_instances inner)
      | _ -> [])
    declarations

(* Add a global of the closed type [type_], named [name] in the module that
   is open here. *)
let add_global (e : Session.state) ~name ~type_ definition =
  let id =
    Term.add_global e.core ~name:(Session.qualified e name) ~type_
      ~type_value:(Eval.eval e.core [] type_)
      definition
  in
  if e.root then e.session.definitions <- e.session.definitions + 1;
  id

(* The type that a header gives after its parameters. *)
let header_type e ~is_record (inner : Session.ctx) signature =
  if is_record then
    (* The telescope already includes variables from the sort. Check it
       at the same quantity as a datatype signature without generalizing
       it a second time. *)
    Session.erased_position e true (fun () ->
        fst (Expression.check_type e inner signature))
  else
    (* Generalization after the parameter telescope introduces indices. *)
    let term, _, _ = Generalization.signature ~sorts:true e inner signature in
    term

(* The number of indices in the type of a header, and the sort the datatype
   lives in, as a value over the parameters and indices up to [level]. *)
let indices_and_sort e ~is_record name (signature : Parse.expr)
    (inner : Session.ctx) type_ =
  let fail message = Session.fail e signature.first message in
  let rec peel level type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (_, _, closure) ->
        peel (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VSort Term.VSize_universe ->
        fail
          ("The universe SizeUniv of " ^ Session.text e name
         ^ " does not admit data or record declarations")
    | Term.VSort sort -> (level, sort)
    | other ->
        fail
          (Session.render_term e
             (Context.generic_names level)
             (Eval.quote e.core level other)
          ^ " is not a sort")
  in
  let level, sort = peel inner.level type_ in
  let indices = level - inner.level in
  if sort = Term.VLevel_universe then
    fail "LevelUniv does not admit data or record definitions";
  if is_record && indices <> 0 then fail "a record type cannot have indices";
  let sort_term = Eval.quote e.core level (Term.VSort sort) in
  for index = 0 to indices - 1 do
    if Term.free_in index sort_term then
      fail "the sort of a datatype cannot depend on its indices"
  done;
  (indices, sort)

(* Whether a parameter leaves its type to be inferred. Constructors can
   determine an omitted parameter type or a shared annotation such as
   [(x y : _)]. *)
let has_inferred_type (binding : Parse.binding) =
  let rec is_inferred (annotation : Parse.expr) =
    match annotation.form with
    | Parse.Underscore -> true
    | Parse.Paren inner -> is_inferred inner
    | _ -> false
  in
  Option.fold ~none:true ~some:is_inferred binding.type_

let data_header ?(is_record = false) e ctx _token name
    (params : Parse.binding list) (signature : Parse.expr) =
  let mark = Term.meta_count e.Session.core in
  let inner =
    if is_record then
      Telescopes.bind_parameters ~generalize:true ~signature e ctx params
    else
      (* Solve dependencies shared by the typed parameters together. The
         signature after the colon still generalizes its own indices. *)
      Telescopes.bind_parameters ~generalize:true ~data_parameters:true e ctx
        params
  in
  let index_mark = Term.meta_count e.core in
  let term = header_type e ~is_record inner signature in
  let indices, sort =
    indices_and_sort e ~is_record name signature inner
      (Session.eval e inner term)
  in
  (* Keep the metavariable of an inferred type for the whole group and
     require its solution at the end of the datatype. In [∀ x → P x → Set],
     a constructor result can determine the implicit parameter of P and hence
     the type of x. Recheck the header and its index sorts when the
     constructors have all been checked. *)
  let defer =
    is_record
    || (indices > 0 && Metas.has_open_meta e index_mark (Term.meta_count e.core))
    || List.exists has_inferred_type params
  in
  Metas.finish_declaration ~defer e mark;
  let limit = Term.meta_count e.core in
  (* A later constructor can fix the universe of an untyped parameter.
     Check its indices when the same header range is discharged in [data]. *)
  let deferred = defer && limit > mark in
  if Options.without_k e.options && not deferred then
    index_sorts e inner signature.first (Session.eval e inner term) sort;
  let spelling = Session.text e name in
  Session.fresh e name spelling Session.Definition;
  let id =
    add_global e ~name:spelling ~type_:(Context.close inner term)
      (Term.Datatype
         {
           Term.parameters = inner.level;
           indices;
           constructors = [||];
           record = is_record;
           eta = false;
           projections = [||];
           transport_parameters = [||];
           irrelevant = [||];
           positive = [||];
           defined = false;
         })
  in
  Session.Ids.replace e.session.datatype_sections id e.sections;
  if e.compile_time > 0 then Session.Ids.replace e.session.erased id ();
  if deferred then e.deferred <- (id, mark, limit) :: e.deferred;
  (* An abstract datatype hides its constructors; an opaque block leaves it
     transparent. *)
  if e.sealing = Session.Sealing_abstract then Session.seal e id;
  let written =
    List.fold_left
      (fun count (binding : Parse.binding) -> count + List.length binding.names)
      0 params
  in
  Session.Ids.replace e.session.generalized id
    (inner.level - ctx.Context.level - written);
  Session.declare e spelling (Session.global_entity id ctx.level 0);
  id

(* A definition that follows its signature names the parameters only: as in
   Agda's [bindParameters], it gives them no types and no modalities. *)
let untyped_parameters e (params : Parse.binding list) =
  List.iter
    (fun (binding : Parse.binding) ->
      match binding.names with
      | name :: _ when Option.is_some binding.type_ ->
          Session.fail e name
            ("unexpected type signature for parameter " ^ Session.text e name)
      | name :: _ when binding.irrelevant || Option.is_some binding.erasure ->
          Session.fail e name
            ("unexpected modality annotation in parameter "
           ^ Session.text e name)
      | _ -> ())
    params

let instantiate_parameters (e : Session.state) (ctx : Session.ctx) id =
  let type_ = ref (Term.global e.core id).Term.type_value in
  for slot = 0 to ctx.level - 1 do
    type_ :=
      Session.instantiate_pi e !type_ (Context.slot_value e.core ctx slot)
  done;
  !type_

(* A parameter that a definition names. [label] is the name that it selects by,
   as in [{label = name}]. *)
type written_parameter = {
  name : string;
  visibility : Term.visibility;
  label : string option;
}

let written_parameters e ~refuse_labels (binding : Parse.binding) =
  let visibility : Term.visibility =
    match binding.visibility with
    | Parse.Explicit -> Term.Explicit
    | Parse.Implicit -> Term.Implicit
    | Parse.Instance -> Term.Instance
  in
  let label =
    match binding.pattern with
    | Some { form = Parse.Named (label, _); _ } ->
        if refuse_labels then
          Session.fail e label "a record parameter cannot have a named pattern";
        Some (Session.text e label)
    | _ -> None
  in
  List.map
    (fun name -> { name = Operators.binder_spelling e name; visibility; label })
    binding.names

(* The name that a definition gives to the parameter [binder], and the written
   parameters that are left. *)
let take_name e ctx token (binder : Term.binder) domain written =
  let names_binder { visibility; label; _ } =
    visibility = binder.visibility
    && Option.fold ~none:true ~some:(String.equal binder.name) label
  in
  match written with
  | first :: rest when names_binder first -> (first.name, rest)
  | _ when binder.visibility <> Term.Explicit -> ("_", written)
  | { label = Some label; _ } :: _ ->
      Session.fail e token ("[NoParameterOfName] No parameter of name " ^ label)
  | _ ->
      Session.fail e token
        (Printf.sprintf
           "[ExpectedBindingForParameter] Expected binding for parameter %s : \
            %s"
           binder.name
           (Session.show e ctx domain))

(* As in Agda's [bindParameters], the definition binds only the parameters
   its header names: a written name goes to the next parameter of its
   visibility, a hidden parameter that is not written is bound without a
   name, and every visible parameter must be written, by a name or [_]. *)
let reopen_parameters ?(separate = false) e ctx id (params : Parse.binding list)
    token =
  let info = Option.get (Session.datatype_of e id) in
  let written =
    List.concat_map
      (written_parameters e ~refuse_labels:(info.record && separate))
      params
  in
  (* In a combined declaration, generalization introduces the first
     binders under their original names. A separate definition can
     rebind or omit them like any other hidden parameter. *)
  let generalized =
    if separate then 0
    else
      Option.value ~default:0
        (Session.Ids.find_opt e.Session.session.generalized id)
  in
  let first_written = ctx.Context.level + generalized in
  let rec bind (inner : Session.ctx) type_ written =
    if inner.level >= info.Term.parameters then (inner, written)
    else
      match Eval.force e.core type_ with
      | Term.VPi (binder, domain, closure) ->
          let name, written =
            if inner.level < first_written then (binder.Term.name, written)
            else take_name e inner token binder domain written
          in
          let name = if name = "_" then "" else name in
          let next = Session.bind e inner name binder domain in
          let result =
            Eval.instantiate e.core closure (Term.VRigid (inner.level, []))
          in
          bind next result written
      | _ -> raise (Term.Internal "datatype parameter telescope")
  in
  match bind ctx (instantiate_parameters e ctx id) written with
  | inner, [] -> inner
  | _, { label = Some label; _ } :: _ ->
      Session.fail e token ("[NoParameterOfName] No parameter of name " ^ label)
  | _ -> Session.fail e token "too many parameters in this definition"

let data_sort e (inner : Session.ctx) id =
  (* The datatype's sort, as a value over its parameters. *)
  let info = Option.get (Session.datatype_of e id) in
  let type_ = ref (instantiate_parameters e inner id) in
  let level = ref inner.level in
  for _ = 1 to info.Term.indices do
    type_ := Session.instantiate_pi e !type_ (Term.VRigid (!level, []));
    incr level
  done;
  let drop_indices sort =
    let term = Eval.quote e.Session.core !level sort in
    let rec dummies count env =
      if count = 0 then env
      else dummies (count - 1) ({ Term.operand_raw = Term.zero_level } :: env)
    in
    Eval.eval e.core (dummies info.indices inner.env) term
  in
  match Eval.force e.core !type_ with
  | Term.VSort (Term.VUniverse sort) -> Term.VUniverse (drop_indices sort)
  | Term.VSort (Term.VProposition sort) -> Term.VProposition (drop_indices sort)
  | Term.VSort (Term.VStrict sort) -> Term.VStrict (drop_indices sort)
  | Term.VSort
      ((Term.VOmega _ | Term.VProposition_omega _ | Term.VStrict_omega _) as
       sort) ->
      sort
  | _ -> raise (Term.Internal "datatype sort")

let existing_datatype e name =
  match Scope.find e.Session.scope (Session.text e name) with
  | Some { entity = Session.Global { id; _ }; _ } -> (
      match Session.datatype_of e id with
      | Some info when not info.Term.defined -> Some id
      | _ -> None)
  | _ -> None

(* Find or declare the header that a definition belongs to: its global, and
   the context of the parameters as the definition names them. *)
let open_definition ?(is_record = false) (e : Session.state) ctx token name
    params signature =
  let spelling = Session.text e name in
  match (signature, existing_datatype e name) with
  | Some signature, None ->
      let id = data_header e ctx token name params signature ~is_record in
      (id, reopen_parameters e ctx id params token)
  | Some _, Some id when List.mem id e.headers ->
      (* A mutual block declared this header ahead of the declaration. *)
      e.headers <- List.filter (fun other -> other <> id) e.headers;
      (id, reopen_parameters e ctx id params token)
  | Some _, Some _ -> Session.fail e name ("duplicate definition of " ^ spelling)
  | None, Some id ->
      untyped_parameters e params;
      (id, reopen_parameters ~separate:true e ctx id params token)
  | None, None ->
      let kind = if is_record then "record" else "datatype" in
      Session.fail e name
        (Printf.sprintf "the %s %s has no signature" kind spelling)

(* A signature alone: its definition must follow in this block. *)
let await_definition (e : Session.state) id name =
  if not (Session.is_pending e id) then e.pending <- (id, name) :: e.pending

let definition_found (e : Session.state) id =
  e.pending <- List.filter (fun (other, _) -> other <> id) e.pending

(* Require the solutions that the header left to its definition. Answers
   whether it left any. *)
let finish_header (e : Session.state) id =
  let own, others =
    List.partition (fun (owner, _, _) -> owner = id) e.deferred
  in
  e.deferred <- others;
  let deferred = own <> [] in
  if deferred then
    Metas.finish_declaration e (Term.meta_count e.core)
      ~also:(List.map (fun (_, first, last) -> (first, last)) own);
  deferred

(* Put the module of a datatype or record in scope, and export it. *)
let publish_module (e : Session.state) name space =
  e.scope <- Scope.add_module e.scope [ name ] space;
  if not e.private_ then e.exports <- Scope.add_module e.exports [ name ] space

(* A record in an index determines its arguments by projection. Only
   use a completed eta record in Set with all its projections available.
   Do not treat erased or irrelevant coordinates as evidence. *)
let invertible_record_index e id data (info : Term.datatype) count =
  info.defined && info.eta && info.indices = 0 && count > 0
  && Array.length info.projections = count
  && Array.length info.irrelevant = count
  && (not (Term.global e.Session.core data).Term.sealed)
  && (not (Session.Ids.mem e.session.coinductive data))
  && (not (Session.Ids.mem e.session.erased id))
  && (not (Array.exists Fun.id info.irrelevant))
  && (not (Array.exists (Session.Ids.mem e.session.erased) info.projections))
  && Indices.datatype_sort_is e data (function
       | Term.VUniverse _ -> true
       | _ -> false)

let rec application term args =
  match term with
  | Term.App (fn, arg) -> application fn (arg :: args)
  | _ -> (term, args)

(* Whether an index is built from constructors, numerals and fields used at
   most once. Mark the fields it uses in [seen]. *)
let rec is_linear e seen term =
  Term.tick e.Session.core;
  match application term [] with
  | Term.Var index, [] when index < Array.length seen && not seen.(index) ->
      seen.(index) <- true;
      true
  | Term.Lit (Term.Nat _ | Term.Wide_nat _), [] -> true
  | Term.Con id, arguments -> (
      let constructor = Session.constructor_of e id in
      let count = List.length arguments in
      let forced position =
        match constructor.Term.index_fields with
        | Some fields when Array.length fields = count ->
            fields.(count - 1 - position)
        | _ -> false
      in
      match Session.datatype_of e constructor.datatype with
      | Some ({ Term.record; Term.indices; _ } as info) ->
          ((not record)
          || invertible_record_index e id constructor.datatype info count)
          && (indices = 0 || Option.is_some constructor.index_fields)
          && (not
                (Session.Ids.mem e.session.higher_inductive constructor.datatype))
          && count = constructor.fields
          && List.for_all Fun.id
               (List.mapi
                  (fun position argument ->
                    forced position || is_linear e seen argument)
                  arguments)
      | _ -> false)
  | _ -> false

(* A linear pattern made of fields and ordinary constructors can be
   inverted by the datatype indices. The arguments that an indexed
   constructor's own indices fix, as [n] in [_∷_ {n} x xs], are determined
   by its other arguments and are skipped. Repeated fields, parameters
   and arbitrary applications require more than this first-order criterion. *)
let linear_index_fields e data (info : Term.datatype) fields type_ =
  if info.indices = 0 then None
  else
    let seen = Array.make fields false in
    let rec target = function
      | Term.Pi (_, _, body) -> target body
      | term -> term
    in
    (* StripSizeSuc in Agda's index unifier can peel matching size
       successors. Only strip at an index root, never as a constructor
       argument. Reuse the linearity check across all indices. *)
    let index = function
      | Term.App (Term.Def _, _) as term when Sizes.active e -> (
          match Sizes.size_index e term with
          | Some field -> is_linear e seen (Term.Var field)
          | None -> false)
      | term -> is_linear e seen term
    in
    let head, arguments = application (target type_) [] in
    let indices = Context.drop info.parameters arguments in
    (* The four arguments of PathP are never datatype indices. *)
    if
      head = Term.Def data
      && List.length indices = info.indices
      && List.for_all index indices
    then Some seen
    else None
