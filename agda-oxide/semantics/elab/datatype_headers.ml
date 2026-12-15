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
    | Core.VProposition level -> Core.VUniverse level
    | sort -> sort
  in
  let rec check ctx type_ =
    match Core.force e.Session.core type_ with
    | Core.VPi (binder, domain, closure) ->
        let index_sort =
          try Kernel.core_sort e ctx (Session.quote e ctx domain)
          with Kernel.Ill_typed reason ->
            Session.fail e token
              ("the sort of the index " ^ Session.show e ctx domain
             ^ " is not known: " ^ reason)
        in
        (* Size indices are allowed (Agda's [checkIndexSorts]). *)
        if
          (match index_sort with Core.VSize_universe -> false | _ -> true)
          && not (Core.sort_leq e.core ctx.Context.level index_sort sort)
        then
          Session.fail e token
            ("without K, the index " ^ Session.show e ctx domain ^ " of sort "
            ^ Session.show e ctx (Core.VSort index_sort)
            ^ " does not fit in the datatype's sort "
            ^ Session.show e ctx (Core.VSort sort));
        check
          (Session.bind e ctx binder.Core.name binder domain)
          (Core.instantiate e.core closure (Core.VRigid (ctx.level, [])))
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

let data_header ?(is_record = false) e ctx token name params
    (signature : Parse.expr) =
  let mark = Core.meta_count e.Session.core in
  let inner =
    if is_record then
      Telescopes.bind_parameters ~generalize:true ~signature e ctx params
    else Telescopes.bind_parameters ~generalize:true e ctx params
  in
  let written =
    List.fold_left
      (fun count (binding : Parse.binding) -> count + List.length binding.names)
      0 params
  in
  let term =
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
  in
  (* Count the indices and find the sort the datatype lives in. *)
  let rec peel level count type_ =
    match Core.force e.core type_ with
    | Core.VPi (_, _, closure) ->
        peel (level + 1) (count + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | Core.VSort Core.VSize_universe ->
        Session.fail e signature.first
          ("The universe SizeUniv of " ^ Session.text e name
         ^ " does not admit data or record declarations")
    | Core.VSort sort -> (count, level, sort)
    | other ->
        Session.fail e signature.first
          (Session.render_term e
             (Context.generic_names level)
             (Core.quote e.core level other)
          ^ " is not a sort")
  in
  let indices, level, sort =
    peel inner.Context.level 0 (Session.eval e inner term)
  in
  if sort = Core.VLevel_universe then
    Session.fail e signature.first
      "LevelUniv does not admit data or record definitions";
  if is_record && indices <> 0 then
    Session.fail e signature.first "a record type cannot have indices";
  let sort_term = Core.quote e.core level (Core.VSort sort) in
  for index = 0 to indices - 1 do
    if Core.free_in index sort_term then
      Session.fail e signature.first
        "the sort of a datatype cannot depend on its indices"
  done;
  (* Constructors can determine an omitted parameter type or a shared
     annotation such as [(x y : _)]. Keep the original metavariable for
     the whole group and require its solution at the end of the datatype. *)
  let rec inferred (annotation : Parse.expr) =
    match annotation.form with
    | Parse.Underscore -> true
    | Parse.Paren inner -> inferred inner
    | _ -> false
  in
  let defer =
    is_record
    || List.exists
         (fun (binding : Parse.binding) ->
           Option.fold ~none:true ~some:inferred binding.type_)
         params
  in
  Metas.finish_declaration ~defer e mark;
  let limit = Core.meta_count e.core in
  (* A later constructor can fix the universe of an untyped parameter.
     Check its indices when the same header range is discharged in [data]. *)
  let deferred = defer && limit > mark in
  if Options.without_k e.options && not deferred then
    index_sorts e inner signature.first (Session.eval e inner term) sort;
  let spelling = Session.text e name in
  Session.fresh e name spelling Session.Definition;
  let closed = Context.close inner term in
  let id =
    Core.add_global e.core
      ~name:(Session.qualified e spelling)
      ~type_:closed
      ~type_value:(Core.eval e.core [] closed)
      (Core.Datatype
         {
           Core.parameters = inner.level;
           Core.indices;
           Core.constructors = [||];
           Core.record = is_record;
           Core.eta = false;
           Core.projections = [||];
           Core.transport_parameters = [||];
           Core.irrelevant = [||];
           Core.positive = [||];
           Core.defined = false;
         })
  in
  if e.root then e.session.definitions <- e.session.definitions + 1;
  Session.Ids.replace e.session.datatype_sections id e.sections;
  if e.compile_time > 0 then Session.Ids.replace e.session.erased id ();
  if deferred then e.deferred <- (id, mark, limit) :: e.deferred;
  (* An abstract datatype hides its constructors; an opaque block leaves it
     transparent. *)
  if e.sealing = Session.Sealing_abstract then Session.seal e id;
  Session.Ids.replace e.session.generalized id
    (inner.level - ctx.Context.level - written);
  Session.declare e spelling (Session.global_entity id ctx.level 0);
  ignore token;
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

let instantiate_parameters e (ctx : Session.ctx) id =
  let type_ = ref (Core.global e.Session.core id).Core.type_value in
  for slot = 0 to ctx.Context.level - 1 do
    type_ :=
      Session.instantiate_pi e !type_
        (Context.slot_value e.Session.core ctx slot)
  done;
  !type_

(* As in Agda's [bindParameters], the definition binds only the parameters
   its header names: a written name goes to the next parameter of its
   visibility, a hidden parameter that is not written is bound without a
   name, and every visible parameter must be written, by a name or [_]. *)
let reopen_parameters e ctx id (params : Parse.binding list) token =
  let info = Option.get (Session.datatype_of e id) in
  let names =
    List.concat_map
      (fun (binding : Parse.binding) ->
        let visibility : Core.visibility =
          match binding.visibility with
          | Parse.Explicit -> Core.Explicit
          | Parse.Implicit -> Core.Implicit
          | Parse.Instance -> Core.Instance
        in
        let label =
          match binding.pattern with
          | Some { form = Parse.Named (label, _); _ } ->
              Some (Session.text e label)
          | _ -> None
        in
        List.map
          (fun name -> (Operators.binder_spelling e name, visibility, label))
          binding.names)
      params
  in
  let type_ = ref (instantiate_parameters e ctx id) in
  let inner = ref ctx in
  let names = ref names in
  (* Parameters that came from generalizable variables keep those names; the
     names written here are for the parameters that were written there. *)
  let generalized =
    Option.value ~default:0
      (Session.Ids.find_opt e.Session.session.generalized id)
  in
  let no_parameter label =
    Session.fail e token ("[NoParameterOfName] No parameter of name " ^ label)
  in
  for position = ctx.Context.level to info.Core.parameters - 1 do
    match Core.force e.core !type_ with
    | Core.VPi (binder, domain, closure) ->
        let name =
          if position - ctx.level < generalized then binder.Core.name
          else
            match !names with
            | (name, visibility, label) :: rest
              when visibility = binder.visibility
                   &&
                   match label with
                   | None -> true
                   | Some label -> String.equal label binder.name ->
                names := rest;
                name
            | _ when binder.visibility <> Core.Explicit -> "_"
            | (_, _, Some label) :: _ -> no_parameter label
            | _ ->
                Session.fail e token
                  (Printf.sprintf
                     "[ExpectedBindingForParameter] Expected binding for \
                      parameter %s : %s"
                     binder.name
                     (Session.show e !inner domain))
        in
        let variable = Core.VRigid (!inner.Context.level, []) in
        inner :=
          Session.bind e !inner (if name = "_" then "" else name) binder domain;
        type_ := Core.instantiate e.core closure variable
    | _ -> raise (Core.Internal "datatype parameter telescope")
  done;
  (match !names with
  | [] -> ()
  | (_, _, Some label) :: _ -> no_parameter label
  | _ -> Session.fail e token "too many parameters in this definition");
  !inner

let data_sort e (inner : Session.ctx) id =
  (* The datatype's sort, as a value over its parameters. *)
  let info = Option.get (Session.datatype_of e id) in
  let type_ = ref (instantiate_parameters e inner id) in
  let level = ref inner.Context.level in
  for _ = 1 to info.Core.indices do
    type_ := Session.instantiate_pi e !type_ (Core.VRigid (!level, []));
    incr level
  done;
  let drop_indices sort =
    let term = Core.quote e.Session.core !level sort in
    let rec dummies count env =
      if count = 0 then env
      else dummies (count - 1) ({ Core.operand_raw = Core.zero_level } :: env)
    in
    Core.eval e.core (dummies info.indices inner.env) term
  in
  match Core.force e.core !type_ with
  | Core.VSort (Core.VUniverse sort) -> Core.VUniverse (drop_indices sort)
  | Core.VSort (Core.VProposition sort) -> Core.VProposition (drop_indices sort)
  | Core.VSort (Core.VStrict sort) -> Core.VStrict (drop_indices sort)
  | Core.VSort
      ((Core.VOmega _ | Core.VProposition_omega _ | Core.VStrict_omega _) as
       sort) ->
      sort
  | _ -> raise (Core.Internal "datatype sort")

let existing_datatype e name =
  match Scope.find e.Session.scope (Session.text e name) with
  | Some { entity = Session.Global { id; _ }; _ } -> (
      match Session.datatype_of e id with
      | Some info when not info.Core.defined -> Some id
      | _ -> None)
  | _ -> None

(* A record in an index determines its arguments by projection. Only
   use a completed eta record in Set with all its projections available.
   Do not treat erased or irrelevant coordinates as evidence. *)
let invertible_record_index e id data (info : Core.datatype) count =
  info.defined && info.eta && info.indices = 0 && count > 0
  && Array.length info.projections = count
  && Array.length info.irrelevant = count
  && (not (Core.global e.Session.core data).Core.sealed)
  && (not (Session.Ids.mem e.session.coinductive data))
  && (not (Session.Ids.mem e.session.erased id))
  && (not (Array.exists Fun.id info.irrelevant))
  && (not (Array.exists (Session.Ids.mem e.session.erased) info.projections))
  && Indices.datatype_sort_is e data (function
       | Core.VUniverse _ -> true
       | _ -> false)

(* A linear pattern made of fields and ordinary constructors can be
   inverted by the datatype indices. The arguments that an indexed
   constructor's own indices fix, as [n] in [_∷_ {n} x xs], are determined
   by its other arguments and are skipped. Repeated fields, parameters
   and arbitrary applications require more than this first-order criterion. *)
let linear_index_fields e data (info : Core.datatype) fields type_ =
  if info.Core.indices = 0 then None
  else
    let seen = Array.make fields false in
    let rec target = function
      | Core.Pi (_, _, body) -> target body
      | term -> term
    in
    let rec application term args =
      match term with
      | Core.App (fn, arg) -> application fn (arg :: args)
      | _ -> (term, args)
    in
    let rec linear term =
      Core.tick e.Session.core;
      match application term [] with
      | Core.Var index, [] when index < fields && not seen.(index) ->
          seen.(index) <- true;
          true
      | Core.Lit (Core.Nat _ | Core.Wide_nat _), [] -> true
      | Core.Con id, arguments -> (
          let constructor = Session.constructor_of e id in
          let count = List.length arguments in
          let forced position =
            match constructor.Core.index_fields with
            | Some fields when Array.length fields = count ->
                fields.(count - 1 - position)
            | _ -> false
          in
          match Session.datatype_of e constructor.datatype with
          | Some ({ Core.record; Core.indices; _ } as info) ->
              ((not record)
              || invertible_record_index e id constructor.datatype info count)
              && (indices = 0 || Option.is_some constructor.index_fields)
              && (not
                    (Session.Ids.mem e.session.higher_inductive
                       constructor.datatype))
              && count = constructor.fields
              && List.for_all Fun.id
                   (List.mapi
                      (fun position argument ->
                        forced position || linear argument)
                      arguments)
          | _ -> false)
      | _ -> false
    in
    (* StripSizeSuc in Agda's index unifier can peel matching size
       successors. Only strip at an index root, never as a constructor
       argument. Reuse the linearity check across all indices. *)
    let index = function
      | Core.App (Core.Def _, _) as term when Sizes.active e -> (
          match Sizes.size_index e term with
          | Some field -> linear (Core.Var field)
          | None -> false)
      | term -> linear term
    in
    let head, arguments = application (target type_) [] in
    let indices = Context.drop info.parameters arguments in
    (* The four arguments of PathP are never datatype indices. *)
    if
      head = Core.Def data
      && List.length indices = info.indices
      && List.for_all index indices
    then Some seen
    else None
