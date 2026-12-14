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

(* Test a path defined by interval clauses (such as refl) or by
   lambdas at fresh interior coordinates until we reach a point. *)
let rec constant_face e data slot type_ value =
  Core.tick e.Session.core;
  match Session.path_type e type_ with
  | None -> (
      match Core.force e.core value with
      | Core.VCon (id, []) ->
          let info = Session.constructor_of e id in
          info.Core.datatype = data && info.fields = 0
      | _ -> false)
  | Some (level, family, x, y) -> (
      let point = Core.VRigid (slot, []) in
      match Session.builtin e "PATHAPPLY" with
      | None -> false
      | Some apply ->
          let value =
            Core.apply_global e.core apply [ level; family; x; y; value; point ]
          in
          constant_face e data (slot + 1) (Core.apply e.core family point) value
      )

(* A successor prefix preserves the dependency of its tail. Require
   the tail itself to be a field bound before the first interval. *)
let rec fixed_natural e ~first ~limit value =
  Core.tick e.Session.core;
  match Core.force e.core value with
  | Core.VRigid (i, []) -> first <= i && i < limit
  | Core.VCon (c, [ n ]) when c = e.core.nat_suc ->
      let n = Core.force_operand e.Session.core n in
      fixed_natural e ~first ~limit n
  | _ -> false

(* An earlier line may be evaluated at an interval parameter before
   another path opens. Inside a square its coordinate can also combine
   those parameters and the one fresh interval. Keep both the interval
   expressions and the constructor nesting bounded. *)
let parameter_line e data ~first ~limit ~moving value =
  let rec coordinate fuel value =
    Core.tick e.Session.core;
    match Core.force e.core value with
    | Core.VRigid (slot, []) -> slot < first || (moving && slot = limit)
    | value when moving && fuel > 0 -> (
        match Core.interval_view e.core value with
        | Core.Interval_join (a, b) | Core.Interval_meet (a, b) ->
            coordinate (fuel - 1) a && coordinate (fuel - 1) b
        | _ -> false)
    | _ -> false
  in
  let earlier c args =
    let info = Session.constructor_of e c in
    info.Core.datatype = data && List.compare_length_with args info.fields = 0
  in
  let rec line nested value =
    match Core.path_constructor e.core value with
    | Some (c, _ :: args, Core.Line_faces (i, _, _)) ->
        earlier c args && coordinate 2 i
        && Core.for_all_values e.core (argument nested) args
    | _ -> false
  and argument nested value =
    Core.tick e.core;
    match Core.force e.core value with
    | Core.VRigid (slot, []) -> first <= slot && slot < limit
    | Core.VCon (c, args) when nested ->
        earlier c args && Indices.square_fields e ~first ~limit args
    | value -> nested && moving && line false value
  in
  first > 0 && line true (Core.force e.core value)

(* A point [c : A → D] can carry a loop [f x] in an earlier closed
   datatype A. Match the whole application, including its two endpoints.
   Both outer edges must compute to [c x] at a fresh coordinate. *)
let point_loop_square e data slot family left right x y =
  let core = e.Session.core in
  let force arg = Core.force core (Core.force_operand core arg) in
  let field arg =
    match force arg with Core.VRigid (i, []) -> i = slot - 1 | _ -> false
  in
  let coordinate arg =
    match force arg with
    | Core.VRigid (j, []) -> j = slot
    | point -> (
        match Core.interval_view core point with
        | Core.Interval_complement (Core.VRigid (j, [])) -> j = slot
        | _ -> false)
  in
  let applied_loop path =
    match force path with
    | Core.VBlocked (fn, [ Core.EApp arg ], blocker)
      when blocker = Core.rigid && fn < data && field arg -> (
        let entry = Core.global core fn in
        (not entry.sealed)
        &&
        match entry.definition with
        | Core.Function { tree = Some _; builtin = None; _ } -> true
        | _ -> false)
    | _ -> false
  in
  let closed_carrier line =
    let fresh = Core.VRigid (slot + 1, []) in
    match Core.force core (Core.apply core (force line) fresh) with
    | Core.VDef (carrier, []) when carrier >= 0 && carrier < data -> (
        match Session.datatype_of e carrier with
        | Some ty ->
            ty.defined && ty.parameters = 0 && ty.indices = 0 && not ty.record
        | None -> false)
    | _ -> false
  in
  let loop arg =
    match force arg with
    | Core.VDef
        ( op,
          [
            Core.EApp i;
            Core.EApp path;
            Core.EApp b;
            Core.EApp a;
            Core.EApp line;
            Core.EApp _;
          ] )
      when op = core.faces.path_elim ->
        field a && field b && coordinate i && applied_loop path
        && closed_carrier line
    | _ -> false
  in
  match (Core.force core x, Core.force core y) with
  | Core.VCon (c, [ a ]), Core.VCon (d, [ b ]) when c = d ->
      let info = Session.constructor_of e c in
      let fixed v =
        match Core.force core v with
        | Core.VCon (p, [ arg ]) -> p = c && field arg
        | _ -> false
      in
      let boundary endpoint edge =
        endpoint >= 0
        &&
        match
          Session.path_type e
            (Core.apply core family (Core.VDef (endpoint, [])))
        with
        | Some (level, family, a, b) ->
            fixed a && fixed b
            && fixed
                 (Core.apply_global core core.faces.path_elim
                    [ level; family; a; b; edge; Core.VRigid (slot, []) ])
        | _ -> false
      in
      info.datatype = data && info.fields = 1
      && ((field a && loop b) || (field b && loop a))
      && boundary core.faces.endpoints.zero left
      && boundary core.faces.endpoints.one right
  | _ -> false

(* Positivity inspects the two outer boundaries. Inside the family
   only a point or an earlier line applied to rigid fields may occur.
   The signature checker has already compared the four corners. *)
let constructor_square e data ~first slot family left right x y =
  let earlier constructor args =
    let info = Session.constructor_of e constructor in
    info.Core.datatype = data && List.compare_length_with args info.fields = 0
  in
  let boundary name value =
    match Core.force e.Session.core value with
    | Core.VCon (id, args) -> (slot <> 0 || args = []) && earlier id args
    | Core.VLam (_, body) when first > 0 ->
        parameter_line e data ~first ~limit:slot ~moving:true
          (Core.instantiate e.core body (Core.VRigid (slot, [])))
    | _ when slot <> 0 -> false
    | _ -> (
        match Session.builtin e name with
        | Some side ->
            constant_face e data slot
              (Core.apply e.core family (Core.VDef (side, [])))
              value
        | None -> false)
  in
  let point value =
    match Core.force e.core value with
    | Core.VCon (id, args) ->
        earlier id args && Indices.square_fields e ~first ~limit:slot args
    | _ -> false
  in
  (* A point may wrap a single earlier line, as in [up (unit xs i)].
     Its siblings and the opposite point remain fixed. Admit at most
     one further layer of saturated points with fixed arguments. *)
  let wrapped value =
    let fixed arg =
      Core.tick e.core;
      match Core.force e.core arg with
      | Core.VRigid (i, ([] | [ Core.EProj _ ])) when i < first -> true
      | arg -> fixed_natural e ~first ~limit:slot arg
    in
    let rec fields moving = function
      | [] -> Some moving
      | arg :: rest -> (
          let arg = Core.force_operand e.Session.core arg in
          Core.tick e.core;
          match Core.force e.core arg with
          | Core.VCon (id, args) when earlier id args ->
              if Core.for_all_values e.Session.core fixed args then
                fields moving rest
              else None
          | arg when fixed arg -> fields moving rest
          | arg
            when (not moving) && Indices.line_side e data ~first ~limit:slot arg
            ->
              fields true rest
          | _ -> None)
    in
    match Core.force e.core value with
    | Core.VCon (id, args) when earlier id args -> fields false args
    | _ -> None
  in
  let x_line = Indices.line_side e data ~first ~limit:slot x
  and y_line = Indices.line_side e data ~first ~limit:slot y in
  (((slot = 0 || x_line || y_line) && (x_line || point x) && (y_line || point y))
  || parameter_line e data ~first ~limit:slot ~moving:true x
     && parameter_line e data ~first ~limit:slot ~moving:true y
  || slot > first
     &&
     match (wrapped x, wrapped y) with
     | Some true, Some false | Some false, Some true -> true
     | _ -> false)
  && boundary "IZERO" left && boundary "IONE" right
  || first = 0 && slot = 1
     && (Core.datatype_info e.core data).indices = 0
     && e.core.operand_capture = None
     && (not (Core.rewriting_active e.core))
     && point_loop_square e data slot family left right x y

(* A cube without constructor fields may join two earlier squares.
   At a fresh coordinate, its middle edges are earlier constructors
   or earlier squares applied at that coordinate. Only fixed parameters
   may occur in the faces hidden inside the path family. *)
let constructor_cube e data slot left right edge x y =
  let fixed value =
    Core.tick e.Session.core;
    match Core.force e.core value with
    | Core.VRigid (i, ([] | [ Core.EProj _ ])) -> i < slot
    | _ -> false
  in
  let earlier id args =
    let info = Session.constructor_of e id in
    info.Core.datatype = data
    && List.compare_length_with args info.fields = 0
    && Core.for_all_values e.Session.core fixed args
  in
  let face value =
    match Core.force e.core value with
    | Core.VCon (id, args) -> earlier id args
    | _ -> false
  in
  let side value =
    (* [path_constructor] takes the interval argument from the value it
       observed. *)
    match Core.path_constructor e.core (Core.force e.core value) with
    | Some
        ( id,
          { Core.operand_raw = Core.VRigid (i, []) } :: args,
          Core.Line_faces _ ) ->
        i = slot && earlier id args
    | _ -> face value
  in
  if face left && face right && side x && side y then
    match
      Session.path_type e (Core.apply e.core edge (Core.VRigid (slot + 1, [])))
    with
    | Some (_, family, a, b) when face a && face b -> (
        let carrier = Core.apply e.core family (Core.VRigid (slot + 2, [])) in
        match Core.force e.core carrier with
        | Core.VDef (id, _) when id = data -> Some carrier
        | _ -> None)
    | _ -> None
  else None

(* Upstream checks that each argument of a constructor fits in the
   datatype's sort while it checks the constructor's type ([fitsIn]), so
   that check may solve the level of an argument's type before unsolved
   metavariables are reported. The combined sort of a dependent type can
   hide such a level behind a postponed equation, so compare the sort of
   each argument in its own context. Only a sort that does not yet fit
   and still has a metavariable needs this. *)
let solve_constructor_levels e ~first (inner : Session.ctx) type_
    constructor_sort sort =
  let core = e.Session.core in
  let rec visit (ctx : Session.ctx) type_ =
    match Core.force core type_ with
    | Core.VPi (binder, domain, closure) ->
        (match Kernel.infer_sort e ctx (Core.quote core ctx.level domain) with
        | domain_sort ->
            Core.solve_sort_leq
              ~open_sort:(Sizes.open_sort_level e ~first)
              core ctx.level domain_sort sort
        | exception (Kernel.Ill_typed _ | Kernel.Unsolved_metavariable) -> ());
        visit
          (Session.bind e ctx "" binder domain)
          (Core.instantiate core closure (Core.VRigid (ctx.level, [])))
    | _ -> ()
  in
  if
    Session.sort_has_meta e inner.level constructor_sort
    && not (Core.sort_leq core inner.level constructor_sort sort)
  then visit inner type_

let data e ctx token name params signature constructors =
  let id, inner =
    match (signature, existing_datatype e name) with
    | Some signature, None ->
        let id = data_header e ctx token name params signature in
        (id, reopen_parameters e ctx id params token)
    | Some _, Some id when List.mem id e.Session.headers ->
        (* A mutual block declared this header ahead of the declaration. *)
        e.headers <- List.filter (fun other -> other <> id) e.headers;
        (id, reopen_parameters e ctx id params token)
    | Some _, Some _ ->
        Session.fail e name ("duplicate definition of " ^ Session.text e name)
    | None, Some id ->
        untyped_parameters e params;
        (id, reopen_parameters e ctx id params token)
    | None, None ->
        Session.fail e name
          ("the datatype " ^ Session.text e name ^ " has no signature")
  in
  match constructors with
  | None ->
      (* A signature alone: the constructors must follow in this block. *)
      if not (Session.is_pending e id) then e.pending <- (id, name) :: e.pending
  | Some constructors ->
      e.pending <- List.filter (fun (other, _) -> other <> id) e.pending;
      let info = Option.get (Session.datatype_of e id) in
      if info.Core.record then
        Session.fail e name "a record cannot be defined as a datatype";
      let sort = data_sort e inner id in
      let pending_sorts = ref [] in
      let check_constructor_sort ~defer origin constructor_sort =
        if not (Core.sort_leq e.core inner.Context.level constructor_sort sort)
        then
          if
            defer
            && List.exists (fun (other, _, _) -> other = id) e.deferred
            && (Session.sort_has_meta e inner.level constructor_sort
               || Session.sort_has_meta e inner.level sort)
          then pending_sorts := (origin, constructor_sort) :: !pending_sorts
          else
            Session.fail e origin
              "this constructor does not fit in the universe of its datatype"
      in
      let ids = ref [] in
      let count = ref 0 in
      let names = ref [] in
      let spellings = ref (Session.Spellings.of_list []) in
      let origins = ref [] in
      let written = ref [] in
      let instance_names = instance_constructors constructors in
      let instances = ref [] in
      let outer_scope = e.scope in
      let cubical = Options.cubical e.options = `Full in
      List.iter
        (fun (declaration : Parse.declaration) ->
          match declaration.decl with
          | Parse.Signature
              { names = constructor_names; type_; erasure; tactic; _ } ->
              Definitions.refuse_tactic e tactic;
              List.iter
                (fun constructor_name ->
                  let mark = Core.meta_count e.core in
                  let locals = Core.global_count e.core in
                  (* A higher inductive type: a constructor whose type
                     names an earlier constructor, or builds a path. *)
                  let higher_inductive () =
                    Session.unsupported e constructor_name
                      "higher inductive types (path constructors)"
                  in
                  let signature () =
                    let earlier token =
                      List.mem (Session.text e token) !names
                      && Lex.kind e.tokens token = Lex.Name
                    in
                    let rec mentions token =
                      token <= type_.last
                      && (earlier token || mentions (token + 1))
                    in
                    match
                      Generalization.signature ~sorts:true ~constructor:id
                        ~compile_time:(not (Options.without_k e.options))
                        e inner type_
                    with
                    | result -> result
                    | exception (Session.Error _ as error)
                      when Options.cubical e.options <> `None
                           && mentions type_.first ->
                        ignore error;
                        higher_inductive ()
                  in
                  let term, inferred_sort, generalized = signature () in
                  let constructor_sort () =
                    if generalized = 0 then inferred_sort
                    else
                      (* The added hidden arguments are constructor fields.
                         Include their domains in the universe check. *)
                      try Kernel.core_sort e inner term
                      with Kernel.Ill_typed reason ->
                        Session.fail e constructor_name
                          ("the constructor type is not well-formed after \
                            generalization: " ^ reason)
                  in
                  let cumulative = Options.cumulativity e.options in
                  let early_sort =
                    if cumulative then None else Some (constructor_sort ())
                  in
                  let value = Session.eval e inner term in
                  let rec peel level fields type_ =
                    match Core.force e.core type_ with
                    | Core.VPi (_, _, closure) ->
                        peel (level + 1) (fields + 1)
                          (Core.instantiate e.core closure
                             (Core.VRigid (level, [])))
                    | Core.VDef (target, spine) when target = id ->
                        let arguments = Session.arguments_of_spine e spine in
                        List.iteri
                          (fun slot argument ->
                            if slot < info.parameters then
                              let parameter =
                                Context.slot_value e.Session.core inner slot
                              in
                              let fixes_parameter () =
                                if cumulative then
                                  try
                                    Core.equate e.core level argument parameter;
                                    true
                                  with Core.Mismatch -> false
                                else
                                  Core.try_equate e.core level argument
                                    parameter
                              in
                              if
                                not
                                  (Core.convertible e.core level argument
                                     parameter
                                  || fixes_parameter ())
                              then
                                Session.fail e type_position
                                  "a constructor must target its datatype \
                                   applied to the declared parameters")
                          arguments;
                        fields
                    | other when Session.path_type e other <> None -> (
                        (* Examine the family at a fresh point, not just
                           at its endpoints. Only a constant application
                           of the declared type is a target here. *)
                        let _, family, left, right =
                          Option.get (Session.path_type e other)
                        in
                        let field_endpoint = function
                          | Core.VRigid (slot, []) ->
                              slot >= inner.level && slot < level
                          | _ -> false
                        in
                        if not cubical then higher_inductive ();
                        (* Positivity inspects the outer edges separately.
                           Keep the corners inside the family to saturated
                           points and rigid applications of fields. *)
                        let endpoint ~corner value =
                          let rec visit pending value =
                            Core.tick e.core;
                            match Core.force e.core value with
                            | Core.VCon (constructor, fields) ->
                                let point =
                                  Session.constructor_of e constructor
                                in
                                point.Core.datatype = id
                                && List.compare_length_with fields point.fields
                                   = 0
                                && ((not corner)
                                   ||
                                   match fields with
                                   | [ child ] ->
                                       let child =
                                         Core.force_operand e.Session.core child
                                       in
                                       visit pending child
                                   | _ -> next (List.rev_append fields pending)
                                   )
                            | Core.VRigid (slot, [ Core.EProj _ ])
                              when corner && slot < inner.level ->
                                (* A projection of a datatype parameter is
                                   fixed before any path coordinate opens. *)
                                next pending
                            | Core.VRigid (slot, Core.EApp arg :: projections)
                              when Indices.field_access ~corner projections ->
                                let arg =
                                  Core.force_operand e.Session.core arg
                                in
                                Indices.applied_field e ~corner
                                  ~first:inner.level ~limit:level slot arg
                                && next pending
                            | value ->
                                (field_endpoint value
                                || (not corner) && info.indices = 0
                                   && parameter_line e id ~first:inner.level
                                        ~limit:level ~moving:false value)
                                && next pending
                          and next = function
                            | [] -> true
                            | child :: rest ->
                                visit rest
                                  (Core.force_operand e.Session.core child)
                          in
                          visit [] value
                        in
                        let rec open_path depth family left right =
                          let target =
                            Core.apply e.core family (Core.VRigid (depth, []))
                          in
                          match Core.force e.core target with
                          | Core.VPi
                              ( {
                                  Core.visibility = Core.Explicit;
                                  Core.irrelevant = false;
                                  Core.erased = false;
                                  _;
                                },
                                _,
                                body )
                            when depth = level
                                 && not
                                      (Core.free_in 0
                                         (Core.quote e.core (depth + 1) target))
                            ->
                              let arg = Core.VRigid (depth + 1, []) in
                              let point fn =
                                match
                                  Core.force e.core (Core.apply e.core fn arg)
                                with
                                | Core.VCon _ as pt -> endpoint ~corner:false pt
                                | _ -> false
                              in
                              if not (point left && point right) then
                                higher_inductive ();
                              (depth + 2, Core.instantiate e.core body arg)
                          | _ -> (
                              let nested = Session.path_type e target in
                              (* A relation parameter of the carrier can
                                 determine hidden vertices of an earlier
                                 line. Retry their equations before asking
                                 whether the square uses only rigid fields. *)
                              (match nested with
                              | Some (_, edge, _, _)
                                when depth = level && fields > 0
                                     && info.parameters > 0 && info.indices = 0
                                     && Core.postponed e.core <> [] -> (
                                  let carrier =
                                    Core.apply e.core edge
                                      (Core.VRigid (depth + 1, []))
                                  in
                                  match Core.force e.core carrier with
                                  | Core.VDef (data, _) when data = id ->
                                      ignore (peel (depth + 2) fields carrier);
                                      Metas.retry_equations e
                                  | _ -> ())
                              | _ -> ());
                              match nested with
                              | None ->
                                  if
                                    not
                                      (endpoint ~corner:false left
                                      && endpoint ~corner:false right)
                                  then higher_inductive ();
                                  (depth + 1, target)
                              | Some (_, edge, x, y)
                                when depth = level
                                     && constructor_square e id
                                          ~first:inner.level depth family left
                                          right x y
                                     && not
                                          (Core.free_in 0
                                             (Core.quote e.core (depth + 1) edge))
                                ->
                                  ( depth + 2,
                                    Core.apply e.core edge
                                      (Core.VRigid (depth + 1, [])) )
                              | Some (_, edge, x, y) -> (
                                  let cube =
                                    if
                                      depth = level && fields = 0
                                      && info.indices = 0
                                    then
                                      constructor_cube e id level left right
                                        edge x y
                                    else None
                                  in
                                  match cube with
                                  | Some target -> (depth + 3, target)
                                  | None ->
                                      if
                                        Core.free_in 0
                                          (Core.quote e.core (depth + 1) target)
                                      then higher_inductive ();
                                      if
                                        field_endpoint left
                                        && field_endpoint right
                                        && field_endpoint x && field_endpoint y
                                        || level = 0
                                           && constant_face e id (depth + 1)
                                                target left
                                           && constant_face e id (depth + 1)
                                                target right
                                      then open_path (depth + 1) edge x y
                                      else if
                                        depth = level && endpoint ~corner:true x
                                        && endpoint ~corner:true y
                                      then
                                        ( depth + 2,
                                          Core.apply e.core edge
                                            (Core.VRigid (depth + 1, [])) )
                                      else higher_inductive ()))
                        in
                        let level, target = open_path level family left right in
                        match Core.force e.core target with
                        | Core.VDef (data, spine) when data = id ->
                            (* A field bound before the first interval stays
                               fixed, including under a parameter application.
                               Keep the whole application for index unification.
                               The parameter need not be injective. *)
                            (if info.indices > 0 then
                               let indices =
                                 Context.drop info.parameters
                                   (Session.arguments_of_spine e spine)
                               in
                               (* Projections do not introduce a coordinate.
                                  Each application must still use a bare
                                  field bound before the path. *)
                               let fixed = function
                                 | Core.VRigid (slot, (_ :: _ as spine))
                                   when slot < inner.level ->
                                     List.for_all
                                       (fun elim ->
                                         Core.tick e.core;
                                         match elim with
                                         | Core.EProj _ -> true
                                         | Core.EApp field ->
                                             let field =
                                               Core.force_operand e.Session.core
                                                 field
                                             in
                                             field_endpoint
                                               (Core.force e.core field))
                                       spine
                                 | value ->
                                     fixed_natural e ~first:inner.level
                                       ~limit:(inner.level + fields) value
                               in
                               if
                                 List.compare_length_with indices info.indices
                                 <> 0
                                 || not (List.for_all fixed indices)
                               then higher_inductive ());
                            Session.Ids.replace e.session.higher_inductive id ();
                            peel level fields target
                        | _ -> higher_inductive ())
                    | other ->
                        Session.fail e type_position
                          ("a constructor must build " ^ Session.text e name
                         ^ ", not "
                          ^ Session.render_term e
                              (Context.generic_names level)
                              (Core.quote e.core level other))
                  and type_position = type_.first in
                  (* The result fixes any omitted datatype parameters, which
                     may still occur in the type of an inferred field. *)
                  let fields = peel inner.level 0 value in
                  Option.iter
                    (fun constructor_sort ->
                      solve_constructor_levels e ~first:mark inner value
                        constructor_sort sort)
                    early_sort;
                  Metas.finish_declaration e mark;
                  (* A level in a generalized constructor can still look
                     dependent until the target fixes its parameters. *)
                  let constructor_sort =
                    match early_sort with
                    | Some sort -> sort
                    | None -> constructor_sort ()
                  in
                  check_constructor_sort ~defer:true type_.first
                    constructor_sort;
                  let spelling = Session.text e constructor_name in
                  if Session.Spellings.mem spelling !spellings then
                    Session.fail e constructor_name
                      ("duplicate constructor " ^ spelling);
                  Session.fresh e constructor_name spelling Session.Constructor;
                  origins := type_.first :: !origins;
                  let type_ = Session.quote e inner value in
                  let index_fields =
                    linear_index_fields e id info fields type_
                  in
                  let closed = Context.close_hidden inner type_ in
                  written :=
                    (Context.close_hidden inner term, locals) :: !written;
                  let constructor =
                    Core.add_global e.core
                      ~name:(Session.qualified e spelling)
                      ~type_:closed
                      ~type_value:(Core.eval e.core [] closed)
                      (Core.Constructor
                         {
                           Core.datatype = id;
                           Core.ordinal = !count;
                           Core.parameters = inner.level;
                           Core.fields;
                           Core.index_fields;
                         })
                  in
                  if e.root then
                    e.session.definitions <- e.session.definitions + 1;
                  ids := constructor :: !ids;
                  (if cubical then
                     (* Later path endpoints can name earlier points. Keep
                       overloads local until positivity has been checked. *)
                     let entry =
                       Scope.entry
                         (Session.plain_constructors [ constructor ])
                         (Session.pending_fixity e spelling)
                     in
                     e.scope <-
                       Scope.add e.scope spelling
                         (Session.add_overloads entry
                            (Scope.find e.scope spelling)));
                  if Option.is_some erasure || e.compile_time > 0 then
                    Session.Ids.replace e.session.erased constructor ();
                  if List.mem constructor_name instance_names then
                    instances := (constructor_name, constructor) :: !instances;
                  incr count;
                  names := spelling :: !names;
                  spellings := Session.Spellings.add spelling !spellings)
                constructor_names
          | _ ->
              Session.fail e declaration.token
                "only constructor signatures can appear in a datatype")
        (flatten_instances constructors);
      if cubical then e.scope <- outer_scope;
      let ids = List.rev !ids in
      let names = List.rev !names in
      info.constructors <- Array.of_list ids;
      Positivity.complete
        ~written:(Array.of_list (List.rev !written))
        e token
        (Array.of_list (List.rev !origins))
        id;
      info.defined <- true;
      (let own, others =
         List.partition (fun (other, _, _) -> other = id) e.deferred
       in
       e.deferred <- others;
       if own <> [] then (
         Metas.finish_declaration e (Core.meta_count e.core)
           ~also:(List.map (fun (_, first, last) -> (first, last)) own);
         if info.indices > 0 && Options.without_k e.options then
           let origin =
             match signature with Some x -> x.first | None -> name
           in
           index_sorts e inner origin (instantiate_parameters e inner id) sort);
       (* A constructor preceding the one that solved the level still has
          to fit. Retry only blocked comparisons, in declaration order. *)
       List.iter
         (fun (origin, sort) -> check_constructor_sort ~defer:false origin sort)
         (List.rev !pending_sorts));
      List.iter
        (fun (token, constructor) -> Instances.register e token constructor)
        (List.rev !instances);
      let space =
        List.fold_left2
          (fun space name constructor ->
            Scope.add space name
              (Scope.entry
                 (Session.plain_constructors [ constructor ])
                 (Session.pending_fixity e name)))
          (Scope.empty ()) names ids
        |> fun space ->
        Scope.identify space (Session.qualified e (Session.text e name))
      in
      List.iter2
        (fun name constructor ->
          Session.declare e name (Session.plain_constructors [ constructor ]))
        names ids;
      let space = Scope.name_module space (Session.text e name) in
      e.scope <- Scope.add_module e.scope [ Session.text e name ] space;
      if not e.private_ then
        e.exports <- Scope.add_module e.exports [ Session.text e name ] space;
      Positivity.close e
