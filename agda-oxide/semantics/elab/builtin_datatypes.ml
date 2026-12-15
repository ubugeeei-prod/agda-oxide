(* Agda's own condition on an EQUALITY binding, from [bindBuiltinEquality]:
   a datatype whose type ends in [(x y : A) → Set _], with one constructor
   that takes at most one argument of the last parameter's type and relates
   the last variable in scope to itself. *)
let equality_problem e id (info : Core.datatype) =
  let core = e.Session.core in
  let rec telescope size domains value =
    match Core.force core value with
    | Core.VPi (_, domain, body) ->
        telescope (size + 1) (domain :: domains)
          (Core.instantiate core body (Core.VRigid (size, [])))
    | target -> (size, domains, target)
  in
  let variable level value =
    match Core.force core value with
    | Core.VRigid (found, []) -> found = level
    | _ -> false
  in
  let size, domains, _ = telescope 0 [] (Core.global core id).Core.type_value in
  match domains with
  | last :: previous :: _
    when variable (size - 3) previous && variable (size - 3) last -> (
      if info.Core.record then
        Some "EQUALITY must be a data type with a single constructor"
      else
        let size, domains, target =
          telescope 0 []
            (Core.global core info.constructors.(0)).Core.type_value
        in
        let arguments_fit =
          match size - info.parameters with
          | 0 -> true
          | 1 -> variable (size - 2) (List.hd domains)
          | _ -> false
        in
        match target with
        | Core.VDef (_, spine) when arguments_fit -> (
            (* A spine lists the last argument first. *)
            match spine with
            | Core.EApp right :: Core.EApp left :: _
              when let right = Core.force_operand e.Session.core right in
                   let left = Core.force_operand e.Session.core left in
                   variable (size - 1) left && variable (size - 1) right ->
                None
            | _ -> Some "wrong type of constructor of EQUALITY")
        | _ -> Some "wrong type of constructor of EQUALITY")
  | _ -> Some "the type of EQUALITY must be a polymorphic relation"

(* LIST and MAYBE: [D {a} (A : Set a) : Set a] as in Agda.Builtin, or
   [D (A : Set) : Set]. Each of [bodies] gives a constructor's type below the
   parameters from [D] applied to them under a number of further binders; the
   element type is [Var 0] directly below the parameters. *)
let element_container e id (info : Core.datatype) constructors bodies =
  let core = e.Session.core in
  let hidden name domain body =
    Core.Pi
      ( { (Core.explicit name) with Core.visibility = Core.Implicit },
        domain,
        body )
  in
  let set index = Core.Sort (Core.Universe (Core.Var index)) in
  let set_zero = Core.Sort (Core.Universe (Core.Def Core.level_zero)) in
  let level = Core.Def Core.level_type in
  let has_type id expected =
    Core.convertible core 0 (Core.global core id).Core.type_value
      (Core.eval core [] expected)
  in
  let shape =
    match info.Core.parameters with
    | 2 ->
        Some
          ( hidden "a" level (Core.Pi (Core.explicit "A", set 0, set 1)),
            (fun body -> hidden "a" level (hidden "A" (set 0) body)),
            fun under ->
              Core.App
                (Core.App (Core.Def id, Core.Var (under + 1)), Core.Var under)
          )
    | 1 ->
        Some
          ( Core.Pi (Core.explicit "A", set_zero, set_zero),
            (fun body -> hidden "A" set_zero body),
            fun under -> Core.App (Core.Def id, Core.Var under) )
    | _ -> None
  in
  match shape with
  | Some (datatype_type, quantify, applied) ->
      info.indices = 0 && (not info.record) && has_type id datatype_type
      && List.for_all2
           (fun constructor body ->
             has_type constructor (quantify (body applied)))
           (Array.to_list constructors)
           bodies
  | None -> false

(* Agda binds each builtin once in a session: among the module and
   everything it imports, and among the modules that the session checked
   before it, which it sees although it does not import them. A session
   therefore never holds two bindings of a builtin, and the kernel folds
   every literal by the one binding. Agda checks each builtin once, before
   anything relies on it. agx binds only the builtins whose shape it checks
   completely and refuses the others. *)
(* Musical coinduction. Agda binds three postulates and then redefines them:
   [∞] becomes a coinductive record without eta whose constructor is [♯_]
   and whose one field is [♭], so [♭ (♯ x)] reduces to [x]. An application
   [♯ e] is checked as a fresh definition by copatterns (see
   [Expression]), so [e] is not evaluated until it is forced. *)
let musical e token builtin name bind has_type =
  let core = e.Session.core in
  let id =
    match Scope.find e.scope name with
    | Some { entity = Session.Global { id; _ }; _ }
      when (Core.global core id).Core.definition = Core.Axiom ->
        id
    | _ ->
        Session.fail e token ("the builtin " ^ builtin ^ " must be a postulate")
  in
  let known required =
    match Session.builtin e required with
    | Some id -> id
    | None ->
        Session.fail e token
          (Printf.sprintf "the builtin %s must be bound before %s" required
             builtin)
  in
  let hidden name =
    { (Core.explicit name) with Core.visibility = Core.Implicit }
  in
  let level = Core.Def Core.level_type in
  let set level = Core.Sort (Core.Universe level) in
  let infinity inf level content =
    Core.App (Core.App (Core.Def inf, level), content)
  in
  let check expected =
    if not (has_type id expected) then
      Session.fail e token
        (Printf.sprintf "the builtin %s does not have the type Agda gives it"
           builtin)
  in
  match builtin with
  | "INFINITY" ->
      check
        (Core.Pi
           ( hidden "a",
             level,
             Core.Pi (Core.explicit "A", set (Core.Var 0), set (Core.Var 1)) ));
      bind builtin id
  | "SHARP" ->
      let inf = known "INFINITY" in
      check
        (Core.Pi
           ( hidden "a",
             level,
             Core.Pi
               ( hidden "A",
                 set (Core.Var 0),
                 Core.Pi
                   ( Core.explicit "x",
                     Core.Var 0,
                     infinity inf (Core.Var 2) (Core.Var 1) ) ) ));
      (Core.global core inf).Core.definition <-
        Core.Datatype
          {
            Core.parameters = 2;
            Core.indices = 0;
            Core.constructors = [| id |];
            Core.record = true;
            Core.eta = false;
            Core.projections = [||];
            Core.transport_parameters = [||];
            Core.irrelevant = [||];
            Core.positive = [| true; true |];
            Core.defined = true;
          };
      (Core.global core id).Core.definition <-
        Core.Constructor
          {
            Core.datatype = inf;
            Core.ordinal = 0;
            Core.parameters = 2;
            Core.fields = 1;
            Core.index_fields = None;
          };
      Session.Ids.replace e.session.coinductive inf ();
      Session.Ids.replace e.session.unmatchable inf ();
      bind builtin id
  | _ ->
      let inf = known "INFINITY" in
      ignore (known "SHARP");
      check
        (Core.Pi
           ( hidden "a",
             level,
             Core.Pi
               ( hidden "A",
                 set (Core.Var 0),
                 Core.Pi
                   ( Core.explicit "x",
                     infinity inf (Core.Var 1) (Core.Var 0),
                     Core.Var 1 ) ) ));
      let info = Option.get (Session.datatype_of e inf) in
      (Core.global core id).Core.definition <-
        Core.Function
          {
            Core.tree =
              Some
                (Core.Bind
                   (Core.Bind
                      (Core.Bind (Core.Body (Core.Proj (Core.Var 0, 0, id))))));
            Core.constant = None;
            Core.builtin = None;
          };
      info.Core.projections <- [| id |];
      info.irrelevant <- [| false |];
      Session.Ids.replace e.session.fields id (inf, 0);
      Session.Ids.replace e.session.field_names id ();
      bind builtin id

(* The builtins of Agda.Primitive.Cubical. Upstream binds them only under a
   cubical mode, and it loads that module before every cubical module, so
   binding them anywhere else repeats the binding. agx embeds that module
   verbatim, so the postulates it binds have upstream's types. *)
let cubical_builtin e token kind =
  if Options.cubical e.Session.options = `None then
    Session.fail e token
      ("the " ^ kind ^ " builtin needs --cubical or --erased-cubical");
  let home =
    if kind = "SUB" || kind = "SUBIN" then "Agda.Builtin.Cubical.Sub"
    else "Agda.Primitive.Cubical"
  in
  if not (String.equal e.qualifier home) then
    Session.fail e token
      ("Duplicate binding for built-in thing " ^ kind ^ ", previous binding to "
     ^ home);
  if Interface.bound e.session.view kind <> None then
    Session.fail e token ("duplicate binding for builtin " ^ kind)

let cubical_known e token kind name =
  match Session.builtin e name with
  | Some id -> id
  | None -> Session.fail e token (kind ^ " needs the " ^ name ^ " builtin")

(* Conversion compares partial elements and paths by these builtins. *)
let bind_faces (core : Core.t) kind id =
  let faces = core.Core.faces in
  match kind with
  | "IZERO" ->
      core.faces <-
        {
          faces with
          Core.endpoints = { faces.Core.endpoints with Core.zero = id };
        }
  | "IONE" ->
      core.faces <-
        { faces with Core.endpoints = { faces.endpoints with Core.one = id } }
  | "ISONE" -> core.faces <- { faces with Core.is_one = id }
  | "PATHP" -> core.faces <- { faces with Core.path = id }
  | _ -> ()

(* The builtins that introduce their names: the sort [IUniv], the interval
   [I], its endpoints, [IsOne], and the partial element types. *)
let interval_builtin e token kind name =
  cubical_builtin e token kind;
  Session.fresh e token name Session.Definition;
  let add type_ definition =
    let id =
      Core.add_global e.Session.core ~name:(Session.qualified e name) ~type_
        ~type_value:(Core.eval e.core [] type_)
        definition
    in
    Session.declare e name (Session.global_entity id 0 0);
    bind_faces e.core kind id;
    Session.happened e (Interface.Bound (kind, id))
  in
  let known name = Core.Def (cubical_known e token kind name) in
  let hidden name domain body =
    Core.Pi
      ( { (Core.explicit name) with Core.visibility = Core.Implicit },
        domain,
        body )
  in
  let explicit name domain body = Core.Pi (Core.explicit name, domain, body) in
  (* [Partial φ A] and [PartialP φ A] are [.(o : IsOne φ) → A] and
     [.(o : IsOne φ) → A o], as upstream [primPartial'] and
     [primPartialP'] compute them. *)
  let partial ~dependent =
    let is_one = known "ISONE" in
    let proof = { (Core.explicit "o") with Core.irrelevant = true } in
    let family =
      if dependent then
        Core.Pi
          ( proof,
            Core.App (is_one, Core.Var 0),
            Core.Sort (Core.Universe (Core.Var 2)) )
      else Core.Sort (Core.Universe (Core.Var 1))
    in
    let codomain =
      if dependent then
        Core.App (Core.Var 1, Core.App (Core.Def Core.erased, Core.Var 0))
      else Core.Var 1
    in
    add
      (hidden "a" (Core.Def Core.level_type)
         (explicit "φ" (known "INTERVAL")
            (explicit "A" family (Core.Sort (Core.Strict (Core.Var 2))))))
      (Core.Function
         {
           Core.tree =
             Some
               (Core.Bind
                  (Core.Bind
                     (Core.Bind
                        (Core.Body
                           (Core.Pi
                              (proof, Core.App (is_one, Core.Var 1), codomain))))));
           Core.constant = None;
           Core.builtin = None;
         })
  in
  match kind with
  | "CUBEINTERVALUNIV" ->
      Session.declare e name (Session.Sort_name Session.Interval_universe_name)
  | "INTERVAL" ->
      add (Core.Sort Core.Interval_universe) (Core.Primitive Core.Interval_type)
  | "IZERO" -> add (known "INTERVAL") (Core.Primitive Core.Interval_zero)
  | "IONE" -> add (known "INTERVAL") (Core.Primitive Core.Interval_one)
  | "ISONE" ->
      add
        (Core.Pi
           ( Core.explicit "_",
             known "INTERVAL",
             Core.Sort (Core.Strict (Core.Def Core.level_zero)) ))
        Core.Axiom
  | "PARTIAL" -> partial ~dependent:false
  | "SUB" ->
      (* [Sub : {ℓ} (A : Set ℓ) (φ : I) → Partial φ A → SSet ℓ]. *)
      add
        (hidden "ℓ" (Core.Def Core.level_type)
           (explicit "A" (Core.Sort (Core.Universe (Core.Var 0)))
              (explicit "φ" (known "INTERVAL")
                 (explicit "u"
                    (Core.App
                       ( Core.App
                           (Core.App (known "PARTIAL", Core.Var 2), Core.Var 0),
                         Core.Var 1 ))
                    (Core.Sort (Core.Strict (Core.Var 3)))))))
        Core.Axiom
  | _ -> partial ~dependent:true

(* The builtins of Agda.Primitive.Cubical that name its postulates. The
   simple ones are checked against upstream's types. *)
let cubical_postulate e token kind name =
  cubical_builtin e token kind;
  let id =
    match Scope.find e.Session.scope name with
    | Some { entity = Session.Global { id; _ }; _ }
      when (Core.global e.core id).Core.definition = Core.Axiom ->
        id
    | _ -> Session.fail e token (kind ^ " needs a postulate")
  in
  let known name = Core.Def (cubical_known e token kind name) in
  let is_one phi = Core.App (known "ISONE", phi) in
  let interval = known "INTERVAL" in
  let explicit name domain body = Core.Pi (Core.explicit name, domain, body) in
  let join left right = Core.App (Core.App (known "primIMax", left), right) in
  let expected =
    match kind with
    | "ITISONE" -> Some (is_one (known "IONE"))
    | "ISONE1" | "ISONE2" ->
        let side = if kind = "ISONE1" then Core.Var 1 else Core.Var 0 in
        Some
          (explicit "i" interval
             (explicit "j" interval
                (explicit "_" (is_one side)
                   (is_one (join (Core.Var 2) (Core.Var 1))))))
    | "SUBIN" ->
        (* [{ℓ} {A : Set ℓ} {φ : I} (x : A) → Sub A φ (λ _ → x)]. *)
        let implicit name domain body =
          Core.Pi
            ( { (Core.explicit name) with Core.visibility = Core.Implicit },
              domain,
              body )
        in
        let constant =
          Core.Lam
            ({ (Core.explicit "_") with Core.irrelevant = true }, Core.Var 1)
        in
        Some
          (implicit "ℓ" (Core.Def Core.level_type)
             (implicit "A" (Core.Sort (Core.Universe (Core.Var 0)))
                (implicit "φ" interval
                   (explicit "x" (Core.Var 1)
                      (Core.App
                         ( Core.App
                             ( Core.App
                                 (Core.App (known "SUB", Core.Var 3), Core.Var 2),
                               Core.Var 1 ),
                           constant ))))))
    | "PATHP" ->
        let set index = Core.Sort (Core.Universe (Core.Var index)) in
        let at index endpoint = Core.App (Core.Var index, known endpoint) in
        Some
          (Core.Pi
             ( { (Core.explicit "a") with Core.visibility = Core.Implicit },
               Core.Def Core.level_type,
               explicit "A"
                 (explicit "_" interval (set 1))
                 (explicit "_" (at 0 "IZERO")
                    (explicit "_" (at 1 "IONE") (set 3))) ))
    | _ -> None
  in
  (match expected with
  | Some expected
    when not
           (Core.convertible e.core 0 (Core.global e.core id).Core.type_value
              (Core.eval e.core [] expected)) ->
      Session.fail e token (kind ^ " does not have the type of the builtin")
  | _ -> ());
  Session.happened e (Interface.Bound (kind, id));
  if kind = "PATHP" then (
    let () = bind_faces e.core kind id in
    (* As in Agda's builtinPathPHook, the family occurs strictly
       positively. Neither endpoint inherits that polarity. *)
    let () =
      Session.Ids.replace e.session.occurrences id
        [| Session.Unused; Session.Strict_pos; Session.Mixed; Session.Mixed |]
    in
    (* The hidden primitive of path application:
       [{ℓ} {A : I → Set ℓ} {x : A i0} {y : A i1} → PathP A x y → (r : I) →
       A r]. *)
    let implicit name domain body =
      Core.Pi
        ( { (Core.explicit name) with Core.visibility = Core.Implicit },
          domain,
          body )
    in
    let at index endpoint = Core.App (Core.Var index, known endpoint) in
    let path =
      Core.App
        ( Core.App
            ( Core.App (Core.App (Core.Def id, Core.Var 3), Core.Var 2),
              Core.Var 1 ),
          Core.Var 0 )
    in
    let type_ =
      implicit "ℓ" (Core.Def Core.level_type)
        (implicit "A"
           (explicit "_" interval (Core.Sort (Core.Universe (Core.Var 1))))
           (implicit "x" (at 0 "IZERO")
              (implicit "y" (at 1 "IONE")
                 (explicit "p" path
                    (explicit "r" interval (Core.App (Core.Var 4, Core.Var 0)))))))
    in
    let apply =
      Core.add_global e.core
        ~name:(Session.qualified e "PathP.apply")
        ~type_
        ~type_value:(Core.eval e.core [] type_)
        (Core.Primitive Core.Path_apply)
    in
    e.core.faces <- { e.core.faces with Core.path_elim = apply };
    Session.happened e (Interface.Bound ("PATHAPPLY", apply)))

let builtin_module e = String.starts_with ~prefix:"<builtin>/" e.Session.path

(* Sized types. The size builtins have no definition: the pragma declares
   the name, as Agda's [bindBuiltinNoDef] does, with the type Agda gives it.
   [SizeUniv] is the sort itself; the others are postulates, so sizes are
   rigid and only the size comparisons of [Sizes] relate them. *)
let sized e token builtin name bind =
  let core = e.Session.core in
  if not (Options.sized_types e.options) then
    Session.fail e token
      ("Option --sized-types needed to declare size BUILTIN " ^ builtin);
  let known required =
    match Session.builtin e required with
    | Some id -> Core.Def id
    | None ->
        Session.fail e token
          (Printf.sprintf "the builtin %s must be bound before %s" required
             builtin)
  in
  let arrow domain codomain = Core.Pi (Core.explicit "_", domain, codomain) in
  let size_universe = Core.Sort Core.Size_universe in
  let type_, definition =
    match builtin with
    | "SIZEUNIV" ->
        ( Core.Sort (Core.Omega 0),
          Core.Function
            {
              Core.tree = None;
              Core.constant = Some (Core.VSort Core.VSize_universe);
              Core.builtin = None;
            } )
    | "SIZE" -> (size_universe, Core.Axiom)
    | "SIZELT" -> (arrow (known "SIZE") size_universe, Core.Axiom)
    | "SIZESUC" -> (arrow (known "SIZE") (known "SIZE"), Core.Axiom)
    | "SIZEINF" -> (known "SIZE", Core.Axiom)
    | _ ->
        (arrow (known "SIZE") (arrow (known "SIZE") (known "SIZE")), Core.Axiom)
  in
  Session.fresh e token name Session.Definition;
  let id =
    Core.add_global core ~name:(Session.qualified e name) ~type_
      ~type_value:(Core.eval core [] type_) definition
  in
  if e.root then e.session.definitions <- e.session.definitions + 1;
  bind builtin id;
  Session.declare e name (Session.global_entity id 0 0)
