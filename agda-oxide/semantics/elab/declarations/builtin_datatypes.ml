(* Agda's own condition on an EQUALITY binding, from [bindBuiltinEquality]:
   a datatype whose type ends in [(x y : A) → Set _], with one constructor
   that takes at most one argument of the last parameter's type and relates
   the last variable in scope to itself. *)
let equality_problem e id (info : Term.datatype) =
  let core = e.Session.core in
  let rec telescope size domains value =
    match Eval.force core value with
    | Term.VPi (_, domain, body) ->
        telescope (size + 1) (domain :: domains)
          (Eval.instantiate core body (Term.VRigid (size, [])))
    | target -> (size, domains, target)
  in
  let variable level value =
    match Eval.force core value with
    | Term.VRigid (found, []) -> found = level
    | _ -> false
  in
  let size, domains, _ = telescope 0 [] (Term.global core id).Term.type_value in
  match domains with
  | last :: previous :: _
    when variable (size - 3) previous && variable (size - 3) last -> (
      if info.Term.record then
        Some "EQUALITY must be a data type with a single constructor"
      else
        let size, domains, target =
          telescope 0 []
            (Term.global core info.constructors.(0)).Term.type_value
        in
        let arguments_fit =
          match size - info.parameters with
          | 0 -> true
          | 1 -> variable (size - 2) (List.hd domains)
          | _ -> false
        in
        match target with
        | Term.VDef (_, spine) when arguments_fit -> (
            (* A spine lists the last argument first. *)
            match spine with
            | Term.EApp right :: Term.EApp left :: _
              when let right = Eval.force_operand e.Session.core right in
                   let left = Eval.force_operand e.Session.core left in
                   variable (size - 1) left && variable (size - 1) right ->
                None
            | _ -> Some "wrong type of constructor of EQUALITY")
        | _ -> Some "wrong type of constructor of EQUALITY")
  | _ -> Some "the type of EQUALITY must be a polymorphic relation"

(* LIST and MAYBE: [D {a} (A : Set a) : Set a] as in Agda.Builtin, or
   [D (A : Set) : Set]. Each of [bodies] gives a constructor's type below the
   parameters from [D] applied to them under a number of further binders; the
   element type is [Var 0] directly below the parameters. *)
let element_container e id (info : Term.datatype) constructors bodies =
  let core = e.Session.core in
  let hidden name domain body =
    Term.Pi
      ( { (Term.explicit name) with Term.visibility = Term.Implicit },
        domain,
        body )
  in
  let set index = Term.Sort (Term.Universe (Term.Var index)) in
  let set_zero = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
  let level = Term.Def Term.level_type in
  let has_type id expected =
    Unify.convertible core 0 (Term.global core id).Term.type_value
      (Eval.eval core [] expected)
  in
  let shape =
    match info.Term.parameters with
    | 2 ->
        Some
          ( hidden "a" level (Term.Pi (Term.explicit "A", set 0, set 1)),
            (fun body -> hidden "a" level (hidden "A" (set 0) body)),
            fun under ->
              Term.App
                (Term.App (Term.Def id, Term.Var (under + 1)), Term.Var under)
          )
    | 1 ->
        Some
          ( Term.Pi (Term.explicit "A", set_zero, set_zero),
            (fun body -> hidden "A" set_zero body),
            fun under -> Term.App (Term.Def id, Term.Var under) )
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
      when (Term.global core id).Term.definition = Term.Axiom ->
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
    { (Term.explicit name) with Term.visibility = Term.Implicit }
  in
  let level = Term.Def Term.level_type in
  let set level = Term.Sort (Term.Universe level) in
  let infinity inf level content =
    Term.App (Term.App (Term.Def inf, level), content)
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
        (Term.Pi
           ( hidden "a",
             level,
             Term.Pi (Term.explicit "A", set (Term.Var 0), set (Term.Var 1)) ));
      bind builtin id
  | "SHARP" ->
      let inf = known "INFINITY" in
      check
        (Term.Pi
           ( hidden "a",
             level,
             Term.Pi
               ( hidden "A",
                 set (Term.Var 0),
                 Term.Pi
                   ( Term.explicit "x",
                     Term.Var 0,
                     infinity inf (Term.Var 2) (Term.Var 1) ) ) ));
      (Term.global core inf).Term.definition <-
        Term.Datatype
          {
            Term.parameters = 2;
            Term.indices = 0;
            Term.constructors = [| id |];
            Term.record = true;
            Term.eta = false;
            Term.projections = [||];
            Term.transport_parameters = [||];
            Term.irrelevant = [||];
            Term.positive = [| true; true |];
            Term.defined = true;
          };
      (Term.global core id).Term.definition <-
        Term.Constructor
          {
            Term.datatype = inf;
            Term.ordinal = 0;
            Term.parameters = 2;
            Term.fields = 1;
            Term.index_fields = None;
          };
      Session.Ids.replace e.session.coinductive inf ();
      Session.Ids.replace e.session.unmatchable inf ();
      bind builtin id
  | _ ->
      let inf = known "INFINITY" in
      ignore (known "SHARP");
      check
        (Term.Pi
           ( hidden "a",
             level,
             Term.Pi
               ( hidden "A",
                 set (Term.Var 0),
                 Term.Pi
                   ( Term.explicit "x",
                     infinity inf (Term.Var 1) (Term.Var 0),
                     Term.Var 1 ) ) ));
      let info = Option.get (Session.datatype_of e inf) in
      (Term.global core id).Term.definition <-
        Term.Function
          {
            Term.tree =
              Some
                (Term.Bind
                   (Term.Bind
                      (Term.Bind (Term.Body (Term.Proj (Term.Var 0, 0, id))))));
            Term.constant = None;
            Term.builtin = None;
          };
      info.Term.projections <- [| id |];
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
let bind_faces (core : Term.t) kind id =
  let faces = core.Term.faces in
  match kind with
  | "IZERO" ->
      core.faces <-
        {
          faces with
          Term.endpoints = { faces.Term.endpoints with Term.zero = id };
        }
  | "IONE" ->
      core.faces <-
        { faces with Term.endpoints = { faces.endpoints with Term.one = id } }
  | "ISONE" -> core.faces <- { faces with Term.is_one = id }
  | "PATHP" -> core.faces <- { faces with Term.path = id }
  | _ -> ()

(* The builtins that introduce their names: the sort [IUniv], the interval
   [I], its endpoints, [IsOne], and the partial element types. *)
let interval_builtin e token kind name =
  cubical_builtin e token kind;
  Session.fresh e token name Session.Definition;
  let add type_ definition =
    let id =
      Term.add_global e.Session.core ~name:(Session.qualified e name) ~type_
        ~type_value:(Eval.eval e.core [] type_)
        definition
    in
    Session.declare e name (Session.global_entity id 0 0);
    bind_faces e.core kind id;
    Session.happened e (Interface.Bound (kind, id))
  in
  let known name = Term.Def (cubical_known e token kind name) in
  let hidden name domain body =
    Term.Pi
      ( { (Term.explicit name) with Term.visibility = Term.Implicit },
        domain,
        body )
  in
  let explicit name domain body = Term.Pi (Term.explicit name, domain, body) in
  (* [Partial φ A] and [PartialP φ A] are [.(o : IsOne φ) → A] and
     [.(o : IsOne φ) → A o], as upstream [primPartial'] and
     [primPartialP'] compute them. *)
  let partial ~dependent =
    let is_one = known "ISONE" in
    let proof = { (Term.explicit "o") with Term.irrelevant = true } in
    let family =
      if dependent then
        Term.Pi
          ( proof,
            Term.App (is_one, Term.Var 0),
            Term.Sort (Term.Universe (Term.Var 2)) )
      else Term.Sort (Term.Universe (Term.Var 1))
    in
    let codomain =
      if dependent then
        Term.App (Term.Var 1, Term.App (Term.Def Term.erased, Term.Var 0))
      else Term.Var 1
    in
    add
      (hidden "a" (Term.Def Term.level_type)
         (explicit "φ" (known "INTERVAL")
            (explicit "A" family (Term.Sort (Term.Strict (Term.Var 2))))))
      (Term.Function
         {
           Term.tree =
             Some
               (Term.Bind
                  (Term.Bind
                     (Term.Bind
                        (Term.Body
                           (Term.Pi
                              (proof, Term.App (is_one, Term.Var 1), codomain))))));
           Term.constant = None;
           Term.builtin = None;
         })
  in
  match kind with
  | "CUBEINTERVALUNIV" ->
      Session.declare e name (Session.Sort_name Session.Interval_universe_name)
  | "INTERVAL" ->
      add (Term.Sort Term.Interval_universe) (Term.Primitive Term.Interval_type)
  | "IZERO" -> add (known "INTERVAL") (Term.Primitive Term.Interval_zero)
  | "IONE" -> add (known "INTERVAL") (Term.Primitive Term.Interval_one)
  | "ISONE" ->
      add
        (Term.Pi
           ( Term.explicit "_",
             known "INTERVAL",
             Term.Sort (Term.Strict (Term.Def Term.level_zero)) ))
        Term.Axiom
  | "PARTIAL" -> partial ~dependent:false
  | "SUB" ->
      (* [Sub : {ℓ} (A : Set ℓ) (φ : I) → Partial φ A → SSet ℓ]. *)
      add
        (hidden "ℓ" (Term.Def Term.level_type)
           (explicit "A" (Term.Sort (Term.Universe (Term.Var 0)))
              (explicit "φ" (known "INTERVAL")
                 (explicit "u"
                    (Term.App
                       ( Term.App
                           (Term.App (known "PARTIAL", Term.Var 2), Term.Var 0),
                         Term.Var 1 ))
                    (Term.Sort (Term.Strict (Term.Var 3)))))))
        Term.Axiom
  | _ -> partial ~dependent:true

(* The builtins of Agda.Primitive.Cubical that name its postulates. The
   simple ones are checked against upstream's types. *)
let cubical_postulate e token kind name =
  cubical_builtin e token kind;
  let id =
    match Scope.find e.Session.scope name with
    | Some { entity = Session.Global { id; _ }; _ }
      when (Term.global e.core id).Term.definition = Term.Axiom ->
        id
    | _ -> Session.fail e token (kind ^ " needs a postulate")
  in
  let known name = Term.Def (cubical_known e token kind name) in
  let is_one phi = Term.App (known "ISONE", phi) in
  let interval = known "INTERVAL" in
  let explicit name domain body = Term.Pi (Term.explicit name, domain, body) in
  let join left right = Term.App (Term.App (known "primIMax", left), right) in
  let expected =
    match kind with
    | "ITISONE" -> Some (is_one (known "IONE"))
    | "ISONE1" | "ISONE2" ->
        let side = if kind = "ISONE1" then Term.Var 1 else Term.Var 0 in
        Some
          (explicit "i" interval
             (explicit "j" interval
                (explicit "_" (is_one side)
                   (is_one (join (Term.Var 2) (Term.Var 1))))))
    | "SUBIN" ->
        (* [{ℓ} {A : Set ℓ} {φ : I} (x : A) → Sub A φ (λ _ → x)]. *)
        let implicit name domain body =
          Term.Pi
            ( { (Term.explicit name) with Term.visibility = Term.Implicit },
              domain,
              body )
        in
        let constant =
          Term.Lam
            ({ (Term.explicit "_") with Term.irrelevant = true }, Term.Var 1)
        in
        Some
          (implicit "ℓ" (Term.Def Term.level_type)
             (implicit "A" (Term.Sort (Term.Universe (Term.Var 0)))
                (implicit "φ" interval
                   (explicit "x" (Term.Var 1)
                      (Term.App
                         ( Term.App
                             ( Term.App
                                 (Term.App (known "SUB", Term.Var 3), Term.Var 2),
                               Term.Var 1 ),
                           constant ))))))
    | "PATHP" ->
        let set index = Term.Sort (Term.Universe (Term.Var index)) in
        let at index endpoint = Term.App (Term.Var index, known endpoint) in
        Some
          (Term.Pi
             ( { (Term.explicit "a") with Term.visibility = Term.Implicit },
               Term.Def Term.level_type,
               explicit "A"
                 (explicit "_" interval (set 1))
                 (explicit "_" (at 0 "IZERO")
                    (explicit "_" (at 1 "IONE") (set 3))) ))
    | _ -> None
  in
  (match expected with
  | Some expected
    when not
           (Unify.convertible e.core 0 (Term.global e.core id).Term.type_value
              (Eval.eval e.core [] expected)) ->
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
      Term.Pi
        ( { (Term.explicit name) with Term.visibility = Term.Implicit },
          domain,
          body )
    in
    let at index endpoint = Term.App (Term.Var index, known endpoint) in
    let path =
      Term.App
        ( Term.App
            ( Term.App (Term.App (Term.Def id, Term.Var 3), Term.Var 2),
              Term.Var 1 ),
          Term.Var 0 )
    in
    let type_ =
      implicit "ℓ" (Term.Def Term.level_type)
        (implicit "A"
           (explicit "_" interval (Term.Sort (Term.Universe (Term.Var 1))))
           (implicit "x" (at 0 "IZERO")
              (implicit "y" (at 1 "IONE")
                 (explicit "p" path
                    (explicit "r" interval (Term.App (Term.Var 4, Term.Var 0)))))))
    in
    let apply =
      Term.add_global e.core
        ~name:(Session.qualified e "PathP.apply")
        ~type_
        ~type_value:(Eval.eval e.core [] type_)
        (Term.Primitive Term.Path_apply)
    in
    e.core.faces <- { e.core.faces with Term.path_elim = apply };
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
    | Some id -> Term.Def id
    | None ->
        Session.fail e token
          (Printf.sprintf "the builtin %s must be bound before %s" required
             builtin)
  in
  let arrow domain codomain = Term.Pi (Term.explicit "_", domain, codomain) in
  let size_universe = Term.Sort Term.Size_universe in
  let type_, definition =
    match builtin with
    | "SIZEUNIV" ->
        ( Term.Sort (Term.Omega 0),
          Term.Function
            {
              Term.tree = None;
              Term.constant = Some (Term.VSort Term.VSize_universe);
              Term.builtin = None;
            } )
    | "SIZE" -> (size_universe, Term.Axiom)
    | "SIZELT" -> (arrow (known "SIZE") size_universe, Term.Axiom)
    | "SIZESUC" -> (arrow (known "SIZE") (known "SIZE"), Term.Axiom)
    | "SIZEINF" -> (known "SIZE", Term.Axiom)
    | _ ->
        (arrow (known "SIZE") (arrow (known "SIZE") (known "SIZE")), Term.Axiom)
  in
  Session.fresh e token name Session.Definition;
  let id =
    Term.add_global core ~name:(Session.qualified e name) ~type_
      ~type_value:(Eval.eval core [] type_) definition
  in
  if e.root then e.session.definitions <- e.session.definitions + 1;
  bind builtin id;
  (match builtin with
  | "SIZESUC" -> core.size_suc <- id
  | "SIZEINF" -> core.size_inf <- id
  | _ -> ());
  Session.declare e name (Session.global_entity id 0 0)
