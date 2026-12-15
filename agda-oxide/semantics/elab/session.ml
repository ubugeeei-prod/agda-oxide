include Session_scope

let builtin e name =
  Interface.builtin ~loaded:e.session.loaded e.session.view name

let interval_type e token =
  match builtin e "INTERVAL" with
  | Some id -> Core.VDef (id, [])
  | None -> fail e token "this needs the INTERVAL builtin"

(* Recover the substitution for a completed point branch. A further split
   or a field count mismatch leaves the application neutral. *)
let point_leaf e data branch args =
  let rec leaf env = function
    | Core.Bound (Core.Var i, rest) ->
        Core.tick e.core;
        leaf (List.nth env i :: env) rest
    | Core.Body term -> Some (env, term)
    | _ -> None
  in
  match args with
  | value :: _ -> (
      match Core.spine_view [] value with
      | Core.Con id, fields -> (
          let info = Core.constructor_info e.core id in
          if info.Core.datatype <> data then None
          else
            match branch info.ordinal with
            | Some (n, tree) when n = info.fields && List.length fields = n ->
                leaf (List.rev_append fields args) tree
            | _ -> None)
      | _ -> None)
  | _ -> None

(* Termination and with-abstraction may only follow a generated helper.
   Never unfold an arbitrary point body during those walks. *)
let point_with e owner data branch args =
  match point_leaf e data branch args with
  | Some (_, term) as leaf -> (
      match Core.spine_view [] term with
      | Core.Def helper, _ when Ids.find_opt e.with_parents helper = Some owner
        ->
          leaf
      | _ -> None)
  | None -> None

(* A written operand in a path clause can name a completed point of the
   same function. Evaluate just that leaf for the dependent codomain.
   The original call stays in the checked term for termination and the
   owner remains unavailable to recursive reduction. *)
let argument_value e ctx term =
  match e.point_split with
  | None -> eval e ctx term
  | Some { owner_id; data_id; arity; points } -> (
      match Core.spine_view [] term with
      | Core.Def id, args
        when id = owner_id
             && List.compare_length_with args arity = 0
             && not (Ids.mem e.session.seals id) -> (
          Core.charge e.core arity;
          match point_leaf e data_id (Array.get points) (List.rev args) with
          | Some (env, body) ->
              Core.eval e.core
                (List.map
                   (fun term -> { Core.operand_raw = eval e ctx term })
                   env)
                body
          | None -> eval e ctx term)
      | _ -> eval e ctx term)

(* [PathP A x y] as its arguments [(ℓ, A, x, y)]. *)
let path_type e value =
  match Core.force e.core value with
  | Core.VDef
      (id, [ Core.EApp y; Core.EApp x; Core.EApp family; Core.EApp level ])
    when builtin e "PATHP" = Some id ->
      let y = Core.force_operand e.core y in
      let x = Core.force_operand e.core x in
      let family = Core.force_operand e.core family in
      let level = Core.force_operand e.core level in
      Some (level, family, x, y)
  | _ -> None

(* The application [p r] of a path [p : PathP A x y], given the quoted
   arguments of its type. *)
let path_application e token (level, family, x, y) path point =
  match builtin e "PATHAPPLY" with
  | Some id ->
      List.fold_left
        (fun fn argument -> Core.App (fn, argument))
        (Core.Def id)
        [ level; family; x; y; path; point ]
  | None -> fail e token "path application needs the PATHP builtin"

let library_module e =
  String.starts_with ~prefix:"Agda.Builtin." e.qualifier
  || String.equal e.qualifier "Agda.Primitive"

(* Agda accepts any polymorphic relation with one reflexivity constructor as
   EQUALITY. Primitives that state equations build [_≡_ {a} {A} x y] and
   require the shape of Agda.Builtin.Equality. Abstraction separately
   checks a small equality with no universe parameter for rewrite and with.
   The universe-polymorphic shape is
   [_≡_ {a} {A : Set a} (x : A) : A → Set a] with [refl : x ≡ x]. *)
let standard_equality e =
  match (builtin e "EQUALITY", builtin e "REFL") with
  | Some equality, Some refl ->
      let core = e.core in
      let hidden name domain body =
        Core.Pi
          ( { (Core.explicit name) with Core.visibility = Core.Implicit },
            domain,
            body )
      in
      let set index = Core.Sort (Core.Universe (Core.Var index)) in
      let level = Core.Def Core.level_type in
      let equality_type =
        hidden "a" level
          (hidden "A" (set 0)
             (Core.Pi
                ( Core.explicit "x",
                  Core.Var 0,
                  Core.Pi (Core.explicit "y", Core.Var 1, set 3) )))
      in
      let refl_type =
        hidden "a" level
          (hidden "A" (set 0)
             (hidden "x" (Core.Var 0)
                (List.fold_left
                   (fun fn arg -> Core.App (fn, arg))
                   (Core.Def equality)
                   [ Core.Var 2; Core.Var 1; Core.Var 0; Core.Var 0 ])))
      in
      let has_type id expected =
        Core.convertible core 0 (Core.global core id).Core.type_value
          (Core.eval core [] expected)
      in
      let data = Core.datatype_info core equality in
      let info = Core.constructor_info core refl in
      if
        (not data.Core.record) && data.parameters = 3 && data.indices = 1
        && data.constructors = [| refl |]
        && info.Core.datatype = equality
        && info.fields = 0
        && has_type equality equality_type
        && has_type refl refl_type
      then Some (equality, refl)
      else None
  | _ -> None

let note_literal_name e id name =
  let names =
    match Ids.find_opt e.session.literal_names id with
    | Some names -> names
    | None -> Spellings.of_list []
  in
  Ids.replace e.session.literal_names id (Spellings.add name names)

let literal_converter e kind =
  let id = Interface.literal_converter e.session.view kind in
  if id < 0 || kind = Interface.From_neg then id
  else
    match Ids.find_opt e.session.literal_names id with
    | Some names
      when Spellings.exists
             (fun name ->
               Core.tick e.core;
               match Scope.find e.scope name with
               | Some { entity = Global { id = found; _ }; _ } -> found = id
               | _ -> false)
             names ->
        id
    | _ -> -1

let update_call_inference e =
  let ids = Interface.inference_marks e.session.view in
  e.core.call_inference <-
    (if Options.lossy_unification e.options then Core.Lossy
     else if
       Options.require_unique_meta_solutions e.options
       || Core.Inference_ids.is_empty ids
     then Core.Unique
     else Core.Marked ids)

let happened e event =
  (match (event, e.navigation) with
  | Interface.Bound (builtin, id), Some m ->
      Resolutions.bound_builtin m.Resolutions.recorder builtin id
  | _ -> ());
  let view = e.session.view in
  let before = Interface.rewrite_rules view in
  let marks = Interface.inference_marks view in
  Interface.happened ~loaded:e.session.loaded view event;
  if marks != Interface.inference_marks view then update_call_inference e;
  (* Reduction uses the rewrite rules that the module sees: its own and
     those of its imports, transitively, as Agda's signature holds them. *)
  let after = Interface.rewrite_rules view in
  if before != after then
    Core.extend_rewrite_rules e.core ~previous:before after

let add_rewrite_rules e = function
  | [] -> ()
  | rules ->
      let view = e.session.view in
      let before = Interface.rewrite_rules view in
      List.iter
        (fun rule ->
          let number = Core.add_rewrite_rule e.core rule in
          Interface.happened ~loaded:e.session.loaded view (Rewrite_rule number))
        rules;
      Core.extend_rewrite_rules e.core ~previous:before
        (Interface.rewrite_rules view)

(* Checked equality with an Agda-style mismatch report. *)
(* A metavariable of a record type with eta is a tuple of its fields. Agda
   compares a projection of it by expanding it, so a comparison that fails
   on one is tried again once it is expanded. *)
let unify e ctx token inferred expected =
  Core.set_origin e.core token;
  let mismatch () =
    fail e token
      (Printf.sprintf "%s !=< %s" (show e ctx inferred) (show e ctx expected))
  in
  try
    Core.equate_types e.core
      ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
      ctx.Context.level inferred expected
  with Core.Mismatch -> (
    if not (e.hooks.expand_projected e ctx inferred expected) then mismatch ()
    else
      try
        Core.equate_types e.core
          ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
          ctx.level inferred expected
      with Core.Mismatch -> mismatch ())

(* Abstract and opaque definitions. Outside the scope that may unfold it, a
   sealed function withholds its case tree and a sealed record its
   eta-equality. Switching scopes discloses and withholds them, so evaluation
   and conversion need not ask. *)

let concrete = { abstract = false; block = -1; everything = false }

let within ~module_ qualifier =
  let length = String.length module_ in
  String.equal qualifier module_
  || String.length qualifier > length
     && String.starts_with ~prefix:module_ qualifier
     && qualifier.[length] = '.'

let shows e (seal : seal) =
  let unfolding = e.unfolding in
  match seal.owner with
  | Non_terminating -> false
  | _ when unfolding.everything -> true
  | Abstract_in { file; module_ } ->
      unfolding.abstract && String.equal file e.path
      && within ~module_ e.qualifier
  | Opaque_in block -> (
      unfolding.block >= 0
      &&
      match Ids.find_opt e.session.unfoldings unfolding.block with
      | Some blocks -> List.mem block blocks
      | None -> false)

let withhold e id (seal : seal) =
  let global = Core.global e.core id in
  if not global.Core.sealed then (
    (match global.definition with
    | Core.Function fn ->
        Ids.replace e.session.seals id { seal with withheld = fn.Core.tree };
        fn.tree <- None
    | Core.Datatype info ->
        Ids.replace e.session.seals id { seal with eta = info.Core.eta };
        info.eta <- false
    | _ -> ());
    global.sealed <- true)

let disclose e id (seal : seal) =
  let global = Core.global e.core id in
  if global.Core.sealed then (
    (match global.definition with
    | Core.Function fn -> fn.Core.tree <- seal.withheld
    | Core.Datatype info -> info.Core.eta <- seal.eta
    | _ -> ());
    Ids.replace e.session.seals id { seal with withheld = None };
    global.sealed <- false)

(* Withhold what the current scope may not see. *)
let conceal e =
  let session = e.session in
  if session.shown <> [] then
    session.shown <-
      List.filter
        (fun id ->
          match Ids.find_opt session.seals id with
          | None -> false
          | Some seal ->
              shows e seal
              ||
              (withhold e id seal;
               false))
        session.shown

(* Make the sealed definitions agree with the current scope. *)
let reveal e =
  conceal e;
  let unfolding = e.unfolding in
  if unfolding.abstract || unfolding.block >= 0 || unfolding.everything then
    let session = e.session in
    let found =
      Ids.fold
        (fun id seal found ->
          if (Core.global e.core id).Core.sealed && shows e seal then
            (id, seal) :: found
          else found)
        session.seals []
    in
    List.iter
      (fun (id, seal) ->
        disclose e id seal;
        session.shown <- id :: session.shown)
      found

let with_unfolding e unfolding f =
  let outer = e.unfolding in
  if outer = unfolding then f ()
  else (
    e.unfolding <- unfolding;
    reveal e;
    Fun.protect
      ~finally:(fun () ->
        e.unfolding <- outer;
        reveal e)
      f)

(* A new definition is sealed as its block says. It starts out visible, and
   the next change of scope withholds it where it is not. *)
let seal e id =
  let owner =
    match e.sealing with
    | Transparent -> None
    | Sealing_abstract ->
        Some (Abstract_in { file = e.path; module_ = e.qualifier })
    | Sealing_opaque block -> Some (Opaque_in block)
  in
  match owner with
  | None -> ()
  | Some owner ->
      Ids.replace e.session.seals id { owner; withheld = None; eta = false };
      e.session.shown <- id :: e.session.shown

let record_copy session copy member =
  let copies = session.applied_copies in
  let length = Array.length copies in
  if copy >= length then (
    let grown = Array.make (max (copy + 1) (2 * length)) (-1) in
    Array.blit copies 0 grown 0 length;
    session.applied_copies <- grown);
  session.applied_copies.(copy) <- member

let copied_from session id =
  if id < Array.length session.applied_copies then session.applied_copies.(id)
  else -1

let install e id tree =
  let global = Core.global e.core id in
  match global.Core.definition with
  | Core.Function fn ->
      if global.sealed then
        let seal = Ids.find e.session.seals id in
        Ids.replace e.session.seals id { seal with withheld = Some tree }
      else (
        fn.Core.tree <- Some tree;
        global.call_plan <- Core.compile_call tree)
  | _ -> raise (Core.Internal "installing a tree on a non-function")

(* A function of the type [closed], already closed over the context. *)
let add_closed_function e name closed =
  let id =
    Core.add_global e.core ~name:(qualified e name) ~type_:closed
      ~type_value:(Core.eval e.core [] closed)
      (Core.Function
         { Core.tree = None; Core.constant = None; Core.builtin = None })
  in
  if e.root then e.session.definitions <- e.session.definitions + 1;
  seal e id;
  id

(* A function taking every slot of [ctx] first, as the slot is bound. *)
let add_function e ctx name type_ =
  add_closed_function e name (Context.close ctx type_)

(* Whether a term has a metavariable that is still to be solved. One that
   stands for a generalizable variable is not: it is what it will stay. *)
let rec term_has_meta e = function
  | Core.Meta meta -> not (Ids.mem e.session.kept_types meta)
  | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
  | Core.Sort
      ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
      | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
      false
  | Core.Lam (_, body) -> term_has_meta e body
  | Core.Pi (_, domain, body) -> term_has_meta e domain || term_has_meta e body
  | Core.App (fn, argument) -> term_has_meta e fn || term_has_meta e argument
  | Core.Proj (record, _, _) -> term_has_meta e record
  | Core.Sort (Core.Universe level | Core.Proposition level | Core.Strict level)
    ->
      term_has_meta e level

let sort_has_meta e level = function
  | Core.VUniverse value | Core.VProposition value | Core.VStrict value ->
      term_has_meta e (Core.quote e.core level value)
  | Core.VOmega _ | Core.VStrict_omega _ | Core.VProposition_omega _
  | Core.VInterval_universe | Core.VLevel_universe | Core.VSize_universe ->
      false

(* A level metavariable created outside a function binder cannot acquire
   a dependency on it. Keep the level equation available to inference in
   that case. A term mentioning the binder may still become independent. *)
let open_codomain_level e ctx = function
  | Core.VUniverse level | Core.VProposition level | Core.VStrict level ->
      let term = Core.quote e.core (ctx.Context.level + 1) level in
      term_has_meta e term && Core.free_in 0 term
  | Core.VOmega _ | Core.VStrict_omega _ | Core.VProposition_omega _
  | Core.VInterval_universe | Core.VLevel_universe | Core.VSize_universe ->
      false

(* The type of a neutral value, read from its head and eliminations. Lambdas
   and constructors have no inferable type here. *)
let rec type_of e ctx value =
  match Core.force e.core value with
  | Core.VRigid (variable, spine) -> (
      if variable >= ctx.Context.level then None
      else
        let type_ = Context.slot_type ctx variable in
        match List.rev spine with
        | [] -> Some type_
        | Core.EProj _ :: _ as fields ->
            (* A partial record refinement keeps unsolved fields neutral.
               Their types still depend on the solved fields of this slot. *)
            spine_type e type_ (Context.slot_value e.core ctx variable) fields
        | arguments -> spine_type e type_ (Core.VRigid (variable, [])) arguments
      )
  | Core.VDef (id, _) when id = Core.erased -> None
  | Core.VDef (id, spine) | Core.VBlocked (id, spine, _) ->
      spine_type e (Core.global e.core id).Core.type_value
        (Core.eval e.core [] (Core.Def id))
        (List.rev spine)
  | Core.VSort sort -> Some (Core.VSort (Core.successor_sort e.core sort))
  | Core.VLevel _ -> Some (Core.VDef (Core.level_type, []))
  | Core.VLit (Core.Nat _ | Core.Wide_nat _) ->
      Option.map (fun nat -> Core.VDef (nat, [])) (builtin e "NATURAL")
  | Core.VLit (Core.Text _) ->
      Option.map (fun id -> Core.VDef (id, [])) (builtin e "STRING")
  | Core.VLit (Core.Character _) ->
      Option.map (fun id -> Core.VDef (id, [])) (builtin e "CHAR")
  | Core.VLit (Core.Word _) ->
      Option.map (fun id -> Core.VDef (id, [])) (builtin e "WORD64")
  | Core.VLit (Core.Float _) ->
      Option.map (fun id -> Core.VDef (id, [])) (builtin e "FLOAT")
  | Core.VLit (Core.Name _) ->
      Option.map (fun id -> Core.VDef (id, [])) (builtin e "QNAME")
  | Core.VLit (Core.Metavariable _) ->
      Option.map (fun id -> Core.VDef (id, [])) (builtin e "AGDAMETA")
  | Core.VPi (binder, domain, closure) -> (
      match Option.map (Core.force e.core) (type_of e ctx domain) with
      | Some (Core.VSort domain_sort) -> (
          let inner = bind e ctx "" binder domain in
          let codomain =
            Core.instantiate e.core closure (Core.VRigid (ctx.level, []))
          in
          match Option.map (Core.force e.core) (type_of e inner codomain) with
          | Some (Core.VSort codomain_sort)
            when open_codomain_level e ctx codomain_sort ->
              None
          | Some (Core.VSort codomain_sort) -> (
              try
                Some
                  (Core.VSort
                     (Core.pi_sort e.core ctx.level domain_sort codomain_sort))
              with Core.Invalid_function_sort -> None)
          | _ -> None)
      | _ -> None)
  | Core.VFlex (meta, spine) -> (
      match Ids.find_opt e.session.kept_types meta with
      | Some (arity, type_) when List.length spine >= arity ->
          (* The metavariable over the variables it was made over, then
             whatever it is applied to beyond those. *)
          let own = List.rev spine in
          spine_type e type_
            (Core.VFlex (meta, List.rev (Context.take arity own)))
            (Context.drop arity own)
      | _ -> None)
  | Core.VCall _ | Core.VField_transport _ -> assert false
  | Core.VLam _ | Core.VCon _ -> None

and spine_type e type_ head = function
  | [] -> Some type_
  | Core.EApp argument :: rest -> (
      let argument = Core.force_operand e.core argument in
      match Core.force e.core type_ with
      | Core.VPi (_, _, closure) ->
          spine_type e
            (Core.instantiate e.core closure argument)
            (Core.apply e.core head argument)
            rest
      | _ -> None)
  | Core.EProj (field, projection) :: rest -> (
      match Core.force e.core type_ with
      | Core.VDef (data, spine) -> (
          match datatype_of e data with
          | Some ({ Core.record = true; _ } as info) -> (
              let parameters =
                Context.take info.Core.parameters (arguments_of_spine e spine)
              in
              let constructor =
                ref
                  (List.fold_left (instantiate_pi e)
                     (Core.global e.core info.constructors.(0)).Core.type_value
                     parameters)
              in
              for index = 0 to field - 1 do
                constructor :=
                  instantiate_pi e !constructor
                    (Core.project e.core head index info.projections.(index))
              done;
              match Core.force e.core !constructor with
              | Core.VPi (_, domain, _) ->
                  spine_type e domain
                    (Core.project e.core head field projection)
                    rest
              | _ -> None)
          | _ -> None)
      | _ -> None)

(* Whether a type lives in [Prop ℓ] or [Propω]. A function type has the
   kind of its codomain's sort, and the sort of any other type is read from
   the type of its head. An unknown sort is not Prop. *)
let rec proposition e ctx type_ =
  match Core.force e.core type_ with
  | Core.VPi (binder, domain, closure) ->
      proposition e
        (bind e ctx "" binder domain)
        (Core.instantiate e.core closure (Core.VRigid (ctx.Context.level, [])))
  | value -> (
      match Option.map (Core.force e.core) (type_of e ctx value) with
      | Some (Core.VSort (Core.VProposition _ | Core.VProposition_omega _)) ->
          true
      | _ -> false)

(* Whether a domain of the sort [sort] is in Prop, so its argument is
   irrelevant. While a signature is formed the sort of a function type is
   not computed, so that of a function domain is read from the type. *)
let proposition_domain e ctx sort domain =
  match sort with
  | Core.VProposition _ | Core.VProposition_omega _ -> true
  | Core.VUniverse _ | Core.VStrict _ | Core.VStrict_omega _
  | Core.VInterval_universe | Core.VLevel_universe | Core.VSize_universe ->
      false
  | Core.VOmega _ -> e.sorts_unused && proposition e ctx domain
