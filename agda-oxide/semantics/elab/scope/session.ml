include Session_scope

let builtin e name =
  Interface.builtin ~loaded:e.session.loaded e.session.view name

let interval_type e token =
  match builtin e "INTERVAL" with
  | Some id -> Term.VDef (id, [])
  | None -> fail e token "this needs the INTERVAL builtin"

(* Recover the substitution for a completed point branch. A further split
   or a field count mismatch leaves the application neutral. *)
let point_leaf e data branch args =
  let rec leaf env = function
    | Term.Bound (Term.Var i, rest) ->
        Term.tick e.core;
        leaf (List.nth env i :: env) rest
    | Term.Body term -> Some (env, term)
    | _ -> None
  in
  match args with
  | value :: _ -> (
      match Term.spine_view [] value with
      | Term.Con id, fields -> (
          let info = Term.constructor_info e.core id in
          if info.Term.datatype <> data then None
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
      match Term.spine_view [] term with
      | Term.Def helper, _ when Ids.find_opt e.with_parents helper = Some owner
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
      match Term.spine_view [] term with
      | Term.Def id, args
        when id = owner_id
             && List.compare_length_with args arity = 0
             && not (Ids.mem e.session.seals id) -> (
          Term.charge e.core arity;
          match point_leaf e data_id (Array.get points) (List.rev args) with
          | Some (env, body) ->
              Eval.eval e.core
                (List.map
                   (fun term -> { Term.operand_raw = eval e ctx term })
                   env)
                body
          | None -> eval e ctx term)
      | _ -> eval e ctx term)

(* [PathP A x y] as its arguments [(ℓ, A, x, y)]. *)
let path_type e value =
  match Eval.force e.core value with
  | Term.VDef
      (id, [ Term.EApp y; Term.EApp x; Term.EApp family; Term.EApp level ])
    when builtin e "PATHP" = Some id ->
      let y = Eval.force_operand e.core y in
      let x = Eval.force_operand e.core x in
      let family = Eval.force_operand e.core family in
      let level = Eval.force_operand e.core level in
      Some (level, family, x, y)
  | _ -> None

(* The application [p r] of a path [p : PathP A x y], given the quoted
   arguments of its type. *)
let path_application e token (level, family, x, y) path point =
  match builtin e "PATHAPPLY" with
  | Some id ->
      List.fold_left
        (fun fn argument -> Term.App (fn, argument))
        (Term.Def id)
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
        Term.Pi
          ( { (Term.explicit name) with Term.visibility = Term.Implicit },
            domain,
            body )
      in
      let set index = Term.Sort (Term.Universe (Term.Var index)) in
      let level = Term.Def Term.level_type in
      let equality_type =
        hidden "a" level
          (hidden "A" (set 0)
             (Term.Pi
                ( Term.explicit "x",
                  Term.Var 0,
                  Term.Pi (Term.explicit "y", Term.Var 1, set 3) )))
      in
      let refl_type =
        hidden "a" level
          (hidden "A" (set 0)
             (hidden "x" (Term.Var 0)
                (List.fold_left
                   (fun fn arg -> Term.App (fn, arg))
                   (Term.Def equality)
                   [ Term.Var 2; Term.Var 1; Term.Var 0; Term.Var 0 ])))
      in
      let has_type id expected =
        Unify.convertible core 0 (Term.global core id).Term.type_value
          (Eval.eval core [] expected)
      in
      let data = Term.datatype_info core equality in
      let info = Term.constructor_info core refl in
      if
        (not data.Term.record) && data.parameters = 3 && data.indices = 1
        && data.constructors = [| refl |]
        && info.Term.datatype = equality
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
               Term.tick e.core;
               match Scope.find e.scope name with
               | Some { entity = Global { id = found; _ }; _ } -> found = id
               | _ -> false)
             names ->
        id
    | _ -> -1

let update_call_inference e =
  let ids = Interface.inference_marks e.session.view in
  e.core.retain_calls <- true;
  e.core.call_inference <-
    (if Options.lossy_unification e.options then Term.Lossy
     else if
       Options.require_unique_meta_solutions e.options
       || Term.Inference_ids.is_empty ids
     then Term.Unique
     else Term.Marked ids)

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
    Term.extend_rewrite_rules e.core ~previous:before after

let add_rewrite_rules e = function
  | [] -> ()
  | rules ->
      let view = e.session.view in
      let before = Interface.rewrite_rules view in
      List.iter
        (fun rule ->
          let number = Term.add_rewrite_rule e.core rule in
          Interface.happened ~loaded:e.session.loaded view (Rewrite_rule number))
        rules;
      Term.extend_rewrite_rules e.core ~previous:before
        (Interface.rewrite_rules view)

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
  let global = Term.global e.core id in
  if not global.Term.sealed then (
    (match global.definition with
    | Term.Function fn ->
        Ids.replace e.session.seals id { seal with withheld = fn.Term.tree };
        fn.tree <- None
    | Term.Datatype info ->
        Ids.replace e.session.seals id { seal with eta = info.Term.eta };
        info.eta <- false
    | _ -> ());
    Term.withhold_definitions e.core;
    global.sealed <- true)

let disclose e id (seal : seal) =
  let global = Term.global e.core id in
  if global.Term.sealed then (
    (match global.definition with
    | Term.Function fn -> fn.Term.tree <- seal.withheld
    | Term.Datatype info -> info.Term.eta <- seal.eta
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
          if (Term.global e.core id).Term.sealed && shows e seal then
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
  let global = Term.global e.core id in
  match global.Term.definition with
  | Term.Function fn ->
      if global.sealed then
        let seal = Ids.find e.session.seals id in
        Ids.replace e.session.seals id { seal with withheld = Some tree }
      else (
        fn.Term.tree <- Some tree;
        global.call_plan <- Term.compile_call tree)
  | _ -> raise (Term.Internal "installing a tree on a non-function")

(* A function of the type [closed], already closed over the context. *)
let add_closed_function e name closed =
  let id =
    Term.add_global e.core ~name:(qualified e name) ~type_:closed
      ~type_value:(Eval.eval e.core [] closed)
      (Term.Function
         { Term.tree = None; Term.constant = None; Term.builtin = None })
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
  | Term.Meta meta -> not (Ids.mem e.session.kept_types meta)
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      false
  | Term.Lam (_, body) -> term_has_meta e body
  | Term.Pi (_, domain, body) -> term_has_meta e domain || term_has_meta e body
  | Term.App (fn, argument) -> term_has_meta e fn || term_has_meta e argument
  | Term.Proj (record, _, _) -> term_has_meta e record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      term_has_meta e level

let sort_has_meta e level = function
  | Term.VUniverse value | Term.VProposition value | Term.VStrict value ->
      term_has_meta e (Eval.quote e.core level value)
  | Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
  | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe ->
      false

(* A level metavariable created outside a function binder cannot acquire
   a dependency on it. Keep the level equation available to inference in
   that case. A term mentioning the binder may still become independent. *)
let open_codomain_level e ctx = function
  | Term.VUniverse level | Term.VProposition level | Term.VStrict level ->
      let term = Eval.quote e.core (ctx.Context.level + 1) level in
      term_has_meta e term && Term.free_in 0 term
  | Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
  | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe ->
      false

let keep_meta_type e meta ~level ~arity type_ =
  Term.keep_meta e.core meta;
  Ids.replace e.session.kept_types meta
    { kept_level = level; kept_arity = arity; kept_type = type_ }

(* The type of a neutral value, read from its head and eliminations. Lambdas
   and constructors have no inferable type here. *)
let rec type_of e ctx value =
  match Eval.force e.core value with
  | Term.VRigid (variable, spine) -> (
      if variable >= ctx.Context.level then None
      else
        let type_ = Context.slot_type ctx variable in
        match List.rev spine with
        | [] -> Some type_
        | Term.EProj _ :: _ as fields ->
            (* A partial record refinement keeps unsolved fields neutral.
               Their types still depend on the solved fields of this slot. *)
            spine_type e type_ (Context.slot_value e.core ctx variable) fields
        | arguments -> spine_type e type_ (Term.VRigid (variable, [])) arguments
      )
  | Term.VDef (id, _) when id = Term.erased -> None
  | Term.VDef (id, spine) | Term.VBlocked (id, spine, _) ->
      spine_type e (Term.global e.core id).Term.type_value
        (Eval.eval e.core [] (Term.Def id))
        (List.rev spine)
  | Term.VSort sort -> Some (Term.VSort (Unify.successor_sort e.core sort))
  | Term.VLevel _ -> Some (Term.VDef (Term.level_type, []))
  | Term.VLit (Term.Nat _ | Term.Wide_nat _) ->
      Option.map (fun nat -> Term.VDef (nat, [])) (builtin e "NATURAL")
  | Term.VLit (Term.Text _) ->
      Option.map (fun id -> Term.VDef (id, [])) (builtin e "STRING")
  | Term.VLit (Term.Character _) ->
      Option.map (fun id -> Term.VDef (id, [])) (builtin e "CHAR")
  | Term.VLit (Term.Word _) ->
      Option.map (fun id -> Term.VDef (id, [])) (builtin e "WORD64")
  | Term.VLit (Term.Float _) ->
      Option.map (fun id -> Term.VDef (id, [])) (builtin e "FLOAT")
  | Term.VLit (Term.Name _) ->
      Option.map (fun id -> Term.VDef (id, [])) (builtin e "QNAME")
  | Term.VLit (Term.Metavariable _) ->
      Option.map (fun id -> Term.VDef (id, [])) (builtin e "AGDAMETA")
  | Term.VPi (binder, domain, closure) -> (
      match Option.map (Eval.force e.core) (type_of e ctx domain) with
      | Some (Term.VSort domain_sort) -> (
          let inner = bind e ctx "" binder domain in
          let codomain =
            Eval.instantiate e.core closure (Term.VRigid (ctx.level, []))
          in
          match Option.map (Eval.force e.core) (type_of e inner codomain) with
          | Some (Term.VSort codomain_sort)
            when open_codomain_level e ctx codomain_sort ->
              None
          | Some (Term.VSort codomain_sort) -> (
              try
                Some
                  (Term.VSort
                     (Unify.pi_sort e.core ctx.level domain_sort codomain_sort))
              with Term.Invalid_function_sort -> None)
          | _ -> None)
      | _ -> None)
  | Term.VFlex (meta, spine) -> (
      match Ids.find_opt e.session.kept_types meta with
      | Some { kept_arity = arity; kept_type = type_; _ } ->
          let length = List.length spine in
          if length = arity then Some type_
          else if length < arity then None
          else
            (* Only the eliminations past the captured variables are
               applications or projections of the generalized value. *)
            let own = List.rev spine in
            spine_type e type_
              (Term.VFlex (meta, List.rev (Context.take arity own)))
              (Context.drop arity own)
      | None -> None)
  | Term.VCall _ | Term.VPending _ | Term.VField_transport _ -> assert false
  | Term.VLam _ | Term.VCon _ -> None

(* Only the final type is read. [pending] are arguments not yet applied to
   [head], newest first: a projection alone needs the applied head. *)
and spine_type ?(pending = []) e type_ head = function
  | [] -> Some type_
  | Term.EApp argument :: rest -> (
      match Eval.force e.core type_ with
      | Term.VPi (_, _, closure) ->
          codomain e closure head pending argument rest
      | _ -> None)
  | Term.EProj (field, projection) :: rest -> (
      let head = List.fold_right (Fun.flip (Eval.apply e.core)) pending head in
      match Eval.force e.core type_ with
      | Term.VDef (data, spine) -> (
          match datatype_of e data with
          | Some ({ Term.record = true; _ } as info) -> (
              let parameters =
                Context.take info.Term.parameters (arguments_of_spine e spine)
              in
              let constructor =
                ref
                  (List.fold_left (instantiate_pi e)
                     (Term.global e.core info.constructors.(0)).Term.type_value
                     parameters)
              in
              for index = 0 to field - 1 do
                constructor :=
                  instantiate_pi e !constructor
                    (Eval.project e.core head index info.projections.(index))
              done;
              match Eval.force e.core !constructor with
              | Term.VPi (_, domain, _) ->
                  spine_type e domain
                    (Eval.project e.core head field projection)
                    rest
              | _ -> None)
          | _ -> None)
      | _ -> None)

(* When another argument follows, instantiate a syntactic function type
   without evaluating its domain, which nothing here reads. *)
and codomain e (closure : Term.closure) head pending argument rest =
  let argument = Eval.force_operand e.core argument in
  match (closure.body, rest) with
  | Term.Pi (_, _, body), Term.EApp next :: rest ->
      let env = { Term.operand_raw = argument } :: closure.env in
      codomain e { Term.env; body } head (argument :: pending) next rest
  | _ ->
      spine_type ~pending:(argument :: pending) e
        (Eval.instantiate e.core closure argument)
        head rest

(* Whether a type lives in [Prop ℓ] or [Propω]. A function type has the
   kind of its codomain's sort, and the sort of any other type is read from
   the type of its head. An unknown sort is not Prop. *)
let rec proposition e ctx type_ =
  match Eval.force e.core type_ with
  | Term.VPi (binder, domain, closure) ->
      proposition e
        (bind e ctx "" binder domain)
        (Eval.instantiate e.core closure (Term.VRigid (ctx.Context.level, [])))
  | value -> (
      match Option.map (Eval.force e.core) (type_of e ctx value) with
      | Some (Term.VSort (Term.VProposition _ | Term.VProposition_omega _)) ->
          true
      | _ -> false)

(* Whether a domain of the sort [sort] is in Prop, so its argument is
   irrelevant. While a signature is formed the sort of a function type is
   not computed, so that of a function domain is read from the type. *)
let proposition_domain e ctx sort domain =
  match sort with
  | Term.VProposition _ | Term.VProposition_omega _ -> true
  | Term.VUniverse _ | Term.VStrict _ | Term.VStrict_omega _
  | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe ->
      false
  | Term.VOmega _ -> e.sorts_unused && proposition e ctx domain

(* Compare the universe of a solved type before the result of a
   dependent application can hide that level in a maximum. A local
   carrier or level must be a bare variable in the original telescope.
   Leave projections and applied variables to the ordinary obligation,
   which remains in the queue and checks the solution again. *)
let infer_solution_levels ~budget e =
  let core = e.core in
  let inspect obligation =
    match (obligation.obligation_type, obligation.obligation_meta) with
    | Term.VSort (Term.VUniverse level), Term.VFlex (id, _)
      when Term.meta_solved core id
           &&
           match Eval.force core level with Term.VFlex _ -> true | _ -> false
      -> (
        match Eval.force core obligation.obligation_meta with
        | (Term.VDef _ | Term.VRigid (_, [])) as ty -> (
            let ctx = obligation.obligation_ctx in
            match type_of e ctx ty with
            | Some (Term.VSort (Term.VUniverse other)) -> (
                match Eval.force core other with
                | ( Term.VLevel (0, _ :: _ :: _)
                  | Term.VFlex _
                  | Term.VRigid (_, []) ) as other ->
                    ignore (Unify.try_equate core ctx.level level other)
                | _ -> ())
            | _ -> ())
        | _ -> ())
    | _ -> ()
  in
  let rec loop budget = function
    | [] -> ()
    | _ when budget = 0 -> ()
    | x :: xs ->
        Term.tick core;
        inspect x;
        loop (budget - 1) xs
  in
  loop budget e.obligations

(* A local family can distinguish compositions that agree only on their
   common face. Typed comparison of the arguments needs the universe
   of the inferred carrier before it can compare their walls. Retry
   only after a bounded pass has actually solved an obligation. *)
let infer_family_levels e inferred expected =
  e.obligations <> []
  && Options.cubical e.options <> `None
  && (not (Options.cumulativity e.options))
  && (not (Eval.rewriting_active e.core))
  && e.core.operand_capture = None
  &&
  match (Eval.force e.core inferred, Eval.force e.core expected) with
  | Term.VRigid (x, _ :: _), Term.VRigid (y, _ :: _) when x = y ->
      let solved = Term.solved_count e.core in
      infer_solution_levels ~budget:32 e;
      solved <> Term.solved_count e.core
  | _ -> false

(* Checked equality with an Agda-style mismatch report. *)
(* A metavariable of a record type with eta is a tuple of its fields. Agda
   compares a projection of it by expanding it, so a comparison that fails
   on one is tried again once it is expanded. *)
let equate_types e ctx token inferred expected =
  Term.set_origin e.core token;
  let mismatch () =
    fail e token
      (Printf.sprintf "%s !=< %s" (show e ctx inferred) (show e ctx expected))
  in
  try
    Unify.equate_types e.core
      ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
      ctx.Context.level inferred expected
  with Term.Mismatch -> (
    if
      not
        (e.hooks.expand_projected e ctx inferred expected
        || infer_family_levels e inferred expected)
    then mismatch ()
    else
      try
        Unify.equate_types e.core
          ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
          ctx.level inferred expected
      with Term.Mismatch -> mismatch ())

let rec contains_join budget = function
  | _ when budget <= 0 -> false
  | [] -> false
  | Term.EApp { Term.operand_raw = Term.VLevel (0, _ :: _ :: _) } :: _ -> true
  | _ :: rest -> contains_join (budget - 1) rest

let unify e ctx token inferred expected =
  if
    (match (inferred, expected) with
    | Term.VDef (d, xs), Term.VDef (d', ys) when d = d' ->
        contains_join 8 xs || contains_join 8 ys
    | _ -> false)
    && (not (Options.cumulativity e.options))
    && Options.cubical e.options = `None
    && (not (Eval.rewriting_active e.core))
    && e.core.operand_capture = None
  then infer_solution_levels ~budget:16 e;
  equate_types e ctx token inferred expected
