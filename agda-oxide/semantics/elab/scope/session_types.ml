include Session_scope

let builtin e name =
  Interface.builtin ~loaded:e.session.loaded e.session.view name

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

(* The domains to remember while reading one type. *)
let reads = 8

(* The type of a neutral value, read from its head and eliminations. Lambdas
   and constructors have no inferable type here. *)
let rec type_of e ctx value = typed [] e ctx value

(* A solved type can hold its predecessor in a domain and in the codomain,
   so its tree doubles where its graph grows by one node. [read] holds the
   domains already read in this context or one that it extends, newest first,
   with their types. Neither depends on the variables bound since. *)
and typed read e ctx value =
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
      let domain_type, read = component_type read e ctx domain in
      match domain_type with
      | Some (Term.VSort domain_sort) -> (
          let inner = bind e ctx "" binder domain in
          let codomain =
            Eval.instantiate e.core closure (Term.VRigid (ctx.level, []))
          in
          let codomain_type, _ = component_type read e inner codomain in
          match codomain_type with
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

and component_type read e ctx value =
  let value = Eval.force e.core value in
  match List.find_opt (fun (known, _) -> known == value) read with
  | Some (_, type_) -> (type_, read)
  | None ->
      let type_ = Option.map (Eval.force e.core) (typed read e ctx value) in
      (type_, (value, type_) :: Context.take (reads - 1) read)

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
