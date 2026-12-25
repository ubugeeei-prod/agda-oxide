(* The type of a constructor after its parameters, and the arguments that
   are left for its fields. Parameters are not stored in constructor terms,
   but they are the first hidden arguments a constructor takes: one that is
   written is checked, the others are those of the expected type when it is
   [known], and metavariables otherwise. [check] checks an argument. *)
let constructor_fields ~check ?(fixed = 0) (e : Session.state) ctx id known
    (arguments : Operators.argument list) =
  let constructor = Session.constructor_of e id in
  (* The parameters of the modules still open here come from the context,
     and the written arguments start after them. *)
  let shared = Session.shared_parameters e ctx constructor.Term.datatype in
  let rec go slot type_ count known (arguments : Operators.argument list) =
    if count = 0 then (type_, arguments)
    else
      match Eval.force e.core type_ with
      | Term.VPi (_, _, closure) when slot < shared ->
          let value, known =
            match known with
            | value :: known -> (value, known)
            | [] -> (Context.slot_value e.core ctx slot, [])
          in
          go (slot + 1)
            (Eval.instantiate e.core closure value)
            (count - 1) known arguments
      | Term.VPi (binder, domain, closure) ->
          let given, arguments =
            match arguments with
            | ({ Operators.arg_visibility; arg_name; _ } as argument) :: rest
              when slot >= fixed
                   && arg_visibility = binder.Term.visibility
                   &&
                   match arg_name with
                   | None -> true
                   | Some name -> String.equal name binder.name ->
                (Some argument, rest)
            | _ -> (None, arguments)
          in
          let expected, known =
            match known with
            | value :: known -> (Some value, known)
            | [] -> (None, [])
          in
          let value =
            match (given, expected) with
            | Some argument, _ ->
                let value =
                  let ctx = Context.argument_scope binder ctx in
                  Session.erased_position e binder.erased (fun () ->
                      Session.eval e ctx (check e ctx argument domain))
                in
                Option.iter
                  (Session.unify e ctx
                     (Operators.tree_token e argument.Operators.arg_tree)
                     value)
                  expected;
                value
            | None, Some value -> value
            | None, None when binder.visibility = Term.Instance ->
                Session.eval e ctx
                  (Instances.resolve_binder e ctx (Term.origin e.core) binder
                     domain)
            | None, None ->
                Session.eval e ctx
                  (Metas.omitted_meta e ctx (Term.origin e.core) binder closure
                     domain)
          in
          go (slot + 1)
            (Eval.instantiate e.core closure value)
            (count - 1) known arguments
      | _ -> raise (Term.Internal "constructor parameter telescope")
  in
  go 0 (Term.global e.core id).Term.type_value constructor.parameters known
    arguments

let insert_instance e ctx token term (binder : Term.binder) domain closure =
  let evidence = Instances.resolve_binder e ctx token binder domain in
  let argument =
    if binder.Term.irrelevant then Term.App (Term.Def Term.erased, evidence)
    else evidence
  in
  let value = Session.eval e ctx argument in
  (Term.App (term, argument), Eval.instantiate e.Session.core closure value)

(* Apply a term to metavariables and instance solutions for the hidden
   arguments it still takes. *)
let rec insert_hidden ~expected e ctx pending term type_ =
  match Eval.force e.Session.core type_ with
  | Term.VPi (binder, domain, closure)
    when binder.visibility = Term.Implicit && binder.irrelevant ->
      let evidence =
        Metas.irrelevant_meta e ctx (Term.origin e.core) ~erased:binder.erased
          domain
      in
      insert_hidden ~expected e ctx pending
        (Term.App (term, evidence))
        (Eval.instantiate e.core closure (Session.eval e ctx evidence))
  | Term.VPi (binder, domain, closure) when binder.visibility = Term.Implicit ->
      let meta =
        Metas.omitted_with_result ~expected e ctx (Term.origin e.core) binder
          closure domain
      in
      insert_hidden ~expected e ctx pending
        (Term.App (term, meta))
        (Eval.instantiate e.core closure (Session.eval e ctx meta))
  | Term.VPi (binder, domain, closure)
    when (match expected with Null -> false | This _ -> true)
         && binder.visibility = Term.Instance
         && binder.irrelevant ->
      let token = Term.origin e.core in
      let evidence = Instances.irrelevant_evidence e ctx token in
      let argument = Term.App (Term.Def Term.erased, evidence) in
      insert_hidden ~expected e ctx
        ((token, binder, domain, evidence) :: pending)
        (Term.App (term, argument))
        (Eval.instantiate e.core closure (Session.eval e ctx argument))
  | Term.VPi (binder, domain, closure) when binder.visibility = Term.Instance ->
      let term, type_ =
        insert_instance e ctx (Term.origin e.core) term binder domain closure
      in
      insert_hidden ~expected e ctx pending term type_
  | reduced ->
      (* Preserve the original family call for checking blocked projections. *)
      #(term, reduced, type_, pending)

let insert_implicit e ctx term type_ =
  let #(term, type_, _, _) = insert_hidden ~expected:Null e ctx [] term type_ in
  (term, type_)

(* Apply a copy to [count] of its module's parameters. An argument that is
   written for a hidden one is checked; the others are searched or left
   open. *)
let rec insert_parameters ?check e ctx count term type_
    (arguments : Operators.argument list) =
  if count = 0 then (term, arguments)
  else
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, domain, closure) ->
        let is_instance = binder.visibility = Term.Instance in
        let supplies (argument : Operators.argument) =
          (argument.arg_visibility
          = if is_instance then Term.Instance else Term.Implicit)
          && Option.fold ~none:true ~some:(String.equal binder.name)
               argument.arg_name
        in
        let origin = Term.origin e.core in
        let argument, arguments =
          match (check, arguments) with
          | Some check, argument :: rest when supplies argument ->
              (check e ctx argument domain, rest)
          | _ when is_instance ->
              (Instances.resolve_binder e ctx origin binder domain, arguments)
          | _ ->
              (Metas.omitted_meta e ctx origin binder closure domain, arguments)
        in
        insert_parameters ?check e ctx (count - 1)
          (Term.App (term, argument))
          (Eval.instantiate e.core closure (Session.eval e ctx argument))
          arguments
    | _ -> (term, arguments)

(* A copied constructor still takes its enclosing module's parameters.
   Check written arguments in order and search for omitted instances. *)
let written_parameters ?check e ctx token id
    (arguments : Operators.argument list) =
  let copies =
    Option.value ~default:[]
      (Hashtbl.find_opt e.Session.fixed_constructors token)
  in
  match List.find_opt (fun use -> use.Session.constructor = id) copies with
  | Some
      {
        Session.fixed =
          Some (Session.Global { id = copy; prefix; parameters; _ });
        _;
      } -> (
      (* Only the module parameters the copy still takes are inserted,
         not the indices of the datatype it stands for. *)
      let term, type_ = Head_names.global_reference e ctx copy prefix in
      let term, arguments =
        insert_parameters ?check e ctx parameters term type_ arguments
      in
      match Eval.force e.core (Session.eval e ctx term) with
      | Term.VDef (_, spine) -> (Session.arguments_of_spine e spine, arguments)
      | _ -> raise (Term.Internal "copied datatype"))
  | _ -> ([], arguments)

let fixed_parameters e ctx token id = fst (written_parameters e ctx token id [])

(* What a copied constructor in a pattern fixes. Agda's [checkParameters]
   compares the parameters only when the copy of the datatype reduces
   without arguments: when it takes none of its module's parameters. *)
let pattern_parameters e ctx token id =
  match Hashtbl.find_opt e.Session.fixed_constructors token with
  | Some uses
    when List.exists
           (fun use ->
             match use with
             | {
              Session.constructor;
              fixed = Some (Session.Global { parameters; _ });
             } ->
                 constructor = id && parameters > 0
             | _ -> false)
           uses ->
      []
  | _ -> fixed_parameters e ctx token id

(* A copied constructor's fixed parameters must be those of the type it is
   used at. *)
let check_fixed_parameters e ctx token fixed expected =
  let rec go fixed expected =
    match (fixed, expected) with
    | value :: fixed, other :: expected ->
        Session.unify e ctx token value other;
        go fixed expected
    | _ -> ()
  in
  go fixed expected

(* A local pattern lambda can be waiting on the family of a record.
   A law such as [(x : M) → op x unit ≡ x] first fixes that family through
   its domain. Check the operation before solving it from a single input.
   The whole function comparison still runs below. *)
let settle_law e ctx token inferred expected =
  match (Eval.force e.Session.core inferred, Eval.force e.core expected) with
  | Term.VPi (given, source, _), Term.VPi (wanted, target, body)
    when given.Term.visibility = Term.Explicit
         && wanted.Term.visibility = Term.Explicit
         && not
              (given.irrelevant || wanted.irrelevant || given.erased
             || wanted.erased) -> (
      let rec result level body =
        Term.tick e.core;
        match
          Eval.force e.core
            (Eval.instantiate e.core body (Term.VRigid (level, [])))
        with
        | Term.VPi ({ Term.visibility = Term.Explicit; _ }, _, rest) ->
            result (level + 1) rest
        | other -> Session.path_type e other
      in
      let pending value =
        match Eval.force e.core value with
        | Term.VFlex (meta, Term.EApp _ :: _) ->
            List.exists
              (fun obligation ->
                Term.tick e.core;
                obligation.Session.constructor_meta = meta
                &&
                match obligation.constructor_operands with
                | Session.Postponed_lambda
                    { lambda = { form = Parse.Ext_lambda _; _ }; _ } ->
                    true
                | _ -> false)
              e.constructor_obligations
        | _ -> false
      in
      match result ctx.Context.level body with
      | Some (_, _, left, right) when pending left || pending right ->
          Session.unify e ctx token source target;
          ignore (Metas.settle_constructors e)
      | _ -> ())
  | _ -> ()

(* In lossy mode keep the family call for the argument and image trial,
   even when its index reduces it to an explicit function. Expose hidden
   binders for implicit insertion. *)
let comparison_family e original reduced =
  match (original, reduced) with
  | Term.VCall _, Term.VPi ({ visibility = Term.Explicit; _ }, _, _)
  | Term.VCall _, (Term.VDef _ | Term.VBlocked _ | Term.VRigid _)
    when e.Session.core.call_inference = Term.Lossy ->
      original
  | _ -> reduced

(* Agda reduces the type of an operand without arguments before it compares
   that type with the expected one. A field of a known record then no longer
   names its arguments, so comparing them would solve more than Agda does. *)
let operand_family e term original reduced expected =
  match (term, original, expected) with
  | ( (Term.Var _ | Term.Def _),
      Term.VCall (id, left, _),
      Term.VCall (other, right, _) )
    when id = other && Unify.same_known_record e.Session.core id left right ->
      reduced
  | _ -> comparison_family e original reduced

(* PartialP φ A computes to .(p : IsOne φ) → A p. Infer the
   family before comparison on the irrelevant argument loses its head.
   The complete function type is still checked below. *)
let settle_partial_family e ctx inferred expected =
  let core = e.Session.core in
  let family = function
    | Term.VPi
        ( {
            Term.visibility = Term.Explicit;
            irrelevant = true;
            erased = false;
            flat = false;
            _;
          },
          domain,
          {
            Term.body =
              Term.App (Term.Var 1, Term.App (Term.Def erased, Term.Var 0));
            env = fn :: _;
          } )
      when erased = Term.erased -> (
        match Eval.force core domain with
        | Term.VDef (id, [ Term.EApp _ ]) when id = core.faces.is_one ->
            Some (domain, Eval.force core (Eval.force_operand core fn))
        | _ -> None)
    | _ -> None
  in
  match family inferred with
  | Some (domain, (Term.VFlex _ as meta)) -> (
      match family (Eval.force core expected) with
      | Some (target, (Term.VRigid (_, []) as known))
        when Unify.convertible core ctx.Context.level domain target ->
          ignore (Unify.try_equate core ctx.level meta known)
      | _ -> ())
  | _ -> ()

(* In [P (compose f ?g)] the nested call can project the result of
   [?g] while comparing the two function types. Only look through the
   retained arguments. Never force a call just to find a candidate. *)
let settle_composed_function e token original reduced =
  let last = function
    | Term.VCall (_, Term.EApp argument :: _, _) ->
        This argument.Term.operand_raw
    | _ -> Null
  in
  match reduced with
  | Term.VPi _
    when e.Session.core.call_inference = Term.Lossy
         && e.core.operand_capture = None
         && not (Eval.rewriting_active e.core) -> (
      match last original with
      | This call -> (
          match last call with
          | This (Term.VFlex (meta, _)) ->
              Metas.expand_applied_function e token meta
          | _ -> ())
      | Null -> ())
  | _ -> ()

(* Settle projected images before lossy reflexivity can equate them. *)
let settle_images e term expected =
  let core = e.Session.core in
  if
    core.call_inference = Term.Lossy
    && Term.postponed core <> []
    && core.operand_capture = None
    && not (Eval.rewriting_active core)
  then
    match (term, Eval.force core expected) with
    | Term.Con _, Term.VDef (id, Term.EApp y :: Term.EApp x :: _)
      when Session.builtin e "EQUALITY" = Some id -> (
        let image arg =
          Eval.expose_solution core (Eval.force_operand core arg)
        in
        match (image x, image y) with
        | Term.VCall (f, _, _), Term.VCall (g, _, _) when f = g ->
            Metas.settle e;
            Metas.retry_equations e
        | _ -> ())
    | _ -> ()

let check_implicit e ctx token term type_ expected =
  settle_images e term expected;
  let #(term, type_, original, pending) =
    insert_hidden ~expected:(This expected) e ctx [] term type_
  in
  if
    e.Session.constructor_obligations <> [] && Options.cubical e.options = `Full
  then settle_law e ctx token type_ expected;
  if Options.cubical e.options <> `None then
    settle_partial_family e ctx type_ expected;
  settle_composed_function e token original type_;
  Metas.settle_call_instances e ~original type_ expected;
  let type_ = operand_family e term original type_ expected in
  Head_targets.retry_section e type_ expected;
  Sizes.subtype
    ~value:(lazy (Session.eval e ctx term))
    e ctx token type_ expected;
  (match pending with
  | [] -> ()
  | requests ->
      List.iter
        (fun (token, binder, domain, meta) ->
          ignore (Instances.resolve_binder ~meta e ctx token binder domain))
        (List.rev requests));
  term
