(* In a congruence the lambda takes an element of the path's
   carrier. A projection of that element can itself be a path.
   Compare at a fresh point without solving the unknown domain. *)
let supplies_domain (e : Session.state) (ctx : Context.t) domain family =
  match Eval.force e.core domain with
  | Term.VPi ({ Term.visibility = Term.Explicit; _ }, input, _) ->
      let point = Term.VRigid (ctx.level + 1, []) in
      Unify.convertible e.core (ctx.level + 2) input
        (Eval.apply e.core family point)
  | _ -> false

(* In [cong f (trans p q)] comparing [f x ≡ f y] with the goal
   can fix the endpoints needed inside [p]. Check [f] and continue
   planning through [{x y} → x ≡ y → f x ≡ f y]. *)
let congruence (e : Session.state) expected (closure : Term.closure) rest =
  let equality id = function
    | Term.App (Term.App (Term.Def head, _), _) -> head = id
    | _ -> false
  in
  match (expected, rest, closure.body) with
  | ( Term.VDef (id, _),
      [ { Operators.arg_visibility = Term.Explicit; _ } ],
      Term.Pi
        ( { visibility = Term.Implicit; _ },
          _,
          Term.Pi
            ( { visibility = Term.Implicit; _ },
              _,
              Term.Pi
                ( { visibility = Term.Explicit; _ },
                  Term.App (Term.App (input, Term.Var 1), Term.Var 0),
                  Term.App
                    ( Term.App (output, Term.App (Term.Var 3, Term.Var 2)),
                      Term.App (Term.Var 3, Term.Var 1) ) ) ) ) ) ->
      equality id input && equality id output
      && Session.builtin e "EQUALITY" = Some id
  | _ -> false

(* In [cancel a _ _ proof] and [reduce a _ proof] the result equality
   supplies the missing indices. Continue past a and each written hole. *)
let equality_indices (e : Session.state) expected (binder : Term.binder)
    argument rest =
  let hole (arg : Operators.argument) =
    match arg.arg_tree with
    | Mixfix.Leaf { form = Parse.Underscore; _ } -> true
    | _ -> false
  in
  binder.visibility = Term.Explicit
  && (not (binder.irrelevant || binder.erased))
  && (match rest with
     | [ _ ] -> hole argument
     | [ next; _ ] -> hole next
     | [ left; right; _ ] -> hole left && hole right
     | _ -> false)
  &&
  match Eval.force e.core expected with
  | Term.VDef (id, _) -> Session.builtin e "EQUALITY" = Some id
  | _ -> false

let independent_path (e : Session.state) (ctx : Context.t) binder domain
    (closure : Term.closure) input =
  let path =
    Eval.eval e.core
      ({ Term.operand_raw = Term.VRigid (ctx.level, []) } :: closure.env)
      input
  in
  match Session.path_type e path with
  | Some (_, line, _, _) ->
      (Head_order.returns_type e ctx.level domain
      || supplies_domain e ctx domain line)
      && not
           (Term.free_in 0 input
           && Session.mentions e
                (Session.bind e ctx "" binder domain)
                ctx.level path)
  | None -> false

(* The proof in [subst (λ f → f _ _ r) eq p] or [cong (λ f → f x) eq]
   can reveal hidden parameters before the first written argument. *)
let equality_motive (e : Session.state) (ctx : Context.t) expected domain
    closure family proof =
  let fresh slot operand =
    match Eval.force e.core (Eval.force_operand e.core operand) with
    | Term.VRigid (level, []) -> level = slot
    | _ -> false
  in
  let rec endpoints slot value =
    match Eval.force e.core value with
    | Term.VPi
        ( {
            visibility = Term.Implicit;
            irrelevant = false;
            erased = false;
            flat = false;
            tactic = None;
            _;
          },
          _,
          body )
      when slot < ctx.level + 3 ->
        endpoints (slot + 1)
          (Eval.instantiate e.core body (Term.VRigid (slot, [])))
    | Term.VPi
        ( { visibility = Term.Explicit; irrelevant = false; erased = false; _ },
          input,
          _ )
      when slot = ctx.level + 3 -> (
        match Eval.force e.core input with
        | Term.VDef (id, Term.EApp y :: Term.EApp x :: _) ->
            Session.builtin e "EQUALITY" = Some id
            && fresh (slot - 2) x
            && fresh (slot - 1) y
        | _ -> false)
    | _ -> false
  in
  Head_order.has_lambda family
  && Head_operands.needs_hidden_domain ~partial:true e family.arg_tree domain
  && (not (Head_order.has_lambda proof))
  && Head_order.operand proof
  && (not (Head_macros.macro_operand e ctx proof))
  && (Head_order.returns_type e ctx.level domain
     || congruence e expected closure [ proof ])
  && endpoints (ctx.level + 1)
       (Eval.instantiate e.core closure (Term.VRigid (ctx.level, [])))

let transport (e : Session.state) ctx token domain closure family proof
    (checked @ local) =
  let origin = Operators.tree_token e family.Operators.arg_tree in
  let placeholder = Session.eval e ctx (Metas.typed_meta e ctx origin domain) in
  let endpoint type_ =
    match Eval.force e.core type_ with
    | Term.VPi (binder, input, body) when binder.visibility = Term.Implicit ->
        Term.set_origin e.core token;
        let arg = Metas.omitted_meta e ctx token binder body input in
        (arg, Eval.instantiate e.core body (Session.eval e ctx arg))
    | _ -> raise (Term.Internal "missing equality endpoint")
  in
  let x, next = endpoint (Eval.instantiate e.core closure placeholder) in
  let y, next = endpoint next in
  match Eval.force e.core next with
  | Term.VPi (binder, input, body) when binder.visibility = Term.Explicit ->
      let q = checked (Head_plan.Waiting (proof, input, Unrestricted)) in
      let motive =
        checked
          (Head_plan.Constrained
             {
               argument = family;
               domain;
               placeholder;
               erased = false;
               flat = false;
             })
      in
      let result = Eval.instantiate e.core body (Session.eval e ctx q) in
      (motive, x, y, q, result)
  | _ -> raise (Term.Internal "missing equality argument")
