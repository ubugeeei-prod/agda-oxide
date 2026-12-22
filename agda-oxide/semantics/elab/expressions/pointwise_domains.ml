(* In [λ x → f (g x)], the declared type of [g] gives the type of [x].
   Follow explicit arguments beside the head's type. A parameter whose type
   is itself an argument of the head says nothing about [x], and a head
   taking instances may need the fields of the domain first. *)
let supplies_domain (e : Session.state) (ctx : Context.t) name binder domain
    body =
  let core = e.core in
  let inner = Context.bind core ctx name binder domain in
  let itself (expr : Parse.expr) =
    match expr.form with
    | Parse.Ident ->
        expr.first = expr.last && Lex.matches e.tokens expr.first name
    | _ -> false
  in
  let head_type (head : Parse.expr) =
    if head.first <> head.last then None
    else
      let index = Context.lookup inner (Session.text e head.first) in
      if index > 0 then Some (List.nth inner.types index)
      else if index = 0 then None
      else
        match Session.find_entity e head with
        | Some (Session.Global { id; prefix = 0; _ }) ->
            Some (Term.global core id).Term.type_value
        | _ -> None
  in
  let rec application expr =
    Term.tick core;
    match (expr : Parse.expr).form with
    | Parse.Paren expr -> application expr
    | Parse.Raw_app _ -> (
        match Operators.tree_of e inner expr with
        | Mixfix.Apply (Mixfix.Leaf ({ form = Parse.Ident; _ } as head), args)
          -> (
            match head_type head with
            | Some type_ -> arguments inner.level type_ args
            | None -> false)
        | _ -> false)
    | _ -> false
  and arguments level type_ args =
    Term.tick core;
    match (Eval.force core type_, args) with
    | ( Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, codomain),
        arg :: rest ) ->
        (match arg with
        | Mixfix.Leaf expr when itself expr -> fixes domain
        | Mixfix.Leaf expr -> application expr
        | _ -> false)
        || next level codomain rest
    | Term.VPi ({ Term.visibility = Term.Implicit; _ }, _, codomain), _ :: _ ->
        next level codomain args
    | _ -> false
  and next level codomain args =
    let point = Term.VRigid (level, []) in
    arguments (level + 1) (Eval.instantiate core codomain point) args
  and fixes domain =
    match Eval.force core domain with
    | Term.VFlex _ -> false
    | Term.VRigid (level, _) -> level < ctx.level
    | _ -> true
  in
  application body

(* A proof given at each point of a still unknown domain. Instance lookup
   in its body can need the fields of that domain, which a later argument
   may determine. *)
let waits (e : Session.state) (ctx : Context.t) name binder domain codomain body
    =
  let point = Term.VRigid (ctx.level, []) in
  let result = Eval.instantiate e.core codomain point in
  Option.is_some (Session.path_type e result)
  ||
  match Eval.force e.core result with
  | Term.VDef (id, _) when Session.builtin e "SIGMA" = Some id ->
      not (supplies_domain e ctx name binder domain body)
  | _ -> false
