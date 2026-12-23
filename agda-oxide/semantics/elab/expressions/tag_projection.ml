let closed_head core value =
  match Eval.force core value with Term.VDef (_, []) -> true | _ -> false

let visible (binder : Term.binder) =
  binder.visibility = Term.Explicit && not (binder.erased || binder.irrelevant)

let tag_pattern id child =
  let ordinary (arg : Session.arg_pattern) =
    arg.visibility = Term.Explicit && arg.argument = None
  in
  match child.Session.with_patterns with
  | [ Session.P_con ([ head ], [ first; second ], _) ]
    when head = id && child.children = [] && ordinary first && ordinary second
    -> (
      match (first.pattern, second.pattern) with
      | (Session.P_con (_, [], _) as pattern), Session.P_wild -> Some pattern
      | _ -> None)
  | _ -> None

(* SIGMA checks the type of the record and its arity. Inspect the
   constructor telescope for the actual field types and modalities. *)
let project_first e pair id args fst =
  let core = e.Session.core in
  let fields =
    List.fold_left (Session.instantiate_pi e)
      (Term.global core id).Term.type_value
      (Session.arguments_of_spine e args)
  in
  match
    (Eval.force core pair.Abstraction.item_value, Eval.force core fields)
  with
  | Term.VCon (ctor, [ _; _ ]), Term.VPi (binder, carrier, body)
    when ctor = id && visible binder && closed_head core carrier -> (
      let value = Eval.project core pair.item_value 0 fst in
      match Eval.force core (Eval.instantiate core body value) with
      | Term.VPi (second, _, _) when visible second ->
          let term = Term.Proj (pair.item_term, 0, fst) in
          Some
            {
              pair with
              item_term = term;
              item_value = value;
              item_type = carrier;
            }
      | _ -> None)
  | _ -> None

(* For [with pack b] followed by [true , _] and [false , _],
   the generated function need only split on the tag. Otherwise a
   later [with b] can change the witness but leave its type indexed
   by the original b. Only project an evaluated eta pair after checking
   the whole scrutinee. Require closed context and result types so no
   other part of the telescope changes when we abstract the tag. *)
let project_tag e (p : Session.problem) ctx children items =
  let unchanged = (items, fun child -> child.Session.with_patterns) in
  let closed = closed_head e.Session.core in
  match items with
  | [ pair ]
    when pair.Abstraction.item_equation = Abstraction.Plain
         && visible pair.item_binder && p.boundaries = [] && children <> []
         && Options.cubical e.options <> `None -> (
      match Eval.force e.core pair.item_type with
      | Term.VDef (sigma, ([ _; _; _; _ ] as args))
        when Session.builtin e "SIGMA" = Some sigma -> (
          let data = Term.datatype_info e.core sigma in
          match (data.constructors, data.projections) with
          | [| id |], [| fst; _ |]
            when data.eta && data.record && data.defined
                 && List.for_all
                      (fun child -> Option.is_some (tag_pattern id child))
                      children
                 && closed p.target
                 && List.for_all closed ctx.Context.types -> (
              match project_first e pair id args fst with
              | Some item ->
                  ([ item ], fun child -> [ Option.get (tag_pattern id child) ])
              | None -> unchanged)
          | _ -> unchanged)
      | _ -> unchanged)
  | _ -> unchanged
