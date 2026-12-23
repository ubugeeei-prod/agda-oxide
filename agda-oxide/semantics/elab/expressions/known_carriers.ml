(* Apply a head to hidden arguments that the expected type determines. *)
let instantiate_hidden e ctx term type_ values =
  List.fold_left
    (fun (term, type_) value ->
      ( Term.App (term, Session.quote e ctx value),
        Session.instantiate_pi e type_ value ))
    (term, type_) values

let is_explicit (argument : Operators.argument) =
  argument.arg_visibility = Term.Explicit

(* Give a head the arguments that its expected type already shows, before
   its written arguments are checked. *)
let apply (e : Session.state) ctx token term type_ arguments expected =
  let is_primitive name id =
    Options.cubical e.options <> `None && Session.builtin e name = Some id
  in
  match (term, arguments, expected) with
  | Term.Var _, _ :: _, Term.VSort (Term.VUniverse _) ->
      ( term,
        Expression_relations.pending_relation e ctx token type_ arguments
          expected )
  | Term.Def id, [ sides; base ], Term.VDef (data, _)
    when is_explicit sides && is_explicit base
         && is_primitive "primHComp" id
         && Option.is_some (Session.datatype_of e data) -> (
      (* Check the sides of a saturated homogeneous composition at
         the known result carrier. In a dependent pair its first
         component can then determine a Glue type for the second
         component before the face variables go out of scope. *)
      match Option.map (Eval.force e.core) (Session.type_of e ctx expected) with
      | Some (Term.VSort (Term.VUniverse level)) ->
          instantiate_hidden e ctx term type_ [ level; expected ]
      | _ -> (term, type_))
  | ( Term.Def id,
      [ side; base ],
      Term.VDef
        ( glue,
          ([
             Term.EApp _;
             Term.EApp _;
             Term.EApp _;
             Term.EApp _;
             Term.EApp _;
             Term.EApp _;
           ] as spine) ) )
    when is_explicit side && is_explicit base
         && is_primitive "prim^glue" id
         && (match side.arg_tree with
            | Mixfix.Leaf expr ->
                not (Expression_systems.unannotated_lambda expr)
            | _ -> true)
         &&
         match (Term.global e.core glue).definition with
         | Term.Primitive (Term.Kan (Term.Glue_type _, _)) -> true
         | _ -> false ->
      (* A system or a typed side can determine its extent. A plain
         lambda may leave the face unsolved and needs ordinary
         inference, even with a known result type. *)
      instantiate_hidden e ctx term type_ (Session.arguments_of_spine e spine)
  (* [inS] returns a subtype whose partial element depends on the
     argument. Its carrier is already known from an expected [Sub].
     In particular a lambda at a path carrier must bind an interval
     and check the endpoints, even before the face is compared. *)
  | ( Term.Def id,
      [ argument ],
      Term.VDef (sub, [ _; Term.EApp face; Term.EApp carrier; Term.EApp level ])
    )
    when is_explicit argument && is_primitive "SUBIN" id
         && Session.builtin e "SUB" = Some sub
         && Option.is_some
              (Session.path_type e (Eval.force_operand e.core carrier)) ->
      instantiate_hidden e ctx term type_
        (List.map (Eval.force_operand e.core) [ level; carrier; face ])
  | _ -> (term, type_)
