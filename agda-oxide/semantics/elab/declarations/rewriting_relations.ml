(* The relations that rewrite rules are proofs of, as declared by
   [BUILTIN REWRITE]. *)

let require_option e token =
  if not (Options.rewriting e.Session.options) then
    Session.fail e token
      "[NeedOptionRewriting] Option --rewriting needed to add and use rewrite \
       rules";
  match Options.cubical e.options with
  | `None -> ()
  | `Full | `Erased ->
      Session.unsupported e token "rewrite rules under Cubical Agda"

(* A pragma names a definition by a possibly qualified name. *)
let resolve e name =
  match List.rev (String.split_on_char '.' name) with
  | [] -> None
  | last :: path ->
      Option.bind
        (Scope.find_module e.Session.scope (List.rev path))
        (fun scope -> Scope.find scope last)

(* The telescope of a type: its binders and its codomain, with each binder
   instantiated by a fresh variable of the context. *)
let telescope e type_ =
  let rec walk ctx type_ =
    match Eval.force e.Session.core type_ with
    | Term.VPi (binder, domain, closure) ->
        let variable = Term.VRigid (ctx.Context.level, []) in
        walk
          (Session.bind e ctx binder.Term.name binder domain)
          (Eval.instantiate e.core closure variable)
    | core -> (ctx, core)
  in
  walk (Context.empty ()) type_

let refuse_type e token name reason =
  Session.fail e token
    ("[IncorrectTypeForRewriteRelation] " ^ name
   ^ " does not have the right type for a rewriting relation because " ^ reason
    )

(* Agda reduces an eta-expanded reference before taking its name.
   Fresh arguments leave a case split stuck but let a relation that returns
   one of its arguments reduce to a variable. *)
let reduced_head core id (ctx : Context.t) =
  let arguments = List.rev_map (Eval.force_operand core) ctx.env in
  let relation = Eval.force core (Eval.apply_global core id arguments) in
  (* The newest postfix projection is the application's outer head, as
     in Agda's [unSpine]. *)
  let rec head name = function
    | Term.EProj (_, projection) :: _ -> Some projection
    | Term.EApp _ :: rest -> head name rest
    | [] -> name
  in
  match relation with
  | Term.VDef (id, spine) | Term.VBlocked (id, spine, _) -> head (Some id) spine
  | Term.VRigid (_, spine) | Term.VFlex (_, spine) -> head None spine
  | _ -> None

(* Agda's [verifyBuiltinRewrite]: the relation takes at least two arguments,
   the last two visible, and its type ends in a sort. *)
let bind e token name =
  require_option e token;
  let id =
    match resolve e name with
    | Some { entity = Session.Global { id; _ }; _ } -> id
    | Some _ ->
        Session.unsupported e token
          "a rewrite relation that is not a definition"
    | None -> Session.fail e token ("not in scope: " ^ name)
  in
  let ctx, core = telescope e (Term.global e.Session.core id).Term.type_value in
  (match ctx.binders with
  | last :: before :: _ ->
      if
        last.Term.visibility <> Term.Explicit
        || before.Term.visibility <> Term.Explicit
      then
        refuse_type e token name "its two final arguments are not both visible."
  | _ -> refuse_type e token name "it should accept at least two arguments");
  (match core with
  | Term.VSort _ -> ()
  | core ->
      refuse_type e token name
        ("its type does not end in a sort, but in " ^ Session.show e ctx core));
  match reduced_head e.core id ctx with
  | Some head when head >= 0 ->
      Session.happened e (Interface.Rewrite_relation head)
  | _ -> Session.fail e token "[InvalidBuiltin] Invalid rewrite relation"
