(* Agda checks [♯ e] against [∞ A] as a fresh definition by copatterns,
   [♭ (♯-n Γ) = e] over the context, in the mutual block of the definition
   being checked. Its clause is guarded by [♭], and [e] is not evaluated
   until the suspension is forced. *)
let delay (rules : Expression_context.checker) (e : Session.state) ctx token
    argument expected =
  let inf = Option.get (Session.builtin e "INFINITY") in
  let content =
    match Eval.force e.core expected with
    | Term.VDef (head, [ Term.EApp content; Term.EApp _ ]) when head = inf ->
        let content = Eval.force_operand e.core content in
        content
    | _ -> Session.unsupported e token "♯ where the type ∞ A is not known yet"
  in
  let body = rules.check_argument e ctx argument content in
  e.auxiliaries <- e.auxiliaries + 1;
  let name = Printf.sprintf "♯-%d" e.auxiliaries in
  let rec bound count tree =
    if count = 0 then tree else bound (count - 1) (Term.Bind tree)
  in
  let prefix, (body, close_type, arguments) =
    match e.generalizing with
    | Some ({ Session.created = _ :: _; _ } as g) ->
        (g.Session.outer.level, e.hooks.capture_signature e ctx g body)
    | _ -> (ctx.Context.level, (body, Context.close ctx, []))
  in
  let arity = ctx.level + List.length arguments in
  let helper name type_ =
    Session.add_closed_function e name
      (close_type (Session.quote_type e ctx type_))
  in
  let forced = helper (name ^ "-♭") content in
  Session.install e forced (bound arity (Term.Body body));
  let delayed = helper name expected in
  Session.install e delayed
    (bound arity
       (Term.Copattern
          { record = inf; fields = Iarray.init 1 (fun _ -> forced) }));
  e.group <- (delayed, token) :: (forced, token) :: e.group;
  Session.signature_reference e ctx delayed prefix arguments

(* After SHARP is bound, [♯_] is the only constructor that a scope names as
   a global. *)
let is_sharp e id =
  match (Term.global e.Session.core id).Term.definition with
  | Term.Constructor _ -> true
  | _ -> false
