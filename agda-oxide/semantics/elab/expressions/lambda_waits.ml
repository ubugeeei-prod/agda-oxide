(* Whether a lambda waits for a better known type: a later operand of the
   enclosing application, or its result, may still settle a domain that
   checking the body now would have to guess. *)

let is_flexible (e : Session.state) type_ =
  match Eval.force e.core type_ with Term.VFlex _ -> true | _ -> false

(* The domain of an absurd lambda can have a known head but open indices.
   A later argument of an enclosing application may determine emptiness. *)
let waits_for_empty_domain e ctx visibility expected =
  let rec inspect level type_ =
    match Eval.force e.Session.core type_ with
    | Term.VFlex _ -> true
    | Term.VPi (binder, domain, _) when binder.visibility = visibility ->
        Session.term_has_meta e (Eval.quote e.core level domain)
    | Term.VPi (binder, _, closure) when binder.visibility <> Term.Explicit ->
        Term.tick e.core;
        inspect (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | _ -> false
  in
  inspect ctx.Context.level expected

(* In a local family such as [λ i → P (p i)], a later use of p
   can still decide whether it is a path or a function. Wait only
   for a direct application of a local to this interval binder. *)
let rec pending_interval_argument e ctx name (arg : Parse.expr) =
  match arg.form with
  | Parse.Paren inner ->
      Term.tick e.Session.core;
      pending_interval_argument e ctx name inner
  | Parse.Raw_app
      [
        ({ form = Parse.Ident; _ } as fn); ({ form = Parse.Ident; _ } as point);
      ]
    when fn.first = fn.last && point.first = point.last
         && String.equal (Session.text e point.first) name ->
      let spelling = Session.text e fn.first in
      let index = Context.lookup ctx spelling in
      index >= 0
      && (not (String.equal spelling name))
      && is_flexible e (List.nth ctx.Context.types index)
  | _ -> false

(* A lambda's parameter can contribute instance fields even when
   unnamed. Let its domain settle before an overloaded numeral
   decides whether the next argument can be applied. *)
let uses_numeral e (body : Parse.expr) =
  let rec search i =
    Term.tick e.Session.core;
    i <= body.last
    &&
    match Lex.kind e.tokens i with
    | Lex.Decimal | Lex.Natural -> true
    | _ -> search (i + 1)
  in
  Session.literal_converter e Interface.From_nat >= 0 && search body.first

(* Grouping an application must not make its numeral instance run
   before the lambda binder has a known type. *)
let rec numeral_application e (body : Parse.expr) =
  match body.form with
  | Parse.Paren inner ->
      Term.tick e.Session.core;
      numeral_application e inner
  | Parse.Raw_app _ -> uses_numeral e body
  | _ -> false

(* A later use can decide whether [h] is a square or a function.
   Look for [h i j] or [h j i] at the head of the body, or as a
   parenthesised operand. In [g h i j] the arguments belong to g. *)
let pending_square e ctx i j args =
  let i = Session.text e i and j = Session.text e j in
  let candidate (fn : Parse.expr) (x : Parse.expr) (y : Parse.expr) =
    match (fn.form, x.form, y.form) with
    | Parse.Ident, Parse.Ident, Parse.Ident
      when fn.first = fn.last && x.first = x.last && y.first = y.last ->
        let a = Session.text e x.first and b = Session.text e y.first in
        ((String.equal a i && String.equal b j)
        || (String.equal a j && String.equal b i))
        &&
        let name = Session.text e fn.first in
        (not (String.equal name i || String.equal name j))
        &&
        let index = Context.lookup ctx name in
        index >= 0 && is_flexible e (List.nth ctx.Context.types index)
    | _ -> false
  in
  let operand (arg : Parse.expr) =
    Term.tick e.core;
    match arg.form with
    | Parse.Paren { form = Parse.Raw_app [ fn; x; y ]; _ } -> candidate fn x y
    | _ -> false
  in
  (not (String.equal i j || String.equal i "_" || String.equal j "_"))
  && ((match args with fn :: x :: y :: _ -> candidate fn x y | _ -> false)
     || List.exists operand args)

(* In [λ x ((a , b) , c) → …], the first component of the outer pair
   can be a projection of a still unknown package. Its type determines
   which constructor the inner pattern denotes. A later argument or the
   result can supply that package before we split. *)
let projected_carrier (e : Session.state) type_ =
  match Eval.force e.core type_ with
  | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, _) -> (
      match Eval.force e.core domain with
      | Term.VDef (sigma, [ _; Term.EApp carrier; _; _ ])
        when Session.builtin e "SIGMA" = Some sigma -> (
          let carrier = Eval.force_operand e.core carrier in
          match Eval.force e.core carrier with
          | Term.VFlex (_, Term.EProj _ :: _) -> true
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Instance lookup in [f #_] or [_# x] can require the binder's type.
   In [pure (_# x)] even the function type can be unknown until a
   later argument fixes the input of the surrounding application. *)
let waits_for_section ~leading (e : Session.state) expected =
  match Eval.force e.core expected with
  | Term.VFlex _ -> leading
  | Term.VPi ({ visibility = Term.Explicit; _ }, domain, _) ->
      is_flexible e domain
  | _ -> false

(* In [use (λ x (mk y) → y) r], r can supply the second domain.
   A record with a pattern directive need not have eta, so its
   constructor alone cannot determine the scrutinee. *)
let waits_for_second_binder (e : Session.state) ctx (expr : Parse.expr) expected
    =
  match expr.form with
  | Parse.Lambda
      ( [
          {
            visibility = Explicit;
            names = [ _ ];
            type_ = None;
            pattern = None;
            _;
          };
          ({ type_ = None; _ } as second);
        ],
        _ )
    when second.visibility = Implicit
         || (second.visibility = Explicit && Option.is_some second.pattern) -> (
      match Eval.force e.core expected with
      | Term.VPi ({ visibility = Term.Explicit; _ }, first, body) ->
          let next =
            Eval.instantiate e.core body (Term.VRigid (ctx.Context.level, []))
          in
          if second.visibility = Implicit then
            (* In [cong (λ f {x} → f x) p], p can determine whether
               f accepts its argument at quantity zero. *)
            match Eval.force e.core next with
            | Term.VPi ({ visibility = Term.Implicit; erased = true; _ }, _, _)
              ->
                is_flexible e first
            | _ -> false
          else
            waits_for_section ~leading:true e next
            || (Options.cubical e.options <> `None && projected_carrier e next)
      | _ -> false)
  | _ ->
      Binders.waits_for_record_input e ctx expr expected
      || e.defer_local_types && e.shadowing
         && Heads.waits_for_local_callback e ctx expr expected

(* The name of a visible binder without a type or a pattern. *)
let plain_binder (binding : Parse.binding) =
  match binding with
  | { visibility = Explicit; names = [ name ]; type_ = None; pattern = None; _ }
    ->
      Some name
  | _ -> None

let is_interval e = function
  | Term.VDef (id, []) -> Session.builtin e "INTERVAL" = Some id
  | _ -> false

let takes_interval (e : Session.state) expected =
  match Eval.force e.core expected with
  | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, _) ->
      is_interval e (Eval.force e.core domain)
  | type_ -> Option.is_some (Session.path_type e type_)

(* An instance search in the body would need the binder's unknown type. *)
let searches_by_binder (e : Session.state) ctx name (body : Parse.expr) expected
    =
  match Eval.force e.core expected with
  | Term.VPi (({ visibility = Term.Explicit; _ } as binder), domain, codomain)
    when is_flexible e domain -> (
      numeral_application e body
      ||
      (* In a pointwise proof, this binder may supply
         instance fields. A later operand can determine its
         domain before the body needs to search for them. *)
      match body.form with
      | Parse.Raw_app _ ->
          Pointwise_domains.waits e ctx name binder domain codomain body
      | _ -> false)
  | _ -> false

(* In a family [λ p → PathP (λ i → P (p i)) x y], the type of p
   determines whether [p i] computes at the endpoints. A later path
   argument can supply it. Do not delay ordinary record families whose
   result is needed to split the following arguments. *)
let builds_path_family (e : Session.state) ctx name (body : Parse.expr) expected
    =
  match body.form with
  | Parse.Raw_app (({ form = Parse.Ident; _ } as head) :: args) -> (
      match Eval.force e.core expected with
      | Term.VPi
          ( { visibility = Term.Explicit; _ },
            domain,
            { Term.body = Term.Sort _; _ } ) -> (
          match Eval.force e.core domain with
          | Term.VFlex _ -> (
              let spelling = Session.text e head.first in
              Context.lookup ctx spelling < 0
              && (not (String.equal spelling name))
              &&
              match Session.find_entity e head with
              | Some (Session.Global { id; _ }) ->
                  Session.builtin e "PATHP" = Some id
              | _ -> false)
          | domain when e.defer_local_types && is_interval e domain ->
              List.exists (pending_interval_argument e ctx name) args
          | _ -> false)
      | type_ when Option.is_some (Session.path_type e type_) ->
          let pending = pending_interval_argument e ctx name in
          pending body || List.exists pending args
      | _ -> false)
  | _ -> false

let waits_for_lambda_domain (e : Session.state) ctx (expr : Parse.expr) expected
    =
  match expr.form with
  | Parse.Lambda
      ([ { visibility = Explicit; type_ = None; pattern = Some _; _ } ], _) ->
      projected_carrier e expected
  | Parse.Lambda ([ first; second ], { form = Parse.Raw_app args; _ }) -> (
      match (plain_binder first, plain_binder second) with
      | Some i, Some j ->
          pending_square e ctx i j args && takes_interval e expected
      | _ -> false)
  | Parse.Lambda
      ([ binding ], ({ form = Parse.Raw_app _ | Parse.Paren _; _ } as body))
    -> (
      match plain_binder binding with
      | Some token ->
          let name = Session.text e token in
          searches_by_binder e ctx name body expected
          || builds_path_family e ctx name body expected
      | None -> false)
  | _ -> false
