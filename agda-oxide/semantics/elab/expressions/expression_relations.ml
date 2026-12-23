(* For [subst (_ <_) p q] a binary relation supplies its own domain.
   Expose aliases before deciding to wait for the type of [p]. *)
let binary_relation (e : Session.state) (ctx : Context.t) ty =
  let rec inspect level ty =
    match Eval.force e.core ty with
    | Term.VPi ({ visibility = Term.Explicit; _ }, _, body)
      when level < ctx.level + 2 ->
        inspect (level + 1)
          (Eval.instantiate e.core body (Term.VRigid (level, [])))
    | Term.VSort _ -> level = ctx.level + 2
    | _ -> false
  in
  inspect ctx.level ty

(* An opened binary method already fixes both domains. Delaying
   its section lets path endpoints prune the captured receiver. With
   [hidden], ordinary implicit arguments may precede the operands. *)
let rec binary_method ?(hidden = false) core n = function
  | Term.Pi (_, _, body) when n > 0 && n <= 32 ->
      Term.tick core;
      binary_method ~hidden core (n - 1) body
  | Term.Pi ({ visibility = Term.Implicit; _ }, _, body) when hidden && n = 0 ->
      Term.tick core;
      binary_method ~hidden core 0 body
  | Term.Pi
      ( { visibility = Term.Explicit; _ },
        _,
        Term.Pi ({ visibility = Term.Explicit; _ }, _, _) ) ->
      n = 0
  | _ -> false

let explicit_operand, global_application =
  Expression_waiting.(explicit_operand, global_application)

let check_kan_application = Expression_boundaries.check_kan_application

let ( parameter_domains,
      apply_parameters,
      ordinary_hidden,
      ordinary_visible,
      inverse_section ) =
  Expression_equivalences.
    ( parameter_domains,
      apply_parameters,
      ordinary_hidden,
      ordinary_visible,
      inverse_section )

(* A composition of R x y and R y z returning R x z, with zero or
   more leading parameters for each object. *)
let composition_signature relation width type_ =
  let count = 3 * (width + 1) in
  let edge n i j t =
    let rec take k t =
      if k < 0 then match t with Term.Def h -> h = relation | _ -> false
      else
        match t with
        | Term.App (fn, Term.Var index) ->
            let pos =
              if k = (2 * width) + 1 then count - 3 + j
              else if k = 2 * width then count - 3 + i
              else if k >= width then ((j - 1) * width) + k
              else (i * width) + k
            in
            index = n - 1 - pos && take (k - 1) fn
        | _ -> false
    in
    take ((2 * width) + 1) t
  in
  let rec check n = function
    | Term.Pi (binder, _, body) when n < count && ordinary_hidden binder ->
        check (n + 1) body
    | Term.Pi (p, left, Term.Pi (q, right, result))
      when n = count && ordinary_visible p && ordinary_visible q ->
        edge count 0 1 left
        && edge (count + 1) 1 2 right
        && edge (count + 2) 0 2 result
    | _ -> false
  in
  check 0 type_

(* The outer proof already gives R x z. Keep the checked argument syntax
   before evaluation unfolds R into a dependent pair. *)
let endpoints e = function
  | Term.App
      ( Term.App
          ( Term.App (Term.App (Term.Def f, _), _),
            (Term.App (Term.App (_, _), _) as a) ),
        _ )
    when Session.builtin e "EQUIVFUN" = Some f -> (
      match Term.spine_view [] a with
      | ( Term.Def relation,
          (([ _; _ ] | [ _; _; _; _ ] | [ _; _; _; _; _; _ ]) as args) ) ->
          Some (relation, (List.length args - 2) / 2, args)
      | _ -> None)
  | _ -> None

(* Reuse the first object's level syntax only when the actual levels
   of the middle object agree. Compare under a fresh pair component so
   that no projected variable can escape. *)
let same_middle_levels e ctx env prefix levels =
  let rec check prefix = function
    | [] -> true
    | (_, level, Term.VDef (id, [])) :: rest when id = Term.level_type -> (
        match prefix with
        | Term.App (fn, argument) ->
            let actual =
              Eval.eval e.Session.core
                ({ Term.operand_raw = Term.VRigid (ctx.Context.level, []) }
                :: env)
                argument
            in
            Unify.convertible e.core (ctx.level + 1) actual level
            && check fn rest
        | _ -> false)
    | _ -> false
  in
  check prefix (List.rev levels)

let apply_objects e ctx term type_ relation width args (middle, env, prefix) =
  let params = List.map (fun t -> (t, Session.eval e ctx t)) args in
  match parameter_domains e relation params with
  | None -> None
  | Some ps -> (
      let left = Context.take width ps in
      let right = Context.take width (Context.drop width ps) in
      match Context.drop (width * 2) ps with
      | [ x; z ] when same_middle_levels e ctx env prefix left ->
          apply_parameters e ctx term type_
            (left @ left @ right @ [ x; middle; z ])
      | _ -> None)

(* The second projection has declared type R (f y) x. Require the
   very same checked x in the captured slot. The pair binder itself
   cannot witness x. Do not invert a reduced application of R. *)
let proof_middle (e : Session.state) relation width ty ((_, value, _) as middle)
    =
  let rec prefix n = function
    | Term.Def id -> n = 0 && id = relation
    | Term.App (fn, _) when n > 0 -> prefix (n - 1) fn
    | _ -> false
  in
  match Eval.observed e.core (Eval.force e.core ty) with
  | Term.VDef
      ( sigma,
        Term.EApp
          {
            Term.operand_raw =
              Term.VLam
                ( _,
                  { Term.body = Term.App (Term.App (rel, _), Term.Var i); env }
                );
          }
        :: _ )
    when Session.builtin e "SIGMA" = Some sigma
         && i > 0 && i <= 32
         && prefix (2 * width) rel -> (
      match List.nth_opt env (i - 1) with
      | Some x when Eval.force_operand e.core x == value ->
          Some (middle, env, rel)
      | _ -> None)
  | _ -> None

(* Check a projected proof once. If the middle object is unavailable,
   keep the proof and let ordinary implicit insertion handle the call. *)
let prepare_first (rules : Expression_context.checker) e ctx relation width
    first =
  let miss () = (first, None) in
  match first.Operators.arg_tree with
  | Mixfix.Leaf { form = Parse.Paren expr; _ } -> (
      match global_application e ctx expr with
      | Some
          ( atom,
            id,
            ([
               _;
               _;
               {
                 Operators.arg_tree = Mixfix.Leaf { form = Parse.Dot field; _ };
                 _;
               };
             ] as args) )
        when (match
                (Session.field_of e ctx field, Session.builtin e "SIGMA")
              with
             | Some (projection, _), Some sigma ->
                 Session.Ids.find_opt e.Session.session.fields projection
                 = Some (sigma, 1)
             | _ -> false)
             && (Session.builtin e "EQUIVFUN" = Some id
                || inverse_section e ctx (Term.global e.core id).Term.type_value
                ) -> (
          match Heads.head_of_atom e ctx atom with
          | Some (Heads.Head_term ((Term.Def found as head), ty))
            when found = id -> (
              let #(term, ty, args, witness) =
                Expression_equivalences.prepare_equivalence rules e ctx head ty
                  args
              in
              match args with
              | [ left; right; field ] ->
                  let token = atom.first in
                  let term, ty =
                    rules.apply_arguments e ctx token term ty [ left; right ]
                  in
                  let hint =
                    Option.bind witness (proof_middle e relation width ty)
                  in
                  let term, ty =
                    rules.apply_arguments e ctx token term ty [ field ]
                  in
                  check_kan_application e ctx token term;
                  let check ctx expected =
                    Heads.check_implicit e ctx token term ty expected
                  in
                  ({ first with Operators.arg_checker = Some check }, hint)
              | _ -> miss ())
          | _ -> miss ())
      | _ -> miss ())
  | _ -> miss ()

let with_composition (rules : Expression_context.checker) e ctx term arguments =
  let module Arguments = Expression_arguments in
  match arguments with
  | [
   proof;
   ({ Operators.arg_tree = Mixfix.Leaf { form = Parse.Paren expr; _ }; _ } as
    arg);
  ]
    when explicit_operand arg -> (
      match endpoints e term with
      | None -> arguments
      | Some (relation, width, params) -> (
          match global_application e ctx expr with
          | Some (atom, id, [ p; q ])
            when composition_signature relation width
                   (Term.global e.Session.core id).Term.type_ ->
              let check actual expected =
                let ordinary () =
                  Arguments.check_written_argument rules e actual arg expected
                in
                if actual != ctx then ordinary ()
                else
                  match Heads.head_of_atom e ctx atom with
                  | Some (Heads.Head_term ((Term.Def found as fn), ty))
                    when found = id ->
                      let p, middle =
                        prepare_first rules e ctx relation width p
                      in
                      let supplied =
                        Option.bind middle
                          (apply_objects e ctx fn ty relation width params)
                      in
                      let fn, ty = Option.value supplied ~default:(fn, ty) in
                      let result =
                        Heads.check_application ~check:rules.check_argument
                          ~apply:rules.apply_arguments e ctx atom.first fn ty
                          [ p; q ] expected
                      in
                      check_kan_application e ctx atom.first result;
                      result
                  | _ -> ordinary ()
              in
              [ proof; { arg with Operators.arg_checker = Some check } ]
          | _ -> arguments))
  | _ -> arguments

(* A local relation can have a type computed by an earlier clause of
   the function being checked. Propose a nondependent telescope only for
   a short spine of explicit local variables and a known sort. Recheck the
   arguments normally. The full telescope must convert at group closure.
   Nesting is one while compiling the outermost definition's clauses. *)
let pending_relation e (ctx : Session.ctx) token type_ arguments expected =
  let core = e.Session.core in
  match (Eval.force core type_, e.pending) with
  | (Term.VBlocked (id, _, blocker) as blocked), [ (owner, _) ]
    when id = owner
         && blocker = Term.undefined id
         && e.nesting = 1
         && core.operand_capture = None
         && Options.cubical e.options = `None
         && (not (Eval.rewriting_active core || Options.erasure e.options))
         && List.compare_length_with arguments 8 <= 0 -> (
      let rec telescope level = function
        | [] -> Some (Eval.quote core level expected)
        | {
            Operators.arg_visibility = Term.Explicit;
            arg_name = None;
            arg_binders = [];
            arg_checker = None;
            arg_tree = Mixfix.Leaf { form = Parse.Ident; first; last };
          }
          :: rest
          when first = last ->
            let index = Context.lookup ctx (Session.text e first) in
            if index < 0 then None
            else
              Option.map
                (fun body ->
                  let domain = List.nth ctx.types index in
                  Term.Pi (Term.explicit "_", Eval.quote core level domain, body))
                (telescope (level + 1) rest)
        | _ -> None
      in
      match telescope ctx.level arguments with
      | Some pi ->
          let demand = Session.eval e ctx pi in
          Session.unify e ctx token blocked demand;
          demand
      | None -> type_)
  | _ -> type_

(* A postponed equation can already expose the hidden telescope of
   a family applied to a pair. Check the whole local proof against
   that telescope before inserting lambdas around its use. *)
let hidden_pair_operand e ctx (atom : Parse.expr) expected =
  let core = e.Session.core in
  let rec pending id left = function
    | [] -> false
    | _ when left = 0 -> false
    | (q : Term.postponed) :: rest ->
        Term.tick core;
        let exposes a b =
          match a with
          | Term.VFlex (m, _) when m = id -> (
              match Eval.force core b with
              | Term.VPi ({ visibility = Term.Implicit; _ }, _, _) -> true
              | _ -> false)
          | _ -> false
        in
        exposes q.left q.right || exposes q.right q.left
        || pending id (left - 1) rest
  in
  if
    core.postponed = [] || atom.first <> atom.last
    || Context.lookup ctx (Session.text e atom.first) < 0
  then None
  else
    match Heads.head_of_atom e ctx atom with
    | Some (Heads.Head_term ((Term.Var _ as term), ty)) -> (
        match Eval.force core ty with
        | Term.VFlex (id, Term.EApp arg :: _)
          when (match Eval.force core (Eval.force_operand core arg) with
               | Term.VCon (_, [ _; _ ]) -> true
               | _ -> false)
               && pending id 64 core.postponed
               && Unify.try_equate core ctx.level ty expected ->
            Some term
        | _ -> None)
    | _ -> None
