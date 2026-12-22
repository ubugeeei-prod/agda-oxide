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

let check_kan_application = Expression_systems.check_kan_application

(* The template belongs to a checked telescope. Limit substitution to a
   small expression whose free variables all have entries. In particular
   do not copy a metaprogram or an unresolved signature into the client. *)
let carrier_template e arity body =
  let rec count depth left = function
    | _ when left <= 0 -> 0
    | Term.Var i when i >= 0 && i < depth -> left - 1
    | Term.Def _ -> left - 1
    | Term.Meta i when Option.is_some e.Session.core.metas.(i).Term.solution ->
        left - 1
    | Term.App (f, x) -> count depth (count depth (left - 1) f) x
    | Term.Lam
        ( {
            Term.tactic = None;
            transport_levels = Term.Unknown_levels | Term.Closed_levels _;
            _;
          },
          b ) ->
        count (depth + 1) (left - 1) b
    | Term.Lam
        ( { Term.tactic = None; transport_levels = Term.Open_levels (d, c); _ },
          b ) ->
        let left = count depth (left - 1) d in
        let left = count depth left c in
        count (depth + 1) left b
    | Term.Sort (Term.Universe l) -> count depth (left - 1) l
    | _ -> 0
  in
  match body with
  | Term.App (Term.App (Term.App (Term.App (Term.Def eq, _), _), _), _) ->
      Session.builtin e "EQUIV" = Some eq && count arity 129 body > 0
  | _ -> false

(* Two visible operands after any leading ordinary hidden parameters.
   Start from the actual closure so its syntax and environment agree. *)
let equivalence_result e type_ =
  let rec result arity count (binder : Term.binder) body =
    if
      arity > 16 || binder.Term.irrelevant || binder.erased
      || binder.tactic <> None
    then false
    else
      match (binder.visibility, count, body) with
      | Term.Explicit, 1, body -> carrier_template e arity body
      | Term.Explicit, 0, Term.Pi (b, _, body) -> result (arity + 1) 1 b body
      | Term.Implicit, 0, Term.Pi (b, _, body) -> result (arity + 1) 0 b body
      | _ -> false
  in
  match type_ with
  | Term.VPi (b, _, { Term.env = []; body }) -> result 1 0 b body
  | _ -> false

(* The closure of a local function type can come from a shorter
   telescope. Reuse a slot only if it is still the very same rigid
   variable. Refined, let-bound and inaccessible variables need the
   ordinary check. *)
let rigid_substitution core ctx env =
  (* The captured slots of an unrefined telescope are in descending level
     order. Traverse all three context lists in lockstep, skipping newer
     binders once. A reordered environment takes the ordinary path. *)
  let rec collect level values binders bound acc = function
    | [] -> Some (List.rev acc)
    | { Term.operand_raw = Term.VRigid (slot, []) } :: rest as pending
      when slot >= 0 && slot <= level -> (
        match (values, binders, bound) with
        | _ :: vs, _ :: bs, _ :: flags when slot < level ->
            collect (level - 1) vs bs flags acc pending
        | ( { Term.operand_raw = Term.VRigid (i, []) } :: vs,
            (binder : Term.binder) :: bs,
            true :: flags )
          when i = slot && not (binder.Term.irrelevant || binder.erased) ->
            collect (level - 1) vs bs flags
              (Term.var (ctx.Context.level - 1 - slot) :: acc)
              rest
        | _ -> None)
    | _ -> None
  in
  collect (ctx.level - 1)
    (Eval.observed_fields core ctx.env)
    ctx.binders ctx.bound []
    (Eval.observed_fields core env)

(* Read the domains before substituting the next checked parameter. *)
let parameter_domains e family arguments =
  let rec collect ty acc = function
    | [] -> Some (List.rev acc)
    | (syntax, value) :: rest -> (
        match Eval.force e.Session.core ty with
        | Term.VPi ({ Term.irrelevant = false; erased = false; _ }, known, next)
          ->
            collect
              (Eval.instantiate e.core next value)
              ((syntax, value, known) :: acc)
              rest
        | _ -> None)
  in
  collect (Term.global e.core family).Term.type_value [] arguments

let rec apply_parameters e ctx term ty = function
  | [] -> Some (term, ty)
  | (syntax, value, known) :: rest -> (
      match Eval.force e.Session.core ty with
      | Term.VPi
          ( {
              Term.visibility = Term.Implicit;
              irrelevant = false;
              erased = false;
              tactic = None;
              _;
            },
            wanted,
            next )
        when Unify.convertible e.core ctx.Context.level known wanted ->
          apply_parameters e ctx
            (Term.App (term, syntax))
            (Eval.instantiate e.core next value)
            rest
      | _ -> None)

let ordinary_hidden (b : Term.binder) =
  b.Term.visibility = Term.Implicit
  && (not (b.irrelevant || b.erased))
  && b.tactic = None

let ordinary_visible (b : Term.binder) =
  b.Term.visibility = Term.Explicit
  && (not (b.irrelevant || b.erased))
  && b.tactic = None

(* Sections can abstract the two carriers in level, type, level, type
   order. Test the equivalence domain with four fresh variables. *)
let inverse_section e ctx ty =
  match ty with
  | Term.VPi
      ( f,
        _,
        {
          Term.env = [];
          body =
            Term.Pi
              ( a,
                Term.Sort (Term.Universe (Term.Var 0)),
                Term.Pi
                  ( g,
                    _,
                    Term.Pi
                      ( b,
                        Term.Sort (Term.Universe (Term.Var 0)),
                        Term.Pi (w, _, Term.Pi (y, Term.Var 1, Term.Var 4)) ) )
              );
        } )
    when ordinary_hidden f && ordinary_hidden a && ordinary_hidden g
         && ordinary_hidden b && ordinary_visible w && ordinary_visible y -> (
      match Session.builtin e "EQUIV" with
      | None -> false
      | Some eq ->
          let v i = Term.VRigid (ctx.Context.level + i, []) in
          let rec open_at t i =
            match Eval.force e.Session.core t with
            | Term.VPi (_, domain, next) ->
                if i = 4 then
                  let expected =
                    Eval.eval e.core
                      [
                        { Term.operand_raw = v 3 };
                        { Term.operand_raw = v 2 };
                        { Term.operand_raw = v 1 };
                        { Term.operand_raw = v 0 };
                      ]
                      (Term.App
                         ( Term.App
                             ( Term.App
                                 (Term.App (Term.Def eq, Term.Var 3), Term.Var 1),
                               Term.Var 2 ),
                           Term.Var 0 ))
                  in
                  Unify.convertible e.core (ctx.level + 4) domain expected
                else open_at (Eval.instantiate e.core next (v i)) (i + 1)
            | _ -> false
          in
          open_at ty 0)
  | _ -> false

let supply_carriers e ctx term type_ raw env eq inverse params =
  let known p =
    ( Quotation.substitute ~lambda_annotations:true e.Session.core raw p,
      Eval.eval e.core env p )
  in
  match parameter_domains e eq (List.map known params) with
  | Some [ l; r; a; b ] ->
      apply_parameters e ctx term type_
        (if inverse then [ l; a; r; b ] else [ l; r; a; b ])
  | _ -> None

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

(* For [equivFun (f x y)] and [equivFun (g x)] the already checked
   equivalence supplies its carriers without constructing type holes.
   Keep the operand check against the instantiated domain, including
   on a failed telescope comparison. No candidate enters the solver. *)
let prepare_equivalence (rules : Expression_context.checker) e ctx term type_
    arguments =
  let ordinary () = #(term, type_, arguments, None) in
  match (term, arguments) with
  | ( Term.Def id,
      ({
         Operators.arg_visibility = Term.Explicit;
         arg_name = None;
         arg_checker = None;
         arg_binders = [];
         arg_tree = Mixfix.Leaf { form = Parse.Paren expr; _ };
       } as operand)
      :: rest )
    when Options.cubical e.Session.options <> `None
         && (not
               (Options.erasure e.options || Sizes.active e
               || Eval.rewriting_active e.core))
         && e.core.operand_capture = None
         && e.generalizing = None
         && (Session.builtin e "EQUIVFUN" = Some id
            || inverse_section e ctx type_) -> (
      let tree = Operators.tree_of e ctx expr in
      let prepare origin head ty prefix last captured =
        let fn, ty = rules.apply_arguments e ctx origin head ty prefix in
        match Eval.force e.core ty with
        | Term.VPi
            ( {
                Term.visibility = Term.Explicit;
                irrelevant = false;
                erased = false;
                _;
              },
              domain,
              ({
                 Term.body =
                   Term.App
                     (Term.App (Term.App (Term.App (Term.Def eq, l), r), a), b);
                 _;
               } as closure) )
          when Session.builtin e "EQUIV" = Some eq ->
            let arg = rules.check_argument e ctx last domain in
            let app = Term.App (fn, arg) in
            let value = Session.eval e ctx arg in
            let actual = Eval.instantiate e.core closure value in
            check_kan_application e ctx origin app;
            let raw =
              match captured with
              | Some vars -> arg :: vars
              | None -> List.rev (snd (Term.spine_view [] app))
            in
            let term, type_, witness =
              match
                supply_carriers e ctx term type_ raw
                  ({ Term.operand_raw = value } :: closure.Term.env)
                  eq
                  (Session.builtin e "EQUIVFUN" <> Some id)
                  [ l; r; a; b ]
              with
              | Some (applied, ty) -> (applied, ty, Some (arg, value, domain))
              | None -> (term, type_, None)
            in
            let check ctx expected =
              Heads.check_implicit e ctx origin app actual expected
            in
            #( term,
               type_,
               { operand with Operators.arg_checker = Some check } :: rest,
               witness )
        | _ -> ordinary ()
      in
      match tree with
      | Mixfix.Apply
          ( Mixfix.Leaf ({ form = Parse.Ident; first; last } as atom),
            (([ _ ] | [ _; _ ]) as args) )
        when first = last && Option.is_none (Heads.macro_entity e ctx atom) -> (
          let written = List.map (Operators.argument_of e) args in
          if not (List.for_all explicit_operand written) then ordinary ()
          else
            let index = Context.lookup ctx (Session.text e first) in
            match (index, written) with
            | -1, [ x; y ] -> (
                match Session.find_entity e atom with
                | Some (Session.Global { id; prefix = 0; _ })
                  when equivalence_result e
                         (Term.global e.core id).Term.type_value -> (
                    match Heads.head_of_atom e ctx atom with
                    | Some (Heads.Head_term ((Term.Def found as head), ty))
                      when found = id ->
                        prepare first head ty [ x ] y None
                    | _ -> ordinary ())
                | _ -> ordinary ())
            | i, [ x ] when i >= 0 -> (
                match List.nth ctx.Context.types i with
                | Term.VPi
                    ( {
                        Term.visibility = Term.Explicit;
                        irrelevant = false;
                        erased = false;
                        _;
                      },
                      _,
                      { Term.body; env } ) as ty
                  when List.compare_length_with env 32 <= 0
                       && carrier_template e (List.length env + 1) body -> (
                    match rigid_substitution e.core ctx env with
                    | Some vars ->
                        Heads.relevant_use e ctx first i;
                        prepare first (Term.Var i) ty [] x (Some vars)
                    | None -> ordinary ())
                | _ -> ordinary ())
            | _ -> ordinary ())
      | _ -> ordinary ())
  | _ -> ordinary ()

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
                prepare_equivalence rules e ctx head ty args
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
