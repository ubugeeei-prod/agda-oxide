let explicit_operand, global_application =
  Expression_waiting.(explicit_operand, global_application)

let check_kan_application = Expression_systems.check_kan_application

(* The template belongs to a checked telescope. Limit substitution to a
   small expression whose free variables all have entries. In particular
   do not copy a metaprogram or an unresolved signature into the client. *)
let carrier_template e arity body =
  let rec count depth left = function
    | _ when left <= 0 -> 0
    | Core.Var i when i >= 0 && i < depth -> left - 1
    | Core.Def _ -> left - 1
    | Core.Meta i when Option.is_some e.Session.core.metas.(i).Core.solution ->
        left - 1
    | Core.App (f, x) -> count depth (count depth (left - 1) f) x
    | Core.Lam
        ( {
            Core.tactic = None;
            Core.transport_levels = Core.Unknown_levels | Core.Closed_levels _;
            _;
          },
          b ) ->
        count (depth + 1) (left - 1) b
    | Core.Lam
        ( {
            Core.tactic = None;
            Core.transport_levels = Core.Open_levels (d, c);
            _;
          },
          b ) ->
        let left = count depth (left - 1) d in
        let left = count depth left c in
        count (depth + 1) left b
    | Core.Sort (Core.Universe l) -> count depth (left - 1) l
    | _ -> 0
  in
  match body with
  | Core.App (Core.App (Core.App (Core.App (Core.Def eq, _), _), _), _) ->
      Session.builtin e "EQUIV" = Some eq && count arity 129 body > 0
  | _ -> false

(* Two visible operands after any leading ordinary hidden parameters.
   Start from the actual closure so its syntax and environment agree. *)
let equivalence_result e type_ =
  let rec result arity count (binder : Core.binder) body =
    if
      arity > 16 || binder.Core.irrelevant || binder.erased
      || binder.tactic <> None
    then false
    else
      match (binder.visibility, count, body) with
      | Core.Explicit, 1, body -> carrier_template e arity body
      | Core.Explicit, 0, Core.Pi (b, _, body) -> result (arity + 1) 1 b body
      | Core.Implicit, 0, Core.Pi (b, _, body) -> result (arity + 1) 0 b body
      | _ -> false
  in
  match type_ with
  | Core.VPi (b, _, { Core.env = []; Core.body }) -> result 1 0 b body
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
    | { Core.operand_raw = Core.VRigid (slot, []) } :: rest as pending
      when slot >= 0 && slot <= level -> (
        match (values, binders, bound) with
        | _ :: vs, _ :: bs, _ :: flags when slot < level ->
            collect (level - 1) vs bs flags acc pending
        | ( { Core.operand_raw = Core.VRigid (i, []) } :: vs,
            (binder : Core.binder) :: bs,
            true :: flags )
          when i = slot && not (binder.Core.irrelevant || binder.erased) ->
            collect (level - 1) vs bs flags
              (Core.var (ctx.Context.level - 1 - slot) :: acc)
              rest
        | _ -> None)
    | _ -> None
  in
  collect (ctx.level - 1)
    (Core.observed_fields core ctx.env)
    ctx.binders ctx.bound []
    (Core.observed_fields core env)

(* Read the domains before substituting the next checked parameter. *)
let parameter_domains e family arguments =
  let rec collect ty acc = function
    | [] -> Some (List.rev acc)
    | (syntax, value) :: rest -> (
        match Core.force e.Session.core ty with
        | Core.VPi
            ({ Core.irrelevant = false; Core.erased = false; _ }, known, next)
          ->
            collect
              (Core.instantiate e.core next value)
              ((syntax, value, known) :: acc)
              rest
        | _ -> None)
  in
  collect (Core.global e.core family).Core.type_value [] arguments

let rec apply_parameters e ctx term ty = function
  | [] -> Some (term, ty)
  | (syntax, value, known) :: rest -> (
      match Core.force e.Session.core ty with
      | Core.VPi
          ( {
              Core.visibility = Core.Implicit;
              Core.irrelevant = false;
              Core.erased = false;
              Core.tactic = None;
              _;
            },
            wanted,
            next )
        when Core.convertible e.core ctx.Context.level known wanted ->
          apply_parameters e ctx
            (Core.App (term, syntax))
            (Core.instantiate e.core next value)
            rest
      | _ -> None)

let ordinary_hidden (b : Core.binder) =
  b.Core.visibility = Core.Implicit
  && (not (b.irrelevant || b.erased))
  && b.tactic = None

let ordinary_visible (b : Core.binder) =
  b.Core.visibility = Core.Explicit
  && (not (b.irrelevant || b.erased))
  && b.tactic = None

(* Sections can abstract the two carriers in level, type, level, type
   order. Test the equivalence domain with four fresh variables. *)
let inverse_section e ctx ty =
  match ty with
  | Core.VPi
      ( f,
        _,
        {
          Core.env = [];
          Core.body =
            Core.Pi
              ( a,
                Core.Sort (Core.Universe (Core.Var 0)),
                Core.Pi
                  ( g,
                    _,
                    Core.Pi
                      ( b,
                        Core.Sort (Core.Universe (Core.Var 0)),
                        Core.Pi (w, _, Core.Pi (y, Core.Var 1, Core.Var 4)) ) )
              );
        } )
    when ordinary_hidden f && ordinary_hidden a && ordinary_hidden g
         && ordinary_hidden b && ordinary_visible w && ordinary_visible y -> (
      match Session.builtin e "EQUIV" with
      | None -> false
      | Some eq ->
          let v i = Core.VRigid (ctx.Context.level + i, []) in
          let rec open_at t i =
            match Core.force e.Session.core t with
            | Core.VPi (_, domain, next) ->
                if i = 4 then
                  let expected =
                    Core.eval e.core
                      [
                        { Core.operand_raw = v 3 };
                        { Core.operand_raw = v 2 };
                        { Core.operand_raw = v 1 };
                        { Core.operand_raw = v 0 };
                      ]
                      (Core.App
                         ( Core.App
                             ( Core.App
                                 (Core.App (Core.Def eq, Core.Var 3), Core.Var 1),
                               Core.Var 2 ),
                           Core.Var 0 ))
                  in
                  Core.convertible e.core (ctx.level + 4) domain expected
                else open_at (Core.instantiate e.core next (v i)) (i + 1)
            | _ -> false
          in
          open_at ty 0)
  | _ -> false

let supply_carriers e ctx term type_ raw env eq inverse params =
  let known p =
    ( Quotation.substitute ~lambda_annotations:true e.Session.core raw p,
      Core.eval e.core env p )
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
      if k < 0 then match t with Core.Def h -> h = relation | _ -> false
      else
        match t with
        | Core.App (fn, Core.Var index) ->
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
    | Core.Pi (binder, _, body) when n < count && ordinary_hidden binder ->
        check (n + 1) body
    | Core.Pi (p, left, Core.Pi (q, right, result))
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
  | Core.App
      ( Core.App
          ( Core.App (Core.App (Core.Def f, _), _),
            (Core.App (Core.App (_, _), _) as a) ),
        _ )
    when Session.builtin e "EQUIVFUN" = Some f -> (
      match Core.spine_view [] a with
      | ( Core.Def relation,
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
    | (_, level, Core.VDef (id, [])) :: rest when id = Core.level_type -> (
        match prefix with
        | Core.App (fn, argument) ->
            let actual =
              Core.eval e.Session.core
                ({ Core.operand_raw = Core.VRigid (ctx.Context.level, []) }
                :: env)
                argument
            in
            Core.convertible e.core (ctx.level + 1) actual level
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
let proof_middle e relation width ty ((_, value, _) as middle) =
  let rec prefix n = function
    | Core.Def id -> n = 0 && id = relation
    | Core.App (fn, _) when n > 0 -> prefix (n - 1) fn
    | _ -> false
  in
  match Core.observed e.Session.core (Core.force e.Session.core ty) with
  | Core.VDef
      ( sigma,
        Core.EApp
          {
            Core.operand_raw =
              Core.VLam
                ( _,
                  {
                    Core.body = Core.App (Core.App (rel, _), Core.Var i);
                    Core.env;
                  } );
          }
        :: _ )
    when Session.builtin e "SIGMA" = Some sigma
         && i > 0 && i <= 32
         && prefix (2 * width) rel -> (
      match List.nth_opt env (i - 1) with
      | Some x when Core.force_operand e.Session.core x == value ->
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
  | ( Core.Def id,
      ({
         Operators.arg_visibility = Core.Explicit;
         Operators.arg_name = None;
         Operators.arg_checker = None;
         Operators.arg_binders = [];
         Operators.arg_tree = Mixfix.Leaf { form = Parse.Paren expr; _ };
       } as operand)
      :: rest )
    when Options.cubical e.Session.options <> `None
         && (not
               (Options.erasure e.options || Sizes.active e
               || Core.rewriting_active e.core))
         && e.core.operand_capture = None
         && e.generalizing = None
         && (Session.builtin e "EQUIVFUN" = Some id
            || inverse_section e ctx type_) -> (
      let tree = Operators.tree_of e ctx expr in
      let prepare origin head ty prefix last captured =
        let fn, ty = rules.apply_arguments e ctx origin head ty prefix in
        match Core.force e.core ty with
        | Core.VPi
            ( {
                Core.visibility = Core.Explicit;
                Core.irrelevant = false;
                Core.erased = false;
                _;
              },
              domain,
              ({
                 Core.body =
                   Core.App
                     (Core.App (Core.App (Core.App (Core.Def eq, l), r), a), b);
                 _;
               } as closure) )
          when Session.builtin e "EQUIV" = Some eq ->
            let arg = rules.check_argument e ctx last domain in
            let app = Core.App (fn, arg) in
            let value = Session.eval e ctx arg in
            let actual = Core.instantiate e.core closure value in
            check_kan_application e ctx origin app;
            let raw =
              match captured with
              | Some vars -> arg :: vars
              | None -> List.rev (snd (Core.spine_view [] app))
            in
            let term, type_, witness =
              match
                supply_carriers e ctx term type_ raw
                  ({ Core.operand_raw = value } :: closure.Core.env)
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
                         (Core.global e.core id).Core.type_value -> (
                    match Heads.head_of_atom e ctx atom with
                    | Some (Heads.Head_term ((Core.Def found as head), ty))
                      when found = id ->
                        prepare first head ty [ x ] y None
                    | _ -> ordinary ())
                | _ -> ordinary ())
            | i, [ x ] when i >= 0 -> (
                match List.nth ctx.Context.types i with
                | Core.VPi
                    ( {
                        Core.visibility = Core.Explicit;
                        Core.irrelevant = false;
                        Core.erased = false;
                        _;
                      },
                      _,
                      { Core.body; Core.env } ) as ty
                  when List.compare_length_with env 32 <= 0
                       && carrier_template e (List.length env + 1) body -> (
                    match rigid_substitution e.core ctx env with
                    | Some vars ->
                        Heads.relevant_use e ctx first i;
                        prepare first (Core.Var i) ty [] x (Some vars)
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
                || inverse_section e ctx (Core.global e.core id).Core.type_value
                ) -> (
          match Heads.head_of_atom e ctx atom with
          | Some (Heads.Head_term ((Core.Def found as head), ty))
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
                   (Core.global e.Session.core id).Core.type_ ->
              let check actual expected =
                let ordinary () =
                  Expression_arguments.check_written_argument rules e actual arg
                    expected
                in
                if actual != ctx then ordinary ()
                else
                  match Heads.head_of_atom e ctx atom with
                  | Some (Heads.Head_term ((Core.Def found as fn), ty))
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
let pending_relation e ctx token type_ arguments expected =
  let core = e.Session.core in
  match (Core.force core type_, e.pending) with
  | (Core.VBlocked (id, _, blocker) as blocked), [ (owner, _) ]
    when id = owner
         && blocker = Core.undefined id
         && e.nesting = 1
         && core.operand_capture = None
         && Options.cubical e.options = `None
         && (not (Core.rewriting_active core || Options.erasure e.options))
         && List.compare_length_with arguments 8 <= 0 -> (
      let rec telescope level = function
        | [] -> Some (Core.quote core level expected)
        | {
            Operators.arg_visibility = Core.Explicit;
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
                  let domain = List.nth ctx.Context.types index in
                  Core.Pi (Core.explicit "_", Core.quote core level domain, body))
                (telescope (level + 1) rest)
        | _ -> None
      in
      match telescope ctx.Context.level arguments with
      | Some pi ->
          let demand = Session.eval e ctx pi in
          Session.unify e ctx token blocked demand;
          demand
      | None -> type_)
  | _ -> type_
