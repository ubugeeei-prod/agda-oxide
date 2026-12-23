(* Operands of a map that are equivalences. A checked operand supplies the
   carriers of the map. *)

let explicit_operand = Expression_waiting.explicit_operand
let check_kan_application = Expression_boundaries.check_kan_application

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

let is_runtime_input (binder : Term.binder) =
  binder.visibility = Term.Explicit && not (binder.irrelevant || binder.erased)

(* A checked application whose result is an equivalence. *)
type equivalence = {
  origin : int;
  head : Term.term;
  head_type : Term.value;
  written : Operators.argument list;
  captured : Term.term list option;
      (** For a local head, the environment of its type as terms. *)
}

(* The head and operands of [tree] when its type is an equivalence for any
   operands. *)
let equivalence_application (e : Session.state) (ctx : Context.t) tree =
  match tree with
  | Mixfix.Apply
      ( Mixfix.Leaf ({ Parse.form = Ident; first; last } as atom),
        (([ _ ] | [ _; _ ]) as args) )
    when first = last && Option.is_none (Heads.macro_entity e ctx atom) -> (
      let written = List.map (Operators.argument_of e) args in
      if not (List.for_all explicit_operand written) then None
      else
        let index = Context.lookup ctx (Session.text e first) in
        match written with
        | [ _; _ ] when index = -1 -> (
            match Session.find_entity e atom with
            | Some (Session.Global { id; prefix = 0; _ })
              when equivalence_result e (Term.global e.core id).type_value -> (
                match Heads.head_of_atom e ctx atom with
                | Some (Heads.Head_term ((Term.Def found as head), head_type))
                  when found = id ->
                    Some
                      {
                        origin = first;
                        head;
                        head_type;
                        written;
                        captured = None;
                      }
                | _ -> None)
            | _ -> None)
        | [ _ ] when index >= 0 -> (
            match List.nth ctx.types index with
            | Term.VPi (binder, _, { Term.body; env }) as head_type
              when is_runtime_input binder
                   && List.compare_length_with env 32 <= 0
                   && carrier_template e (List.length env + 1) body ->
                Option.map
                  (fun variables ->
                    Heads.relevant_use e ctx first index;
                    {
                      origin = first;
                      head = Term.Var index;
                      head_type;
                      written;
                      captured = Some variables;
                    })
                  (rigid_substitution e.core ctx env)
            | _ -> None)
        | _ -> None)
  | _ -> None

(* For [equivFun (f x y)] and [equivFun (g x)] the already checked
   equivalence supplies its carriers without constructing type holes.
   Keep the operand check against the instantiated domain, including
   on a failed telescope comparison. No candidate enters the solver. *)
let prepare_equivalence (rules : Expression_context.checker) e ctx term type_
    arguments =
  let ordinary () = #(term, type_, arguments, None) in
  let prepare id operand rest { origin; head; head_type; written; captured } =
    let prefix, last =
      match written with
      | [ x; y ] -> ([ x ], y)
      | [ x ] -> ([], x)
      | _ -> raise (Term.Internal "operands of an equivalence")
    in
    let fn, fn_type =
      rules.apply_arguments e ctx origin head head_type prefix
    in
    match Eval.force e.core fn_type with
    | Term.VPi
        ( binder,
          domain,
          ({
             Term.body =
               Term.App
                 (Term.App (Term.App (Term.App (Term.Def eq, l), r), a), b);
             _;
           } as closure) )
      when is_runtime_input binder && Session.builtin e "EQUIV" = Some eq ->
        let arg = rules.check_argument e ctx last domain in
        let app = Term.App (fn, arg) in
        let value = Session.eval e ctx arg in
        let actual = Eval.instantiate e.core closure value in
        check_kan_application e ctx origin app;
        let raw =
          match captured with
          | Some variables -> arg :: variables
          | None -> List.rev (snd (Term.spine_view [] app))
        in
        let term, type_, witness =
          match
            supply_carriers e ctx term type_ raw
              ({ Term.operand_raw = value } :: closure.env)
              eq
              (Session.builtin e "EQUIVFUN" <> Some id)
              [ l; r; a; b ]
          with
          | Some (applied, type_) -> (applied, type_, Some (arg, value, domain))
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
      match equivalence_application e ctx (Operators.tree_of e ctx expr) with
      | Some equivalence -> prepare id operand rest equivalence
      | None -> ordinary ())
  | _ -> ordinary ()
