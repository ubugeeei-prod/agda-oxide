(* Agda's context holds variables only. agx also gives a slot to a value
   that a clause defines, such as an argument that a constructor pattern
   takes apart; such a slot evaluates to its value. A slot is a variable
   when it evaluates to itself. *)
let variable_slot core level env index =
  match Eval.force_operand core (List.nth env index) with
  | Term.VRigid (slot, []) -> slot = level - 1 - index
  | _ -> false

(* A projected field can itself be a function whose binder visibility
   depends on the record parameters. Recover its type from the neutral
   receiver before the reflector replaces those parameters by unknown. *)
let projected_type e level env types projection =
  let core = e.Session.core in
  match Eval.force core (Eval.eval core env projection) with
  | Term.VRigid (slot, spine) when slot < level -> (
      match List.nth types (level - 1 - slot) with
      | None -> None
      | Some type_ ->
          Session.spine_type e type_ (Term.VRigid (slot, [])) (List.rev spine))
  | (Term.VDef (id, spine) | Term.VBlocked (id, spine, _))
    when id <> Term.erased ->
      Session.spine_type e (Term.global core id).Term.type_value
        (Eval.eval core [] (Term.Def id))
        (List.rev spine)
  | _ -> None

(* The de Bruijn index among variables only, as Agda counts it, of the
   variable at index [index]. *)
let agda_index core level env index =
  let rec count found position = function
    | _ when position = index -> found
    | value :: rest ->
        let value = Eval.force_operand core value in
        let found =
          match value with
          | Term.VRigid (slot, []) when slot = level - 1 - position -> found + 1
          | _ -> found
        in
        count found (position + 1) rest
    | [] -> raise (Term.Internal "a variable outside its context")
  in
  count 0 0 env

(* A split may refine an early variable with a later one. Visit the
   dependencies of each surviving binder before numbering that binder.
   Use the same permutation for goals, context entries and solutions. *)
let context_order e (ctx : Session.ctx) =
  let n = ctx.level and core = e.Session.core in
  if n > 256 || List.for_all Fun.id ctx.bound then None
  else
    let ranks = Array.make n (-1) in
    let live =
      Array.init n (fun slot -> variable_slot core n ctx.env (n - 1 - slot))
    in
    let changed = ref false and count = ref 0 in
    let pending = Array.make n 0 and users = Array.make n [] in
    Array.iteri
      (fun slot present ->
        Term.tick core;
        if present then (
          incr count;
          let domain = Lazy.force (List.nth ctx.telescope (n - 1 - slot)) in
          let value = Session.eval e (Context.truncate ctx slot) domain in
          let seen = Array.make n false in
          Context.iter_free_levels n
            (fun i ->
              Term.tick core;
              if not seen.(i) then (
                seen.(i) <- true;
                if i > slot then changed := true;
                pending.(slot) <- pending.(slot) + 1;
                users.(i) <- slot :: users.(i)))
            (Eval.quote core n value)))
      live;
    if not !changed then None
    else
      (* Prefer the earliest ready binder, including independent variables
       between the refined hypothesis and its new dependency. *)
      let exception Unavailable in
      let rec ready i =
        Term.tick core;
        if i = n then raise Unavailable
        else if live.(i) && ranks.(i) < 0 && pending.(i) = 0 then i
        else ready (i + 1)
      in
      try
        let slots =
          Array.init !count (fun rank ->
              let slot = ready 0 in
              ranks.(slot) <- rank;
              List.iter (fun i -> pending.(i) <- pending.(i) - 1) users.(slot);
              slot)
        in
        Some Quotation_kit.{ slots; ranks; prefix = !count }
      with Unavailable -> None

let reflected_index e (kit : Quotation_kit.kit) level env index =
  let slot = level - 1 - index in
  match kit.order with
  | Some order when slot < Array.length order.ranks ->
      let rank = order.ranks.(slot) in
      if level < Array.length order.ranks || rank < 0 || rank >= order.prefix
      then
        Session.unsupported e kit.token
          "a variable outside the reflected telescope";
      level - Array.length order.ranks + order.prefix - rank - 1
  | _ -> agda_index e.Session.core level env index

(* The index of the variable that Agda numbers [index], if there is one. *)
let agx_index core level env index =
  let rec find remaining position = function
    | [] -> None
    | value :: rest -> (
        let value = Eval.force_operand core value in
        match value with
        | Term.VRigid (slot, []) when slot = level - 1 - position ->
            if remaining = 0 then Some position
            else find (remaining - 1) (position + 1) rest
        | _ -> find remaining (position + 1) rest)
  in
  find index 0 env

let rec mentions_number = function
  | Term.Lit (Term.Nat _ | Term.Wide_nat _) -> true
  | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> false
  | Term.Lam (_, body) -> mentions_number body
  | Term.Pi (_, domain, body) | Term.App (domain, body) ->
      mentions_number domain || mentions_number body
  | Term.Proj (record, _, _) -> mentions_number record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      mentions_number level
  | Term.Sort _ -> false

(* Readback moves values from the environment into lambda bodies. Check
   the syntax itself before evaluating it in a fresh environment. *)
let rec contains_stand_in core term =
  Term.tick core;
  let visit = contains_stand_in core in
  match term with
  | Term.Def id -> id = Term.erased
  | Term.Lam (binder, body) -> Term.binder_uses visit binder || visit body
  | Term.Pi (binder, domain, body) ->
      Term.binder_uses visit binder || visit domain || visit body
  | Term.App (fn, arg) -> visit fn || visit arg
  | Term.Proj (record, _, _) -> visit record
  | Term.Sort (Term.Universe t | Term.Proposition t | Term.Strict t) -> visit t
  | Term.Sort _ | Term.Var _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> false

let map_level f = function
  | Term.Universe level -> Term.Universe (f level)
  | Term.Proposition level -> Term.Proposition (f level)
  | Term.Strict level -> Term.Strict (f level)
  | sort -> sort

(* Visit free variables underneath their local binders. Both substitution
   of a lifted let and replay of a TC operand must preserve its syntax. *)
let map_variables ?(lambda_annotations = false) ?(expand = fun _ _ -> None)
    ?module_prefix core replace term =
  let rec go bound term =
    Term.tick core;
    let depth = Term.depth core in
    Term.enter core;
    let same = go bound in
    let under = go (bound + 1) in
    let term =
      match term with
      | Term.Var index when index >= bound -> replace bound (index - bound)
      | Term.Lam (binder, body) ->
          (* A carrier copied from a signature retains its open levels.
            Reflected lambda syntax does not expose this metadata. *)
          let binder =
            if lambda_annotations then Term.map_binder_terms same binder
            else binder
          in
          Term.Lam (binder, under body)
      | Term.Pi (binder, domain, body) ->
          Term.Pi (Term.map_binder_terms same binder, same domain, under body)
      | Term.App _ | Term.Def _ -> (
          let head, arguments = Term.spine_view [] term in
          match expand head arguments with
          | Some expanded -> same expanded
          | None -> (
              let head =
                match head with Term.Def _ -> head | _ -> same head
              in
              let apply fn args =
                List.fold_left (fun fn arg -> Term.App (fn, same arg)) fn args
              in
              (* A local definition captures even the slots defined by
                 constructor patterns. The reflector omits the exact
                 module prefix. Only remap the remaining arguments. *)
              match (module_prefix, head) with
              | Some (e, kit, level), Term.Def id when id >= 0 ->
                  let free = Quotation_kit.free_parameters e kit id in
                  let rec prefix i fn = function
                    | (Term.Var v as argument) :: rest
                      when i < free && v = level + bound - 1 - i ->
                        Term.tick core;
                        prefix (i + 1) (Term.App (fn, argument)) rest
                    | args -> apply fn args
                  in
                  prefix 0 head arguments
              | _ -> apply head arguments))
      | Term.Proj (record, field, projection) ->
          Term.Proj (same record, field, projection)
      | Term.Sort sort -> Term.Sort (map_level same sort)
      | Term.Var _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> term
    in
    Term.restore_depth core depth;
    term
  in
  go 0 term

(* A module reference supplies a prefix of the current context. Strip
   exactly those binders, preserving the written syntax of the result.
   Only plain variables can be transported by weakening alone. *)
let signature_in_context core (ctx : Context.t) free signature =
  let rec expose slot term =
    if slot = free then
      let extra = ctx.level - free in
      if free = 0 || extra = 0 then Some term
      else
        Some
          (map_variables ~lambda_annotations:true core
             (fun bound index -> Term.var (bound + index + extra))
             term)
    else
      match term with
      | Term.Pi (_, _, body)
        when variable_slot core ctx.level ctx.env (ctx.level - 1 - slot) ->
          Term.tick core;
          expose (slot + 1) body
      | _ -> None
  in
  expose 0 signature

(* The body binds slot zero. Only outer slots that occur in it can carry
   withheld syntax into the quotation, even if evaluation saved more. *)
let captures core test (closure : Term.closure) =
  match closure.env with
  | [] -> false
  | env ->
      let used = Array.make (List.length env) false in
      let mark bound index =
        if index > 0 && index <= Array.length used then used.(index - 1) <- true;
        Term.var (bound + index)
      in
      ignore (map_variables ~lambda_annotations:true core mark closure.body);
      let rec loop slot = function
        | [] -> false
        | cell :: rest ->
            Term.tick core;
            (used.(slot) && test (Eval.force_operand core cell))
            || loop (slot + 1) rest
      in
      loop 0 env

(* The newest argument is variable zero. Arguments from the caller move
   under the binders of the body. The outer variables of a beta redex
   lose the slots of the binders that have just been consumed. *)
let substitute ?(lambda_annotations = false) core arguments body =
  match arguments with
  | [] -> body
  | _ ->
      let arguments = Array.of_list arguments in
      let count = Array.length arguments in
      map_variables ~lambda_annotations core
        (fun bound index ->
          if index >= count then Term.var (bound + index - count)
          else if bound = 0 then arguments.(index)
          else
            map_variables ~lambda_annotations core
              (fun local index -> Term.var (local + index + bound))
              arguments.(index))
        body

(* Read a solved binary relation at fresh endpoints before substituting
   the written operands. Evaluating the whole application would unfold
   definitions that a proof macro can observe inside its path. *)
let path_domain ?(builtin = false) e ctx term =
  let core = e.Session.core and level = ctx.Context.level in
  match term with
  | Term.App (Term.App (rel, left), right)
    when Options.cubical e.options <> `None ->
      let known =
        match Term.spine_view [] rel with
        | Term.Meta m, _ -> Term.meta_solved core m
        | Term.Def id, _ -> builtin && Session.builtin e "PATH" = Some id
        | _ -> false
      in
      if known then
        let first =
          Eval.apply core (Session.eval e ctx rel) (Term.VRigid (level, []))
        in
        let both = Eval.apply core first (Term.VRigid (level + 1, [])) in
        match Eval.force core both with
        | Term.VDef (id, _) as path when Session.builtin e "PATHP" = Some id ->
            substitute core [ right; left ] (Eval.quote core (level + 2) path)
        | _ -> term
      else term
  | _ -> term

(* A notation field can be a product former. Contract the projection
   on an actual constructor and the plain clause implementing that field.
   In particular do not evaluate the family under the product binder. *)
let projected_product e level excluded id args =
  let core = e.Session.core in
  let exception Stuck in
  let plain id =
    id >= 0
    && (not (Term.global core id).sealed)
    && (not (List.mem id excluded))
    && Term.rewrite_rules_for core id = []
  in
  let rec apply args body =
    Term.tick core;
    match (args, body) with
    | arg :: rest, Term.Lam (_, body) ->
        apply rest (substitute core [ arg ] body)
    | [], Term.Pi (b, dom, Term.App (Term.Lam (_, body), Term.Var 0)) ->
        Term.Pi (b, dom, substitute core [ Term.var 0 ] body)
    | [], Term.Pi _ -> body
    | _ -> raise Stuck
  in
  let rec clause env args tree =
    Term.tick core;
    match (args, tree) with
    | arg :: rest, Term.Bind next -> clause (arg :: env) rest next
    | _, Term.Body body -> apply args (substitute core env body)
    | _ -> raise Stuck
  in
  let implement impl args =
    match Term.spine_view [] impl with
    | Term.Def fn, params when plain fn -> (
        match (Term.global core fn).definition with
        | Term.Function { tree = Some tree; builtin = None; _ } ->
            clause [] (params @ args) tree
        | _ -> raise Stuck)
    | _ -> apply args impl
  in
  let need = function Some x -> x | None -> raise Stuck in
  try
    if not (plain id) then raise Stuck;
    let origin, width = need (Session.projection_site e id) in
    let record, field = need (Session.Ids.find_opt e.session.fields origin) in
    if not (plain origin) then raise Stuck;
    match Context.drop width args with
    | receiver :: rest -> (
        match Term.spine_view [] receiver with
        | Term.Con ctor, fields
          when (Term.constructor_info core ctor).datatype = record ->
            let result = implement (need (List.nth_opt fields field)) rest in
            Some (Unify.instantiate_solved core level result)
        | _ -> None)
    | [] -> None
  with Stuck -> None

let wrapped_domain core term =
  (* A transparent arrow wrapper may put its last parameter directly
       in domain position. Never unfold an arbitrary field type here. *)
  let rec arrow args tree =
    Term.tick core;
    match (args, tree) with
    | _ :: rest, Term.Bind body -> arrow rest body
    | [], Term.Body (Term.Pi (b, Term.Var 0, _))
      when b.visibility = Term.Explicit ->
        true
    | _ -> false
  in
  match Term.spine_view [] term with
  | Term.Def wrapper, args when wrapper <> Term.erased -> (
      match (Term.global core wrapper).definition with
      | Term.Function { tree = Some tree; _ } -> (
          match List.rev args with
          | arg :: _ when arrow args tree -> Some arg
          | _ -> None)
      | _ -> None)
  | _ -> None

(* When an application wrapper hides the domain of a reversal,
   recover the endpoints from the written result. The caller must
   compare the reconstructed domain with the actual hole type. *)
let reversed_path e (ctx : Context.t) (p : Session.problem) fn =
  let core = e.Session.core in
  let rec reversal args signature =
    Term.tick core;
    match (args, signature) with
    | _ :: rest, Term.Pi (_, _, body) -> reversal rest body
    | ( [],
        Term.Pi
          ( binder,
            Term.App (Term.App (Term.Var r, Term.Var 1), Term.Var 0),
            Term.App (Term.App (Term.Var s, Term.Var 1), Term.Var 2) ) ) ->
        binder.visibility = Term.Explicit && r >= 2 && s = r + 1
    | _ -> false
  in
  match fn with
  | Term.App (_, arg)
    when p.owner >= 0 && p.boundaries = [] && p.ctx.level = ctx.level -> (
      match Term.spine_view [] arg with
      | Term.Def id, args
        when id >= 0 && reversal args (Term.global core id).type_ -> (
          match
            signature_in_context core ctx ctx.level
              (Term.global core p.owner).type_
          with
          | Some (Term.App (Term.App (rel, left), right)) -> (
              match Term.spine_view [] rel with
              | Term.Def path, [ _; _ ]
                when Session.builtin e "PATH" = Some path ->
                  Some
                    (path_domain ~builtin:true e ctx
                       (Term.App (Term.App (rel, right), left)))
              | _ -> None)
          | _ -> None)
      | _ -> None)
  | _ -> None

(* Only let definitions have substitution semantics. A user definition,
   including an INLINE one, remains observable by its own name. *)
let let_body e token id arguments =
  let rec beta body arguments =
    match (body, arguments) with
    | Term.Lam (_, body), argument :: rest ->
        Term.tick e.Session.core;
        beta (substitute e.core [ argument ] body) rest
    | _ ->
        List.fold_left
          (fun fn argument -> Term.App (fn, argument))
          body arguments
  in
  let rec apply given tree arguments =
    Term.tick e.core;
    match (tree, arguments) with
    | Term.Bind rest, argument :: arguments ->
        apply (argument :: given) rest arguments
    | Term.Body body, _ -> beta (substitute e.core given body) arguments
    | Term.Bind _, [] ->
        Session.unsupported e token
          "quotation of a partially applied let function"
    | _ ->
        Session.unsupported e token "quotation of a let with pattern matching"
  in
  match (Term.global e.core id).Term.definition with
  | Term.Function { Term.tree = Some tree; _ } -> apply [] tree arguments
  | _ -> Session.unsupported e token "quotation of an unavailable let"

type readback = Saved_only | Read_back | Macro_argument of bool ref

(* Solved metavariables are replaced by their solutions, applied to their
   arguments. An unsolved one has no reflection yet: Agda waits for it, and
   agx refuses the quotation. *)
let rec instantiate ~read_back e token level env term =
  Term.tick e.Session.core;
  let head, arguments = Term.spine_view [] term in
  match head with
  | Term.Def id when Session.Ids.mem e.session.let_values id ->
      let depth = Term.depth e.core in
      Term.enter e.core;
      Fun.protect
        ~finally:(fun () -> Term.restore_depth e.core depth)
        (fun () ->
          instantiate ~read_back e token level env
            (let_body e token id arguments))
  | Term.Var index when not (variable_slot e.Session.core level env index) -> (
      (* A later pattern can alias a field already introduced by a split.
         Reuse the actual variable's index, preserving written arguments.
         Constructor values do not preserve syntax such as zero versus 0. *)
      match Eval.force_operand e.core (List.nth env index) with
      | Term.VRigid (slot, [])
        when slot >= 0 && slot < level
             && variable_slot e.core level env (level - 1 - slot) ->
          List.fold_left
            (fun head arg ->
              Term.App (head, instantiate ~read_back e token level env arg))
            (Term.Var (level - 1 - slot))
            arguments
      | _ ->
          Session.unsupported e token
            "quoteTerm of a variable that a pattern defines")
  | Term.Meta meta -> (
      let value = Eval.force e.core (Eval.eval e.core env term) in
      match (value, List.assoc_opt meta e.unquoted) with
      | Term.VFlex _, _ ->
          Session.unsupported e token
            "quoteTerm of a term with unsolved metavariables"
      | value, Some (hole, solution, size)
        when size = level && Term.equal_terms hole term
             && Unify.convertible e.core level value
                  (Eval.eval e.core env solution) ->
          (* The term that unquote gave the hole, as Agda solves it. *)
          instantiate ~read_back e token level env solution
      | _, _ when read_back = Saved_only ->
          Session.unsupported e token
            "quoteTC of a solution without recorded syntax"
      | value, _ -> (
          match Session.Ids.find_opt e.session.instance_terms meta with
          | Some (count, (Term.Def _ as found))
            when List.length arguments = count
                 && Unify.convertible e.core level value
                      (Eval.eval e.core env found) ->
              instantiate ~read_back e token level env found
          | Some (count, (Term.App _ as found))
            when List.length arguments = count
                 && (not (mentions_number found))
                 &&
                 match Term.spine_view [] found with
                 | Term.Def id, _ -> Session.Ids.mem e.session.let_values id
                 | _ -> false ->
              let body = substitute e.core (List.rev arguments) found in
              if
                Unify.convertible e.core level value (Eval.eval e.core env body)
              then instantiate ~read_back e token level env body
              else
                Session.unsupported e token
                  "quoteTerm of a moved local instance"
          | _ ->
              let solution = Eval.quote e.core level value in
              (* agx's value of [suc zero] is the literal [1]: the form of a
             number cannot be read back. *)
              (if
                 mentions_number solution
                 && not
                      (e.core.metas.(meta).literal_predecessor
                      &&
                      match solution with
                      | Term.Lit (Term.Nat _ | Term.Wide_nat _) -> true
                      | _ -> false)
               then
                 match read_back with
                 | Macro_argument unavailable -> unavailable := true
                 | Saved_only | Read_back ->
                     Session.unsupported e token
                       "quoteTerm of a solved metavariable whose solution \
                        holds a natural number");
              instantiate ~read_back e token level env solution))
  | Term.Def id
    when read_back = Saved_only && Session.Ids.mem e.session.fields id ->
      (* [defined] leaves out the parameters of a projection. Their
         solutions have no observable syntax in this quotation. *)
      let record, _ = Session.Ids.find e.session.fields id in
      let parameters = (Term.datatype_info e.core record).Term.parameters in
      List.fold_left
        (fun head arg -> Term.App (head, arg))
        head
        (List.mapi
           (fun index arg ->
             if index < parameters then arg
             else instantiate ~read_back e token level env arg)
           arguments)
  | _ when arguments <> [] ->
      List.fold_left
        (fun head argument ->
          Term.App (head, instantiate ~read_back e token level env argument))
        (instantiate ~read_back e token level env head)
        arguments
  | Term.Lam (binder, body) ->
      Term.Lam (binder, under ~read_back e token level env body)
  | Term.Pi (binder, domain, codomain) ->
      Term.Pi
        ( Term.map_binder_terms (instantiate ~read_back e token level env) binder,
          instantiate ~read_back e token level env domain,
          under ~read_back e token level env codomain )
  | Term.Proj (record, field, projection) ->
      Term.Proj
        (instantiate ~read_back e token level env record, field, projection)
  (* A sort is reflected from the value of its level. *)
  | _ -> term

and under ~read_back e token level env body =
  instantiate ~read_back e token (level + 1)
    ({ Term.operand_raw = Term.VRigid (level, []) } :: env)
    body

(* Finish visiting the whole argument even when its syntax must be
   withheld. A later unsolved hole still blocks the quotation. *)
let instance_source e token level env term =
  let unavailable = ref false in
  let source =
    instantiate ~read_back:(Macro_argument unavailable) e token level env term
  in
  (source, !unavailable)

let macro_source e token level env term =
  let source, unavailable = instance_source e token level env term in
  if unavailable then None else Some source

let instantiate ~read_back =
  instantiate ~read_back:(if read_back then Read_back else Saved_only)

(* Whether de Bruijn index [index] occurs in [term]. *)
let rec occurs index = function
  | Term.Var found -> found = index
  | Term.Lam (_, body) -> occurs (index + 1) body
  | Term.Pi (binder, domain, codomain) ->
      Term.binder_uses (occurs index) binder
      || occurs index domain
      || occurs (index + 1) codomain
  | Term.App (head, argument) -> occurs index head || occurs index argument
  | Term.Proj (record, _, _) -> occurs index record
  | Term.Sort (Term.Universe term | Term.Proposition term | Term.Strict term) ->
      occurs index term
  | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _ | Term.Sort _ -> false

(* Remove unused variables at the front of a term's context. *)
let rec lower count depth = function
  | Term.Var index when index >= depth + count -> Term.var (index - count)
  | Term.Lam (binder, body) -> Term.Lam (binder, lower count (depth + 1) body)
  | Term.Pi (binder, domain, codomain) ->
      Term.Pi
        ( Term.map_binder_terms (lower count depth) binder,
          lower count depth domain,
          lower count (depth + 1) codomain )
  | Term.App (head, argument) ->
      Term.App (lower count depth head, lower count depth argument)
  | Term.Proj (record, field, projection) ->
      Term.Proj (lower count depth record, field, projection)
  | Term.Sort sort -> Term.Sort (map_level (lower count depth) sort)
  | term -> term

(* Whether [term] applies a projection to its record, which Agda writes as
   a projection of the record and never contracts. *)
let projection e term =
  match Term.spine_view [] term with
  | Term.Def id, arguments -> (
      match Session.Ids.find_opt e.Session.session.fields id with
      | Some (record, _) ->
          List.length arguments
          = (Term.datatype_info e.core record).Term.parameters + 1
      | None -> false)
  | _ -> false

(* Agda's [etaContract] on lambdas, from the inside out: [λ x → f x] is [f]
   when [f] does not use [x]. *)
let eta_contract ?(paths = false) e term =
  (* [Session.path_application] supplies the level, family and both
     endpoints before the path and the interval variable. *)
  let is_path_apply prefix =
    match Term.spine4 prefix with
    | Term.Applied4 (Term.Def id, _, _, _, _) ->
        Some id = Session.builtin e "PATHAPPLY"
    | _ -> false
  in
  let rec contract = function
    | Term.Lam (binder, body) -> (
        match contract body with
        | Term.App (Term.App (prefix, path), Term.Var 0)
          when paths && is_path_apply prefix && not (occurs 0 path) ->
            lower 1 0 path
        | Term.App (head, Term.Var 0) as body
          when (not (occurs 0 head)) && not (projection e body) ->
            lower 1 0 head
        | body -> Term.Lam (binder, body))
    | Term.Pi (binder, domain, codomain) ->
        Term.Pi (binder, contract domain, contract codomain)
    | Term.App (head, argument) -> Term.App (contract head, contract argument)
    | Term.Proj (record, field, projection) ->
        Term.Proj (contract record, field, projection)
    | Term.Sort sort -> Term.Sort (map_level contract sort)
    | term -> term
  in
  contract term
