(* Agda's context holds variables only. agx also gives a slot to a value
   that a clause defines, such as an argument that a constructor pattern
   takes apart; such a slot evaluates to its value. A slot is a variable
   when it evaluates to itself. *)
let variable_slot core level env index =
  match Core.force_operand core (List.nth env index) with
  | Core.VRigid (slot, []) -> slot = level - 1 - index
  | _ -> false

(* The de Bruijn index among variables only, as Agda counts it, of the
   variable at index [index]. *)
let agda_index core level env index =
  let rec count found position = function
    | _ when position = index -> found
    | value :: rest ->
        let value = Core.force_operand core value in
        let found =
          match value with
          | Core.VRigid (slot, []) when slot = level - 1 - position -> found + 1
          | _ -> found
        in
        count found (position + 1) rest
    | [] -> raise (Core.Internal "a variable outside its context")
  in
  count 0 0 env

(* The index of the variable that Agda numbers [index], if there is one. *)
let agx_index core level env index =
  let rec find remaining position = function
    | [] -> None
    | value :: rest -> (
        let value = Core.force_operand core value in
        match value with
        | Core.VRigid (slot, []) when slot = level - 1 - position ->
            if remaining = 0 then Some position
            else find (remaining - 1) (position + 1) rest
        | _ -> find remaining (position + 1) rest)
  in
  find index 0 env

let rec mentions_number = function
  | Core.Lit (Core.Nat _ | Core.Wide_nat _) -> true
  | Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _ -> false
  | Core.Lam (_, body) -> mentions_number body
  | Core.Pi (_, domain, body) | Core.App (domain, body) ->
      mentions_number domain || mentions_number body
  | Core.Proj (record, _, _) -> mentions_number record
  | Core.Sort (Core.Universe level | Core.Proposition level | Core.Strict level)
    ->
      mentions_number level
  | Core.Sort _ -> false

let map_level f = function
  | Core.Universe level -> Core.Universe (f level)
  | Core.Proposition level -> Core.Proposition (f level)
  | Core.Strict level -> Core.Strict (f level)
  | sort -> sort

(* Visit free variables underneath their local binders. Both substitution
   of a lifted let and replay of a TC operand must preserve its syntax. *)
let map_variables ?(lambda_annotations = false) ?(expand = fun _ _ -> None) core
    replace term =
  let rec go bound term =
    Core.tick core;
    let depth = Core.depth core in
    Core.enter core;
    let same = go bound in
    let under = go (bound + 1) in
    let term =
      match term with
      | Core.Var index when index >= bound -> replace bound (index - bound)
      | Core.Lam (binder, body) ->
          (* A carrier copied from a signature retains its open levels.
            Reflected lambda syntax does not expose this metadata. *)
          let binder =
            if lambda_annotations then Core.map_binder_terms same binder
            else binder
          in
          Core.Lam (binder, under body)
      | Core.Pi (binder, domain, body) ->
          Core.Pi (Core.map_binder_terms same binder, same domain, under body)
      | Core.App _ | Core.Def _ -> (
          let head, arguments = Core.spine_view [] term in
          match expand head arguments with
          | Some expanded -> same expanded
          | None ->
              let head =
                match head with Core.Def _ -> head | _ -> same head
              in
              List.fold_left
                (fun fn arg -> Core.App (fn, same arg))
                head arguments)
      | Core.Proj (record, field, projection) ->
          Core.Proj (same record, field, projection)
      | Core.Sort sort -> Core.Sort (map_level same sort)
      | Core.Var _ | Core.Con _ | Core.Meta _ | Core.Lit _ -> term
    in
    Core.restore_depth core depth;
    term
  in
  go 0 term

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
          if index >= count then Core.var (bound + index - count)
          else if bound = 0 then arguments.(index)
          else
            map_variables ~lambda_annotations core
              (fun local index -> Core.var (local + index + bound))
              arguments.(index))
        body

(* Only let definitions have substitution semantics. A user definition,
   including an INLINE one, remains observable by its own name. *)
let let_body e token id arguments =
  let rec beta body arguments =
    match (body, arguments) with
    | Core.Lam (_, body), argument :: rest ->
        Core.tick e.Session.core;
        beta (substitute e.core [ argument ] body) rest
    | _ ->
        List.fold_left
          (fun fn argument -> Core.App (fn, argument))
          body arguments
  in
  let rec apply given tree arguments =
    Core.tick e.core;
    match (tree, arguments) with
    | Core.Bind rest, argument :: arguments ->
        apply (argument :: given) rest arguments
    | Core.Body body, _ -> beta (substitute e.core given body) arguments
    | Core.Bind _, [] ->
        Session.unsupported e token
          "quotation of a partially applied let function"
    | _ ->
        Session.unsupported e token "quotation of a let with pattern matching"
  in
  match (Core.global e.core id).Core.definition with
  | Core.Function { Core.tree = Some tree; _ } -> apply [] tree arguments
  | _ -> Session.unsupported e token "quotation of an unavailable let"

(* Solved metavariables are replaced by their solutions, applied to their
   arguments. An unsolved one has no reflection yet: Agda waits for it, and
   agx refuses the quotation. *)
let rec instantiate ~read_back e token level env term =
  Core.tick e.Session.core;
  let head, arguments = Core.spine_view [] term in
  match head with
  | Core.Def id when Session.Ids.mem e.session.let_values id ->
      let depth = Core.depth e.core in
      Core.enter e.core;
      Fun.protect
        ~finally:(fun () -> Core.restore_depth e.core depth)
        (fun () ->
          instantiate ~read_back e token level env
            (let_body e token id arguments))
  | Core.Var index when not (variable_slot e.Session.core level env index) ->
      (* Agda substitutes the pattern for the variable, as [con zero []] for
         [n@zero]; agx has only its value, in which [zero] is the literal
         [0]. *)
      Session.unsupported e token
        "quoteTerm of a variable that a pattern defines"
  | Core.Meta meta -> (
      let value = Core.force e.core (Core.eval e.core env term) in
      match (value, List.assoc_opt meta e.unquoted) with
      | Core.VFlex _, _ ->
          Session.unsupported e token
            "quoteTerm of a term with unsolved metavariables"
      | value, Some (hole, solution, size)
        when size = level && Core.equal_terms hole term
             && Core.convertible e.core level value
                  (Core.eval e.core env solution) ->
          (* The term that unquote gave the hole, as Agda solves it. *)
          instantiate ~read_back e token level env solution
      | _, _ when not read_back ->
          Session.unsupported e token
            "quoteTC of a solution without recorded syntax"
      | value, _ ->
          let solution = Core.quote e.core level value in
          (* agx's value of [suc zero] is the literal [1]: the form of a
             number cannot be read back. *)
          if mentions_number solution then
            Session.unsupported e token
              "quoteTerm of a solved metavariable whose solution holds a \
               natural number";
          instantiate ~read_back e token level env solution)
  | Core.Def id when (not read_back) && Session.Ids.mem e.session.fields id ->
      (* [defined] leaves out the parameters of a projection. Their
         solutions have no observable syntax in this quotation. *)
      let record, _ = Session.Ids.find e.session.fields id in
      let parameters = (Core.datatype_info e.core record).Core.parameters in
      List.fold_left
        (fun head arg -> Core.App (head, arg))
        head
        (List.mapi
           (fun index arg ->
             if index < parameters then arg
             else instantiate ~read_back e token level env arg)
           arguments)
  | _ when arguments <> [] ->
      List.fold_left
        (fun head argument ->
          Core.App (head, instantiate ~read_back e token level env argument))
        (instantiate ~read_back e token level env head)
        arguments
  | Core.Lam (binder, body) ->
      Core.Lam (binder, under ~read_back e token level env body)
  | Core.Pi (binder, domain, codomain) ->
      Core.Pi
        ( Core.map_binder_terms (instantiate ~read_back e token level env) binder,
          instantiate ~read_back e token level env domain,
          under ~read_back e token level env codomain )
  | Core.Proj (record, field, projection) ->
      Core.Proj
        (instantiate ~read_back e token level env record, field, projection)
  (* A sort is reflected from the value of its level. *)
  | _ -> term

and under ~read_back e token level env body =
  instantiate ~read_back e token (level + 1)
    ({ Core.operand_raw = Core.VRigid (level, []) } :: env)
    body

(* Whether de Bruijn index [index] occurs in [term]. *)
let rec occurs index = function
  | Core.Var found -> found = index
  | Core.Lam (_, body) -> occurs (index + 1) body
  | Core.Pi (binder, domain, codomain) ->
      Core.binder_uses (occurs index) binder
      || occurs index domain
      || occurs (index + 1) codomain
  | Core.App (head, argument) -> occurs index head || occurs index argument
  | Core.Proj (record, _, _) -> occurs index record
  | Core.Sort (Core.Universe term | Core.Proposition term | Core.Strict term) ->
      occurs index term
  | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _ | Core.Sort _ -> false

(* Remove unused variables at the front of a term's context. *)
let rec lower count depth = function
  | Core.Var index when index >= depth + count -> Core.var (index - count)
  | Core.Lam (binder, body) -> Core.Lam (binder, lower count (depth + 1) body)
  | Core.Pi (binder, domain, codomain) ->
      Core.Pi
        ( Core.map_binder_terms (lower count depth) binder,
          lower count depth domain,
          lower count (depth + 1) codomain )
  | Core.App (head, argument) ->
      Core.App (lower count depth head, lower count depth argument)
  | Core.Proj (record, field, projection) ->
      Core.Proj (lower count depth record, field, projection)
  | Core.Sort sort -> Core.Sort (map_level (lower count depth) sort)
  | term -> term

(* Whether [term] applies a projection to its record, which Agda writes as
   a projection of the record and never contracts. *)
let projection e term =
  match Core.spine_view [] term with
  | Core.Def id, arguments -> (
      match Session.Ids.find_opt e.Session.session.fields id with
      | Some (record, _) ->
          List.length arguments
          = (Core.datatype_info e.core record).Core.parameters + 1
      | None -> false)
  | _ -> false

(* Agda's [etaContract] on lambdas, from the inside out: [λ x → f x] is [f]
   when [f] does not use [x]. *)
let eta_contract ?(paths = false) e term =
  (* [Session.path_application] supplies the level, family and both
     endpoints before the path and the interval variable. *)
  let is_path_apply prefix =
    match Core.spine4 prefix with
    | Core.Applied4 (Core.Def id, _, _, _, _) ->
        Some id = Session.builtin e "PATHAPPLY"
    | _ -> false
  in
  let rec contract = function
    | Core.Lam (binder, body) -> (
        match contract body with
        | Core.App (Core.App (prefix, path), Core.Var 0)
          when paths && is_path_apply prefix && not (occurs 0 path) ->
            lower 1 0 path
        | Core.App (head, Core.Var 0) as body
          when (not (occurs 0 head)) && not (projection e body) ->
            lower 1 0 head
        | body -> Core.Lam (binder, body))
    | Core.Pi (binder, domain, codomain) ->
        Core.Pi (binder, contract domain, contract codomain)
    | Core.App (head, argument) -> Core.App (contract head, contract argument)
    | Core.Proj (record, field, projection) ->
        Core.Proj (contract record, field, projection)
    | Core.Sort sort -> Core.Sort (map_level contract sort)
    | term -> term
  in
  contract term
