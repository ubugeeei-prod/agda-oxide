include Sizes_comparison

(* The sort of a type left to be inferred. Its level is recorded even
   without sized types: a universe check must not solve it ([fitsIn]). *)
let open_sort e level =
  (match level with
  | Term.VFlex (meta, _) ->
      Session.Ids.replace e.Session.session.open_sorts meta ()
  | _ -> ());
  Term.VUniverse level

(* Whether [meta] is the level of a sort left to be inferred, or stands in
   for one that pruning replaced. *)
let is_open_sort e meta =
  let open_sorts = e.Session.session.open_sorts in
  Session.Ids.mem open_sorts meta
  || Session.Ids.mem open_sorts (Term.meta_birth e.core meta)

(* Whether a universe check must leave the level [meta] to other
   constraints: upstream's sort metavariable, which [leqSort] does not
   solve. Unification can solve a written level made since [first], such
   as the implicit argument of [P : ∀ {a} → Set a → Set a], to the open
   one, where upstream solves the sort to [Set a] instead. The level is
   then the written one. *)
let open_sort_level e ~first meta =
  let core = e.Session.core in
  let rec body level value =
    match Eval.force core value with
    | Term.VLam (_, closure) ->
        body (level + 1)
          (Eval.instantiate core closure (Term.VRigid (level, [])))
    | value -> value
  in
  let names atom =
    match Eval.force core atom with
    | Term.VFlex (other, _) -> other = meta
    | _ -> false
  in
  let written other =
    other <> meta
    && (not (is_open_sort e other))
    &&
    match core.Term.metas.(other).Term.solution with
    | None -> false
    | Some solution -> (
        match body 0 solution with
        | Term.VLevel (_, atoms) ->
            (* A universe above the open sort can mention its successor.
               That does not give the binder a written level. *)
            List.exists (fun (atom, offset) -> offset = 0 && names atom) atoms
        | atom -> names atom)
  in
  let rec written_since other =
    other < Term.meta_count core
    &&
    (Term.tick core;
     written other || written_since (other + 1))
  in
  is_open_sort e meta && not (written_since first)

(* Whether [inferred] is SizeUniv where [expected] is the open sort of a
   type left to be inferred; its level is then settled to zero. *)
let size_sort e ctx inferred expected =
  active e
  &&
  match (Eval.force e.Session.core inferred, expected) with
  | ( Term.VSort Term.VSize_universe,
      Term.VSort (Term.VUniverse (Term.VFlex (meta, _) as level)) )
    when Session.Ids.mem e.session.open_sorts meta -> (
      (* The level may already be settled by the sort of the function type
         the binder belongs to, which SizeUniv leaves at its codomain's. *)
      match Eval.force e.core level with
      | Term.VFlex _ ->
          Unify.equate e.core ctx.Context.level level Term.zero_level;
          true
      | Term.VLevel (0, []) -> true
      | _ -> false)
  | _ -> false

(* Subtyping: [leqType] and the [CmpLeq] comparisons it leads to. A
   comparison that sizes do not decide is an equation. *)
let rec leq_type e ctx token inferred expected =
  let core = e.Session.core in
  match (Eval.force core inferred, Eval.force core expected) with
  | Term.VSort left, Term.VSort right when Options.cumulativity e.options ->
      Unify.constrain_sort_leq core ctx.Context.level left right
  | ( Term.VPi (left, left_domain, left_closure),
      Term.VPi (right, right_domain, right_closure) )
    when left.Term.visibility = right.Term.visibility
         && left.irrelevant = right.irrelevant
         && left.erased = right.erased ->
      leq_type e ctx token right_domain left_domain;
      let inner = Session.bind e ctx "" right right_domain in
      let variable = Term.VRigid (ctx.Context.level, []) in
      leq_type e inner token
        (Eval.instantiate core left_closure variable)
        (Eval.instantiate core right_closure variable)
  | (Term.VDef (left, left_spine) as a), (Term.VDef (right, right_spine) as b)
    when active e -> (
      match (size_type e a, size_type e b) with
      | Some (Some u), Some (Some v) ->
          compare_sizes e ctx token ~assign:true Leq u v
      | Some (Some _), Some None -> ()
      | Some None, Some (Some u) ->
          (* Size fits Size< ∞, but an explicitly generalized upper bound
             must not be specialized to infinity by this coercion. *)
          if generalized_bound e u then raise Term.Mismatch;
          compare_sizes e ctx token ~assign:true Eq u (infinity e)
      | _ ->
          let polarities =
            if left = right then field_polarities e left else [||]
          in
          let former =
            match (Term.global core left).Term.definition with
            | Term.Datatype _ | Term.Axiom -> true
            | _ -> false
          in
          if
            left = right && former
            && List.length left_spine = List.length right_spine
            && List.for_all
                 (function Term.EApp _ -> true | Term.EProj _ -> false)
                 left_spine
          then
            leq_arguments e ctx token polarities
              (Term.global core left).Term.type_value
              (Session.arguments_of_spine e left_spine)
              (Session.arguments_of_spine e right_spine)
          else
            Unify.equate_types core
              ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
              ctx.level a b [@nontail])
  | a, b ->
      Unify.equate_types core
        ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
        ctx.level a b [@nontail]

and leq_arguments e ctx token polarities type_ lefts rights =
  let rec go position type_ lefts rights =
    match (lefts, rights) with
    | [], [] -> ()
    | left :: lefts, right :: rights ->
        let domain =
          match Eval.force e.Session.core type_ with
          | Term.VPi (_, domain, _) -> domain
          | _ -> raise (Term.Internal "type former arity")
        in
        let p =
          if position < Array.length polarities then polarities.(position)
          else Session.Invariant
        in
        (match p with
        | Session.Covariant -> leq_at e ctx token domain left right
        | Session.Contravariant -> leq_at e ctx token domain right left
        | Session.Invariant -> equal_at e ctx token domain left right
        | Session.Nonvariant -> ());
        go (position + 1) (Session.instantiate_pi e type_ left) lefts rights
    | _ -> raise (Term.Internal "type former arity")
  in
  go 0 type_ lefts rights

(* Sizes are equal when each is below the other, so [↑ ∞] is [∞] and
   [i ⊔ˢ j] is [j ⊔ˢ i] ([compareSizes CmpEq]). *)
and equal_at e ctx token type_ left right =
  match size_type e type_ with
  | Some _ -> compare_sizes e ctx token ~assign:true Eq left right
  | None -> Unify.equate e.Session.core ctx.Context.level left right

and leq_at e ctx token type_ left right =
  match size_type e type_ with
  | Some _ -> compare_sizes e ctx token ~assign:true Leq left right
  | None -> (
      match Eval.force e.Session.core type_ with
      | Term.VSort _ -> leq_type e ctx token left right
      | _ -> Unify.equate e.core ctx.Context.level left right)

(* [coerceSize]: a size [v] of a size type has type [Size< u] when
   [↑ v ≤ u], whatever its own bound. Only a size the solver understands is
   compared so; another one is judged by its type. *)
let coerce_size (e : Session.state) ctx token value inferred expected =
  let fallback () = leq_type e ctx token inferred expected in
  match size_type e expected with
  | None -> fallback ()
  | Some bound -> (
      let value = Lazy.force value in
      if
        List.exists (function Other _ -> true | _ -> false) (max_view e value)
      then fallback ()
      else
        let constraints = !(e.size_constraints) in
        let outright =
          match
            Unify.trial ~commit:true e.core (fun () ->
                fallback ();
                if !(e.size_constraints) != constraints then raise Term.Mismatch)
          with
          | Unify.Fits -> true
          | Unify.Waits | Unify.Different ->
              e.size_constraints := constraints;
              false
        in
        let done_ () =
          if Option.is_none (size_type e inferred) then fallback ()
        in
        if not outright then
          match bound with
          | None -> done_ ()
          | Some above -> (
              match Eval.force e.core above with
              | Term.VDef (id, []) when is_builtin e "SIZEINF" id -> done_ ()
              | Term.VDef (id, [ Term.EApp below ])
                when is_builtin e "SIZESUC" id ->
                  let below = Eval.force_operand e.core below in
                  compare_sizes e ctx token ~assign:true Leq value below;
                  done_ ()
              | _ ->
                  compare_sizes e ctx token ~assign:true Leq (successor e value)
                    above;
                  done_ ()))

(* Check that a term of type [inferred] can be used at type [expected]
   ([coerce]). [value], when given, is the term. The ordinary configuration
   uses equality. *)
let subtype ?value (e : Session.state) ctx token inferred expected =
  let sized = active e in
  if not (sized || Options.cumulativity e.options) then
    Session.unify e ctx token inferred expected
  else (
    Term.set_origin e.core token;
    try
      match value with
      | Some value when sized -> coerce_size e ctx token value inferred expected
      | _ -> leq_type e ctx token inferred expected
    with Term.Mismatch ->
      Session.fail e token
        (Printf.sprintf "%s !=< %s"
           (Session.show e ctx inferred)
           (Session.show e ctx expected)))

(* [boundedSizeMetaHook]: a metavariable of type [Size< u] stands for a size
   below [u]. *)
let bounded_meta e ctx token meta type_ =
  match size_type e type_ with
  | Some (Some above) -> (
      Term.set_origin e.Session.core token;
      try compare_sizes e ctx token ~assign:true Leq (successor e meta) above
      with Term.Mismatch ->
        Session.fail e token
          (Printf.sprintf "%s !=< %s"
             (Session.show e ctx (successor e meta))
             (Session.show e ctx above)))
  | _ -> ()

(* Solving ([Agda.TypeChecking.SizedTypes.Solve]). *)

(* [sizeExpr]: a size the solver understands, and for a metavariable the
   variables it is applied to. *)
let rec solver_expression (e : Session.state) value =
  let module Solver = Size_solver in
  match Eval.force e.core value with
  | Term.VDef (id, []) when is_builtin e "SIZEINF" id ->
      Some (Solver.Infinity, None)
  | Term.VDef (id, [ Term.EApp inner ]) when is_builtin e "SIZESUC" id -> (
      let inner = Eval.force_operand e.core inner in
      match solver_expression e inner with
      | Some (Solver.Infinity, _) -> Some (Solver.Infinity, None)
      | Some (Solver.Rigid (r, n), meta) -> Some (Rigid (r, n + 1), meta)
      | Some (Solver.Flex (x, n), meta) -> Some (Flex (x, n + 1), meta)
      | Some (Solver.Const n, meta) -> Some (Const (n + 1), meta)
      | None -> None)
  | Term.VRigid (level, []) -> Some (Solver.Rigid (level, 0), None)
  | Term.VFlex (meta, spine)
    when List.for_all
           (function Term.EApp _ -> true | Term.EProj _ -> false)
           spine ->
      (* Upstream's metavariables are applied to variables only. agx's can
         also be applied to the values of definitions in scope; the
         solution is assigned by unification all the same. *)
      Some (Solver.Flex (meta, 0), Some (meta, spine))
  | _ -> None

(* A size inferred in the type of a generalizable variable can be an
   endpoint of a pending comparison. It must stay writable for the size
   solver, even when its owner becomes a parameter of the signature. *)
let constrained e meta =
  let mentions value =
    List.exists
      (function Meta_size (id, _, _) -> id = meta | _ -> false)
      (max_view e value)
  in
  List.exists
    (fun c -> mentions c.Session.size_left || mentions c.size_right)
    !(e.Session.size_constraints)

type domain_inhabitation = Inhabited | Possibly_empty | Waiting

let is_waiting e = function
  | Term.VFlex (meta, _) -> not (Term.meta_frozen e.Session.core meta)
  | Term.VBlocked (_, _, blocker) ->
      Term.is_undefined blocker
      || (blocker >= 0 && not (Term.meta_frozen e.core blocker))
  | _ -> false

(* A context entry's upper bound may be blocked even under successors. *)
let rec bound_waits (e : Session.state) value =
  match Eval.force e.core value with
  | Term.VDef (id, [ Term.EApp value ]) when is_builtin e "SIZESUC" id ->
      let value = Eval.force_operand e.core value in
      bound_waits e value
  | value -> is_waiting e value

(* [checkSizeVarNeverZero]: a variable [j : Size< (↑^n i)] enforces
   [i ≥ j + 1 - n]. Every variable starts at zero. Scan from the newest
   variable to [target], so all bounds on a variable have been accumulated
   before using it to refine the minimum of an older one. *)
let positive_variable (e : Session.state) ctx target =
  let minimum = Array.make (ctx.Context.level - target) 0 in
  let rec inspect level waiting types values =
    if minimum.(0) > 0 then Inhabited
    else if level = target then if waiting then Waiting else Possibly_empty
    else (
      Term.tick e.core;
      match (types, values) with
      | ( type_ :: types,
          { Term.operand_raw = Term.VRigid (variable, []) } :: values )
        when variable = level ->
          let forced = Eval.force e.core type_ in
          let waiting =
            match forced with
            | Term.VDef (id, [ Term.EApp upper ]) when is_builtin e "SIZELT" id
              -> (
                let upper = Eval.force_operand e.core upper in
                match solver_expression e upper with
                | Some (Rigid (lower, offset), _)
                  when lower >= target && lower < level ->
                    let index = lower - target in
                    minimum.(index) <-
                      max minimum.(index) (minimum.(level - target) + 1 - offset);
                    waiting
                | _ -> waiting || bound_waits e upper)
            | other -> waiting || is_waiting e other
          in
          inspect (level - 1) waiting types values
      | _ :: types, _ :: values -> inspect (level - 1) waiting types values
      | _ -> raise (Term.Internal "size context length"))
  in
  inspect (ctx.level - 1) false ctx.types (Eval.observed_fields e.core ctx.env)

(* [checkSizeLtSat]: constructing a lambda must not introduce an
   assumption that its bound is strictly positive. This check uses the
   context before the lambda binder is introduced. *)
let domain_inhabitation (e : Session.state) ctx domain =
  match Eval.force e.core domain with
  | Term.VDef (id, [ Term.EApp upper ]) when is_builtin e "SIZELT" id -> (
      let upper = Eval.force_operand e.core upper in
      match Eval.force e.core upper with
      | Term.VDef (id, []) when is_builtin e "SIZEINF" id -> Inhabited
      | Term.VDef (id, [ Term.EApp _ ]) when is_builtin e "SIZESUC" id ->
          Inhabited
      | Term.VRigid (level, []) when level >= 0 && level < ctx.Context.level ->
          positive_variable e ctx level
      | value -> if is_waiting e value then Waiting else Possibly_empty)
  | value -> if is_waiting e value then Waiting else Inhabited

let empty_domain e ctx token domain =
  Session.fail e token
    ("Possibly empty type of sizes: " ^ Session.show e ctx domain)

let require_inhabited_domain e ctx token domain =
  if active e && Option.is_some (Session.builtin e "SIZELT") then
    match domain_inhabitation e ctx domain with
    | Inhabited -> ()
    | Possibly_empty -> empty_domain e ctx token domain
    | Waiting ->
        e.Session.size_domain_checks :=
          {
            Session.domain_ctx = ctx;
            Session.domain_type = domain;
            Session.domain_token = token;
          }
          :: !(e.size_domain_checks)

let retry_domain_checks e ~complete =
  match !(e.Session.size_domain_checks) with
  | [] -> ()
  | waiting ->
      e.size_domain_checks :=
        List.fold_left
          (fun remaining check ->
            let {
              Session.domain_ctx;
              Session.domain_type;
              Session.domain_token;
            } =
              check
            in
            Term.tick e.core;
            match domain_inhabitation e domain_ctx domain_type with
            | Inhabited -> remaining
            | Possibly_empty ->
                empty_domain e domain_ctx domain_token domain_type
            | Waiting when complete ->
                Session.fail e domain_token
                  "cannot decide whether this size domain is inhabited"
            | Waiting -> check :: remaining)
          [] (List.rev waiting)

(* [getSizeHypotheses]: [j < u] for every [j : Size< u] of the context. *)
let hypotheses e ctx =
  List.concat
    (List.init ctx.Context.level (fun level ->
         match bound e ctx level with
         | Some above -> (
             match solver_expression e above with
             | Some (right, None) ->
                 [
                   ({ left = Rigid (level, 0); cmp = Lt; right }
                     : Size_solver.constraint_);
                 ]
             | _ -> [])
         | None -> []))

let rec drop count list =
  if count <= 0 then list
  else match list with [] -> [] | _ :: rest -> drop (count - 1) rest

let cannot_solve e (c : Session.size_constraint) reason =
  Session.fail e c.size_token
    (Printf.sprintf "Cannot solve size constraints: %s =< %s%s"
       (Session.show e c.size_ctx c.size_left)
       (Session.show e c.size_ctx c.size_right)
       (if reason = "" then "" else " (" ^ reason ^ ")"))

let size_meta e (obligation : Session.obligation) =
  match Eval.force e.Session.core obligation.obligation_meta with
  | Term.VFlex (meta, spine)
    when Option.is_some (size_type e obligation.obligation_type) ->
      Some (meta, spine)
  | _ -> None

(* Retry a comparison now that metavariables may be solved; it may wait
   again. *)
let retry e (c : Session.size_constraint) =
  try
    compare_sizes e c.size_ctx c.size_token ~assign:true Leq c.size_left
      c.size_right
  with Term.Mismatch -> cannot_solve e c ""

let check_solved e (c : Session.size_constraint) =
  try
    compare_sizes e c.size_ctx c.size_token ~assign:false Leq c.size_left
      c.size_right
  with Term.Mismatch -> cannot_solve e c ""

(* Give a size metavariable a solution of the solver: ∞, or a variable
   among its arguments plus successors ([assignMeta]). A variable it is not
   applied to makes the solution ∞, as upstream. The solution is installed
   directly: the arguments need not be distinct variables. *)
let assign (e : Session.state) (meta, spine) (expression : Size_solver.expr) =
  if not (Term.meta_solved e.core meta || Term.meta_frozen e.core meta) then
    let arguments = List.rev spine in
    let count = List.length arguments in
    let position level =
      let rec find index = function
        | [] -> None
        | Term.EApp value :: rest -> (
            let value = Eval.force_operand e.core value in
            match Eval.force e.core value with
            | Term.VRigid (found, []) when found = level -> Some index
            | _ -> find (index + 1) rest)
        | Term.EProj _ :: rest -> find (index + 1) rest
      in
      find 0 arguments
    in
    let rec successors n term =
      if n <= 0 then term
      else
        match Session.builtin e "SIZESUC" with
        | Some id -> successors (n - 1) (Term.App (Term.Def id, term))
        | None -> raise (Term.Internal "SIZESUC")
    in
    let infinite =
      match Session.builtin e "SIZEINF" with
      | Some id -> Term.Def id
      | None -> raise (Term.Internal "SIZEINF")
    in
    let body =
      match expression with
      | Rigid (level, n) -> (
          match position level with
          | Some index -> successors n (Term.Var (count - 1 - index))
          | None -> infinite)
      | _ -> infinite
    in
    let rec wrap count term =
      if count = 0 then term
      else wrap (count - 1) (Term.Lam (Term.explicit "x", term))
    in
    Unify.set_solution e.core meta (Eval.eval e.core [] (wrap count body))

(* At a top-level signature Agda defaults unconstrained sizes before
   checking clauses. Local definitions can still learn their sizes from
   the enclosing clause. Leave pending comparisons for the solver. *)
let default_signature e mark =
  if active e && e.Session.nesting = 0 && Term.postponed e.core = [] then
    List.iter
      (fun obligation ->
        match Eval.force e.core obligation.Session.obligation_meta with
        | Term.VFlex (meta, spine)
          when meta >= mark
               && size_type e obligation.obligation_type = Some None
               && List.for_all
                    (function Term.EApp _ -> true | Term.EProj _ -> false)
                    spine
               && not (constrained e meta) ->
            assign e (meta, spine) Infinity
        | _ -> ())
      e.obligations

(* [solveSizeConstraints]. With [default], metavariables that remain
   unsolved become ∞ ([DefaultToInfty]). Unconstrained size metavariables
   that are [due] become ∞ as well: agx requires the metavariables of a
   local definition to be solved when it is finished, where upstream
   leaves them to the enclosing declaration, which sets them to ∞. *)
(* At a signature boundary, default only fresh unsolved endpoints in
   the constraint clusters. The ordinary signature pass handles the
   remaining unconstrained sizes. *)
let solve ?signature ?(due = fun _ -> false) e ~default =
  let module Solver = Size_solver in
  if active e then (
    let constraints = List.rev !(e.Session.size_constraints) in
    e.size_constraints := [];
    let converted =
      List.map
        (fun c ->
          match
            ( solver_expression e c.Session.size_left,
              solver_expression e c.size_right )
          with
          | Some (left, l), Some (right, r) ->
              let solver = { Solver.left; cmp = Le; right } in
              if not (Solver.consistent solver) then
                cannot_solve e c "the constraint is contradictory";
              (c, Some (solver, List.filter_map Fun.id [ l; r ]))
          | _ -> (c, None))
        constraints
    in
    (* Cluster the constraints by the metavariables they share. *)
    let clusters = ref [] in
    List.iter
      (function
        | c, Some (solver, metas) ->
            let ids = List.map fst metas in
            let joined, others =
              List.partition
                (fun (cluster_ids, _) ->
                  (ids = [] && cluster_ids = [])
                  || List.exists (fun id -> List.mem id cluster_ids) ids)
                !clusters
            in
            let ids =
              List.sort_uniq compare (ids @ List.concat_map fst joined)
            in
            let members = (c, solver, metas) :: List.concat_map snd joined in
            clusters := (ids, members) :: others
        | _, None -> ())
      converted;
    let constrained = ref [] in
    List.iter
      (fun (ids, members) ->
        let members = List.rev members in
        let longest =
          List.fold_left
            (fun (best : Session.ctx) (c, _, _) ->
              if c.Session.size_ctx.level > best.Context.level then c.size_ctx
              else best)
            (let c, _, _ = List.hd members in
             c.Session.size_ctx)
            members
        in
        (* Upstream casts each constraint to the longest context of its
           cluster and leaves out those it cannot cast; they are compared
           again afterwards. agx casts a context only into an extension of
           it. *)
        let members, uncastable =
          List.partition
            (fun (c, _, _) ->
              drop
                (longest.Context.level - c.Session.size_ctx.level)
                longest.types
              == c.size_ctx.types)
            members
        in
        let spines = List.concat_map (fun (_, _, metas) -> metas) members in
        match
          try
            Solver.solve ~hypotheses:(hypotheses e longest)
              (List.map (fun (_, solver, _) -> solver) members)
          with Solver.Resource_exhausted ->
            raise (Term.Resource_exhausted Term.Steps)
        with
        | Error reason ->
            let c, _, _ = List.hd members in
            cannot_solve e c reason
        | Ok solution ->
            List.iter
              (fun (meta, expression) ->
                match expression with
                | Solver.Infinity | Rigid _ ->
                    assign e (meta, List.assoc meta spines) expression
                | Const _ | Flex _ ->
                    let c, _, _ = List.hd members in
                    cannot_solve e c "no size solves it")
              solution;
            constrained := ids @ !constrained;
            (* A comparison between flexible sizes can leave both endpoints
               open. Default them together only if the whole cluster is due.
               A pending signature may still constrain an older endpoint. *)
            let default = default || List.for_all due ids in
            if default || Option.is_some signature then (
              (* A meta from an uncastable comparison still has its original
                 spine. It was absent from the solver, but can default to ∞
                 there before the comparison is retried in its own context. *)
              let default_meta ((id, _) as meta) =
                if
                  default
                  || Option.fold ~none:false
                       ~some:(fun mark -> id >= mark)
                       signature
                then assign e meta Solver.Infinity
              in
              List.iter default_meta spines;
              List.iter
                (fun (_, _, metas) -> List.iter default_meta metas)
                uncastable);
            if List.for_all (Term.meta_solved e.core) ids then
              List.iter (fun (c, _, _) -> check_solved e c) members
            else List.iter (fun (c, _, _) -> retry e c) members;
            List.iter (fun (c, _, _) -> retry e c) uncastable)
      (* A copattern's local size hypothesis may refer to an earlier
         cluster. Merging a later comparison into that cluster moves it
         in the list. Restore creation order by its oldest member. *)
      (let oldest = function [] -> max_int | id :: _ -> id in
       List.stable_sort
         (fun (a, _) (b, _) -> Int.compare (oldest a) (oldest b))
         (List.rev !clusters));
    (* Constraints outside the solver's format are compared again. *)
    List.iter (function c, None -> retry e c | _, Some _ -> ()) converted;
    List.iter
      (fun obligation ->
        match size_meta e obligation with
        | Some (meta, spine)
          when (default || due meta)
               && (not (List.mem meta !constrained))
               && not (Term.meta_frozen e.core meta) ->
            assign e (meta, spine) Solver.Infinity
        | _ -> ())
      e.obligations)
