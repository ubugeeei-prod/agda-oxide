include Sizes_comparison

(* The sort of a type left to be inferred. Its level is recorded even
   without sized types: a universe check must not solve it ([fitsIn]). *)
let open_sort e level =
  (match level with
  | Core.VFlex (meta, _) ->
      Session.Ids.replace e.Session.session.open_sorts meta ()
  | _ -> ());
  Core.VUniverse level

(* Whether [meta] is the level of a sort left to be inferred, or stands in
   for one that pruning replaced. *)
let is_open_sort e meta =
  let open_sorts = e.Session.session.open_sorts in
  Session.Ids.mem open_sorts meta
  || Session.Ids.mem open_sorts (Core.meta_birth e.core meta)

(* Whether a universe check must leave the level [meta] to other
   constraints: upstream's sort metavariable, which [leqSort] does not
   solve. Unification can solve a written level made since [first], such
   as the implicit argument of [P : ∀ {a} → Set a → Set a], to the open
   one, where upstream solves the sort to [Set a] instead. The level is
   then the written one. *)
let open_sort_level e ~first meta =
  let core = e.Session.core in
  let rec body level value =
    match Core.force core value with
    | Core.VLam (_, closure) ->
        body (level + 1)
          (Core.instantiate core closure (Core.VRigid (level, [])))
    | value -> value
  in
  let names atom =
    match Core.force core atom with
    | Core.VFlex (other, _) -> other = meta
    | _ -> false
  in
  let written other =
    other <> meta
    && (not (is_open_sort e other))
    &&
    match core.Core.metas.(other).Core.solution with
    | None -> false
    | Some solution -> (
        match body 0 solution with
        | Core.VLevel (_, atoms) ->
            List.exists (fun (atom, _) -> names atom) atoms
        | atom -> names atom)
  in
  let rec written_since other =
    other < Core.meta_count core
    &&
    (Core.tick core;
     written other || written_since (other + 1))
  in
  is_open_sort e meta && not (written_since first)

(* Whether [inferred] is SizeUniv where [expected] is the open sort of a
   type left to be inferred; its level is then settled to zero. *)
let size_sort e ctx inferred expected =
  active e
  &&
  match (Core.force e.Session.core inferred, expected) with
  | ( Core.VSort Core.VSize_universe,
      Core.VSort (Core.VUniverse (Core.VFlex (meta, _) as level)) )
    when Session.Ids.mem e.session.open_sorts meta -> (
      (* The level may already be settled by the sort of the function type
         the binder belongs to, which SizeUniv leaves at its codomain's. *)
      match Core.force e.core level with
      | Core.VFlex _ ->
          Core.equate e.core ctx.Context.level level Core.zero_level;
          true
      | Core.VLevel (0, []) -> true
      | _ -> false)
  | _ -> false

(* Subtyping: [leqType] and the [CmpLeq] comparisons it leads to. A
   comparison that sizes do not decide is an equation. *)
let rec leq_type e ctx token inferred expected =
  let core = e.Session.core in
  match (Core.force core inferred, Core.force core expected) with
  | Core.VSort left, Core.VSort right when Options.cumulativity e.options ->
      Core.constrain_sort_leq core ctx.Context.level left right
  | ( Core.VPi (left, left_domain, left_closure),
      Core.VPi (right, right_domain, right_closure) )
    when left.Core.visibility = right.Core.visibility
         && left.irrelevant = right.irrelevant
         && left.erased = right.erased ->
      leq_type e ctx token right_domain left_domain;
      let inner = Session.bind e ctx "" right right_domain in
      let variable = Core.VRigid (ctx.Context.level, []) in
      leq_type e inner token
        (Core.instantiate core left_closure variable)
        (Core.instantiate core right_closure variable)
  | (Core.VDef (left, left_spine) as a), (Core.VDef (right, right_spine) as b)
    when active e -> (
      match (size_type e a, size_type e b) with
      | Some (Some u), Some (Some v) ->
          compare_sizes e ctx token ~assign:true Leq u v
      | Some (Some _), Some None -> ()
      | Some None, Some (Some u) ->
          compare_sizes e ctx token ~assign:true Eq u (infinity e)
      | _ ->
          let polarities = if left = right then polarities e left else [||] in
          let former =
            match (Core.global core left).Core.definition with
            | Core.Datatype _ | Core.Axiom -> true
            | _ -> false
          in
          if
            left = right && former
            && List.length left_spine = List.length right_spine
            && List.for_all
                 (function Core.EApp _ -> true | Core.EProj _ -> false)
                 left_spine
          then
            leq_arguments e ctx token polarities
              (Core.global core left).Core.type_value
              (Session.arguments_of_spine e left_spine)
              (Session.arguments_of_spine e right_spine)
          else
            Core.equate_types core
              ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
              ctx.level a b [@nontail])
  | a, b ->
      Core.equate_types core
        ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
        ctx.level a b [@nontail]

and leq_arguments e ctx token polarities type_ lefts rights =
  let rec go position type_ lefts rights =
    match (lefts, rights) with
    | [], [] -> ()
    | left :: lefts, right :: rights ->
        let domain =
          match Core.force e.Session.core type_ with
          | Core.VPi (_, domain, _) -> domain
          | _ -> raise (Core.Internal "type former arity")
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
    | _ -> raise (Core.Internal "type former arity")
  in
  go 0 type_ lefts rights

(* Sizes are equal when each is below the other, so [↑ ∞] is [∞] and
   [i ⊔ˢ j] is [j ⊔ˢ i] ([compareSizes CmpEq]). *)
and equal_at e ctx token type_ left right =
  match size_type e type_ with
  | Some _ -> compare_sizes e ctx token ~assign:true Eq left right
  | None -> Core.equate e.Session.core ctx.Context.level left right

and leq_at e ctx token type_ left right =
  match size_type e type_ with
  | Some _ -> compare_sizes e ctx token ~assign:true Leq left right
  | None -> (
      match Core.force e.Session.core type_ with
      | Core.VSort _ -> leq_type e ctx token left right
      | _ -> Core.equate e.core ctx.Context.level left right)

(* [coerceSize]: a size [v] of a size type has type [Size< u] when
   [↑ v ≤ u], whatever its own bound. Only a size the solver understands is
   compared so; another one is judged by its type. *)
let coerce_size e ctx token value inferred expected =
  let fallback () = leq_type e ctx token inferred expected in
  match size_type e expected with
  | None -> fallback ()
  | Some bound -> (
      let value = Lazy.force value in
      if
        List.exists (function Other _ -> true | _ -> false) (max_view e value)
      then fallback ()
      else
        let constraints = !(e.Session.size_constraints) in
        let outright =
          match
            Core.trial ~commit:true e.core (fun () ->
                fallback ();
                if !(e.size_constraints) != constraints then raise Core.Mismatch)
          with
          | Core.Fits -> true
          | Core.Waits | Core.Different ->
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
              match Core.force e.core above with
              | Core.VDef (id, []) when is_builtin e "SIZEINF" id -> done_ ()
              | Core.VDef (id, [ Core.EApp below ])
                when is_builtin e "SIZESUC" id ->
                  let below = Core.force_operand e.Session.core below in
                  compare_sizes e ctx token ~assign:true Leq value below;
                  done_ ()
              | _ ->
                  compare_sizes e ctx token ~assign:true Leq (successor e value)
                    above;
                  done_ ()))

(* Check that a term of type [inferred] can be used at type [expected]
   ([coerce]). [value], when given, is the term. The ordinary configuration
   uses equality. *)
let subtype ?value e ctx token inferred expected =
  let sized = active e in
  if not (sized || Options.cumulativity e.Session.options) then
    Session.unify e ctx token inferred expected
  else (
    Core.set_origin e.Session.core token;
    try
      match value with
      | Some value when sized -> coerce_size e ctx token value inferred expected
      | _ -> leq_type e ctx token inferred expected
    with Core.Mismatch ->
      Session.fail e token
        (Printf.sprintf "%s !=< %s"
           (Session.show e ctx inferred)
           (Session.show e ctx expected)))

(* [boundedSizeMetaHook]: a metavariable of type [Size< u] stands for a size
   below [u]. *)
let bounded_meta e ctx token meta type_ =
  match size_type e type_ with
  | Some (Some above) -> (
      Core.set_origin e.Session.core token;
      try compare_sizes e ctx token ~assign:true Leq (successor e meta) above
      with Core.Mismatch ->
        Session.fail e token
          (Printf.sprintf "%s !=< %s"
             (Session.show e ctx (successor e meta))
             (Session.show e ctx above)))
  | _ -> ()

(* Solving ([Agda.TypeChecking.SizedTypes.Solve]). *)

(* [sizeExpr]: a size the solver understands, and for a metavariable the
   variables it is applied to. *)
let rec solver_expression e value =
  match Core.force e.Session.core value with
  | Core.VDef (id, []) when is_builtin e "SIZEINF" id ->
      Some (Size_solver.Infinity, None)
  | Core.VDef (id, [ Core.EApp inner ]) when is_builtin e "SIZESUC" id -> (
      let inner = Core.force_operand e.Session.core inner in
      match solver_expression e inner with
      | Some (Size_solver.Infinity, _) -> Some (Size_solver.Infinity, None)
      | Some (Size_solver.Rigid (r, n), meta) -> Some (Rigid (r, n + 1), meta)
      | Some (Size_solver.Flex (x, n), meta) -> Some (Flex (x, n + 1), meta)
      | Some (Size_solver.Const n, meta) -> Some (Const (n + 1), meta)
      | None -> None)
  | Core.VRigid (level, []) -> Some (Size_solver.Rigid (level, 0), None)
  | Core.VFlex (meta, spine)
    when List.for_all
           (function Core.EApp _ -> true | Core.EProj _ -> false)
           spine ->
      (* Upstream's metavariables are applied to variables only. agx's can
         also be applied to the values of definitions in scope; the
         solution is assigned by unification all the same. *)
      Some (Size_solver.Flex (meta, 0), Some (meta, spine))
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
  | Core.VFlex (meta, _) -> not (Core.meta_frozen e.Session.core meta)
  | Core.VBlocked (_, _, blocker) ->
      Core.is_undefined blocker
      || (blocker >= 0 && not (Core.meta_frozen e.core blocker))
  | _ -> false

(* A context entry's upper bound may be blocked even under successors. *)
let rec bound_waits e value =
  match Core.force e.Session.core value with
  | Core.VDef (id, [ Core.EApp value ]) when is_builtin e "SIZESUC" id ->
      let value = Core.force_operand e.Session.core value in
      bound_waits e value
  | value -> is_waiting e value

(* [checkSizeVarNeverZero]: a variable [j : Size< (↑^n i)] enforces
   [i ≥ j + 1 - n]. Every variable starts at zero. Scan from the newest
   variable to [target], so all bounds on a variable have been accumulated
   before using it to refine the minimum of an older one. *)
let positive_variable e ctx target =
  let minimum = Array.make (ctx.Context.level - target) 0 in
  let rec inspect level waiting types values =
    if minimum.(0) > 0 then Inhabited
    else if level = target then if waiting then Waiting else Possibly_empty
    else (
      Core.tick e.Session.core;
      match (types, values) with
      | ( type_ :: types,
          { Core.operand_raw = Core.VRigid (variable, []) } :: values )
        when variable = level ->
          let forced = Core.force e.core type_ in
          let waiting =
            match forced with
            | Core.VDef (id, [ Core.EApp upper ]) when is_builtin e "SIZELT" id
              -> (
                let upper = Core.force_operand e.Session.core upper in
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
      | _ -> raise (Core.Internal "size context length"))
  in
  inspect (ctx.level - 1) false ctx.types
    (Core.observed_fields e.Session.core ctx.env)

(* [checkSizeLtSat]: constructing a lambda must not introduce an
   assumption that its bound is strictly positive. This check uses the
   context before the lambda binder is introduced. *)
let domain_inhabitation e ctx domain =
  match Core.force e.Session.core domain with
  | Core.VDef (id, [ Core.EApp upper ]) when is_builtin e "SIZELT" id -> (
      let upper = Core.force_operand e.Session.core upper in
      match Core.force e.core upper with
      | Core.VDef (id, []) when is_builtin e "SIZEINF" id -> Inhabited
      | Core.VDef (id, [ Core.EApp _ ]) when is_builtin e "SIZESUC" id ->
          Inhabited
      | Core.VRigid (level, []) when level >= 0 && level < ctx.Context.level ->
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
            Core.tick e.core;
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
                 [ { Size_solver.left = Rigid (level, 0); cmp = Lt; right } ]
             | _ -> [])
         | None -> []))

let rec drop count list =
  if count <= 0 then list
  else match list with [] -> [] | _ :: rest -> drop (count - 1) rest

let cannot_solve e (c : Session.size_constraint) reason =
  Session.fail e c.Session.size_token
    (Printf.sprintf "Cannot solve size constraints: %s =< %s%s"
       (Session.show e c.size_ctx c.size_left)
       (Session.show e c.size_ctx c.size_right)
       (if reason = "" then "" else " (" ^ reason ^ ")"))

let size_meta e (obligation : Session.obligation) =
  match Core.force e.Session.core obligation.Session.obligation_meta with
  | Core.VFlex (meta, spine)
    when Option.is_some (size_type e obligation.obligation_type) ->
      Some (meta, spine)
  | _ -> None

(* Retry a comparison now that metavariables may be solved; it may wait
   again. *)
let retry e (c : Session.size_constraint) =
  try
    compare_sizes e c.Session.size_ctx c.size_token ~assign:true Leq c.size_left
      c.size_right
  with Core.Mismatch -> cannot_solve e c ""

let check_solved e (c : Session.size_constraint) =
  try
    compare_sizes e c.Session.size_ctx c.size_token ~assign:false Leq
      c.size_left c.size_right
  with Core.Mismatch -> cannot_solve e c ""

(* Give a size metavariable a solution of the solver: ∞, or a variable
   among its arguments plus successors ([assignMeta]). A variable it is not
   applied to makes the solution ∞, as upstream. The solution is installed
   directly: the arguments need not be distinct variables. *)
let assign e (meta, spine) expression =
  if not (Core.meta_solved e.Session.core meta || Core.meta_frozen e.core meta)
  then
    let arguments = List.rev spine in
    let count = List.length arguments in
    let position level =
      let rec find index = function
        | [] -> None
        | Core.EApp value :: rest -> (
            let value = Core.force_operand e.Session.core value in
            match Core.force e.core value with
            | Core.VRigid (found, []) when found = level -> Some index
            | _ -> find (index + 1) rest)
        | Core.EProj _ :: rest -> find (index + 1) rest
      in
      find 0 arguments
    in
    let rec successors n term =
      if n <= 0 then term
      else
        match Session.builtin e "SIZESUC" with
        | Some id -> successors (n - 1) (Core.App (Core.Def id, term))
        | None -> raise (Core.Internal "SIZESUC")
    in
    let infinite =
      match Session.builtin e "SIZEINF" with
      | Some id -> Core.Def id
      | None -> raise (Core.Internal "SIZEINF")
    in
    let body =
      match expression with
      | Size_solver.Rigid (level, n) -> (
          match position level with
          | Some index -> successors n (Core.Var (count - 1 - index))
          | None -> infinite)
      | _ -> infinite
    in
    let rec wrap count term =
      if count = 0 then term
      else wrap (count - 1) (Core.Lam (Core.explicit "x", term))
    in
    Core.set_solution e.core meta (Core.eval e.core [] (wrap count body))

(* At a top-level signature Agda defaults unconstrained sizes before
   checking clauses. Local definitions can still learn their sizes from
   the enclosing clause. Leave pending comparisons for the solver. *)
let default_signature e mark =
  if active e && e.Session.nesting = 0 && Core.postponed e.core = [] then
    List.iter
      (fun obligation ->
        match Core.force e.core obligation.Session.obligation_meta with
        | Core.VFlex (meta, spine)
          when meta >= mark
               && size_type e obligation.obligation_type = Some None
               && List.for_all
                    (function Core.EApp _ -> true | Core.EProj _ -> false)
                    spine
               && not (constrained e meta) ->
            assign e (meta, spine) Size_solver.Infinity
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
              let solver = { Size_solver.left; cmp = Le; right } in
              if not (Size_solver.consistent solver) then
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
            Size_solver.solve ~hypotheses:(hypotheses e longest)
              (List.map (fun (_, solver, _) -> solver) members)
          with Size_solver.Resource_exhausted ->
            raise (Core.Resource_exhausted Core.Steps)
        with
        | Error reason ->
            let c, _, _ = List.hd members in
            cannot_solve e c reason
        | Ok solution ->
            List.iter
              (fun (meta, expression) ->
                match expression with
                | Size_solver.Infinity | Rigid _ ->
                    assign e (meta, List.assoc meta spines) expression
                | Const _ | Flex _ ->
                    let c, _, _ = List.hd members in
                    cannot_solve e c "no size solves it")
              solution;
            constrained := ids @ !constrained;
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
                then assign e meta Size_solver.Infinity
              in
              List.iter default_meta spines;
              List.iter
                (fun (_, _, metas) -> List.iter default_meta metas)
                uncastable);
            if List.for_all (Core.meta_solved e.core) ids then
              List.iter (fun (c, _, _) -> check_solved e c) members
            else List.iter (fun (c, _, _) -> retry e c) members;
            List.iter (fun (c, _, _) -> retry e c) uncastable)
      (List.rev !clusters);
    (* Constraints outside the solver's format are compared again. *)
    List.iter (function c, None -> retry e c | _, Some _ -> ()) converted;
    List.iter
      (fun obligation ->
        match size_meta e obligation with
        | Some (meta, spine)
          when (default || due meta)
               && (not (List.mem meta !constrained))
               && not (Core.meta_frozen e.core meta) ->
            assign e (meta, spine) Size_solver.Infinity
        | _ -> ())
      e.obligations)
