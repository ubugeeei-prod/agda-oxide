(* Sized types as Agda 2.8.0 checks them (Agda.TypeChecking.SizedTypes,
   .Polarity, and the size cases of .Conversion). Sizes are postulates, so
   evaluation never computes with them; they are related only here, by
   comparisons that may wait for metavariables and by the solver of
   [Size_solver]. Comments name the upstream function each definition
   follows. *)

let active e = Options.sized_types e.Session.options

let is_builtin e name id =
  match Session.builtin e name with Some found -> found = id | None -> false

(* [isSizeType]: [Some None] for [Size], [Some (Some u)] for [Size< u]. *)
let size_type e value =
  if not (active e) then None
  else
    match Core.force e.Session.core value with
    | Core.VDef (id, []) when is_builtin e "SIZE" id -> Some None
    | Core.VDef (id, [ Core.EApp bound ]) when is_builtin e "SIZELT" id ->
        let bound = Core.force_operand e.Session.core bound in
        Some (Some bound)
    | _ -> None

(* Recognize only a variable below a chain of builtin size successors. *)
let rec size_index e = function
  | Core.App (Core.Def suc, inner) when is_builtin e "SIZESUC" suc ->
      Core.tick e.Session.core;
      size_index e inner
  | Core.Var index -> Some index
  | _ -> None

let infinity e =
  match Session.builtin e "SIZEINF" with
  | Some id -> Core.VDef (id, [])
  | None -> raise (Core.Internal "SIZEINF")

let successor e value =
  match Session.builtin e "SIZESUC" with
  | Some id -> Core.VDef (id, [ Core.EApp { Core.operand_raw = value } ])
  | None -> raise (Core.Internal "SIZESUC")

let rec successors e count value =
  if count <= 0 then value else successors e (count - 1) (successor e value)

(* The deep size view: [∞], a variable or a metavariable plus an offset, or
   any other size, whose successors stay in it. *)
type view =
  | Infinite
  | Variable of int * int
  | Meta_size of int * Core.spine * int
  | Other of Core.value

let view_successor e = function
  | Infinite -> Infinite
  | Variable (level, n) -> Variable (level, n + 1)
  | Meta_size (meta, spine, n) -> Meta_size (meta, spine, n + 1)
  | Other value -> Other (successor e value)

let unview e = function
  | Infinite -> infinity e
  | Variable (level, n) -> successors e n (Core.VRigid (level, []))
  | Meta_size (meta, spine, n) -> successors e n (Core.VFlex (meta, spine))
  | Other value -> value

(* [sizeViewComparable] and [maxViewCons]: a maximum keeps only the views
   that no other view of it is known to be above. *)
let comparable left right =
  match (left, right) with
  | Infinite, _ -> `Above
  | _, Infinite -> `Below
  | Variable (x, n), Variable (y, m) when x = y ->
      if n >= m then `Above else `Below
  | _ -> `Incomparable

let max_cons view views =
  match (view, views) with
  | _, Infinite :: _ | Infinite, _ -> [ Infinite ]
  | view, views -> (
      let rec go = function
        | [] -> `Incomparable
        | w :: rest -> (
            match comparable view w with
            | `Incomparable -> (
                match go rest with
                | `Incomparable -> `Incomparable
                | `Above rest -> `Above (w :: rest)
                | `Below -> `Below)
            | `Above -> `Above rest
            | `Below -> `Below)
      in
      match go views with
      | `Incomparable -> view :: views
      | `Above rest -> view :: rest
      | `Below -> views)

let max_max left right =
  match (left, right) with
  | Infinite :: _, _ | _, Infinite :: _ -> [ Infinite ]
  | _ -> List.fold_right max_cons left right

(* [sizeMaxView]. *)
let rec max_view e value =
  Core.tick e.Session.core;
  match Core.force e.core value with
  | Core.VDef (id, []) when is_builtin e "SIZEINF" id -> [ Infinite ]
  | Core.VDef (id, [ Core.EApp inner ]) when is_builtin e "SIZESUC" id ->
      let inner = Core.force_operand e.Session.core inner in
      List.map (view_successor e) (max_view e inner)
  | Core.VDef (id, [ Core.EApp second; Core.EApp first ])
    when is_builtin e "SIZEMAX" id ->
      let second = Core.force_operand e.Session.core second in
      let first = Core.force_operand e.Session.core first in
      max_max (max_view e first) (max_view e second)
  | Core.VRigid (level, []) -> [ Variable (level, 0) ]
  | Core.VFlex (meta, spine) -> [ Meta_size (meta, spine, 0) ]
  | other -> [ Other other ]

let unview_max e views =
  match List.rev views with
  | [] -> raise (Core.Internal "empty size maximum")
  | last :: rest -> (
      match Session.builtin e "SIZEMAX" with
      | Some id ->
          List.fold_left
            (fun right left ->
              Core.VDef
                ( id,
                  [
                    Core.EApp { Core.operand_raw = right };
                    Core.EApp { Core.operand_raw = unview e left };
                  ] ))
            (unview e last) rest
      | None -> raise (Core.Internal "SIZEMAX"))

(* [removeSucs]. *)
let remove_successors left right =
  let offset = function
    | Infinite -> None
    | Variable (_, n) | Meta_size (_, _, n) -> Some n
    | Other _ -> Some 0
  in
  let k =
    match (offset left, offset right) with
    | Some n, Some m -> min n m
    | Some n, None | None, Some n -> n
    | None, None -> 0
  in
  let pred = function
    | Variable (level, n) -> Variable (level, n - k)
    | Meta_size (meta, spine, n) -> Meta_size (meta, spine, n - k)
    | view -> view
  in
  (pred left, pred right)

(* [isBounded]: the bound [u] of a variable of type [Size< u]. *)
let bound e ctx level =
  if level >= ctx.Context.level then None
  else
    match size_type e (Context.slot_type ctx level) with
    | Some bound -> bound
    | None -> None

(* [oldSizeExpr], for [trivial]: a variable or a metavariable applied to
   variables, plus an offset. *)
let rec old_size_expression e value =
  match Core.force e.Session.core value with
  | Core.VDef (id, [ Core.EApp inner ]) when is_builtin e "SIZESUC" id ->
      let inner = Core.force_operand e.Session.core inner in
      Option.map (fun (head, n) -> (head, n + 1)) (old_size_expression e inner)
  | Core.VRigid (level, []) -> Some (`Rigid level, 0)
  | Core.VFlex (meta, spine) ->
      let variables =
        List.map
          (function
            | Core.EApp value -> (
                let value = Core.force_operand e.Session.core value in
                match Core.force e.core value with
                | Core.VRigid (level, []) -> Some level
                | _ -> None)
            | Core.EProj _ -> None)
          spine
      in
      if List.for_all Option.is_some variables then
        let variables = List.map Option.get variables in
        if
          List.length (List.sort_uniq compare variables) = List.length variables
        then Some (`Meta (meta, variables), 0)
        else None
      else None
  | _ -> None

let trivial e left right =
  match (old_size_expression e left, old_size_expression e right) with
  | Some (a, n), Some (b, m) -> a = b && n <= m
  | _ -> false

type comparison = Leq | Eq

(* Compare two sizes ([compareSizes]). With [assign], a comparison that
   needs metavariables is postponed and an equation may solve them; without
   it, as when alternatives are tried, either fails with [Mismatch]. *)
let rec compare_sizes e ctx token ~assign cmp left right =
  compare_max_views e ctx token ~assign cmp (max_view e left) (max_view e right)

and compare_max_views e ctx token ~assign cmp us vs =
  match (cmp, us, vs) with
  | Leq, _, Infinite :: _ -> ()
  | cmp, [ u ], [ v ] -> compare_views e ctx token ~assign cmp u v
  | Leq, us, [ v ] ->
      List.iter (fun u -> compare_views e ctx token ~assign Leq u v) us
  | Leq, us, vs -> List.iter (fun u -> below_max e ctx token ~assign u vs) us
  | Eq, us, vs ->
      compare_max_views e ctx token ~assign Leq us vs;
      compare_max_views e ctx token ~assign Leq vs us

(* [compareBelowMax]: some alternative must hold without solving anything;
   otherwise the comparison waits as a whole. *)
and below_max e ctx token ~assign u vs =
  let holds v =
    match compare_views e ctx token ~assign:false Leq u v with
    | () -> true
    | exception Core.Mismatch -> false
  in
  if not (List.exists holds vs) then
    give_up e ctx token ~assign (unview e u) (unview_max e vs)

and compare_views e ctx token ~assign cmp left right =
  let left, right = remove_successors left right in
  let continue () =
    let u = unview e left and v = unview e right in
    if assign then Core.equate e.Session.core ctx.Context.level u v
    else if not (Core.convertible e.core ctx.level u v) then raise Core.Mismatch
  in
  match (cmp, left, right) with
  | Leq, _, Infinite -> ()
  | Eq, Infinite, Infinite -> ()
  | Eq, Variable _, Infinite -> raise Core.Mismatch
  | _, Infinite, Variable _ -> raise Core.Mismatch
  | _, Infinite, _ -> continue ()
  | Leq, Variable (i, n), Variable (j, m) when i = j ->
      if n > m then raise Core.Mismatch
  | Leq, Variable (i, n), Variable (_, _) -> (
      match bound e ctx i with
      | None -> raise Core.Mismatch
      | Some above ->
          (* [i < above], so in the worst case [i + 1 = above]. *)
          let v = unview e right in
          if n > 0 then
            compare_sizes e ctx token ~assign Leq (successors e (n - 1) above) v
          else compare_sizes e ctx token ~assign Leq above (successor e v))
  | Leq, _, _ ->
      let u = unview e left and v = unview e right in
      if not (trivial e u v) then give_up e ctx token ~assign u v
  | Eq, _, _ -> continue ()

(* [giveUp]. *)
and give_up e ctx token ~assign left right =
  if not assign then raise Core.Mismatch;
  e.Session.size_constraints :=
    {
      Session.size_ctx = ctx;
      Session.size_left = left;
      Session.size_right = right;
      Session.size_token = token;
    }
    :: !(e.size_constraints)

(* Polarities ([Agda.TypeChecking.Polarity]). agx gives a polarity other than
   [Invariant] only to arguments of type [Size]: a parameter by its
   occurrences in the constructors, as upstream's positivity checker does,
   and the first index of a sized datatype by [sizePolarity]. Upstream also
   relates other arguments, such as the element type of a list, by their
   polarity; agx compares those for equality, which accepts less. *)

let meet left right =
  match (left, right) with
  | Session.Nonvariant, p | p, Session.Nonvariant -> p
  | Session.Invariant, _ | _, Session.Invariant -> Session.Invariant
  | Session.Covariant, Session.Covariant -> Session.Covariant
  | Session.Contravariant, Session.Contravariant -> Session.Contravariant
  | _ -> Session.Invariant

let compose outer inner =
  match (outer, inner) with
  | Session.Nonvariant, _ | _, Session.Nonvariant -> Session.Nonvariant
  | Session.Invariant, _ | _, Session.Invariant -> Session.Invariant
  | Session.Covariant, p -> p
  | Session.Contravariant, Session.Covariant -> Session.Contravariant
  | Session.Contravariant, Session.Contravariant -> Session.Covariant

let flip = function
  | Session.Covariant -> Session.Contravariant
  | Session.Contravariant -> Session.Covariant
  | p -> p

(* The polarity of the variable with de Bruijn index [index] in [term], in a
   position of polarity [current]. [of_head] gives the polarities of a
   definition's arguments. *)
let rec occurrence ~of_head index current term =
  match term with
  | Core.Var found -> if found = index then current else Session.Nonvariant
  | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _ -> Session.Nonvariant
  | Core.Pi (_, domain, codomain) ->
      meet
        (occurrence ~of_head index (flip current) domain)
        (occurrence ~of_head (index + 1) current codomain)
  | Core.Lam (_, body) -> occurrence ~of_head (index + 1) current body
  | Core.App _ -> (
      let head, arguments = Core.spine_view [] term in
      let invariant argument =
        if Core.free_in index argument then Session.Invariant
        else Session.Nonvariant
      in
      match head with
      | Core.Var found ->
          List.fold_left
            (fun found argument -> meet found (invariant argument))
            (if found = index then current else Session.Nonvariant)
            arguments
      | Core.Def id ->
          let polarities = of_head id in
          List.fold_left meet Session.Nonvariant
            (List.mapi
               (fun position argument ->
                 let p =
                   if position < Array.length polarities then
                     polarities.(position)
                   else Session.Invariant
                 in
                 match p with
                 | Session.Invariant -> invariant argument
                 | p -> occurrence ~of_head index (compose current p) argument)
               arguments)
      | _ ->
          List.fold_left
            (fun found argument -> meet found (invariant argument))
            (invariant head) arguments)
  | Core.Proj (record, _, _) ->
      if Core.free_in index record then Session.Invariant
      else Session.Nonvariant
  | Core.Sort _ ->
      if Core.free_in index term then Session.Invariant else Session.Nonvariant

let rec telescope count term =
  match term with
  | Core.Pi (binder, domain, codomain) when count > 0 ->
      let rest, target = telescope (count - 1) codomain in
      ((binder, domain) :: rest, target)
  | _ -> ([], term)

let rec full_telescope term =
  match term with
  | Core.Pi (binder, domain, codomain) ->
      let rest, target = full_telescope codomain in
      ((binder, domain) :: rest, target)
  | _ -> ([], term)

(* Whether a type term is [Size] itself, or [Size< u]. *)
let is_size_term e = function
  | Core.Def id -> is_builtin e "SIZE" id
  | _ -> false

let is_size_lt_term e = function
  | Core.App (Core.Def id, _) -> is_builtin e "SIZELT" id
  | _ -> false

let rec polarities e id =
  match Session.Ids.find_opt e.Session.session.polarities id with
  | Some known -> known
  | None -> (
      match Session.datatype_of e id with
      | Some info when info.Core.defined && active e ->
          (* A type met again while its polarities are computed, through
             another type of its mutual block, counts as invariant. *)
          Session.Ids.replace e.session.polarities id [||];
          let computed = compute e id info in
          Session.Ids.replace e.session.polarities id computed;
          computed
      | _ -> [||])

and builtin_polarities e id =
  if is_builtin e "SIZELT" id || is_builtin e "SIZESUC" id then
    Some [| Session.Covariant |]
  else if is_builtin e "SIZEMAX" id then
    Some [| Session.Covariant; Session.Covariant |]
  else None

and compute e id (info : Core.datatype) =
  (* As in Agda's [dependentPolarity], instantiate solved metas before
     checking both the size domains and their uses in later binders.
     In [data D i], a constructor field can be what fixes [i : Size]. *)
  let type_ =
    Core.instantiate_solved e.Session.core 0 (Core.global e.core id).Core.type_
  in
  let arguments, target = full_telescope type_ in
  let count = List.length arguments in
  let parameters = info.Core.parameters in
  (* Assume the most permissive polarities for the type itself and refine
     until nothing changes, as the occurrence analysis reaches a fixed
     point. *)
  let current = Array.make count Session.Nonvariant in
  let of_head self head =
    if head = id then self
    else
      match builtin_polarities e head with
      | Some known -> known
      | None -> polarities e head
  in
  let constructor_fields constructor =
    full_telescope
      (snd (telescope parameters (Core.global e.core constructor).Core.type_))
  in
  (* The occurrences of parameter [k] in the fields of every constructor. *)
  let parameter_polarity self k =
    Array.fold_left
      (fun found constructor ->
        let fields, _ = constructor_fields constructor in
        let _, polarity =
          List.fold_left
            (fun (depth, found) (_, domain) ->
              (* Parameter [k] is de Bruijn index [parameters - 1 - k] at the
                 start of the fields, one more under each field. *)
              let index = parameters - 1 - k + depth in
              ( depth + 1,
                meet found
                  (occurrence ~of_head:(of_head self) index Session.Covariant
                     domain) ))
            (0, Session.Nonvariant) fields
        in
        meet found polarity)
      Session.Nonvariant info.constructors
  in
  (* Whether variable [k] of the type's telescope is used in a later part
     of the telescope whose own argument is used ([dependentPolarity],
     which ignores nonvariant arguments). *)
  let used_later k =
    let rec go position = function
      | [] -> false
      | (_, domain) :: rest ->
          position > k
          && current.(position) <> Session.Nonvariant
          && Core.free_in (position - k - 1) domain
          || go (position + 1) rest
    in
    go 0 arguments || Core.free_in (count - 1 - k) target
  in
  let rec iterate () =
    let next = Array.copy current in
    List.iteri
      (fun k (_, domain) ->
        if k < parameters then
          next.(k) <-
            (if not (is_size_term e domain || is_size_lt_term e domain) then
               Session.Invariant
             else if used_later k then Session.Invariant
             else parameter_polarity current k)
        else next.(k) <- Session.Invariant)
      arguments;
    if next <> current then (
      Array.blit next 0 current 0 count;
      iterate ())
  in
  iterate ();
  (if info.indices > 0 && not info.record then
     match List.nth_opt arguments parameters with
     | Some (_, domain) when is_size_term e domain ->
         let candidate = Array.copy current in
         candidate.(parameters) <- Session.Covariant;
         if
           Array.for_all
             (size_constructor e id info candidate)
             info.constructors
         then current.(parameters) <- Session.Covariant
     | _ -> ());
  current

(* When checking a field of a sized constructor, a strictly positive
   parameter can carry the recursive type. A dependent parameter still
   requires equality. Never change the cached comparison polarities. *)
and field_polarities e head =
  let known = polarities e head in
  let global = Core.global e.Session.core head in
  match
    (global.Core.definition, Session.Ids.find_opt e.session.occurrences head)
  with
  | Core.Datatype other, Some occurrences
    when (not global.sealed) && other.Core.defined && other.parameters > 0
         && Array.length known >= other.parameters ->
      let result = Array.copy known in
      let rec type_parameter = function
        | Core.Pi (_, _, body) -> type_parameter body
        | Core.Sort _ -> true
        | _ -> false
      in
      let rec visit position = function
        | Core.Pi (_, domain, rest) when position < other.parameters ->
            Core.tick e.core;
            if
              position < Array.length occurrences
              && (match occurrences.(position) with
                 | Session.Strict_pos | Session.Guard_pos -> true
                 | _ -> false)
              && type_parameter domain
              && not (Core.free_in 0 rest)
            then result.(position) <- Session.Covariant;
            visit (position + 1) rest
        | _ -> ()
      in
      visit 0 (Core.instantiate_solved e.core 0 global.type_);
      result
  | _ -> known

(* [sizePolarity]: a constructor of a sized datatype takes a size [j] such
   that its target's size index is [j] plus successors, [j] occurs nowhere
   else in the target, and only covariantly in the later fields. *)
and size_constructor e id (info : Core.datatype) candidate constructor =
  let parameters = info.Core.parameters in
  let rest =
    snd
      (telescope parameters (Core.global e.Session.core constructor).Core.type_)
  in
  let fields, target = full_telescope rest in
  let count = List.length fields in
  let of_head head =
    if head = id then candidate
    else
      match builtin_polarities e head with
      | Some known -> known
      | None -> field_polarities e head
  in
  let _, target_arguments = Core.spine_view [] target in
  let index_argument = List.nth_opt target_arguments parameters in
  let others =
    List.filteri (fun position _ -> position <> parameters) target_arguments
  in
  let rec check position = function
    | [] -> false
    | (_, domain) :: later ->
        let continue () = check (position + 1) later in
        if not (is_size_term e domain) then continue ()
        else
          (* The field is de Bruijn index [count - 1 - position] in the
             target. *)
          let index = count - 1 - position in
          let linear =
            match Option.bind index_argument (size_index e) with
            | Some found when found = index ->
                not (List.exists (Core.free_in index) others)
            | _ -> false
          in
          if not linear then continue ()
          else
            let _, covariant =
              List.fold_left
                (fun (depth, ok) (_, domain) ->
                  let p = occurrence ~of_head depth Session.Covariant domain in
                  ( depth + 1,
                    ok && (p = Session.Nonvariant || p = Session.Covariant) ))
                (0, true) later
            in
            covariant || continue ()
  in
  check 0 fields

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
