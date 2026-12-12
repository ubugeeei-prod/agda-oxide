(* Sized types as Agda 2.8.0 checks them (Agda.TypeChecking.SizedTypes,
   .Polarity, and the size cases of .Conversion). Sizes are postulates, so
   evaluation never computes with them; they are related only here, by
   comparisons that may wait for metavariables and by the solver of
   [Size_solver]. Comments name the upstream function each definition
   follows. *)

open Core
open Context
open Session

let active e = Options.sized_types e.options

let is_builtin e name id =
  match builtin e name with Some found -> found = id | None -> false

(* [isSizeType]: [Some None] for [Size], [Some (Some u)] for [Size< u]. *)
let size_type e value =
  if not (active e) then None
  else
    match Core.force e.core value with
    | VDef (id, []) when is_builtin e "SIZE" id -> Some None
    | VDef (id, [ EApp bound ]) when is_builtin e "SIZELT" id ->
        Some (Some bound)
    | _ -> None

(* Recognize only a variable below a chain of builtin size successors. *)
let rec size_index e = function
  | App (Def suc, inner) when is_builtin e "SIZESUC" suc ->
      Core.tick e.core;
      size_index e inner
  | Var index -> Some index
  | _ -> None

let infinity e =
  match builtin e "SIZEINF" with
  | Some id -> VDef (id, [])
  | None -> raise (Internal "SIZEINF")

let successor e value =
  match builtin e "SIZESUC" with
  | Some id -> VDef (id, [ EApp value ])
  | None -> raise (Internal "SIZESUC")

let rec successors e count value =
  if count <= 0 then value else successors e (count - 1) (successor e value)

(* The deep size view: [∞], a variable or a metavariable plus an offset, or
   any other size, whose successors stay in it. *)
type view =
  | Infinite
  | Variable of int * int
  | Meta_size of int * spine * int
  | Other of value

let view_successor e = function
  | Infinite -> Infinite
  | Variable (level, n) -> Variable (level, n + 1)
  | Meta_size (meta, spine, n) -> Meta_size (meta, spine, n + 1)
  | Other value -> Other (successor e value)

let unview e = function
  | Infinite -> infinity e
  | Variable (level, n) -> successors e n (VRigid (level, []))
  | Meta_size (meta, spine, n) -> successors e n (VFlex (meta, spine))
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
  Core.tick e.core;
  match Core.force e.core value with
  | VDef (id, []) when is_builtin e "SIZEINF" id -> [ Infinite ]
  | VDef (id, [ EApp inner ]) when is_builtin e "SIZESUC" id ->
      List.map (view_successor e) (max_view e inner)
  | VDef (id, [ EApp second; EApp first ]) when is_builtin e "SIZEMAX" id ->
      max_max (max_view e first) (max_view e second)
  | VRigid (level, []) -> [ Variable (level, 0) ]
  | VFlex (meta, spine) -> [ Meta_size (meta, spine, 0) ]
  | other -> [ Other other ]

let unview_max e views =
  match List.rev views with
  | [] -> raise (Internal "empty size maximum")
  | last :: rest -> (
      match builtin e "SIZEMAX" with
      | Some id ->
          List.fold_left
            (fun right left -> VDef (id, [ EApp right; EApp (unview e left) ]))
            (unview e last) rest
      | None -> raise (Internal "SIZEMAX"))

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
  if level >= ctx.level then None
  else
    match size_type e (slot_type ctx level) with
    | Some bound -> bound
    | None -> None

(* [oldSizeExpr], for [trivial]: a variable or a metavariable applied to
   variables, plus an offset. *)
let rec old_size_expression e value =
  match Core.force e.core value with
  | VDef (id, [ EApp inner ]) when is_builtin e "SIZESUC" id ->
      Option.map (fun (head, n) -> (head, n + 1)) (old_size_expression e inner)
  | VRigid (level, []) -> Some (`Rigid level, 0)
  | VFlex (meta, spine) ->
      let variables =
        List.map
          (function
            | EApp value -> (
                match Core.force e.core value with
                | VRigid (level, []) -> Some level
                | _ -> None)
            | EProj _ -> None)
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
    | exception Mismatch -> false
  in
  if not (List.exists holds vs) then
    give_up e ctx token ~assign (unview e u) (unview_max e vs)

and compare_views e ctx token ~assign cmp left right =
  let left, right = remove_successors left right in
  let continue () =
    let u = unview e left and v = unview e right in
    if assign then Core.equate e.core ctx.level u v
    else if not (Core.convertible e.core ctx.level u v) then raise Mismatch
  in
  match (cmp, left, right) with
  | Leq, _, Infinite -> ()
  | Eq, Infinite, Infinite -> ()
  | Eq, Variable _, Infinite -> raise Mismatch
  | _, Infinite, Variable _ -> raise Mismatch
  | _, Infinite, _ -> continue ()
  | Leq, Variable (i, n), Variable (j, m) when i = j ->
      if n > m then raise Mismatch
  | Leq, Variable (i, n), Variable (_, _) -> (
      match bound e ctx i with
      | None -> raise Mismatch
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
  if not assign then raise Mismatch;
  e.size_constraints :=
    { size_ctx = ctx; size_left = left; size_right = right; size_token = token }
    :: !(e.size_constraints)

(* Polarities ([Agda.TypeChecking.Polarity]). agx gives a polarity other than
   [Invariant] only to arguments of type [Size]: a parameter by its
   occurrences in the constructors, as upstream's positivity checker does,
   and the first index of a sized datatype by [sizePolarity]. Upstream also
   relates other arguments, such as the element type of a list, by their
   polarity; agx compares those for equality, which accepts less. *)

let meet left right =
  match (left, right) with
  | Nonvariant, p | p, Nonvariant -> p
  | Invariant, _ | _, Invariant -> Invariant
  | Covariant, Covariant -> Covariant
  | Contravariant, Contravariant -> Contravariant
  | _ -> Invariant

let compose outer inner =
  match (outer, inner) with
  | Nonvariant, _ | _, Nonvariant -> Nonvariant
  | Invariant, _ | _, Invariant -> Invariant
  | Covariant, p -> p
  | Contravariant, Covariant -> Contravariant
  | Contravariant, Contravariant -> Covariant

let flip = function
  | Covariant -> Contravariant
  | Contravariant -> Covariant
  | p -> p

(* The polarity of the variable with de Bruijn index [index] in [term], in a
   position of polarity [current]. [of_head] gives the polarities of a
   definition's arguments. *)
let rec occurrence ~of_head index current term =
  match term with
  | Var found -> if found = index then current else Nonvariant
  | Def _ | Con _ | Meta _ | Lit _ -> Nonvariant
  | Pi (_, domain, codomain) ->
      meet
        (occurrence ~of_head index (flip current) domain)
        (occurrence ~of_head (index + 1) current codomain)
  | Lam (_, body) -> occurrence ~of_head (index + 1) current body
  | App _ -> (
      let head, arguments = Core.spine_view [] term in
      let invariant argument =
        if Core.free_in index argument then Invariant else Nonvariant
      in
      match head with
      | Var found ->
          List.fold_left
            (fun found argument -> meet found (invariant argument))
            (if found = index then current else Nonvariant)
            arguments
      | Def id ->
          let polarities = of_head id in
          List.fold_left meet Nonvariant
            (List.mapi
               (fun position argument ->
                 let p =
                   if position < Array.length polarities then
                     polarities.(position)
                   else Invariant
                 in
                 match p with
                 | Invariant -> invariant argument
                 | p -> occurrence ~of_head index (compose current p) argument)
               arguments)
      | _ ->
          List.fold_left
            (fun found argument -> meet found (invariant argument))
            (invariant head) arguments)
  | Proj (record, _, _) ->
      if Core.free_in index record then Invariant else Nonvariant
  | Sort _ -> if Core.free_in index term then Invariant else Nonvariant

let rec telescope count term =
  match term with
  | Pi (binder, domain, codomain) when count > 0 ->
      let rest, target = telescope (count - 1) codomain in
      ((binder, domain) :: rest, target)
  | _ -> ([], term)

let rec full_telescope term =
  match term with
  | Pi (binder, domain, codomain) ->
      let rest, target = full_telescope codomain in
      ((binder, domain) :: rest, target)
  | _ -> ([], term)

(* Whether a type term is [Size] itself, or [Size< u]. *)
let is_size_term e = function Def id -> is_builtin e "SIZE" id | _ -> false

let is_size_lt_term e = function
  | App (Def id, _) -> is_builtin e "SIZELT" id
  | _ -> false

let rec polarities e id =
  match Ids.find_opt e.session.polarities id with
  | Some known -> known
  | None -> (
      match datatype_of e id with
      | Some info when info.defined && active e ->
          (* A type met again while its polarities are computed, through
             another type of its mutual block, counts as invariant. *)
          Ids.replace e.session.polarities id [||];
          let computed = compute e id info in
          Ids.replace e.session.polarities id computed;
          computed
      | _ -> [||])

and builtin_polarities e id =
  if is_builtin e "SIZELT" id || is_builtin e "SIZESUC" id then
    Some [| Covariant |]
  else if is_builtin e "SIZEMAX" id then Some [| Covariant; Covariant |]
  else None

and compute e id (info : datatype) =
  (* As in Agda's [dependentPolarity], instantiate solved metas before
     checking both the size domains and their uses in later binders.
     In [data D i], a constructor field can be what fixes [i : Size]. *)
  let type_ = Core.instantiate_solved e.core 0 (Core.global e.core id).type_ in
  let arguments, target = full_telescope type_ in
  let count = List.length arguments in
  let parameters = info.parameters in
  (* Assume the most permissive polarities for the type itself and refine
     until nothing changes, as the occurrence analysis reaches a fixed
     point. *)
  let current = Array.make count Nonvariant in
  let of_head self head =
    if head = id then self
    else
      match builtin_polarities e head with
      | Some known -> known
      | None -> polarities e head
  in
  let constructor_fields constructor =
    full_telescope
      (snd (telescope parameters (Core.global e.core constructor).type_))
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
                  (occurrence ~of_head:(of_head self) index Covariant domain) ))
            (0, Nonvariant) fields
        in
        meet found polarity)
      Nonvariant info.constructors
  in
  (* Whether variable [k] of the type's telescope is used in a later part
     of the telescope whose own argument is used ([dependentPolarity],
     which ignores nonvariant arguments). *)
  let used_later k =
    let rec go position = function
      | [] -> false
      | (_, domain) :: rest ->
          position > k
          && current.(position) <> Nonvariant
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
               Invariant
             else if used_later k then Invariant
             else parameter_polarity current k)
        else next.(k) <- Invariant)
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
         candidate.(parameters) <- Covariant;
         if
           Array.for_all
             (size_constructor e id info candidate)
             info.constructors
         then current.(parameters) <- Covariant
     | _ -> ());
  current

(* When checking a field of a sized constructor, a strictly positive
   parameter can carry the recursive type. A dependent parameter still
   requires equality. Never change the cached comparison polarities. *)
and field_polarities e head =
  let known = polarities e head in
  let global = Core.global e.core head in
  match (global.definition, Ids.find_opt e.session.occurrences head) with
  | Datatype other, Some occurrences
    when (not global.sealed) && other.defined && other.parameters > 0
         && Array.length known >= other.parameters ->
      let result = Array.copy known in
      let rec type_parameter = function
        | Pi (_, _, body) -> type_parameter body
        | Sort _ -> true
        | _ -> false
      in
      let rec visit position = function
        | Pi (_, domain, rest) when position < other.parameters ->
            Core.tick e.core;
            if
              position < Array.length occurrences
              && (match occurrences.(position) with
                 | Strict_pos | Guard_pos -> true
                 | _ -> false)
              && type_parameter domain
              && not (Core.free_in 0 rest)
            then result.(position) <- Covariant;
            visit (position + 1) rest
        | _ -> ()
      in
      visit 0 (Core.instantiate_solved e.core 0 global.type_);
      result
  | _ -> known

(* [sizePolarity]: a constructor of a sized datatype takes a size [j] such
   that its target's size index is [j] plus successors, [j] occurs nowhere
   else in the target, and only covariantly in the later fields. *)
and size_constructor e id (info : datatype) candidate constructor =
  let parameters = info.parameters in
  let rest =
    snd (telescope parameters (Core.global e.core constructor).type_)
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
                  let p = occurrence ~of_head depth Covariant domain in
                  (depth + 1, ok && (p = Nonvariant || p = Covariant)))
                (0, true) later
            in
            covariant || continue ()
  in
  check 0 fields

(* The sort of a type left to be inferred. *)
let open_sort e level =
  (match level with
  | VFlex (meta, _) when active e -> Ids.replace e.session.open_sorts meta ()
  | _ -> ());
  VUniverse level

(* Whether [inferred] is SizeUniv where [expected] is the open sort of a
   type left to be inferred; its level is then settled to zero. *)
let size_sort e ctx inferred expected =
  active e
  &&
  match (Core.force e.core inferred, expected) with
  | VSort VSize_universe, VSort (VUniverse (VFlex (meta, _) as level))
    when Ids.mem e.session.open_sorts meta -> (
      (* The level may already be settled by the sort of the function type
         the binder belongs to, which SizeUniv leaves at its codomain's. *)
      match Core.force e.core level with
      | VFlex _ ->
          Core.equate e.core ctx.level level Core.zero_level;
          true
      | VLevel (0, []) -> true
      | _ -> false)
  | _ -> false

(* Subtyping: [leqType] and the [CmpLeq] comparisons it leads to. A
   comparison that sizes do not decide is an equation. *)
let rec leq_type e ctx token inferred expected =
  let core = e.core in
  match (Core.force core inferred, Core.force core expected) with
  | ( VPi (left, left_domain, left_closure),
      VPi (right, right_domain, right_closure) )
    when left.visibility = right.visibility
         && left.irrelevant = right.irrelevant ->
      leq_type e ctx token right_domain left_domain;
      let inner = bind e ctx "" right right_domain in
      let variable = VRigid (ctx.level, []) in
      leq_type e inner token
        (Core.instantiate core left_closure variable)
        (Core.instantiate core right_closure variable)
  | (VDef (left, left_spine) as a), (VDef (right, right_spine) as b) -> (
      match (size_type e a, size_type e b) with
      | Some (Some u), Some (Some v) ->
          compare_sizes e ctx token ~assign:true Leq u v
      | Some (Some _), Some None -> ()
      | Some None, Some (Some u) ->
          compare_sizes e ctx token ~assign:true Eq u (infinity e)
      | _ ->
          let polarities = if left = right then polarities e left else [||] in
          let former =
            match (Core.global core left).definition with
            | Datatype _ | Axiom -> true
            | _ -> false
          in
          if
            left = right && former
            && List.length left_spine = List.length right_spine
            && List.for_all
                 (function EApp _ -> true | EProj _ -> false)
                 left_spine
          then
            leq_arguments e ctx token polarities
              (Core.global core left).type_value
              (arguments_of_spine left_spine)
              (arguments_of_spine right_spine)
          else
            Core.equate_types core
              ~variable_type:(stack_ fun slot -> slot_type ctx slot)
              ctx.level a b [@nontail])
  | a, b ->
      Core.equate_types core
        ~variable_type:(stack_ fun slot -> slot_type ctx slot)
        ctx.level a b [@nontail]

and leq_arguments e ctx token polarities type_ lefts rights =
  let rec go position type_ lefts rights =
    match (lefts, rights) with
    | [], [] -> ()
    | left :: lefts, right :: rights ->
        let domain =
          match Core.force e.core type_ with
          | VPi (_, domain, _) -> domain
          | _ -> raise (Internal "type former arity")
        in
        let p =
          if position < Array.length polarities then polarities.(position)
          else Invariant
        in
        (match p with
        | Covariant -> leq_at e ctx token domain left right
        | Contravariant -> leq_at e ctx token domain right left
        | Invariant -> equal_at e ctx token domain left right
        | Nonvariant -> ());
        go (position + 1) (instantiate_pi e type_ left) lefts rights
    | _ -> raise (Internal "type former arity")
  in
  go 0 type_ lefts rights

(* Sizes are equal when each is below the other, so [↑ ∞] is [∞] and
   [i ⊔ˢ j] is [j ⊔ˢ i] ([compareSizes CmpEq]). *)
and equal_at e ctx token type_ left right =
  match size_type e type_ with
  | Some _ -> compare_sizes e ctx token ~assign:true Eq left right
  | None -> Core.equate e.core ctx.level left right

and leq_at e ctx token type_ left right =
  match size_type e type_ with
  | Some _ -> compare_sizes e ctx token ~assign:true Leq left right
  | None -> (
      match Core.force e.core type_ with
      | VSort _ -> leq_type e ctx token left right
      | _ -> Core.equate e.core ctx.level left right)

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
        let constraints = !(e.size_constraints) in
        let outright =
          match
            Core.trial ~commit:true e.core (fun () ->
                fallback ();
                if !(e.size_constraints) != constraints then raise Mismatch)
          with
          | Fits -> true
          | Waits | Different ->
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
              | VDef (id, []) when is_builtin e "SIZEINF" id -> done_ ()
              | VDef (id, [ EApp below ]) when is_builtin e "SIZESUC" id ->
                  compare_sizes e ctx token ~assign:true Leq value below;
                  done_ ()
              | _ ->
                  compare_sizes e ctx token ~assign:true Leq (successor e value)
                    above;
                  done_ ()))

(* Check that a term of type [inferred] can be used at type [expected]
   ([coerce]). [value], when given, is the term. Without --sized-types this
   is an equation. *)
let subtype ?value e ctx token inferred expected =
  if not (active e) then unify e ctx token inferred expected
  else (
    Core.set_origin e.core token;
    try
      match value with
      | Some value -> coerce_size e ctx token value inferred expected
      | None -> leq_type e ctx token inferred expected
    with Mismatch ->
      fail e token
        (Printf.sprintf "%s !=< %s" (show e ctx inferred) (show e ctx expected)))

(* [boundedSizeMetaHook]: a metavariable of type [Size< u] stands for a size
   below [u]. *)
let bounded_meta e ctx token meta type_ =
  match size_type e type_ with
  | Some (Some above) -> (
      Core.set_origin e.core token;
      try compare_sizes e ctx token ~assign:true Leq (successor e meta) above
      with Mismatch ->
        fail e token
          (Printf.sprintf "%s !=< %s"
             (show e ctx (successor e meta))
             (show e ctx above)))
  | _ -> ()

(* Solving ([Agda.TypeChecking.SizedTypes.Solve]). *)

(* [sizeExpr]: a size the solver understands, and for a metavariable the
   variables it is applied to. *)
let rec solver_expression e value =
  match Core.force e.core value with
  | VDef (id, []) when is_builtin e "SIZEINF" id ->
      Some (Size_solver.Infinity, None)
  | VDef (id, [ EApp inner ]) when is_builtin e "SIZESUC" id -> (
      match solver_expression e inner with
      | Some (Size_solver.Infinity, _) -> Some (Size_solver.Infinity, None)
      | Some (Size_solver.Rigid (r, n), meta) -> Some (Rigid (r, n + 1), meta)
      | Some (Size_solver.Flex (x, n), meta) -> Some (Flex (x, n + 1), meta)
      | Some (Size_solver.Const n, meta) -> Some (Const (n + 1), meta)
      | None -> None)
  | VRigid (level, []) -> Some (Size_solver.Rigid (level, 0), None)
  | VFlex (meta, spine)
    when List.for_all (function EApp _ -> true | EProj _ -> false) spine ->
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
    (fun c -> mentions c.size_left || mentions c.size_right)
    !(e.size_constraints)

type domain_inhabitation = Inhabited | Possibly_empty | Waiting

let is_waiting e = function
  | VFlex (meta, _) -> not (Core.meta_frozen e.core meta)
  | VBlocked (_, _, blocker) ->
      Core.is_undefined blocker
      || (blocker >= 0 && not (Core.meta_frozen e.core blocker))
  | _ -> false

(* A context entry's upper bound may be blocked even under successors. *)
let rec bound_waits e value =
  match Core.force e.core value with
  | VDef (id, [ EApp value ]) when is_builtin e "SIZESUC" id ->
      bound_waits e value
  | value -> is_waiting e value

(* [checkSizeVarNeverZero]: a variable [j : Size< (↑^n i)] enforces
   [i ≥ j + 1 - n]. Every variable starts at zero. Scan from the newest
   variable to [target], so all bounds on a variable have been accumulated
   before using it to refine the minimum of an older one. *)
let positive_variable e ctx target =
  let minimum = Array.make (ctx.level - target) 0 in
  let rec inspect level waiting types values =
    if minimum.(0) > 0 then Inhabited
    else if level = target then if waiting then Waiting else Possibly_empty
    else (
      Core.tick e.core;
      match (types, values) with
      | type_ :: types, VRigid (variable, []) :: values when variable = level ->
          let forced = Core.force e.core type_ in
          let waiting =
            match forced with
            | VDef (id, [ EApp upper ]) when is_builtin e "SIZELT" id -> (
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
      | _ -> raise (Internal "size context length"))
  in
  inspect (ctx.level - 1) false ctx.types ctx.env

(* [checkSizeLtSat]: constructing a lambda must not introduce an
   assumption that its bound is strictly positive. This check uses the
   context before the lambda binder is introduced. *)
let domain_inhabitation e ctx domain =
  match Core.force e.core domain with
  | VDef (id, [ EApp upper ]) when is_builtin e "SIZELT" id -> (
      match Core.force e.core upper with
      | VDef (id, []) when is_builtin e "SIZEINF" id -> Inhabited
      | VDef (id, [ EApp _ ]) when is_builtin e "SIZESUC" id -> Inhabited
      | VRigid (level, []) when level >= 0 && level < ctx.level ->
          positive_variable e ctx level
      | value -> if is_waiting e value then Waiting else Possibly_empty)
  | value -> if is_waiting e value then Waiting else Inhabited

let empty_domain e ctx token domain =
  fail e token ("Possibly empty type of sizes: " ^ show e ctx domain)

let require_inhabited_domain e ctx token domain =
  if active e && Option.is_some (builtin e "SIZELT") then
    match domain_inhabitation e ctx domain with
    | Inhabited -> ()
    | Possibly_empty -> empty_domain e ctx token domain
    | Waiting ->
        e.size_domain_checks :=
          { domain_ctx = ctx; domain_type = domain; domain_token = token }
          :: !(e.size_domain_checks)

let retry_domain_checks e ~complete =
  match !(e.size_domain_checks) with
  | [] -> ()
  | waiting ->
      e.size_domain_checks :=
        List.fold_left
          (fun remaining check ->
            let { domain_ctx; domain_type; domain_token } = check in
            Core.tick e.core;
            match domain_inhabitation e domain_ctx domain_type with
            | Inhabited -> remaining
            | Possibly_empty ->
                empty_domain e domain_ctx domain_token domain_type
            | Waiting when complete ->
                fail e domain_token
                  "cannot decide whether this size domain is inhabited"
            | Waiting -> check :: remaining)
          [] (List.rev waiting)

(* [getSizeHypotheses]: [j < u] for every [j : Size< u] of the context. *)
let hypotheses e ctx =
  List.concat
    (List.init ctx.level (fun level ->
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

let cannot_solve e (c : size_constraint) reason =
  fail e c.size_token
    (Printf.sprintf "Cannot solve size constraints: %s =< %s%s"
       (show e c.size_ctx c.size_left)
       (show e c.size_ctx c.size_right)
       (if reason = "" then "" else " (" ^ reason ^ ")"))

let size_meta e (obligation : obligation) =
  match Core.force e.core obligation.obligation_meta with
  | VFlex (meta, spine)
    when Option.is_some (size_type e obligation.obligation_type) ->
      Some (meta, spine)
  | _ -> None

(* Retry a comparison now that metavariables may be solved; it may wait
   again. *)
let retry e (c : size_constraint) =
  try
    compare_sizes e c.size_ctx c.size_token ~assign:true Leq c.size_left
      c.size_right
  with Mismatch -> cannot_solve e c ""

let check_solved e (c : size_constraint) =
  try
    compare_sizes e c.size_ctx c.size_token ~assign:false Leq c.size_left
      c.size_right
  with Mismatch -> cannot_solve e c ""

(* Give a size metavariable a solution of the solver: ∞, or a variable
   among its arguments plus successors ([assignMeta]). A variable it is not
   applied to makes the solution ∞, as upstream. The solution is installed
   directly: the arguments need not be distinct variables. *)
let assign e (meta, spine) expression =
  if not (Core.meta_solved e.core meta || Core.meta_frozen e.core meta) then
    let arguments = List.rev spine in
    let count = List.length arguments in
    let position level =
      let rec find index = function
        | [] -> None
        | EApp value :: rest -> (
            match Core.force e.core value with
            | VRigid (found, []) when found = level -> Some index
            | _ -> find (index + 1) rest)
        | EProj _ :: rest -> find (index + 1) rest
      in
      find 0 arguments
    in
    let rec successors n term =
      if n <= 0 then term
      else
        match builtin e "SIZESUC" with
        | Some id -> successors (n - 1) (App (Def id, term))
        | None -> raise (Internal "SIZESUC")
    in
    let infinite =
      match builtin e "SIZEINF" with
      | Some id -> Def id
      | None -> raise (Internal "SIZEINF")
    in
    let body =
      match expression with
      | Size_solver.Rigid (level, n) -> (
          match position level with
          | Some index -> successors n (Var (count - 1 - index))
          | None -> infinite)
      | _ -> infinite
    in
    let rec wrap count term =
      if count = 0 then term
      else wrap (count - 1) (Lam (Core.explicit "x", term))
    in
    Core.set_solution e.core meta (Core.eval e.core [] (wrap count body))

(* At a top-level signature Agda defaults unconstrained sizes before
   checking clauses. Local definitions can still learn their sizes from
   the enclosing clause. Leave pending comparisons for the solver. *)
let default_signature e mark =
  if active e && e.nesting = 0 && Core.postponed e.core = [] then
    List.iter
      (fun obligation ->
        match Core.force e.core obligation.obligation_meta with
        | VFlex (meta, spine)
          when meta >= mark
               && size_type e obligation.obligation_type = Some None
               && List.for_all
                    (function EApp _ -> true | EProj _ -> false)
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
    let constraints = List.rev !(e.size_constraints) in
    e.size_constraints := [];
    let converted =
      List.map
        (fun c ->
          match
            (solver_expression e c.size_left, solver_expression e c.size_right)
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
            (fun (best : ctx) (c, _, _) ->
              if c.size_ctx.level > best.level then c.size_ctx else best)
            (let c, _, _ = List.hd members in
             c.size_ctx)
            members
        in
        (* Upstream casts each constraint to the longest context of its
           cluster and leaves out those it cannot cast; they are compared
           again afterwards. agx casts a context only into an extension of
           it. *)
        let members, uncastable =
          List.partition
            (fun (c, _, _) ->
              drop (longest.level - c.size_ctx.level) longest.types
              == c.size_ctx.types)
            members
        in
        let spines = List.concat_map (fun (_, _, metas) -> metas) members in
        match
          try
            Size_solver.solve ~hypotheses:(hypotheses e longest)
              (List.map (fun (_, solver, _) -> solver) members)
          with Size_solver.Resource_exhausted ->
            raise (Resource_exhausted Steps)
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
