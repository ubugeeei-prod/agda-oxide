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
let size_type (e : Session.state) value =
  if not (active e) then None
  else
    match Eval.force e.core value with
    | Term.VDef (id, []) when is_builtin e "SIZE" id -> Some None
    | Term.VDef (id, [ Term.EApp bound ]) when is_builtin e "SIZELT" id ->
        let bound = Eval.force_operand e.core bound in
        Some (Some bound)
    | _ -> None

(* Recognize only a variable below a chain of builtin size successors. *)
let rec size_index e = function
  | Term.App (Term.Def suc, inner) when is_builtin e "SIZESUC" suc ->
      Term.tick e.Session.core;
      size_index e inner
  | Term.Var index -> Some index
  | _ -> None

let infinity e =
  match Session.builtin e "SIZEINF" with
  | Some id -> Term.VDef (id, [])
  | None -> raise (Term.Internal "SIZEINF")

let successor e value =
  match Session.builtin e "SIZESUC" with
  | Some id -> Term.VDef (id, [ Term.EApp { Term.operand_raw = value } ])
  | None -> raise (Term.Internal "SIZESUC")

let rec successors e count value =
  if count <= 0 then value else successors e (count - 1) (successor e value)

(* The deep size view: [∞], a variable or a metavariable plus an offset, or
   any other size, whose successors stay in it. *)
type view =
  | Infinite
  | Variable of int * int
  | Meta_size of int * Term.spine * int
  | Other of Term.value

let view_successor e = function
  | Infinite -> Infinite
  | Variable (level, n) -> Variable (level, n + 1)
  | Meta_size (meta, spine, n) -> Meta_size (meta, spine, n + 1)
  | Other value -> Other (successor e value)

let unview e = function
  | Infinite -> infinity e
  | Variable (level, n) -> successors e n (Term.VRigid (level, []))
  | Meta_size (meta, spine, n) -> successors e n (Term.VFlex (meta, spine))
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
let rec max_view (e : Session.state) value =
  Term.tick e.core;
  match Eval.force e.core value with
  | Term.VDef (id, []) when is_builtin e "SIZEINF" id -> [ Infinite ]
  | Term.VDef (id, [ Term.EApp inner ]) when is_builtin e "SIZESUC" id ->
      let inner = Eval.force_operand e.core inner in
      List.map (view_successor e) (max_view e inner)
  | Term.VDef (id, [ Term.EApp second; Term.EApp first ])
    when is_builtin e "SIZEMAX" id ->
      let second = Eval.force_operand e.core second in
      let first = Eval.force_operand e.core first in
      max_max (max_view e first) (max_view e second)
  | Term.VRigid (level, []) -> [ Variable (level, 0) ]
  | Term.VFlex (meta, spine) -> [ Meta_size (meta, spine, 0) ]
  | other -> [ Other other ]

let generalized_bound (e : Session.state) value =
  match e.generalizing with
  | None -> false
  | Some g ->
      let written id (_, variable, _) =
        Term.tick e.core;
        match variable with Term.VFlex (other, _) -> id = other | _ -> false
      in
      List.exists
        (function
          | Meta_size (id, _, _) -> List.exists (written id) g.instances
          | _ -> false)
        (max_view e value)

let unview_max e views =
  match List.rev views with
  | [] -> raise (Term.Internal "empty size maximum")
  | last :: rest -> (
      match Session.builtin e "SIZEMAX" with
      | Some id ->
          List.fold_left
            (fun right left ->
              Term.VDef
                ( id,
                  [
                    Term.EApp { Term.operand_raw = right };
                    Term.EApp { Term.operand_raw = unview e left };
                  ] ))
            (unview e last) rest
      | None -> raise (Term.Internal "SIZEMAX"))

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
let rec old_size_expression (e : Session.state) value =
  match Eval.force e.core value with
  | Term.VDef (id, [ Term.EApp inner ]) when is_builtin e "SIZESUC" id ->
      let inner = Eval.force_operand e.core inner in
      Option.map (fun (head, n) -> (head, n + 1)) (old_size_expression e inner)
  | Term.VRigid (level, []) -> Some (`Rigid level, 0)
  | Term.VFlex (meta, spine) ->
      let variables =
        List.map
          (function
            | Term.EApp value -> (
                let value = Eval.force_operand e.core value in
                match Eval.force e.core value with
                | Term.VRigid (level, []) -> Some level
                | _ -> None)
            | Term.EProj _ -> None)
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
    | exception Term.Mismatch -> false
  in
  if not (List.exists holds vs) then
    give_up e ctx token ~assign (unview e u) (unview_max e vs)

and compare_views e ctx token ~assign cmp left right =
  let left, right = remove_successors left right in
  let continue () =
    let u = unview e left and v = unview e right in
    if assign then Unify.equate e.Session.core ctx.Context.level u v
    else if not (Unify.convertible e.core ctx.level u v) then
      raise Term.Mismatch
  in
  match (cmp, left, right) with
  | Leq, _, Infinite -> ()
  | Eq, Infinite, Infinite -> ()
  | Eq, Variable _, Infinite -> raise Term.Mismatch
  | _, Infinite, Variable _ -> raise Term.Mismatch
  | _, Infinite, _ -> continue ()
  (* Projections are outside the size graph. Reflexivity still holds
     when their values agree without assigning metavariables. *)
  | Leq, Other u, Other v when Unify.convertible e.core ctx.level u v -> ()
  | Leq, Variable (i, n), Variable (j, m) when i = j ->
      if n > m then raise Term.Mismatch
  | Leq, Variable (i, n), Variable (_, _) -> (
      match bound e ctx i with
      | None -> raise Term.Mismatch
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
  if not assign then raise Term.Mismatch;
  e.Session.size_constraints :=
    {
      Session.size_ctx = ctx;
      Session.size_left = left;
      Session.size_right = right;
      Session.size_token = token;
    }
    :: !(e.size_constraints)

(* A sealed local signature cannot wait for its body. Keep comparisons
   from the enclosing declaration pending until it has all its bounds.
   If a nested solver rebuilt the list, the boundary is no longer known. *)
let with_signature_constraints (e : Session.state) pending solve =
  let constraints = e.size_constraints in
  let rec take acc rest =
    if rest == pending then (
      constraints := List.rev acc;
      Fun.protect solve ~finally:(fun () ->
          constraints := List.rev_append (List.rev !constraints) pending))
    else
      match rest with
      | [] -> ()
      | c :: rest ->
          Term.tick e.core;
          take (c :: acc) rest
  in
  if pending = [] then solve () else take [] !constraints

(* Polarities ([Agda.TypeChecking.Polarity]). Infer size parameters from
   occurrences in constructors and the first size index by [sizePolarity].
   The separate [field_polarities] view also recognizes nondependent,
   strictly positive type parameters. *)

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
  | Term.Var found -> if found = index then current else Session.Nonvariant
  | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _ -> Session.Nonvariant
  | Term.Pi (_, domain, codomain) ->
      meet
        (occurrence ~of_head index (flip current) domain)
        (occurrence ~of_head (index + 1) current codomain)
  | Term.Lam (_, body) -> occurrence ~of_head (index + 1) current body
  | Term.App _ -> (
      let head, arguments = Term.spine_view [] term in
      let invariant argument =
        if Term.free_in index argument then Session.Invariant
        else Session.Nonvariant
      in
      match head with
      | Term.Var found ->
          List.fold_left
            (fun found argument -> meet found (invariant argument))
            (if found = index then current else Session.Nonvariant)
            arguments
      | Term.Def id ->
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
  | Term.Proj (record, _, _) ->
      if Term.free_in index record then Session.Invariant
      else Session.Nonvariant
  | Term.Sort _ ->
      if Term.free_in index term then Session.Invariant else Session.Nonvariant

let rec telescope count term =
  match term with
  | Term.Pi (binder, domain, codomain) when count > 0 ->
      let rest, target = telescope (count - 1) codomain in
      ((binder, domain) :: rest, target)
  | _ -> ([], term)

let rec full_telescope term =
  match term with
  | Term.Pi (binder, domain, codomain) ->
      let rest, target = full_telescope codomain in
      ((binder, domain) :: rest, target)
  | _ -> ([], term)

(* Whether a type term is [Size] itself, or [Size< u]. *)
let is_size_term e = function
  | Term.Def id -> is_builtin e "SIZE" id
  | _ -> false

let is_size_lt_term e = function
  | Term.App (Term.Def id, _) -> is_builtin e "SIZELT" id
  | _ -> false

let rec polarities e id =
  match Session.Ids.find_opt e.Session.session.polarities id with
  | Some known -> known
  | None -> (
      match Session.datatype_of e id with
      | Some info when info.Term.defined && active e ->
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

and compute e id (info : Term.datatype) =
  (* As in Agda's [dependentPolarity], instantiate solved metas before
     checking both the size domains and their uses in later binders.
     In [data D i], a constructor field can be what fixes [i : Size]. *)
  let type_ =
    Unify.instantiate_solved e.Session.core 0 (Term.global e.core id).Term.type_
  in
  let arguments, target = full_telescope type_ in
  let count = List.length arguments in
  let parameters = info.parameters in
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
  (* A solved level argument can still syntactically mention every
     parameter. Inspect the instantiated fields once across iterations. *)
  let constructor_fields =
    lazy
      (Array.map
         (fun constructor ->
           let type_ = (Term.global e.core constructor).Term.type_ in
           let _, rest = telescope parameters type_ in
           fst
             (full_telescope (Unify.instantiate_solved e.core parameters rest)))
         info.constructors)
  in
  (* The occurrences of parameter [k] in the fields of every constructor. *)
  let parameter_polarity self k =
    Array.fold_left
      (fun found fields ->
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
      Session.Nonvariant
      (Lazy.force constructor_fields)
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
          && Term.free_in (position - k - 1) domain
          || go (position + 1) rest
    in
    go 0 arguments || Term.free_in (count - 1 - k) target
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

(* A strictly positive parameter can carry a sized type through a field
   or an application of the type former. A dependent parameter still
   requires equality. Never change the cached comparison polarities. *)
and field_polarities e head =
  let known = polarities e head in
  let global = Term.global e.Session.core head in
  match
    (global.Term.definition, Session.Ids.find_opt e.session.occurrences head)
  with
  | Term.Datatype other, Some occurrences
    when (not global.sealed) && other.Term.defined && other.parameters > 0
         && Array.length known >= other.parameters ->
      let result = Array.copy known in
      let rec type_parameter = function
        | Term.Pi (_, _, body) -> type_parameter body
        | Term.Sort _ -> true
        | _ -> false
      in
      let rec visit position = function
        | Term.Pi (_, domain, rest) when position < other.parameters ->
            Term.tick e.core;
            if
              position < Array.length occurrences
              && (match occurrences.(position) with
                 | Session.Strict_pos | Session.Guard_pos -> true
                 | _ -> false)
              && type_parameter domain
              && not (Term.free_in 0 rest)
            then result.(position) <- Session.Covariant;
            visit (position + 1) rest
        | _ -> ()
      in
      visit 0 (Unify.instantiate_solved e.core 0 global.type_);
      result
  | _ -> known

(* [sizePolarity]: a constructor of a sized datatype takes a size [j] such
   that its target's size index is [j] plus successors, [j] occurs nowhere
   else in the target, and only covariantly in the later fields. *)
and size_constructor e id (info : Term.datatype) candidate constructor =
  let parameters = info.parameters in
  let rest =
    snd
      (telescope parameters (Term.global e.Session.core constructor).Term.type_)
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
  let _, target_arguments = Term.spine_view [] target in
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
                not (List.exists (Term.free_in index) others)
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
