module SizeChange = Size_change

type order = SizeChange.order

(* Whether two variables of the comparison are the same: the same level
   under the same eliminations, such as the projections that an eta-record
   split leaves for its fields. *)
let same_shape core size left right =
  left == right
  ||
  match (left, right) with
  | Term.VRigid (left, []), Term.VRigid (right, []) -> left = right
  | Term.VRigid (a, _), Term.VRigid (b, _) ->
      a = b
      && Term.equal_terms
           (Eval.quote core size left)
           (Eval.quote core size right)
  | _ -> false

(* Under --sized-types, the successor of sizes counts as a constructor and
   a variable of type [Size< u] as smaller than [u] (Agda's [compareTerm']
   and [compareVarVar]). [bound] gives [u] as a value in the call's
   environment, and only for a variable that Agda's [usableSizeVars] lets
   witness a decrease: one bound under a constructor pattern or after a
   coinductive projection. Agda compares the bound only with a pattern
   variable, never with a constructor or dot pattern as a whole. *)
type sizes = { successor : int; bound : int -> Term.value option }

let no_sizes = { successor = -1; bound = (fun _ -> None) }

(* What Agda's comparison reads besides the two values: the constructors of
   ℕ, which a literal stands for, how far a constructor is above its
   fields, the sizes, and the cutoff, Agda's [--termination-depth] less
   one. *)
type context = {
  store : Term.t;
  dot_heads : int list ref;
  zero : int;
  suc : int;
  offset : int -> int;
  sizes : sizes;
  cutoff : int;
}

(* The shapes of a pattern and of a term that Agda's comparison tells apart.
   The fields of a constructor are in order. A literal of ℕ is its
   constructor form, as Agda's [constructorForm] gives it; a pattern of ℕ is
   a constructor pattern, as agx's case tree splits on the constructors. *)
type shape =
  | Variable of int * Term.value
  | Constructor of int * Term.value list
  | Successor of Term.value
  | Other

let shape context value =
  match Eval.force context.store value with
  | Term.VRigid (level, spine)
    when List.for_all (function Term.EApp _ | Term.EProj _ -> true) spine ->
      (* Agda strips the projections of an inductive record, so [x .fst]
         is [x], and an applied variable is the variable. *)
      Variable (level, value)
  | Term.VCon (constructor, fields) ->
      Constructor (constructor, Eval.rev_values context.store fields [])
  | Term.VLit (Term.Nat 0) when context.zero >= 0 ->
      Constructor (context.zero, [])
  | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as number)
    when context.suc >= 0 && not (Term.natural_zero number) ->
      Constructor (context.suc, [ Term.VLit (Term.natural_pred number) ])
  | Term.VDef (id, [ Term.EApp inner ]) when id = context.sizes.successor ->
      let inner = Eval.force_operand context.store inner in
      Successor inner
  | _ -> Other

let le = SizeChange.le
let unknown = SizeChange.unknown

(* Agda's [supremum]: a right fold of [maxO] from unknown. *)
let supremum orders = List.fold_right SizeChange.best orders unknown

(* Whether [value] is the variable [level] under the projections [path],
   written out by eta. Inference can solve an implicit argument [x] with
   the pair of its projections, which is equal to [x]. *)
let rec expanded_variable core level path value =
  Term.tick core;
  match Eval.force core value with
  | Term.VRigid (found, spine) ->
      let rec projections path spine =
        match (path, spine) with
        | [], [] -> true
        | index :: path, Term.EProj (field, _) :: spine ->
            index = field && projections path spine
        | _ -> false
      in
      found = level && projections path spine
  | Term.VCon (constructor, (_ :: _ as fields))
    when Term.eta_record core
           (Term.constructor_info core constructor).Term.datatype ->
      let rec each index = function
        | [] -> true
        | field :: rest ->
            expanded_variable core level (index :: path) field
            && each (index + 1) rest
      in
      each 0 (Eval.rev_values core fields [])
  | _ -> false

(* Agda's [isSubTerm]: whether [term] is [pattern] or a part of it. Agda
   computes [subTerm] as an order, but only asks whether it is not an
   increase. *)
let rec sub_term context size term pattern =
  equal context size term pattern
  ||
  match shape context pattern with
  | Constructor (_, fields) -> List.exists (sub_term context size term) fields
  | Variable _ | Successor _ | Other -> false

(* Agda's [equal] in [subTerm]: the same constructors over the same
   variables. *)
and equal context size term pattern =
  match (Eval.force context.store term, shape context pattern) with
  | (Term.VRigid (_, []) as variable), Variable (_, value) ->
      same_shape context.store size variable value
  | (Term.VCon _ as pair), Variable (level, Term.VRigid (_, [])) ->
      expanded_variable context.store level [] pair
  | term, Constructor (constructor, fields) -> (
      match shape context term with
      | Constructor (other, arguments) ->
          other = constructor
          && List.length arguments = List.length fields
          && List.for_all2 (equal context size) arguments fields
      | Variable _ | Successor _ | Other -> false)
  | _ -> false

(* Limit the extra syntax retained to the first few distinct heads in
   checked refinements of the current branch. A miss remains opaque. *)
let rec known_dot core id = function
  | [] -> false
  | head :: rest ->
      Term.tick core;
      head = id || known_dot core id rest

let remember_dot core dot_heads id =
  if
    id >= 0
    && (not (known_dot core id !dot_heads))
    && List.length !dot_heads < 16
  then dot_heads := id :: !dot_heads

(* For an opaque application Agda's [subTerm] checks syntactic equality
   with a dot pattern. Compare only complete first-order spines. Never
   unfold an application or use any one of its arguments as evidence. *)
let compare_dot context argument pattern =
  let core = context.store in
  let rec same depth value other =
    Term.tick core;
    match (Eval.force core value, Eval.force core other) with
    | Term.VRigid (a, []), Term.VRigid (b, []) -> a >= 0 && a = b
    | Term.VLit a, Term.VLit b -> a = b
    | Term.VCon (a, xs), Term.VCon (b, ys) ->
        a >= 0 && a = b && depth > 0 && fields (depth - 1) xs ys
    | _ -> false
  and fields depth left right =
    match (left, right) with
    | [], [] -> true
    | x :: xs, y :: ys ->
        same depth (Eval.force_operand core x) (Eval.force_operand core y)
        && fields depth xs ys
    | _ -> false
  in
  let rec spine xs ys =
    match (xs, ys) with
    | [], [] -> true
    | Term.EApp x :: xs, Term.EApp y :: ys ->
        same 64 (Eval.force_operand core x) (Eval.force_operand core y)
        && spine xs ys
    | _ -> false
  in
  match Eval.force core argument with
  | Term.VBlocked (id, (_ :: _ as args), k)
    when k = Term.rigid && known_dot core id !(context.dot_heads) ->
      let rec below depth value =
        Term.tick core;
        match Eval.force core value with
        | Term.VBlocked (i, xs, b) when b = k && i = id && spine args xs -> le
        | Term.VCon (constructor, xs) when depth > 0 ->
            SizeChange.set_usable true
              (SizeChange.increase
                 (-context.offset constructor)
                 (supremum
                    (List.map (below (depth - 1)) (Eval.rev_values core xs []))))
        | _ -> unknown
      in
      below 64 pattern
  | _ -> unknown

(* Agda's [compareTerm']: how a call argument relates to a parameter
   pattern of the caller. *)
let rec compare_term context size argument pattern =
  match (shape context argument, shape context pattern) with
  | Variable (level, value), _ -> (
      match shape context pattern with
      | Variable (_, other) when same_shape context.store size value other -> le
      | _ -> compare_variable context size level pattern)
  | Successor argument, Successor pattern ->
      compare_term context size argument pattern
  | Successor argument, _ ->
      SizeChange.increase 1 (compare_term context size argument pattern)
  | Constructor _, Constructor (constructor, fields)
    when List.exists (sub_term context size argument) fields ->
      SizeChange.decr ~cutoff:context.cutoff ~usable:true
        (context.offset constructor)
  | Constructor (constructor, arguments), Constructor (other, fields)
    when constructor = other ->
      (* Agda's [compareConArgs]. *)
      if List.length arguments <> List.length fields then unknown
      else
        List.fold_left2
          (fun order argument field ->
            SizeChange.compose_order ~cutoff:context.cutoff order
              (compare_term context size argument field))
          le arguments fields
  | Constructor (_, []), _ -> le
  | Constructor (constructor, first :: rest), _ ->
      (* Agda's [infimum], a left fold of [minO]. *)
      SizeChange.increase
        (context.offset constructor)
        (List.fold_left
           (fun order argument ->
             SizeChange.worst order (compare_term context size argument pattern))
           (compare_term context size first pattern)
           rest)
  | Other, _ ->
      if !(context.dot_heads) = [] then unknown
      else compare_dot context argument pattern

(* Agda's [compareVar]: how a variable of the call relates to a pattern. *)
and compare_variable context size level pattern =
  match shape context pattern with
  | Variable (_, value) -> (
      if same_shape context.store size (Term.VRigid (level, [])) value then le
      else
        (* A bound of sizes is compared with a bare pattern variable. *)
        match (context.sizes.bound level, value) with
        | Some above, Term.VRigid (_, []) ->
            SizeChange.set_usable true
              (SizeChange.increase (-1)
                 (compare_term context size above pattern))
        | _ -> unknown)
  | Successor inner ->
      SizeChange.set_usable true
        (SizeChange.increase (-1) (compare_variable context size level inner))
  | Constructor (constructor, fields) ->
      SizeChange.set_usable true
        (SizeChange.increase
           (-context.offset constructor)
           (supremum (List.map (compare_variable context size level) fields)))
  | Other -> unknown
