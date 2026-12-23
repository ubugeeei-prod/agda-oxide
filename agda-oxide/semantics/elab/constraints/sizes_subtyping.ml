include Sizes_comparison
include Sizes_polarities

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

let equate_types e ctx left right =
  Unify.equate_types e.Session.core
    ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
    ctx.Context.level left right [@nontail]

(* A datatype or postulate applied to arguments. *)
let is_type_former core id spine =
  (match (Term.global core id).Term.definition with
  | Term.Datatype _ | Term.Axiom -> true
  | _ -> false)
  && List.for_all (function Term.EApp _ -> true | Term.EProj _ -> false) spine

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
  | (Term.VDef _ as left), (Term.VDef _ as right) when active e ->
      leq_applications e ctx token left right
  | left, right -> equate_types e ctx left right

and leq_applications e ctx token left right =
  match (size_type e left, size_type e right, left, right) with
  | Some (Some u), Some (Some v), _, _ ->
      compare_sizes e ctx token ~assign:true Leq u v
  | Some (Some _), Some None, _, _ -> ()
  | Some None, Some (Some u), _, _ ->
      (* Size fits Size< ∞, but an explicitly generalized upper bound
         must not be specialized to infinity by this coercion. *)
      if generalized_bound e u then raise Term.Mismatch;
      compare_sizes e ctx token ~assign:true Eq u (infinity e)
  | _, _, Term.VDef (id, left_spine), Term.VDef (other, right_spine)
    when id = other ->
      let core = e.Session.core in
      let polarities = field_polarities e id in
      if
        is_type_former core id left_spine
        && List.length left_spine = List.length right_spine
      then
        leq_arguments e ctx token polarities
          (Term.global core id).Term.type_value
          (Session.arguments_of_spine e left_spine)
          (Session.arguments_of_spine e right_spine)
      else equate_types e ctx left right
  | _ -> equate_types e ctx left right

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

(* Whether the types agree without a comparison that waits. Otherwise
   nothing is assigned. *)
let holds_outright (e : Session.state) compare =
  let constraints = !(e.size_constraints) in
  match
    Unify.trial ~commit:true e.core (fun () ->
        compare ();
        if !(e.size_constraints) != constraints then raise Term.Mismatch)
  with
  | Unify.Fits -> true
  | Unify.Waits | Unify.Different ->
      e.size_constraints := constraints;
      false

(* Compare the size [value] with the bound [above] of its new type. *)
let compare_with_bound (e : Session.state) ctx token value above =
  let compare_below left right =
    compare_sizes e ctx token ~assign:true Leq left right
  in
  match Eval.force e.core above with
  | Term.VDef (id, []) when is_builtin e "SIZEINF" id -> ()
  | Term.VDef (id, [ Term.EApp below ]) when is_builtin e "SIZESUC" id ->
      compare_below value (Eval.force_operand e.core below)
  | _ -> compare_below (successor e value) above

(* [coerceSize]: a size [v] of a size type has type [Size< u] when
   [↑ v ≤ u], whatever its own bound. Only a size the solver understands is
   compared so; another one is judged by its type. *)
let coerce_size (e : Session.state) ctx token value inferred expected =
  let compare_types () = leq_type e ctx token inferred expected in
  let is_understood value =
    not
      (List.exists (function Other _ -> true | _ -> false) (max_view e value))
  in
  match size_type e expected with
  | None -> compare_types ()
  | Some bound ->
      let value = Lazy.force value in
      if not (is_understood value) then compare_types ()
      else if not (holds_outright e compare_types) then (
        Option.iter (compare_with_bound e ctx token value) bound;
        if Option.is_none (size_type e inferred) then compare_types ())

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
