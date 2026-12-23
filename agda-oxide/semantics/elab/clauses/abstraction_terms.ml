(* PLFA's equality has no level argument. Check both complete types
   before building a three-argument equation. Primitives still require
   the universe-polymorphic shape checked by Session.standard_equality. *)
let small_equality e equality =
  let core = e.Session.core in
  let data = Term.datatype_info core equality in
  match Session.builtin e "REFL" with
  | Some refl
    when (not data.Term.record) && data.parameters = 2 && data.indices = 1
         && data.constructors = [| refl |] ->
      let info = Term.constructor_info core refl in
      let hidden name domain body =
        Term.Pi
          ( { (Term.explicit name) with Term.visibility = Term.Implicit },
            domain,
            body )
      in
      let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
      let relation =
        hidden "A" set
          (Term.Pi
             ( Term.explicit "x",
               Term.Var 0,
               Term.Pi (Term.explicit "y", Term.Var 1, set) ))
      in
      let reflexivity =
        hidden "A" set
          (hidden "x" (Term.Var 0)
             (List.fold_left
                (fun fn arg -> Term.App (fn, arg))
                (Term.Def equality)
                [ Term.Var 1; Term.Var 0; Term.Var 0 ]))
      in
      let has_type id expected =
        Unify.convertible core 0 (Term.global core id).Term.type_value
          (Eval.eval core [] expected)
      in
      info.Term.datatype = equality
      && info.fields = 0 && has_type equality relation
      && has_type refl reflexivity
  | _ -> false

let equality_type e token =
  match (Session.builtin e "EQUALITY", Session.standard_equality e) with
  | _, Some (equality, _) -> equality
  | Some equality, None when small_equality e equality -> equality
  | Some _, None ->
      Session.unsupported e token
        "an EQUALITY builtin other than _≡_ {a} {A : Set a} (x : A) : A → Set \
         a or _≡_ {A : Set} (x : A) : A → Set with refl : x ≡ x"
  | None, None ->
      Session.fail e token
        "this needs the EQUALITY builtin (import Agda.Builtin.Equality)"

let free_levels size term =
  (* Each level belongs to this telescope. Mark its first occurrence in
     constant time while keeping the dependency traversal order. *)
  let seen = Bytes.make size '\000' in
  let found = ref [] in
  Context.iter_free_levels size
    (fun level ->
      if Bytes.get seen level = '\000' then (
        Bytes.set seen level '\001';
        found := level :: !found))
    term;
  !found

(* Remove a range of binders from a term that does not use them. *)
let rec lower count depth = function
  | Term.Var index when index >= depth ->
      if index < depth + count then raise Exit else Term.Var (index - count)
  | ( Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) )
    as term ->
      term
  | Term.Lam (binder, body) -> Term.Lam (binder, lower count (depth + 1) body)
  | Term.Pi (binder, domain, body) ->
      Term.Pi
        ( Term.map_binder_terms (lower count depth) binder,
          lower count depth domain,
          lower count (depth + 1) body )
  | Term.App (fn, argument) ->
      Term.App (lower count depth fn, lower count depth argument)
  | Term.Proj (record, field, projection) ->
      Term.Proj (lower count depth record, field, projection)
  | Term.Sort (Term.Universe level) ->
      Term.Sort (Term.Universe (lower count depth level))
  | Term.Sort (Term.Proposition level) ->
      Term.Sort (Term.Proposition (lower count depth level))
  | Term.Sort (Term.Strict level) ->
      Term.Sort (Term.Strict (lower count depth level))

(* [λ x y → f x y] and [f] can occur in two quotations of the same
   expression. Peel binders and their matching applications in one pass
   before lowering the head. *)
let eta_head core term =
  (* A function argument can itself quote as [λ a b → x a b].
     Check its full spine and the shifted index of x without substitution. *)
  let expanded index term =
    let rec arguments count i term =
      Term.tick core;
      match term with
      | Term.App (fn, Term.Var j) when i < count && i = j ->
          arguments count (i + 1) fn
      | Term.Var x -> i = count && x = index + count
      | _ -> false
    in
    let rec binders count = function
      | Term.Lam (binder, body) when not binder.Term.irrelevant ->
          Term.tick core;
          binders (count + 1) body
      | body -> arguments count 0 body
    in
    binders 0 term
  in
  let rec arguments count index term =
    if index = count then lower count 0 term
    else
      match term with
      | Term.App (fn, Term.Var argument) when argument = index ->
          arguments count (index + 1) fn
      | Term.App (fn, (Term.Lam _ as arg)) when expanded index arg ->
          arguments count (index + 1) fn
      | _ -> raise Exit
  in
  let rec binders count = function
    | Term.Lam (binder, body) when not binder.Term.irrelevant ->
        binders (count + 1) body
    | Term.Lam _ -> raise Exit
    | body -> arguments count 0 body
  in
  binders 0 term

(* Match only a complete eta expansion of a single variable. Start
   with the final projection to identify the record, then walk back
   through the fields in order without allocating a spine. *)
let eta_variable (e : Session.state) slot last projection term =
  match Session.Ids.find_opt e.session.fields projection with
  | Some (data, index) when last = index && Term.eta_record e.core data ->
      let info = Term.datatype_info e.core data in
      let rec check i term =
        Term.tick e.core;
        match term with
        | Term.App (fn, Term.Proj (Term.Var source, field, id)) ->
            i >= 0 && source = slot && field = i
            && info.projections.(i) = id
            && check (i - 1) fn
        | Term.Con id ->
            i = -1 && (Term.constructor_info e.core id).Term.datatype = data
        | _ -> false
      in
      info.defined
      && last + 1 = Array.length info.projections
      && check last term
  | _ -> false

(* A partial definition can quote as a neutral even when its body
   normalises under the last binder. Only compare arguments of matching
   applications, where the common head supplies the same domain. *)
let same_partial core depth inner left right =
  let rec partial count = function
    | Term.Lam (binder, _) when count = 0 -> not binder.Term.irrelevant
    | Term.App (fn, _) ->
        Term.tick core;
        partial (count + 1) fn
    | Term.Def id when id >= 0 -> (
        let rec binds n = function
          | Term.Bind next -> n = 0 || binds (n - 1) next
          | _ -> false
        in
        (* A split can precede the last binder, as in [repeat f zero x].
           Check the remaining function domain in the declaration too. *)
        let rec domain n = function
          | Term.Pi (binder, _, body) ->
              Term.tick core;
              if n = 0 then not (binder.irrelevant || binder.erased)
              else domain (n - 1) body
          (* A section can name its result type. Open that alias under
             the declaration's binders, without specialising a split
             to either argument under comparison. *)
          | (Term.Def _ | Term.App _) as result when n = 0 -> (
              Term.charge core count;
              let env = Eval.Identity_environment.make count in
              match Eval.force core (Eval.eval core env result) with
              | Term.VPi (binder, _, _) ->
                  not (binder.irrelevant || binder.erased)
              | _ -> false)
          | _ -> false
        in
        let global = Term.global core id in
        match global.Term.definition with
        | Term.Function { tree = Some tree; _ } ->
            binds count tree || domain count global.type_
        | _ -> false)
    | _ -> false
  in
  let comparable =
    match (left, right) with
    | Term.Var _, Term.App _ -> partial 0 right
    | Term.App _, Term.Var _ -> partial 0 left
    | Term.Lam _, Term.Lam _ -> false
    | _ -> partial 0 left && partial 0 right
  in
  if not comparable then false
  else
    let size = ref 0 in
    let rec ready term =
      Term.tick core;
      match term with
      | Term.Var i when i >= 0 ->
          size := max !size (i + 1);
          true
      | Term.Def _ | Term.Con _ | Term.Lit _ -> true
      | Term.App (fn, arg) -> ready fn && ready arg
      | Term.Lam (_, body) -> ready body
      | Term.Proj (record, _, _) -> ready record
      | _ -> false
    in
    ready left && ready right
    &&
    (* Match in the needle's context. Retain binders common to both
       arguments and reject any use of an intervening binder. *)
    match if depth = 0 then left else lower depth inner left with
    | exception Exit -> false
    | left ->
        Term.charge core !size;
        let env = Eval.Identity_environment.make !size in
        let fresh = Term.VRigid (!size, []) in
        let apply term = Eval.apply core (Eval.eval core env term) fresh in
        Unify.convertible core (!size + 1) (apply left) (apply right)

let rec same_argument core depth inner left right =
  match (left, right) with
  | Term.Lam (x, a), Term.Lam (y, b)
    when x.visibility = y.visibility
         && not (x.irrelevant || y.irrelevant || x.erased || y.erased) ->
      Term.tick core;
      same_argument core depth (inner + 1) a b
  | _ -> same_partial core depth inner left right

(* Is [term], found under [depth] more binders, the same as [needle]?
   Placeholders are negative indices and are never shifted. *)
let rec same_shifted e depth inner term needle =
  match (term, needle) with
  (* Irrelevant arguments agree whatever their evidence, as in conversion. *)
  | ( (Term.Def left | Term.App (Term.Def left, _)),
      (Term.Def right | Term.App (Term.Def right, _)) )
    when left = Term.erased && right = Term.erased ->
      true
  | Term.Var left, Term.Var right ->
      if right < 0 || right < inner then left = right else left = right + depth
  | Term.Var left, Term.App (_, Term.Proj (Term.Var right, field, projection))
    ->
      right >= 0
      && (left = if right < inner then right else right + depth)
      && eta_variable e right field projection needle
  | Term.App (_, Term.Proj (Term.Var left, field, projection)), Term.Var right
    ->
      right >= 0
      && (left = if right < inner then right else right + depth)
      && eta_variable e left field projection term
  | Term.Def left, Term.Def right
  | Term.Con left, Term.Con right
  | Term.Meta left, Term.Meta right ->
      left = right
  | Term.Lit left, Term.Lit right -> Term.equal_literals left right
  | Term.Lam (_, left), Term.Lam (_, right) ->
      same_shifted e depth (inner + 1) left right
  | Term.Lam _, _ -> (
      try same_shifted e depth inner (eta_head e.core term) needle
      with Exit -> false)
  | _, Term.Lam _ -> (
      try same_shifted e depth inner term (eta_head e.core needle)
      with Exit -> false)
  | ( Term.Pi (left_binder, left_domain, left),
      Term.Pi (right_binder, right_domain, right) ) ->
      left_binder.Term.visibility = right_binder.Term.visibility
      && same_shifted e depth inner left_domain right_domain
      && same_shifted e depth (inner + 1) left right
  | Term.App (left_fn, left), Term.App (right_fn, right) ->
      same_shifted e depth inner left_fn right_fn
      && (same_shifted e depth inner left right
         || same_argument e.core depth inner left right)
  | Term.Proj (left, left_field, _), Term.Proj (right, right_field, _) ->
      left_field = right_field && same_shifted e depth inner left right
  | Term.Sort (Term.Universe left), Term.Sort (Term.Universe right)
  | Term.Sort (Term.Proposition left), Term.Sort (Term.Proposition right)
  | Term.Sort (Term.Strict left), Term.Sort (Term.Strict right) ->
      same_shifted e depth inner left right
  | Term.Sort (Term.Omega left), Term.Sort (Term.Omega right)
  | Term.Sort (Term.Strict_omega left), Term.Sort (Term.Strict_omega right)
  | ( Term.Sort (Term.Proposition_omega left),
      Term.Sort (Term.Proposition_omega right) ) ->
      left = right
  | Term.Sort Term.Interval_universe, Term.Sort Term.Interval_universe
  | Term.Sort Term.Level_universe, Term.Sort Term.Level_universe ->
      true
  | Term.Sort Term.Size_universe, Term.Sort Term.Size_universe -> true
  | _ -> false

(* A partial application can hide recursive calls until its last
   argument arrives. Expose just that binder on an equality endpoint
   headed by the function being rewritten. [replace] must still find
   the complete occurrence under the binder. *)
let expose_rewrite e size equality needle goal target =
  let core = e.Session.core in
  let rec head = function
    | Term.App (fn, _) ->
        Term.tick core;
        head fn
    | term -> term
  in
  match (target, head needle) with
  | Term.App (Term.App (family, left), right), Term.Def id
    when id >= 0
         && head family = Term.Def equality
         && (head left = Term.Def id || head right = Term.Def id) -> (
      match Eval.force core goal with
      | Term.VDef (eq, Term.EApp y :: Term.EApp x :: Term.EApp a :: _)
        when eq = equality -> (
          match Eval.force core (Eval.force_operand core a) with
          | Term.VPi (binder, _, _)
            when binder.visibility = Term.Explicit
                 && not (binder.irrelevant || binder.erased) ->
              let expose term value =
                if head term <> Term.Def id || same_shifted e 0 0 term needle
                then term
                else
                  let fn = Eval.force_operand core value in
                  let body = Eval.apply core fn (Term.VRigid (size, [])) in
                  Term.Lam
                    (Term.explicit binder.name, Eval.quote core (size + 1) body)
              in
              Term.App (Term.App (family, expose left x), expose right y)
          | _ -> target)
      | _ -> target)
  | _ -> target

(* A blocked defined head survives ordinary quotation. Neither eta
   contraction nor argument conversion in [same_shifted] can supply a
   missing defined head. Only a constructor can eta-match a variable.
   When every own variable is witnessed in the scrutinee, the whole
   telescope precedes it and no later types need replacement. *)
let independent_split core size bound value target =
  match value with
  | Term.VBlocked (id, _ :: _, blocker)
    when blocker = Term.rigid && id >= 0
         && id < core.Term.scope.completed_globals
         && core.call_inference = Term.Unique
         && core.operand_capture = None
         && not (Eval.rewriting_active core) -> (
      let exception Spent in
      let remaining = ref 512 in
      let visit () =
        if !remaining = 0 then raise Spent;
        decr remaining;
        Term.tick core
      in
      let rec absent term =
        visit ();
        match term with
        | Term.Def head -> head <> id
        | Term.Lam (_, body)
        | Term.Proj (body, _, _)
        | Term.Sort
            (Term.Universe body | Term.Proposition body | Term.Strict body) ->
            absent body
        | Term.App (fn, arg) -> absent fn && absent arg
        | Term.Pi (binder, domain, body) ->
            (not (Term.binder_uses (fun term -> not (absent term)) binder))
            && absent domain && absent body
        | _ -> true
      in
      let occurs slot =
        let rec witness level value =
          visit ();
          match Eval.force_for_quote core value with
          (* [free_levels] ignores binder annotations and level
             normalization can merge atoms. Require a different witness. *)
          | Term.VPi _ | Term.VLevel _ -> false
          | value ->
              Eval.readback_occurs core (Eval.Readback.Parent slot) witness
                level value
        in
        witness size value
      in
      let depth = Term.depth core in
      try absent target && List.for_all occurs bound
      with Spent ->
        Term.restore_depth core depth;
        false)
  | _ -> false

let rec replace e needle placeholder depth term =
  if same_shifted e depth 0 term needle then placeholder
  else
    match term with
    | Term.Var _ | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        term
    | Term.Lam (binder, body) ->
        Term.Lam (binder, replace e needle placeholder (depth + 1) body)
    | Term.Pi (binder, domain, body) ->
        Term.Pi
          ( Term.map_binder_terms (replace e needle placeholder depth) binder,
            replace e needle placeholder depth domain,
            replace e needle placeholder (depth + 1) body )
    | Term.App (fn, argument) ->
        Term.App
          ( replace e needle placeholder depth fn,
            replace e needle placeholder depth argument )
    | Term.Proj (record, field, projection) ->
        Term.Proj (replace e needle placeholder depth record, field, projection)
    | Term.Sort (Term.Universe level) ->
        Term.Sort (Term.Universe (replace e needle placeholder depth level))
    | Term.Sort (Term.Proposition level) ->
        Term.Sort (Term.Proposition (replace e needle placeholder depth level))
    | Term.Sort (Term.Strict level) ->
        Term.Sort (Term.Strict (replace e needle placeholder depth level))

(* Move a term over the parent context (with placeholders) to a position at
   level [base] of the auxiliary telescope. *)
let relevel ~size ~base ~of_level ~of_placeholder term =
  let rec go depth = function
    | Term.Var index ->
        if index < 0 then
          Term.Var (base + depth - of_placeholder (-1 - index) - 1)
        else if index < depth then Term.Var index
        else
          let target = of_level (size - 1 - (index - depth)) in
          if target < 0 || target >= base then raise Exit;
          Term.Var (base + depth - target - 1)
    | ( Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
      | Term.Sort
          ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
          | Term.Interval_universe | Term.Level_universe | Term.Size_universe )
        ) as term ->
        term
    | Term.Lam (binder, body) -> Term.Lam (binder, go (depth + 1) body)
    | Term.Pi (binder, domain, body) ->
        Term.Pi
          ( Term.map_binder_terms (go depth) binder,
            go depth domain,
            go (depth + 1) body )
    | Term.App (fn, argument) -> Term.App (go depth fn, go depth argument)
    | Term.Proj (record, field, projection) ->
        Term.Proj (go depth record, field, projection)
    | Term.Sort (Term.Universe level) ->
        Term.Sort (Term.Universe (go depth level))
    | Term.Sort (Term.Proposition level) ->
        Term.Sort (Term.Proposition (go depth level))
    | Term.Sort (Term.Strict level) -> Term.Sort (Term.Strict (go depth level))
  in
  go 0 term

(* An anonymous record pattern leaves a definition assembling the fields.
   A rewrite changes their types independently of the surrounding record,
   so a nested helper must take the original record as an argument.
   An intervening split needs the constructor arguments beneath the
   record too. Reassembling them can mix old indices with new proofs. *)
let anonymous_constructor ?(fields = false) (e : Session.state)
    (ctx : Context.t) level =
  let index = ctx.level - level - 1 in
  List.nth ctx.names index = ""
  &&
  match Eval.force e.core (Context.slot_value e.core ctx level) with
  | Term.VCon (ctor, _ :: _) ->
      fields
      || Term.eta_record e.core (Term.constructor_info e.core ctor).datatype
  | _ -> false

(* A local split closes over both the original record and the rewritten
   fields. If an intervening with repeats the record pattern by ellipsis,
   carry the names forward instead of splitting the original record again. *)
let rewrite_records (e : Session.state) (p : Session.problem) (ctx : Context.t)
    (rhs : Session.rhs) token ~reflexive =
  let rec splits = function
    | None -> false
    | Some (Parse.Local_where declarations)
    | Some (Parse.Named_where { body = declarations; _ }) ->
        List.exists
          (fun (d : Parse.declaration) ->
            Term.tick e.core;
            match d.decl with
            | Parse.Clause c -> c.withs <> [] || splits c.where_
            | _ -> false)
          declarations
  in
  let rec nested (node : Session.node) =
    Term.tick e.core;
    splits node.where_ || List.exists nested node.children
  in
  let single = List.compare_length_with rhs.node.rewrites 1 = 0 in
  if reflexive then (`None, [])
  else if rhs.node.withs = [] then
    if not (splits rhs.node.where_) then (`None, [])
    else if single then (`All, [])
    else (`Nested, [])
  else if single && List.exists nested rhs.node.children then (
    let captures = ref [] and found = ref false in
    List.iteri
      (fun i name ->
        let slot = ctx.level - i - 1 in
        if slot >= p.flexible then (
          Term.tick e.core;
          if name <> "" then
            captures := { Session.name; slot; token } :: !captures
          else if anonymous_constructor e ctx slot then found := true))
      ctx.names;
    if !found then (`Through, !captures) else (`None, []))
  else (`None, [])

let expose e ctx of_parent token through (entry : Session.exposed) =
  let level = entry.exposed_slot in
  let retained_at =
    if through && anonymous_constructor e ctx level then Some token
    else entry.retained_at
  in
  { entry with exposed_slot = of_parent.(level); retained_at }

(* Matching a nested carrier fixes the domain of a sibling function.
   Passing the old pair into a with-function would lose the equation.
   Abstract the two surviving fields instead and rebuild the pattern
   variable as a definition in the specialized telescope. *)
let specialized_pair (e : Session.state) (ctx : Context.t) ~flexible =
  let ( let* ) = Option.bind in
  let core = e.core and slot = ctx.first_partial in
  let live id =
    not
      (Session.Ids.mem e.session.irrelevant id
      || Session.Ids.mem e.session.erased id)
  in
  let pair = function
    | Term.VCon (ctor, [ snd; fst ]) -> (
        let data = (Term.constructor_info core ctor).Term.datatype in
        match Session.datatype_of e data with
        | Some
            {
              Term.defined = true;
              record = true;
              eta = true;
              projections = [| p; q |];
              irrelevant = [| false; false |];
              constructors = [| c |];
              _;
            }
          when c = ctor && live ctor && live p && live q ->
            Some
              ( ctor,
                p,
                q,
                Eval.force core (Eval.force_operand core fst),
                Eval.force core (Eval.force_operand core snd) )
        | _ -> None)
    | _ -> None
  in
  if slot < flexible || slot >= ctx.level || not (Context.slot_bound ctx slot)
  then None
  else
    let binder = Context.slot_binder ctx slot in
    let* outer, base, apply, first, fn =
      pair (Eval.force core (Context.slot_value core ctx slot))
    in
    let* inner, _, point, carrier, witness = pair first in
    match (carrier, witness, fn) with
    | ( Term.VDef (data, _),
        Term.VRigid (a, [ Term.EProj (1, p); Term.EProj (0, b) ]),
        Term.VRigid (x, [ Term.EProj (1, f) ]) )
      when a = slot && x = slot && p = point && b = base && f = apply
           && data >= 0
           && (not (binder.erased || binder.irrelevant))
           && Option.is_some (Session.datatype_of e data) -> (
        let closed = Eval.quote core ctx.level carrier in
        let* evidence = Session.type_of e ctx witness in
        let* domain = Session.type_of e ctx fn in
        match Eval.force core domain with
        | Term.VPi (_, arg, _)
          when Term.term_reads (ref 256) 0 closed = 0
               && (not (Session.term_has_meta e closed))
               && Unify.convertible core ctx.level carrier arg ->
            let level = ctx.level in
            let args =
              [| Eval.quote core level witness; Eval.quote core level fn |]
            in
            let bind ctx ty = Session.bind e ctx "" (Term.explicit "") ty in
            let ctx = bind (bind ctx evidence) domain in
            let pack id first slot =
              Term.VCon
                ( id,
                  [
                    { Term.operand_raw = Term.VRigid (slot, []) };
                    { Term.operand_raw = first };
                  ] )
            in
            let rebuilt = pack outer (pack inner carrier level) (level + 1) in
            Some (Session.refine e ctx ~flexible slot rebuilt, args)
        | _ -> None)
    | _ -> None

let nested_record e (ctx : Context.t) level =
  anonymous_constructor e ctx level
  &&
  match Eval.force e.core (Context.slot_value e.core ctx level) with
  | Term.VCon (_, args) ->
      List.exists
        (fun arg ->
          Term.tick e.core;
          match Eval.force e.core (Eval.force_operand e.core arg) with
          | Term.VCon (ctor, _ :: _) ->
              Term.eta_record e.core
                (Term.constructor_info e.core ctor).datatype
          | _ -> false)
        args
  | _ -> false

(* A local helper can refine an enclosing slot to a term that mentions
   a new pattern variable. Its value and the types depending on it must
   follow that variable when a nested abstraction permutes the slots. *)
let outer_context core (ctx : Context.t) prefix positions =
  let outer = Context.truncate ctx prefix in
  let size = ctx.level in
  let moved level =
    level >= prefix && positions.(level) >= 0 && positions.(level) <> level
  in
  let rec changes level =
    level < size && (moved level || changes (level + 1))
  in
  if not (changes prefix) then outer
  else
    let env =
      lazy
        (List.init size (fun index ->
             let level = size - 1 - index in
             let slot = if moved level then positions.(level) else level in
             { Term.operand_raw = Term.VRigid (slot, []) }))
    in
    let shift value =
      let term = Eval.quote_signature core size value in
      let needed = ref false in
      Context.iter_free_levels size
        (fun level -> if moved level then needed := true)
        term;
      if !needed then Eval.eval core (Lazy.force env) term else value
    in
    let adjusted =
      List.map
        (fun cell ->
          (* Partial record refinements can remain bound so that their
             surviving projections still have a receiver. *)
          match cell.Term.operand_raw with
          | Term.VRigid (slot, []) when slot < prefix -> cell
          | _ ->
              let before = Eval.force_operand core cell in
              let after = shift before in
              if before == after then cell else { Term.operand_raw = after })
        outer.env
    in
    if Lazy.is_val env then
      { outer with env = adjusted; types = List.map shift outer.types }
    else outer
