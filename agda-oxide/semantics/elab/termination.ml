type order = Size_change.order

(* Whether two variables of the comparison are the same: the same level
   under the same eliminations, such as the projections that an eta-record
   split leaves for its fields. *)
let same_shape core size left right =
  left == right
  ||
  match (left, right) with
  | Core.VRigid (left, []), Core.VRigid (right, []) -> left = right
  | Core.VRigid (a, _), Core.VRigid (b, _) ->
      a = b
      && Core.equal_terms
           (Core.quote core size left)
           (Core.quote core size right)
  | _ -> false

(* Under --sized-types, the successor of sizes counts as a constructor and
   a variable of type [Size< u] as smaller than [u] (Agda's [compareTerm']
   and [compareVarVar]). [bound] gives [u] as a value in the call's
   environment, and only for a variable that Agda's [usableSizeVars] lets
   witness a decrease: one bound under a constructor pattern or after a
   coinductive projection. Agda compares the bound only with a pattern
   variable, never with a constructor or dot pattern as a whole. *)
type sizes = { successor : int; bound : int -> Core.value option }

let no_sizes = { successor = -1; bound = (fun _ -> None) }

(* What Agda's comparison reads besides the two values: the constructors of
   ℕ, which a literal stands for, how far a constructor is above its
   fields, the sizes, and the cutoff, Agda's [--termination-depth] less
   one. *)
type context = {
  store : Core.t;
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
  | Variable of int * Core.value
  | Constructor of int * Core.value list
  | Successor of Core.value
  | Other

let shape context value =
  match Core.force context.store value with
  | Core.VRigid (level, spine)
    when List.for_all (function Core.EApp _ | Core.EProj _ -> true) spine ->
      (* Agda strips the projections of an inductive record, so [x .fst]
         is [x], and an applied variable is the variable. *)
      Variable (level, value)
  | Core.VCon (constructor, fields) ->
      Constructor (constructor, Core.rev_values context.store fields [])
  | Core.VLit (Core.Nat 0) when context.zero >= 0 ->
      Constructor (context.zero, [])
  | Core.VLit ((Core.Nat _ | Core.Wide_nat _) as number)
    when context.suc >= 0 && not (Core.natural_zero number) ->
      Constructor (context.suc, [ Core.VLit (Core.natural_pred number) ])
  | Core.VDef (id, [ Core.EApp inner ]) when id = context.sizes.successor ->
      let inner = Core.force_operand context.store inner in
      Successor inner
  | _ -> Other

let le = Size_change.le
let unknown = Size_change.unknown

(* Agda's [supremum]: a right fold of [maxO] from unknown. *)
let supremum orders = List.fold_right Size_change.best orders unknown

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
  match (Core.force context.store term, shape context pattern) with
  | (Core.VRigid (_, []) as variable), Variable (_, value) ->
      same_shape context.store size variable value
  | term, Constructor (constructor, fields) -> (
      match shape context term with
      | Constructor (other, arguments) ->
          other = constructor
          && List.length arguments = List.length fields
          && List.for_all2 (equal context size) arguments fields
      | Variable _ | Successor _ | Other -> false)
  | _ -> false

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
      Size_change.increase 1 (compare_term context size argument pattern)
  | Constructor _, Constructor (constructor, fields)
    when List.exists (sub_term context size argument) fields ->
      Size_change.decr ~cutoff:context.cutoff ~usable:true
        (context.offset constructor)
  | Constructor (constructor, arguments), Constructor (other, fields)
    when constructor = other ->
      (* Agda's [compareConArgs]. *)
      if List.length arguments <> List.length fields then unknown
      else
        List.fold_left2
          (fun order argument field ->
            Size_change.compose_order ~cutoff:context.cutoff order
              (compare_term context size argument field))
          le arguments fields
  | Constructor (_, []), _ -> le
  | Constructor (constructor, first :: rest), _ ->
      (* Agda's [infimum], a left fold of [minO]. *)
      Size_change.increase
        (context.offset constructor)
        (List.fold_left
           (fun order argument ->
             Size_change.worst order
               (compare_term context size argument pattern))
           (compare_term context size first pattern)
           rest)
  | Other, _ ->
      (* Agda's [subTerm] on anything else: without dot patterns, nothing
           else equals a pattern. *)
      unknown

(* Agda's [compareVar]: how a variable of the call relates to a pattern. *)
and compare_variable context size level pattern =
  match shape context pattern with
  | Variable (_, value) -> (
      if same_shape context.store size (Core.VRigid (level, [])) value then le
      else
        (* A bound of sizes is compared with a bare pattern variable. *)
        match (context.sizes.bound level, value) with
        | Some above, Core.VRigid (_, []) ->
            Size_change.set_usable true
              (Size_change.increase (-1)
                 (compare_term context size above pattern))
        | _ -> unknown)
  | Successor inner ->
      Size_change.set_usable true
        (Size_change.increase (-1) (compare_variable context size level inner))
  | Constructor (constructor, fields) ->
      Size_change.set_usable true
        (Size_change.increase
           (-context.offset constructor)
           (supremum (List.map (compare_variable context size level) fields)))
  | Other -> unknown

(* Agda looks through a function marked INLINE when it checks termination.
   Such a function defined without patterns is replaced, at a call with
   enough arguments, by its body with the arguments substituted. Head
   redexes that this exposes are reduced the same way. Nothing else is
   unfolded, so no call disappears by computation. *)
let rec shift_from cutoff amount term =
  match term with
  | Core.Var index when index >= cutoff -> Core.Var (index + amount)
  | Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
  | Core.Sort
      ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
      | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
      term
  | Core.Lam (binder, body) ->
      let body' = shift_from (cutoff + 1) amount body in
      if body' == body then term else Core.Lam (binder, body')
  | Core.Pi (binder, domain, body) ->
      let binder' = Core.map_binder_terms (shift_from cutoff amount) binder
      and domain' = shift_from cutoff amount domain
      and body' = shift_from (cutoff + 1) amount body in
      if binder' == binder && domain' == domain && body' == body then term
      else Core.Pi (binder', domain', body')
  | Core.App (fn, argument) ->
      let fn' = shift_from cutoff amount fn
      and argument' = shift_from cutoff amount argument in
      if fn' == fn && argument' == argument then term
      else Core.App (fn', argument')
  | Core.Proj (record, field, projection) ->
      let record' = shift_from cutoff amount record in
      if record' == record then term else Core.Proj (record', field, projection)
  | Core.Sort (Core.Universe level) ->
      let level' = shift_from cutoff amount level in
      if level' == level then term else Core.Sort (Core.Universe level')
  | Core.Sort (Core.Proposition level) ->
      let level' = shift_from cutoff amount level in
      if level' == level then term else Core.Sort (Core.Proposition level')
  | Core.Sort (Core.Strict level) ->
      let level' = shift_from cutoff amount level in
      if level' == level then term else Core.Sort (Core.Strict level')

(* Terms are immutable, so a subterm without a variable to shift is kept. *)
let shift cutoff amount term =
  if amount = 0 then term else shift_from cutoff amount term

(* Replace the [count] outermost variables of [body], where [arguments.(i)]
   stands for variable [count - 1 - i]. *)
let substitute count (arguments : Core.term array) body =
  let rec go depth term =
    match term with
    | Core.Var index when index >= depth + count -> Core.Var (index - count)
    | Core.Var index when index >= depth ->
        shift 0 depth arguments.(count - 1 - (index - depth))
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
    | Core.Lam (binder, body) ->
        let body' = go (depth + 1) body in
        if body' == body then term else Core.Lam (binder, body')
    | Core.Pi (binder, domain, body) ->
        let binder' = Core.map_binder_terms (go depth) binder
        and domain' = go depth domain
        and body' = go (depth + 1) body in
        if binder' == binder && domain' == domain && body' == body then term
        else Core.Pi (binder', domain', body')
    | Core.App (fn, argument) ->
        let fn' = go depth fn and argument' = go depth argument in
        if fn' == fn && argument' == argument then term
        else Core.App (fn', argument')
    | Core.Proj (record, field, projection) ->
        let record' = go depth record in
        if record' == record then term
        else Core.Proj (record', field, projection)
    | Core.Sort (Core.Universe level) ->
        let level' = go depth level in
        if level' == level then term else Core.Sort (Core.Universe level')
    | Core.Sort (Core.Proposition level) ->
        let level' = go depth level in
        if level' == level then term else Core.Sort (Core.Proposition level')
    | Core.Sort (Core.Strict level) ->
        let level' = go depth level in
        if level' == level then term else Core.Sort (Core.Strict level')
  in
  go 0 body

(* Whether variable [index] of [count] substituted variables occurs. *)
let occurs count index body =
  let rec go depth = function
    | Core.Var found -> found = depth + count - 1 - index
    | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        false
    | Core.Lam (_, body) -> go (depth + 1) body
    | Core.Pi (_, domain, body) -> go depth domain || go (depth + 1) body
    | Core.App (fn, argument) -> go depth fn || go depth argument
    | Core.Proj (record, _, _) -> go depth record
    | Core.Sort
        (Core.Universe level | Core.Proposition level | Core.Strict level) ->
        go depth level
  in
  go 0 body

(* Upstream instantiates and eta-contracts every argument of a call before
   comparing it ([etaContract] in [Agda.Termination.TermCheck]). An
   implicit function passed on, as [wf] in [acc wf] with
   [wf : ∀ {y} → y < x → Acc y], is elaborated as [λ {y} → wf {y}], which
   contracts back to [wf]. *)
let rec eta_contract = function
  | Core.Lam (binder, body) -> (
      match eta_contract body with
      | Core.App (fn, Core.Var 0) when not (occurs 1 0 fn) -> shift 0 (-1) fn
      | body -> Core.Lam (binder, body))
  | term -> term

let rec inline_body count = function
  | Core.Bind rest -> inline_body (count + 1) rest
  | Core.Body body -> Some (count, body)
  | Core.Bound _ | Core.Split _ | Core.Split_literal _ | Core.Unreachable
  | Core.Copattern _ ->
      None

let inlinable tree = Option.is_some (inline_body 0 tree)

(* [kept] identifies arguments whose calls must stay visible. If
   substitution would discard one, visit it separately or keep the call
   intact when the caller cannot inspect unused arguments. *)
let rec unfold_inline ?(depth = 0) ?visit_unused e core ~kept fuel term =
  if fuel = 0 then term
  else
    let head, arguments = Core.spine_view [] term in
    let apply head arguments =
      List.fold_left (fun fn argument -> Core.App (fn, argument)) head arguments
    in
    let reduce count body arguments =
      let given =
        Array.of_list (List.filteri (fun i _ -> i < count) arguments)
      in
      let dropped = ref false in
      Array.iteri
        (fun index argument ->
          Core.tick core;
          if (not (occurs count index body)) && kept depth argument then
            match visit_unused with
            | None -> dropped := true
            | Some visit -> visit depth argument)
        given;
      if !dropped then term
      else
        unfold_inline ~depth ?visit_unused e core ~kept (fuel - 1)
          (apply
             (substitute count given body)
             (List.filteri (fun i _ -> i >= count) arguments))
    in
    match head with
    | Core.Lam (_, body) when arguments <> [] -> reduce 1 body arguments
    | Core.Def id when Session.Ids.mem e.Session.session.inline id -> (
        match (Core.global core id).Core.definition with
        | Core.Function { Core.tree = Some tree; _ } -> (
            match inline_body 0 tree with
            | Some (count, body) when List.length arguments >= count ->
                reduce count body arguments
            | Some (count, _) ->
                (* The missing arguments become lambdas, as the clause
                   [f ∘ g = λ x → …] is checked with [x] as a parameter. *)
                let missing = count - List.length arguments in
                let rec variables index =
                  if index < 0 then []
                  else Core.Var index :: variables (index - 1)
                in
                let rec abstract count term =
                  if count = 0 then term
                  else abstract (count - 1) (Core.Lam (Core.explicit "", term))
                in
                let applied =
                  apply (shift 0 missing term) (variables (missing - 1))
                in
                let unfolded =
                  unfold_inline ~depth:(depth + missing) ?visit_unused e core
                    ~kept fuel applied
                in
                if unfolded == applied then term else abstract missing unfolded
            | _ -> term)
        | _ -> term)
    | _ -> term

(* A body that is a lambda, possibly after inlining, takes further
   parameters, as the lambdas at the start of a clause's right side do in
   Agda's termination checker. *)
let rec body_arity e core ~kept term =
  match unfold_inline e core ~kept:(fun _ -> kept) 16 term with
  | Core.Lam (_, body) -> 1 + body_arity e core ~kept body
  | _ -> 0

let rec tree_arity e core ~kept = function
  | Core.Bind rest -> 1 + tree_arity e core ~kept rest
  | Core.Bound (_, rest) -> tree_arity e core ~kept rest
  | Core.Split_literal { cases; fallback; _ } ->
      Iarray.fold_left
        (fun arity (_, subtree) -> max arity (tree_arity e core ~kept subtree))
        (tree_arity e core ~kept fallback)
        cases
  | Core.Split { branches; _ } ->
      Iarray.fold_left
        (fun arity branch ->
          match branch with
          | Some (_, subtree) -> max arity (tree_arity e core ~kept subtree)
          | None -> arity)
        0 branches
  | Core.Body term -> body_arity e core ~kept term
  | Core.Unreachable | Core.Copattern _ -> 0

let[@zero_alloc strict] rec group_member (id : int) (functions @ local) =
  match functions with
  | [] -> false
  | (other, _, _, _) :: rest -> other = id || group_member id rest

(* Readback can share an application between several branches. Keep only
   completed visits within one walk. A bounded hash prefix picks a bucket,
   and only physical identity permits skipping a second visit. *)
module Visited = struct
  let buckets = 512
  let ways = 16

  (* Probe consecutive applications so that siblings can reuse work.
     Over a mostly distinct tree, a lookup at every node costs more
     than the traversal itself. Outside each window, still walk both
     children. Only a completed physical match can skip a subtree. *)
  let window_size = 32
  let period = 1024

  type t = {
    mutable remaining : int;
    mutable window : int;
    mutable entries : Core.term array;
    mutable cursors : int array;
  }

  let create () =
    { remaining = 65_536; window = 0; entries = [||]; cursors = [||] }

  let[@inline] visit core seen term ~hit (scan @ local) =
    if seen.remaining > 0 then (
      seen.remaining <- seen.remaining - 1;
      scan ())
    else (
      Core.tick core;
      seen.window <- seen.window + 1;
      if seen.window = window_size then (
        seen.window <- 0;
        seen.remaining <- period - window_size);
      if Array.length seen.entries = 0 then (
        seen.entries <- Array.make (buckets * ways) (Core.Var 0);
        seen.cursors <- Array.make buckets 0);
      let bucket = Hashtbl.hash term land (buckets - 1) in
      let base = ways * bucket in
      let rec visited i =
        i < ways && (seen.entries.(base + i) == term || visited (i + 1))
      in
      if visited 0 then hit
      else
        let result = scan () in
        let slot = seen.cursors.(bucket) in
        seen.entries.(base + slot) <- term;
        seen.cursors.(bucket) <- (slot + 1) land (ways - 1);
        result)
end

(* The members of the group that [term] mentions, added to [found] once
   each. An instantiated clause can be far larger than the clause, and
   the walk should not allocate for every other definition it meets. *)
let mentioned_members core (functions @ local) found term =
  let seen = Visited.create () in
  let rec go found = function
    | Core.Def id ->
        if group_member id functions && not (List.mem id found) then id :: found
        else found
    | Core.Var _ | Core.Con _ | Core.Meta _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        found
    | Core.Lam (_, body)
    | Core.Proj (body, _, _)
    | Core.Sort (Core.Universe body | Core.Proposition body | Core.Strict body)
      ->
        go found body
    | Core.Pi (_, domain, body) -> go (go found domain) body
    | Core.App (fn, argument) as term ->
        Visited.visit core seen term ~hit:found (fun () ->
            go (go found fn) argument)
        [@nontail]
  in
  go found term [@nontail]

(* Only a group reference or a metavariable can expose a recursive call.
   Scan applications from the last argument to the head, so a long chain of
   applications stays in tail position. *)
let[@zero_alloc strict] rec may_call (functions @ local) (term @ local) =
  match term with
  | Core.Def id -> group_member id functions
  | Core.Meta _ -> true
  | Core.App (fn, argument) ->
      may_call functions argument || may_call functions fn
  | Core.Pi (_, domain, body) ->
      may_call functions domain || may_call functions body
  | Core.Lam (_, body)
  | Core.Proj (body, _, _)
  | Core.Sort (Core.Universe body | Core.Proposition body | Core.Strict body) ->
      may_call functions body
  | Core.Var _ | Core.Con _ | Core.Lit _
  | Core.Sort
      ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
      | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
      false

external make_slots : int -> Core.value -> Core.value array @ local @@ portable
  = "%makearray_dynamic"

let environment_slots core size env = exclave_
  let slots = make_slots size (Core.VDef (Core.erased, [])) in
  let rec fill (slots @ local) index = function
    | [] -> ()
    | value :: rest ->
        let value = Core.force_operand core value in
        slots.(index) <- value;
        fill slots (index + 1) rest
  in
  fill slots 0 env;
  slots

let refresh_environment core size env =
  let slots = environment_slots core size env in
  let[@tail_mod_cons] rec refresh (slots @ local) = function
    | [] -> []
    | value :: rest ->
        let value = Core.force_operand core value in
        let value =
          match value with
          | Core.VRigid (level, []) ->
              Core.tick core;
              slots.(size - 1 - level)
          | _ -> Core.eval core env (Core.quote core size value)
        in
        { Core.operand_raw = value } :: refresh slots rest
  in
  refresh slots env [@nontail]

(* Without K, a parameter counts for structural descent only when its type,
   under its own arguments, is a datatype or a record type (Agda's [setMasks],
   issue #1023). Matching at another type can make a value smaller only
   through an equation such as [WOne ≡ X], which K would be needed to trust.
   A parameter after the declared telescope, such as one bound by a lambda
   in the body, is never structural. *)
let structural_parameters e type_ =
  let core = e.Session.core in
  let rec target level type_ =
    match Core.force core type_ with
    | Core.VPi (_, _, closure) ->
        target (level + 1)
          (Core.instantiate core closure (Core.VRigid (level, [])))
    | Core.VDef (id, _) as type_ -> (
        (* Agda's setMasks uses telViewPath on each argument type.
           A function returning a path can therefore carry a structural
           argument through a lifted local definition. *)
        match Session.path_type e type_ with
        | Some (_, family, _, _) ->
            Core.tick core;
            target (level + 1)
              (Core.apply core family (Core.VRigid (level, [])))
        | None ->
            Session.datatype_of e id <> None
            || Option.is_some (Sizes.size_type e type_))
    | _ -> false
  in
  let rec telescope level type_ =
    Core.tick core;
    match Core.force core type_ with
    | Core.VPi (_, domain, closure) ->
        target level domain
        :: telescope (level + 1)
             (Core.instantiate core closure (Core.VRigid (level, [])))
    | value -> (
        match Session.path_type e value with
        | Some (_, family, _, _) ->
            (* Keep the column aligned, but never count the interval as descent. *)
            false
            :: telescope (level + 1)
                 (Core.apply core family (Core.VRigid (level, [])))
        | None -> [])
  in
  Array.of_list (telescope 0 type_)

(* Guardedness, as Agda checks it. A clause that defines a value by
   copatterns under k recursive projections of coinductive records, such as
   [tl (repeat a) = repeat a], may make a call that is eliminated by fewer
   such projections: the difference is how far the call is guarded. Agda
   adds it to every call matrix as one more parameter, compared only with
   itself, and counts it as evidence of termination only under
   --guardedness. A call in an argument of a function or a variable is not
   guarded at all. *)

let rec mentioned found = function
  | Core.Def id -> id :: found
  | Core.Var _ | Core.Con _ | Core.Meta _ | Core.Lit _
  | Core.Sort
      ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
      | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
      found
  | Core.Lam (_, body)
  | Core.Proj (body, _, _)
  | Core.Sort (Core.Universe body | Core.Proposition body | Core.Strict body) ->
      mentioned found body
  | Core.Pi (_, domain, body) -> mentioned (mentioned found domain) body
  | Core.App (fn, argument) -> mentioned (mentioned found fn) argument

(* Whether a field is a recursive projection of a coinductive record, which
   is what guards a call. [♭] always is. *)
let coinductive_projection e record field =
  Session.Ids.mem e.Session.session.coinductive record
  && (Session.builtin e "INFINITY" = Some record
     ||
     match Session.datatype_of e record with
     | Some info when field >= 0 && field < Array.length info.Core.projections
       ->
         let projection = info.projections.(field) in
         if Session.Ids.mem e.session.occurrences record then
           Session.Ids.mem e.session.guarding_projections projection
         else
           (* A definition in the record module can be checked before
              positivity closes the group (Agda #2975). Only a direct
              occurrence in the field type witnesses recursion here. *)
           let rec direct count = function
             | Core.Pi (_, _, body) when count > 0 -> direct (count - 1) body
             | term when count = 0 -> List.mem record (mentioned [] term)
             | _ -> false
           in
           direct (info.parameters + 1)
             (Core.global e.core projection).Core.type_
     | _ -> false)

(* An elimination of a call: an argument, or the projection of a field of a
   record. *)
type elimination = Apply of Core.term | Project of int * int

(* How a call that projects is compared: through the function of a field,
   or as any other term. *)
type field_call =
  | Field of
      int
      * Core.term list
      * (Core.term * Core.term * Core.term * Core.term) list
      * elimination list
  | Ordinary

let rec copattern_of = function
  | Core.Bind rest -> copattern_of rest
  | Core.Copattern { record; fields } -> Some (record, fields)
  | Core.Body _ | Core.Bound _ | Core.Split _ | Core.Split_literal _
  | Core.Unreachable ->
      None

(* Whether a type ends in a datatype or a record. Without K, Agda does not
   count the guardedness of a function whose result is not one. *)
let ends_in_data e type_ =
  let rec go level value =
    Core.tick e.Session.core;
    match Core.force e.core value with
    | Core.VPi (_, _, closure) ->
        go (level + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | Core.VDef (id, _) as value -> (
        match Session.path_type e value with
        | Some (_, family, _, _) ->
            (* Agda's telViewPath also opens interval binders before
               setMasks classifies the final result. *)
            go (level + 1) (Core.apply e.core family (Core.VRigid (level, [])))
        | None -> Option.is_some (Session.datatype_of e id))
    | _ -> false
  in
  go 0 type_

(* Check a group of mutually recursive functions. Each recursive call found in
   a case-tree leaf is compared with the caller's parameter patterns; the call
   graph is then closed and inspected by the size-change library. *)
(* Forced constructor fields as already evaluated lazy values. *)
let[@tail_mod_cons] rec lazy_fields core = function
  | [] -> []
  | field :: more ->
      Lazy.from_val (Core.force_operand core field) :: lazy_fields core more

let check ?(captures = []) e group =
  let core = e.Session.core in
  let functions =
    List.filter_map
      (fun (id, token) ->
        match (Core.global core id).Core.definition with
        | Core.Function ({ Core.tree = Some tree; _ } as fn) ->
            Some (id, token, fn, tree)
        | _ -> None)
      group
  in
  (* Calls are compared, and clauses read, without unfolding the functions
     being checked. *)
  let remove () =
    List.iter
      (fun (id, _, (fn : Core.function_), _) ->
        match Session.Ids.find_opt e.session.let_values id with
        | Some Session.Inline_let -> ()
        | Some Session.Pattern_let | None -> fn.Core.tree <- None)
      functions
  in
  remove ();
  let restore () =
    List.iter
      (fun (_, _, (fn : Core.function_), tree) -> fn.Core.tree <- Some tree)
      functions
  in
  (* Agda checks each strongly connected component of the group by itself,
     and a clause is recursive when it mentions a function of its own
     component ([Agda.Termination.RecCheck]). The edges are the functions
     of the group that a function's type and clauses mention. *)
  (* The definitions a clause mentions, as RecCheck reads them: an instance
     that search found is the term it found, not the solution's value,
     which has already unfolded it. *)
  let rec clause_mentions fuel count found term =
    let found =
      mentioned_members core functions found
        (Core.instantiate_solved core count term)
    in
    let rec metas found = function
      | Core.Meta meta when fuel > 0 -> (
          match Session.Ids.find_opt e.session.instance_terms meta with
          | Some (count, term) -> clause_mentions (fuel - 1) count found term
          | None -> found)
      | Core.App (fn, argument) -> metas (metas found fn) argument
      | Core.Lam (_, body) | Core.Proj (body, _, _) -> metas found body
      | Core.Pi (_, domain, body) -> metas (metas found domain) body
      | Core.Sort
          (Core.Universe level | Core.Proposition level | Core.Strict level) ->
          metas found level
      | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _ | Core.Meta _
      | Core.Sort
          ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
          | Core.Interval_universe | Core.Level_universe | Core.Size_universe )
        ->
          found
    in
    if Session.Ids.length e.session.instance_terms = 0 then found
    else metas found term
  in
  let component = Hashtbl.create 8 in
  (* The roots of the components in the order Agda checks them: each after
     those it calls. A component is cyclic when it has a call inside. *)
  let roots = ref [] and cyclic = Hashtbl.create 8 in
  (match functions with
  | [ (id, _, _, _) ] ->
      (* Most groups are one function. Without a self-call the walk records
         nothing, so its clauses need not be read for one. *)
      Hashtbl.replace component id id;
      Hashtbl.replace cyclic id ();
      roots := [ id ]
  | _ -> (
      try
        let successors = Hashtbl.create 8 in
        List.iter
          (fun (id, _, _, tree) ->
            let found =
              ref
                (mentioned_members core functions []
                   (Core.global core id).Core.type_)
            in
            let rec visit count = function
              | Core.Bind rest -> visit (count + 1) rest
              | Core.Bound (term, rest) ->
                  found := clause_mentions 8 count !found term;
                  visit (count + 1) rest
              | Core.Body term -> found := clause_mentions 8 count !found term
              | Core.Split { branches; _ } ->
                  Iarray.iter
                    (function
                      | Some (fields, subtree) -> visit (count + fields) subtree
                      | None -> ())
                    branches
              | Core.Split_literal { cases; fallback; _ } ->
                  Iarray.iter (fun (_, subtree) -> visit count subtree) cases;
                  visit count fallback
              | Core.Copattern { fields; _ } ->
                  Iarray.iter (fun field -> found := field :: !found) fields
              | Core.Unreachable -> ()
            in
            Core.tick core;
            visit 0 tree;
            Hashtbl.replace successors id
              (List.filter (fun other -> group_member other functions) !found))
          functions;
        (* Tarjan's algorithm over the group, which is bounded by its size. *)
        let index = Hashtbl.create 8 and low = Hashtbl.create 8 in
        let stack = ref [] and counter = ref 0 in
        let rec connect id =
          Hashtbl.replace index id !counter;
          Hashtbl.replace low id !counter;
          incr counter;
          stack := id :: !stack;
          List.iter
            (fun next ->
              Core.tick core;
              if not (Hashtbl.mem index next) then (
                connect next;
                Hashtbl.replace low id
                  (min (Hashtbl.find low id) (Hashtbl.find low next)))
              else if not (Hashtbl.mem component next) then
                Hashtbl.replace low id
                  (min (Hashtbl.find low id) (Hashtbl.find index next)))
            (Option.value ~default:[] (Hashtbl.find_opt successors id));
          if Hashtbl.find low id = Hashtbl.find index id then (
            roots := id :: !roots;
            let rec pop () =
              match !stack with
              | member :: rest ->
                  stack := rest;
                  Hashtbl.replace component member id;
                  if member <> id then (
                    Hashtbl.replace cyclic id ();
                    pop ())
              | [] -> ()
            in
            pop ();
            if
              List.mem id
                (Option.value ~default:[] (Hashtbl.find_opt successors id))
            then Hashtbl.replace cyclic id ())
        in
        List.iter
          (fun (id, _, _, _) -> if not (Hashtbl.mem index id) then connect id)
          functions;
        roots := List.rev !roots
      with error ->
        restore ();
        raise error));
  (* Whether Agda has confirmed that a component terminates: one without a
     cycle at once, another once it is checked. *)
  let confirmed = Hashtbl.create 8 in
  (* A clause is recursive when it mentions a function of its own
     component. *)
  let recursive id count term =
    let root = Hashtbl.find_opt component id in
    List.exists
      (fun other -> Hashtbl.find_opt component other = root)
      (clause_mentions 8 count [] term)
  in
  (* Scan before reconstructing branch environments. Metavariables still
     need the regular walk to examine their instantiated terms. *)
  let rec has_calls tree =
    Core.tick core;
    match tree with
    | Core.Bind rest -> has_calls rest
    | Core.Bound (term, rest) -> may_call functions term || has_calls rest
    | Core.Split { branches; _ } ->
        Iarray.exists
          (function Some (_, subtree) -> has_calls subtree | None -> false)
          branches
    | Core.Split_literal { cases; fallback; _ } ->
        Iarray.exists (fun (_, subtree) -> has_calls subtree) cases
        || has_calls fallback
    | Core.Body term -> may_call functions term
    | Core.Unreachable | Core.Copattern _ -> false
  in
  (* While Agda checks a component, it unfolds only the functions whose
     termination it has confirmed: none of the component, and those of the
     components it calls that passed. *)
  let with_confirmed evaluate =
    List.iter
      (fun (id, _, (fn : Core.function_), tree) ->
        match Hashtbl.find_opt component id with
        | Some root when Hashtbl.mem confirmed root -> fn.Core.tree <- Some tree
        | _ -> ())
      functions;
    Fun.protect ~finally:remove evaluate
  in
  (* A definition by copatterns is defined by the functions of its fields.
     A call to it is a call to each of them, as Agda's clauses for those
     fields are clauses of the one function. *)
  let copatterns = Hashtbl.create 4 in
  List.iter
    (fun (id, _, _, tree) ->
      match copattern_of tree with
      | Some found -> Hashtbl.replace copatterns id found
      | None -> (
          (* An eta record's fields are defined by the same functions,
             though the definition is the constructor applied to them. *)
          match Session.Ids.find_opt e.session.copattern_fields id with
          | Some (record, fields) ->
              Hashtbl.replace copatterns id
                (record, Iarray.init (Array.length fields) (Array.get fields))
          | None -> ()))
    functions;
  let parents = Hashtbl.create 4 in
  Hashtbl.iter
    (fun id (record, fields) ->
      Iarray.iteri
        (fun field auxiliary ->
          if auxiliary <> Core.erased then
            Hashtbl.replace parents auxiliary (id, record, field))
        fields)
    copatterns;
  let rec leaves id =
    match Hashtbl.find_opt copatterns id with
    | None -> if group_member id functions then [ id ] else []
    | Some (_, fields) ->
        Iarray.fold_right
          (fun auxiliary found ->
            if auxiliary = Core.erased then found else leaves auxiliary @ found)
          fields []
  in
  (* How many recursive coinductive projections define a function, and the
     function whose type Agda reads for it. *)
  let rec depth id =
    match Hashtbl.find_opt parents id with
    | None -> (0, id)
    | Some (parent, record, field) ->
        let count, root = depth parent in
        ( (if coinductive_projection e record field then count + 1 else count),
          root )
  in
  let guarded_group =
    Options.guardedness e.options
    && List.exists (fun (id, _, _, _) -> fst (depth id) > 0) functions
  in
  (* The guardedness of a call from [caller] that is eliminated by
     [projections] recursive coinductive projections. *)
  let cutoff = Options.termination_depth e.options - 1 in
  (* Agda's guardedness of a call, the corner of its matrix: unknown in an
     argument of a function or a variable, and otherwise the number of
     recursive coinductive projections that define [caller] less the
     [projections] that eliminate the call. agx counts them in guarded groups
     only, where the corner can be evidence of termination. *)
  let corner ~guarded caller projections =
    if not guarded then Size_change.unknown
    else if not guarded_group then Size_change.decrease ~usable:true 0
    else
      let count, root = depth caller in
      if
        Options.without_k e.options
        (* The copattern planner has checked the record after all
           interval patterns. Its declared type can still end in PathP. *)
        && (not (Hashtbl.mem copatterns root))
        && not (ends_in_data e (Core.global core root).Core.type_value)
      then Size_change.unknown
      else Size_change.decr ~cutoff ~usable:true (count - projections)
  in
  (* A dependent field type may mention a sibling whose termination
     is still being checked. Only unfold confirmed components when
     reading structural parameters, and only for callers with calls. *)
  let structural = List.map (fun (id, _, _, _) -> (id, ref None)) functions in
  (* Every caller is a function of the group. Another would count every
     column. *)
  let outside = ref (Some None) in
  let structural_of caller =
    let cell =
      Option.value (List.assoc_opt caller structural) ~default:outside
    in
    match !cell with
    | Some known -> known
    | None ->
        let known =
          if Options.without_k e.options then
            let parameters =
              with_confirmed (fun () ->
                  structural_parameters e
                    (Core.global core caller).Core.type_value)
            in
            Some parameters
          else None
        in
        cell := Some known;
        known
  in
  let captured_slot capture slot =
    match capture with
    | Some capture when slot < Iarray.length capture -> Iarray.get capture slot
    | _ -> None
  in
  let structural_column caller =
    let capture = List.assoc_opt caller captures in
    let structural = structural_of caller in
    fun column ->
      Option.is_none (captured_slot capture column)
      &&
      match structural with
      | Some structural ->
          column < Array.length structural && structural.(column)
      | None -> true
  in
  let opaque = Core.eval core [] (Core.Def Core.erased) in
  let graph = ref (Size_change.create ~cutoff ()) in
  (* The environment, its size, the types of the variables, and the
     variables usable for size decrease at the leaf whose calls are being
     compared. *)
  let no_leaf = ([], 0, [], lazy []) in
  let current = ref no_leaf in
  let sized = Sizes.active e in
  let sizes =
    match Session.builtin e "SIZESUC" with
    | Some successor when sized ->
        {
          successor;
          bound =
            (fun level ->
              let env, size, types, usable = !current in
              match List.assoc_opt level types with
              | Some type_
                when level < size && List.mem level (Lazy.force usable) -> (
                  (* Read the type at the leaf, where splits may have
                     refined the variables it mentions. *)
                  let type_ = Core.eval core env (Core.quote core size type_) in
                  match Sizes.size_type e type_ with
                  | Some (Some above) -> Some above
                  | _ -> None)
              | _ -> None);
        }
    | _ -> no_sizes
  in
  let context =
    {
      store = core;
      zero = Option.value ~default:(-1) (Session.builtin e "ZERO");
      suc = Option.value ~default:(-1) (Session.builtin e "SUC");
      offset =
        (fun constructor ->
          (* Agda's [offsetFromConstructor]: a constructor of a record with
             eta, or of one not declared inductive, is not above its
             fields. *)
          let data = (Core.constructor_info core constructor).Core.datatype in
          match Session.datatype_of e data with
          | Some { Core.record = true; _ }
            when Core.eta_record core data
                 || not (Session.Ids.mem e.session.inductive_records data) ->
              0
          | _ -> 1);
      sizes;
      cutoff;
    }
  in
  (* Agda's call matrix: a row for each argument of the call and a column for
     each parameter of the caller, after the corner. *)
  let rec record ~corner caller parameters size callee arguments =
    (* Agda's graph has only the calls inside the component. *)
    if Hashtbl.find_opt component callee = Hashtbl.find_opt component caller
    then record_inside ~corner caller parameters size callee arguments
  and record_inside ~corner caller parameters size callee arguments =
    let arguments = Array.of_list arguments in
    let parameters = Array.of_list parameters in
    let counts = structural_column caller in
    (match List.assoc_opt callee captures with
    | None -> ()
    | Some capture ->
        for
          row = 0 to min (Array.length arguments) (Iarray.length capture) - 1
        do
          if Option.is_some (Iarray.get capture row) then
            arguments.(row) <- opaque
        done);
    let rows = Array.length arguments + 1
    and columns = Array.length parameters + 1 in
    let base row column =
      if not (counts column) then Size_change.unknown
      else compare_term context size arguments.(row) parameters.(column)
    in
    let relation row column =
      if row = 0 || column = 0 then
        if row = 0 && column = 0 then corner else Size_change.unknown
      else base (row - 1) (column - 1)
    in
    let matrix =
      if Size_change.uses_dense_rows ~rows ~columns then
        Size_change.matrix ~rows ~columns relation
      else
        (* Only a variable with the same rigid head relates to a bare
           parameter. Every other argument keeps the complete comparison. *)
        let variables = Hashtbl.create columns in
        let other = ref [] and every = ref [] in
        for column = Array.length parameters - 1 downto 0 do
          if counts column then every := column :: !every;
          match Core.force core parameters.(column) with
          | _ when not (counts column) -> ()
          | Core.VRigid (level, []) ->
              let previous =
                Option.value ~default:[] (Hashtbl.find_opt variables level)
              in
              Hashtbl.replace variables level (column :: previous)
          | _ -> other := column :: !other
        done;
        Size_change.matrix_rows ~rows ~columns (fun row emit ->
            if row = 0 then (
              if corner <> Size_change.unknown then emit 0 corner)
            else
              let row = row - 1 in
              let emit column order = emit (column + 1) order in
              match Core.force core arguments.(row) with
              | Core.VRigid (level, _) ->
                  let rec merge left right =
                    match (left, right) with
                    | col :: next, [] ->
                        emit col Size_change.le;
                        merge next []
                    | col :: next, head :: _ when col < head ->
                        emit col Size_change.le;
                        merge next right
                    | _, col :: next ->
                        let order = base row col in
                        if order <> Size_change.unknown then emit col order;
                        merge left next
                    | [], [] -> ()
                  in
                  merge
                    (Option.value ~default:[]
                       (Hashtbl.find_opt variables level))
                    !other [@nontail]
              | _ ->
                  let rec each = function
                    | [] -> ()
                    | col :: rest ->
                        let order = base row col in
                        if order <> Size_change.unknown then emit col order;
                        each rest
                  in
                  each !every [@nontail])
    in
    Size_change.add !graph ~caller ~callee matrix
  in
  let rec identity size =
    if size = 0 then []
    else { Core.operand_raw = Core.VRigid (size - 1, []) } :: identity (size - 1)
  in
  (* Only the group or a definition that can inline can introduce a call.
     Read back the full syntax on any possible hit, including a flexible
     head. A negative result is local to this inspection. *)
  let first_member =
    List.fold_left (fun first (id, _, _, _) -> min first id) max_int functions
  in
  let possible_call id =
    id >= first_member
    && (group_member id functions || Session.Ids.mem e.session.inline id)
  in
  (* Whether the value can reach a definition at or after the first member,
     or an unsolved metavariable, without evaluating anything. A definition
     completed before the group's first id only mentions earlier ids, so it
     cannot unfold to a possible call; evaluation rules only add those
     definitions and the arguments they are given. Every later definition
     and every unsolved metavariable counts as a possible call. The walk
     reads each solved metavariable once and stops after [scan_limit]
     nodes, answering that a call is possible. *)
  let scan_limit = 1 lsl 16 in
  let may_reach_member env term =
    let remaining = ref scan_limit and read = ref [] in
    let exception Possible in
    let step () =
      decr remaining;
      if !remaining < 0 then raise Possible
    in
    let rec value = function
      | Core.VRigid (_, spine) -> elims spine
      | Core.VFlex _ -> raise Possible
      | Core.VDef (id, spine)
      | Core.VField_transport (id, spine)
      | Core.VBlocked (id, spine, _)
      | Core.VCall (id, spine, _) ->
          if id >= first_member then raise Possible;
          step ();
          elims spine
      | Core.VCon (_, fields) ->
          step ();
          Core.iter_values core value fields
      | Core.VLam (binder, closure) ->
          step ();
          binder_terms binder;
          closure_terms closure
      | Core.VPi (binder, domain, closure) ->
          step ();
          binder_terms binder;
          value domain;
          closure_terms closure
      | Core.VSort (Core.VUniverse v | Core.VProposition v | Core.VStrict v) ->
          value v
      | Core.VLevel (_, atoms) -> List.iter (fun (atom, _) -> value atom) atoms
      | Core.VSort
          ( Core.VOmega _ | Core.VStrict_omega _ | Core.VProposition_omega _
          | Core.VInterval_universe | Core.VLevel_universe | Core.VSize_universe
            )
      | Core.VLit _ ->
          ()
    and elims spine =
      List.iter
        (function
          | Core.EApp v ->
              let v = Core.force_operand core v in
              value v
          | Core.EProj _ -> ())
        spine
    and closure_terms { Core.env; body } =
      List.iter (fun cell -> value (Core.force_operand core cell)) env;
      syntax body
    and binder_terms (binder : Core.binder) =
      Option.iter syntax binder.tactic;
      match binder.transport_levels with
      | Core.Open_levels (a, b) ->
          syntax a;
          syntax b
      | Core.Unknown_levels | Core.Closed_levels _ -> ()
    and syntax term =
      step ();
      match term with
      | Core.Def id -> if id >= first_member then raise Possible
      | Core.Meta meta -> (
          match core.Core.metas.(meta).Core.solution with
          | None -> raise Possible
          | Some solution ->
              if not (List.mem meta !read) then (
                read := meta :: !read;
                value solution))
      | Core.Var _ | Core.Con _ | Core.Lit _
      | Core.Sort
          ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
          | Core.Interval_universe | Core.Level_universe | Core.Size_universe )
        ->
          ()
      | Core.Lam (binder, body) ->
          binder_terms binder;
          syntax body
      | Core.Pi (binder, domain, body) ->
          binder_terms binder;
          syntax domain;
          syntax body
      | Core.App (fn, argument) ->
          syntax fn;
          syntax argument
      | Core.Proj (record, _, _) -> syntax record
      | Core.Sort (Core.Universe l | Core.Proposition l | Core.Strict l) ->
          syntax l
    in
    match
      List.iter (fun cell -> value (Core.force_operand core cell)) env;
      syntax term
    with
    | () -> false
    | exception Possible -> true
  in
  let expand_meta size env term =
    if
      core.Core.faces.path >= 0
      && core.operand_capture = None
      && (not (Core.rewriting_active core))
      && not (may_reach_member env term)
    then Null
    else
      let value = Core.eval core env term in
      if
        core.Core.faces.path >= 0
        && core.operand_capture = None
        && (not (Core.rewriting_active core))
        && not (Core.readback_may_call core size possible_call value)
      then Null
      else This (Core.quote core size value)
  in
  let expansion_size term =
    let seen = Visited.create () in
    (* A failed check stops the entire traversal, so every hit available
       to a later sibling has already been shown to be meta-free. *)
    let rec meta_free = function
      | Core.Meta _ -> false
      | Core.App (fn, argument) as term ->
          Visited.visit core seen term ~hit:true (fun () ->
              meta_free fn && meta_free argument)
          [@nontail]
      | Core.Lam (_, body) -> meta_free body
      | Core.Pi (_, domain, body) -> meta_free domain && meta_free body
      | Core.Proj (record, _, _) -> meta_free record
      | Core.Sort
          (Core.Universe level | Core.Proposition level | Core.Strict level) ->
          meta_free level
      | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
      | Core.Sort
          ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
          | Core.Interval_universe | Core.Level_universe | Core.Size_universe )
        ->
          true
    in
    if not (meta_free term) then `Pending
    else if Array.length seen.entries = 0 then `Small
    else `Large
  in
  (* Keep variables, constructors, solved metas, and canonical projections.
     The opaque fallback prevents an ordinary function call such as
     [pred (suc n)] from contributing evidence about [n]. Forcing a
     coinductive value does not make it smaller, so the projections of a
     coinductive record are opaque too. *)
  let canonical_projection id =
    match Session.Ids.find_opt e.session.fields id with
    | Some (record, field) -> (
        match Session.datatype_of e record with
        | Some
            {
              Core.record = true;
              Core.defined = true;
              Core.parameters;
              Core.projections;
              Core.irrelevant;
              _;
            }
          when (not (Session.Ids.mem e.session.coinductive record))
               && field >= 0
               && field < Array.length projections
               && field < Array.length irrelevant
               && projections.(field) = id
               && not irrelevant.(field) ->
            Some (parameters, field)
        | _ -> None)
    | None -> None
  in
  let rec receiver parameters arguments =
    match (parameters, arguments) with
    | 0, record :: rest -> Some (record, rest)
    | parameters, _ :: rest when parameters > 0 ->
        Core.tick core;
        receiver (parameters - 1) rest
    | _ -> None
  in
  let rec shape env term =
    match term with
    | Core.Var index -> Core.force_operand core (List.nth env index)
    | Core.Con _ | Core.Lit _ | Core.Meta _ -> Core.eval core env term
    | Core.App _ -> (
        let head, arguments = Core.spine_view [] term in
        match head with
        | Core.Var _ | Core.Con _ -> apply_shapes env (shape env head) arguments
        | Core.Proj (record, field, projection) ->
            projected env record field projection ~canonical:false arguments
        | Core.Meta _ -> (
            match (Core.eval core [] head, arguments) with
            | Core.VLam (_, closure), first :: rest ->
                (* Substitution must preserve the solution's syntax. In
                   particular [pred (suc n)] gives no descent even when
                   inferred for an omitted argument. *)
                let depth = Core.depth core in
                Core.enter core;
                let result =
                  solution_shape env
                    ({ Core.operand_raw = shape env first } :: closure.Core.env)
                    closure.body rest
                in
                Core.restore_depth core depth;
                result
            | _ -> Core.eval core env term)
        | Core.Def id when id = sizes.successor && List.length arguments = 1 ->
            Core.apply core (Core.eval core [] head)
              (shape env (List.hd arguments))
        | Core.Def id
          when core.faces.path >= 0
               && (Core.global core id).Core.definition
                  = Core.Primitive Core.Path_apply -> (
            match arguments with
            | [ _; _; x; y; path; point ] -> (
                match shape env path with
                | Core.VCon (id, fields) -> line_shape env path point id fields
                | value -> path_field env path (shape env x) (shape env y) value
                )
            | _ -> opaque)
        | Core.Def id when Session.Ids.mem e.session.inline id ->
            look_through env term
        | Core.Def id -> (
            match canonical_projection id with
            | Some (parameters, field) -> (
                match receiver parameters arguments with
                | Some (record, rest) ->
                    projected env record field id ~canonical:true rest
                | None -> opaque)
            | None -> opaque)
        | _ -> opaque)
    | Core.Proj (record, field, projection) ->
        projected env record field projection ~canonical:false []
    | Core.Def id when Session.Ids.mem e.session.inline id ->
        look_through env term
    | Core.Lam _ -> (
        match
          eta_contract (Core.instantiate_solved core (List.length env) term)
        with
        | Core.Lam _ -> opaque
        | contracted -> shape env contracted)
    | Core.Def _ | Core.Pi _ | Core.Sort _ -> opaque
  (* Agda compares the interval of an IApply with the corresponding
     interval pattern, alongside the ordinary constructor arguments. Only
     rebuild a direct line at the same rigid coordinate as a real split.
     The coordinate contributes equality, never a decrease. *)
  and line_shape env path point constructor fields =
    match (Core.spine_view [] path, point) with
    | (Core.Con id, _), Core.Var index when id = constructor -> (
        match Core.force_operand core (List.nth env index) with
        | Core.VRigid (slot, []) as coordinate ->
            let info = Core.constructor_info core id in
            let same_line value =
              Core.tick core;
              match Core.observed core value with
              | Core.VCon
                  (other, { Core.operand_raw = Core.VRigid (i, []) } :: args)
                when other = id && i = slot ->
                  Core.charge core info.Core.fields;
                  List.compare_length_with args info.fields = 0
              | _ -> false
            in
            let leaf, _, _, _ = !current in
            Core.charge core info.fields;
            if
              Session.Ids.mem e.session.higher_inductive info.datatype
              && List.compare_length_with fields info.fields = 0
              && List.exists
                   (fun cell -> same_line (Core.force_operand core cell))
                   leaf
            then Core.VCon (id, { Core.operand_raw = coordinate } :: fields)
            else opaque
        | _ -> opaque)
    | _ -> opaque
  (* Distinguish an ordinary argument of a path-valued field from
     a previously applied interval. *)
  and path_field env syntax x y path =
    (* Recognise only ordinary applications of the original variable.
       Calls in the arguments and both endpoints are scanned separately. *)
    let rec direct p syntax spine =
      Core.tick core;
      match (syntax, spine) with
      | Core.App (fn, _), Core.EApp _ :: rest -> direct p fn rest
      | Core.Var index, [] -> (
          match Core.force_operand core (List.nth env index) with
          | Core.VRigid (k, []) -> k = p
          | _ -> false)
      | _ -> false
    in
    match (x, y, path) with
    | ( Core.VRigid (_, [ Core.EApp _ ]),
        Core.VRigid (_, [ Core.EApp _ ]),
        Core.VRigid (p, []) )
      when direct p syntax [] ->
        (* A path field [p : f a ≡ g b] applied to an interval still
           has head p. Only the surrounding constructor can justify a
           decrease. The call walk checks both endpoints and the index. *)
        Core.VRigid (p, [ Core.EApp { Core.operand_raw = opaque } ])
    | ( Core.VCon (left, xs),
        Core.VCon (right, ys),
        Core.VRigid (p, (_ :: _ as spine)) )
      when left = right && direct p syntax spine ->
        (* The two endpoints can be built with the same constructor.
           Compare the applied field with its pattern, not either endpoint.
           Extra interval arguments on a split must not count as fields. *)
        let arity = (Core.constructor_info core left).Core.fields in
        Core.charge core arity;
        if
          List.compare_length_with xs arity = 0
          && List.compare_length_with ys arity = 0
        then Core.VRigid (p, Core.EApp { Core.operand_raw = opaque } :: spine)
        else opaque
    | ( Core.VRigid (_, []),
        Core.VRigid (_, []),
        Core.VRigid (p, ([ Core.EApp _ ] as spine)) )
      when direct p syntax spine ->
        (* Agda's compareTerm' treats a variable followed by ordinary
           and interval applications as that variable. A lifted helper
           can pass [p s i] through without seeing the caller's split.
           The two applications add no descent. Only the caller's
           constructor pattern can make the field strictly smaller. *)
        Core.VRigid (p, Core.EApp { Core.operand_raw = opaque } :: spine)
    | Core.VRigid (a, []), Core.VRigid (b, []), Core.VRigid (p, spine)
      when List.for_all
             (fun elimination ->
               Core.tick core;
               match elimination with
               | Core.EApp _ -> true
               | Core.EProj _ -> false)
             spine ->
        smaller_face env ~applied:false a b p spine
    | ( Core.VRigid (a, [ Core.EApp _ ]),
        Core.VRigid (b, [ Core.EApp _ ]),
        Core.VRigid (p, ([ Core.EApp _ ] as spine)) )
      when direct p syntax spine ->
        smaller_face env ~applied:true a b p spine
    | _ -> opaque
  and smaller_face env ~applied a b p spine =
    let member slot fields =
      Core.exists_value core
        (fun field ->
          Core.tick core;
          match field with Core.VRigid (k, []) -> k = slot | _ -> false)
        fields
    in
    let contains_fields value =
      Core.tick core;
      match value with
      | Core.VCon (ctor, args) ->
          let info = Core.constructor_info core ctor in
          Session.Ids.mem e.session.higher_inductive info.Core.datatype
          &&
          let length = List.length args in
          Core.charge core length;
          let dimensions = length - info.fields in
          (* An ordinary application consumes no dimension. For
             iterated paths keep the original bound of n - 1. *)
          (if applied then dimensions = 1 || dimensions = 2
           else
             dimensions >= 2
             && List.compare_length_with spine (dimensions - 2) <= 0)
          &&
          let fields = Context.drop dimensions args in
          member p fields && member a fields && member b fields
      | _ -> false
    in
    (* Quoting an inferred argument already applied the split. Its
       calls run under an identity environment to avoid applying that
       substitution twice. Rigid levels still name the same fields
       in this leaf, including under the solution's lambdas. *)
    let leaf, size, types, _ = !current in
    (* A lifted helper takes the path and its endpoints as parameters.
       Preserve its rigid head through one or two interval applications
       only when its declared endpoints are the very same variables.
       This contributes no decrease. Its caller must still show descent. *)
    let parameter () =
      let endpoints domain =
        match Session.path_type e domain with
        | Some (_, _, Core.VRigid (x, []), Core.VRigid (y, [])) ->
            x = a && y = b
        | _ -> false
      in
      (not applied)
      &&
      match (spine, List.assoc_opt p types) with
      | [], Some domain -> endpoints domain
      | [ Core.EApp _ ], Some domain -> (
          match Session.path_type e domain with
          | Some (_, family, _, _) ->
              endpoints (Core.apply core family (Core.VRigid (size, [])))
          | _ -> false)
      | _ -> false
    in
    if
      List.exists
        (fun cell -> contains_fields (Core.force_operand core cell))
        env
      || leaf != env
         && List.exists
              (fun cell -> contains_fields (Core.force_operand core cell))
              leaf
      || parameter ()
    then Core.VRigid (p, Core.EApp { Core.operand_raw = opaque } :: spine)
    else opaque
  and solution_shape env bound body arguments =
    Core.tick core;
    match (body, arguments) with
    | Core.Lam (_, body), arg :: rest ->
        solution_shape env
          ({ Core.operand_raw = shape env arg } :: bound)
          body rest
    | _, [] -> shape bound body
    | _ -> apply_shapes env (shape bound body) arguments
  and apply_shapes env fn arguments =
    List.fold_left
      (fun fn argument -> Core.apply core fn (shape env argument))
      fn arguments
  (* An argument is compared through the functions looked through as
     INLINE, as their calls are. *)
  and look_through env term =
    let unfolded = unfold_inline e core ~kept:(fun _ _ -> false) 16 term in
    if unfolded == term then opaque else shape env unfolded
  and projected env record field projection ~canonical arguments =
    match Core.force core (shape env record) with
    | Core.VCon _ as value when arguments = [] ->
        Core.project core value field projection
    | Core.VRigid (_, []) as value
      when canonical
           ||
           match canonical_projection projection with
           | Some (_, index) -> index = field
           | None -> false ->
        (* Keep the projection and any applications on the rigid receiver.
           They never supply a decrease of their own. Do not apply a field
           selected from a constructor, which could compute an arbitrary call. *)
        apply_shapes env (Core.project core value field projection) arguments
    | _ -> opaque
  in
  (* A path can equate a point constructor with one of its fields. A
     forced occurrence of that constructor therefore gives no structural
     descent. Keep real splits and the ordinary constructors around a
     dotted higher constructor visible. *)
  let rec forced_shape env term =
    match Core.spine_view [] term with
    | Core.Con id, _
      when Session.Ids.mem e.session.higher_inductive
             (Core.constructor_info core id).Core.datatype ->
        opaque
    | ((Core.Con _ | Core.Def _) as head), arguments ->
        List.fold_left
          (fun value argument ->
            Core.tick core;
            Core.apply core value (forced_shape env argument))
          (Core.eval core env head) arguments
    | _ -> shape env term
  in
  (* Solved metavariables in an argument, such as inferred types, are read
     through before deciding whether inlining may drop the argument. *)
  let rec solved level env term =
    match term with
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
    | Core.Meta _ | Core.App _ -> (
        match (fst (Core.spine_view [] term), term) with
        | Core.Meta meta, _ when Core.meta_solved core meta ->
            Core.quote core level (Core.eval core env term)
        | _, Core.App (fn, argument) ->
            Core.App (solved level env fn, solved level env argument)
        | _ -> term)
    | Core.Lam (binder, body) ->
        Core.Lam
          ( binder,
            solved (level + 1)
              ({ Core.operand_raw = Core.VRigid (level, []) } :: env)
              body )
    | Core.Pi (binder, domain, body) ->
        Core.Pi
          ( Core.map_binder_terms (solved level env) binder,
            solved level env domain,
            solved (level + 1)
              ({ Core.operand_raw = Core.VRigid (level, []) } :: env)
              body )
    | Core.Proj (record, field, projection) ->
        Core.Proj (solved level env record, field, projection)
    | Core.Sort (Core.Universe level') ->
        Core.Sort (Core.Universe (solved level env level'))
    | Core.Sort (Core.Proposition level') ->
        Core.Sort (Core.Proposition (solved level env level'))
    | Core.Sort (Core.Strict level') ->
        Core.Sort (Core.Strict (solved level env level'))
  in
  let inlined ?visit_unused env size term =
    unfold_inline ?visit_unused e core
      ~kept:(fun depth argument ->
        may_call functions argument
        &&
        let rec rigid count env =
          if count = depth then env
          else
            rigid (count + 1)
              ({ Core.operand_raw = Core.VRigid (size + count, []) } :: env)
        in
        may_call functions (solved (size + depth) (rigid 0 env) argument))
      16 term
  in
  let guarding = Hashtbl.create 4 in
  let guarding record field =
    match Hashtbl.find_opt guarding (record, field) with
    | Some answer -> answer
    | None ->
        let answer = coinductive_projection e record field in
        Hashtbl.replace guarding (record, field) answer;
        answer
  in
  (* The head of a term and its eliminations in order. A projection is an
     elimination of its record whether it is written as a projection or as
     the application of the projection function. *)
  let rec view term =
    let head, arguments = Core.spine_view [] term in
    let applied = List.map (fun argument -> Apply argument) arguments in
    match head with
    | Core.Proj (record, field, projection) ->
        let owner =
          match Session.Ids.find_opt e.session.fields projection with
          | Some (owner, _) -> owner
          | None -> -1
        in
        let head, eliminations = view record in
        (head, eliminations @ (Project (owner, field) :: applied))
    | Core.Def projection -> (
        (* What opening a record module makes of a field projects too, as
           [_==_ {{r}}] after [open Eq {{...}}] is Agda's [r .==]. A copy
           given a variable for the value no longer takes it. *)
        let site =
          if Session.Ids.mem e.session.bound_copies projection then None
          else Session.projection_site e projection
        in
        match site with
        | Some (origin, position) when List.length arguments > position -> (
            match Session.Ids.find_opt e.session.fields origin with
            | Some (owner, field) ->
                let receiver = List.nth arguments position in
                let rest = List.filteri (fun i _ -> i > position) arguments in
                let head, eliminations = view receiver in
                ( head,
                  eliminations
                  @ Project (owner, field)
                    :: List.map (fun argument -> Apply argument) rest )
            | None -> (head, applied))
        | _ -> (head, applied))
    | _ -> (head, applied)
  in
  (* An instance that search found stands in the clause as the term the
     search found, as in Agda's clause: the solution's value has already
     unfolded it, which would hide the call to the instance and its fields. *)
  let rec has_found = function
    | Core.Meta meta -> Session.Ids.mem e.session.instance_terms meta
    | Core.App (fn, argument) -> has_found fn || has_found argument
    | Core.Lam (_, body) | Core.Proj (body, _, _) -> has_found body
    | Core.Pi (_, domain, body) -> has_found domain || has_found body
    | Core.Sort
        (Core.Universe level | Core.Proposition level | Core.Strict level) ->
        has_found level
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        false
  in
  let rec found_instances fuel term =
    match term with
    | Core.Meta _ | Core.App _ -> (
        let head, arguments = Core.spine_view [] term in
        let arguments = List.map (found_instances fuel) arguments in
        let apply head =
          List.fold_left (fun fn argument -> Core.App (fn, argument)) head
        in
        match head with
        | Core.Meta meta when fuel > 0 -> (
            match Session.Ids.find_opt e.session.instance_terms meta with
            | Some (count, found) when List.length arguments >= count ->
                Core.tick core;
                let given = Array.of_list (Context.take count arguments) in
                apply
                  (found_instances (fuel - 1) (substitute count given found))
                  (Context.drop count arguments)
            | _ -> apply head arguments)
        | head -> apply (found_instances fuel head) arguments)
    | Core.Lam (binder, body) -> Core.Lam (binder, found_instances fuel body)
    | Core.Pi (binder, domain, body) ->
        Core.Pi (binder, found_instances fuel domain, found_instances fuel body)
    | Core.Proj (record, field, projection) ->
        Core.Proj (found_instances fuel record, field, projection)
    | Core.Sort (Core.Universe level) ->
        Core.Sort (Core.Universe (found_instances fuel level))
    | Core.Sort (Core.Proposition level) ->
        Core.Sort (Core.Proposition (found_instances fuel level))
    | Core.Sort (Core.Strict level) ->
        Core.Sort (Core.Strict (found_instances fuel level))
    | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        term
  in
  let found_instances term =
    if Session.Ids.length e.session.instance_terms = 0 || not (has_found term)
    then term
    else found_instances 64 term
  in
  (* A projection of a call to a definition by copatterns is a call to the
     function of that field, given the arguments before and after the
     projection, as Agda's clauses for the field eliminate both: the
     recursive [xs == ys] in [_==_ {{eqList}} (x ∷ xs) (y ∷ ys)] calls the
     field's function with [xs] and [ys]. Guarded groups keep counting the
     projections that guard a call. *)
  let rec through_fields callee arguments = function
    | Apply argument :: rest ->
        through_fields callee (argument :: arguments) rest
    | Project (_, field) :: rest as eliminations -> (
        match Hashtbl.find_opt copatterns callee with
        | Some (_, fields)
          when field < Iarray.length fields
               && Iarray.get fields field <> Core.erased ->
            through_fields (Iarray.get fields field) arguments rest
        | _ -> (callee, List.rev arguments, eliminations))
    | [] -> (callee, List.rev arguments, [])
  in
  let projected eliminations =
    List.exists (function Project _ -> true | Apply _ -> false) eliminations
  in
  let rec path_call head eliminations extra =
    match (head, eliminations) with
    | ( Core.Def id,
        Apply level
        :: Apply family
        :: Apply left
        :: Apply right
        :: Apply path
        :: Apply point
        :: rest )
      when (Core.global core id).Core.definition
           = Core.Primitive Core.Path_apply ->
        (* An interval pattern occupies a column, followed by the
           arguments of the family. Also scan the four implicit terms
           for calls, outside the guarded position. *)
        Core.tick core;
        let head, prefix = view path in
        path_call head
          (prefix @ (Apply point :: rest))
          ((level, family, left, right) :: extra)
    | _ -> (head, eliminations, extra)
  in
  let projected_call head eliminations =
    match path_call head eliminations [] with
    | Core.Def callee, eliminations, extra when group_member callee functions ->
        let target, arguments, rest = through_fields callee [] eliminations in
        if
          (target <> callee || (extra <> [] && rest = []))
          && group_member target functions
        then Field (target, arguments, List.rev extra, rest)
        else Ordinary
    | _ -> Ordinary
  in
  let rec applies_path = function
    | Core.App (fn, _) -> applies_path fn
    | Core.Def id ->
        (Core.global core id).Core.definition = Core.Primitive Core.Path_apply
    | _ -> false
  in
  let field_call term =
    match term with
    | Core.App _
      when (not guarded_group) && core.faces.path >= 0 && applies_path term ->
        let head, eliminations = view term in
        projected_call head eliminations
    | (Core.App _ | Core.Proj _)
      when (not guarded_group) && Hashtbl.length copatterns > 0 ->
        let head, eliminations = view term in
        if projected eliminations then projected_call head eliminations
        else Ordinary
    | _ -> Ordinary
  in
  let bind_count id =
    let rec binds = function Core.Bind rest -> 1 + binds rest | _ -> 0 in
    List.fold_left
      (fun found (other, _, _, tree) ->
        if other = id then binds tree else found)
      0 functions
  in
  (* Only a variable or a constructor applied to variables gives the selected
     branch its original structural arguments without unfolding a call. *)
  let variable = function Core.Var _ -> true | _ -> false in
  let direct term =
    Core.tick core;
    match Core.spine_view [] term with
    | Core.Var _, [] -> true
    | Core.Con _, fields -> List.for_all variable fields
    | _ -> false
  in
  (* Agda's [tryReduceNonRecursiveClause]: a call to a function of the
     caller's strongly connected component is replaced by the right side of
     the clause its arguments select, when that clause mentions no function
     of the component. The call then disappears, and the calls in an
     argument remain only where the right side uses that argument. *)
  let reduce_away ?field caller callee env arguments =
    let inputs = arguments in
    match
      ( List.find_opt (fun (other, _, _, _) -> other = callee) functions,
        Hashtbl.find_opt component caller )
    with
    | Some (_, _, _, tree), Some root
      when Hashtbl.find_opt component callee = Some root ->
        let recursive = recursive callee in
        (* [values] are the matched values, newest first, [sources] the
           argument each was taken from, and [bound] the local definitions
           on the path with the number of variables in their scope. *)
        let rec select tree values count sources bound arguments =
          Core.tick core;
          match tree with
          | Core.Bind rest -> (
              match arguments with
              | argument :: remaining ->
                  select rest
                    (lazy
                       (with_confirmed (fun () ->
                            Core.force core (Core.eval core env argument)))
                    :: values)
                    (count + 1) (Some argument :: sources) bound remaining
              | [] -> None)
          | Core.Bound (term, rest) ->
              if recursive count term then None
              else
                (* A local definition uses the arguments it mentions, which
                   [used] finds through [bound]. *)
                select rest
                  (lazy
                     (Core.eval core
                        (List.map
                           (fun value ->
                             { Core.operand_raw = Lazy.force value })
                           values)
                        term)
                  :: values)
                  (count + 1) (None :: sources) ((count, term) :: bound)
                  arguments
          | Core.Body term when Option.is_some field -> (
              (* A mixed branch captures variables and may leave trailing
                 arguments for the helper. Require a saturated receiver. *)
              match (field, Core.spine_view [] term) with
              | Some ((owner, index), parameters, size), (Core.Def helper, args)
                when List.for_all variable args -> (
                  match Hashtbl.find_opt copatterns helper with
                  | Some (data, fields)
                    when data = owner && index >= 0
                         && index < Iarray.length fields
                         && bind_count helper
                            = List.length args + List.length arguments -> (
                      let target = Iarray.get fields index in
                      match Hashtbl.find_opt component target with
                      | Some id when Hashtbl.mem confirmed id -> Some []
                      | Some id
                        when id = root && arguments <> [] && target <> caller
                             && (not (Hashtbl.mem copatterns target))
                             && List.for_all direct inputs
                             && List.for_all
                                  (fun (_, term) -> direct term)
                                  bound ->
                          (* Keep the edge inside the component. The caller
                             still visits every argument, including endpoints. *)
                          let captured = function
                            | Core.Var i -> Lazy.force (List.nth values i)
                            | _ -> opaque
                          in
                          record
                            ~corner:(corner ~guarded:false caller 0)
                            caller (Lazy.force parameters) size target
                            (List.map captured args
                            @ List.map (shape env) arguments);
                          Some []
                      | _ -> None)
                  | _ -> None)
              | _ -> None)
          | Core.Body term ->
              if recursive count term then None
              else
                (* A local definition uses the variables it mentions only
                   where the right side, or a later definition it uses,
                   uses it. [bound] holds the newest first; the variable of
                   one bound with [scope] variables in scope has index
                   [count - 1 - scope] here. *)
                let needed =
                  List.fold_left
                    (fun needed (scope, other) ->
                      if
                        Core.free_in (count - 1 - scope) term
                        || List.exists
                             (fun (outer, body) ->
                               Core.free_in (outer - 1 - scope) body)
                             needed
                      then (scope, other) :: needed
                      else needed)
                    [] bound
                in
                let used index =
                  Core.free_in index term
                  || List.exists
                       (fun (scope, other) ->
                         index >= count - scope
                         && Core.free_in (index - (count - scope)) other)
                       needed
                in
                (* An argument that is the whole right side keeps the
                   guardedness of the call. *)
                let direct index =
                  match term with Core.Var other -> other = index | _ -> false
                in
                let _, found =
                  List.fold_left
                    (fun (index, found) source ->
                      ( index + 1,
                        match source with
                        | Some argument
                          when used index
                               && not
                                    (List.exists
                                       (fun (other, _) -> other == argument)
                                       found) ->
                            (argument, direct index) :: found
                        | _ -> found ))
                    (0, []) sources
                in
                Some
                  (found
                  @ List.map (fun argument -> (argument, false)) arguments)
          | Core.Unreachable | Core.Copattern _ -> None
          | Core.Split_literal { slot; cases; fallback } -> (
              match Lazy.force (List.nth values (count - 1 - slot)) with
              | Core.VLit literal ->
                  select
                    (Core.literal_branch core cases fallback literal 0
                       (Iarray.length cases))
                    values count sources bound arguments
              | _ -> None)
          | Core.Split { slot; data; branches; _ } -> (
              let scrutinee = Lazy.force (List.nth values (count - 1 - slot))
              and source = List.nth sources (count - 1 - slot) in
              let branch ordinal fields =
                match Iarray.get branches ordinal with
                | Some (fields_count, subtree)
                  when List.length fields = fields_count ->
                    select subtree
                      (lazy_fields core fields @ values)
                      (count + fields_count)
                      (List.map (fun _ -> source) fields @ sources)
                      bound arguments
                | _ -> None
              in
              match scrutinee with
              | Core.VCon (constructor, fields) ->
                  branch (Core.constructor_info core constructor).Core.ordinal
                    fields
              | Core.VLit ((Core.Nat _ | Core.Wide_nat _) as number) -> (
                  match (Session.builtin e "ZERO", Session.builtin e "SUC") with
                  | Some zero, _ when Core.natural_zero number ->
                      branch (Core.constructor_info core zero).Core.ordinal []
                  | _, Some suc when not (Core.natural_zero number) ->
                      branch (Core.constructor_info core suc).Core.ordinal
                        [
                          {
                            Core.operand_raw =
                              Core.VLit (Core.natural_pred number);
                          };
                        ]
                  | _ -> None)
              | (Core.VRigid _ | Core.VDef _ | Core.VBlocked _)
                when Core.eta_record core data
                     &&
                     match scrutinee with
                     | Core.VBlocked (id, _, blocker) ->
                         blocker = Core.undefined id
                         && Hashtbl.find_opt component id = Some root
                     | _ -> true ->
                  (* The hidden tree of a recursive call blocks reduction,
                     but an eta record still splits into projections.
                     [branch] keeps the original call as the source of
                     each field used by the selected clause. *)
                  let info = Core.datatype_info core data in
                  let fields = ref [] in
                  Array.iteri
                    (fun field projection ->
                      fields :=
                        {
                          Core.operand_raw =
                            Core.project core scrutinee field projection;
                        }
                        :: !fields)
                    info.Core.projections;
                  branch 0 !fields
              | _ -> None)
        in
        select tree [] 0 [] [] arguments
    | _ -> None
  in
  (* For an implicit path endpoint, follow a single constructor split
     directly to its generated with-function. Keep the arguments of the
     original call visible to the ordinary walk. Only variables passed
     unchanged to the helper can witness structural descent. *)
  let forward caller parameters env size term =
    let follow callee bindings count body =
      match Core.spine_view [] body with
      | Core.Def helper, arguments
        when Hashtbl.find_opt component helper
             = Hashtbl.find_opt component caller
             && not (List.exists (recursive callee count) arguments) ->
          let argument = function
            | Core.Var index -> shape env (List.nth bindings index)
            | _ -> opaque
          in
          record
            ~corner:(corner ~guarded:false caller 0)
            caller (Lazy.force parameters) size helper
            (List.map argument arguments);
          true
      | _ -> false
    in
    let rec select callee bindings count args tree =
      Core.tick core;
      match (tree, args) with
      | Core.Bind rest, arg :: args ->
          select callee (arg :: bindings) (count + 1) args rest
      | Core.Split { slot; data; branches; index_refinements = None }, []
        when slot = count - 1 && Session.Ids.mem e.session.higher_inductive data
        -> (
          match
            Session.point_with e callee data (Iarray.get branches) bindings
          with
          | Some (env, term) -> follow callee env (List.length env) term
          | None -> false)
      | _ -> false
    in
    match Core.spine_view [] term with
    | Core.Def callee, args
      when Hashtbl.find_opt component callee = Hashtbl.find_opt component caller
      -> (
        match List.find_opt (fun (id, _, _, _) -> id = callee) functions with
        | Some (_, _, _, tree) when select callee [] 0 args tree -> Some args
        | _ -> None)
    | _ -> None
  in
  (* [parameters] are the caller's parameter patterns as values. [guarded]
     is false in an argument of a function or a variable. One expansion
     fixes the caller and its parameter patterns. Repeated occurrences add
     the same edges only in the same environment and guarding position. *)
  let expansion = ref None in
  let rec calls ~guarded caller parameters env size term =
    match (!expansion, term) with
    | Some (scope, positive, negative), Core.App _ when env == scope ->
        let seen = if guarded then positive else negative in
        Visited.visit core seen term ~hit:() (fun () ->
            inspect ~guarded caller parameters env size term)
        [@nontail]
    | _ -> inspect ~guarded caller parameters env size term
  and inspect ~guarded caller parameters env size term =
    match field_call term with
    | Field (callee, arguments, extra, rest) ->
        let visit = calls ~guarded:false caller parameters env size in
        let endpoint = boundary_calls caller parameters env size in
        List.iter
          (fun (level, family, left, right) ->
            endpoint right;
            endpoint left;
            visit family;
            visit level)
          extra;
        (* An interval application can select a non-recursive clause,
           just as an ordinary application does. Still inspect every
           argument and both endpoints for recursive calls. *)
        let discharged =
          extra <> [] && rest = []
          && Hashtbl.length copatterns = 0
          && Option.is_some (reduce_away caller callee env arguments)
        in
        (if not discharged then
           let corner = corner ~guarded caller 0 in
           List.iter
             (fun leaf ->
               record ~corner caller (Lazy.force parameters) size leaf
                 (List.map (shape env) arguments))
             (leaves callee));
        List.iter (calls ~guarded:false caller parameters env size) arguments;
        List.iter
          (function
            | Apply argument ->
                calls ~guarded:false caller parameters env size argument
            | Project _ -> ())
          rest
    | Ordinary -> ordinary_calls ~guarded caller parameters env size term
  and boundary_calls caller parameters env size term =
    Core.tick core;
    let visit = calls ~guarded:false caller parameters env size in
    match Core.spine_view [] term with
    | Core.Con _, args ->
        List.iter (boundary_calls caller parameters env size) args
    | Core.Meta _, _ -> (
        match expand_meta size env term with
        | Null -> ()
        | This expanded when expansion_size expanded <> `Pending ->
            boundary_calls caller parameters (identity size) size expanded
        | This _ -> visit term)
    | _ -> (
        match forward caller parameters env size term with
        | Some args -> List.iter visit args
        | None -> visit term)
  and ordinary_calls ~guarded caller parameters env size term =
    (* Inlining a congruence can drop its motive, which itself
       contains recursive calls. Inspect those calls under any missing
       binders before substituting the actual path into the body. *)
    let expand term =
      if core.faces.path < 0 || guarded_group then inlined env size term
      else
        let visit_unused depth argument =
          let rec extend n env =
            if n = depth then
              calls ~guarded:false caller parameters env (size + n) argument
            else
              extend (n + 1)
                ({ Core.operand_raw = Core.VRigid (size + n, []) } :: env)
          in
          extend 0 env
        in
        inlined ~visit_unused env size term
    in
    let unfolded =
      match term with
      | Core.App _ | Core.Def _ | Core.Meta _ -> expand term
      | _ -> term
    in
    let projected_receiver projection receiver =
      let fallback () = calls ~guarded caller parameters env size receiver in
      match Session.Ids.find_opt e.session.fields projection with
      | Some field when (not guarded_group) && Hashtbl.length copatterns > 0
        -> (
          let selected callee args =
            group_member callee functions
            && Option.is_some
                 (reduce_away ~field:(field, parameters, size) caller callee env
                    args)
          in
          let visit = calls ~guarded:false caller parameters env size in
          match Core.spine_view [] receiver with
          | Core.Def callee, args when selected callee args ->
              List.iter visit args
          | Core.Def id, [ level; family; left; right; path; point ]
            when core.faces.path >= 0
                 && (Core.global core id).Core.definition
                    = Core.Primitive Core.Path_apply -> (
              (* The interval belongs to the receiver. Check its implicit
                 arguments just as for an unprojected path application. *)
              match Core.spine_view [] path with
              | Core.Def callee, args when selected callee (args @ [ point ]) ->
                  let endpoint = boundary_calls caller parameters env size in
                  visit level;
                  visit family;
                  endpoint left;
                  endpoint right;
                  List.iter visit args;
                  visit point
              | _ -> fallback ())
          | _ -> fallback ())
      | _ -> fallback ()
    in
    let reduction = ref None in
    let reduced callee arguments =
      reduction := reduce_away caller callee env arguments;
      Option.is_some !reduction
    in
    match term with
    | _ when unfolded != term ->
        calls ~guarded caller parameters env size unfolded
    | (Core.App _ | Core.Def _ | Core.Meta _ | Core.Proj _) when guarded_group
      -> (
        let head, eliminations = view term in
        let head, eliminations =
          match path_call head eliminations [] with
          | (Core.Def callee as path), spine, (_ :: _ as extra)
            when group_member callee functions ->
              (* An interval application eliminates the path even when
                 its clauses are ordinary patterns rather than fields.
                 The implicit terms stay outside the guarded position. *)
              let visit = calls ~guarded:false caller parameters env size in
              List.iter
                (fun (level, family, left, right) ->
                  visit level;
                  visit family;
                  visit left;
                  visit right)
                extra;
              (path, spine)
          | _ -> (head, eliminations)
        in
        let arguments =
          List.filter_map
            (function Apply argument -> Some argument | Project _ -> None)
            eliminations
        in
        match head with
        | Core.Def callee
          when group_member callee functions
               && List.for_all
                    (function Apply _ -> true | Project _ -> false)
                    eliminations
               && reduced callee arguments ->
            List.iter
              (fun (argument, _) ->
                calls ~guarded:false caller parameters env size argument)
              (Option.get !reduction)
        | Core.Def callee when group_member callee functions ->
            let projections =
              List.fold_left
                (fun count -> function
                  | Project (record, field) when guarding record field ->
                      count + 1
                  | _ -> count)
                0 eliminations
            in
            let corner = corner ~guarded caller projections in
            let shaped = List.map (shape env) arguments in
            List.iter
              (fun leaf ->
                record ~corner caller (Lazy.force parameters) size leaf shaped)
              (leaves callee);
            List.iter
              (calls ~guarded:false caller parameters env size)
              arguments
        | Core.Meta _ -> (
            match expand_meta size env term with
            | Null -> ()
            | This expanded when expansion_size expanded = `Pending -> ()
            | This expanded ->
                calls ~guarded caller parameters (identity size) size expanded)
        | Core.Con _ ->
            List.iter (calls ~guarded caller parameters env size) arguments
        | Core.Def _ | Core.Var _ ->
            List.iter
              (calls ~guarded:false caller parameters env size)
              arguments
        | _ ->
            calls ~guarded:false caller parameters env size head;
            List.iter
              (calls ~guarded:false caller parameters env size)
              arguments)
    | Core.App _ | Core.Def _ | Core.Meta _ -> (
        (* Agda's guardedness: a constructor keeps it for its arguments, the
           record of a projection keeps it, and any other argument loses
           it. *)
        let head, arguments = Core.spine_view [] term in
        match head with
        | Core.Def callee
          when group_member callee functions && reduced callee arguments ->
            List.iter
              (fun (argument, direct) ->
                calls ~guarded:(guarded && direct) caller parameters env size
                  argument)
              (Option.get !reduction)
        | Core.Def callee when group_member callee functions ->
            let corner = corner ~guarded caller 0 in
            List.iter
              (fun leaf ->
                record ~corner caller (Lazy.force parameters) size leaf
                  (List.map (shape env) arguments))
              (leaves callee);
            List.iter
              (calls ~guarded:false caller parameters env size)
              arguments
        | Core.Meta _ -> (
            (* A solved metavariable may hide calls: inspect its value,
                   which is a term over the variables in scope. *)
            match expand_meta size env term with
            | Null -> ()
            | This expanded ->
                let extent = expansion_size expanded in
                (* Composition can infer a constructor around the endpoint
                 of a local path in a with-clause. Its readback has
                 already reduced the interval application. *)
                if extent = `Pending then ()
                else if
                  core.faces.path >= 0
                  && Session.Ids.mem e.with_parents caller
                  &&
                  match Core.spine_view [] expanded with
                  | Core.Con _, _ -> true
                  | _ -> false
                then
                  boundary_calls caller parameters (identity size) size expanded
                else if
                  extent = `Small || core.faces.path >= 0
                  || Core.rewriting_active core
                then
                  calls ~guarded caller parameters (identity size) size expanded
                else
                  let env = identity size in
                  let old = !expansion in
                  expansion := Some (env, Visited.create (), Visited.create ());
                  Fun.protect
                    ~finally:(fun () -> expansion := old)
                    (fun () ->
                      calls ~guarded caller parameters env size expanded))
        | Core.Def id ->
            let path =
              core.faces.path >= 0
              && (Core.global core id).Core.definition
                 = Core.Primitive Core.Path_apply
            in
            let receiver =
              match canonical_projection id with
              | Some (parameters, _) -> parameters
              | None -> -1
            in
            List.iteri
              (fun index argument ->
                if path && (index = 2 || index = 3) then
                  boundary_calls caller parameters env size argument
                else if index = receiver then projected_receiver id argument
                else calls ~guarded:false caller parameters env size argument)
              arguments
        | Core.Con _ ->
            List.iter (calls ~guarded caller parameters env size) arguments
        | _ ->
            calls ~guarded:false caller parameters env size head;
            List.iter
              (calls ~guarded:false caller parameters env size)
              arguments)
    | Core.Lam (_, body) ->
        calls ~guarded caller parameters
          ({ Core.operand_raw = Core.VRigid (size, []) } :: env)
          (size + 1) body
    | Core.Pi (_, domain, body) ->
        calls ~guarded caller parameters env size domain;
        calls ~guarded caller parameters
          ({ Core.operand_raw = Core.VRigid (size, []) } :: env)
          (size + 1) body
    | Core.Proj (record, _, id) -> projected_receiver id record
    | Core.Sort
        (Core.Universe level | Core.Proposition level | Core.Strict level) ->
        calls ~guarded:false caller parameters env size level
    | Core.Var _ | Core.Con _ | Core.Lit _
    | Core.Sort
        ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
        | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
        ()
  in
  (* Compare the original branch's parameters when a recursive call is found.
     Analysis beneath a lambda may already have extended its own context. *)
  let patterns env size = function
    | [] -> lazy []
    | parameters when size < 64 ->
        Lazy.from_val
          (List.rev_map
             (fun level ->
               Core.force_operand core (List.nth env (size - 1 - level)))
             parameters)
    | parameters ->
        lazy
          (let slots = environment_slots core size env in
           let rec collect (slots @ local) found = function
             | [] -> found
             | level :: rest ->
                 collect slots (slots.(size - 1 - level) :: found) rest
           in
           collect slots [] parameters [@nontail])
  in
  (* A local definition, such as [using p ← e], stands for its value where
     it is used, as Agda substitutes it. Its calls are compared at each
     leaf below it that uses it, whose patterns later splits may have
     refined: matching a balance proof can show that an index decreases. *)
  (* An indexed pattern may bind a field already fixed by its target.
     Sizes additionally need the types of variables bounded by [Size< u]. *)
  let remember_type level domain types =
    match domain with
    | _ when sized -> (level, domain) :: types
    | Core.VDef (id, _) when id = core.faces.path -> (level, domain) :: types
    | Core.VDef (id, _) -> (
        match Session.datatype_of e id with
        | Some info when info.Core.indices > 0 -> (level, domain) :: types
        | _ -> types)
    | _ -> types
  in
  (* Only another Pi can supply a domain or introduce an eta argument.
     An applied datatype stays a datatype under every branch refinement.
     Look through at most one saturated alias with no splits, so a type
     such as [GroupEquiv G H] need not evaluate its group arguments. *)
  let datatype_result body =
    let rec head alias count = function
      | Core.App (fn, _) when count < 32 -> head alias (count + 1) fn
      | Core.Def id when id >= 0 -> (
          let entry = Core.global core id in
          match entry.Core.definition with
          | Core.Datatype _ -> true
          | Core.Function { Core.tree = Some tree; Core.builtin = None; _ }
            when alias && not entry.sealed ->
              peel count tree
          | _ -> false)
      | _ -> false
    and peel count = function
      | Core.Bind tree when count > 0 -> peel (count - 1) tree
      | Core.Body result when count = 0 -> head false 0 result
      | _ -> false
    in
    core.faces.path >= 0
    && core.operand_capture = None
    && (not (Core.rewriting_active core))
    && head true 0 body
  in
  let argument remaining types size =
    match Option.map (Core.force core) remaining with
    | Some (Core.VPi (_, domain, closure)) ->
        let types = remember_type size domain types in
        if datatype_result closure.Core.body then (None, types)
        else
          (Some (Core.instantiate core closure (Core.VRigid (size, []))), types)
    | _ -> (None, types)
  in
  (* The types of the fields of [constructor] when it matches a variable of
     type [type_], read in [env]: the fields are the variables from level
     [size] on. A field that is an index of the constructor's target is
     solved by the matched variable's index, as unification solves it:
     [suc {i} j n] against [Nat k] gives [i = k]. *)
  let field_types (info : Core.datatype) data constructor type_ env size count
      types =
    match Core.force core (Core.eval core env (Core.quote core size type_)) with
    | Core.VDef (id, spine) when id = data ->
        let arguments = Session.arguments_of_spine e spine in
        let parameters =
          List.filteri (fun i _ -> i < info.Core.parameters) arguments
        and indices =
          List.filteri (fun i _ -> i >= info.parameters) arguments
        in
        let rec fields index type_ types =
          Core.tick core;
          match Core.force core type_ with
          | Core.VPi (_, domain, closure) when index < count ->
              fields (index + 1)
                (Core.instantiate core closure (Core.VRigid (size + index, [])))
                (remember_type (size + index) domain types)
          | target -> (types, target)
        in
        let types, target =
          fields 0
            (List.fold_left (Session.instantiate_pi e)
               (Core.global core constructor).Core.type_value parameters)
            types
        in
        let targets =
          match target with
          | Core.VDef (_, spine) ->
              List.filteri
                (fun i _ -> i >= info.parameters)
                (Session.arguments_of_spine e spine)
          | _ -> raise (Core.Internal "constructor target")
        in
        let aliases =
          List.fold_left2
            (fun found target index ->
              match (Core.force core target, Core.force core index) with
              | Core.VRigid (level, []), forced
                when level >= size
                     && (not (List.mem_assoc level found))
                     && (sized
                        ||
                        match forced with
                        | Core.VRigid (prior, []) -> prior < size
                        | _ -> false) ->
                  (level, index) :: found
              (* A variable already in scope that an index equation solves
                 by a term that is no pattern, such as [∞], is that term: a
                 dot pattern, which Agda's [compareVar] cannot see a
                 variable below. The case tree keeps only pattern-like
                 solutions. *)
              | (Core.VDef (id, _) as solution), Core.VRigid (level, [])
                when sized && id <> sizes.successor
                     && (not (List.mem_assoc level found))
                     && not
                          (Core.free_in
                             (size + count - 1 - level)
                             (Core.quote core (size + count) solution)) ->
                  (level, solution) :: found
              | _ -> found)
            [] targets indices
        in
        (types, aliases)
    | _ -> (types, [])
  in
  (* Agda's [usableSizeVars]: a pattern variable can witness a decrease
     through its bound [Size< u] when it is bound under a constructor of a
     datatype or of a record declared inductive without eta, or under a size
     successor, or at the top after a coinductive projection. Another
     record constructor does not count, and a coinductive one hides its
     fields.
     A column that is not structural ([setMasks]) offers only its bare
     variable. [after] tells, for each column, whether the last projection
     before it was coinductive. *)
  let usable_variables ~after ~counts parameters =
    let rec visit ~counts flag found value =
      Core.tick core;
      match Core.force core value with
      | Core.VRigid (level, []) -> if flag then level :: found else found
      | Core.VCon (constructor, fields) when counts ->
          (* [isEtaOrCoinductiveRecordConstructor]: a record counts as
             coinductive unless it is declared inductive. No clause matches
             a coinductive record's constructor. *)
          let data = (Core.constructor_info core constructor).Core.datatype in
          let flag =
            match Session.datatype_of e data with
            | Some { Core.record = true; _ } ->
                (not (Core.eta_record core data))
                && Session.Ids.mem e.session.inductive_records data
            | _ -> true
          in
          List.fold_left
            (fun found field ->
              let field = Core.force_operand core field in
              visit ~counts flag found field)
            found fields
      (* A size column always counts, so it needs no test here. *)
      | Core.VDef (id, [ Core.EApp inner ]) when id = sizes.successor ->
          let inner = Core.force_operand core inner in
          visit ~counts true found inner
      | _ -> found
    in
    List.fold_left
      (fun (column, found) value ->
        (column + 1, visit ~counts:(counts column) (after column) found value))
      (0, []) parameters
    |> snd
  in
  (* The columns of a function defined by the clauses of a field: those of
     the function the field belongs to come first, and the projection
     between them is coinductive or not. *)
  let rec segments id =
    match Hashtbl.find_opt parents id with
    | None -> [ (0, false) ]
    | Some (parent, record, _) ->
        let before = bind_count parent in
        let coinductive =
          Session.Ids.mem e.session.coinductive record
          || Session.builtin e "INFINITY" = Some record
        in
        (before, coinductive) :: segments parent
  in
  let after caller =
    let segments = segments caller in
    (* The last segment starts at column 0. *)
    fun column -> snd (List.find (fun (start, _) -> start <= column) segments)
  in
  (* Agda eta-expands a clause over the rest of its type before checking it
     ([etaExpandClause]): the body is applied to new parameters. *)
  let expand remaining types env size parameters term =
    let rec go count remaining types env size parameters =
      Core.tick core;
      match Core.force core remaining with
      | Core.VPi (_, domain, closure) ->
          go (count + 1)
            (Core.instantiate core closure (Core.VRigid (size, [])))
            ((size, domain) :: types)
            ({ Core.operand_raw = Core.VRigid (size, []) } :: env)
            (size + 1) (size :: parameters)
      | _ ->
          let rec apply term index =
            if index < 0 then term
            else apply (Core.App (term, Core.Var index)) (index - 1)
          in
          (apply (shift 0 count term) (count - 1), types, env, size, parameters)
    in
    match remaining with
    | Some remaining when may_call functions term -> (
        (* A resolved datatype head survives substitution of the branch
           variables. Quoting its indices cannot reveal an eta argument.
           Keep walking the original clause for recursive calls. *)
        match remaining with
        | Core.VDef (id, _)
          when id >= 0
               && core.operand_capture = None
               && (not (Core.rewriting_active core))
               && Option.is_some (Session.datatype_of e id) ->
            (term, types, env, size, parameters)
        | _ -> (
            (* Only a function type adds parameters, and quotation keeps
               the weak head. A remaining path or datatype need not be
               normalized only to find that nothing is expanded. *)
            match Core.force core remaining with
            | Core.VPi _ ->
                go 0
                  (Core.eval core env (Core.quote core size remaining))
                  types env size parameters
            | _ -> (term, types, env, size, parameters)))
    | _ -> (term, types, env, size, parameters)
  in
  let rec walk ~remaining ~types caller tree env size parameters lets =
    match tree with
    | Core.Bind rest ->
        let remaining, types = argument remaining types size in
        walk ~remaining ~types caller rest
          ({ Core.operand_raw = Core.VRigid (size, []) } :: env)
          (size + 1) (size :: parameters) lets
    | Core.Bound (term, rest) ->
        walk ~remaining ~types caller rest
          ({ Core.operand_raw = shape env term } :: env)
          (size + 1) parameters ((term, size) :: lets)
    | Core.Unreachable | Core.Copattern _ -> ()
    | Core.Body term -> (
        match inlined env size term with
        | Core.Lam (_, body) ->
            (* A lambda at the start of the body is one more parameter. *)
            let remaining, types = argument remaining types size in
            walk ~remaining ~types caller (Core.Body body)
              ({ Core.operand_raw = Core.VRigid (size, []) } :: env)
              (size + 1) (size :: parameters) lets
        | term ->
            let term, types, env, size, parameters =
              expand remaining types env size parameters term
            in
            let parameters = patterns env size parameters in
            let usable =
              lazy
                (usable_variables ~after:(after caller)
                   ~counts:(structural_column caller) (Lazy.force parameters))
            in
            current := (env, size, types, usable);
            (* The newest definitions come first, so a definition used by
               another is reached after it. *)
            let used =
              List.fold_left
                (fun used (bound, level) ->
                  if
                    Core.free_in (size - 1 - level) term
                    || List.exists
                         (fun (other, at) ->
                           Core.free_in (at - 1 - level) other)
                         used
                  then (bound, level) :: used
                  else used)
                [] lets
            in
            List.iter
              (fun (bound, level) ->
                if may_call functions bound then
                  (* Agda substitutes the definition where it is used, maybe
                     in an argument, so its calls are not taken as guarded. *)
                  calls ~guarded:false caller parameters
                    (Context.drop (size - level) env)
                    size (found_instances bound))
              used;
            calls ~guarded:true caller parameters env size
              (found_instances term);
            current := no_leaf)
    | Core.Split_literal { cases; fallback; _ } ->
        (* Strings and characters have no constructor fields to descend into. *)
        Iarray.iter
          (fun (_, subtree) ->
            Core.tick core;
            walk ~remaining ~types caller subtree env size parameters lets)
          cases;
        walk ~remaining ~types caller fallback env size parameters lets
    | Core.Split { slot; data; branches; index_refinements } ->
        let info = Option.get (Session.datatype_of e data) in
        let descend ?(types = types) ordinal subtree ~refresh env size =
          let refinements =
            match index_refinements with
            | None -> []
            | Some branches -> Iarray.get branches ordinal
          in
          let rec update index values = function
            | [] -> values
            | (next, term) :: remaining as refinements -> (
                match values with
                | value :: tail ->
                    if index = next then
                      let value =
                        if Session.Ids.length e.session.higher_inductive = 0
                        then shape env term
                        else forced_shape env term
                      in
                      { Core.operand_raw = value }
                      :: update (index + 1) tail remaining
                    else value :: update (index + 1) tail refinements
                | [] -> raise (Core.Internal "termination index refinement"))
          in
          let env = update 0 env refinements in
          let env =
            if refresh || refinements <> [] then
              refresh_environment core size env
            else env
          in
          walk ~remaining ~types caller subtree env size parameters lets
        in
        Iarray.iteri
          (fun ordinal branch ->
            match branch with
            | None -> ()
            | Some (count, subtree) -> (
                let constructor = info.Core.constructors.(ordinal) in
                match
                  Core.force core
                    (Core.force_operand core (List.nth env (size - 1 - slot)))
                with
                | Core.VRigid (variable, []) ->
                    let types, aliases =
                      match List.assoc_opt variable types with
                      | Some type_
                        when sized
                             || count > 0 && info.indices > 0
                                && Option.is_some
                                     (Core.constructor_info core constructor)
                                       .Core.index_fields ->
                          field_types info data constructor type_ env size count
                            types
                      | _ -> (types, [])
                    in
                    (* Build the pattern with its rigid aliases in place.
                       An outer constructor will read this entire value
                       when the environment is refreshed after a split. *)
                    let fields =
                      List.init count (fun index ->
                          match List.assoc_opt (size + index) aliases with
                          | Some (Core.VRigid (prior, []) as value)
                            when prior < size ->
                              value
                          | _ -> Core.VRigid (size + index, []))
                    in
                    let value =
                      List.fold_left (Core.apply core)
                        (Core.eval core [] (Core.Con constructor))
                        fields
                    in
                    let extended =
                      List.fold_left
                        (fun env field -> { Core.operand_raw = field } :: env)
                        env fields
                    in
                    let total = size + count in
                    let index = total - 1 - variable in
                    let substituted =
                      List.mapi
                        (fun position current ->
                          if position = index then { Core.operand_raw = value }
                          else if sized then
                            match
                              List.assoc_opt (total - 1 - position) aliases
                            with
                            | Some alias -> { Core.operand_raw = alias }
                            | None -> current
                          else current)
                        extended
                    in
                    descend ~types ordinal subtree ~refresh:true substituted
                      total
                | Core.VCon (found, fields) when found = constructor ->
                    descend ordinal subtree ~refresh:false
                      (Core.push_fields fields env)
                      (size + count)
                | Core.VLit ((Core.Nat _ | Core.Wide_nat _) as number) -> (
                    match
                      (Session.builtin e "ZERO", Session.builtin e "SUC")
                    with
                    | Some zero, _
                      when constructor = zero && Core.natural_zero number ->
                        descend ordinal subtree ~refresh:false env size
                    | _, Some suc
                      when constructor = suc && not (Core.natural_zero number)
                      ->
                        descend ordinal subtree ~refresh:false
                          ({
                             Core.operand_raw =
                               Core.VLit (Core.natural_pred number);
                           }
                          :: env)
                          (size + 1)
                    | _ -> ())
                | _ ->
                    (* An eta-record split on a neutral value projects. *)
                    let scrutinee =
                      Core.force_operand core (List.nth env (size - 1 - slot))
                    in
                    let fields = ref [] in
                    Array.iteri
                      (fun field projection ->
                        fields :=
                          {
                            Core.operand_raw =
                              Core.project core scrutinee field projection;
                          }
                          :: !fields)
                      info.projections;
                    if List.length !fields = count then
                      descend ordinal subtree ~refresh:false
                        (Core.push_fields !fields env)
                        (size + count)))
          branches
  in
  (* Keep the runtime prefix positions, but give each defined slot its
     original value in the clause telescope. For example a captured [rest]
     can be [z ∷ ys], whose fields are the remaining fresh parameters.
     Its matrix row and column above are both unknown. *)
  let start caller tree =
    let remaining = Some (Core.global core caller).Core.type_value in
    match List.assoc_opt caller captures with
    | None -> walk ~remaining ~types:[] caller tree [] 0 [] []
    | Some capture ->
        let arity = Iarray.length capture in
        let rec prefix ~remaining ~types tree env size parameters =
          if size = arity then
            let refined =
              List.mapi
                (fun index original ->
                  Core.tick core;
                  match Iarray.get capture (size - 1 - index) with
                  | None -> original
                  | Some value ->
                      let term = Core.quote core size value in
                      {
                        Core.operand_raw =
                          (if Session.Ids.length e.session.higher_inductive = 0
                           then shape env term
                           else forced_shape env term);
                      })
                env
            in
            walk ~remaining ~types caller tree refined size parameters []
          else
            match tree with
            | Core.Bind rest ->
                let remaining, types = argument remaining types size in
                prefix ~remaining ~types rest
                  ({ Core.operand_raw = Core.VRigid (size, []) } :: env)
                  (size + 1) (size :: parameters)
            | _ -> raise (Core.Internal "termination capture prefix")
        in
        prefix ~remaining ~types:[] tree [] 0 []
  in
  let failing = ref None in
  (try
     List.iter
       (fun root ->
         if Hashtbl.mem cyclic root then (
           graph := Size_change.create ~cutoff ();
           List.iter
             (fun (id, _, _, tree) ->
               if Hashtbl.find_opt component id = Some root && has_calls tree
               then start id tree)
             functions;
           match Size_change.check !graph with
           | None -> Hashtbl.replace confirmed root ()
           | Some caller -> (
               match !failing with
               | Some other when other <= caller -> ()
               | _ -> failing := Some caller))
         else Hashtbl.replace confirmed root ())
       !roots
   with error ->
     restore ();
     raise
       (match error with
       | Size_change.Resource_exhausted -> Core.Resource_exhausted Core.Steps
       | error -> error));
  restore ();
  match !failing with
  | None -> ()
  | Some caller ->
      (* Agda names the definition whose copatterns define the field. agx
         names it when the field belongs to an eta record. *)
      let rec named caller =
        match Hashtbl.find_opt parents caller with
        | Some (parent, _, _)
          when group_member parent functions
               && Session.Ids.mem e.session.copattern_fields parent ->
            named parent
        | _ -> caller
      in
      let caller = named caller in
      let token =
        match List.find_opt (fun (id, _, _, _) -> id = caller) functions with
        | Some (_, token, _, _) -> token
        | None -> 0
      in
      Session.fail e token
        (Printf.sprintf
           "termination checking failed for %s: a recursive call does not \
            decrease any argument"
           (Core.short_name (Core.global core caller).Core.name))
