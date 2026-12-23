(* The body of an inferred family can live in Set (i ⊔ j ⊔ m) when
   its result must live in Set m. An earlier equation may already bound
   the same maximum by i ⊔ j. Only combine that equation with evidence
   from checking a solution. Keep ordinary level comparisons unchanged. *)
let infer core level inferred expected =
  let split = function
    | Term.VLevel (0, [ (a, 0); (b, 0); (c, 0) ]) -> (
        match (a, b, c) with
        | (Term.VFlex _ as m), Term.VRigid (x, []), Term.VRigid (y, [])
        | Term.VRigid (x, []), (Term.VFlex _ as m), Term.VRigid (y, [])
        | Term.VRigid (x, []), Term.VRigid (y, []), (Term.VFlex _ as m) ->
            Some (m, x, y)
        | _ -> None)
    | _ -> None
  in
  match (split (Eval.force core inferred), Eval.force core expected) with
  | Some (m, x, y), (Term.VFlex (id, args) as target) when x <> y ->
      let rec slots limit a b = function
        | [] -> a && b
        | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
          when i >= 0 && i < limit ->
            Term.tick core;
            slots i (a || x = i) (b || y = i) rest
        | _ -> false
      in
      let same = function
        | Term.VFlex (n, spine) when id = n ->
            List.equal
              (fun a b ->
                Term.tick core;
                match (a, b) with
                | ( Term.EApp { Term.operand_raw = Term.VRigid (i, []) },
                    Term.EApp { Term.operand_raw = Term.VRigid (j, []) } ) ->
                    i = j
                | _ -> false)
              args spine
        | _ -> false
      in
      let pair a b = (a = x && b = y) || (a = y && b = x) in
      let upper total = function
        | Term.VLevel (0, [ (Term.VRigid (a, []), 0); (Term.VRigid (b, []), 0) ])
          when pair a b -> (
            match split total with
            | Some (n, i, j) -> pair i j && same n
            | _ -> false)
        | _ -> false
      in
      let rec search fuel = function
        | [] -> false
        | _ when fuel = 0 -> false
        | (q : Term.postponed) :: rest ->
            Term.tick core;
            ((not q.guarded) && (upper q.left q.right || upper q.right q.left))
            || search (fuel - 1) rest
      in
      if slots level false false args && same m && search 32 core.postponed then
        ignore
          (Unify.try_equate core level target
             (Term.VLevel
                (0, [ (Term.VRigid (x, []), 0); (Term.VRigid (y, []), 0) ])))
  | _ -> ()

(* Whether the metavariable is open and at least as recent as [first]. *)
let available core first id =
  Term.meta_birth core id >= first
  && not (Term.meta_solved core id || Term.meta_frozen core id)

let verify core (equation : Term.postponed) =
  Unify.resume core equation (fun () ->
      if
        not (Unify.convertible core equation.level equation.left equation.right)
      then raise Term.Mismatch)

(* A nested section can leave [m Γ x ⊔ i ⊔ ... = n Γ]. After applying
   the section to a function, separate equations can give both the
   precise level of [m] and the entire join for [n]. Infer only a
   rigid level shared by the original context and those applications.
   Recheck all three equations before keeping either assignment. *)
let try_nested_section core first (eq : Term.postponed) =
  let available = available core first in
  let rec prefix limit = function
    | [] -> true
    | Term.EApp { Term.operand_raw = Term.VRigid (x, []) } :: xs
      when x >= 0 && x < limit ->
        Term.tick core;
        prefix x xs
    | _ -> false
  in
  let rec substitution slot pattern actual =
    Term.tick core;
    match (pattern, actual) with
    | [], [] -> slot
    | ( Term.EApp { Term.operand_raw = Term.VRigid (x, []) } :: xs,
        Term.EApp y :: ys ) -> (
        match Eval.force core (Eval.force_operand core y) with
        | Term.VRigid (z, []) when x = if slot >= 0 then z else z + 1 ->
            substitution slot xs ys
        | Term.VLam _ when slot < 0 -> substitution x xs ys
        | _ -> -1)
    | _ -> -1
  in
  let find level id args accept =
    let side left right =
      match Eval.force core left with
      | Term.VFlex (h, spine) when h = id ->
          let slot = substitution (-1) args spine in
          if slot < 0 then None
          else
            let value = Eval.force core right in
            if accept slot value then Some (slot, value) else None
      | _ -> None
    in
    let rec search fuel = function
      | [] -> None
      | _ when fuel = 0 -> None
      | (q : Term.postponed) :: qs -> (
          Term.tick core;
          let result =
            if q.guarded || q.level <> level then None
            else
              Unify.resume core q (fun () ->
                  match side q.left q.right with
                  | Some _ as found -> found
                  | None -> side q.right q.left)
          in
          match result with
          | Some v -> Some (q, v)
          | None -> search (fuel - 1) qs)
    in
    search 64 core.postponed
  in
  let verify = verify core in
  let same_prefix xs ys =
    List.equal
      (fun a b ->
        Term.tick core;
        match (a, b) with
        | ( Term.EApp { Term.operand_raw = Term.VRigid (i, []) },
            Term.EApp { Term.operand_raw = Term.VRigid (j, []) } ) ->
            i = j
        | _ -> false)
      xs ys
  in
  let commit n outer m hole expected level inner parent =
    Unify.trial ~commit:true core (fun () ->
        Unify.resume core eq (fun () ->
            Unify.equate core eq.level hole level;
            Unify.equate core eq.level outer expected);
        if not (Term.meta_solved core m && Term.meta_solved core n) then
          raise Term.Mismatch;
        verify inner;
        verify parent;
        verify eq)
    = Unify.Fits
  in
  (* Transport under a joined universe may leave m Γ x ⊔ i ⊔ j = n Γ.
     Require two independent record endpoints to give the same exact
     level for m. A bound or a permutation of the join is insufficient. *)
  let records n outer ys m hole xs rigid =
    let side left right =
      match left with
      | Term.VFlex (h, Term.EApp arg :: rest) when h = m && same_prefix ys rest
        -> (
          match Eval.force core right with
          | Term.VRigid (x, []) as level
            when List.exists
                   (function Term.VRigid (i, []), 0 -> x = i | _ -> false)
                   rigid -> (
              match Eval.force core (Eval.force_operand core arg) with
              | Term.VCon (c, _ :: _)
                when Term.eta_record core
                       (Term.constructor_info core c).datatype ->
                  Some (x, level)
              | _ -> None)
          | _ -> None)
      | _ -> None
    in
    let rec search fuel prior = function
      | [] -> false
      | _ when fuel = 0 -> false
      | (q : Term.postponed) :: rest -> (
          Term.tick core;
          let hit =
            if
              q.guarded
              || q.level < eq.level - 1
              || q.level > eq.level
              ||
              match prior with
              | Some ((p : Term.postponed), _) -> p.origin = q.origin
              | _ -> false
            then None
            else
              Unify.resume core q (fun () ->
                  match side q.left q.right with
                  | None -> side q.right q.left
                  | hit -> hit)
          in
          match (hit, prior) with
          | None, _ -> search (fuel - 1) prior rest
          | Some (x, _), None -> search (fuel - 1) (Some (q, x)) rest
          | Some (x, level), Some (p, y) ->
              x = y && commit n outer m hole (Term.VLevel (0, rigid)) level p q)
    in
    match (xs, rigid) with
    | ( Term.EApp { operand_raw = Term.VRigid (slot, []) } :: _,
        [ (Term.VRigid (i, []), 0); (Term.VRigid (j, []), 0) ] )
      when slot = eq.level - 1
           && i <> j && i >= 0 && i < slot && j >= 0 && j < slot ->
        search 128 None core.postponed
    | _ -> false
  in
  let solve n outer ys m hole xs rigid =
    let expected = Term.VLevel (0, rigid) in
    let member slot = function
      | Term.VRigid (x, []) ->
          List.for_all
            (function
              | Term.VRigid (i, []), 0 -> i >= 0 && i < slot | _ -> false)
            rigid
          && List.exists
               (function Term.VRigid (y, []), 0 -> x = y | _ -> false)
               rigid
      | _ -> false
    in
    match find (eq.level - 1) m xs member with
    | None -> false
    | Some (inner, (slot, level)) -> (
        let agrees i value =
          i = slot && Unify.convertible core (eq.level - 2) expected value
        in
        match find (eq.level - 2) n ys agrees with
        | None -> false
        | Some (parent, _) -> commit n outer m hole expected level inner parent)
  in
  let attempt join single =
    match (join, single) with
    | ( Term.VLevel (0, (([ _; _; _ ] | [ _; _; _; _ ]) as atoms)),
        (Term.VFlex (n, ys) as outer) )
      when available n && prefix eq.level ys ->
        let rec collect rigid hole = function
          | [] -> (
              match hole with
              | Some (m, value, xs) ->
                  core.call_inference = Term.Unique
                  && solve n outer ys m value xs rigid
                  || records n outer ys m value xs rigid
              | None -> false)
          | ((Term.VRigid (_, []), 0) as x) :: rest ->
              collect (x :: rigid) hole rest
          | ((Term.VFlex (m, (Term.EApp _ :: tail as xs)) as value), 0) :: rest
            when hole = None && n < m && available m && prefix eq.level xs
                 && same_prefix ys tail ->
              collect rigid (Some (m, value, xs)) rest
          | _ -> false
        in
        collect [] None atoms
    | _ -> false
  in
  (not eq.guarded) && eq.level <= 32
  && (attempt eq.left eq.right || attempt eq.right eq.left)

(* [spine] lists the variables below [level], the latest first. *)
let rec applies_context core level = function
  | [] -> level = 0
  | Term.EApp { Term.operand_raw = Term.VRigid (slot, []) } :: rest
    when slot >= 0 && slot + 1 = level ->
      Term.tick core;
      applies_context core slot rest
  | _ -> false

(* The equation [m Γ x ⊔ a = n Γ] under a section's binder x. *)
type section = {
  core : Term.t;
  first : int;  (** The first metavariable that may be solved. *)
  equation : Term.postponed;
  inner : int;  (** m *)
  inner_value : Term.value;  (** [m Γ x] *)
  outer : int;  (** n *)
  outer_value : Term.value;  (** [n Γ] *)
  slot : int;  (** The level of the variable a. *)
  level : Term.value;  (** The variable a. *)
}

let section_of core first (equation : Term.postponed) join single =
  let available = available core first in
  match (join, single) with
  | ( Term.VLevel
        ( 0,
          ( [
              ((Term.VFlex (inner, xs) as inner_value), 0);
              ((Term.VRigid (slot, []) as level), 0);
            ]
          | [
              ((Term.VRigid (slot, []) as level), 0);
              ((Term.VFlex (inner, xs) as inner_value), 0);
            ] ) ),
      (Term.VFlex (outer, ys) as outer_value) )
    when outer < inner && available inner && available outer
         && equation.level <= 32 && slot >= 0
         && slot + 1 < equation.level
         && applies_context core equation.level xs
         && applies_context core (equation.level - 1) ys ->
      Some
        {
          core;
          first;
          equation;
          inner;
          inner_value;
          outer;
          outer_value;
          slot;
          level;
        }
  | _ -> None

(* An enclosing application may have solved an earlier level
   with either the rigid level or the section at an endpoint.
   Only open an alias applied to this exact outer context. *)
let expose { core; first; equation; _ } = function
  | Term.VFlex (alias, spine) as value
    when Term.meta_birth core alias >= first
         && Term.meta_solved core alias
         && applies_context core (equation.level - 1) spine ->
      Eval.force core value
  | value -> value

(* [left] applies the section to a record, and [right] is its level a. *)
let is_endpoint { core; equation; inner; slot; _ } left right =
  let is_record argument =
    match Eval.force core (Eval.force_operand core argument) with
    | Term.VCon (constructor, _ :: _) ->
        Term.eta_record core (Term.constructor_info core constructor).datatype
    | _ -> false
  in
  match left with
  | Term.VFlex (id, Term.EApp argument :: rest)
    when id = inner && applies_context core (equation.level - 1) rest -> (
      match right with
      | Term.VRigid (level, []) -> level = slot && is_record argument
      | _ -> false)
  | _ -> false

let relates_endpoint section left right =
  is_endpoint section left right || is_endpoint section right left

(* Solve both levels by a, and keep them only if [witnesses] agree. *)
let commit section (witnesses @ local) =
  let { core; equation; inner; outer; level; _ } = section in
  Unify.trial ~commit:true core (fun () ->
      Unify.resume core equation (fun () ->
          Unify.equate core equation.level section.inner_value level;
          Unify.equate core equation.level section.outer_value level);
      if not (Term.meta_solved core inner && Term.meta_solved core outer) then
        raise Term.Mismatch;
      witnesses ();
      verify core equation)
  = Unify.Fits

(* [copied] is a metavariable that [witness] must solve. *)
let commit_witnesses ?copied section ~prior (witness : Term.postponed) others =
  let core = section.core in
  commit section (fun () ->
      verify core prior;
      Option.iter
        (fun copied ->
          Unify.resume core witness (fun () ->
              Unify.equate core witness.level witness.left witness.right);
          if not (Term.meta_solved core copied) then raise Term.Mismatch)
        copied;
      verify core witness;
      List.iter (verify core) others)

(* An applied section can have just one record argument.
   At the end of a declaration, try the constant family only
   if every remaining comparison besides the join fixes that
   level at this application, outside the section binder.
   Repeated equations at one origin supply one witness. *)
let solve_applied section ~(prior : Term.postponed) =
  let { core; equation; inner; outer; _ } = section in
  (* A solved zero can leave an earlier copy of the same
     comparison in the form [0 ⊔ m Γ record = a]. Only
     expose a binary join after finding a direct witness. *)
  let reduced = function
    | Term.VLevel (0, [ (_, 0); (_, 0) ]) as value -> Eval.force core value
    | value -> expose section value
  in
  let fixes_level (other : Term.postponed) =
    other == equation
    ||
    (Term.tick core;
     other.level + 1 = equation.level
     && other.origin = prior.origin
     && (not other.guarded)
     && Unify.resume core other (fun () ->
            let left = reduced other.left and right = reduced other.right in
            relates_endpoint section left right))
  in
  let pending = core.postponed in
  core.call_inference = Term.Unique
  && (not (core.metas.(inner).kept || core.metas.(outer).kept))
  && List.for_all fixes_level pending
  && commit section (fun () ->
         List.iter
           (fun other -> if other != equation then verify core other)
           pending)

(* A dependent pair can compare the same join twice at the
   second endpoint: j = a and j = m Γ record. A bound alone
   does not determine the section. Compare the joins before
   solving, then replay both equations in the same trial. *)
let solve_joined section ~(prior : Term.postponed) =
  let { core; equation; slot; level; _ } = section in
  let has_endpoint accept = function
    | Term.VLevel (0, [ (x, 0); (y, 0) ]) ->
        (is_endpoint section x y && accept x)
        || (is_endpoint section y x && accept y)
    | _ -> false
  in
  let rec find budget accept = function
    | [] -> None
    | _ when budget = 0 -> None
    | (other : Term.postponed) :: rest ->
        Term.tick core;
        if
          (not other.guarded)
          && other.level = equation.level
          && other.origin <> prior.origin
          && accept other
        then Some other
        else find (budget - 1) accept rest
  in
  let equals_level (join : Term.postponed) =
    match join.right with
    | Term.VRigid (i, []) -> i = slot && has_endpoint (fun _ -> true) join.left
    | _ -> false
  in
  match find 128 equals_level core.postponed with
  | None -> false
  | Some join -> (
      let equals_section (other : Term.postponed) =
        other.origin = join.origin
        && is_endpoint section other.right level
        && Unify.resume core other (fun () ->
               has_endpoint
                 (Unify.convertible core other.level other.right)
                 other.left
               && Unify.convertible core join.level join.left other.left)
      in
      match find 128 equals_section core.postponed with
      | None -> false
      | Some other -> commit_witnesses section ~prior join [ other ])

(* A transport can also compare the section at a variable
   already in its context to a hole from the result signature.
   The record endpoint fixes the level. Require the signature
   to have both the variable and the level in scope, then
   solve and recheck the comparison in the same trial. *)
let solve_copied section ~(prior : Term.postponed) =
  let { core; equation; inner; outer; slot; _ } = section in
  let limit = equation.level - 1 in
  let rec distinct_slots seen = function
    | [] -> Some seen
    | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
      when i >= 0 && i < limit && not (List.mem i seen) ->
        Term.tick core;
        distinct_slots (i :: seen) rest
    | _ -> None
  in
  let available id =
    id < outer
    && id >= core.scope.completed_metas
    && not
         (Term.meta_solved core id || Term.meta_frozen core id
        || core.metas.(id).kept)
  in
  let copied_level left right =
    match (left, right) with
    | Term.VFlex (id, Term.EApp argument :: rest), Term.VFlex (copied, args)
      when id = inner && available copied && applies_context core limit rest
      -> (
        match Eval.force core (Eval.force_operand core argument) with
        | Term.VRigid (x, []) when x >= 0 && x < limit && x <> slot -> (
            match distinct_slots [] args with
            | Some seen when List.mem x seen && List.mem slot seen ->
                Some copied
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  let rec find budget = function
    | [] -> false
    | _ when budget = 0 -> false
    | (other : Term.postponed) :: rest -> (
        Term.tick core;
        let copied =
          if
            other.guarded
            || other.level + 1 <> equation.level
            || other.origin = prior.origin
          then None
          else
            match copied_level other.left other.right with
            | None -> copied_level other.right other.left
            | found -> found
        in
        match copied with
        | Some copied -> commit_witnesses ~copied section ~prior other []
        | None -> find (budget - 1) rest)
  in
  find 128 core.postponed

(* A section can infer [m Γ x ⊔ a = n Γ] before its application.
   A transport needs two independent endpoints. With settled module
   parameters, allow only a direct application in unique inference. *)
let solve_section ~transport section =
  let { core; equation; _ } = section in
  let is_witness (other : Term.postponed) =
    (not other.guarded)
    && other.level + 1 >= equation.level
    &&
    let left = expose section other.left
    and right = expose section other.right in
    relates_endpoint section left right
  in
  let rec search budget prior = function
    | [] -> (
        match prior with
        | None -> false
        | Some prior ->
            transport
            && (core.call_inference = Term.Unique
                && solve_joined section ~prior
               || solve_copied section ~prior)
            || solve_applied section ~prior)
    | _ when budget = 0 -> false
    | (other : Term.postponed) :: rest -> (
        Term.tick core;
        match prior with
        | None ->
            let prior = if is_witness other then Some other else None in
            search (budget - 1) prior rest
        | Some first when first.Term.origin <> other.origin && is_witness other
          ->
            transport && commit_witnesses section ~prior:first other []
        | Some _ -> search (budget - 1) prior rest)
  in
  search 128 None core.postponed

let try_section ~complete core first (eq : Term.postponed) =
  let transport = complete || core.Term.call_inference = Term.Lossy in
  let attempt join single =
    match section_of core first eq join single with
    | None -> false
    | Some section -> solve_section ~transport section
  in
  (not eq.guarded) && (attempt eq.left eq.right || attempt eq.right eq.left)

(* Once a declaration can learn nothing more from its arguments,
   lossy inference may try matching the operands of two small joins.
   A join is not injective. Keep only a fresh assignment that makes the
   entire equation convertible and leave every constraint for retry. *)
let try_argument st mark also (q : Term.postponed) =
  let rec align slot xs ys =
    match (xs, ys) with
    | [], [] -> slot
    | (Term.VRigid (i, []), 0) :: xs, (Term.VRigid (j, []), 0) :: ys when i = j
      ->
        align slot xs ys
    | ( ((Term.VFlex (m, _) as hole), 0) :: xs,
        ((Term.VRigid (_, []) as rigid), 0) :: ys )
    | ( ((Term.VRigid (_, []) as rigid), 0) :: xs,
        ((Term.VFlex (m, _) as hole), 0) :: ys )
      when Option.is_none slot
           && (let birth = Term.meta_birth st m in
               birth >= mark
               || List.exists
                    (fun (first, limit) ->
                      Term.tick st;
                      first <= birth && birth < limit)
                    also)
           && not (Term.meta_frozen st m || Term.meta_solved st m) ->
        align (Some (m, hole, rigid)) xs ys
    | _ -> None
  in
  match (q.left, q.right) with
  | Term.VLevel (0, xs), Term.VLevel (0, ys)
    when st.call_inference = Term.Lossy
         && st.faces.path < 0 && q.arguments > 0 && (not q.guarded)
         && List.compare_length_with xs 3 <= 0 -> (
      match align None xs ys with
      | Some (m, hole, rigid) ->
          Unify.trial ~commit:true st (fun () ->
              Unify.resume st q (fun () ->
                  Unify.equate st q.level hole rigid;
                  if
                    not
                      (Term.meta_solved st m
                      && Unify.convertible st q.level q.left q.right)
                  then raise Term.Mismatch))
          = Unify.Fits
      | None -> false)
  | _ -> false

let sealed_arguments st mark =
  let rec search fuel = function
    | [] -> ()
    | _ when fuel = 0 -> ()
    | q :: rest ->
        Term.tick st;
        ignore (try_argument st mark [] q);
        search (fuel - 1) rest
  in
  if
    st.Term.postponed <> []
    && st.call_inference = Term.Lossy
    && st.operand_capture = None
    && not (Eval.rewriting_active st)
  then search 64 st.postponed

let try_sections ~also ~complete core first eq =
  (complete
  || core.Term.call_inference = Term.Lossy
  || core.call_inference = Term.Unique)
  && try_section ~complete core first eq
  || (core.call_inference = Term.Unique || core.call_inference = Term.Lossy)
     && try_nested_section core first eq
  || try_argument core first also eq
  || Metas_section_levels.solve ~early:false core first eq
