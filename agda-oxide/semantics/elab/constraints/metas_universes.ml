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

(* A nested section can leave [m Γ x ⊔ i ⊔ ... = n Γ]. After applying
   the section to a function, separate equations can give both the
   precise level of [m] and the entire join for [n]. Infer only a
   rigid level shared by the original context and those applications.
   Recheck all three equations before keeping either assignment. *)
let try_nested_section core first (eq : Term.postponed) =
  let available id =
    Term.meta_birth core id >= first
    && not (Term.meta_solved core id || Term.meta_frozen core id)
  in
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
  let verify (q : Term.postponed) =
    Unify.resume core q (fun () ->
        if not (Unify.convertible core q.level q.left q.right) then
          raise Term.Mismatch)
  in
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

(* A section can infer [m Γ x ⊔ a = n Γ] before the two endpoints
   instantiate [x] with records. Use the rigid level only when both
   endpoint equations independently require [m Γ record = a]. Check the
   join and both witnesses again before committing either solution. *)
let try_section core first (eq : Term.postponed) =
  let rec context n = function
    | [] -> n = 0
    | Term.EApp { Term.operand_raw = Term.VRigid (i, []) } :: rest
      when i >= 0 && i + 1 = n ->
        Term.tick core;
        context i rest
    | _ -> false
  in
  let available id =
    Term.meta_birth core id >= first
    && not (Term.meta_solved core id || Term.meta_frozen core id)
  in
  let attempt join single =
    match (join, single) with
    | ( Term.VLevel
          ( 0,
            [
              ((Term.VFlex (m, xs) as hole), 0);
              ((Term.VRigid (a, []) as level), 0);
            ] ),
        (Term.VFlex (n, ys) as outer) )
    | ( Term.VLevel
          ( 0,
            [
              ((Term.VRigid (a, []) as level), 0);
              ((Term.VFlex (m, xs) as hole), 0);
            ] ),
        (Term.VFlex (n, ys) as outer) )
      when n < m && available m && available n && eq.level <= 32 && a >= 0
           && a + 1 < eq.level
           && context eq.level xs
           && context (eq.level - 1) ys ->
        (* An enclosing application may have solved an earlier level
           with either the rigid level or the section at an endpoint.
           Only open an alias applied to this exact outer context. *)
        let expose = function
          | Term.VFlex (alias, spine) as value
            when Term.meta_birth core alias >= first
                 && Term.meta_solved core alias
                 && context (eq.level - 1) spine ->
              Eval.force core value
          | value -> value
        in
        let endpoint left right =
          match left with
          | Term.VFlex (id, Term.EApp arg :: rest)
            when m = id && context (eq.level - 1) rest -> (
              match right with
              | Term.VRigid (i, []) when a = i -> (
                  match Eval.force core (Eval.force_operand core arg) with
                  | Term.VCon (c, _ :: _) ->
                      Term.eta_record core
                        (Term.constructor_info core c).datatype
                  | _ -> false)
              | _ -> false)
          | _ -> false
        in
        let verify (q : Term.postponed) =
          Unify.resume core q (fun () ->
              if not (Unify.convertible core q.level q.left q.right) then
                raise Term.Mismatch)
        in
        let check ?copied prior (q : Term.postponed) extra =
          Unify.trial ~commit:true core (fun () ->
              Unify.resume core eq (fun () ->
                  Unify.equate core eq.level hole level;
                  Unify.equate core eq.level outer level);
              if not (Term.meta_solved core m && Term.meta_solved core n) then
                raise Term.Mismatch;
              verify prior;
              Option.iter
                (fun k ->
                  Unify.resume core q (fun () ->
                      Unify.equate core q.level q.left q.right);
                  if not (Term.meta_solved core k) then raise Term.Mismatch)
                copied;
              verify q;
              Option.iter verify extra;
              verify eq)
          = Unify.Fits
        in
        (* A dependent pair can compare the same join twice at the
           second endpoint: j = a and j = m Γ record. A bound alone
           does not determine the section. Compare the joins before
           solving, then replay both equations in the same trial. *)
        let indirect (prior : Term.postponed) =
          let joined accept = function
            | Term.VLevel (0, [ (x, 0); (y, 0) ]) ->
                (endpoint x y && accept x) || (endpoint y x && accept y)
            | _ -> false
          in
          let rec find budget accept = function
            | [] -> None
            | _ when budget = 0 -> None
            | (q : Term.postponed) :: rest ->
                Term.tick core;
                if
                  (not q.guarded) && q.level = eq.level
                  && q.origin <> prior.origin && accept q
                then Some q
                else find (budget - 1) accept rest
          in
          let match_join (q : Term.postponed) =
            match q.right with
            | Term.VRigid (i, []) -> i = a && joined (fun _ -> true) q.left
            | _ -> false
          in
          match find 128 match_join core.postponed with
          | None -> false
          | Some q -> (
              match
                find 128
                  (fun p ->
                    p.origin = q.origin && endpoint p.right level
                    && Unify.resume core p (fun () ->
                           joined
                             (Unify.convertible core p.level p.right)
                             p.left
                           && Unify.convertible core q.level q.left p.left))
                  core.postponed
              with
              | None -> false
              | Some p -> check prior q (Some p))
        in
        (* A transport can also compare the section at a variable
           already in its context to a hole from the result signature.
           The record endpoint fixes the level. Require the signature
           to have both the variable and the level in scope, then
           solve and recheck the comparison in the same trial. *)
        let copied (prior : Term.postponed) =
          let side left right =
            match (left, right) with
            | Term.VFlex (id, Term.EApp arg :: rest), Term.VFlex (k, args)
              when id = m && k < n
                   && k >= core.scope.completed_metas
                   && (not
                         (Term.meta_solved core k || Term.meta_frozen core k
                        || core.metas.(k).kept))
                   && context (eq.level - 1) rest -> (
                match Eval.force core (Eval.force_operand core arg) with
                | Term.VRigid (x, []) when x >= 0 && x < eq.level - 1 && x <> a
                  ->
                    let rec slots seen = function
                      | [] -> List.mem x seen && List.mem a seen
                      | Term.EApp { Term.operand_raw = Term.VRigid (i, []) }
                        :: xs
                        when i >= 0 && i < eq.level - 1 && not (List.mem i seen)
                        ->
                          Term.tick core;
                          slots (i :: seen) xs
                      | _ -> false
                    in
                    if slots [] args then Some k else None
                | _ -> None)
            | _ -> None
          in
          let rec find fuel = function
            | [] -> false
            | _ when fuel = 0 -> false
            | (q : Term.postponed) :: qs -> (
                Term.tick core;
                if
                  q.guarded
                  || q.level + 1 <> eq.level
                  || q.origin = prior.Term.origin
                then find (fuel - 1) qs
                else
                  match
                    match side q.left q.right with
                    | None -> side q.right q.left
                    | found -> found
                  with
                  | Some k -> check ~copied:k prior q None
                  | None -> find (fuel - 1) qs)
          in
          find 128 core.postponed
        in
        let rec search budget found = function
          | [] -> (
              match found with
              | Some prior ->
                  (core.call_inference = Term.Unique && indirect prior)
                  || copied prior
              | _ -> false)
          | _ when budget = 0 -> false
          | (q : Term.postponed) :: rest ->
              Term.tick core;
              if
                (not q.guarded)
                && q.level + 1 >= eq.level
                && (match found with
                   | Some (prior : Term.postponed) -> prior.origin <> q.origin
                   | None -> true)
                &&
                let left = expose q.left and right = expose q.right in
                endpoint left right || endpoint right left
              then
                match found with
                | Some prior -> check prior q None
                | _ -> search (budget - 1) (Some q) rest
              else search (budget - 1) found rest
        in
        search 128 None core.postponed
    | _ -> false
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

(* A level inside a section can still be open after its outer level
   has been solved. Compare the generic join with its record instance
   only when a separate equation fixes the section at that endpoint. *)
let try_instantiated_section core first (eq : Term.postponed) =
  let rec prefix limit level seen = function
    | [] -> seen
    | Term.EApp { operand_raw = Term.VRigid (i, []) } :: tail
      when i >= 0 && i < limit ->
        Term.tick core;
        prefix i level (seen || i = level) tail
    | _ -> false
  in
  let same xs ys =
    List.equal
      (fun x y ->
        Term.tick core;
        match (x, y) with
        | ( Term.EApp { operand_raw = Term.VRigid (i, []) },
            Term.EApp { operand_raw = Term.VRigid (j, []) } ) ->
            i = j
        | _ -> false)
      xs ys
  in
  match (eq.left, eq.right) with
  | ( Term.VLevel
        ( 0,
          [
            ( (Term.VFlex
                 (m, Term.EApp { operand_raw = Term.VRigid (x, []) } :: xs) as
               hole),
              0 );
            ((Term.VRigid (a, []) as level), 0);
          ] ),
      Term.VLevel
        ( 0,
          [ (Term.VFlex (n, Term.EApp arg :: ys), 0); (Term.VRigid (b, []), 0) ]
        ) )
    when core.Term.call_inference = Term.Lossy
         && core.faces.path < 0 && (not eq.guarded)
         && core.operand_capture = None
         && (not (Eval.rewriting_active core))
         && Term.meta_origin core m = eq.origin
         && eq.arguments = 1 && eq.level <= 32
         && x = eq.level - 1
         && a = b && m = n
         && (not
               (Term.meta_solved core m || Term.meta_frozen core m
              || core.metas.(m).kept))
         && Term.meta_birth core m >= first
         && prefix x a false xs && same xs ys ->
      let commit (q : Term.postponed) =
        Unify.trial ~commit:true core (fun () ->
            Unify.resume core eq (fun () ->
                Unify.equate core eq.level hole level;
                if
                  not
                    (Term.meta_solved core m
                    && Unify.convertible core eq.level eq.left eq.right)
                then raise Term.Mismatch);
            if not (Unify.convertible core q.level q.left q.right) then
              raise Term.Mismatch)
        = Unify.Fits
      in
      let endpoint (q : Term.postponed) =
        match Eval.force core q.left with
        | Term.VFlex (id, Term.EApp c :: tail) when id = m && same xs tail -> (
            let value = Eval.force_operand core c in
            match Eval.force core value with
            | Term.VCon (k, _ :: _) ->
                Term.eta_record core (Term.constructor_info core k).datatype
                && Unify.convertible core q.level
                     (Eval.force_operand core arg)
                     value
                && commit q
            | _ -> false)
        | _ -> false
      in
      let rec search budget = function
        | [] -> false
        | _ when budget = 0 -> false
        | (q : Term.postponed) :: rest ->
            Term.tick core;
            let hit =
              match (q.left, q.right) with
              | Term.VFlex (alias, args), Term.VRigid (j, [])
                when (not q.guarded) && q.arguments > 0 && j = a
                     && q.origin <> eq.origin && q.level >= eq.level
                     && Term.meta_solved core alias
                     && Term.meta_birth core alias >= first
                     && same xs args ->
                  Unify.resume core q (fun () -> endpoint q)
              | _ -> false
            in
            hit || search (budget - 1) rest
      in
      search 128 core.postponed
  | _ -> false

let try_sections ~also ~complete core first eq =
  (complete || core.Term.call_inference = Term.Lossy)
  && try_section core first eq
  || (core.call_inference = Term.Unique || core.call_inference = Term.Lossy)
     && try_nested_section core first eq
  || try_argument core first also eq
  || try_instantiated_section core first eq
