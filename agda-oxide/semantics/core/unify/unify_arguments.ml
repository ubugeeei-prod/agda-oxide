module Faces = Unify_faces
module Metavariables = Unify_metavariables
module Variance = Unify_variance

let rec applied st count = function
  | [] -> count = 0
  | Term.EApp _ :: rest when count > 0 ->
      Term.tick st;
      applied st (count - 1) rest
  | _ -> false

let record_fields st constructor spine =
  let rec parameters type_ = function
    | [] -> type_
    | Term.EApp value :: rest -> (
        let value = Eval.force_operand st value in
        Term.tick st;
        match Eval.force st type_ with
        | Term.VPi (_, _, codomain) ->
            parameters (Eval.instantiate st codomain value) rest
        | _ -> raise (Term.Internal "record parameter telescope"))
    | Term.EProj _ :: _ -> raise (Term.Internal "record parameter projection")
  in
  parameters (Term.global st constructor).Term.type_value (List.rev spine)

(* Eta makes all values of a record equal when every relevant field is
   itself a singleton, as in [Lift ℓ ⊤]. Open dependent fields and function
   results with fresh variables. Stop at recursive record types. *)
let eta_unit_type st level type_ =
  let rec check level (seen @ local) type_ =
    match Eval.force st type_ with
    | Term.VPi (_, _, codomain) ->
        Term.tick st;
        Term.enter st;
        let result =
          check (level + 1) seen
            (Eval.instantiate st codomain (Term.VRigid (level, [])))
        in
        st.Term.depth <- st.depth - 1;
        result
    | Term.VDef (id, spine) -> (
        match (Term.global st id).Term.definition with
        | Term.Datatype
            {
              Term.record = true;
              Term.eta = true;
              Term.defined = true;
              Term.indices = 0;
              Term.constructors = [| constructor |];
              Term.projections;
              Term.irrelevant;
              Term.parameters;
              _;
            }
          when Array.length projections = Array.length irrelevant
               && applied st parameters spine ->
            if
              Array.for_all
                (fun field ->
                  Term.tick st;
                  field)
                irrelevant
            then true
            else if Metavariables.contains st id seen then false
            else
              let type_ = record_fields st constructor spine in
              Term.enter st;
              let seen = stack_ (id :: seen) in
              let result = fields level seen irrelevant 0 type_ in
              st.depth <- st.depth - 1;
              result
        | _ -> false)
    | _ -> false
  and fields level (seen @ local) irrelevant index type_ =
    if index = Array.length irrelevant then true
    else (
      Term.tick st;
      match Eval.force st type_ with
      | Term.VPi (_, domain, codomain) ->
          (irrelevant.(index) || check level seen domain)
          && fields (level + 1) seen irrelevant (index + 1)
               (Eval.instantiate st codomain (Term.VRigid (level, [])))
      | _ -> raise (Term.Internal "record field telescope"))
  in
  check level [] type_

(* The unique inhabitant needs only introductions: record constructors and
   lambdas. Use the same fresh variables as the singleton test for dependent
   field types. The resulting terms do not refer to those variables. *)
let singleton_term st level type_ =
  let rec construct level type_ =
    Term.tick st;
    Term.enter st;
    let term =
      match Eval.force st type_ with
      | Term.VPi (binder, _, codomain) ->
          Term.Lam
            ( binder,
              construct (level + 1)
                (Eval.instantiate st codomain (Term.VRigid (level, []))) )
      | Term.VDef (id, spine) ->
          let info = Term.datatype_info st id in
          let constructor = info.Term.constructors.(0) in
          fields level info.irrelevant 0
            (record_fields st constructor spine)
            (Term.Con constructor)
      | _ -> raise (Term.Internal "singleton type")
    in
    st.Term.depth <- st.depth - 1;
    term
  and fields level irrelevant index type_ term =
    if index = Array.length irrelevant then term
    else (
      Term.tick st;
      match Eval.force st type_ with
      | Term.VPi (_, domain, codomain) ->
          let field =
            if irrelevant.(index) then Term.Def Term.erased
            else construct level domain
          in
          fields (level + 1) irrelevant (index + 1)
            (Eval.instantiate st codomain (Term.VRigid (level, [])))
            (Term.App (term, field))
      | _ -> raise (Term.Internal "record field telescope"))
  in
  if eta_unit_type st level type_ then Some (construct level type_) else None

(* Whether [type_] is a proposition: a neutral type whose head's type, applied
   to its arguments, ends in [Prop ℓ] or [Propω]. *)
let proposition st ~(variable_type @ local) level type_ =
  let rec result type_ = function
    | [] -> Some type_
    | Term.EApp argument :: rest -> (
        let argument = Eval.force_operand st argument in
        Term.tick st;
        match Eval.force st type_ with
        | Term.VPi (_, _, codomain) ->
            result (Eval.instantiate st codomain argument) rest
        | _ -> None)
    | Term.EProj _ :: _ -> None
  in
  let ends_in_prop head_type spine =
    match result head_type (List.rev spine) with
    | Some type_ -> (
        match Eval.force st type_ with
        | Term.VSort (Term.VProposition _ | Term.VProposition_omega _) -> true
        | _ -> false)
    | None -> false
  in
  match Eval.force st type_ with
  | Term.VDef (id, spine) | Term.VBlocked (id, spine, _) ->
      ends_in_prop (Term.global st id).Term.type_value spine
  | Term.VRigid (variable, spine) when variable >= 0 && variable < level ->
      ends_in_prop (variable_type variable) spine
  | _ -> false

(* A record type with eta whose parameters are all given. *)
let eta_record_type st id spine =
  match (Term.global st id).Term.definition with
  | Term.Datatype
      {
        Term.record = true;
        Term.eta = true;
        Term.defined = true;
        Term.indices = 0;
        Term.constructors = [| _ |];
        Term.projections;
        Term.irrelevant;
        Term.parameters;
        _;
      } ->
      Array.length projections = Array.length irrelevant
      && applied st parameters spine
  | _ -> false

(* Tie the comparison operations once, after ordinary conversion and its
   rollback policy are available. Typed comparisons recurse directly. *)
module Make (Conversion : sig
@@ portable
  val same : Term.t -> int -> Term.value -> Term.value -> bool
  val equate : Term.t -> int -> Term.value -> Term.value -> unit
  val try_equate : Term.t -> int -> Term.value -> Term.value -> bool
  val postpone : Term.t -> int -> Term.value -> Term.value -> unit

  val cancel_offsets :
    Term.t -> Term.value -> Term.value -> #(Term.value * Term.value)

  val face_maps : Term.t -> Term.value -> (int * bool) list list option

  val substitute_faces :
    Term.t ->
    Term.interval_names ->
    int ->
    (int * bool) list ->
    Term.value ->
    Term.value
end) =
struct
  (* A projected field may itself be a type family. Supply the parameters
     from the receiver's checked type before instantiating its projection.
     The receiver is neutral, so its original spine witnesses dependencies
     on earlier fields without requiring eta equality for this record. *)
  let projected_family st level receiver type_ field projection =
    match Eval.force st type_ with
    | Term.VDef (data, arguments) when data >= 0 -> (
        match (Term.global st data).Term.definition with
        | Term.Datatype
            {
              Term.defined = true;
              record = true;
              parameters;
              indices = 0;
              projections;
              _;
            }
          when field >= 0
               && field < Array.length projections
               && projections.(field) = projection
               && projection >= 0
               && applied st parameters arguments -> (
            let entry = Term.global st projection in
            match Unify_spines.applied_type st entry arguments with
            | Term.VPi (_, domain, body)
              when Conversion.same st level domain type_ ->
                Eval.instantiate st body receiver
            | _ -> raise Term.Mismatch)
        | _ -> raise Term.Mismatch)
    | _ -> raise Term.Mismatch

  (* A withheld function is neutral while its public telescope is in
     scope. A pending definition or a blocked argument does not qualify. *)
  let withheld st id blocker =
    id >= 0
    && blocker = Term.undefined id
    &&
    match Term.global st id with
    | { Term.sealed = true; definition = Term.Function { tree = None; _ }; _ }
      ->
        true
    | _ -> false

  let neutral level = function
    | Term.VRigid (variable, _) -> variable >= 0 && variable < level
    | Term.VDef (id, _) -> id >= 0
    | Term.VBlocked (id, _, blocker) -> id >= 0 && blocker = Term.rigid
    | _ -> false

  (* Compare already checked arguments at their common type. Constructor
   parameters come from that type, and arguments determine the types of
   later fields. As upstream's [compareElims], two applications of the
   same variable or definition compare their arguments at the head's
   domains, so arguments of a singleton type are equal. As upstream's
   [compareTerm], values of a function type are compared applied to a fresh
   variable, and a constructor of a record type with eta is compared with a
   neutral value field by field. [variable_type] gives the type of a
   variable in scope. A typed retry can recover an inferred map.
   As in upstream's [compareIrrelevant], two proofs of a proposition
   are equal, and a metavariable among them is solved when possible. *)
  let rec equate_argument ?(defer_faces = false) st ~(variable_type @ local)
      level type_ left right =
    if not (Conversion.same st level left right) then (
      Term.tick st;
      Term.enter st;
      let left_value = Eval.force st left
      and right_value = Eval.force st right in
      (match (Eval.force st type_, left_value, right_value) with
      (* A family can take a function type as a parameter. Its
         domain and result may themselves use singleton indices. *)
      | Term.VSort _, Term.VPi _, Term.VPi _ ->
          equate_types st ~variable_type level left_value right_value
      | Term.VPi (binder, domain, codomain), _, _
        when binder.Term.irrelevant && st.Term.faces.is_one >= 0
             && is_one_type st domain <> None ->
          equate_on_faces ~defer_faces st ~variable_type level
            (Option.get (is_one_type st domain))
            codomain left_value right_value
      | Term.VPi (_, domain, codomain), _, _ ->
          (* As upstream's [compareTerm] at a function type, compare the two
           applied to a fresh variable at the codomain. *)
          let fresh = Term.VRigid (level, []) in
          let variable_type variable =
            if variable = level then domain else variable_type variable
          in
          equate_argument st ~variable_type (level + 1)
            (Eval.instantiate st codomain fresh)
            (Eval.apply st left_value fresh)
            (Eval.apply st right_value fresh)
      | ( Term.VDef
            (id, [ Term.EApp _; Term.EApp _; Term.EApp family; Term.EApp _ ]),
          (Term.VRigid _ | Term.VDef _ | Term.VBlocked _ | Term.VLam _),
          (Term.VRigid _ | Term.VDef _ | Term.VBlocked _ | Term.VLam _) )
        when id = st.faces.path && st.faces.endpoints.zero >= 0 ->
          (* Compare checked paths in the family at a fresh interval
           variable. A path constructor needs its boundary wrapper and
           cannot be applied like a neutral or a lambda. *)
          let family = Eval.force_operand st family in
          let fresh = Term.VRigid (level, []) in
          let variable_type variable =
            if variable = level then
              (Term.global st st.faces.endpoints.zero).Term.type_value
            else variable_type variable
          in
          equate_argument st ~variable_type (level + 1)
            (Eval.apply st family fresh)
            (Eval.apply st left_value fresh)
            (Eval.apply st right_value fresh)
      | ( Term.VDef (data, spine),
          Term.VCon _,
          (Term.VRigid _ | Term.VDef _ | Term.VBlocked _) )
      | ( Term.VDef (data, spine),
          (Term.VRigid _ | Term.VDef _ | Term.VBlocked _),
          Term.VCon _ )
        when eta_record_type st data spine ->
          (* At a record type with eta, upstream compares a constructor with
           a neutral value field by field, at the fields' types. *)
          let info = Term.datatype_info st data in
          let rec fields index type_ =
            if index < Array.length info.Term.projections then (
              Term.tick st;
              match Eval.force st type_ with
              | Term.VPi (_, domain, codomain) ->
                  let projection = info.projections.(index) in
                  let left = Eval.project st left_value index projection in
                  (if not (Term.irrelevant_field info index) then
                     let right = Eval.project st right_value index projection in
                     (* A delayed path lambda in a partial pair can still
                       be waiting for the carrier. Keep the equation
                       after the face substitution, never before it. *)
                     let pending v =
                       match Eval.force st v with
                       | Term.VFlex _ -> true
                       | _ -> false
                     in
                     if defer_faces && (pending left || pending right) then
                       Conversion.postpone st level left right
                     else
                       equate_argument st ~variable_type level domain left right);
                  fields (index + 1) (Eval.instantiate st codomain left)
              | _ -> raise (Term.Internal "record field telescope"))
          in
          fields 0 (record_fields st info.constructors.(0) spine)
      | _ -> equate_neutral st ~variable_type level type_ left_value right_value);
      st.depth <- st.depth - 1)

  (* [Some φ] when [type_] is [IsOne φ], the domain of [Partial φ A]. *)
  and is_one_type st type_ =
    match Eval.force st type_ with
    | Term.VDef (id, [ Term.EApp face ]) when id = st.Term.faces.is_one ->
        let face = Eval.force_operand st face in
        Some face
    | _ -> None

  (* Upstream's [compareTermOnFace]: two elements of [Partial φ A] are equal
   when they agree wherever [φ] holds. For each assignment of endpoints to
   variables that makes a conjunction of [φ] true, both sides are applied to
   the canonical proof there and compared at the codomain. A face that waits
   for a metavariable is not compared here, so the comparison fails. *)
  and equate_on_faces ~defer_faces st ~(variable_type @ local) level face
      codomain left right =
    match Conversion.face_maps st face with
    | None -> raise Term.Mismatch
    | Some maps ->
        let proof = Term.VDef (Term.erased, []) in
        let names = st.Term.faces.endpoints in
        Faces.compare_faces st names level maps left right
          (fun map left right ->
            let type_ =
              Conversion.substitute_faces st names level map
                (Eval.instantiate st codomain proof)
            in
            (* A final local system can need its use to determine the face
             before the clauses are installed. Save the equation after
             endpoint substitution and proof application. Only a solving
             comparison may wait for that definition. *)
            let pending value =
              match Eval.force st value with
              | Term.VBlocked (_, _, blocker) ->
                  Term.is_undefined blocker
                  && Variance.settled st blocker <> Term.rigid
              | _ -> false
            in
            let depth = st.depth in
            match
              equate_argument ~defer_faces st ~variable_type level type_ left
                right
            with
            | () -> ()
            | exception Term.Mismatch
              when defer_faces && (pending left || pending right) ->
                st.depth <- depth;
                Conversion.postpone st level left right)
        [@nontail]

  (* [equate_argument] where neither function nor record eta applies. *)
  and equate_neutral st ~(variable_type @ local) level type_ left_value
      right_value =
    match (left_value, right_value) with
    | _ when proposition st ~variable_type level type_ ->
        (* A proof may stand inside the evidence wrapper. *)
        let proof value =
          match Eval.force st value with
          | Term.VDef (id, [ Term.EApp inner ]) when id = Term.erased ->
              let inner = Eval.force_operand st inner in
              inner
          | value -> value
        in
        ignore
          (Conversion.try_equate st level (proof left_value) (proof right_value))
    (* Singleton indices may have stopped ordinary conversion before
       an inferred map met its rigid application. Require a complete
       solution here, with no new delayed constraints. *)
    | Term.VFlex (_, Term.EApp _ :: _), Term.VRigid (_, Term.EApp _ :: _)
    | Term.VRigid (_, Term.EApp _ :: _), Term.VFlex (_, Term.EApp _ :: _)
      when Conversion.try_equate st level left_value right_value ->
        ()
    (* As upstream's [compareTerm] at a singleton record, two neutral
       values are equal whatever their heads. Keep calls waiting for a
       metavariable on the retry path. *)
    | _
      when neutral level left_value && neutral level right_value
           && eta_unit_type st level type_ ->
        ()
    | Term.VBlocked (head, _, a), Term.VBlocked (other, _, b)
      when withheld st head a && withheld st other b
           && eta_unit_type st level type_ ->
        ()
    | Term.VRigid (head, left), Term.VRigid (other, right)
      when head = other && head >= 0 && head < level ->
        ignore
          (equate_spine ~rigid:head st ~variable_type level (variable_type head)
             left right)
    | Term.VBlocked (head, left, a), Term.VBlocked (other, right, b)
      when head = other && a = b && withheld st head a ->
        ignore
          (equate_spine ~sealed:head st ~variable_type level
             (Term.global st head).Term.type_value left right)
    | Term.VDef (head, left), Term.VDef (other, right)
    | Term.VBlocked (head, left, _), Term.VBlocked (other, right, _)
      when head = other
           &&
           match (left_value, right_value) with
           | Term.VBlocked (_, _, left), Term.VBlocked (_, _, right) ->
               left = Term.rigid && right = Term.rigid
           | _ -> true ->
        ignore
          (equate_spine st ~variable_type level
             (Term.global st head).Term.type_value left right)
    | Term.VCon (constructor, left), Term.VCon (other, right)
      when constructor = other ->
        let info = Term.constructor_info st constructor in
        let constructor_type =
          match Eval.force st type_ with
          | Term.VDef (data, spine) when data = info.Term.datatype ->
              let datatype = Term.datatype_info st data in
              if
                (not datatype.Term.defined)
                || info.parameters <> datatype.parameters
                || not
                     (applied st (datatype.parameters + datatype.indices) spine)
              then raise Term.Mismatch;
              let rec parameters remaining type_ = function
                | _ when remaining = 0 -> type_
                | Term.EApp value :: rest -> (
                    let value = Eval.force_operand st value in
                    match Eval.force st type_ with
                    | Term.VPi (_, _, codomain) ->
                        parameters (remaining - 1)
                          (Eval.instantiate st codomain value)
                          rest
                    | _ -> raise Term.Mismatch)
                | _ -> raise Term.Mismatch
              in
              parameters info.parameters
                (Term.global st constructor).Term.type_value (List.rev spine)
          | _ -> raise Term.Mismatch
        in
        let rec fields count left right =
          match (left, right) with
          | [], [] when count = 0 -> constructor_type
          | a :: left, b :: right when count > 0 -> (
              let a = Eval.force_operand st a in
              let b = Eval.force_operand st b in
              Term.tick st;
              Term.enter st;
              let field = fields (count - 1) left right in
              match Eval.force st field with
              | Term.VPi (_, domain, codomain) ->
                  let #(x, y) =
                    if constructor = st.Term.nat_suc then
                      Conversion.cancel_offsets st a b
                    else #(a, b)
                  in
                  (* Untyped conversion may stop at a singleton field
                     before reaching an inferred field. After comparing
                     the prefix at its types, resume that assignment. *)
                  (match (Eval.force st x, Eval.force st y) with
                  | Term.VFlex _, Term.VRigid (_, [])
                  | Term.VRigid (_, []), Term.VFlex _
                    when Conversion.try_equate st level x y ->
                      ()
                  | _ -> equate_argument st ~variable_type level domain x y);
                  let result = Eval.instantiate st codomain a in
                  st.depth <- st.depth - 1;
                  result
              | _ -> raise Term.Mismatch)
          | _ -> raise Term.Mismatch
        in
        if not (Conversion.same st level (fields info.fields left right) type_)
        then raise Term.Mismatch
    | _ -> raise Term.Mismatch

  (* Compare two spines of one head of type [type_], innermost argument
   first, and return the type of the applications. An irrelevant argument
   needs no comparison. *)
  and equate_spine ?(rigid = -1) ?(sealed = -1) ?(defer_faces = false) st
      ~(variable_type @ local) level type_ left right =
    match (left, right) with
    | [], [] -> type_
    | Term.EProj (field, projection) :: left, Term.EProj (other, id) :: right
      when (rigid >= 0 || sealed >= 0) && field = other && projection = id ->
        Term.tick st;
        Term.enter st;
        let domain =
          equate_spine ~rigid ~sealed ~defer_faces st ~variable_type level type_
            left right
        in
        let receiver =
          if rigid >= 0 then Term.VRigid (rigid, left)
          else Term.VBlocked (sealed, left, Term.undefined sealed)
        in
        let result =
          projected_family st level receiver domain field projection
        in
        st.Term.depth <- st.depth - 1;
        result
    | Term.EApp a :: left, Term.EApp b :: right -> (
        let a = Eval.force_operand st a in
        let b = Eval.force_operand st b in
        Term.tick st;
        Term.enter st;
        let type_ =
          equate_spine ~rigid ~sealed ~defer_faces st ~variable_type level type_
            left right
        in
        match Eval.force st type_ with
        | Term.VPi (binder, domain, codomain) ->
            (if not binder.Term.irrelevant then
               let defer_faces =
                 defer_faces
                 &&
                 match Eval.force st domain with
                 | Term.VPi (binder, proof, _) when binder.irrelevant ->
                     Option.is_some (is_one_type st proof)
                 | _ -> false
               in
               equate_argument ~defer_faces st ~variable_type level domain a b);
            let result = Eval.instantiate st codomain a in
            st.Term.depth <- st.depth - 1;
            result
        | _ -> raise Term.Mismatch)
    | _ -> raise Term.Mismatch

  and at_telescope ?(rigid = -1) ?(sealed = -1) st ~(variable_type @ local)
      level ~defer_faces type_ left right =
    match
      Eval.force st
        (equate_spine ~rigid ~sealed ~defer_faces st ~variable_type level type_
           left right)
    with
    | Term.VSort _ -> ()
    | _ -> raise Term.Mismatch

  (* After ordinary comparison fails, the result of a function type may
     still take equal elements of a singleton, or a partial element. Walk
     the common binders once so the final spine is compared at its types. *)
  and equate_at_head ~under_binder st ~(variable_type @ local) level left right
      =
    match (Eval.force st left, Eval.force st right) with
    | Term.VPi (a, domain, body), Term.VPi (b, other, result)
      when a.Term.visibility = b.Term.visibility
           && a.irrelevant = b.irrelevant
           && a.erased = b.erased ->
        Term.tick st;
        Term.enter st;
        equate_types st ~variable_type level domain other;
        let fresh = Term.VRigid (level, []) in
        let variable_type slot =
          if slot = level then domain else variable_type slot
        in
        equate_at_head ~under_binder:true st ~variable_type (level + 1)
          (Eval.instantiate st body fresh)
          (Eval.instantiate st result fresh);
        st.depth <- st.depth - 1
    | Term.VRigid (head, left), Term.VRigid (other, right)
      when head = other && head >= 0 && head < level ->
        at_telescope ~rigid:head st ~variable_type level ~defer_faces:false
          (variable_type head) left right
    | Term.VBlocked (id, left, a), Term.VBlocked (other, right, b)
      when id = other && a = b && withheld st id a ->
        at_telescope ~sealed:id st ~variable_type level ~defer_faces:false
          (Term.global st id).Term.type_value left right
    | Term.VBlocked (id, left, a), Term.VBlocked (other, right, b)
      when id = other && id >= 0 && a = Term.rigid && b = Term.rigid -> (
        (* A type family stuck on a variable still supplies the domains
           of its arguments. Two distinct variables can agree at a
           singleton domain. Keep flexible calls on the retry path. *)
        let entry = Term.global st id in
        match entry.definition with
        | Term.Function _ ->
            at_telescope st ~variable_type level ~defer_faces:false
              entry.type_value left right
        | _ -> raise Term.Mismatch)
    | Term.VDef (id, left), Term.VDef (other, right) when id = other -> (
        let entry = Term.global st id in
        match entry.definition with
        | Term.Datatype _ ->
            at_telescope st ~variable_type level ~defer_faces:false
              entry.type_value left right
        (* Under Cubical Agda, a postulated type former such as [Sub]
           or [PathP] can take partial elements, which only the types
           compare where their faces hold. *)
        | Term.Axiom when st.faces.is_one < 0 ->
            at_telescope st ~variable_type level ~defer_faces:false
              entry.type_value left right
        | Term.Axiom ->
            (* The failed comparison under the binders was rolled back.
               Recover ordinary parameters such as Sub's carrier before
               comparing the final partial argument on its face. *)
            (match (left, right) with
            | Term.EApp _ :: a, Term.EApp _ :: b when under_binder -> (
                try
                  Unify_trials.undo_on_error st (fun () ->
                      Conversion.equate st level
                        (Term.VDef (id, a))
                        (Term.VDef (id, b)))
                with Term.Mismatch -> ())
            | _ -> ());
            at_telescope st ~variable_type level ~defer_faces:true
              entry.type_value left right
        | _ -> raise Term.Mismatch)
    | _ -> raise Term.Mismatch

  (* The caller has checked that both values are types. Start with ordinary
   conversion, including solving the constructor's inferred parameters.
   A local family, a datatype, or under Cubical Agda a postulate can
   supply the argument types needed for eta comparison. *)
  and equate_types st ~(variable_type @ local) level left right =
    match
      match (left, right) with
      | Term.VPi _, Term.VPi _ ->
          (* An eta comparison can postpone a field at a generic proof
             before a sibling fails. The typed retry must own the queue. *)
          Unify_trials.undo_on_error st (fun () ->
              Conversion.equate st level left right)
      | _ -> Conversion.equate st level left right
    with
    | () -> ()
    | exception Term.Mismatch -> (
        let depth = st.Term.depth in
        try
          equate_at_head ~under_binder:false st ~variable_type level left right
        with Term.Mismatch ->
          st.depth <- depth;
          raise Term.Mismatch)
end
