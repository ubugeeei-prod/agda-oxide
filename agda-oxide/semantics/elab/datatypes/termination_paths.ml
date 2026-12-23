module Compare = Termination_compare

(* Agda compares the interval of an IApply with the corresponding interval
   pattern, alongside the ordinary constructor arguments. Only rebuild a
   direct line at the same rigid coordinate as a real split. The coordinate
   contributes equality, never a decrease. *)
let line_shape (e : Session.state) (matrix : Compare.matrix) env path point
    constructor fields =
  let core = e.core in
  let info = Term.constructor_info core constructor in
  let is_same_line slot cell =
    let value = Eval.force_operand core cell in
    Term.tick core;
    match Eval.observed core value with
    | Term.VCon (other, { Term.operand_raw = Term.VRigid (i, []) } :: arguments)
      when other = constructor && i = slot ->
        Term.charge core info.fields;
        List.compare_length_with arguments info.fields = 0
    | _ -> false
  in
  match (Term.spine_view [] path, point) with
  | (Term.Con id, _), Term.Var index when id = constructor -> (
      match Eval.force_operand core (List.nth env index) with
      | Term.VRigid (slot, []) as coordinate ->
          let leaf, _, _, _ = !(matrix.current) in
          Term.charge core info.fields;
          if
            Session.Ids.mem e.session.higher_inductive info.datatype
            && List.compare_length_with fields info.fields = 0
            && List.exists (is_same_line slot) leaf
          then
            Term.VCon (constructor, { Term.operand_raw = coordinate } :: fields)
          else matrix.opaque
      | _ -> matrix.opaque)
  | _ -> matrix.opaque

(* A variable [p], under the applications [spine], that is a path between the
   variables [left] and [right]. [applied] tells whether these are applied
   themselves. *)
type path = {
  variable : int;
  spine : Term.elim list;
  left : int;
  right : int;
  applied : bool;
}

(* Whether the value was built by a higher constructor with the path and both
   its endpoints among the fields. *)
let contains_path (e : Session.state) path value =
  let core = e.core in
  let mentions slot fields =
    Eval.exists_value core
      (fun field ->
        Term.tick core;
        match field with Term.VRigid (k, []) -> k = slot | _ -> false)
      fields
  in
  Term.tick core;
  match value with
  | Term.VCon (constructor, arguments) ->
      let info = Term.constructor_info core constructor in
      Session.Ids.mem e.session.higher_inductive info.Term.datatype
      &&
      let length = List.length arguments in
      Term.charge core length;
      let dimensions = length - info.fields in
      (* An ordinary application consumes no dimension. For iterated paths
         keep the original bound of n - 1. *)
      (if path.applied then dimensions = 1 || dimensions = 2
       else
         dimensions >= 2
         && List.compare_length_with path.spine (dimensions - 2) <= 0)
      &&
      let fields = Context.drop dimensions arguments in
      mentions path.variable fields
      && mentions path.left fields && mentions path.right fields
  | _ -> false

(* A lifted helper takes the path and its endpoints as parameters. Preserve
   its rigid head through one or two interval applications only when its
   declared endpoints are the very same variables. This contributes no
   decrease. Its caller must still show descent. *)
let is_path_parameter (e : Session.state) path size types =
  let has_endpoints domain =
    match Session.path_type e domain with
    | Some (_, _, Term.VRigid (x, []), Term.VRigid (y, [])) ->
        x = path.left && y = path.right
    | _ -> false
  in
  (not path.applied)
  &&
  match (path.spine, List.assoc_opt path.variable types) with
  | [], Some domain -> has_endpoints domain
  | [ Term.EApp _ ], Some domain -> (
      match Session.path_type e domain with
      | Some (_, family, _, _) ->
          has_endpoints (Eval.apply e.core family (Term.VRigid (size, [])))
      | _ -> false)
  | _ -> false

(* The path applied to one more interval, which adds no descent. *)
let apply_interval (matrix : Compare.matrix) variable spine =
  Term.VRigid (variable, Term.EApp { Term.operand_raw = matrix.opaque } :: spine)

(* A path that a constructor pattern of this clause bound together with its
   endpoints is smaller than the pattern, and so is a point on it. *)
let smaller_face (e : Session.state) (matrix : Compare.matrix) env path =
  (* Quoting an inferred argument already applied the split. Its calls run
     under an identity environment to avoid applying that substitution twice.
     Rigid levels still name the same fields in this leaf, including under the
     solution's lambdas. *)
  let leaf, size, types, _ = !(matrix.current) in
  let contains cell = contains_path e path (Eval.force_operand e.core cell) in
  if
    List.exists contains env
    || (leaf != env && List.exists contains leaf)
    || is_path_parameter e path size types
  then apply_interval matrix path.variable path.spine
  else matrix.opaque

(* Whether the term is the variable at the level [variable] under exactly these
   applications. Calls in the arguments and both endpoints are scanned
   separately. *)
let rec is_applied_variable core env variable term spine =
  Term.tick core;
  match (term, spine) with
  | Term.App (fn, _), Term.EApp _ :: rest ->
      is_applied_variable core env variable fn rest
  | Term.Var index, [] -> (
      match Eval.force_operand core (List.nth env index) with
      | Term.VRigid (slot, []) -> slot = variable
      | _ -> false)
  | _ -> false

let is_application core elimination =
  Term.tick core;
  match elimination with Term.EApp _ -> true | Term.EProj _ -> false

(* The shape of the path [term] between [left] and [right] at some interval.
   Distinguish an ordinary argument of a path-valued field from a previously
   applied interval. *)
let path_field (e : Session.state) (matrix : Compare.matrix) env term left right
    path =
  let core = e.core in
  let is_direct variable spine =
    is_applied_variable core env variable term spine
  in
  match (left, right, path) with
  | ( Term.VRigid (_, [ Term.EApp _ ]),
      Term.VRigid (_, [ Term.EApp _ ]),
      Term.VRigid (variable, []) )
    when is_direct variable [] ->
      (* A path field [p : f a ≡ g b] applied to an interval still has head p.
         Only the surrounding constructor can justify a decrease. The call
         walk checks both endpoints and the index. *)
      apply_interval matrix variable []
  | ( Term.VCon (left, left_fields),
      Term.VCon (right, right_fields),
      Term.VRigid (variable, (_ :: _ as spine)) )
    when left = right && is_direct variable spine ->
      (* The two endpoints can be built with the same constructor. Compare the
         applied field with its pattern, not either endpoint. Extra interval
         arguments on a split must not count as fields. *)
      let arity = (Term.constructor_info core left).Term.fields in
      Term.charge core arity;
      if
        List.compare_length_with left_fields arity = 0
        && List.compare_length_with right_fields arity = 0
      then apply_interval matrix variable spine
      else matrix.opaque
  | ( Term.VRigid (_, []),
      Term.VRigid (_, []),
      Term.VRigid (variable, ([ Term.EApp _ ] as spine)) )
    when is_direct variable spine ->
      (* Agda's compareTerm' treats a variable followed by ordinary and
         interval applications as that variable. A lifted helper can pass
         [p s i] through without seeing the caller's split. The two
         applications add no descent. Only the caller's constructor pattern
         can make the field strictly smaller. *)
      apply_interval matrix variable spine
  | ( Term.VRigid (left, []),
      Term.VRigid (right, []),
      Term.VRigid (variable, spine) )
    when List.for_all (is_application core) spine ->
      smaller_face e matrix env
        { variable; spine; left; right; applied = false }
  | ( Term.VRigid (left, [ Term.EApp _ ]),
      Term.VRigid (right, [ Term.EApp _ ]),
      Term.VRigid (variable, ([ Term.EApp _ ] as spine)) )
    when is_direct variable spine ->
      smaller_face e matrix env { variable; spine; left; right; applied = true }
  | _ -> matrix.opaque
