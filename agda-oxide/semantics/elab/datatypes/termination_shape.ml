module Compare = Termination_compare
module Matrix = Termination_matrix
module Expansion = Termination_expansion
module Group = Termination_group
module Inline = Termination_inline
module Paths = Termination_paths
module Projections = Termination_projections

(* What the arguments of calls are reduced with, for comparison with the
   patterns of a clause. The shape of an argument keeps variables,
   constructors, solved metavariables and canonical projections. Everything
   else is opaque, which prevents an ordinary function call such as
   [pred (suc n)] from contributing evidence about [n]. *)
type t = {
  state : Session.state;
  group : Group.t;
  matrix : Matrix.t;
  first_member : int;
}

let create state (group : Group.t) matrix =
  let first_member = Termination_terms.first_member group.functions in
  { state; group; matrix; first_member }

let expand_meta t size env term =
  Expansion.expand_meta t.state t.group ~first_member:t.first_member size env
    term

let is_inline t id = Session.Ids.mem t.state.session.inline id

let unfold_inline t term =
  Inline.unfold_inline t.state t.state.core ~kept:(fun _ _ -> false) 16 term

(* Upstream's [IApply] is the last argument of an INLINE function such as
   [refl], so [refl {x = a} i] unfolds to [a]. Here the point is outside the
   path. *)
let inline_point t path point =
  match Term.spine_view [] path with
  | Term.Def head, _ when is_inline t head ->
      let applied = Term.App (path, point) in
      let unfolded = unfold_inline t applied in
      if unfolded == applied then Null else This unfolded
  | _ -> Null

let rec are_applications core = function
  | [] -> true
  | Term.EApp _ :: rest ->
      Term.tick core;
      are_applications core rest
  | Term.EProj _ :: _ -> false

let is_path_apply core id =
  core.Term.faces.path >= 0
  && (Term.global core id).Term.definition = Term.Primitive Term.Path_apply

(* The value that a term of [env] is compared by. *)
let rec shape t env term =
  let core = t.state.core in
  match term with
  | Term.Var index -> Eval.force_operand core (List.nth env index)
  | Term.Con _ | Term.Lit _ | Term.Meta _ -> Eval.eval core env term
  | Term.App _ -> (
      let head, arguments = Term.spine_view [] term in
      match head with
      | Term.Var _ | Term.Con _ -> apply t env (shape t env head) arguments
      | Term.Proj (record, field, projection) ->
          projected t env record field projection ~canonical:false arguments
      | Term.Meta _ -> applied_solution t env term head arguments
      | Term.Def id -> applied_definition t env term id arguments
      | _ -> t.matrix.opaque)
  | Term.Proj (record, field, projection) ->
      projected t env record field projection ~canonical:false []
  | Term.Def id when is_inline t id -> look_through t env term
  | Term.Lam _ -> (
      let solved = Unify.instantiate_solved core (List.length env) term in
      match Inline.eta_contract solved with
      | Term.Lam _ -> t.matrix.opaque
      | contracted -> shape t env contracted)
  | Term.Def _ | Term.Pi _ | Term.Sort _ -> t.matrix.opaque

and apply t env fn arguments =
  List.fold_left
    (fun fn argument -> Eval.apply t.state.core fn (shape t env argument))
    fn arguments

(* Substitution must preserve the solution's syntax. In particular
   [pred (suc n)] gives no descent even when inferred for an omitted
   argument. *)
and applied_solution t env term head arguments =
  let core = t.state.core in
  match (Eval.eval core [] head, arguments) with
  | Term.VLam (_, closure), first :: rest ->
      let depth = Term.depth core in
      Term.enter core;
      let first = { Term.operand_raw = shape t env first } in
      let result =
        solution_body t env (first :: closure.Term.env) closure.body rest
      in
      Term.restore_depth core depth;
      result
  | _ -> Eval.eval core env term

(* The body of a solution over [bound], given arguments over [env]. *)
and solution_body t env bound body arguments =
  Term.tick t.state.core;
  match (body, arguments) with
  | Term.Lam (_, body), argument :: rest ->
      let argument = { Term.operand_raw = shape t env argument } in
      solution_body t env (argument :: bound) body rest
  | _, [] -> shape t bound body
  | _ -> apply t env (shape t bound body) arguments

and applied_definition t env term id arguments =
  let core = t.state.core in
  match arguments with
  | [ inner ] when id = t.matrix.sizes.successor ->
      let successor = Eval.eval core [] (Term.Def id) in
      Eval.apply core successor (shape t env inner)
  | _ when is_path_apply core id -> path_application t env arguments
  | _ when is_inline t id -> look_through t env term
  | _ when Session.Ids.mem t.state.session.bound_copies id ->
      opened_field t env id arguments
  | _ -> applied_projection t env id arguments

and path_application t env arguments =
  match arguments with
  | [ _; _; left; right; path; point ] -> (
      match inline_point t path point with
      | This unfolded -> shape t env unfolded
      | Null -> (
          match shape t env path with
          | Term.VCon (id, fields) ->
              Paths.line_shape t.state t.matrix env path point id fields
          | value ->
              let right = shape t env right in
              let left = shape t env left in
              Paths.path_field t.state t.matrix env path left right value))
  | _ -> t.matrix.opaque

(* An argument is compared through the functions looked through as INLINE, as
   their calls are. *)
and look_through t env term =
  let unfolded = unfold_inline t term in
  if unfolded == term then t.matrix.opaque else shape t env unfolded

(* The application of a function that may stand for a projection. *)
and applied_projection t env id arguments =
  let e = t.state in
  let project projection field ~parameters =
    match Projections.receiver e.core parameters arguments with
    | Some (record, rest) ->
        projected t env record field projection ~canonical:true rest
    | None -> t.matrix.opaque
  in
  match Projections.canonical_projection e id with
  | Some (parameters, field) -> project id field ~parameters
  | None -> (
      (* A section can reexport a projection with a new receiver position.
         Require every copy to leave that receiver open and use the original
         inductive field for the projection. *)
      match Session.Ids.find_opt e.session.field_origins id with
      | Some (origin, position)
        when position >= 0 && Projections.forwards_field e origin id -> (
          match Projections.canonical_projection e origin with
          | Some (_, field) -> project origin field ~parameters:position
          | None -> t.matrix.opaque)
      | _ when Compare.known_dot e.core id !(t.matrix.dot_heads) ->
          dotted_application t env id arguments
      | _ -> applied_copy t env id arguments)

(* A function that a dot pattern of this clause applies, as itself. *)
and dotted_application t env id arguments =
  let core = t.state.core in
  let depth = Term.depth core in
  Term.enter core;
  let arguments =
    List.map
      (fun argument ->
        Term.tick core;
        shape t env argument)
      arguments
  in
  Term.restore_depth core depth;
  Term.VBlocked (id, Term.spine_of arguments, Term.rigid)

(* [open R x] closes each field over the local telescope. Its recorded
   receiver can precede other captures. Only carry the rigid receiver through
   verified field copies. Neither the projection nor applying its result
   counts as a decrease. *)
and opened_field t env id arguments =
  let e = t.state in
  let width = Session.Ids.find e.session.bound_copies id in
  match Session.projection_site e id with
  | Some (field, position)
    when position >= 0 && position < width
         && (not (Term.global e.core id).Term.sealed)
         && Projections.forwards_field e field
              (Session.copied_from e.session id)
         && List.compare_length_with arguments width >= 0 -> (
      match Projections.canonical_projection e field with
      | None -> t.matrix.opaque
      | Some (_, index) ->
          rigid_field t env
            (List.nth arguments position)
            index field
            (Context.drop width arguments))
  | _ -> t.matrix.opaque

(* [open R (f x)] closes over f, not over the result of f x. Inspect only a
   direct copy of a canonical field. Its arguments still have their own call
   traversal and cannot supply descent here. *)
and applied_copy t env id arguments =
  let e = t.state in
  let field = Session.copied_from e.session id in
  if field < 0 || (Term.global e.core id).Term.sealed then t.matrix.opaque
  else
    match Projections.canonical_projection e field with
    | None -> t.matrix.opaque
    | Some (parameters, index) -> (
        match
          Projections.captured_receiver e t.group.functions id ~field
            ~parameters
        with
        | Some { arity; position; inputs }
          when List.compare_length_with arguments arity >= 0 ->
            rigid_field t env ~inputs
              (List.nth arguments position)
              index field
              (Context.drop arity arguments)
        | _ -> t.matrix.opaque)

(* The field of a rigid receiver, which is [record] applied to as many
   arguments as [inputs], applied to [arguments]. *)
and rigid_field t env ?(inputs = []) record index field arguments =
  let e = t.state in
  let core = e.core in
  match Eval.force core (shape t env record) with
  | Term.VRigid (_, []) as value ->
      let value =
        List.fold_left
          (fun fn _ -> Eval.apply core fn t.matrix.opaque)
          value inputs
      in
      apply t env (Eval.project core value index field) arguments
  | Term.VCon (id, fields) as value when inputs = [] -> (
      (* A captured inductive record may already be split. Select only a bare
         field variable. Never run a computed function for descent. *)
      let info = Term.constructor_info core id in
      match Session.Ids.find_opt e.session.fields field with
      | Some (record, _)
        when record = info.datatype
             && Session.Ids.mem e.session.inductive_records record
             && List.compare_length_with fields info.fields = 0 -> (
          match Eval.project core value index field with
          | Term.VRigid (_, []) as fn -> apply t env fn arguments
          | _ -> t.matrix.opaque)
      | _ -> t.matrix.opaque)
  | _ -> t.matrix.opaque

(* The field of [record], applied to [arguments]. A projection is [canonical]
   when it is known to read an inductive record. *)
and projected t env record field projection ~canonical arguments =
  let core = t.state.core in
  let reads_field () =
    canonical
    ||
    match Projections.canonical_projection t.state projection with
    | Some (_, index) -> index = field
    | None -> false
  in
  match Eval.force core (shape t env record) with
  | Term.VCon _ as value when arguments = [] ->
      Eval.project core value field projection
  | Term.VRigid (_, spine) as value
    when are_applications core spine && reads_field () ->
      (* Keep the projection and any applications on the rigid receiver. They
         never supply a decrease of their own. Do not apply a field selected
         from a constructor, which could compute an arbitrary call. *)
      apply t env (Eval.project core value field projection) arguments
  | _ -> t.matrix.opaque

(* The shape of a dotted term. A path can equate a point constructor with one
   of its fields. A forced occurrence of that constructor therefore gives no
   structural descent. Keep real splits and the ordinary constructors around a
   dotted higher constructor visible. *)
let rec forced_shape t env term =
  let e = t.state in
  let core = e.core in
  match Term.spine_view [] term with
  | Term.Con id, _
    when Session.Ids.mem e.session.higher_inductive
           (Term.constructor_info core id).Term.datatype ->
      t.matrix.opaque
  | Term.Def id, _ when id <> t.matrix.sizes.successor && core.faces.path < 0 ->
      if
        id < t.first_member && Session.Ids.length e.session.higher_inductive = 0
      then Compare.remember_dot core t.matrix.dot_heads id;
      shape t env term
  | ((Term.Con _ | Term.Def _) as head), arguments ->
      List.fold_left
        (fun value argument ->
          Term.tick core;
          Eval.apply core value (forced_shape t env argument))
        (Eval.eval core env head) arguments
  | _ -> shape t env term

(* Visit the types that inference supplied for the composition [term], whose
   argument [solved] would otherwise be dropped or kept unread. Answers whether
   it did. *)
let visit_composition t ~visit env size term argument solved =
  let e = t.state in
  let is_small () = Expansion.expansion_size e.core solved = `Small in
  match (Inline.composition_input e e.core term argument, solved) with
  | Some Inline.Source, _ when is_small () ->
      (* Check the inferred source directly. It can itself call the recursive
         function at a different subtree. *)
      visit solved;
      true
  | Some (Inline.Family slot), Term.Lam (binder, _) when is_small () -> (
      Term.charge e.core slot;
      match shape t env (Term.Var slot) with
      | Term.VRigid (level, []) when level >= 0 && level < size ->
          (* Keep every call in the solved family. Supply the very same subtree
             variable under the fresh argument. *)
          let image = Term.App (Term.Var (size - level), Term.Var 0) in
          let family = Inline.shift 0 1 solved in
          visit (Term.Lam (binder, Term.App (family, image)));
          true
      | _ -> false)
  | _ -> false

(* The term with its INLINE functions unfolded, up to [fuel] deep. An argument
   that a function drops stays when it can hide a call. *)
let inlined t ?(fuel = 16) ?visit_unused ?visit_result env size term =
  let may_call term = Termination_terms.may_call t.group.functions term in
  let core = t.state.core in
  let rec under_binders depth env index =
    if index = depth then env
    else
      under_binders depth (Expansion.variable (size + index) :: env) (index + 1)
  in
  (* Read through solved metavariables before deciding whether inlining may
     drop the argument. *)
  let is_kept depth argument =
    may_call argument
    &&
    let solved =
      Expansion.instantiate core (size + depth)
        (under_binders depth env 0)
        argument
    in
    may_call solved
    &&
    match visit_result with
    | Some visit when depth = 0 ->
        not (visit_composition t ~visit env size term argument solved)
    | _ -> true
  in
  Inline.unfold_inline ?visit_unused t.state core ~kept:is_kept fuel term
