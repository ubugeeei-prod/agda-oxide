(* When two contexts under [extendContext] are the same one, so that syntax
   made in one can be used in the other. *)

(* A type that only depends on the first [level] variables and is solved. *)
let is_closed core level type_ =
  let term = Eval.quote core level type_ in
  let in_scope = ref true in
  Context.iter_free_levels level
    (fun variable ->
      if variable < 0 || variable >= level then in_scope := false)
    term;
  !in_scope && not (Instances.exists_meta (fun _ -> true) term)

(* Every part of [ctx] is the original context's, by identity. *)
let is_original (r : Tc_run.t) (ctx : Session.ctx) =
  Tc_run.at_origin r ctx
  && ctx.types == r.origin.types
  && ctx.binders == r.origin.binders
  && ctx.bound == r.origin.bound
  && ctx.telescope == r.origin.telescope

(* An extended context may be reconstructed under a lambda. Require the
   original prefix by identity. Every new slot must bind itself at the
   same domain and modality, and the domain can only use earlier slots. For a
   [product] the two domains must also have the same normal form. *)
let equivalent ?(product = false) (r : Tc_run.t) (scope : Session.ctx)
    (ctx : Session.ctx) =
  let core = r.e.core in
  let same_binder (left : Term.binder) (right : Term.binder) =
    left.visibility = right.visibility
    && not (left.irrelevant || right.irrelevant || left.erased || right.erased)
  in
  let same_domain slot left right =
    (if product then
       Term.equal_terms (Eval.quote core slot left) (Eval.quote core slot right)
     else is_closed core slot left && is_closed core slot right)
    && Unify.convertible core slot left right
  in
  let rec same level (left : Session.ctx) (right : Session.ctx) =
    Term.tick core;
    if level = r.origin.level then is_original r left && is_original r right
    else
      match (left, right) with
      | ( {
            env = { operand_raw = Term.VRigid (left_slot, []) } :: _;
            bound = true :: _;
            binders = left_binder :: _;
            types = left_type :: _;
            _;
          },
          {
            env = { operand_raw = Term.VRigid (right_slot, []) } :: _;
            bound = true :: _;
            binders = right_binder :: _;
            types = right_type :: _;
            _;
          } ) ->
          let slot = level - 1 in
          left_slot = slot && right_slot = slot
          && same_binder left_binder right_binder
          && same_domain slot left_type right_type
          && same slot
               (Context.truncate left slot)
               (Context.truncate right slot)
      | _ -> false
  in
  scope.level = ctx.level
  && scope.level > r.origin.level
  && Tc_run.plain_numbering r && same scope.level scope ctx

(* Replay a product only under the original prefix with every extended
   domain checked in order. Conversion alone could identify
   two distinct implicit parameters after further solving. *)
let check (r : Tc_run.t) (ctx : Session.ctx) = function
  | Tc_run.Instance_body scope when not (equivalent r scope ctx) ->
      Session.unsupported r.e r.token "an instance body outside its binder"
  | Tc_run.Product_component scope ->
      let valid =
        if Tc_run.at_origin r scope then
          ctx.env == scope.env && ctx.types == scope.types
          && ctx.binders == scope.binders
        else equivalent ~product:true r scope ctx
      in
      if not valid then
        Session.unsupported r.e r.token "a product component outside its binder"
  | _ -> ()
