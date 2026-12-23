(* Agda's [termToPattern] retains a rigid application of this function as a
   dot. *)
let is_kept_application (e : Session.state) id =
  id >= 0 && e.core.faces.path < 0
  && Session.Ids.length e.session.higher_inductive = 0
  && Session.copied_from e.session id < 0
  && (not (Session.Ids.mem e.session.fields id))
  && (not (Session.Ids.mem e.session.inline id))
  && (not (Eval.rewriting_active e.core))
  &&
  match Term.global e.core id with
  | {
   sealed = false;
   definition = Term.Function { tree = Some _; builtin = None; _ };
   _;
  } ->
      true
  | _ -> false

(* Whether constructors of the datatype count as patterns. An eta wrapper
   preserves the shapes in its fields, even at the root of an index. Only data
   inside it can witness descent. *)
let keeps_shape (e : Session.state) data =
  match Session.datatype_of e data with
  | Some { Term.record = false; _ } -> true
  | Some _ ->
      Term.eta_record e.core data
      && not (Session.Ids.mem e.session.coinductive data)
  | None -> false

(* Whether the value is made of variables, literals and constructors only, and
   where [allow_dots] of rigid applications. [successor] is that of sizes: under
   --sized-types it is a constructor here, as in Agda's termination checker
   ([termToPattern]). *)
let rec is_structural (e : Session.state) ~successor ~allow_dots value =
  Term.tick e.core;
  match Eval.force e.core value with
  | Term.VLit (Term.Nat _ | Term.Wide_nat _) | Term.VRigid (_, []) -> true
  | Term.VDef (id, [ Term.EApp inner ]) when id = successor ->
      is_structural e ~successor ~allow_dots (Eval.force_operand e.core inner)
  | Term.VBlocked (id, (_ :: _ as spine), k)
    when allow_dots && k = Term.rigid && is_kept_application e id ->
      (* A checked index can identify that whole application, never one
         of its arguments. Preserve only first-order inputs. *)
      List.for_all
        (function
          | Term.EApp argument ->
              is_structural e ~successor ~allow_dots:false
                (Eval.force_operand e.core argument)
          | Term.EProj _ -> false)
        spine
  | Term.VCon (id, arguments) ->
      let constructor = Session.constructor_of e id in
      keeps_shape e constructor.Term.datatype
      && List.length arguments = constructor.fields
      && Eval.for_all_values e.core
           (is_structural e ~successor ~allow_dots)
           arguments
  | _ -> false

(* Keep data shapes and variables determined by index equations on variables
   that were already in scope. Newly introduced fields have their own branch
   slots. *)
let index_refinements (e : Session.state) (before : Session.ctx) split
    (after : Session.ctx) =
  let fields = after.Context.level - before.Context.level in
  let successor =
    match Session.builtin e "SIZESUC" with
    | Some id when Options.sized_types e.options -> id
    | _ -> -1
  in
  let refinement value =
    match Eval.force e.core value with
    | ( Term.VLit (Term.Nat _ | Term.Wide_nat _)
      | Term.VCon _ | Term.VDef _ | Term.VBlocked _ ) as shape
      when is_structural e ~successor ~allow_dots:true shape ->
        Some (Session.quote e after shape)
    (* An index equation can also identify two variables. *)
    | Term.VRigid (_, []) as alias -> Some (Session.quote e after alias)
    | _ -> None
  in
  let rec collect index found before_bound after_bound values =
    match (before_bound, after_bound, values) with
    | [], [], [] -> List.rev found
    | was_bound :: before, is_bound :: after_bound, value :: values ->
        let value = Eval.force_operand e.core value in
        Term.tick e.core;
        let is_refined = was_bound && (not is_bound) && index <> split in
        let found =
          match if is_refined then refinement value else None with
          | Some term -> (index, term) :: found
          | None -> found
        in
        collect (index + 1) found before after_bound values
    | _ -> raise (Term.Internal "index refinement context")
  in
  let after_bound = Context.drop fields after.bound in
  if after_bound == before.bound then []
  else
    collect fields [] before.bound after_bound (Context.drop fields after.env)
