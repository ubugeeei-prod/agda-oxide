module Telescope = Records_telescope

(* How transport along a line of record types computes each field. Only a
   record in [Set] with parameters, whose fields are all present at run
   time, computes this way under Cubical Agda. *)
type t = {
  fields : Term.field_transport array;
  (* Projections are the only eliminators: without eta or matching, each
     field computes as a copattern clause. *)
  by_copatterns : bool;
}

let applies (record : Telescope.record) (telescope : Telescope.t) =
  let in_set = function Term.VUniverse _ -> true | _ -> false in
  let present (field : Telescope.field) =
    in_set field.sort
    && not (field.binder.Term.irrelevant || field.binder.erased)
  in
  Options.cubical_compatible record.state.options
  && (not telescope.directives.coinductive)
  && record.parameters.level > 0
  && in_set record.sort
  && List.for_all present telescope.fields

let start record (telescope : Telescope.t) =
  let { Telescope.eta; pattern; _ } = telescope.directives in
  let count = List.length telescope.fields in
  {
    fields =
      (if applies record telescope then Array.make count Term.Needs_filler
       else [||]);
    by_copatterns = eta = Some false && not pattern;
  }

let is_active transport = Array.length transport.fields > 0

(* The transport of field number [index], from its type over the record
   value [with_record] binds. [projections] are those of earlier fields. *)
let field_transport (record : Telescope.record) transport ~with_record
    ~projections ~first ~index (field : Telescope.field) field_term =
  let e = record.state and arity = record.parameters.level in
  let is_parameter slot = slot > 0 && slot <= arity in
  let independent = not (Term.free_in 0 field_term) in
  match (field_term, field.sort) with
  | _, Term.VUniverse level when transport.by_copatterns && independent ->
      let level = Session.quote e with_record level in
      if Term.free_in 0 level then Term.Copattern_filler
      else Term.Copattern_field { level; domain = field_term }
  | _ when transport.by_copatterns -> Term.Copattern_filler
  | Term.App (Term.Var slot, Term.Proj (Term.Var 0, 0, projection)), _
    when index = 1 && projection = projections.(0) && is_parameter slot -> (
      let position = arity - slot in
      match (transport.fields.(0), first.Telescope.sort) with
      | Term.Type_parameter _, Term.VUniverse level ->
          let first_level = Session.quote e record.parameters level in
          Term.Family_parameter { position; first_level }
      | _ -> Term.Type_parameter position)
  | (Term.Var slot | Term.App (Term.Var slot, Term.Proj (Term.Var 0, _, _))), _
    when is_parameter slot ->
      Term.Type_parameter (arity - slot)
  | (Term.App _ | Term.Proj _ | Term.Pi _), Term.VUniverse level
    when independent ->
      let level = Session.quote e with_record level in
      Term.Independent_field { level; domain = field_term }
  | _ -> Term.Needs_filler
