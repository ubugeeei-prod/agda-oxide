module Fields = Eval_fields
module Function = Eval_function
module Interval = Eval_interval
module Limits = Eval_limits
module Operands = Eval_operands
module Readback = Eval_readback

(* Only the preceding parameters determine the universe of this type.
   The visible record head bounds the prefix. Under i, slot zero is
   the point and an outer variable n reads slot n-1 of the environment. *)
let parameter_level (engine : Operands.engine) st env prefix =
  let rec apply = function
    | Term.Def head -> This st.Term.globals.(head).type_value
    | Term.App (fn, Term.Var slot) when slot > 0 -> (
        match apply fn with
        | Null -> Null
        | This ty -> (
            Term.tick st;
            match engine.force st ty with
            | Term.VPi (_, _, b) ->
                This
                  (engine.instantiate st b
                     (Operands.read_cell st env (slot - 1)))
            | _ -> Null))
    | _ -> Null
  in
  match apply prefix with
  | Null -> Null
  | This ty -> (
      Term.tick st;
      match engine.force st ty with
      | Term.VPi (_, domain, _) -> (
          match engine.force st domain with
          | Term.VSort (Term.VUniverse level) -> This level
          | _ -> Null)
      | _ -> Null)

(* If the field type is itself a record, the selected parameter
   already describes the line under i. Keep its shared environment
   and skip opening the outer record and closing the inner one over
   fresh captures. Extra projections still need the parent below. *)
let project_parameter (engine : Operands.engine) st id family face base field
    projection =
  match family with
  | Term.VLam (_, c)
    when Eval_deferred.demand_enabled st
         && Operands.Identity_environment.is_shared c.env ->
      let rec select right = function
        | Term.App (fn, _) when right > 0 -> select (right - 1) fn
        | Term.App (fn, body)
          when right = 0 && Fields.record_head st 0 body >= 0 -> (
            match parameter_level engine st c.env fn with
            | Null -> Null
            | This level ->
                let size = Limits.transport_bound engine st family in
                let arg = engine.project st base field projection in
                Term.charge st size;
                let height =
                  Function.abstract_line ~quote:Readback.quote_line engine st
                    size level
                in
                let line =
                  Term.VLam (Term.explicit "i", { c with Term.body })
                in
                This (engine.apply_global st id [ height; line; face; arg ]))
        | _ -> Null
      in
      let head = Fields.record_head st 0 c.body in
      if head < 0 then Null
      else
        let info = Term.datatype_info st head in
        if
          info.eta && field >= 0
          && field < Array.length info.transport_parameters
          && info.projections.(field) = projection
        then
          match info.transport_parameters.(field) with
          | Term.Type_parameter position when position >= 0 ->
              select (info.parameters - position - 1) c.body
          | _ -> Null
        else Null
  | _ -> Null

(* Transport the second component of a dependent pair at empty extent.
   At i its type is B i (transp (λ j → A (i ∧ j)) (~ i) a).
   Close the three open lines before capturing the base. Its free
   variables need not be among those of the type family. *)
let transport_second (engine : Operands.engine) st id (names : Term.kan_names)
    size face la a lb b first second =
  Term.charge st size;
  let env = Operands.Identity_environment.make size in
  let ordinary value =
    Term.VLam
      ( Term.explicit "i",
        { Term.env; Term.body = Readback.quote_line engine st (size + 1) value }
      )
  in
  let line = Function.close_dependent_line engine st size ordinary in
  let point =
    Term.App
      (Term.App (Term.Def names.Term.endpoints.min, Term.Var 1), Term.Var 0)
  in
  let along index =
    Term.Lam (Term.explicit "j", Term.App (Term.Var index, point))
  in
  let filler =
    List.fold_left
      (fun f x -> Term.App (f, x))
      (Term.Def id)
      [
        along 2;
        along 3;
        Term.App (Term.Def names.negation, Term.Var 0);
        Term.Var 4;
      ]
  in
  let family =
    Term.VLam
      ( Term.explicit "i",
        {
          Term.env =
            [
              { Term.operand_raw = line la };
              { Term.operand_raw = line a };
              { Term.operand_raw = line b };
              { Term.operand_raw = first };
            ];
          Term.body = Term.App (Term.App (Term.Var 3, Term.Var 0), filler);
        } )
  in
  engine.apply_global st id [ line lb; family; face; second ]

(* The projection [field] of the transport [id] applied to [spine], with its
   line opened at the fresh point [size]. [parents] are the projections
   already in the spine, outermost first. *)
type projected = {
  engine : Operands.engine;
  st : Term.t;
  id : int;
  spine : Term.spine;
  size : int;
  face : Term.value;
  base : Term.value;
  parents : (int * int) list;
  field : int;
  projection : int;
}

let stuck p = Term.VDef (p.id, Term.EProj (p.field, p.projection) :: p.spine)

let plain_arguments spine =
  List.for_all (function Term.EApp _ -> true | _ -> false) spine

let project_base p = p.engine.project p.st p.base p.field p.projection

(* Transport the projected base along [arg], a type of sort [type_]. *)
let move_field p type_ arg =
  let engine = p.engine and st = p.st in
  match engine.force st type_ with
  | Term.VSort (Term.VUniverse level) ->
      let base =
        List.fold_left
          (fun base (i, q) -> engine.project st base i q)
          p.base p.parents
      in
      Function.transport_field engine st p.id p.size p.face level arg
        { Term.operand_raw = engine.project st base p.field p.projection }
  | _ -> stuck p

(* A second field whose family reads the first one. [first] holds the first
   projection with its level and the record's arguments. *)
let move_dependent p first a codomain family =
  let engine = p.engine and st = p.st in
  match (first, st.Term.globals.(p.id).Term.definition) with
  | Some (fst, level, args), Term.Primitive (Term.Kan (Term.Transport, names))
    when names.Term.negation >= 0 && names.endpoints.min >= 0
         && st.operand_capture = None
         && (not (Operands.rewriting_active st))
         && Interval.interval_endpoint st (engine.force st p.face)
            = Some Term.Interval_zero -> (
      match
        engine.force st
          (engine.instantiate st codomain (Term.VDef (Term.erased, [])))
      with
      | Term.VSort (Term.VUniverse lb) ->
          Term.charge st (List.length args);
          let la =
            engine.eval st
              (List.rev_map (fun value -> { Term.operand_raw = value }) args)
              level
          in
          transport_second engine st p.id names p.size p.face la a lb family
            (engine.project st p.base 0 fst)
            (project_base p)
      | _ -> stuck p)
  | _ -> stuck p

(* A field typed by the record's parameter at [position], or by that
   parameter applied to the first field. Read its sort from the record's
   own telescope. *)
let rec move_parameter p first position type_ args =
  let engine = p.engine and st = p.st in
  Term.tick st;
  match (engine.force st type_, args) with
  | Term.VPi (_, domain, _), arg :: _ when position = 0 -> (
      match engine.force st domain with
      | Term.VPi (_, a, codomain) when not (Term.free_in 0 codomain.Term.body)
        -> (
          match engine.force st arg with
          | Term.VLam (_, body) when not (Term.free_in 0 body.Term.body) ->
              let unused = Term.VDef (Term.erased, []) in
              move_field p
                (engine.instantiate st codomain unused)
                (engine.instantiate st body unused)
          | Term.VDef (head, args) when Fields.constant_family st head args ->
              let unused = Term.VDef (Term.erased, []) in
              move_field p
                (engine.instantiate st codomain unused)
                (engine.apply st arg unused)
          | _ -> move_dependent p first a codomain arg)
      | domain -> move_field p domain arg)
  | Term.VPi (_, _, closure), arg :: rest ->
      move_parameter p first (position - 1)
        (engine.instantiate st closure arg)
        rest
  | _ -> stuck p

(* A field whose level and domain use only the record's parameters. *)
let move_independent p (info : Term.datatype) parameters level domain =
  let engine = p.engine and st = p.st in
  Term.charge st info.parameters;
  let env =
    { Term.operand_raw = Term.VDef (Term.erased, []) }
    :: List.map
         (function
           | Term.EApp arg -> arg | _ -> raise (Term.Internal "record argument"))
         parameters
  in
  let level, domain = (engine.eval st env level, engine.eval st env domain) in
  let reads_parent value =
    Readback.mentions_parent engine st (p.size + 1) value
  in
  if p.parents <> [] && (reads_parent level || reads_parent domain) then stuck p
  else move_field p (Term.VSort (Term.VUniverse level)) domain

(* The type of the projection [outer] of [receiver], an element of [record].
   Return an erased value where the record does not determine it. *)
let field_type (engine : Operands.engine) st receiver record (index, outer) =
  let unknown = Term.VDef (Term.erased, []) in
  let rec instantiate_args t = function
    | [] -> engine.force st t
    | a :: rest -> (
        Term.tick st;
        match engine.force st t with
        | Term.VPi (_, _, c) ->
            instantiate_args (engine.instantiate st c a) rest
        | _ -> unknown)
  in
  match record with
  | Term.VDef (head, params)
    when head >= 0 && not st.Term.globals.(head).Term.sealed -> (
      match st.globals.(head).Term.definition with
      | Term.Datatype info
        when info.Term.record && info.defined
             && index < Array.length info.transport_parameters
             && (info.eta
                ||
                match info.transport_parameters.(index) with
                | Term.Copattern_field _ | Term.Copattern_filler -> true
                | _ -> false)
             && info.projections.(index) = outer
             && List.compare_length_with params info.parameters = 0
             && plain_arguments params ->
          instantiate_args st.globals.(outer).Term.type_value
            (Operands.arguments_of st params @ [ receiver ])
      | _ -> unknown)
  | _ -> unknown

(* Instantiate each parent on the corresponding projection of one
   fresh record. The final domain and universe must omit that record. *)
let innermost_record p record =
  let descend = field_type p.engine p.st in
  let receiver = Term.VRigid (p.size + 1, []) in
  match p.parents with
  | [] -> record
  | [ parent ] -> descend receiver record parent
  | [ ((i, q) as first); second ] ->
      let middle = descend receiver record first in
      descend (Term.VRigid (p.size + 1, [ Term.EProj (i, q) ])) middle second
  | _ -> assert false

let spine_parents = function
  | Term.EProj (j, q) :: Term.EProj (i, p) :: _ -> [ (i, p); (j, q) ]
  | Term.EProj (i, p) :: _ -> [ (i, p) ]
  | _ -> []

let project_transport_line (engine : Operands.engine) st ~defer id spine family
    face base field projection =
  let parents = spine_parents spine in
  let #(size, record) = Fields.open_record_line engine st family in
  let p =
    { engine; st; id; spine; size; face; base; parents; field; projection }
  in
  match innermost_record p record with
  | Term.VDef (head, parameters)
    when head >= 0 && not st.Term.globals.(head).Term.sealed -> (
      match st.globals.(head).Term.definition with
      | Term.Datatype info
        when info.Term.record && info.defined
             && field < Array.length info.transport_parameters
             && (info.eta
                ||
                match info.transport_parameters.(field) with
                | Term.Copattern_field _ -> true
                | _ -> false)
             && info.transport_parameters.(field) <> Term.Needs_filler
             && info.projections.(field) = projection
             && List.compare_length_with parameters info.parameters = 0
             && plain_arguments parameters -> (
          match info.transport_parameters.(field) with
          | Term.Needs_filler | Term.Copattern_filler -> stuck p
          | (Term.Family_parameter _ | Term.Type_parameter _) when parents <> []
            ->
              stuck p
          | Term.Family_parameter { position; first_level } ->
              let args = Operands.arguments_of st parameters in
              let first = Some (info.projections.(0), first_level, args) in
              move_parameter p first position st.globals.(head).Term.type_value
                args
          | Term.Type_parameter position ->
              move_parameter p None position st.globals.(head).Term.type_value
                (Operands.arguments_of st parameters)
          | Term.Copattern_field { domain = Term.Pi _; _ }
            when defer && parents = []
                 && st.call_inference = Term.Unique
                 && st.operand_capture = None
                 && not (Operands.rewriting_active st) ->
              Term.VField_transport (id, Term.EProj (field, projection) :: spine)
          | Term.Independent_field { level; domain }
          | Term.Copattern_field { level; domain } ->
              move_independent p info parameters level domain)
      | _ -> stuck p)
  | _ -> stuck p

(* A field type can be a parameter or a family applied to an earlier
   projection. When both the family and its universe ignore that
   projection, transport needs no filler for the earlier field. *)
let project_transport (engine : Operands.engine) st ~defer id spine family face
    base field projection =
  Limits.with_line_bounds st (fun () ->
      let direct =
        match spine with
        | Term.EProj _ :: _ -> Null
        | _ -> project_parameter engine st id family face base field projection
      in
      match direct with
      | This result -> result
      | Null ->
          project_transport_line engine st ~defer id spine family face base
            field projection)
