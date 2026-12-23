(* Reflected terms without subterms to unquote: withheld terms, literals, holes
   and the sorts of a given level. *)

module Values = Reflection_values

(* [term] of type [type_], once that is the type that was expected. *)
let conforms (r : Tc_run.t) ctx term type_ expected =
  Session.unify r.e ctx r.token type_ expected;
  term

let out_of_scope () =
  raise (Tc_run.Failed "a reflected variable is out of scope")

(* The value in [ctx] of a term over [level] variables. Any that [ctx] does not
   have must not occur. *)
let in_context (r : Tc_run.t) (ctx : Session.ctx) level term =
  if level > ctx.level && Term.free_in_range ctx.level (level - ctx.level) term
  then out_of_scope ();
  let variable index =
    let target = ctx.level - 1 - index in
    if target >= 0 then Term.VRigid (target, []) else Term.VDef (Term.erased, [])
  in
  let env =
    List.init level (fun index -> { Term.operand_raw = variable index })
  in
  Eval.eval r.e.core env term

(* A withheld term, read by de Bruijn index in the context where it is
   unquoted, like a reflected term. *)
let withheld (r : Tc_run.t) (ctx : Session.ctx) key expected =
  let e = r.e in
  let term, type_, level, origin = Hashtbl.find r.stand_ins key in
  Hole_scopes.check r ctx origin;
  let at term = in_context r ctx level term in
  let is_hole value =
    match Eval.force e.core value with Term.VFlex _ -> true | _ -> false
  in
  let value = at term in
  match (origin, Eval.force e.core expected) with
  | Tc_run.Inferred_hole, (Term.VSort _ as sort)
    when Tc_run.at_origin r ctx && is_hole value ->
      (* An inferred macro result need not have a known sort yet.
         Use the sort checked on the other side, including Setω,
         and check the solution just like a typed hole. *)
      Metas.expect_meta_type e ctx r.token value sort;
      Session.quote e ctx value
  | _ ->
      let type_ = at (Lazy.force type_) in
      conforms r ctx (Session.quote e ctx value) type_ expected

let literal (r : Tc_run.t) ctx literal expected =
  let e = r.e and kit = r.kit in
  let typed literal builtin =
    let type_ = Term.VDef (Values.need e r.token builtin, []) in
    conforms r ctx (Term.Lit literal) type_ expected
  in
  match Values.view r literal with
  | Term.VCon (id, [ value ]) -> (
      match Values.view r (Eval.force_operand e.core value) with
      | Term.VLit ((Term.Nat _ | Term.Wide_nat _) as literal)
        when id = kit.literal_nat ->
          typed literal "NATURAL"
      | Term.VLit (Term.Text _ as literal) when id = kit.literal_string ->
          typed literal "STRING"
      | Term.VLit (Term.Character _ as literal) when id = kit.literal_char ->
          typed literal "CHAR"
      | Term.VLit (Term.Name _ as literal) when id = kit.literal_name ->
          typed literal "QNAME"
      | Term.VLit (Term.Float _ as literal) when id = kit.literal_float ->
          typed literal "FLOAT"
      (* Agda 2.8.0 fails internally on a reflected word literal. *)
      | _
        when not
               (id = kit.literal_nat || id = kit.literal_float
              || id = kit.literal_string || id = kit.literal_char
              || id = kit.literal_name) ->
          Session.unsupported e r.token "unquoting this literal"
      | value -> Values.non_canonical r ~value "literal")
  | value -> Values.non_canonical r ~value "literal"

(* Only a hole that this run made can be named by a metavariable. *)
let hole (r : Tc_run.t) ctx value ~meta ~spine expected =
  let known =
    match (Values.view r meta, Values.items r spine) with
    | Term.VLit (Term.Metavariable meta), arguments -> (
        match Session.Generated.find_opt meta !(r.holes) with
        | Some saved
          when Reflection_holes.matches r ctx value meta arguments saved ->
            Some saved
        | Some saved -> Replayed_holes.replay r ctx value meta saved
        | None -> None)
    | _ -> None
  in
  match known with
  | Some (term, type_, _, _) -> conforms r ctx term type_ expected
  | None ->
      Session.unsupported r.e r.token
        "unquoting a metavariable other than the hole of the tactic"

let sort (r : Tc_run.t) ctx number expected =
  let number = Values.natural r number in
  let rec level count =
    if count = 0 then Term.Def Term.level_zero
    else Term.App (Term.Def Term.level_suc, level (count - 1))
  in
  if number > 1_000_000 then raise (Term.Resource_exhausted Term.Literal);
  conforms r ctx
    (Term.Sort (Term.Universe (level number)))
    (Term.VSort (Term.VUniverse (Term.VLevel (number + 1, []))))
    expected
