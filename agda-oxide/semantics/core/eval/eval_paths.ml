module Operands = Eval_operands

(* Only a saturated primitive on a PathP carrier can be observed
   at a point this way. Never reinterpret a projection spine. *)
let path_composition st head spine =
  match
    (st.Term.globals.(head).Term.definition, Operands.observed_spine st spine)
  with
  | ( Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)),
      [
        Term.EApp _;
        Term.EApp _;
        Term.EApp _;
        Term.EApp { Term.operand_raw = Term.VDef (p, [ _; _; _; _ ]) };
        Term.EApp _;
      ] ) ->
      p = st.faces.path && st.faces.path_elim >= 0 && st.faces.union >= 0
  | _ -> false

(* Retain the interval arguments in the same order as ordinary fields,
   newest first. At a face, path application has already selected the
   specified endpoint instead of leaving this constructor in the interior. *)
type constructor_faces =
  | Line_faces of Term.value * Term.value * Term.value
  | Square_faces of Term.value * Term.value
  | Higher_faces of Term.operand list

let direct_path_constructor st = function
  | Term.VDef
      ( head,
        [
          Term.EApp (j as j_operand);
          Term.EApp path;
          Term.EApp y;
          Term.EApp x;
          _;
          _;
        ] )
    when st.Term.globals.(head).Term.definition = Term.Primitive Term.Path_apply
    -> (
      let j = Operands.force_operand st j in
      let path = Operands.force_operand st path in
      let y = Operands.force_operand st y in
      let x = Operands.force_operand st x in
      match Operands.observed st path with
      | Term.VCon (id, fields) ->
          Some (id, j_operand :: fields, Line_faces (j, x, y))
      | Term.VDef
          ( inner,
            [
              Term.EApp (i as i_operand);
              Term.EApp { Term.operand_raw = Term.VCon (id, fields) };
              _;
              _;
              _;
              _;
            ] )
        when inner = head ->
          let i = Operands.force_operand st i in
          Some (id, j_operand :: i_operand :: fields, Square_faces (i, j))
      | Term.VDef (inner, [ Term.EApp k; Term.EApp path; _; _; _; _ ])
        when inner = head ->
          (* Walk towards the constructor, collecting coordinates in source
             order. Only the branch environment stores them newest first. *)
          let path = Operands.force_operand st path in
          let rec collect coordinates = function
            | Term.VDef (id, [ Term.EApp i; Term.EApp path; _; _; _; _ ])
              when id = head ->
                let path = Operands.force_operand st path in
                Term.tick st;
                collect (i :: coordinates) path
            | Term.VCon (id, fields) ->
                Some
                  ( id,
                    List.rev_append coordinates fields,
                    Higher_faces coordinates )
            | _ -> None
          in
          collect [ k; j_operand ] path
      | _ -> None)
  | _ -> None

(* Restrict the suspension rules to two distinct nullary points and
   one interval constructor carrying a direct type parameter. Loops
   and dependent boundaries retain their existing conversion rules. *)
let suspension_edge st head =
  let data = Term.datatype_info st head in
  let point p =
    let c = Term.constructor_info st p in
    c.datatype = head && c.fields = 0 && not (Term.global st p).sealed
  in
  let rec field n = function
    | Term.Pi (_, _, body) when n > 0 ->
        Term.tick st;
        field (n - 1) body
    | Term.Pi (binder, Term.Var 0, body)
      when n = 0 && not (binder.erased || binder.irrelevant) -> (
        match Term.spine4 body with
        | Term.Applied4 (Term.Def p, _, _, Term.Con a, Term.Con b) ->
            p = st.faces.path && a <> b && point a && point b
        | _ -> false)
    | _ -> false
  in
  if
    Array.length data.constructors <> 3
    || data.parameters > 2 || data.parameters = 0
    || (Term.global st head).sealed
  then Null
  else
    let edge = data.constructors.(2) in
    let info = Term.constructor_info st edge in
    if
      info.fields = 1
      && info.parameters = data.parameters
      && (not (Term.global st edge).sealed)
      && field data.parameters (Term.global st edge).type_
    then This edge
    else Null

(* A defined datatype without indices that is neither a record nor
   sealed. Its Kan operations are its own. *)
let plain_data st head =
  head >= 0
  && (not (Term.global st head).Term.sealed)
  &&
  match (Term.global st head).Term.definition with
  | Term.Datatype
      { Term.indices = 0; Term.record = false; Term.defined = true; _ } ->
      true
  | _ -> false
