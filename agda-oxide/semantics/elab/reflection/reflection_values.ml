(* Reading the reflected values that a metaprogram computes: a value has to be
   canonical before the interpreter acts on it. *)

let need e token name =
  match Session.builtin e name with
  | Some id -> id
  | None ->
      Session.fail e token
        ("unquote needs the " ^ name ^ " builtin (Agda.Builtin.Reflection)")

(* The constructor of the pairs that some operations take or return. *)
let sigma_pair (r : Tc_run.t) =
  (Term.datatype_info r.e.core (need r.e r.token "SIGMA")).constructors.(0)

(* A value with the fields of a constructor in order: the core keeps them
   last first. *)
let view (r : Tc_run.t) value =
  match Eval.force r.e.core value with
  | Term.VCon (id, fields) -> Term.VCon (id, List.rev fields)
  | value -> value

(* The value of a constructor's field or a function's argument. *)
let operand (r : Tc_run.t) value = Eval.force_operand r.e.core value

(* A value that is not canonical. One that waits for a metavariable is a
   computation Agda postpones until the metavariable is solved; agx refuses
   it. *)
let non_canonical (r : Tc_run.t) ?value what =
  if !(r.withheld) then
    Session.unsupported r.e r.token
      "a metaprogram that inspects a withheld reflection";
  let waits =
    match value with
    | Some (Term.VFlex _) -> true
    | Some (Term.VBlocked (_, _, blocker)) -> blocker >= 0
    | _ -> false
  in
  if waits then
    Session.unsupported r.e r.token
      "a metaprogram that waits for a metavariable";
  Session.fail r.e r.token ("Cannot unquote non-canonical " ^ what)

let arguments r spine =
  let rec reverse values = function
    | [] -> values
    | Term.EApp value :: spine -> reverse (operand r value :: values) spine
    | Term.EProj _ :: _ -> non_canonical r "type checking computation"
  in
  reverse [] spine

(* What an operation of the TC monad is, with its arguments. *)
let operation (r : Tc_run.t) value =
  let core = r.e.core in
  Term.tick core;
  match Eval.force core value with
  | Term.VDef (id, spine) -> (List.assoc_opt id r.operations, arguments r spine)
  | _ -> (None, [])

(* The metavariable of a blocker that [blockerMeta] makes. *)
let blocker_meta (r : Tc_run.t) value =
  match view r value with
  | Term.VCon (id, [ meta ])
    when Some id = Session.builtin r.e "AGDABLOCKERMETA" -> (
      match operand r meta with
      | Term.VLit (Term.Metavariable id) -> Some id
      | _ -> None)
  | _ -> None

(* The items of a reflected list. *)
let rec items r value =
  Term.tick r.Tc_run.e.core;
  match view r value with
  | Term.VCon (nil, []) when nil = r.kit.nil -> []
  | Term.VCon (cons, [ item; rest ]) when cons = r.kit.cons ->
      let item = operand r item in
      let rest = operand r rest in
      item :: items r rest
  | value -> non_canonical r ~value "list"

let natural r value =
  match view r value with
  | Term.VLit (Term.Nat number) -> number
  | Term.VLit (Term.Wide_nat _) -> raise (Term.Resource_exhausted Term.Literal)
  | value -> non_canonical r ~value "natural number"

(* A name literal's definition, which need not be declared yet. *)
let declared_or_reserved r value =
  match view r value with
  | Term.VLit (Term.Name name) -> Term.name_target name
  | value -> non_canonical r ~value "name"

let name (r : Tc_run.t) value =
  match view r value with
  | Term.VLit (Term.Name (Term.Defined_name id | Term.Refixed_name (id, _)))
    when match (Term.global r.e.core id).Term.type_ with
         | Term.Def head -> head = Term.erased
         | _ -> false ->
      (* Only operations with a defined missing-name case can recover. *)
      Session.unsupported r.e r.token "a name that is not declared yet"
  | Term.VLit (Term.Name name) ->
      let e = r.e in
      (match name with
      | Term.Copied_name { erased = true; spelling; _ }
        when e.Session.compile_time = 0 ->
          Session.fail e r.token
            ("[DefinitionIsErased] Identifier " ^ spelling
           ^ " is declared erased, so it cannot be used here")
      | _ -> ());
      let id = Term.name_target name in
      Heads.erased_use e r.token id;
      id
  | value -> non_canonical r ~value "name"

let visibility (r : Tc_run.t) value =
  match view r value with
  | Term.VCon (id, []) when id = r.kit.visible -> Term.Explicit
  | Term.VCon (id, []) when id = r.kit.hidden -> Term.Implicit
  | Term.VCon (id, []) when id = r.kit.instance -> Term.Instance
  | value -> non_canonical r ~value "visibility"

let refuse_argument r =
  Session.unsupported r.Tc_run.e r.token
    "unquoting an irrelevant or erased argument"

(* Whether a reflected modality is an erased one. *)
let erased r modality =
  let constant value =
    match view r (operand r value) with
    | Term.VCon (id, []) -> Some id
    | _ -> None
  in
  match view r (operand r modality) with
  | Term.VCon (_, [ relevance; quantity ]) -> (
      match (constant relevance, constant quantity) with
      | Some relevance, Some quantity when relevance = r.Tc_run.kit.relevant ->
          if quantity = r.kit.quantity then false
          else if quantity = r.kit.quantity_zero && Options.erasure r.e.options
          then true
          else refuse_argument r
      | _ -> refuse_argument r)
  | _ -> non_canonical r "modality"

(* Keep quantity on binders. For an application the checked function
   type determines whether the operand is checked at compile time. *)
let argument_mode r value =
  match view r value with
  | Term.VCon (_, [ shown; modality ]) ->
      let shown = operand r shown in
      let erased = erased r modality in
      (visibility r shown, erased)
  | _ -> non_canonical r "argument information"

let argument_info r value =
  match argument_mode r value with
  | visibility, false -> visibility
  | _, true -> refuse_argument r

let text_of r value =
  match view r value with
  | Term.VLit (Term.Text (bytes, start)) -> Term.text_contents bytes start
  | value -> non_canonical r ~value "string"

(* A catchTC handler never receives the error message. Still require a
   canonical reflected definition before omitting its rendering. *)
let discarded_term (r : Tc_run.t) value =
  r.handled && !(r.withheld)
  &&
  match view r value with
  | Term.VCon (id, [ op ])
    when Some id = Session.builtin r.e "AGDAERRORPARTTERM" -> (
      match view r (operand r op) with
      | Term.VCon (tag, [ _; _ ]) -> tag = r.kit.def
      | _ -> false)
  | _ -> false
