(* Introduction and elimination forms that interaction commands write for a
   type: what refine introduces at an empty goal, the constructors a case
   split puts in a pattern, and the variables it binds for a function type. *)

(* A name for a new variable that no variable of the context has. *)
let fresh names base =
  let base = if base = "" || base = "_" then "x" else base in
  let rec choose suffix =
    let candidate = base ^ Print.subscript suffix in
    if List.mem candidate names then choose (suffix + 1) else candidate
  in
  if List.mem base names then choose 1 else base

(* The explicit fields of a constructor: its type's explicit binders after
   the datatype's parameters. *)
let explicit_fields (constructor : Term.term) ~parameters ~fields =
  let rec count skip fields acc = function
    | Term.Pi (_, _, codomain) when skip > 0 ->
        count (skip - 1) fields acc codomain
    | Term.Pi (binder, _, codomain) when fields > 0 ->
        count 0 (fields - 1)
          (if binder.Term.visibility = Term.Explicit then acc + 1 else acc)
          codomain
    | _ -> acc
  in
  count parameters fields 0 constructor

let no_intro = Error "No introduction forms found."

(* Agda's [introTactic] for an empty goal of this type. *)
let intro core names type_ =
  let short id = Term.short_name (Term.global core id).Term.name in
  match Eval.force core type_ with
  | Term.VPi (binder, _, _) -> (
      (* As Agda, every leading explicit argument at once, or one hidden. *)
      let rec explicit level type_ acc =
        match Eval.force core type_ with
        | Term.VPi (binder, _, closure)
          when binder.Term.visibility = Term.Explicit && List.length acc < 32 ->
            explicit (level + 1)
              (Eval.instantiate core closure (Term.VRigid (level, [])))
              (binder.name :: acc)
        | _ -> List.rev acc
      in
      let name = fresh names binder.Term.name in
      match binder.visibility with
      | Term.Explicit ->
          let chosen =
            List.fold_left
              (fun chosen base -> chosen @ [ fresh (names @ chosen) base ])
              []
              (explicit (List.length names) type_ [])
          in
          Ok ("λ " ^ String.concat " " chosen ^ " → ?")
      | Term.Implicit -> Ok ("λ {" ^ name ^ "} → ?")
      | Term.Instance -> Ok ("λ ⦃ " ^ name ^ " ⦄ → ?"))
  | Term.VDef (id, _) -> (
      match (Term.global core id).Term.definition with
      | Term.Datatype { Term.record = true; projections; _ } ->
          let field index id =
            (if index = 0 then "" else " ; ") ^ short id ^ " = ?"
          in
          Ok
            ("record { "
            ^ String.concat "" (Array.to_list (Array.mapi field projections))
            ^ " }")
      | Term.Datatype { Term.constructors = [| constructor |]; parameters; _ }
        -> (
          let global = Term.global core constructor in
          match global.Term.definition with
          | Term.Constructor { Term.fields; _ } ->
              let arity = explicit_fields global.type_ ~parameters ~fields in
              Ok
                (String.concat " "
                   (short constructor :: List.init arity (fun _ -> "?")))
          | _ -> no_intro)
      | Term.Datatype { Term.constructors; _ }
        when Array.length constructors > 1 ->
          Error
            ("Don't know which constructor to introduce of "
            ^ String.concat " " (Array.to_list (Array.map short constructors)))
      | _ -> no_intro)
  | _ -> no_intro

(* One explicit field of a constructor pattern a case split writes. *)
type field = {
  field_name : string;  (** The binder's name, ["x"] when anonymous. *)
  recursive : bool;  (** Its type is the split variable's datatype. *)
  may_be_empty : bool;  (** Its type is an indexed or empty datatype. *)
  shadows : bool;  (** A name in scope at the goal has the same spelling. *)
}

type form = Applied | Record_syntax
type split = { constructor : string; form : form; fields : field list }

(* Whether a type can be empty by one split: a datatype with indices, whose
   constructors may all fail to unify, or one without constructors. *)
let may_be_empty core type_ =
  match Eval.force core type_ with
  | Term.VDef (id, _) -> (
      match (Term.global core id).Term.definition with
      | Term.Datatype { Term.record = false; indices; constructors; _ } ->
          indices > 0 || Array.length constructors = 0
      | _ -> false)
  | _ -> false

let parameter_values core spine ~parameters =
  List.rev
    (List.filter_map
       (function
         | Term.EApp operand -> Some (Eval.force_operand core operand)
         | Term.EProj _ -> None)
       spine)
  |> List.filteri (fun index _ -> index < parameters)

(* The explicit fields of a constructor applied to the datatype's
   parameters, each named and classified. *)
let fields core ~in_scope ~datatype ~level constructor parameters =
  let global = Term.global core constructor in
  let rec skip type_ = function
    | [] -> Some type_
    | value :: rest -> (
        match Eval.force core type_ with
        | Term.VPi (_, _, closure) ->
            skip (Eval.instantiate core closure value) rest
        | _ -> None)
  in
  let rec collect level remaining type_ acc =
    if remaining = 0 then List.rev acc
    else
      match Eval.force core type_ with
      | Term.VPi (binder, domain, closure) ->
          let acc =
            if binder.Term.visibility <> Term.Explicit then acc
            else
              let name =
                if binder.name = "" || binder.name = "_" then "x"
                else binder.name
              in
              {
                field_name = name;
                recursive =
                  (match Eval.force core domain with
                  | Term.VDef (other, _) -> other = datatype
                  | _ -> false);
                may_be_empty = may_be_empty core domain;
                shadows = in_scope name;
              }
              :: acc
          in
          collect (level + 1) (remaining - 1)
            (Eval.instantiate core closure (Term.VRigid (level, [])))
            acc
      | _ -> List.rev acc
  in
  match (global.Term.definition, skip global.type_value parameters) with
  | Term.Constructor { Term.fields; _ }, Some type_ ->
      Some (collect level fields type_ [])
  | _ -> None

(* The constructor patterns of a datatype or record, as Agda's case split
   writes them: a constructor applied to its explicit fields, or record
   syntax for a record without a named constructor; [None] for any other
   type. *)
let constructors ?(in_scope = fun _ -> false) core ~level type_ =
  match Eval.force core type_ with
  | Term.VDef (id, spine) -> (
      match (Term.global core id).Term.definition with
      | Term.Datatype { Term.record; constructors; parameters; projections; _ }
        ->
          let parameters = parameter_values core spine ~parameters in
          let split constructor =
            let short = Term.short_name (Term.global core constructor).name in
            if record && short = "constructor" then
              Some
                {
                  constructor = short;
                  form = Record_syntax;
                  fields =
                    Array.to_list projections
                    |> List.map (fun projection ->
                           let name =
                             Term.short_name (Term.global core projection).name
                           in
                           {
                             field_name = name;
                             recursive = false;
                             may_be_empty = false;
                             shadows = in_scope name;
                           });
                }
            else
              Option.map
                (fun fields -> { constructor = short; form = Applied; fields })
                (fields core ~in_scope ~datatype:id ~level constructor
                   parameters)
          in
          Some (List.filter_map split (Array.to_list constructors))
      | _ -> None)
  | _ -> None

(* The binder names of a function type's leading explicit arguments, at most
   [limit], skipping hidden ones, as a case split with nothing to split
   introduces them. *)
let arguments core ~level type_ =
  let rec collect level limit acc type_ =
    if limit = 0 then List.rev acc
    else
      match Eval.force core type_ with
      | Term.VPi (binder, _, closure) ->
          let next = Eval.instantiate core closure (Term.VRigid (level, [])) in
          collect (level + 1) (limit - 1)
            (if binder.Term.visibility = Term.Explicit then binder.name :: acc
             else acc)
            next
      | _ -> List.rev acc
  in
  collect level 32 [] type_
