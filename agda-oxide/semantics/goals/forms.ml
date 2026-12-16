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

(* The explicit field names of a constructor, after the datatype's
   parameters. *)
let field_names (constructor : Term.term) ~parameters ~fields =
  let rec collect skip fields acc = function
    | Term.Pi (_, _, codomain) when skip > 0 ->
        collect (skip - 1) fields acc codomain
    | Term.Pi (binder, _, codomain) when fields > 0 ->
        collect 0 (fields - 1)
          (if binder.Term.visibility = Term.Explicit then binder.name :: acc
           else acc)
          codomain
    | _ -> List.rev acc
  in
  collect parameters fields [] constructor

(* The constructors of an inductive datatype, each with the names of its
   explicit fields; [None] for any other type. *)
let constructors core type_ =
  match Eval.force core type_ with
  | Term.VDef (id, _) -> (
      match (Term.global core id).Term.definition with
      | Term.Datatype { Term.record = false; constructors; parameters; _ } ->
          Some
            (Array.to_list constructors
            |> List.filter_map (fun constructor ->
                   let global = Term.global core constructor in
                   match global.Term.definition with
                   | Term.Constructor { Term.fields; _ } ->
                       Some
                         ( Term.short_name global.name,
                           field_names global.type_ ~parameters ~fields )
                   | _ -> None))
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
