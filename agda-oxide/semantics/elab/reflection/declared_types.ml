(* The type of a term from the signature of the definition at its head,
   without evaluating it. *)

let signature core id =
  Unify.instantiate_solved core 0 (Term.global core id).type_

(* The definition that a term is an eta expansion of, by hidden arguments. *)
let eta_expanded core term =
  let rec head count index = function
    | Term.App (fn, Term.Var variable) when index < count && variable = index ->
        Term.tick core;
        head count (index + 1) fn
    | Term.Def id when id >= 0 && index = count && count > 0 -> Some id
    | _ -> None
  in
  let rec body count = function
    | Term.Lam ({ visibility = Term.Implicit; _ }, inner) ->
        Term.tick core;
        body (count + 1) inner
    | inner -> head count 0 inner
  in
  body 0 term

(* A closed term: a definition, one applied to another definition, or an eta
   expansion. *)
let declared_type core = function
  | Term.Def id when id >= 0 -> Some (signature core id)
  | Term.App (Term.Def id, (Term.Def argument as value))
    when id >= 0 && argument >= 0 -> (
      match signature core id with
      | Term.Pi ({ visibility = Term.Explicit; _ }, _, result) ->
          Some
            (Quotation.substitute ~lambda_annotations:true core [ value ] result)
      | _ -> None)
  | Term.Lam _ as term -> Option.map (signature core) (eta_expanded core term)
  | _ -> None

(* The type of a projection's receiver: a closed term, or a definition applied
   to variables that [rigid] accepts. *)
let receiver_type core ~level ~rigid receiver =
  let rec result arguments rest type_ =
    Term.tick core;
    match (rest, type_) with
    | [], _ ->
        Some
          (Quotation.substitute ~lambda_annotations:true core
             (List.rev arguments) type_)
    | _ :: rest, Term.Pi (_, _, body) -> result arguments rest body
    | _ -> None
  in
  if level = 0 then declared_type core receiver
  else
    match Term.spine_view [] receiver with
    | Term.Def id, (_ :: _ as arguments)
      when id >= 0 && List.for_all rigid arguments ->
        result arguments arguments (signature core id)
    | _ -> None

(* The hidden argument that types the last one of a one-clause function, with
   its index among the arguments. It has to be a solved metavariable. *)
let inferred_type core (callee : Term.global) tree arguments =
  let rec find arguments type_ tree given =
    Term.tick core;
    match (arguments, type_, tree) with
    | ( [],
        Term.Pi ({ visibility = Term.Explicit; _ }, Term.Var index, _),
        Term.Bind (Term.Body _) ) -> (
        match List.nth_opt given index with
        | Some (Term.Implicit, (Term.Meta meta as hole))
          when Term.meta_solved core meta ->
            Some (index, hole)
        | _ -> None)
    | argument :: rest, Term.Pi (binder, _, body), Term.Bind tree ->
        find rest body tree ((binder.visibility, argument) :: given)
    | _ -> None
  in
  find arguments callee.type_ tree []

(* A declaration helper can quote both a named argument and the type
   inferred for it. Recover the syntax of the inferred type only from
   that argument's checked signature and verify it against the solution. *)
let evaluate_captured (e : Session.state) (ctx : Session.ctx) fn last =
  let core = e.core in
  let apply (index, hole) =
    let syntax =
      match last with
      | Term.Lam _ -> Unify.instantiate_solved core ctx.level last
      | _ -> last
    in
    match declared_type core syntax with
    | Some type_
      when Unify.convertible core ctx.level (Session.eval e ctx hole)
             (Session.eval e ctx type_) ->
        Some
          (Eval.apply_tactic ~last:(syntax, index, type_) core ctx.env fn
             (Session.eval e ctx last))
    | _ -> None
  in
  match Term.spine_view [] fn with
  | Term.Def head, arguments
    when head >= 0 && Term.rewrite_rules_for core head = [] -> (
      let callee = Term.global core head in
      match callee.definition with
      | Term.Function { tree = Some tree; builtin = None; _ }
        when not callee.sealed ->
          Option.bind (inferred_type core callee tree arguments) apply
      | _ -> None)
  | _ -> None

let declaration (e : Session.state) ctx term =
  let captured =
    match term with
    | Term.App (fn, last)
      when Option.is_some e.core.operand_capture
           && not (Eval.rewriting_active e.core) ->
        evaluate_captured e ctx fn last
    | _ -> None
  in
  match captured with Some value -> value | None -> Session.eval e ctx term
