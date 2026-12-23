(* The written goal of a copattern's field. The auxiliary function for the
   field has a read-back type, but the record's constructor still has the
   checked field domains with their original names. *)

(* The innermost copattern that is being checked: [parent] is the function it
   defines, the context has [extra] variables after the parent's own, and
   [auxiliary] gives the function that checks each of the [count] fields. *)
type copattern = {
  parent : int;
  extra : int;
  record : int;
  count : int;
  auxiliary : int -> int;
}

(* A lazy copattern stores the auxiliaries in its leaf. Only
   a plain binder prefix preserves the field's context. *)
let rec copattern_leaf core parent extra tree =
  Term.tick core;
  match tree with
  | Term.Bind rest when extra > 0 -> copattern_leaf core parent (extra - 1) rest
  | Term.Copattern { record; fields } ->
      let count = Iarray.length fields and auxiliary = Iarray.get fields in
      Some { parent; extra; record; count; auxiliary }
  | _ -> None

let rec without_domains core count = function
  | Term.Pi (_, _, body) when count > 0 ->
      Term.tick core;
      without_domains core (count - 1) body
  | _ -> count

let active_copattern e (ctx : Session.ctx) =
  let core = e.Session.core in
  match e.active_copatterns with
  | [] -> None
  | parent :: _ -> (
      let global = Term.global core parent in
      match Session.Ids.find_opt e.session.copattern_fields parent with
      | Some (record, fields) ->
          let extra = without_domains core ctx.level global.type_ in
          let count = Array.length fields and auxiliary = Array.get fields in
          Some { parent; extra; record; count; auxiliary }
      | None -> (
          match global.definition with
          | Term.Function { tree = Some tree; _ } ->
              copattern_leaf core parent ctx.level tree
          | _ -> None))

let instantiate core given type_ =
  Quotation.substitute ~lambda_annotations:true core given type_

(* The record type that the parent's signature ends in, over the first
   [first] slots of the context. *)
let record_type e (p : Session.problem) ~argument ~direct ~first parent =
  let core = e.Session.core in
  let signature = (Term.global core parent).type_ in
  let rec after_parameters slot given type_ =
    if slot = first then Some (instantiate core given type_)
    else
      match type_ with
      | Term.Pi (_, _, body) ->
          Term.tick core;
          after_parameters (slot + 1) (argument slot :: given) body
      | _ -> None
  in
  if direct then Quotation.signature_in_context core p.ctx first signature
  else if first = p.flexible && p.exposed <> [] then
    after_parameters 0 [] signature
  else None

(* The domain of the owner's field in the constructor's [signature], with the
   parameters and earlier fields that it can refer to. *)
let owner_field e (p : Session.problem) copattern (info : Term.datatype) ~self
    ~parameters given signature =
  let core = e.Session.core in
  let rec find index given signature =
    Term.tick core;
    match signature with
    | Term.Pi (_, _, body) when index < 0 -> find (index + 1) given body
    | Term.Pi (_, domain, body) when index < copattern.count ->
        if copattern.auxiliary index = p.owner then Some (given, domain)
        else
          let earlier = Term.Proj (self, index, info.projections.(index)) in
          find (index + 1) (earlier :: given) body
    | _ -> None
  in
  find (-parameters) given signature

(* The type below the implicit binders of a field that the context's last
   variables stand for. Keep the parent's variables for implicit module
   application. After a field split, aliases are not additional arguments. *)
let below_implicits e (p : Session.problem) ~argument ~direct ~first ~extra
    given domain =
  let core = e.Session.core and ctx = p.ctx in
  let rec visit variables slots given type_ =
    Term.tick core;
    match (variables, slots, type_) with
    | 0, [], _ -> Some (instantiate core given type_)
    | _, [], Term.Pi ({ visibility = Term.Implicit; _ }, _, body)
      when direct && variables > 0
           && Quotation.variable_slot core ctx.level ctx.env (variables - 1) ->
        visit (variables - 1) [] (Term.var (variables - 1) :: given) body
    | ( _,
        (slot : Session.exposed) :: rest,
        Term.Pi ({ visibility = Term.Implicit; _ }, _, body) )
      when slot.exposed_visibility = Term.Implicit && slot.exposed_slot >= first
      ->
        visit 0 rest (argument slot.exposed_slot :: given) body
    | _ -> None
  in
  if direct then visit extra [] given domain
  else visit 0 (List.rev p.exposed) given domain

(* The parent applied to its own variables, the [extra] last ones aside. *)
let applied_parent core (ctx : Session.ctx) copattern =
  let rec apply fn index =
    if index = copattern.extra then fn
    else (
      Term.tick core;
      apply (Term.App (fn, Term.var (index - 1))) (index - 1))
  in
  apply (Term.Def copattern.parent) ctx.level

let goal e (p : Session.problem) ~argument =
  let core = e.Session.core and ctx = p.ctx in
  let recover copattern =
    let first = ctx.level - copattern.extra in
    let direct = Argument_goals.direct_slots p in
    let result = record_type e p ~argument ~direct ~first copattern.parent in
    match (result, Session.datatype_of e copattern.record) with
    | Some result, Some ({ constructors = [| constructor |]; _ } as info) -> (
        let parameters = (Term.constructor_info core constructor).parameters in
        let signature =
          Session.Ids.find_opt e.session.constructor_signatures constructor
        in
        match (Term.spine_view [] result, signature) with
        | (Term.Def head, arguments), Some signature
          when head = copattern.record && List.length arguments = parameters ->
            let self = applied_parent core ctx copattern in
            let field =
              owner_field e p copattern info ~self ~parameters
                (List.rev arguments) signature
            in
            Option.bind field (fun (given, domain) ->
                below_implicits e p ~argument ~direct ~first
                  ~extra:copattern.extra given domain)
        | _ -> None)
    | _ -> None
  in
  Option.bind (active_copattern e ctx) recover
