(* The application of a record field to more arguments, with the arguments as
   they were written. *)

(* The body that the copy [id] of a module's member applies to its arguments,
   if the member itself is at its head. *)
let member_body (r : Tc_run.t) id member arguments =
  let body = Quotation.let_body r.e r.token id arguments in
  match Term.spine_view [] body with
  | Term.Def target, _ when target = member -> Some body
  | _ -> None

(* Reduction unfolds module copies, including any fixed arguments added
   by a public opening. Leave the member itself and its operands intact. *)
let member_source (r : Tc_run.t) term =
  let e = r.e in
  let changed = ref false in
  let expand head arguments =
    match head with
    | Term.Def id when id >= 0 ->
        let member = Session.copied_from e.session id in
        if
          member < 0 || member >= id || (Term.global e.core id).sealed
          || Session.Ids.mem e.session.field_names id
        then None
        else
          let body = member_body r id member arguments in
          if Option.is_some body then changed := true;
          body
    | _ -> None
  in
  let depth = Term.depth e.core in
  let result =
    Fun.protect
      ~finally:(fun () -> Term.restore_depth e.core depth)
      (fun () ->
        Quotation.map_variables ~expand e.core
          (fun bound index -> Term.var (bound + index))
          term)
  in
  if !changed then result else term

let operand (r : Tc_run.t) (ctx : Session.ctx) argument domain =
  let term = member_source r argument in
  let source =
    if term == argument then Some argument
    else
      Option.map
        (Quotation.eta_contract r.e)
        (Quotation.macro_source r.e r.token ctx.level ctx.env term)
  in
  Option.bind source (fun term ->
      Quotation.reflect_tc_term ~operand:true r.e ctx r.kit term domain)

(* When reduction exposes a field but loses syntax inside the record,
   use its checked type to read just the arguments after the field. *)
let trailing_arguments (r : Tc_run.t) (ctx : Session.ctx) slot receiver position
    id arguments =
  let e = r.e and core = r.e.core in
  let rec read shown type_ = function
    | [] ->
        Option.map (Session.quote e ctx)
          (Withheld_arguments.projected_receiver r ctx slot receiver id
             (List.rev shown))
    | argument :: rest -> (
        Term.tick core;
        match Eval.force core type_ with
        | Term.VPi (binder, domain, next)
          when not (binder.irrelevant || binder.erased) ->
            Option.bind
              (operand r ctx argument (lazy domain))
              (fun term ->
                read
                  (Quotation.arg r.kit binder term :: shown)
                  (Eval.instantiate core next (Session.eval e ctx argument))
                  rest)
        | _ -> None)
  in
  let prefix = List.rev (Term.EProj (position, id) :: receiver) in
  Option.bind
    (Session.spine_type e
       (Context.slot_type ctx slot)
       (Term.VRigid (slot, []))
       prefix)
    (fun type_ -> read [] type_ arguments)

(* The position of the field [id] in a spine that applies it to [count]
   arguments, and the spine of its receiver. *)
let rec projected_receiver core id count = function
  | Term.EApp _ :: rest when count > 0 ->
      Term.tick core;
      projected_receiver core id (count - 1) rest
  | Term.EProj (position, found) :: receiver when count = 0 && found = id ->
      Some (position, receiver)
  | _ -> None

(* The receiver of a written field of [record], and the arguments after it. *)
let written_receiver core record arguments =
  Context.drop (Term.datatype_info core record).parameters arguments

(* Whether [written] projects the variable [slot] by the fields of [spine], as
   written. *)
let rec matches (e : Session.state) (ctx : Session.ctx) slot written spine =
  let core = e.core in
  Term.tick core;
  match Term.spine_view [] written with
  | Term.Var index, arguments ->
      index = ctx.level - 1 - slot
      && List.compare_lengths arguments spine = 0
      && List.for_all (function Term.EApp _ -> true | _ -> false) spine
  | Term.Def id, arguments -> (
      match Session.Ids.find_opt e.session.fields id with
      | Some (record, _) -> (
          match written_receiver core record arguments with
          | receiver :: rest -> (
              match projected_receiver core id (List.length rest) spine with
              | Some (_, prefix) -> matches e ctx slot receiver prefix
              | None -> false)
          | [] -> false)
      | None -> false)
  | _ -> false

(* The field [id] of [record], applied in [source] to arguments after its
   receiver. *)
let record_field ~reduce (r : Tc_run.t) (ctx : Session.ctx) source record id
    arguments value sort =
  let e = r.e and core = r.e.core in
  let reflect term =
    Quotation.reflect_tc_term ~operand:true e ctx r.kit term sort
  in
  let apply fn argument =
    Term.tick core;
    Term.App (fn, argument)
  in
  let is_projection = function Term.EProj _ -> true | _ -> false in
  match (written_receiver core record arguments, Eval.force core value) with
  | written :: (_ :: _ as rest), Term.VRigid (slot, spine)
    when slot >= 0 && slot < ctx.level
         && Quotation.variable_slot core ctx.level ctx.env (ctx.level - 1 - slot)
    -> (
      match projected_receiver core id (List.length rest) spine with
      | Some (_, receiver) when matches e ctx slot written receiver ->
          reflect source
      | Some (position, receiver) when reduce ->
          if List.for_all is_projection receiver then
            (* A projection chain has no intervening argument syntax
               to lose. Its receiver can be a reducible alias. *)
            let receiver =
              Eval.quote core ctx.level (Term.VRigid (slot, receiver))
            in
            reflect
              (List.fold_left apply (Term.Proj (receiver, position, id)) rest)
          else trailing_arguments r ctx slot receiver position id rest
      | _ -> None)
  | _ -> None

(* A field on a rigid variable cannot reduce by record beta. Keep its
   trailing arguments as written, even when one is itself a redex. *)
let reflect ~reduce (r : Tc_run.t) (ctx : Session.ctx) source value sort =
  let e = r.e in
  let session = e.session in
  let rec visit source =
    match Term.spine_view [] source with
    | Term.Def id, arguments
      when id >= 0 && Tc_run.unrestricted r && Tc_run.at_origin r ctx
           && Tc_run.plain_numbering r
           && not (r.speculating || Eval.rewriting_active e.core) -> (
        let member = Session.copied_from session id in
        match Session.Ids.find_opt session.fields id with
        | Some (record, _) ->
            record_field ~reduce r ctx source record id arguments value sort
        | None
          when Session.Ids.mem session.field_names id
               && member >= 0
               && not (Term.global e.core id).sealed ->
            if reduce then opened id member arguments
            else kept source id arguments
        | None -> None)
    | _ -> None
  and opened id member arguments =
    match member_body r id member arguments with
    | Some body when member < id -> visit body
    | _ -> None
  and kept source id arguments =
    match Quotation.member_arguments e ctx r.kit id arguments with
    | Some (_ :: _) -> Quotation.reflect_tc_term e ctx r.kit source sort
    | _ -> None
  in
  Quotation.when_supported (fun () -> visit source)
