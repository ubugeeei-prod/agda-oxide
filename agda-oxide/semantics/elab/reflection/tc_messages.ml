(* The text that a metaprogram shows: Agda's [typeError], [formatErrorParts]
   and [debugPrint]. *)

module Values = Reflection_values

let part_text (r : Tc_run.t) ctx part =
  match Values.view r part with
  | Term.VCon (_, [ value ]) -> (
      let value = Values.operand r value in
      match Values.view r value with
      | Term.VLit (Term.Text (bytes, start)) -> Term.text_contents bytes start
      | Term.VLit (Term.Name (Term.Defined_name id | Term.Refixed_name (id, _)))
        ->
          Term.short_name (Term.global r.e.core id).name
      | Term.VLit (Term.Name (Term.Copied_name { spelling; _ })) ->
          Term.short_name spelling
      | _ when !(r.withheld) ->
          Session.unsupported r.e r.token
            "an error that shows a term once a reflection is withheld"
      | value -> Session.show r.e ctx value)
  | _ -> Values.non_canonical r "error part"

(* Agda's error message for [typeError]: the parts side by side. *)
let error (r : Tc_run.t) ctx parts =
  let part value =
    if Values.discarded_term r value then "" else part_text r ctx value
  in
  String.concat "" (List.map part (Values.items r parts))

(* The one term that the error parts consist of. *)
let single_term (r : Tc_run.t) parts =
  let view operand = Values.view r (Values.operand r operand) in
  match Values.view r parts with
  | Term.VCon (cons, [ part; rest ]) when cons = r.kit.cons -> (
      match (view rest, view part) with
      | Term.VCon (nil, []), Term.VCon (id, [ term ])
        when nil = r.kit.nil
             && Some id = Session.builtin r.e "AGDAERRORPARTTERM" ->
          Some (view term)
      | _ -> None)
  | _ -> None

(* The result of formatErrorParts is program input. For an unapplied
   head, return its short spelling only if it resolves to the same name. *)
let formatted (r : Tc_run.t) ctx parts =
  let e = r.e and kit = r.kit in
  let empty arguments =
    match Values.view r (Values.operand r arguments) with
    | Term.VCon (id, []) -> id = kit.nil
    | _ -> false
  in
  match single_term r parts with
  | Some (Term.VCon (tag, [ name; arguments ]))
    when (tag = kit.con || tag = kit.def) && empty arguments ->
      let id = Values.name r (Values.operand r name) in
      let spelling = Term.short_name (Term.global e.core id).name in
      let resolves =
        match Scope.find e.scope spelling with
        | Some { entity = Session.Global global; _ } ->
            tag = kit.def && global.id = id
        | Some { entity = Session.Constructors [ candidate ]; _ } ->
            tag = kit.con && candidate.constructor = id
        | _ -> false
      in
      if (not resolves) || Context.lookup ctx spelling >= 0 then
        Session.unsupported e r.token ("formatErrorParts name " ^ spelling);
      Term.VLit (Term.text spelling)
  | _ -> Session.unsupported e r.token "formatErrorParts outside a visible head"

(* The bytes of debug output that one check retains, the bytes and parts of
   one message, and the charge for storing a message. *)
let trace_budget = 65536
let message_bytes = 4096
let message_parts = 1024
let message_overhead = 256

let bounded_text (r : Tc_run.t) ctx parts =
  let buffer = Buffer.create 80 in
  let rec append remaining parts =
    Term.tick r.e.core;
    match Values.view r parts with
    | Term.VCon (nil, []) when nil = r.kit.nil -> Buffer.contents buffer
    | Term.VCon (cons, [ part; rest ]) when cons = r.kit.cons ->
        let part = Values.operand r part in
        let rest = Values.operand r rest in
        let text = part_text r ctx part in
        if
          remaining = 0
          || String.length text > message_bytes - Buffer.length buffer
        then "[debug message truncated]"
        else (
          Buffer.add_string buffer text;
          append (remaining - 1) rest)
    | value -> Values.non_canonical r ~value "list"
  in
  append message_parts parts

(* Debug output is observational. Keep it separate from warnings and
   retain only the root's messages, so imported cache hits and misses
   behave alike. Disabled traces need not evaluate any message parts. *)
let debug_print (r : Tc_run.t) ctx key level parts =
  let e = r.e in
  let log, used = e.session.debug_trace in
  if e.root && used < trace_budget then
    let level = Values.natural r level in
    let key =
      if Options.has_verbosity e.options then Values.text_of r key else ""
    in
    if Options.verbose e.options key level then
      let text = bounded_text r ctx parts in
      let cost = String.length text + message_overhead in
      e.session.debug_trace <-
        (if cost > trace_budget - used then
           ("[debug output truncated]" :: log, trace_budget)
         else (text :: log, used + cost))
