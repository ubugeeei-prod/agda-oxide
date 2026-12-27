(* Module application specializes definitions. Forwarded names,
   constructors and pattern synonyms keep their original identities. *)

include Applied_parameters
include Applied_copies
include Applied_aliases
module MemberSignatures = Member_signatures

(* Apply [head] to hidden arguments that the application leaves out, while
   its telescope takes them without further checks. *)
let rec supply_hidden (e : Session.state) ctx head head_type = function
  | [] -> Some (head, head_type)
  | argument :: rest -> (
      Term.tick e.core;
      match Eval.force e.core head_type with
      | Term.VPi
          ( {
              visibility = Term.Implicit;
              irrelevant = false;
              erased = false;
              tactic = None;
              _;
            },
            _,
            codomain ) ->
          supply_hidden e ctx
            (Term.App (head, argument))
            (Eval.instantiate e.core codomain (Session.eval e ctx argument))
            rest
      | _ -> None)

(* The arguments between [head] and the whole application [term]. *)
let arguments_after head term =
  let rec unwind arguments term =
    if term == head then arguments
    else
      match term with
      | Term.App (fn, argument) -> unwind (argument :: arguments) fn
      | _ -> raise (Term.Internal "module application")
  in
  unwind [] term

let is_record_value (e : Session.state) value =
  match Eval.observed e.core value with
  | Term.VCon (id, _ :: _) -> (
      let data = (Session.constructor_of e id).Term.datatype in
      match Session.datatype_of e data with
      | Some info -> info.Term.record
      | None -> false)
  | _ -> false

let rec is_record_receiver (e : Session.state) = function
  | [] -> false
  | [ receiver ] -> is_record_value e receiver
  | _ :: rest ->
      Term.tick e.core;
      is_record_receiver e rest

(* Whether the copies keep the arguments as syntax instead of reifying a
   record's entire value. For a fully applied record module, the last
   argument is the receiver. Keep a checked local builder like a closed
   receiver. *)
let keeps_written_arguments (e : Session.state) (ctx : Session.ctx)
    (contents : Session.entity Scope.t) section ~compact values =
  if e.defer_local_types then false
  else if ctx.level = 0 || compact then List.exists (is_record_value e) values
  else
    section.prefix = 0
    && List.compare_length_with values section.count = 0
    && Option.is_none contents.telescope
    && e.core.operand_capture = None
    && (not (Eval.rewriting_active e.core))
    && is_record_receiver e values
    && List.for_all Fun.id ctx.bound

let check_arity (e : Session.state) token section supplied =
  let count = section.count in
  if supplied > count then
    Session.fail e token
      (Printf.sprintf
         "the module takes %d argument%s, hidden ones included, but is given %d"
         count
         (if count = 1 then "" else "s")
         supplied)

let elaborate_application ~(apply_arguments @ local portable) ~namespace
    (e : Session.state) (ctx : Session.ctx) token ~contents ~filtered section
    arguments : Applied_members.application =
  let { head; head_type; prefix; count } = section in
  let arguments = Section_operands.read e ctx arguments in
  check_arity e token section (List.length arguments);
  let mark = Term.meta_count e.core in
  let compact =
    if prefix > 0 then None
    else
      Option.bind
        (Opened_records.parameters e ctx contents head count arguments)
        (supply_hidden e ctx head head_type)
  in
  let fn, fn_type = Option.value compact ~default:(head, head_type) in
  let compact = Option.is_some compact in
  let applied, _ =
    apply_arguments e ctx token fn fn_type
      (List.map (Operators.argument_of e) arguments)
  in
  (* A local body's use of the opened members can fix these arguments.
     The enclosing declaration checks any remaining obligations. *)
  Metas.finish_declaration ~defer:e.defer_local_types e mark;
  let given = arguments_after head applied in
  let supplied = List.length given in
  check_arity e token section supplied;
  let values = List.map (Session.eval e ctx) given in
  let named = Applied_arguments.retained_arguments e ctx prefix count given in
  let written =
    if Option.is_some named then named
    else if keeps_written_arguments e ctx contents section ~compact values then
      Some (Array.of_list given)
    else None
  in
  {
    e;
    ctx;
    token;
    namespace;
    contents;
    filtered;
    section;
    given;
    values;
    supplied;
    compact;
    named;
    written;
    projected =
      lazy (Applied_arguments.projection_arguments e ctx prefix values);
    elaborated =
      lazy (Applied_arguments.elaborated_arguments e ctx prefix given);
    quote_member =
      Applied_arguments.member_quotation e ctx ~complete:(supplied = count);
    datatype_copies = Hashtbl.create 4;
  }

(* The section whose parameters the arguments supply, and the names to copy
   with them. *)
let applied_section (e : Session.state) ctx (contents : Session.entity Scope.t)
    filtered =
  match contents.telescope with
  | None -> application_section e ctx contents filtered
  | Some telescope ->
      let prefix, count = Applied_sections.section_parameters ctx telescope in
      let head = Term.Def Term.erased in
      let head_type = Applied_sections.section_type e ctx prefix telescope in
      (Some { head; head_type; prefix; count }, filtered)

(* [{{...}}] *)
let takes_instance = function
  | [ { Parse.form = Double_braces { form = Ellipsis; _ }; _ } ] -> true
  | _ -> false

(* [filtered] is what of [contents] the application is to give names to; the
   arguments are read against all of [contents]. *)
let (apply @ portable) ~(apply_arguments @ local portable) ?namespace
    ?(new_section = false) e (ctx : Session.ctx) token
    (contents : Session.entity Scope.t) (filtered : Session.entity Scope.t)
    (arguments : Parse.expr list) =
  let applied = arguments <> [] in
  if applied then check_copy e token filtered;
  if not (applied || copy_alias e ctx namespace ~new_section contents) then
    filtered
  else if takes_instance arguments then
    Applied_instances.apply e namespace ctx token contents filtered
  else
    match applied_section e ctx contents filtered with
    | None, _ ->
        Session.unsupported e token
          "applying a module that has no definition taking its parameters"
    | Some section, filtered ->
        Applied_members.copy_scope
          (elaborate_application ~apply_arguments ~namespace e ctx token
             ~contents ~filtered section arguments)

(* The library exposes only this module. *)
let named_steps, named_type = Applied_arguments.(named_steps, named_type)
let readback_steps, read_type = Applied_arguments.(readback_steps, read_type)
