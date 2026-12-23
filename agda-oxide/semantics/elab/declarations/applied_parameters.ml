(* Which parameters a module's members still take, and which of them an
   application supplies. *)

(* Of two definitions, the one that takes fewer parameters. *)
let fewer first second =
  match (first, second) with
  | None, other | other, None -> other
  | Some (_, _, least), Some (_, _, count) ->
      if count < least then second else first

(* The definition of a module that takes the smallest number of parameters,
   the module's own, with its prefix and that number. A module
   that holds only modules, as one with a [Lax] and a [Strong] part, takes
   them through the definitions of those; one of a module without
   parameters of its own takes exactly the outer ones. *)
let rec parameters (contents : Session.entity Scope.t) =
  let direct =
    Scope.fold_names contents None
      (fun _ (entry : Session.entity Scope.entry) found ->
        match Session.alias_target entry.entity with
        | Session.Global { id; prefix; parameters = count; reexported = false }
          when count > 0 ->
            fewer found (Some (id, prefix, count))
        | _ -> found)
  in
  if Option.is_some direct then direct
  else
    Scope.fold_modules contents None (fun _ inner found ->
        fewer found (parameters inner))

(* A copied reexport can still project from the last module variable
   when the record is applied to every preceding parameter in order.
   An unrelated parameter would change its principal argument. *)
let scoped_receiver e (ctx : Context.t) record position =
  let rec parameters slot = function
    | [] -> slot = -1
    | Term.EApp argument :: rest when slot >= 0 -> (
        Term.tick e.Session.core;
        match Eval.force e.core (Eval.force_operand e.core argument) with
        | Term.VRigid (level, []) when level = slot ->
            parameters (slot - 1) rest
        | _ -> false)
    | _ -> false
  in
  (* Inside a record, the copy belongs to that enclosing record. *)
  Option.is_none e.field_record
  && position = ctx.level - 1
  &&
  match ctx.types with
  | type_ :: _ -> (
      match Eval.force e.core type_ with
      | Term.VDef (id, spine) when id = record ->
          parameters (position - 1) spine
      | _ -> false)
  | [] -> false

(* Re-exporting an open record alongside its fields clears the foreign
   parameters, so that the exporting module cannot consume them. When
   applying the record itself, its own members again take the receiver.
   Require a closed record with no parameters and a direct member whose
   first domain is that record. Leave aliases and unrelated imports alone. *)
let restore_receiver e (scope : Session.entity Scope.t) =
  let owns id =
    Term.tick e.Session.core;
    let member = Term.global e.core id in
    match member.type_ with
    | Term.Pi (_, Term.Def record, _) when record >= 0 -> (
        let owner = Term.global e.core record in
        match owner.definition with
        | Term.Datatype { record = true; parameters = 0; _ }
          when owner.name = scope.identity ->
            String.equal member.name
              (owner.name ^ "." ^ Term.short_name member.name)
        | _ -> false)
    | _ -> false
  in
  Scope.rebind scope
    ~names:(fun _ (entry : Session.entity Scope.entry) ->
      match entry.entity with
      | Session.Global { id; prefix = 0; parameters = 0; reexported = true }
        when owns id ->
          { entry with entity = Session.global_entity id 0 1 }
      | _ -> entry)
    ~modules:(fun _ inner -> inner)

(* A datatype's constructor module takes exactly its enclosing section.
   Aliasing the module may change its name but preserves that section's
   identity. Keep all of its parameters on a partial application so the
   next copy still knows which arguments have been fixed. *)
let constructor_section e (contents : Session.entity Scope.t) data ~prefix =
  let rec same_sections sections declared =
    match (sections, declared) with
    | [], [] -> true
    | section :: rest, (id, _) :: outer ->
        Term.tick e.Session.core;
        section = id && same_sections rest outer
    | _ -> false
  in
  match Session.Ids.find_opt e.session.datatype_sections data with
  | Some ((_, level) :: _ as declared) -> (
      match contents.telescope with
      | Some t
        when level = t.prefix + t.arity
             && level > prefix
             && Scope.Names.is_empty contents.modules
             && same_sections t.sections declared ->
          Some (level - prefix)
      | _ -> None)
  | _ -> None

let enclosing_parameters e (contents : Session.entity Scope.t) data ~prefix
    ~supplied =
  match constructor_section e contents data ~prefix with
  | Some _ as section -> section
  | None -> (
      let applied =
        Hashtbl.find_opt e.session.module_sections contents.identity
      in
      match
        (applied, Session.Ids.find_opt e.session.datatype_sections data)
      with
      | Some applied, Some declared ->
          let rec innermost = function
            | [] -> None
            | (section, level) :: outer ->
                if List.mem_assoc section applied then
                  let wanted = level - prefix in
                  if wanted > 0 && wanted <= supplied then Some wanted else None
                else innermost outer
          in
          innermost declared
      | _ -> None)

(* The parameters that an application of a module supplies: the arguments
   are checked as those of [head]. *)
type section = {
  head : Term.term;
  head_type : Term.value;
  prefix : int;  (** the enclosing variables that every member takes first *)
  count : int;  (** the module's own parameters *)
}

let application_section e ctx contents filtered =
  let signature (witness, prefix, count) =
    let head, head_type = Session.section_reference e ctx witness prefix in
    { head; head_type; prefix; count }
  in
  match parameters contents with
  | Some section -> (Some (signature section), filtered)
  | None -> (
      match parameters (restore_receiver e contents) with
      | None -> (None, filtered)
      | Some section -> (Some (signature section), restore_receiver e filtered))

(* Opening a parameterless module can pass its nested record module
   on unchanged. Only a record declared under the applied section
   shares that section's parameters. *)
let foreign_field (e : Session.state) (contents : Session.entity Scope.t)
    (owner : Session.entity Scope.t) member =
  match (contents.telescope, Session.Ids.find_opt e.session.fields member) with
  | Some { sections = section :: _; _ }, Some (record, _)
    when (Term.global e.core record).name = owner.identity -> (
      match Session.Ids.find_opt e.session.datatype_sections record with
      | Some declared -> not (List.mem_assoc section declared)
      | None -> false)
  | _ -> false

(* A public open keeps a foreign record's arguments out of the enclosing
   module's telescope. Restore them after the enclosing parameters,
   including any that a partial application still has to supply.
   Restrict this to fields in the declaring record module. Opening a
   single field into some other module does not parameterize that module. *)
let record_parameters e (scope : Session.entity Scope.t) member =
  match Session.Ids.find_opt e.Session.session.fields member with
  | Some (record, _) -> (
      let global = Term.global e.core record in
      match global.Term.definition with
      | Term.Datatype info when info.record && global.name = scope.identity ->
          Some (info.parameters + 1)
      | _ -> None)
  | None -> None

(* A public open may export a parameterized submodule declared elsewhere.
   Its members still take that submodule's arguments. A shared enclosing
   section with parameters must still be specialized. *)
let independent_section e (parent : Session.entity Scope.t)
    (child : Session.entity Scope.t) =
  match (parent.telescope, child.telescope) with
  | Some { sections = section :: _; arity; _ }, Some nested
    when arity > 0 && nested.arity > 0 && not (List.mem section nested.sections)
    -> (
      match
        Hashtbl.find_opt e.Session.session.module_sections parent.identity
      with
      | Some declared ->
          not
            (List.exists
               (fun (id, level) -> level > 0 && List.mem id nested.sections)
               declared)
      | None -> false)
  | _ -> false
