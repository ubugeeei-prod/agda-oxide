(* Module application specializes definitions. Forwarded names,
   constructors and pattern synonyms keep their original identities. *)

include Applied_copies

let register_copy e ~member ~copy ~prefix ~consumed ~(last_variable @ local) =
  Session.record_copy e.Session.session copy member;
  (match Session.record_origin e member with
  | Some record -> Session.Ids.replace e.session.applied_records copy record
  | None -> ());
  Option.iter
    (fun generalizing -> Session.capture_reference generalizing copy)
    e.generalizing;
  if Session.Ids.mem e.session.macros member then
    Session.Ids.replace e.session.macros copy ();
  if Session.Ids.mem e.session.irrelevant member then
    Session.Ids.replace e.session.irrelevant copy ();
  if e.compile_time > 0 || Session.Ids.mem e.session.erased member then
    Session.Ids.replace e.session.erased copy ();
  if Session.Ids.mem e.session.field_names member then
    Session.Ids.replace e.session.field_names copy ();
  if
    (not (Options.projection_like e.options))
    || Session.Ids.mem e.session.not_projection_like member
  then Session.Ids.replace e.session.not_projection_like copy ();
  if
    not
      (Session.Ids.mem e.session.irrelevant copy
      || Session.Ids.mem e.session.seals copy)
  then
    (* [copyDef] keeps a projection until its principal argument is
       consumed, including when that argument is the very last variable
       we abstract again. Otherwise consider the copy's new telescope. *)
    (Term.global e.core copy).Term.projection_status <-
      (match Unify.projection_position e.core member with
      | Some position
        when consumed <= position
             || (consumed = position + 1 && prefix > 0 && last_variable ()) ->
          Term.Projection_at (prefix + position - consumed)
      | _ when Session.Ids.mem e.session.not_projection_like copy ->
          Term.No_projection
      | _ -> Term.Projection_candidate)

(* A named application puts the copy in its new namespace. Renaming changes
   the spelling in scope, while quotation shows the copied member's original
   basename and its original nested module names. *)
let copy_name e namespace depth spelling member =
  match namespace with
  | None -> spelling
  | Some namespace ->
      let original = (Term.global e.Session.core member).Term.name in
      let rec start stop depth =
        match String.rindex_from_opt original stop '.' with
        | None -> 0
        | Some dot when depth = 0 -> dot + 1
        | Some dot -> start (dot - 1) (depth - 1)
      in
      let length = String.length original in
      let first = start (length - 1) depth in
      Term.charge e.core (String.length namespace + length - first + 1);
      namespace ^ "." ^ String.sub original first (length - first)

let copy_in_scope ~section entity contents =
  let rec scope depth (contents : Session.entity Scope.t) =
    Scope.rebind contents
      ~names:(fun name (entry : Session.entity Scope.entry) ->
        let target = entity contents depth name entry.entity in
        if target == entry.entity then entry
        else { entry with entity = target; quoted = [] })
      ~modules:(fun _ inner -> scope (depth + 1) inner)
    |> section
  in
  scope 0 contents

let copy_scope ?(section = Fun.id) entity contents =
  copy_in_scope ~section (fun _ -> entity) contents

let section_parameters (ctx : Session.ctx) (telescope : Scope.telescope) =
  let prefix = min telescope.prefix ctx.Context.level in
  (prefix, telescope.prefix + telescope.arity - prefix)

let section_type e ctx prefix (telescope : Scope.telescope) =
  let type_ = ref (Eval.eval e.Session.core [] telescope.closed_type) in
  for slot = 0 to prefix - 1 do
    type_ :=
      Session.instantiate_pi e !type_
        (Context.slot_value e.Session.core ctx slot)
  done;
  !type_

(* Only submodules declared within the copied section share its arguments.
   The new section identity distinguishes a copy from its source when it
   is applied again. *)
let copy_sections e ctx (contents : Session.entity Scope.t) ~prefix values =
  let source =
    match contents.telescope with
    | Some telescope -> Some telescope.sections
    | None when Scope.Names.is_empty contents.modules -> None
    | None ->
        (* Record modules get their parameters from projections. Their
           nested declarations still carry the enclosing section path,
           including the record receiver we have just supplied. *)
        Option.map (List.map fst)
          (Hashtbl.find_opt e.Session.session.module_sections contents.identity)
  in
  match source with
  | None -> Fun.id
  | Some source -> (
      e.session.section_count <- e.session.section_count + 1;
      let sections = e.session.section_count :: List.map fst e.sections in
      let count = List.length values in
      let rec relative = function
        | [] -> None
        | here :: rest as path ->
            Term.tick e.core;
            if path = source then Some []
            else Option.map (fun rest -> here :: rest) (relative rest)
      in
      fun (scope : Session.entity Scope.t) ->
        match scope.telescope with
        | None -> scope
        | Some telescope -> (
            match relative telescope.sections with
            | None -> scope
            | Some local ->
                let remaining =
                  List.fold_left (Session.instantiate_pi e)
                    (section_type e ctx prefix telescope)
                    values
                in
                let telescope =
                  {
                    Scope.closed_type =
                      Context.close ctx (Session.quote e ctx remaining);
                    prefix = ctx.Context.level;
                    arity = telescope.prefix + telescope.arity - prefix - count;
                    sections = local @ sections;
                  }
                in
                Scope.with_telescope scope (Some telescope)))

(* [R {{...}}], as upstream's [RecordModuleInstance]: each definition of
   [R] is copied with the last of the module's parameters, the record value
   for a record module, taken as an instance argument. The other parameters
   keep their binders. *)
let instance_application e namespace (ctx : Session.ctx) token
    (contents : Session.entity Scope.t) (filtered : Session.entity Scope.t) =
  (* A submodule may bind more parameters than its parent. Use the
     parent's declared telescope even if all members are nested. *)
  let section =
    match contents.telescope with
    | Some telescope -> Some (section_parameters ctx telescope)
    | None ->
        Option.map
          (fun (_, prefix, count) -> (prefix, count))
          (Applied_copies.parameters contents)
  in
  match section with
  | None ->
      Session.unsupported e token
        "applying a module that has no definition taking its parameters"
  | Some (_, 0) -> Session.fail e token "the module is not parameterized"
  | Some (prefix, count) ->
      let rec entity depth name = function
        | Session.Global
            { id = member; prefix = member_prefix; parameters = wanted; _ }
          when wanted > 0 ->
            if member_prefix <> prefix || wanted < count then
              Session.unsupported e token
                "applying a module whose definitions take different parameters";
            let term, type_ =
              Heads.global_reference e ctx member member_prefix
            in
            let rec instance level index type_ =
              match Eval.force e.Session.core type_ with
              | Term.VPi (binder, domain, closure) ->
                  let binder = Eval.quote_binder e.core level binder closure in
                  let binder =
                    if index = count - 1 then
                      { binder with Term.visibility = Term.Instance }
                    else binder
                  in
                  let rest =
                    if index = count - 1 then
                      Eval.quote e.core (level + 1)
                        (Eval.instantiate e.core closure
                           (Term.VRigid (level, [])))
                    else
                      instance (level + 1) (index + 1)
                        (Eval.instantiate e.core closure
                           (Term.VRigid (level, [])))
                  in
                  Term.Pi (binder, Eval.quote e.core level domain, rest)
              | _ -> raise (Term.Internal "module parameter telescope")
            in
            let name = copy_name e namespace depth name member in
            let consumed = min member_prefix ctx.level in
            let site = Session.projection_site e member in
            let type_ = instance ctx.level 0 type_ in
            let as_bound = Context.close ctx type_ in
            let closed =
              match site with
              | Some (_, position) when consumed <= position ->
                  Context.close_projection_copy ~keep_last:false ctx type_
              | _ -> as_bound
            in
            let copy = Session.add_closed_function e name closed in
            if closed != as_bound then
              Session.Ids.replace e.session.section_types copy as_bound;
            let rec bound count tree =
              if count = 0 then tree else bound (count - 1) (Term.Bind tree)
            in
            Session.install e copy (bound ctx.level (Term.Body term));
            register_copy e ~member ~copy ~prefix:ctx.level ~consumed
              ~last_variable:(fun () -> ctx.level = consumed);
            Instances.register_copy e token ~prefix:ctx.level ~member ~copy;
            (* The record value is an instance argument: the copy projects. *)
            (match site with
            | Some (origin, position) ->
                Session.Ids.replace e.session.field_origins copy
                  (origin, ctx.level + position - consumed)
            | None -> ());
            Session.global_entity copy ctx.level 0
        | Session.Constructors uses ->
            instance_constructors e prefix count (entity depth name) uses
        | Session.Erased_alias member ->
            Session.erase_alias (entity depth name member)
        | Session.Notation notation ->
            Session.Notation
              {
                notation with
                Session.target =
                  entity depth notation.Session.target_name notation.target;
              }
        | other -> other
      in
      copy_scope entity filtered

include Applied_arguments

(* [filtered] is what of [contents] the application is to give names to; the
   arguments are read against all of [contents]. *)
let (apply @ portable) ~(apply_arguments @ local portable) ?namespace
    ?(new_section = false) e (ctx : Session.ctx) token
    (contents : Session.entity Scope.t) (filtered : Session.entity Scope.t)
    (arguments : Parse.expr list) =
  let module Copies = Applied_copies in
  let module Arguments = Applied_arguments in
  if arguments <> [] then Copies.check_copy e token filtered;
  if arguments = [] && ((not new_section) || contents.telescope = None) then
    filtered
  else if
    match arguments with
    | [ { form = Parse.Double_braces { form = Parse.Ellipsis; _ }; _ } ] -> true
    | _ -> false
  then instance_application e namespace ctx token contents filtered
  else
    let section, filtered =
      match contents.telescope with
      | Some telescope ->
          let prefix, count = section_parameters ctx telescope in
          ( Some
              ( Term.Def Term.erased,
                section_type e ctx prefix telescope,
                prefix,
                count ),
            filtered )
      | None -> Copies.application_section e ctx contents filtered
    in
    match section with
    | None ->
        Session.unsupported e token
          "applying a module that has no definition taking its parameters"
    | Some (head, head_type, prefix, count) ->
        let check_arity supplied =
          if supplied > count then
            Session.fail e token
              (Printf.sprintf
                 "the module takes %d argument%s, hidden ones included, but is \
                  given %d"
                 count
                 (if count = 1 then "" else "s")
                 supplied)
        in
        let arguments = Arguments.module_arguments e ctx arguments in
        check_arity (List.length arguments);
        (* Arguments are elaborated once and then shared by all copies. *)
        let mark = Term.meta_count e.Session.core in
        let rec supply fn type_ = function
          | [] -> Some (fn, type_)
          | arg :: rest -> (
              Term.tick e.core;
              match Eval.force e.core type_ with
              | Term.VPi
                  ( {
                      Term.visibility = Term.Implicit;
                      irrelevant = false;
                      erased = false;
                      tactic = None;
                      _;
                    },
                    _,
                    body ) ->
                  supply
                    (Term.App (fn, arg))
                    (Eval.instantiate e.core body (Session.eval e ctx arg))
                    rest
              | _ -> None)
        in
        let compact =
          if prefix = 0 then
            Option.bind
              (Arguments.record_parameters e ctx contents head count arguments)
              (supply head head_type)
          else None
        in
        let fn, type_ = Option.value compact ~default:(head, head_type) in
        let applied, _ =
          apply_arguments e ctx token fn type_
            (List.map (Operators.argument_of e) arguments)
        in
        (* A local body's use of the opened members can fix these arguments.
           The enclosing declaration checks any remaining obligations. *)
        Metas.finish_declaration ~defer:e.defer_local_types e mark;
        let rec given term rest =
          if term == head then rest
          else
            match term with
            | Term.App (fn, argument) -> given fn (argument :: rest)
            | _ -> raise (Term.Internal "module application")
        in
        let given = given applied [] in
        let supplied = List.length given in
        check_arity supplied;
        let values = List.map (Session.eval e ctx) given in
        let written_arguments =
          let record = function
            | Term.VCon (id, _ :: _) -> (
                match
                  Session.datatype_of e
                    (Session.constructor_of e id).Term.datatype
                with
                | Some data -> data.Term.record
                | None -> false)
            | _ -> false
          in
          (* For a fully applied record module, the last argument is the
             receiver. Keep a checked local builder as syntax, just like
             a closed receiver, instead of reifying its entire value. *)
          let rec record_receiver = function
            | [] -> false
            | [ receiver ] -> record (Eval.observed e.core receiver)
            | _ :: rest ->
                Term.tick e.core;
                record_receiver rest
          in
          let local_receiver () =
            prefix = 0 && supplied = count
            && Option.is_none contents.telescope
            && e.core.operand_capture = None
            && (not (Eval.rewriting_active e.core))
            && record_receiver values
            && List.for_all Fun.id ctx.bound
          in
          if
            (not e.defer_local_types)
            &&
            if ctx.Context.level = 0 || Option.is_some compact then
              List.exists (fun v -> record (Eval.observed e.core v)) values
            else local_receiver ()
          then Some (Array.of_list given)
          else None
        in
        let projected =
          lazy (Arguments.projection_arguments e ctx prefix values)
        in
        let remaining = count - supplied in
        let datatype_copies = Hashtbl.create 4 in

        let rec bound count tree =
          if count = 0 then tree else bound (count - 1) (Term.Bind tree)
        in
        let rec entity depth name = function
          | Session.Global
              {
                id = member;
                prefix = member_prefix;
                parameters = wanted;
                reexported;
              }
            when wanted > 0 ->
              if
                member_prefix <> prefix
                || ((not reexported) && wanted < supplied)
              then
                Session.unsupported e token
                  "applying a module whose definitions take different \
                   parameters";
              let count = min wanted supplied in
              let term, type_ =
                Heads.global_reference e ctx member member_prefix
              in
              let term =
                List.fold_left
                  (fun term argument -> Term.App (term, argument))
                  term
                  (if count = supplied then given else Context.take count given)
              in
              let type_ =
                List.fold_left (Session.instantiate_pi e) type_
                  (if count = supplied then values
                   else Context.take count values)
              in
              (* Without its record value the copy still projects. Its own
                 arguments come first, then those the member still takes.
                 A copy of a projection given a variable for the value stays
                 a projection, as in Agda's [copyDef], at that variable's
                 slot; it no longer takes the value. With the value, made
                 among the fields of a record, it takes the value of that
                 record in Agda. *)
              let prefix_used = min member_prefix ctx.level in
              let consumed = prefix_used + count in
              let variable position =
                if not (Options.projection_like e.options) then None
                else if position < prefix_used then Some position
                else
                  match List.nth_opt given (position - prefix_used) with
                  | Some (Term.Var index) -> Some (ctx.level - 1 - index)
                  | _ -> None
              in
              let site = Session.projection_site e member in
              (* A copy that still projects takes the context hidden, as
                 upstream's [addConstant] closes a projection: all of it
                 before the record value, and all but the last slot when
                 that slot is the record value. Any other copy takes the
                 context as it is bound. *)
              (* A later opening may use lossy inference even if the
                 exporting module does not. Keep calls such as [holds P]
                 in a hidden argument's scope when specializing at variables.
                 Otherwise retain in-scope calls during lossy readback. *)
              let hidden_member =
                match (site, contents.telescope, type_) with
                | ( None,
                    Some _,
                    Term.VPi ({ visibility = Term.Implicit; _ }, _, _) ) ->
                    true
                | _ -> false
              in
              let substitutions =
                match (written_arguments, site) with
                | None, Some _ -> Lazy.force projected
                | None, None when hidden_member -> Lazy.force projected
                (* Retaining the whole local builder in ordinary members
                   duplicates work. Reserve it for projections with a
                   constructed index, where quoting expands that index. *)
                | Some _, _ when ctx.level > 0 && Option.is_none compact -> (
                    match (site, Eval.observed e.core type_) with
                    | Some _, Term.VDef (_, spine)
                      when List.exists
                             (function
                               | Term.EApp
                                   { Term.operand_raw = Term.VCon (_, _ :: _) }
                                 ->
                                   true
                               | _ -> false)
                             (Eval.observed_spine e.core spine) ->
                        written_arguments
                    | _ -> None)
                | _ -> written_arguments
              in
              let type_ =
                match
                  Option.bind substitutions (fun arguments ->
                      Arguments.specialized_member_type e.core
                        ~shift:(ctx.level > 0) arguments count
                        (Term.global e.core member).Term.type_)
                with
                | Some type_ -> type_
                | None when hidden_member ->
                    Eval.quote_signature e.core ctx.level type_
                | None -> Session.quote e ctx type_
              in
              let as_bound = Context.close ctx type_ in
              let closed =
                match site with
                | Some (_, position) when position >= consumed ->
                    Context.close_projection_copy ~keep_last:false ctx type_
                | Some (_, position)
                  when variable position = Some (ctx.level - 1) ->
                    Context.close_projection_copy ~keep_last:true ctx type_
                | _ -> as_bound
              in
              let name = copy_name e namespace depth name member in
              let copy = add_applied_copy e namespace site name closed in
              (match (contents.telescope, site) with
              | Some parent, Some (_, position)
                when remaining > 0 && (not reexported)
                     && position >= consumed + remaining ->
                  let section =
                    Arguments.inherit_visibility e token ~skip:consumed
                      ~remaining parent type_
                  in
                  if section != type_ || closed != as_bound then
                    Session.Ids.replace e.session.section_types copy
                      (Context.close ctx section)
              | _ ->
                  if closed != as_bound then
                    Session.Ids.replace e.session.section_types copy as_bound);
              Session.install e copy (bound ctx.level (Term.Body term));
              (* The copy can refer back to an open definition through its
                 module arguments. Keep it in the same termination group,
                 including inside a local block that hides the pending list. *)
              if e.pending <> [] || e.nesting > 0 then
                e.group <- (copy, token) :: e.group;
              register_copy e ~member ~copy ~prefix:ctx.level ~consumed
                ~last_variable:(fun () ->
                  if count = 0 then ctx.level = consumed
                  else List.nth_opt given (count - 1) = Some (Term.Var 0));
              Instances.register_copy e token ~prefix:ctx.level ~member ~copy;
              (match
                 (site, Session.Ids.find_opt e.session.field_scoped member)
               with
              | Some (origin, position), _ when position >= consumed ->
                  Session.Ids.replace e.session.field_origins copy
                    (origin, ctx.level + position - consumed)
              | Some (origin, position), _
                when Option.is_some (variable position) ->
                  Session.Ids.replace e.session.field_origins copy
                    (origin, Option.get (variable position));
                  Session.Ids.replace e.session.bound_copies copy ctx.level
              | None, Some (record, position) when position >= consumed ->
                  Session.Ids.replace e.session.field_scoped copy
                    (record, ctx.level + position - consumed)
              | None, Some (record, position)
                when depth = 0 && namespace = None
                     && consumed = position + 1
                     && variable position = Some (ctx.level - 1)
                     && scoped_receiver e ctx record position ->
                  Session.Ids.replace e.session.field_scoped copy
                    (record, ctx.level - 1)
              | _ -> (
                  match e.field_record with
                  | Some site when Session.Ids.mem e.session.field_names member
                    ->
                      Session.Ids.replace e.session.field_scoped copy site
                  | _ -> ()));
              Session.Global
                {
                  id = copy;
                  prefix = ctx.level;
                  parameters = wanted - count;
                  reexported;
                }
          | Session.Constructors uses ->
              Session.Constructors
                (List.map
                   (fun use ->
                     match use.Session.fixed with
                     | Some fixed when takes_arguments fixed ->
                         let copy = entity depth name fixed in
                         if e.root && copy != fixed then
                           e.session.definitions <- e.session.definitions - 1;
                         { use with Session.fixed = Some copy }
                     | Some _ -> use
                     | None -> (
                         match datatype_copy depth use.constructor with
                         | Some fixed -> { use with Session.fixed = Some fixed }
                         | None -> use))
                   uses)
          | Session.Erased_alias member ->
              Session.erase_alias (entity depth name member)
          | Session.Notation notation ->
              Session.Notation
                {
                  notation with
                  Session.target =
                    entity depth notation.Session.target_name notation.target;
                }
          | other -> other
        (* A constructor of a datatype that takes the module's parameters is
           copied with them, as Agda's [copyDef] makes a constructor copy:
           its datatype, copied here, carries the arguments it fixes. *)
        (* Whether the application supplies arguments that [fixed] takes,
           as for the copies of the module's own definitions. *)
        and takes_arguments = function
          | Session.Global
              { prefix = member_prefix; parameters = wanted; reexported; _ } ->
              member_prefix = prefix && wanted >= supplied && not reexported
          | _ -> false
        and datatype_copy depth constructor =
          let data = (Session.constructor_of e constructor).Term.datatype in
          match Hashtbl.find_opt datatype_copies data with
          | Some copy -> copy
          | None ->
              let copy =
                match Copies.member_of contents data with
                | Some member when takes_arguments member ->
                    let copy =
                      entity depth
                        (Term.short_name (Term.global e.core data).Term.name)
                        member
                    in
                    (* A copy made only for the constructors is no
                       definition of the module. *)
                    if e.root && Option.is_none (Copies.member_of filtered data)
                    then e.session.definitions <- e.session.definitions - 1;
                    Some copy
                | _ -> enclosing_copy depth data
              in
              Hashtbl.replace datatype_copies data copy;
              copy
        (* A constructor that the module passes on from a datatype declared
           around it, as [open T public] in a submodule does. As Agda's
           [applySection] copies it with the arguments of [argsToUse]: those
           for the parameters of the innermost module that is open both
           where the datatype was declared and where the applied module
           ends. *)
        and enclosing_copy depth data =
          let applied =
            Hashtbl.find_opt e.session.module_sections contents.Scope.identity
          in
          let declared =
            Session.Ids.find_opt e.session.datatype_sections data
          in
          match (applied, declared) with
          | Some applied, Some declared -> (
              let rec innermost = function
                | [] -> 0
                | (section, level) :: outer ->
                    if List.mem_assoc section applied then level
                    else innermost outer
              in
              match innermost declared - prefix with
              | wanted when wanted > 0 && wanted <= supplied ->
                  let member =
                    Session.Global
                      {
                        id = data;
                        prefix;
                        parameters = wanted;
                        reexported = wanted < supplied;
                      }
                  in
                  let copy =
                    entity depth
                      (Term.short_name (Term.global e.core data).Term.name)
                      member
                  in
                  if e.root then
                    e.session.definitions <- e.session.definitions - 1;
                  Some copy
              | _ -> None)
          | _ -> None
        (* One copy of a datatype serves its name and its constructors. *)
        and shared owner depth name = function
          | Session.Global { id; prefix; parameters; reexported = true } as
            original
            when depth > 0 && parameters = count -> (
              match Copies.record_parameters e owner id with
              | Some arity when arity > prefix + count ->
                  entity depth name
                    (Session.global_entity id prefix (arity - prefix))
              | _ -> entity depth name original)
          | Session.Global { id = member; _ } as original
            when Option.is_some (Session.datatype_of e member) -> (
              match Hashtbl.find_opt datatype_copies member with
              | Some (Some copy) -> copy
              | _ ->
                  let copy = entity depth name original in
                  if copy != original then
                    Hashtbl.replace datatype_copies member (Some copy);
                  copy)
          | other -> entity depth name other
        in
        let section = copy_sections e ctx contents ~prefix values in
        copy_in_scope ~section shared filtered
