open Core
open Context
open Session
open Operators
open Metas
open Heads

(* Applying a module to arguments: [open R r] and [module N = M a]. A module
   with parameters is a family of definitions that each take the parameters
   first. Applying it makes a new definition for each of them: the old one
   applied to the arguments. Names the module merely passes on from
   elsewhere, constructors, and pattern synonyms stay what they are. *)

(* The definitions of a module that take its parameters, and the smallest
   number of parameters any of them still takes: the module's own. A module
   that holds only modules, as one with a [Lax] and a [Strong] part, takes
   them through the definitions of those; one of a module without
   parameters of its own takes exactly the outer ones. *)
let parameters (contents : entity Scope.t) =
  let rec search (contents : entity Scope.t) found =
    let found =
      Scope.fold_names contents found
        (fun _ (entry : entity Scope.entry) found ->
          match (alias_target entry.entity, found) with
          | Global { id; prefix; parameters = count; reexported = false }, None
            when count > 0 ->
              Some (id, prefix, count)
          | ( Global { id; prefix; parameters = count; reexported = false },
              Some (_, _, least) )
            when count > 0 && count < least ->
              Some (id, prefix, count)
          | _ -> found)
    in
    match found with
    | Some _ -> found
    | None ->
        Scope.fold_modules contents None (fun _ inner found ->
            match (search inner None, found) with
            | (Some (_, _, count) as candidate), Some (_, _, least)
              when count < least ->
                candidate
            | candidate, None -> candidate
            | _ -> found)
  in
  search contents None

(* The entity by which [contents] or one of its modules names [id]. *)
let rec member_of (contents : entity Scope.t) id =
  let found =
    Scope.fold_names contents None (fun _ (entry : entity Scope.entry) found ->
        match (found, alias_target entry.entity) with
        | None, (Global { id = other; _ } as entity) when other = id ->
            Some entity
        | _ -> found)
  in
  match found with
  | Some _ -> found
  | None ->
      Scope.fold_modules contents None (fun _ inner found ->
          match found with Some _ -> found | None -> member_of inner id)

(* The constructor of an abstract record that a module application would
   copy, if the copy cannot see it. Agda's [applySection] copies a record
   with its constructor, and an abstract constructor is reachable only in
   abstract mode, from the module that holds its datatype or below:
   [isAccessibleDef] treats a constructor as declared one module up from its
   own, so a named constructor is seen from around the record's module and
   [R.constructor] only from within it. Elsewhere the copy fails with
   [NotInScope]. *)
let hidden_record_constructor e (copied : entity Scope.t) =
  let parent name =
    String.sub name 0 (Option.value ~default:0 (String.rindex_opt name '.'))
  in
  let hidden record =
    match (datatype_of e record, Ids.find_opt e.session.seals record) with
    | ( Some { record = true; constructors = [| constructor |]; _ },
        Some { owner = Abstract_in { file; _ }; _ } ) ->
        let name = (Core.global e.core constructor).name in
        let module_ = parent (parent name) in
        if
          e.unfolding.abstract && String.equal file e.path
          && within ~module_ e.qualifier
        then None
        else Some name
    | _ -> None
  in
  let rec search (scope : entity Scope.t) =
    let found =
      Scope.fold_names scope None
        (fun name (entry : entity Scope.entry) found ->
          match found with
          | Some _ -> found
          (* [R.constructor] is how an expression names the constructor, not
             a member that the record's module passes on to a copy. *)
          | None when name = "constructor" -> None
          | None -> (
              match alias_target entry.entity with
              | Global { id; _ } -> hidden id
              | Constructors uses ->
                  List.find_map
                    (fun use ->
                      hidden (constructor_of e use.constructor).datatype)
                    uses
              | _ -> None))
    in
    match found with
    | Some _ -> found
    | None ->
        Scope.fold_modules scope None (fun _ inner found ->
            match found with Some _ -> found | None -> search inner)
  in
  search copied

(* Reject a module application that copies [copied] when it holds an
   abstract record whose constructor the copy cannot see. *)
let check_copy e token copied =
  match hidden_record_constructor e copied with
  | Some name ->
      fail e token
        (Printf.sprintf
           "Not in scope: %s, the constructor of an abstract record, which \
            this module application copies"
           name)
  | None -> ()

let alias e token ~namespace contents =
  check_copy e token contents;
  let rec erase = function
    | (Global _ | Constructors _) as entry -> erase_alias entry
    | Ambiguous entries -> Ambiguous (List.map erase entries)
    | Notation notation ->
        Notation { notation with target = erase notation.target }
    | entry -> entry
  in
  let before_global = Core.global_count e.core in
  let rec copy qualifier contents =
    let depth = Core.depth e.core in
    Core.enter e.core;
    let result =
      Scope.rebind contents
        ~names:(fun _ (entry : entity Scope.entry) ->
          Core.tick e.core;
          let entity =
            if e.compile_time = 0 then entry.entity else erase entry.entity
          in
          let erased =
            match entity with Erased_alias _ -> true | _ -> false
          in
          let quoted =
            List.map
              (fun previous ->
                Core.tick e.core;
                let target = Core.name_target previous in
                let name = Core.short_name (Core.global e.core target).name in
                Core.charge e.core
                  (String.length qualifier + String.length name + 1);
                let stamp = e.session.next_copied_name in
                e.session.next_copied_name <- stamp + 1;
                let erased =
                  erased
                  ||
                  match previous with
                  | Copied_name previous -> previous.erased
                  | Defined_name _ | Refixed_name _ -> false
                in
                Copied_name
                  {
                    target;
                    stamp;
                    before_global;
                    spelling = qualifier ^ "." ^ name;
                    erased;
                    refixed =
                      (match previous with
                      | Defined_name _ -> None
                      | Refixed_name (_, f) -> Some f
                      | Copied_name previous -> previous.refixed);
                  })
              (entry_names entry)
          in
          { entry with entity; quoted })
        ~modules:(fun name inner ->
          let name = Scope.module_name inner ~default:name in
          Core.charge e.core (String.length qualifier + String.length name + 1);
          copy (qualifier ^ "." ^ name) inner)
    in
    Core.restore_depth e.core depth;
    result
  in
  copy (qualified e namespace) contents

let register_copy e ~member ~copy ~prefix ~consumed ~(last_variable @ local) =
  record_copy e.session copy member;
  (match record_origin e member with
  | Some record -> Ids.replace e.session.applied_records copy record
  | None -> ());
  Option.iter
    (fun generalizing -> capture_reference generalizing copy)
    e.generalizing;
  if Ids.mem e.session.irrelevant member then
    Ids.replace e.session.irrelevant copy ();
  if e.compile_time > 0 || Ids.mem e.session.erased member then
    Ids.replace e.session.erased copy ();
  if Ids.mem e.session.field_names member then
    Ids.replace e.session.field_names copy ();
  if
    (not (Options.projection_like e.options))
    || Ids.mem e.session.not_projection_like member
  then Ids.replace e.session.not_projection_like copy ();
  if not (Ids.mem e.session.irrelevant copy || Ids.mem e.session.seals copy)
  then
    (* [copyDef] keeps a projection until its principal argument is
       consumed, including when that argument is the very last variable
       we abstract again. Otherwise consider the copy's new telescope. *)
    (Core.global e.core copy).projection_status <-
      (match Core.projection_position e.core member with
      | Some position
        when consumed <= position
             || (consumed = position + 1 && prefix > 0 && last_variable ()) ->
          Core.Projection_at (prefix + position - consumed)
      | _ when Ids.mem e.session.not_projection_like copy -> Core.No_projection
      | _ -> Core.Projection_candidate)

(* A named application puts the copy in its new namespace. Renaming changes
   the spelling in scope, while quotation shows the copied member's original
   basename and its original nested module names. *)
let copy_name e namespace depth spelling member =
  match namespace with
  | None -> spelling
  | Some namespace ->
      let original = (Core.global e.core member).name in
      let rec start stop depth =
        match String.rindex_from_opt original stop '.' with
        | None -> 0
        | Some dot when depth = 0 -> dot + 1
        | Some dot -> start (dot - 1) (depth - 1)
      in
      let length = String.length original in
      let first = start (length - 1) depth in
      Core.charge e.core (String.length namespace + length - first + 1);
      namespace ^ "." ^ String.sub original first (length - first)

let copy_scope ?(section = Fun.id) entity contents =
  let rec scope depth (contents : entity Scope.t) =
    Scope.rebind contents
      ~names:(fun name (entry : entity Scope.entry) ->
        let target = entity depth name entry.entity in
        if target == entry.entity then entry
        else { entry with entity = target; quoted = [] })
      ~modules:(fun _ inner -> scope (depth + 1) inner)
    |> section
  in
  scope 0 contents

let section_parameters (ctx : ctx) (telescope : Scope.telescope) =
  let prefix = min telescope.prefix ctx.level in
  (prefix, telescope.prefix + telescope.arity - prefix)

let section_type e ctx prefix (telescope : Scope.telescope) =
  let type_ = ref (Core.eval e.core [] telescope.closed_type) in
  for slot = 0 to prefix - 1 do
    type_ := instantiate_pi e !type_ (slot_value ctx slot)
  done;
  !type_

(* Only submodules declared within the copied section share its arguments.
   The new section identity distinguishes a copy from its source when it
   is applied again. *)
let copy_sections e ctx (contents : entity Scope.t) ~prefix values =
  let source =
    match contents.telescope with
    | Some telescope -> Some telescope.sections
    | None when Scope.Names.is_empty contents.modules -> None
    | None ->
        (* Record modules get their parameters from projections. Their
           nested declarations still carry the enclosing section path,
           including the record receiver we have just supplied. *)
        Option.map (List.map fst)
          (Hashtbl.find_opt e.session.module_sections contents.identity)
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
            Core.tick e.core;
            if path = source then Some []
            else Option.map (fun rest -> here :: rest) (relative rest)
      in
      fun (scope : entity Scope.t) ->
        match scope.telescope with
        | None -> scope
        | Some telescope -> (
            match relative telescope.sections with
            | None -> scope
            | Some local ->
                let remaining =
                  List.fold_left (instantiate_pi e)
                    (section_type e ctx prefix telescope)
                    values
                in
                let telescope =
                  {
                    Scope.closed_type = close ctx (quote e ctx remaining);
                    prefix = ctx.level;
                    arity = telescope.prefix + telescope.arity - prefix - count;
                    sections = local @ sections;
                  }
                in
                Scope.with_telescope scope (Some telescope)))

(* [R {{...}}], as upstream's [RecordModuleInstance]: each definition of
   [R] is copied with the last of the module's parameters, the record value
   for a record module, taken as an instance argument. The other parameters
   keep their binders. *)
let instance_application e namespace (ctx : ctx) token
    (contents : entity Scope.t) (filtered : entity Scope.t) =
  (* A submodule may bind more parameters than its parent. Use the
     parent's declared telescope even if all members are nested. *)
  let section =
    match contents.telescope with
    | Some telescope -> Some (section_parameters ctx telescope)
    | None ->
        Option.map
          (fun (_, prefix, count) -> (prefix, count))
          (parameters contents)
  in
  match section with
  | None ->
      unsupported e token
        "applying a module that has no definition taking its parameters"
  | Some (_, 0) -> fail e token "the module is not parameterized"
  | Some (prefix, count) ->
      let rec entity depth name = function
        | Global { id = member; prefix = member_prefix; parameters = wanted; _ }
          when wanted > 0 ->
            if member_prefix <> prefix || wanted < count then
              unsupported e token
                "applying a module whose definitions take different parameters";
            let term, type_ = global_reference e ctx member member_prefix in
            let rec instance level index type_ =
              match Core.force e.core type_ with
              | VPi (binder, domain, closure) ->
                  let binder = Core.quote_binder e.core level binder closure in
                  let binder =
                    if index = count - 1 then
                      { binder with visibility = Instance }
                    else binder
                  in
                  let rest =
                    if index = count - 1 then
                      Core.quote e.core (level + 1)
                        (Core.instantiate e.core closure (VRigid (level, [])))
                    else
                      instance (level + 1) (index + 1)
                        (Core.instantiate e.core closure (VRigid (level, [])))
                  in
                  Pi (binder, Core.quote e.core level domain, rest)
              | _ -> raise (Internal "module parameter telescope")
            in
            let name = copy_name e namespace depth name member in
            let copy = add_function e ctx name (instance ctx.level 0 type_) in
            let rec bound count tree =
              if count = 0 then tree else bound (count - 1) (Bind tree)
            in
            install e copy (bound ctx.level (Body term));
            let consumed = min member_prefix ctx.level in
            register_copy e ~member ~copy ~prefix:ctx.level ~consumed
              ~last_variable:(fun () -> ctx.level = consumed);
            Instances.register_copy e token ~prefix:ctx.level ~member ~copy;
            (* The record value is an instance argument: the copy projects. *)
            (match projection_site e member with
            | Some (origin, position) ->
                Ids.replace e.session.field_origins copy
                  (origin, ctx.level + position - min member_prefix ctx.level)
            | None -> ());
            Global
              {
                id = copy;
                prefix = ctx.level;
                parameters = 0;
                reexported = false;
              }
        | Erased_alias member -> erase_alias (entity depth name member)
        | Notation notation ->
            Notation
              {
                notation with
                target = entity depth notation.target_name notation.target;
              }
        | other -> other
      in
      copy_scope entity filtered

(* A closed argument can be shared under every remaining binder without
   shifting. Substitute its checked syntax into the member signature
   instead of quoting the normal form of a whole record at every use. *)
let closed_member_type core arguments count type_ =
  let rec subst depth term =
    Core.tick core;
    Core.enter core;
    let result =
      match term with
      | Var index when index >= depth ->
          (* Module parameters are supplied in telescope order. *)
          arguments.(count - 1 - (index - depth))
      | Var _ | Def _ | Con _ | Meta _ | Lit _
      | Sort
          ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
          | Level_universe | Size_universe ) ->
          term
      | Lam (binder, body) ->
          (* A lambda may inherit the original Pi's tactic and transport
             levels. Neither belongs to the reclosed lambda's scope. *)
          Lam (context_binder binder, subst (depth + 1) body)
      | Pi (binder, domain, body) ->
          Pi
            ( map_binder_terms (subst depth) binder,
              subst depth domain,
              subst (depth + 1) body )
      | App (fn, argument) -> App (subst depth fn, subst depth argument)
      | Proj (record, field, projection) ->
          Proj (subst depth record, field, projection)
      | Sort (Universe level) -> Sort (Universe (subst depth level))
      | Sort (Proposition level) -> Sort (Proposition (subst depth level))
      | Sort (Strict level) -> Sort (Strict (subst depth level))
    in
    Core.restore_depth core (Core.depth core - 1);
    result
  in
  let rec drop n term =
    if n = 0 then Some (subst 0 term)
    else
      match term with
      | Pi (_, _, body) ->
          Core.tick core;
          drop (n - 1) body
      (* The remaining telescope is visible only after reduction. *)
      | _ -> None
  in
  drop count type_

(* [filtered] is what of [contents] the application is to give names to; the
   arguments are read against all of [contents]. *)
let (apply @ portable) ~(apply_arguments @ local portable) ?namespace
    ?(new_section = false) e (ctx : ctx) token (contents : entity Scope.t)
    (filtered : entity Scope.t) (arguments : Parse.expr list) =
  if arguments <> [] then check_copy e token filtered;
  if arguments = [] && ((not new_section) || contents.telescope = None) then
    filtered
  else if
    match arguments with
    | [ { form = Parse.Double_braces { form = Parse.Ellipsis; _ }; _ } ] -> true
    | _ -> false
  then instance_application e namespace ctx token contents filtered
  else
    let section =
      match contents.telescope with
      | Some telescope ->
          let prefix, count = section_parameters ctx telescope in
          Some
            (Def Core.erased, section_type e ctx prefix telescope, prefix, count)
      | None ->
          Option.map
            (fun (witness, prefix, count) ->
              let head, head_type = section_reference e ctx witness prefix in
              (head, head_type, prefix, count))
            (parameters contents)
    in
    match section with
    | None ->
        unsupported e token
          "applying a module that has no definition taking its parameters"
    | Some (head, head_type, prefix, count) ->
        let check_arity supplied =
          if supplied > count then
            fail e token
              (Printf.sprintf
                 "the module takes %d argument%s, hidden ones included, but is \
                  given %d"
                 count
                 (if count = 1 then "" else "s")
                 supplied)
        in
        check_arity (List.length arguments);
        (* Arguments are elaborated once and then shared by all copies. *)
        let mark = Core.meta_count e.core in
        let applied, _ =
          apply_arguments e ctx token head head_type
            (List.map
               (fun (argument : Parse.expr) ->
                 argument_of e (Mixfix.Leaf argument))
               arguments)
        in
        (* A local body's use of the opened members can fix these arguments.
           The enclosing declaration checks any remaining obligations. *)
        finish_declaration ~defer:e.defer_local_types e mark;
        let rec given term rest =
          if term == head then rest
          else
            match term with
            | App (fn, argument) -> given fn (argument :: rest)
            | _ -> raise (Internal "module application")
        in
        let given = given applied [] in
        let supplied = List.length given in
        check_arity supplied;
        let values = List.map (eval e ctx) given in
        let closed_arguments =
          let record = function
            | VCon (id, _ :: _) -> (
                match datatype_of e (constructor_of e id).datatype with
                | Some data -> data.record
                | None -> false)
            | _ -> false
          in
          if
            ctx.level = 0 && (not e.defer_local_types)
            && List.exists record values
          then Some (Array.of_list given)
          else None
        in
        let datatype_copies = Hashtbl.create 4 in

        let rec bound count tree =
          if count = 0 then tree else bound (count - 1) (Bind tree)
        in
        let rec entity depth name = function
          | Global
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
                unsupported e token
                  "applying a module whose definitions take different \
                   parameters";
              let count = min wanted supplied in
              let term, type_ = global_reference e ctx member member_prefix in
              let term =
                List.fold_left
                  (fun term argument -> App (term, argument))
                  term
                  (if count = supplied then given else take count given)
              in
              let type_ =
                List.fold_left (instantiate_pi e) type_
                  (if count = supplied then values else take count values)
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
                  | Some (Var index) -> Some (ctx.level - 1 - index)
                  | _ -> None
              in
              let site = projection_site e member in
              (* A copy that still projects takes the context hidden, as
                 upstream's [addConstant] closes a projection: all of it
                 before the record value, and all but the last slot when
                 that slot is the record value. Any other copy takes the
                 context as it is bound. *)
              let type_ =
                match
                  Option.bind closed_arguments (fun arguments ->
                      closed_member_type e.core arguments count
                        (Core.global e.core member).type_)
                with
                | Some type_ -> type_
                | None -> quote e ctx type_
              in
              let as_bound = close ctx type_ in
              let closed =
                match site with
                | Some (_, position) when position >= consumed ->
                    close_projection_copy ~keep_last:false ctx type_
                | Some (_, position)
                  when variable position = Some (ctx.level - 1) ->
                    close_projection_copy ~keep_last:true ctx type_
                | _ -> as_bound
              in
              let name = copy_name e namespace depth name member in
              let copy = add_closed_function e name closed in
              if closed != as_bound then
                Ids.replace e.session.section_types copy as_bound;
              install e copy (bound ctx.level (Body term));
              (* The copy can refer back to an open definition through its
                 module arguments. Keep it in the same termination group,
                 including inside a local block that hides the pending list. *)
              if e.pending <> [] || e.nesting > 0 then
                e.group <- (copy, token) :: e.group;
              register_copy e ~member ~copy ~prefix:ctx.level ~consumed
                ~last_variable:(fun () ->
                  if count = 0 then ctx.level = consumed
                  else List.nth_opt given (count - 1) = Some (Var 0));
              Instances.register_copy e token ~prefix:ctx.level ~member ~copy;
              (match (site, Ids.find_opt e.session.field_scoped member) with
              | Some (origin, position), _ when position >= consumed ->
                  Ids.replace e.session.field_origins copy
                    (origin, ctx.level + position - consumed)
              | Some (origin, position), _
                when Option.is_some (variable position) ->
                  Ids.replace e.session.field_origins copy
                    (origin, Option.get (variable position));
                  Ids.replace e.session.bound_copies copy ()
              | None, Some (record, position) when position >= consumed ->
                  Ids.replace e.session.field_scoped copy
                    (record, ctx.level + position - consumed)
              | _ -> (
                  match e.field_record with
                  | Some site when Ids.mem e.session.field_names member ->
                      Ids.replace e.session.field_scoped copy site
                  | _ -> ()));
              Global
                {
                  id = copy;
                  prefix = ctx.level;
                  parameters = wanted - count;
                  reexported;
                }
          | Constructors uses ->
              Constructors
                (List.map
                   (fun use ->
                     match use.fixed with
                     | Some fixed when takes_arguments fixed ->
                         let copy = entity depth name fixed in
                         if e.root && copy != fixed then
                           e.session.definitions <- e.session.definitions - 1;
                         { use with fixed = Some copy }
                     | Some _ -> use
                     | None -> (
                         match datatype_copy depth use.constructor with
                         | Some fixed -> { use with fixed = Some fixed }
                         | None -> use))
                   uses)
          | Erased_alias member -> erase_alias (entity depth name member)
          | Notation notation ->
              Notation
                {
                  notation with
                  target = entity depth notation.target_name notation.target;
                }
          | other -> other
        (* A constructor of a datatype that takes the module's parameters is
           copied with them, as Agda's [copyDef] makes a constructor copy:
           its datatype, copied here, carries the arguments it fixes. *)
        (* Whether the application supplies arguments that [fixed] takes,
           as for the copies of the module's own definitions. *)
        and takes_arguments = function
          | Global
              { prefix = member_prefix; parameters = wanted; reexported; _ } ->
              member_prefix = prefix && wanted >= supplied && not reexported
          | _ -> false
        and datatype_copy depth constructor =
          let data = (constructor_of e constructor).datatype in
          match Hashtbl.find_opt datatype_copies data with
          | Some copy -> copy
          | None ->
              let copy =
                match member_of contents data with
                | Some member when takes_arguments member ->
                    let copy =
                      entity depth
                        (Core.short_name (Core.global e.core data).name)
                        member
                    in
                    (* A copy made only for the constructors is no
                       definition of the module. *)
                    if e.root && Option.is_none (member_of filtered data) then
                      e.session.definitions <- e.session.definitions - 1;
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
          let declared = Ids.find_opt e.session.datatype_sections data in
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
                    Global
                      {
                        id = data;
                        prefix;
                        parameters = wanted;
                        reexported = wanted < supplied;
                      }
                  in
                  let copy =
                    entity depth
                      (Core.short_name (Core.global e.core data).name)
                      member
                  in
                  if e.root then
                    e.session.definitions <- e.session.definitions - 1;
                  Some copy
              | _ -> None)
          | _ -> None
        (* One copy of a datatype serves its name and its constructors. *)
        and shared depth name = function
          | Global { id = member; _ } as original
            when Option.is_some (datatype_of e member) -> (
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
        copy_scope ~section shared filtered
