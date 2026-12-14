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
let parameters (contents : Session.entity Scope.t) =
  let rec search (contents : Session.entity Scope.t) found =
    let found =
      Scope.fold_names contents found
        (fun _ (entry : Session.entity Scope.entry) found ->
          match (Session.alias_target entry.entity, found) with
          | ( Session.Global
                { id; prefix; parameters = count; reexported = false },
              None )
            when count > 0 ->
              Some (id, prefix, count)
          | ( Session.Global
                { id; prefix; parameters = count; reexported = false },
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
let rec member_of (contents : Session.entity Scope.t) id =
  let found =
    Scope.fold_names contents None
      (fun _ (entry : Session.entity Scope.entry) found ->
        match (found, Session.alias_target entry.entity) with
        | None, (Session.Global { id = other; _ } as entity) when other = id ->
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
let hidden_record_constructor e (copied : Session.entity Scope.t) =
  let parent name =
    String.sub name 0 (Option.value ~default:0 (String.rindex_opt name '.'))
  in
  let hidden record =
    match
      ( Session.datatype_of e record,
        Session.Ids.find_opt e.Session.session.seals record )
    with
    | ( Some { Core.record = true; Core.constructors = [| constructor |]; _ },
        Some { Session.owner = Session.Abstract_in { file; _ }; _ } ) ->
        let name = (Core.global e.core constructor).Core.name in
        let module_ = parent (parent name) in
        if
          e.unfolding.abstract && String.equal file e.path
          && Session.within ~module_ e.qualifier
        then None
        else Some name
    | _ -> None
  in
  let rec search (scope : Session.entity Scope.t) =
    let found =
      Scope.fold_names scope None
        (fun name (entry : Session.entity Scope.entry) found ->
          match found with
          | Some _ -> found
          (* [R.constructor] is how an expression names the constructor, not
             a member that the record's module passes on to a copy. *)
          | None when name = "constructor" -> None
          | None -> (
              match Session.alias_target entry.entity with
              | Session.Global { id; _ } -> hidden id
              | Session.Constructors uses ->
                  List.find_map
                    (fun use ->
                      hidden
                        (Session.constructor_of e use.Session.constructor)
                          .Core.datatype)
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
      Session.fail e token
        (Printf.sprintf
           "Not in scope: %s, the constructor of an abstract record, which \
            this module application copies"
           name)
  | None -> ()

let alias e token ~namespace contents =
  check_copy e token contents;
  let rec erase = function
    | (Session.Global _ | Session.Constructors _) as entry ->
        Session.erase_alias entry
    | Session.Ambiguous entries -> Session.Ambiguous (List.map erase entries)
    | Session.Notation notation ->
        Session.Notation
          { notation with Session.target = erase notation.Session.target }
    | entry -> entry
  in
  let before_global = Core.global_count e.Session.core in
  let rec copy qualifier contents =
    let depth = Core.depth e.core in
    Core.enter e.core;
    let result =
      Scope.rebind contents
        ~names:(fun _ (entry : Session.entity Scope.entry) ->
          Core.tick e.core;
          let entity =
            if e.compile_time = 0 then entry.entity else erase entry.entity
          in
          let erased =
            match entity with Session.Erased_alias _ -> true | _ -> false
          in
          let quoted =
            List.map
              (fun previous ->
                Core.tick e.core;
                let target = Core.name_target previous in
                let name =
                  Core.short_name (Core.global e.core target).Core.name
                in
                Core.charge e.core
                  (String.length qualifier + String.length name + 1);
                let stamp = e.session.next_copied_name in
                e.session.next_copied_name <- stamp + 1;
                let erased =
                  erased
                  ||
                  match previous with
                  | Core.Copied_name previous -> previous.erased
                  | Core.Defined_name _ | Core.Refixed_name _ -> false
                in
                Core.Copied_name
                  {
                    target;
                    stamp;
                    before_global;
                    spelling = qualifier ^ "." ^ name;
                    erased;
                    refixed =
                      (match previous with
                      | Core.Defined_name _ -> None
                      | Core.Refixed_name (_, f) -> Some f
                      | Core.Copied_name previous -> previous.refixed);
                  })
              (Session.entry_names entry)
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
  copy (Session.qualified e namespace) contents

let register_copy e ~member ~copy ~prefix ~consumed ~(last_variable @ local) =
  Session.record_copy e.Session.session copy member;
  (match Session.record_origin e member with
  | Some record -> Session.Ids.replace e.session.applied_records copy record
  | None -> ());
  Option.iter
    (fun generalizing -> Session.capture_reference generalizing copy)
    e.generalizing;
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
    (Core.global e.core copy).Core.projection_status <-
      (match Core.projection_position e.core member with
      | Some position
        when consumed <= position
             || (consumed = position + 1 && prefix > 0 && last_variable ()) ->
          Core.Projection_at (prefix + position - consumed)
      | _ when Session.Ids.mem e.session.not_projection_like copy ->
          Core.No_projection
      | _ -> Core.Projection_candidate)

(* A named application puts the copy in its new namespace. Renaming changes
   the spelling in scope, while quotation shows the copied member's original
   basename and its original nested module names. *)
let copy_name e namespace depth spelling member =
  match namespace with
  | None -> spelling
  | Some namespace ->
      let original = (Core.global e.Session.core member).Core.name in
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
  let rec scope depth (contents : Session.entity Scope.t) =
    Scope.rebind contents
      ~names:(fun name (entry : Session.entity Scope.entry) ->
        let target = entity depth name entry.entity in
        if target == entry.entity then entry
        else { entry with entity = target; quoted = [] })
      ~modules:(fun _ inner -> scope (depth + 1) inner)
    |> section
  in
  scope 0 contents

let section_parameters (ctx : Session.ctx) (telescope : Scope.telescope) =
  let prefix = min telescope.prefix ctx.Context.level in
  (prefix, telescope.prefix + telescope.arity - prefix)

let section_type e ctx prefix (telescope : Scope.telescope) =
  let type_ = ref (Core.eval e.Session.core [] telescope.closed_type) in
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
            Core.tick e.core;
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
          (parameters contents)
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
              match Core.force e.Session.core type_ with
              | Core.VPi (binder, domain, closure) ->
                  let binder = Core.quote_binder e.core level binder closure in
                  let binder =
                    if index = count - 1 then
                      { binder with Core.visibility = Core.Instance }
                    else binder
                  in
                  let rest =
                    if index = count - 1 then
                      Core.quote e.core (level + 1)
                        (Core.instantiate e.core closure
                           (Core.VRigid (level, [])))
                    else
                      instance (level + 1) (index + 1)
                        (Core.instantiate e.core closure
                           (Core.VRigid (level, [])))
                  in
                  Core.Pi (binder, Core.quote e.core level domain, rest)
              | _ -> raise (Core.Internal "module parameter telescope")
            in
            let name = copy_name e namespace depth name member in
            let copy =
              Session.add_function e ctx name
                (instance ctx.Context.level 0 type_)
            in
            let rec bound count tree =
              if count = 0 then tree else bound (count - 1) (Core.Bind tree)
            in
            Session.install e copy (bound ctx.level (Core.Body term));
            let consumed = min member_prefix ctx.level in
            register_copy e ~member ~copy ~prefix:ctx.level ~consumed
              ~last_variable:(fun () -> ctx.level = consumed);
            Instances.register_copy e token ~prefix:ctx.level ~member ~copy;
            (* The record value is an instance argument: the copy projects. *)
            (match Session.projection_site e member with
            | Some (origin, position) ->
                Session.Ids.replace e.session.field_origins copy
                  (origin, ctx.level + position - min member_prefix ctx.level)
            | None -> ());
            Session.Global
              {
                id = copy;
                prefix = ctx.level;
                parameters = 0;
                reexported = false;
              }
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

(* Use the checked argument syntax instead of quoting the normal form of
   a whole record for every member. Closed arguments can be shared, but
   free variables in local arguments must cross the remaining binders. *)
let specialized_member_type core ~shift arguments count type_ =
  let rec subst depth term =
    Core.tick core;
    Core.enter core;
    let result =
      match term with
      | Core.Var index when index >= depth ->
          (* Module parameters are supplied in telescope order. *)
          let argument = arguments.(count - 1 - (index - depth)) in
          if shift && depth > 0 then
            Quotation.map_variables ~lambda_annotations:true core
              (fun n i -> Core.Var (n + i + depth))
              argument
          else argument
      | Core.Var _ | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
      | Core.Sort
          ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
          | Core.Interval_universe | Core.Level_universe | Core.Size_universe )
        ->
          term
      | Core.Lam (binder, body) ->
          (* A lambda may inherit the original Pi's tactic and transport
             levels. Neither belongs to the reclosed lambda's scope. *)
          Core.Lam (Context.context_binder binder, subst (depth + 1) body)
      | Core.Pi (binder, domain, body) ->
          Core.Pi
            ( Core.map_binder_terms (subst depth) binder,
              subst depth domain,
              subst (depth + 1) body )
      | Core.App (fn, argument) ->
          Core.App (subst depth fn, subst depth argument)
      | Core.Proj (record, field, projection) ->
          Core.Proj (subst depth record, field, projection)
      | Core.Sort (Core.Universe level) ->
          Core.Sort (Core.Universe (subst depth level))
      | Core.Sort (Core.Proposition level) ->
          Core.Sort (Core.Proposition (subst depth level))
      | Core.Sort (Core.Strict level) ->
          Core.Sort (Core.Strict (subst depth level))
    in
    Core.restore_depth core (Core.depth core - 1);
    result
  in
  let rec drop n term =
    if n = 0 then Some (subst 0 term)
    else
      match term with
      | Core.Pi (_, _, body) ->
          Core.tick core;
          drop (n - 1) body
      (* The remaining telescope is visible only after reduction. *)
      | _ -> None
  in
  drop count type_

(* A projection applied to variables or their fields needs only substitution.
   Quoting its result can unfold large, shared record indices. Use the
   actual slots after hidden argument inference, never the unsolved syntax.
   A nonzero prefix would require substituting the enclosing section too.
   Inside a where block, type checking can be deferred. Use only the
   original clause telescope and still require every argument to force
   to a variable. A record body can also pass fields of that record.
   Deferred metas continue through normal readback. *)
let projection_arguments e ctx prefix values =
  let field_path = function
    | Core.EProj _ ->
        Core.tick e.Session.core;
        true
    | Core.EApp _ -> false
  in
  let rec collect acc = function
    | [] -> Some (Array.of_list (List.rev acc))
    | value :: rest -> (
        Core.tick e.Session.core;
        match Core.force e.core value with
        | Core.VRigid (level, []) when level >= 0 && level < ctx.Context.level
          ->
            collect (Core.Var (ctx.level - 1 - level) :: acc) rest
        | Core.VRigid (level, spine) as forced
          when level = ctx.level - 1
               && Option.is_some e.field_record
               && List.for_all field_path spine ->
            collect (Session.quote e ctx forced :: acc) rest
        | _ -> None)
  in
  if
    prefix = 0 && ctx.level > 0
    && ((not e.defer_local_types)
       || (e.where_prefix = ctx.level && not e.shadowing))
    && e.core.operand_capture = None
    && (not (Core.rewriting_active e.core))
    && List.for_all Fun.id ctx.bound
  then collect [] values
  else None

(* A closed operator, such as [ n ], occupies one argument even when
   other arguments follow. An inert head keeps the module name out of
   operator resolution. Reject a reading that takes it as an operand. *)
let module_arguments e ctx (atoms : Parse.expr list) =
  match atoms with
  | [] -> []
  | [ atom ] -> [ Mixfix.Leaf atom ]
  | first :: _ -> (
      List.iter (fun _ -> Core.tick e.Session.core) atoms;
      let head =
        { Parse.first = first.first; last = first.first; form = Underscore }
      in
      let tails = Operators.qualified_tails e atoms in
      let atoms = head :: atoms in
      (* A standalone name may also be an infix part. Only complete
         readings that keep the head are alternatives here. *)
      let select chosen = function
        | Mixfix.Apply (Mixfix.Leaf found, arguments) when found == head -> (
            match chosen with
            | None -> Some arguments
            | Some _ -> Session.fail e first.first "ambiguous module arguments")
        | _ -> chosen
      in
      try
        let tokens =
          List.map (Operators.classify ~tails ~sections:true e ctx) atoms
          |> Array.of_list
        in
        let chosen =
          match Mixfix.resolve tokens with
          | Ok tree -> select None tree
          | Error _ -> None
        in
        match
          List.fold_left select chosen
            (Operators.readings ~tails ~sections:true e ctx atoms)
        with
        | Some arguments -> arguments
        | None -> Session.fail e first.first "could not parse module arguments"
      with Mixfix.Resource_exhausted ->
        raise (Core.Resource_exhausted Core.Steps))

(* Projection calls hide the module parameters. When a partially applied
   module copies a record module, the remaining parent parameters keep
   their original visibility for [open]. The record's own parameters
   remain hidden. Read only the binders, keeping the instantiated types
   and the receiver of the copied projection. *)
let inherit_visibility e token ~skip ~remaining telescope member =
  let rec copy skip remaining parent member =
    if remaining = 0 then member
    else (
      Core.tick e.Session.core;
      match (parent, member) with
      | Core.Pi (_, _, rest), _ when skip > 0 ->
          copy (skip - 1) remaining rest member
      | Core.Pi (binder, _, rest), Core.Pi (field, domain, body) ->
          let depth = Core.depth e.core in
          Core.enter e.core;
          let inner = copy 0 (remaining - 1) rest body in
          Core.restore_depth e.core depth;
          if field.visibility = binder.visibility && body == inner then member
          else
            Core.Pi
              ({ field with visibility = binder.visibility }, domain, inner)
      | _ ->
          Session.unsupported e token
            "a projection with a reduced parent telescope")
  in
  copy skip remaining telescope.Scope.closed_type member

(* While checking a record, the receiver of an open can be a field in
   the telescope or a projection of the record under construction. Its
   checked type gives the hidden parameters directly. The ordinary
   application checker still checks the explicit receiver. *)
let record_parameters e ctx contents head count arguments =
  match (contents.Scope.telescope, head, arguments) with
  | ( None,
      Core.Def projection,
      [ Mixfix.Leaf ({ Parse.form = Parse.Ident; first; last; _ } as atom) ] )
    when first = last && count > 1
         && e.Session.core.operand_capture = None
         && (not (Core.rewriting_active e.core))
         && List.for_all Fun.id ctx.Context.bound -> (
      let index = Context.lookup ctx (Session.text e first) in
      let field_type () =
        if index >= 0 then
          let type_ = List.nth ctx.telescope index in
          if Lazy.is_val type_ then Some (Lazy.force type_) else None
        else
          match Session.named_entity e ctx atom with
          | Some (Session.Global { id; prefix; _ })
            when prefix = ctx.level
                 &&
                 match
                   (e.field_record, Session.Ids.find_opt e.session.fields id)
                 with
                 | Some (owner, level), Some (record, _) ->
                     owner = record && level + 1 = prefix
                 | _ -> false ->
              let rec drop n term =
                if n = 0 then Some term
                else
                  match term with
                  | Core.Pi (_, _, body) ->
                      Core.tick e.core;
                      drop (n - 1) body
                  | _ -> None
              in
              drop prefix (Core.global e.core id).Core.type_
          | _ -> None
      in
      match Session.Ids.find_opt e.session.fields projection with
      | Some (record, _) ->
          Option.bind (field_type ()) (fun term ->
              match Core.spine_view [] term with
              | Core.Def id, params
                when id = record
                     && List.length params + 1 = count
                     && List.exists
                          (fun p ->
                            match Core.spine_view [] p with
                            | Core.Def _, _ -> true
                            | _ -> false)
                          params ->
                  Some
                    (List.map
                       (Quotation.map_variables ~lambda_annotations:true e.core
                          (fun n i -> Core.Var (n + i + index + 1)))
                       params)
              | _ -> None)
      | _ -> None)
  | _ -> None

(* [filtered] is what of [contents] the application is to give names to; the
   arguments are read against all of [contents]. *)
let (apply @ portable) ~(apply_arguments @ local portable) ?namespace
    ?(new_section = false) e (ctx : Session.ctx) token
    (contents : Session.entity Scope.t) (filtered : Session.entity Scope.t)
    (arguments : Parse.expr list) =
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
            ( Core.Def Core.erased,
              section_type e ctx prefix telescope,
              prefix,
              count )
      | None ->
          Option.map
            (fun (witness, prefix, count) ->
              let head, head_type =
                Session.section_reference e ctx witness prefix
              in
              (head, head_type, prefix, count))
            (parameters contents)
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
        let arguments = module_arguments e ctx arguments in
        check_arity (List.length arguments);
        (* Arguments are elaborated once and then shared by all copies. *)
        let mark = Core.meta_count e.Session.core in
        let rec supply fn type_ = function
          | [] -> Some (fn, type_)
          | arg :: rest -> (
              Core.tick e.core;
              match Core.force e.core type_ with
              | Core.VPi
                  ( {
                      Core.visibility = Core.Implicit;
                      irrelevant = false;
                      erased = false;
                      tactic = None;
                      _;
                    },
                    _,
                    body ) ->
                  supply
                    (Core.App (fn, arg))
                    (Core.instantiate e.core body (Session.eval e ctx arg))
                    rest
              | _ -> None)
        in
        let compact =
          if prefix = 0 then
            Option.bind
              (record_parameters e ctx contents head count arguments)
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
            | Core.App (fn, argument) -> given fn (argument :: rest)
            | _ -> raise (Core.Internal "module application")
        in
        let given = given applied [] in
        let supplied = List.length given in
        check_arity supplied;
        let values = List.map (Session.eval e ctx) given in
        let written_arguments =
          let record = function
            | Core.VCon (id, _ :: _) -> (
                match
                  Session.datatype_of e
                    (Session.constructor_of e id).Core.datatype
                with
                | Some data -> data.Core.record
                | None -> false)
            | _ -> false
          in
          (* For a fully applied record module, the last argument is the
             receiver. Keep a checked local builder as syntax, just like
             a closed receiver, instead of reifying its entire value. *)
          let rec record_receiver = function
            | [] -> false
            | [ receiver ] -> record receiver
            | _ :: rest ->
                Core.tick e.core;
                record_receiver rest
          in
          let local_receiver () =
            prefix = 0 && supplied = count
            && Option.is_none contents.telescope
            && e.core.operand_capture = None
            && (not (Core.rewriting_active e.core))
            && record_receiver values
            && List.for_all Fun.id ctx.bound
          in
          if
            (not e.defer_local_types)
            &&
            if ctx.Context.level = 0 || Option.is_some compact then
              List.exists record values
            else local_receiver ()
          then Some (Array.of_list given)
          else None
        in
        let projected = lazy (projection_arguments e ctx prefix values) in
        let remaining = count - supplied in
        let datatype_copies = Hashtbl.create 4 in

        let rec bound count tree =
          if count = 0 then tree else bound (count - 1) (Core.Bind tree)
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
                  (fun term argument -> Core.App (term, argument))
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
                  | Some (Core.Var index) -> Some (ctx.level - 1 - index)
                  | _ -> None
              in
              let site = Session.projection_site e member in
              (* A copy that still projects takes the context hidden, as
                 upstream's [addConstant] closes a projection: all of it
                 before the record value, and all but the last slot when
                 that slot is the record value. Any other copy takes the
                 context as it is bound. *)
              let substitutions =
                match (written_arguments, site) with
                | None, Some _ -> Lazy.force projected
                (* Retaining the whole local builder in ordinary members
                   duplicates work. Reserve it for projections with a
                   constructed index, where quoting expands that index. *)
                | Some _, _ when ctx.level > 0 && Option.is_none compact -> (
                    match (site, Core.observed e.core type_) with
                    | Some _, Core.VDef (_, spine)
                      when List.exists
                             (function
                               | Core.EApp
                                   { Core.operand_raw = Core.VCon (_, _ :: _) }
                                 ->
                                   true
                               | _ -> false)
                             spine ->
                        written_arguments
                    | _ -> None)
                | _ -> written_arguments
              in
              let type_ =
                match
                  Option.bind substitutions (fun arguments ->
                      specialized_member_type e.core ~shift:(ctx.level > 0)
                        arguments count (Core.global e.core member).Core.type_)
                with
                | Some type_ -> type_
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
              let copy = Session.add_closed_function e name closed in
              (match (contents.telescope, site) with
              | Some parent, Some (_, position)
                when remaining > 0 && (not reexported)
                     && position >= consumed + remaining ->
                  let section =
                    inherit_visibility e token ~skip:consumed ~remaining parent
                      type_
                  in
                  if section != type_ || closed != as_bound then
                    Session.Ids.replace e.session.section_types copy
                      (Context.close ctx section)
              | _ ->
                  if closed != as_bound then
                    Session.Ids.replace e.session.section_types copy as_bound);
              Session.install e copy (bound ctx.level (Core.Body term));
              (* The copy can refer back to an open definition through its
                 module arguments. Keep it in the same termination group,
                 including inside a local block that hides the pending list. *)
              if e.pending <> [] || e.nesting > 0 then
                e.group <- (copy, token) :: e.group;
              register_copy e ~member ~copy ~prefix:ctx.level ~consumed
                ~last_variable:(fun () ->
                  if count = 0 then ctx.level = consumed
                  else List.nth_opt given (count - 1) = Some (Core.Var 0));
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
                  Session.Ids.replace e.session.bound_copies copy ()
              | None, Some (record, position) when position >= consumed ->
                  Session.Ids.replace e.session.field_scoped copy
                    (record, ctx.level + position - consumed)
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
          let data = (Session.constructor_of e constructor).Core.datatype in
          match Hashtbl.find_opt datatype_copies data with
          | Some copy -> copy
          | None ->
              let copy =
                match member_of contents data with
                | Some member when takes_arguments member ->
                    let copy =
                      entity depth
                        (Core.short_name (Core.global e.core data).Core.name)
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
                      (Core.short_name (Core.global e.core data).Core.name)
                      member
                  in
                  if e.root then
                    e.session.definitions <- e.session.definitions - 1;
                  Some copy
              | _ -> None)
          | _ -> None
        (* One copy of a datatype serves its name and its constructors. *)
        and shared depth name = function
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
        copy_scope ~section shared filtered
