(* The parameters of an applied section, and the sections nested in it. *)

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

(* The path of [section] below [source], which is a list of the enclosing
   sections, innermost first. *)
let rec path_below core source = function
  | [] -> None
  | here :: rest as path ->
      Term.tick core;
      if path = source then Some []
      else Option.map (fun rest -> here :: rest) (path_below core source rest)

(* The sections around the members of [contents]. *)
let enclosing_sections (e : Session.state) (contents : Session.entity Scope.t) =
  match contents.telescope with
  | Some telescope -> Some telescope.sections
  | None when Scope.Names.is_empty contents.modules -> None
  | None ->
      (* Record modules get their parameters from projections. Their
         nested declarations still carry the enclosing section path,
         including the record receiver we have just supplied. *)
      Option.map (List.map fst)
        (Hashtbl.find_opt e.session.module_sections contents.identity)

(* Only submodules declared within the copied section share its arguments.
   The new section identity distinguishes a copy from its source when it
   is applied again. *)
let copy_sections (e : Session.state) ctx contents ~prefix values =
  match enclosing_sections e contents with
  | None -> Fun.id
  | Some source ->
      let session = e.session in
      session.section_count <- session.section_count + 1;
      let copied = session.section_count :: List.map fst e.sections in
      let supplied = List.length values in
      let apply_telescope (telescope : Scope.telescope) local =
        let remaining =
          List.fold_left (Session.instantiate_pi e)
            (section_type e ctx prefix telescope)
            values
        in
        {
          Scope.closed_type = Context.close ctx (Session.quote e ctx remaining);
          prefix = ctx.Context.level;
          arity = telescope.prefix + telescope.arity - prefix - supplied;
          sections = local @ copied;
        }
      in
      fun (scope : Session.entity Scope.t) ->
        let nested =
          Option.bind scope.telescope (fun telescope ->
              Option.map
                (apply_telescope telescope)
                (path_below e.core source telescope.sections))
        in
        if Option.is_none nested then scope
        else Scope.with_telescope scope nested
