(* A function whose result is a record can be defined by giving each field of
   the result: [fst (pair n) = …] and [snd (pair n) = …] define [pair]. Each
   field becomes a function of its own over the arguments of [pair], and
   [pair] is the record's constructor applied to those functions. For a record
   with eta-equality that is the function the clauses describe, because every
   value of the record is its constructor applied to its projections.

   A value of a coinductive record cannot be unfolded like that: it may be
   infinite. Such a definition, as one of any record without eta, is a
   [Copattern] leaf that stays stuck until it is projected, and the
   projection runs the function of that field. *)

include Copatterns_path_fields

let check_boundary = Copatterns_face_fields.check_boundary

(* A missing field can take an indexed input such as Fin zero. Only
   exclude the input if every constructor contradicts its indices.
   An undecided split still needs a clause. *)
let empty_input e ctx domain =
  let slot = ctx.Context.level in
  match refutation e (slot + 1) slot domain with
  | Some _ as tree -> tree
  | None -> (
      match Eval.force e.Session.core domain with
      | Term.VDef (id, _)
        when match Session.datatype_of e id with
             | Some { defined = true; indices; _ } -> indices > 0
             | None | Some _ -> false -> (
          match Indices.cases_of_type e ctx ~flexible:0 domain with
          | Some (data, cases)
            when Array.for_all
                   (function _, _, Indices.Excluded -> true | _ -> false)
                   cases ->
              Some
                (Term.Split
                   {
                     slot;
                     data;
                     branches = Iarray.init (Array.length cases) (fun _ -> None);
                     index_refinements = None;
                   })
          | _ -> None)
      | _ -> None)

(* Define each field that no clause gave by an absurd split on one of its
   arguments, or report it as missing. *)
let refute_missing (e : Session.state) head missing =
  let rec absurd_tree (ctx : Session.ctx) type_ =
    match Eval.force e.core type_ with
    | Term.VPi (binder, domain, closure) ->
        let tree =
          match empty_input e ctx domain with
          | Some _ as tree -> tree
          | None ->
              let variable = Term.VRigid (ctx.level, []) in
              absurd_tree
                (Session.bind e ctx "" binder domain)
                (Eval.instantiate e.core closure variable)
        in
        Option.map (fun tree -> Term.Bind tree) tree
    | _ -> None
  in
  let define { Copatterns_plan.auxiliary; message; infer } =
    let tree =
      match infer with
      | Some infer -> Some (infer ())
      | None when Options.infer_absurd_clauses e.options ->
          absurd_tree (Context.empty ())
            (Term.global e.core auxiliary).Term.type_value
      | None -> None
    in
    match tree with
    | Some tree -> Session.install e auxiliary tree
    | None -> Session.fail e head message
  in
  List.iter define missing

let branch_fields, nested_branches =
  Copatterns_branch_fields.(branch_fields, nested_branches)

let projected, mixed_branches =
  Copatterns_mixed_heads.(projected, mixed_branches)

type plan = Copatterns_plan.t = {
  missing : Copatterns_plan.missing list;
  boundaries : Session.Record_boundary.t list;
  (* In the order their fields are first given. *)
  parts : part list;
}

let open_result, plan = Copatterns_plan.(open_result, plan)

(* A lazy record reached by projections has no constructor to unfold.
   With one direct clause per field in declaration order we can keep
   its completed projections and withhold just the later helpers. *)
let withheld (e : Session.state) cut earlier =
  let all = [ earlier.auxiliary ] in
  let rec inspect = function
    | Term.Bind tree ->
        Term.tick e.core;
        inspect tree
    | Term.Copattern { record; fields }
      when not
             (Term.eta_record e.core record
             || Session.Ids.mem e.session.coinductive record) ->
        let projections = (Term.datatype_info e.core record).Term.projections in
        let rec clauses i ids = function
          | [] when i = Array.length projections -> ids
          | ( _,
              (clause : Parse.clause),
              Patterns.Lhs_field (Patterns.Lhs_name _, [ field ], _, _) )
            :: rest
            when i < Array.length projections && projections.(i) = field ->
              Term.tick e.core;
              let id = Iarray.get fields i in
              if id < 0 then all
              else
                clauses (i + 1)
                  (if clause.lhs.last < cut then ids else id :: ids)
                  rest
          | _ -> all
        in
        clauses 0 [] earlier.clauses
    | _ -> all
  in
  match (Term.global e.core earlier.auxiliary).Term.definition with
  | Term.Function { tree = Some tree; _ } -> inspect tree
  | _ -> all

(* Upstream checks in source order. Withhold any helper whose clauses
   are not all given before [part] begins, and restore it afterwards. *)
let define e id (parts : part list) check =
  let defined = ref [] in
  List.iter
    (fun part ->
      let hidden =
        List.concat_map
          (fun (earlier : part) ->
            if earlier.last < part.first then []
            else withheld e part.token earlier)
          !defined
        |> List.filter_map (fun auxiliary ->
               match (Term.global e.Session.core auxiliary).Term.definition with
               | Term.Function fn ->
                   let tree = fn.Term.tree in
                   fn.tree <- None;
                   Term.withhold_definitions e.Session.core;
                   Some (fn, tree)
               | _ -> None)
      in
      let enclosing = e.active_copatterns in
      e.active_copatterns <- id :: enclosing;
      if part.irrelevant then e.erasing <- e.erasing + 1;
      Fun.protect
        ~finally:(fun () ->
          e.active_copatterns <- enclosing;
          if part.irrelevant then e.erasing <- e.erasing - 1;
          List.iter
            (fun ((fn : Term.function_), tree) -> fn.tree <- tree)
            hidden)
        (* Only this field's clauses inherit the projection's quantity.
           A later relevant sibling must be checked at run time. *)
          (fun () ->
          Session.erased_position e
            (Session.Ids.mem e.session.erased part.auxiliary) (fun () ->
              check part));
      defined := part :: !defined)
    parts;
  (* A copattern definition shares its original parameters across
     clauses. Link the checked helpers after both fields are visible. *)
  match (Term.global e.core id).Term.call_plan with
  | Term.Pair_call plan -> (
      let first = Term.global e.core plan.first in
      let second = Term.global e.core plan.second in
      let link field source sibling =
        match field.Term.call_plan with
        | Term.Ordinary_call | Term.Demand_call _ ->
            field.call_plan <- Term.Pair_member { owner = id; source; sibling }
        | _ -> ()
      in
      match (first.Term.definition, second.Term.definition) with
      | ( Term.Function { Term.tree = Some a; Term.builtin = None; _ },
          Term.Function { Term.tree = Some b; Term.builtin = None; _ } ) ->
          link first a b;
          link second b a
      | _ -> ())
  | _ -> ()
