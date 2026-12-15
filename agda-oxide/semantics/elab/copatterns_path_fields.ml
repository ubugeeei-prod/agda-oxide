type part = {
  index : int;
  auxiliary : int;
  name : string;
  token : int;
  irrelevant : bool;
  first : int;
  last : int;
  clauses : (int * Parse.clause * Patterns.lhs) list;
}

(* Abstract projected endpoints together with the scrutinees. A field
   split on an argument after the interval needs the same refinement
   in the endpoint, even when a neutral application would be stuck.
   Keep the interval slot fixed by requiring a variable-only prefix. *)
let clause_boundaries e ~outer (face : Session.Record_boundary.t) (part : part)
    nodes =
  let variable (arg : Session.arg_pattern) =
    match arg.Session.pattern with
    | Session.P_var _ | Session.P_wild -> true
    | _ -> false
  in
  let rec split remaining = function
    | [] -> false
    | arg :: rest when remaining > 0 ->
        variable arg
        && arg.Session.visibility = Core.Explicit
        && split (remaining - 1) rest
    | args ->
        List.exists
          (fun (arg : Session.arg_pattern) ->
            match arg.Session.pattern with
            | Session.P_con _ -> true
            | _ -> false)
          args
  in
  let by_clause =
    match nodes with
    | [ (node : Session.node) ] when node.Session.withs <> [] ->
        List.for_all variable node.patterns
    | _ :: _ :: _
      when not (Session.Ids.mem e.Session.session.coinductive face.record) ->
        let prefix = face.outer.level - outer in
        List.for_all
          (fun (binder : Core.binder) -> binder.Core.visibility = Core.Explicit)
          (Context.take prefix face.outer.binders)
        && List.for_all
             (fun (node : Session.node) ->
               node.Session.withs = [] && node.rewrites = []
               && split (prefix + 1) node.patterns)
             nodes
    | _ -> false
  in
  if by_clause then
    let project value =
      Core.project e.core value part.index face.info.projections.(part.index)
    in
    [
      {
        Session.interval_slot = face.outer.level;
        Session.abstracted_at = None;
        Session.at_zero = project face.left;
        Session.at_one = project face.right;
      };
    ]
  else []

(* A field of a path may have clauses matching its first argument. A
   neutral argument can leave both applications stuck. Replay the
   branches only when the field's tree really splits on this binder.
   Earlier record patterns must be irrefutable. Count environment
   slots separately from arguments, since aliases and fields add slots. *)
let field_split e auxiliary before data =
  let rec walk count size last tree =
    Core.tick e.Session.core;
    match tree with
    | Core.Bind rest when count <= before ->
        walk (count + 1) (size + 1) size rest
    | Core.Bound (Core.Var _, rest) -> walk count (size + 1) last rest
    | Core.Split { slot; data = owner; branches; index_refinements = None }
      when owner = data && count = before + 1 && slot = last ->
        Some branches
    | Core.Split { data; branches; index_refinements = None; _ }
      when Core.eta_record e.core data && Iarray.length branches = 1 -> (
        match Iarray.get branches 0 with
        | Some (fields, rest) -> walk count (size + fields) last rest
        | None -> None)
    | _ -> None
  in
  match (Core.global e.core auxiliary).Core.definition with
  | Core.Function { Core.tree = Some tree; _ } -> walk 0 0 (-1) tree
  | _ -> None

let covers_naturals e data branches =
  let covers id fields =
    let info = Core.constructor_info e.Session.core id in
    info.Core.datatype = data
    &&
    match Iarray.get branches info.ordinal with
    | Some (n, _) -> n = fields
    | None -> false
  in
  e.core.nat_zero >= 0 && e.core.nat_suc >= 0
  && Iarray.length branches = 2
  && covers e.core.nat_zero 0 && covers e.core.nat_suc 1

(* A case tree that splits the variable at [slot], of type [type_], down
   to an empty datatype: the variable itself, or a field of a record with
   eta, recursively. Upstream's coverage checker finds such a split for a
   field that no clause defines. [size] is the number of bound variables. *)
let rec refutation e size slot type_ =
  Core.tick e.Session.core;
  match Core.force e.core type_ with
  | Core.VDef (data, spine) -> (
      match Session.datatype_of e data with
      | Some
          {
            Core.record = false;
            Core.defined = true;
            Core.constructors = [||];
            _;
          } ->
          Some
            (Core.Split
               {
                 slot;
                 data;
                 branches = Iarray.of_list [];
                 index_refinements = None;
               })
      | Some
          ({ Core.record = true; Core.eta = true; Core.defined = true; _ } as
           info)
        when Array.length info.Core.constructors = 1 ->
          let constructor = info.constructors.(0) in
          let count = (Session.constructor_of e constructor).Core.fields in
          let rec fields position type_ =
            if position = count then None
            else
              match Core.force e.core type_ with
              | Core.VPi (_, domain, closure) -> (
                  match
                    refutation e (size + count) (size + position) domain
                  with
                  | Some _ as found -> found
                  | None ->
                      fields (position + 1)
                        (Core.instantiate e.core closure
                           (Core.VRigid (size + position, []))))
              | _ -> None
          in
          Option.map
            (fun subtree ->
              Core.Split
                {
                  slot;
                  data;
                  branches = Iarray.of_list [ Some (count, subtree) ];
                  index_refinements = None;
                })
            (fields 0
               (List.fold_left (Session.instantiate_pi e)
                  (Core.global e.core constructor).Core.type_value
                  (Context.take info.parameters
                     (Session.arguments_of_spine e spine))))
      | _ -> None)
  | _ -> None

(* A field can split on a natural in the telescope before its path.
   Only replay a direct split on an argument of that telescope. *)
let outer_natural ?(complete = false) e (ctx : Session.ctx) before auxiliary =
  let rec walk count = function
    | Core.Bind tree when count < before ->
        Core.tick e.Session.core;
        walk (count + 1) tree
    | Core.Split { slot; data; branches; index_refinements = None }
      when slot < count
           && Context.slot_bound ctx slot
           && (not (Context.slot_binder ctx slot).Core.irrelevant)
           && Session.builtin e "NATURAL" = Some data
           && ((not complete) || covers_naturals e data branches) -> (
        match Core.force e.core (Context.slot_type ctx slot) with
        | Core.VDef (id, []) when id = data -> Some slot
        | _ -> None)
    | _ -> None
  in
  match (Core.global e.core auxiliary).Core.definition with
  | Core.Function { Core.tree = Some tree; _ } when e.core.nat_suc >= 0 ->
      walk 0 tree
  | _ -> None

let refine_natural e (ctx : Session.ctx) slot (check @ local) =
  check (Session.refine e ctx ~flexible:slot slot (Core.VLit (Core.Nat 0)));
  let scope =
    Session.bind e ctx "" (Core.explicit "") (Context.slot_type ctx slot)
  in
  let successor =
    Core.VCon
      ( e.Session.core.nat_suc,
        [ { Core.operand_raw = Core.VRigid (ctx.Context.level, []) } ] )
  in
  check (Session.refine e scope ~flexible:slot slot successor)

(* Evaluate the compiled clauses directly. Path application at an endpoint
   would return the declared value without consulting any clause. Check
   fields in telescope order, using path eta at a path-valued field. *)
let check_boundary e head
    {
      Session.Record_boundary.outer = ctx;
      later;
      family;
      body;
      left;
      right;
      record;
      info;
      auxiliaries;
      by_clause;
    } =
  (* Descend only through fields themselves defined by copatterns.
     A whole no-eta value at the same type still needs conversion. *)
  let nested auxiliary record =
    match Session.Ids.find_opt e.Session.session.copattern_fields auxiliary with
    | Some (id, fields) when id = record -> Some fields
    | _ -> (
        let rec leaf = function
          | Core.Bind tree -> leaf tree
          | Core.Copattern { record = id; fields } when id = record ->
              Some (Iarray.to_array fields)
          | _ -> None
        in
        match (Core.global e.core auxiliary).Core.definition with
        | Core.Function { Core.tree = Some tree; _ } -> leaf tree
        | _ -> None)
  in
  let check (name, expected) =
    let point =
      match Session.builtin e name with
      | Some id -> Core.VDef (id, [])
      | None -> Session.fail e head ("a path needs the " ^ name ^ " builtin")
    in
    (* Check a whole face, leaving later arguments and intervals generic.
       A path between functions still takes arguments before projection. *)
    let rec face (ctx : Session.ctx) env result expected remaining =
      if remaining = 0 then (ctx, env, result, expected)
      else
        let fresh = Core.VRigid (ctx.Context.level, []) in
        Core.tick e.core;
        let advance binder domain target =
          face
            (Session.bind e ctx "" binder domain)
            ({ Core.operand_raw = fresh } :: env)
            target
            (Core.apply e.core expected fresh)
            (remaining - 1)
        in
        match Core.force e.core result with
        | Core.VPi (binder, domain, closure) ->
            advance binder domain (Core.instantiate e.core closure fresh)
        | result -> (
            match Session.path_type e result with
            | None ->
                Session.unsupported e head
                  "a varying path head at a record boundary"
            | Some (_, family, _, _) ->
                advance (Core.explicit "")
                  (Session.interval_type e head)
                  (Core.apply e.core family fresh))
    in
    let ctx, env, result, expected =
      face ctx
        ({ Core.operand_raw = point } :: ctx.Context.env)
        (Core.apply e.core family point)
        expected later
    in
    let actual = Core.eval e.core env body in
    let parameters =
      match Core.force e.core result with
      | Core.VDef (id, spine) when id = record ->
          Context.take info.Core.parameters (Session.arguments_of_spine e spine)
      | _ ->
          Session.unsupported e head "a varying record head at a path endpoint"
    in
    let rec compare (info : Core.datatype) auxiliaries parameters actual
        expected =
      let telescope =
        ref
          (List.fold_left (Session.instantiate_pi e)
             (Core.global e.core info.Core.constructors.(0)).Core.type_value
             parameters)
      in
      Array.iteri
        (fun index projection ->
          Core.tick e.core;
          let field = Core.project e.core actual index projection in
          let domain =
            match Core.force e.core !telescope with
            | Core.VPi (_, domain, _) -> domain
            | _ -> raise (Core.Internal "record constructor telescope")
          in
          telescope := Session.instantiate_pi e !telescope field;
          let rec checked = function
            | [] -> false
            | helper :: rest ->
                Core.tick e.core;
                helper = auxiliaries.(index) || checked rest
          in
          if not (Core.irrelevant_field info index || checked by_clause) then (
            let target = Core.project e.core expected index projection in
            Core.set_origin e.core head;
            let typed () =
              Core.equate_argument e.core
                ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
                ctx.Context.level domain field target [@nontail]
            in
            try
              match Session.path_type e domain with
              | None -> (
                  match Core.force e.core domain with
                  | Core.VDef (data, spine) -> (
                      match Session.datatype_of e data with
                      | Some ({ Core.record = true; _ } as child) -> (
                          match nested auxiliaries.(index) data with
                          | Some helpers ->
                              let depth = Core.depth e.core in
                              Core.enter e.core;
                              let parameters =
                                Context.take child.Core.parameters
                                  (Session.arguments_of_spine e spine)
                              in
                              compare child helpers parameters field target;
                              Core.restore_depth e.core depth
                          | None -> Core.equate e.core ctx.level field target)
                      | _ -> (
                          match (Core.global e.core data).Core.definition with
                          | Core.Primitive (Core.Kan (Core.Glue_type _, _)) ->
                              (* Compare the partial arguments of glued values
                                 on each face of their common extent. *)
                              typed ()
                          | _ -> Core.equate e.core ctx.level field target))
                  | Core.VPi (binder, input, codomain) -> (
                      let check_at (scope : Session.ctx) argument =
                        Core.equate_argument e.core
                          ~variable_type:(stack_ fun slot ->
                            Context.slot_type scope slot)
                          scope.Context.level
                          (Core.instantiate e.core codomain argument)
                          (Core.apply e.core field argument)
                          (Core.apply e.core target argument) [@nontail]
                      in
                      let split =
                        match Core.force e.core input with
                        | Core.VDef (data, spine)
                          when (not binder.Core.irrelevant)
                               && (Session.builtin e "NATURAL" = Some data
                                  || Session.Ids.mem e.session.higher_inductive
                                       data) ->
                            Option.map
                              (fun branches -> (data, spine, branches))
                              (field_split e auxiliaries.(index) (ctx.level + 1)
                                 data)
                        | _ -> None
                      in
                      match split with
                      | Some (data, [], branches)
                        when Session.builtin e "NATURAL" = Some data
                             && covers_naturals e data branches ->
                          check_at ctx (Core.VLit (Core.Nat 0));
                          let successor =
                            Core.VCon
                              ( e.core.nat_suc,
                                [
                                  {
                                    Core.operand_raw =
                                      Core.VRigid (ctx.level, []);
                                  };
                                ] )
                          in
                          check_at
                            (Session.bind e ctx "" binder input)
                            successor
                      | Some (data, spine, branches)
                        when Session.Ids.mem e.session.higher_inductive data
                             && (Core.datatype_info e.core data).Core.indices
                                = 0 ->
                          let cases =
                            Indices.path_cases e ctx head ~direct:true data
                              spine
                          in
                          if
                            Array.length cases = 0
                            || Array.length cases <> Iarray.length branches
                          then raise Core.Mismatch;
                          Array.iteri
                            (fun ordinal (_, count, outcome) ->
                              Core.tick e.core;
                              match (Iarray.get branches ordinal, outcome) with
                              | Some (fields, _), Indices.Refined (scope, value)
                                when fields = count ->
                                  check_at scope value
                              | _ -> raise Core.Mismatch)
                            cases
                      | _ -> (
                          match
                            outer_natural e ctx (ctx.level - later)
                              auxiliaries.(index)
                          with
                          | None -> typed ()
                          | Some slot ->
                              (* A field may have no inputs after refinement, as
                                 happens for a function out of Fin zero. *)
                              let check_at (inner : Session.ctx) =
                                let input = Session.refresh e inner input in
                                match
                                  refutation e (inner.Context.level + 1)
                                    inner.level input
                                with
                                | Some _ -> ()
                                | None ->
                                    Core.equate_argument e.core
                                      ~variable_type:(stack_ fun k ->
                                        Context.slot_type inner k)
                                      inner.level
                                      (Session.refresh e inner domain)
                                      (Session.refresh e inner field)
                                      (Session.refresh e inner target)
                                    [@nontail]
                              in
                              refine_natural e ctx slot check_at))
                  | _ -> Core.equate e.core ctx.level field target)
              | Some _ -> (
                  let compare_path (scope : Session.ctx) field target =
                    let fresh = Core.VRigid (scope.Context.level, []) in
                    Core.equate e.core (scope.level + 1)
                      (Core.apply e.core field fresh)
                      (Core.apply e.core target fresh)
                  in
                  (* Replay only a complete split on a natural before the
                     outer path. Compare the entire inner path in each
                     branch, keeping its interval fresh even under suc. *)
                  match
                    outer_natural ~complete:true e ctx (ctx.level - later)
                      auxiliaries.(index)
                  with
                  | None -> compare_path ctx field target
                  | Some slot ->
                      refine_natural e ctx slot (fun inner ->
                          compare_path inner
                            (Session.refresh e inner field)
                            (Session.refresh e inner target)))
            with Core.Mismatch ->
              Session.fail e head
                (Printf.sprintf "%s != %s at the endpoint %s of the path"
                   (Session.show e ctx field)
                   (Session.show e ctx target)
                   (if name = "IZERO" then "i0" else "i1"))))
        info.projections
    in
    compare info auxiliaries parameters actual expected
  in
  List.iter check [ ("IZERO", left); ("IONE", right) ]

(* Define each field that no clause gave by an absurd split on one of its
   arguments, or report it as missing. *)
let refute_missing e head missing =
  List.iter
    (fun (auxiliary, message, infer) ->
      let rec open_ size type_ =
        match Core.force e.Session.core type_ with
        | Core.VPi (_, domain, closure) -> (
            match refutation e (size + 1) size domain with
            | Some tree -> Some (Core.Bind tree)
            | None ->
                Option.map
                  (fun tree -> Core.Bind tree)
                  (open_ (size + 1)
                     (Core.instantiate e.core closure (Core.VRigid (size, []))))
            )
        | _ -> None
      in
      match infer with
      | Some infer -> Session.install e auxiliary (infer ())
      | None when not (Options.infer_absurd_clauses e.options) ->
          Session.fail e head message
      | None -> (
          match open_ 0 (Core.global e.core auxiliary).Core.type_value with
          | Some tree -> Session.install e auxiliary tree
          | None -> Session.fail e head message))
    missing
