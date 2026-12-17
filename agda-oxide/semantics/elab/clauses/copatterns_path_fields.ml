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
    match arg.pattern with
    | Session.P_var _ | Session.P_wild -> true
    | _ -> false
  in
  let rec split remaining = function
    | [] -> false
    | arg :: rest when remaining > 0 ->
        variable arg
        && arg.visibility = Term.Explicit
        && split (remaining - 1) rest
    | args ->
        List.exists
          (fun (arg : Session.arg_pattern) ->
            match arg.pattern with Session.P_con _ -> true | _ -> false)
          args
  in
  let by_clause =
    match nodes with
    | [ (node : Session.node) ] when node.withs <> [] ->
        List.for_all variable node.patterns
    | _ :: _ :: _
      when not (Session.Ids.mem e.Session.session.coinductive face.record) ->
        let prefix = face.outer.level - outer in
        List.for_all
          (fun (binder : Term.binder) -> binder.visibility = Term.Explicit)
          (Context.take prefix face.outer.binders)
        && List.for_all
             (fun (node : Session.node) ->
               node.withs = [] && node.rewrites = []
               && split (prefix + 1) node.patterns)
             nodes
    | _ -> false
  in
  if by_clause then
    let project value =
      Eval.project e.core value part.index face.info.projections.(part.index)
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

(* Upstream checks the boundary of every clause after its split, so
   compare a field split on any defined datatype one constructor at a
   time. A catch-all clause goes through the expanded case tree, as it
   does upstream. Point constructors give points and higher inductive
   types can also require open cells. Check the entire remaining face
   at each constructor, leaving its other intervals generic. Records
   stay whole, since eta already exposes their fields. Naturals keep
   their own complete successor replay. *)
let replay_cells (e : Session.state) data =
  Session.builtin e "NATURAL" <> Some data
  &&
  match Session.datatype_of e data with
  | Some { Term.record = false; Term.defined = true; _ } -> true
  | _ -> false

(* A field of a path may have clauses matching its first argument. A
   neutral argument can leave both applications stuck. Replay the
   branches only when the field's tree really splits on this binder.
   Earlier record patterns must be irrefutable. Count environment
   slots separately from arguments, since aliases and fields add slots. *)
let field_split ?under e auxiliary before data =
  (* A refined natural chooses exactly one outer branch. Constructor
     fields and the reconstructed scrutinee occupy slots, but neither
     consumes another argument of the projected function. *)
  let rec walk count size last pending tree =
    Term.tick e.Session.core;
    match tree with
    | Term.Bind rest when count <= before ->
        walk (count + 1) (size + 1) size pending rest
    | Term.Bound (Term.Var _, rest) -> walk count (size + 1) last pending rest
    | Term.Split { slot; data = owner; branches; index_refinements = None }
      when owner = data && count = before + 1 && slot = last && pending = None
      ->
        Some branches
    | Term.Split { data; branches; index_refinements = None; _ }
      when Term.eta_record e.core data && Iarray.length branches = 1 -> (
        match Iarray.get branches 0 with
        | Some (fields, rest) -> walk count (size + fields) last pending rest
        | None -> None)
    | Term.Split { slot; data; branches; index_refinements = None } -> (
        match pending with
        | Some (index, id) when slot = index && id >= 0 -> (
            let constructor = Term.constructor_info e.core id in
            if constructor.datatype <> data then None
            else
              match Iarray.get branches constructor.ordinal with
              | Some (fields, rest) when fields = constructor.fields -> (
                  let size = size + fields in
                  match rest with
                  | Term.Bound (_, next) ->
                      Term.tick e.core;
                      walk count (size + 1) last None next
                  | _ -> walk count size last None rest)
              | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match (Term.global e.core auxiliary).Term.definition with
  | Term.Function { Term.tree = Some tree; _ } -> walk 0 0 (-1) under tree
  | _ -> None

let covers_naturals e data branches =
  let covers id fields =
    let info = Term.constructor_info e.Session.core id in
    info.Term.datatype = data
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
  Term.tick e.Session.core;
  match Eval.force e.core type_ with
  | Term.VDef (data, spine) -> (
      match Session.datatype_of e data with
      | Some
          {
            Term.record = false;
            Term.defined = true;
            Term.constructors = [||];
            _;
          } ->
          Some
            (Term.Split
               {
                 slot;
                 data;
                 branches = Iarray.of_list [];
                 index_refinements = None;
               })
      | Some
          ({ Term.record = true; Term.eta = true; Term.defined = true; _ } as
           info)
        when Array.length info.Term.constructors = 1 ->
          let constructor = info.constructors.(0) in
          let count = (Session.constructor_of e constructor).Term.fields in
          let rec fields position type_ =
            if position = count then None
            else
              match Eval.force e.core type_ with
              | Term.VPi (_, domain, closure) -> (
                  match
                    refutation e (size + count) (size + position) domain
                  with
                  | Some _ as found -> found
                  | None ->
                      fields (position + 1)
                        (Eval.instantiate e.core closure
                           (Term.VRigid (size + position, []))))
              | _ -> None
          in
          Option.map
            (fun subtree ->
              Term.Split
                {
                  slot;
                  data;
                  branches = Iarray.of_list [ Some (count, subtree) ];
                  index_refinements = None;
                })
            (fields 0
               (List.fold_left (Session.instantiate_pi e)
                  (Term.global e.core constructor).Term.type_value
                  (Context.take info.parameters
                     (Session.arguments_of_spine e spine))))
      | _ -> None)
  | _ -> None

(* After suc the predecessor occupies the first fresh slot. A Bound
   for the reconstructed scrutinee adds another slot without moving
   that predecessor. Follow only complete splits on the predecessor;
   leave the suffix generic at a different split. *)
let natural_cases e data size branches =
  let ordinal = (Term.constructor_info e.Session.core e.core.nat_suc).ordinal in
  let rec count depth size branches =
    match Iarray.get branches ordinal with
    | Some (1, rest) -> descend depth size (size + 1) rest
    | _ -> depth
  and descend depth predecessor size tree =
    Term.tick e.core;
    match tree with
    | Term.Bound (_, rest) when size = predecessor + 1 ->
        descend depth predecessor (size + 1) rest
    | Term.Split { slot; data = next; branches; index_refinements = None }
      when slot = predecessor && next = data && covers_naturals e data branches
      ->
        if depth >= e.core.max_depth - e.core.depth then
          raise (Term.Resource_exhausted Term.Depth);
        count (depth + 1) size branches
    | _ -> depth
  in
  count 1 size branches

(* A field can split on a natural in the telescope before its path.
   Only replay a direct split on an argument of that telescope. *)
let outer_split ~complete e (ctx : Session.ctx) before auxiliary =
  let rec walk count = function
    | Term.Bind tree when count < before ->
        Term.tick e.Session.core;
        walk (count + 1) tree
    | Term.Split { slot; data; branches; index_refinements = None }
      when slot < count
           && Context.slot_bound ctx slot
           && (not (Context.slot_binder ctx slot).Term.irrelevant)
           && Session.builtin e "NATURAL" = Some data
           && ((not complete) || covers_naturals e data branches) -> (
        match Eval.force e.core (Context.slot_type ctx slot) with
        | Term.VDef (id, []) when id = data ->
            Some
              (slot, if complete then natural_cases e data count branches else 1)
        | _ -> None)
    | _ -> None
  in
  match (Term.global e.core auxiliary).Term.definition with
  | Term.Function { Term.tree = Some tree; _ } when e.core.nat_suc >= 0 ->
      walk 0 tree
  | _ -> None

let outer_natural ?(complete = false) e ctx before auxiliary =
  Option.map fst (outer_split ~complete e ctx before auxiliary)

(* Two complete splits before the interval can leave a field stuck even
   after refining its first argument. Both branches must split the next
   binder. Only refine the first predecessor where that split is present. *)
let paired_naturals e (ctx : Session.ctx) before auxiliary =
  let st = e.Session.core in
  let branch id branches =
    snd (Option.get (Iarray.get branches (Term.constructor_info st id).ordinal))
  in
  let natural data slot =
    Context.slot_bound ctx slot
    && (not (Context.slot_binder ctx slot).Term.irrelevant)
    &&
    match Eval.force st (Context.slot_type ctx slot) with
    | Term.VDef (id, []) -> id = data
    | _ -> false
  in
  let skip = function Term.Bound (_, rest) -> rest | tree -> tree in
  let complete data slot = function
    | Term.Split { slot = k; data = d; branches; index_refinements = None }
      when k = slot && d = data && covers_naturals e data branches ->
        Some branches
    | _ -> None
  in
  let next data size = function
    | Term.Bind tree -> complete data size tree
    | _ -> None
  in
  let rec walk count = function
    | Term.Bind tree when count < before ->
        Term.tick st;
        walk (count + 1) tree
    | Term.Split { slot; data; branches; index_refinements = None }
      when slot < count && count < before
           && Session.builtin e "NATURAL" = Some data
           && covers_naturals e data branches
           && natural data slot && natural data count -> (
        let zero = branch st.nat_zero branches in
        let successor = branch st.nat_suc branches in
        let size, rest =
          match successor with
          | Term.Bound (_, t) -> (count + 2, t)
          | t -> (count + 1, t)
        in
        match (next data count zero, next data size rest) with
        | Some _, Some second ->
            let depth id =
              match complete data count (skip (branch id second)) with
              | Some _ -> 2
              | None -> 1
            in
            Some (slot, count, depth st.nat_zero, depth st.nat_suc)
        | _ -> None)
    | _ -> None
  in
  if before < 2 || auxiliary < 0 then None
  else
    match (Term.global st auxiliary).definition with
    | Term.Function { tree = Some tree; _ } -> walk 0 tree
    | _ -> None

let refine_cases e (ctx : Session.ctx) slot count (check @ local) =
  if count < 1 then invalid_arg "natural split count";
  Term.charge e.Session.core (count - 1);
  let refine scope value =
    check (Session.refine e scope ~flexible:slot slot value) value
  in
  for n = 0 to count - 1 do
    refine ctx (Term.VLit (Term.Nat n))
  done;
  let scope =
    Session.bind e ctx "" (Term.explicit "") (Context.slot_type ctx slot)
  in
  let rec successor n value =
    if n = 0 then value
    else
      successor (n - 1)
        (Term.VCon (e.Session.core.nat_suc, [ { Term.operand_raw = value } ]))
  in
  refine scope (successor count (Term.VRigid (ctx.level, []))) [@nontail]

let refine_natural e ctx slot (check @ local) = refine_cases e ctx slot 1 check

let compare_cells e ctx head data spine branches (check_at @ local) =
  let cases = Indices.path_cases e ctx head ~direct:true data spine in
  if Array.length cases = 0 || Array.length cases <> Iarray.length branches then
    raise Term.Mismatch;
  for ordinal = 0 to Array.length cases - 1 do
    let _, count, outcome = cases.(ordinal) in
    Term.tick e.core;
    match (Iarray.get branches ordinal, outcome) with
    | Some (fields, _), Indices.Refined (scope, value) when fields = count ->
        check_at scope value
    | _ -> raise Term.Mismatch
  done

(* The outer split can reveal a different field domain in each branch.
   Only replay cells if the helper actually splits the field argument
   in this branch. An unsplit function still needs ordinary conversion. *)
let compare_refined e head auxiliary before slot (inner : Session.ctx) value
    (binder : Term.binder) input domain field target =
  let input = Session.refresh e inner input in
  match refutation e (inner.level + 1) inner.level input with
  | Some _ -> ()
  | None -> (
      let domain = Session.refresh e inner domain in
      let field = Session.refresh e inner field in
      let target = Session.refresh e inner target in
      let ordinary () =
        Unify.equate_argument e.core
          ~variable_type:(stack_ fun k -> Context.slot_type inner k)
          inner.level domain field target [@nontail]
      in
      match Eval.force e.core input with
      | Term.VDef (data, spine)
        when (not binder.Term.irrelevant)
             && replay_cells e data
             && (Term.datatype_info e.core data).Term.indices = 0 -> (
          let id =
            match value with
            | Term.VLit (Term.Nat 0) -> e.core.nat_zero
            | Term.VCon (id, _) -> id
            | _ -> raise Term.Mismatch
          in
          match field_split ~under:(slot, id) e auxiliary before data with
          | None -> ordinary ()
          | Some branches ->
              compare_cells e inner head data spine branches
                (fun (scope : Session.ctx) arg ->
                  Unify.equate_argument e.core
                    ~variable_type:(stack_ fun k -> Context.slot_type scope k)
                    scope.level
                    (Session.instantiate_pi e domain arg)
                    (Eval.apply e.core field arg)
                    (Eval.apply e.core target arg) [@nontail]))
      | _ -> ordinary ())

(* Evaluate the compiled clauses directly. Path application at an endpoint
   would return the declared value without consulting any clause. Check
   fields in telescope order, using path eta at a path-valued field. *)
let check_boundary e head
    ({
       outer = ctx;
       later;
       family;
       body;
       left;
       right;
       record;
       info;
       auxiliaries;
       by_clause;
     } :
      Session.Record_boundary.t) =
  (* Descend only through fields themselves defined by copatterns.
     A whole no-eta value at the same type still needs conversion. *)
  let nested auxiliary record =
    match Session.Ids.find_opt e.Session.session.copattern_fields auxiliary with
    | Some (id, fields) when id = record -> Some fields
    | _ -> (
        let rec leaf = function
          | Term.Bind tree -> leaf tree
          | Term.Copattern { record = id; fields } when id = record ->
              Some (Iarray.to_array fields)
          | _ -> None
        in
        match (Term.global e.core auxiliary).Term.definition with
        | Term.Function { Term.tree = Some tree; _ } -> leaf tree
        | _ -> None)
  in
  let check (name, expected) =
    let point =
      match Session.builtin e name with
      | Some id -> Term.VDef (id, [])
      | None -> Session.fail e head ("a path needs the " ^ name ^ " builtin")
    in
    (* Check a whole face, leaving later arguments and intervals generic.
       A path between functions still takes arguments before projection. *)
    let rec face (ctx : Session.ctx) env result expected remaining =
      if remaining = 0 then (ctx, env, result, expected)
      else
        let fresh = Term.VRigid (ctx.level, []) in
        Term.tick e.core;
        let advance binder domain target =
          face
            (Session.bind e ctx "" binder domain)
            ({ Term.operand_raw = fresh } :: env)
            target
            (Eval.apply e.core expected fresh)
            (remaining - 1)
        in
        match Eval.force e.core result with
        | Term.VPi (binder, domain, closure) ->
            advance binder domain (Eval.instantiate e.core closure fresh)
        | result -> (
            match Session.path_type e result with
            | None ->
                Session.unsupported e head
                  "a varying path head at a record boundary"
            | Some (_, family, _, _) ->
                advance (Term.explicit "")
                  (Session.interval_type e head)
                  (Eval.apply e.core family fresh))
    in
    let ctx, env, result, expected =
      face ctx
        ({ Term.operand_raw = point } :: ctx.env)
        (Eval.apply e.core family point)
        expected later
    in
    let actual = Eval.eval e.core env body in
    let parameters =
      match Eval.force e.core result with
      | Term.VDef (id, spine) when id = record ->
          Context.take info.Term.parameters (Session.arguments_of_spine e spine)
      | _ ->
          Session.unsupported e head "a varying record head at a path endpoint"
    in
    let rec compare (info : Term.datatype) auxiliaries parameters actual
        expected =
      let telescope =
        ref
          (List.fold_left (Session.instantiate_pi e)
             (Term.global e.core info.constructors.(0)).Term.type_value
             parameters)
      in
      Array.iteri
        (fun index projection ->
          Term.tick e.core;
          let field = Eval.project e.core actual index projection in
          let domain =
            match Eval.force e.core !telescope with
            | Term.VPi (_, domain, _) -> domain
            | _ -> raise (Term.Internal "record constructor telescope")
          in
          telescope := Session.instantiate_pi e !telescope field;
          let rec checked = function
            | [] -> false
            | helper :: rest ->
                Term.tick e.core;
                helper = auxiliaries.(index) || checked rest
          in
          if not (Term.irrelevant_field info index || checked by_clause) then (
            let target = Eval.project e.core expected index projection in
            Term.set_origin e.core head;
            let typed () =
              Unify.equate_argument e.core
                ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
                ctx.level domain field target [@nontail]
            in
            try
              let paired =
                paired_naturals e ctx (ctx.level - later) auxiliaries.(index)
              in
              match (paired, Session.path_type e domain) with
              | Some (first, second, zero, successor), _ ->
                  refine_natural e ctx second (fun inner m ->
                      let count =
                        match m with Term.VLit _ -> zero | _ -> successor
                      in
                      refine_cases e inner first count (fun scope _ ->
                          Unify.equate_argument e.core
                            ~variable_type:(stack_ fun k ->
                              Context.slot_type scope k)
                            scope.level
                            (Session.refresh e scope domain)
                            (Session.refresh e scope field)
                            (Session.refresh e scope target) [@nontail]))
              | None, None -> (
                  match Eval.force e.core domain with
                  | Term.VDef (data, spine) -> (
                      match Session.datatype_of e data with
                      | Some ({ Term.record = true; _ } as child) -> (
                          match nested auxiliaries.(index) data with
                          | Some helpers ->
                              let depth = Term.depth e.core in
                              Term.enter e.core;
                              let parameters =
                                Context.take child.Term.parameters
                                  (Session.arguments_of_spine e spine)
                              in
                              compare child helpers parameters field target;
                              Term.restore_depth e.core depth
                          | None -> Unify.equate e.core ctx.level field target)
                      | _ -> (
                          match (Term.global e.core data).Term.definition with
                          | Term.Primitive (Term.Kan (Term.Glue_type _, _)) ->
                              (* Compare the partial arguments of glued values
                                 on each face of their common extent. *)
                              typed ()
                          | _ -> Unify.equate e.core ctx.level field target))
                  | Term.VPi (binder, input, codomain) -> (
                      let check_at (scope : Session.ctx) argument =
                        Unify.equate_argument e.core
                          ~variable_type:(stack_ fun slot ->
                            Context.slot_type scope slot)
                          scope.Context.level
                          (Eval.instantiate e.core codomain argument)
                          (Eval.apply e.core field argument)
                          (Eval.apply e.core target argument) [@nontail]
                      in
                      let split =
                        match Eval.force e.core input with
                        | Term.VDef (data, spine)
                          when (not binder.Term.irrelevant)
                               && (Session.builtin e "NATURAL" = Some data
                                  || replay_cells e data) ->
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
                          check_at ctx (Term.VLit (Term.Nat 0));
                          let successor =
                            Term.VCon
                              ( e.core.nat_suc,
                                [
                                  {
                                    Term.operand_raw =
                                      Term.VRigid (ctx.level, []);
                                  };
                                ] )
                          in
                          check_at
                            (Session.bind e ctx "" binder input)
                            successor
                      | Some (data, spine, branches)
                        when replay_cells e data
                             && (Term.datatype_info e.core data).Term.indices
                                = 0 ->
                          compare_cells e ctx head data spine branches check_at
                      | _ -> (
                          match
                            outer_natural e ctx (ctx.level - later)
                              auxiliaries.(index)
                          with
                          | None -> typed ()
                          | Some slot ->
                              refine_natural e ctx slot (fun inner value ->
                                  compare_refined e head auxiliaries.(index)
                                    (ctx.level + 1) slot inner value binder
                                    input domain field target)))
                  | _ -> Unify.equate e.core ctx.level field target)
              | None, Some _ -> (
                  let compare_path (scope : Session.ctx) field target =
                    let fresh = Term.VRigid (scope.Context.level, []) in
                    Unify.equate e.core (scope.level + 1)
                      (Eval.apply e.core field fresh)
                      (Eval.apply e.core target fresh)
                  in
                  (* Replay only a complete split on a natural before the
                     outer path. Compare the entire inner path in each
                     branch, keeping its interval fresh even under suc. *)
                  match
                    outer_split ~complete:true e ctx (ctx.level - later)
                      auxiliaries.(index)
                  with
                  | None -> compare_path ctx field target
                  | Some (slot, count) ->
                      refine_cases e ctx slot count (fun inner _ ->
                          compare_path inner
                            (Session.refresh e inner field)
                            (Session.refresh e inner target)))
            with Term.Mismatch ->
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
        match Eval.force e.Session.core type_ with
        | Term.VPi (_, domain, closure) -> (
            match refutation e (size + 1) size domain with
            | Some tree -> Some (Term.Bind tree)
            | None ->
                Option.map
                  (fun tree -> Term.Bind tree)
                  (open_ (size + 1)
                     (Eval.instantiate e.core closure (Term.VRigid (size, []))))
            )
        | _ -> None
      in
      match infer with
      | Some infer -> Session.install e auxiliary (infer ())
      | None when not (Options.infer_absurd_clauses e.options) ->
          Session.fail e head message
      | None -> (
          match open_ 0 (Term.global e.core auxiliary).Term.type_value with
          | Some tree -> Session.install e auxiliary tree
          | None -> Session.fail e head message))
    missing
