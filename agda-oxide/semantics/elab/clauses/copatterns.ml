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
let refute_missing e head missing =
  List.iter
    (fun (auxiliary, message, infer) ->
      let rec open_ ctx type_ =
        match Eval.force e.Session.core type_ with
        | Term.VPi (binder, domain, closure) -> (
            match empty_input e ctx domain with
            | Some tree -> Some (Term.Bind tree)
            | None ->
                Option.map
                  (fun tree -> Term.Bind tree)
                  (open_
                     (Session.bind e ctx "" binder domain)
                     (Eval.instantiate e.core closure
                        (Term.VRigid (ctx.level, [])))))
        | _ -> None
      in
      match infer with
      | Some infer -> Session.install e auxiliary (infer ())
      | None when not (Options.infer_absurd_clauses e.options) ->
          Session.fail e head message
      | None -> (
          match
            open_ (Context.empty ())
              (Term.global e.core auxiliary).Term.type_value
          with
          | Some tree -> Session.install e auxiliary tree
          | None -> Session.fail e head message))
    missing

let projected, branch_fields, nested_branches, mixed_branches =
  Copatterns_mixed_heads.
    (projected, branch_fields, nested_branches, mixed_branches)

let hidden_pattern (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Leaf atom -> (
      let #(_, form) = Patterns.argument_form atom in
      match form with
      | Parse.Braces _ | Parse.Double_braces _ -> true
      | _ -> false)
  | _ -> false

(* Match the written prefix against the function telescope only. Read
   visibility and labels without elaborating constructor patterns twice.
   As in [argument_pattern], only a bare name can be a hidden pun. *)
let remaining_prefix e arity binders before =
  let shape tree =
    let hidden modifier visibility (inner : Parse.expr) =
      let label =
        match inner.form with
        | Parse.Named (name, _) -> Some (Session.text e name)
        | Parse.Ident
          when modifier = `Plain && inner.first = inner.last
               && Options.hidden_argument_puns e.Session.options ->
            Some (Session.text e inner.first)
        | _ -> None
      in
      (visibility, label)
    in
    match tree with
    | Mixfix.Leaf atom -> (
        let #(modifier, form) = Patterns.argument_form atom in
        match form with
        | Parse.Braces inner -> hidden modifier Term.Implicit inner
        | Parse.Double_braces inner -> hidden modifier Term.Instance inner
        | _ -> (Term.Explicit, None))
    | _ -> (Term.Explicit, None)
  in
  let rec align count (binders : Term.binder list) patterns =
    match patterns with
    | [] -> count
    | tree :: rest ->
        let visibility, argument = shape tree in
        let origin = Operators.tree_token e tree in
        let rec seek count (binders : Term.binder list) =
          Term.tick e.core;
          match binders with
          | binder :: tail
            when Patterns.matches_argument binder visibility argument ->
              align (count - 1) tail rest
          | binder :: tail when binder.Term.visibility <> Term.Explicit ->
              seek (count - 1) tail
          | _ ->
              Session.fail e origin
                "unexpected hidden argument pattern before projection"
        in
        seek count binders
  in
  align arity (List.rev (Context.take arity binders)) before

(* The field's first hidden pattern must not match a hidden argument
   of the function, even when their labels coincide. The context lists
   the function's final binders first. Prepend their wildcards in reverse
   order, stopping before the enclosing module's parameters. *)
let separate_hidden e token arity binders after =
  let wildcard : Parse.expr =
    { first = token; last = token; form = Parse.Underscore }
  in
  let rec insert remaining (binders : Term.binder list) patterns =
    match binders with
    | binder :: rest
      when remaining > 0 && binder.Term.visibility <> Term.Explicit ->
        Term.tick e.Session.core;
        let form =
          if binder.visibility = Term.Instance then Parse.Double_braces wildcard
          else Parse.Braces wildcard
        in
        insert (remaining - 1) rest
          (Mixfix.Leaf { wildcard with form } :: patterns)
    | _ -> patterns
  in
  insert arity binders after

(* Take the innermost projection off a clause head: [π (f p̄) q̄] becomes the
   head [g p̄ q̄] of a clause of the function [g] that defines the field [π]
   of [f]. Projections around it stay in place and are taken off when [g] is
   defined in its turn. *)
let rec peel = function
  | Patterns.Lhs_field (Patterns.Lhs_name (_, head, before), field, token, after)
    ->
      Some
        ( field,
          token.first,
          before,
          after,
          fun name suffix -> Patterns.Lhs_name (name, head, before @ suffix) )
  | Patterns.Lhs_field (inner, field, token, after) ->
      Option.map
        (fun (first, first_token, before, innermost, rebuild) ->
          ( first,
            first_token,
            before,
            innermost,
            fun name suffix ->
              Patterns.Lhs_field (rebuild name suffix, field, token, after) ))
        (peel inner)
  | Patterns.Lhs_name _ | Patterns.Lhs_ellipsis -> None

let rec open_result e (ctx : Session.ctx) type_ =
  match Eval.force e.Session.core type_ with
  | Term.VPi (binder, domain, closure) ->
      let variable = Term.VRigid (ctx.level, []) in
      open_result e
        (Session.bind e ctx "" binder domain)
        (Eval.instantiate e.core closure variable)
  | result -> (ctx, result)

(* Split the clauses of [id] by the field they define, declare a function for
   each field, and make [id] the constructor applied to those functions. The
   parts come back in the order their fields are first given. *)
let plan ~path_field (e : Session.state) (ctx : Session.ctx) id name head
    (clauses : (int * Parse.clause * Patterns.lhs) list) =
  let target = ref (Term.global e.core id).Term.type_value in
  for slot = 0 to ctx.level - 1 do
    target :=
      Session.instantiate_pi e !target (Context.slot_value e.core ctx slot)
  done;
  (* Each interval pattern opens a path before the projection selects a
     field. Retain both faces of each dimension for the completed body. *)
  let rec open_paths (inner : Session.ctx) result boundaries =
    let inner, result = open_result e inner result in
    match Session.path_type e result with
    | None -> (inner, result, boundaries)
    | Some (_, family, x, y) ->
        Term.tick e.core;
        let interval = Session.interval_type e head in
        open_paths
          (Session.bind e inner "" (Term.explicit "") interval)
          (Eval.apply e.core family (Term.VRigid (inner.level, [])))
          ((inner, family, x, y) :: boundaries)
  in
  let inner, result, boundaries = open_paths ctx !target [] in
  let not_a_record () =
    Session.fail e head
      (Printf.sprintf
         "%s cannot be defined by projections: its result type %s is not a \
          record type"
         name
         (Session.show e inner result))
  in
  let data, info, spine =
    match result with
    | Term.VDef (data, spine) -> (
        match Session.datatype_of e data with
        | Some info when info.Term.record && info.defined -> (data, info, spine)
        | _ -> not_a_record ())
    | _ -> not_a_record ()
  in
  let lazy_ =
    (not info.Term.eta) || Session.Ids.mem e.session.coinductive data
  in

  (* A record that clauses can match on without eta could then tell a
     value by copatterns from its constructor. *)
  if lazy_ && not (Session.Ids.mem e.session.unmatchable data) then
    Session.fail e head
      (Printf.sprintf "Copattern matching is disabled for record %s"
         (Term.short_name (Term.global e.core data).Term.name));
  let arity = inner.level - ctx.level in
  let explicit =
    List.length
      (List.filter
         (fun (binder : Term.binder) -> binder.visibility = Term.Explicit)
         (Context.take arity inner.binders))
  in
  let ends_hidden =
    match inner.binders with
    | binder :: _ when arity > 0 -> binder.visibility <> Term.Explicit
    | _ -> false
  in
  let count = Array.length info.projections in
  let field_name index =
    Term.short_name (Term.global e.core info.projections.(index)).Term.name
  in
  let auxiliary_name index = name ^ "-" ^ field_name index in
  let groups = Array.make count [] in
  let first = Array.make count (-1) in
  let last = Array.make count (-1) in
  let tokens = Array.make count head in
  let current = ref (-1) in
  List.iteri
    (fun position ((token, clause, lhs) as entry) ->
      match lhs with
      | Patterns.Lhs_ellipsis ->
          if !current < 0 then
            Session.fail e token "an ellipsis needs a preceding with clause";
          groups.(!current) <- entry :: groups.(!current);
          last.(!current) <- position
      | _ -> (
          match peel lhs with
          | None ->
              Session.unsupported e token
                (Printf.sprintf
                   "clauses of %s both with and without a projection" name)
          | Some (candidates, field_token, before, after, rebuild) ->
              (* An overloaded projection stands for the field of the record
                 being defined, as in Agda's [disambiguateProjection]. *)
              let index =
                match
                  List.find_map
                    (fun field ->
                      match Session.Ids.find_opt e.session.fields field with
                      | Some (record, index) when record = data -> Some index
                      | _ -> None)
                    candidates
                with
                | Some index -> index
                | None ->
                    Session.fail e field_token
                      (Printf.sprintf "%s is not a field of the record type %s"
                         (Term.short_name
                            (Term.global e.core (List.hd candidates)).Term.name)
                         (Session.show e inner result))
              in
              let given =
                List.length
                  (List.filter
                     (fun pattern -> not (hidden_pattern pattern))
                     before)
              in
              if given <> explicit then
                Session.fail e field_token
                  (Printf.sprintf
                     "the projection %s applies to %s after its %d explicit \
                      arguments, but %d are matched here"
                     (field_name index) name explicit given);
              let after =
                match after with
                | pattern :: _ when hidden_pattern pattern && ends_hidden ->
                    let remaining =
                      if List.length before = explicit then arity
                      else remaining_prefix e arity inner.binders before
                    in
                    separate_hidden e field_token remaining inner.binders after
                | _ -> after
              in
              if first.(index) < 0 then (
                first.(index) <- position;
                tokens.(index) <- field_token);
              last.(index) <- position;
              current := index;
              groups.(index) <-
                (token, clause, rebuild (auxiliary_name index) after)
                :: groups.(index)))
    clauses;
  (* Only omitted clauses need the constructor binders. Supplied fields
     are checked against their instantiated projection types below. *)
  let parameters =
    Context.take info.parameters (Session.arguments_of_spine e spine)
  in
  let instance_fields = Array.make count false in
  let missing =
    if Array.for_all (function [] -> false | _ -> true) groups then []
    else
      let tactic_fields = Array.make count false in
      let rec fields index type_ =
        match Eval.force e.core type_ with
        | Term.VPi (binder, _, closure) when index < count ->
            instance_fields.(index) <- binder.visibility = Term.Instance;
            tactic_fields.(index) <- Option.is_some binder.tactic;
            fields (index + 1)
              (Eval.instantiate e.core closure (Term.VRigid (index, [])))
        | _ -> ()
      in
      fields 0
        (List.fold_left (Session.instantiate_pi e)
           (Term.global e.core info.constructors.(0)).Term.type_value parameters);
      (* Instance search supplies omitted instance fields. Other omissions
         may be covered by an empty argument after the given clauses are
         checked. See [refute_missing]. *)
      List.filter_map
        (fun index ->
          if groups.(index) = [] && not instance_fields.(index) then
            Some (index, tactic_fields.(index))
          else None)
        (List.init count Fun.id)
  in
  (* Earlier fields appear as projections of this definition. *)
  let self =
    let rec go value slot =
      if slot = inner.level then value
      else
        go
          (Eval.apply e.core value (Context.slot_value e.core inner slot))
          (slot + 1)
    in
    go (Eval.eval e.core [] (Term.Def id)) 0
  in
  let auxiliaries =
    Array.mapi
      (fun index projection ->
        let type_ =
          List.fold_left (Session.instantiate_pi e)
            (Term.global e.core projection).Term.type_value
            (parameters @ [ self ])
        in
        (* A dependent pair can duplicate proofs from earlier fields.
           Retain completed names when forming its auxiliary signatures.
           The current group and every operand still undergo readback. *)
        let quote =
          if
            count = 2 && (not lazy_)
            && e.core.call_inference = Term.Unique
            && e.core.faces.path < 0
            && (not
                  (e.core.scope.reading_line || e.core.scope.reading_endpoint))
            && e.core.scope.completed_globals > 0
          then Eval.quote_let
          else Eval.quote_signature
        in
        let auxiliary =
          Session.add_function e ctx (auxiliary_name index)
            (Context.close_above ctx.level inner
               (quote e.core inner.level type_))
        in
        if Session.Ids.mem e.session.erased projection then
          Session.Ids.replace e.session.erased auxiliary ();
        if Session.Ids.mem e.session.irrelevant projection then
          Session.Ids.replace e.session.irrelevant auxiliary ();
        (if groups.(index) = [] && instance_fields.(index) then
           let evidence =
             Instances.resolve e inner head
               ~irrelevant:(Term.irrelevant_field info index)
               type_
           in
           let rec bound count tree =
             if count = 0 then tree else bound (count - 1) (Term.Bind tree)
           in
           Session.install e auxiliary (bound inner.level (Term.Body evidence)));
        auxiliary)
      info.projections
  in
  let over term =
    let rec go term slot =
      if slot = inner.level then term
      else go (Term.App (term, Term.Var (inner.level - 1 - slot))) (slot + 1)
    in
    go term 0
  in
  (* An irrelevant field holds the one erased value, whatever its clauses
     say; they are checked all the same. *)
  let leaf =
    (* A projected path can use a sibling field at the same point,
       even after applying a field to arguments. Keep every nested
       copattern lazy so selecting one field cannot re-enter its caller. *)
    if lazy_ || path_field || boundaries <> [] then
      Term.Copattern
        {
          record = data;
          fields =
            Iarray.init count (fun index ->
                if Term.irrelevant_field info index then Term.erased
                else auxiliaries.(index));
        }
    else (
      Session.Ids.replace e.session.copattern_fields id
        ( data,
          Array.mapi
            (fun index auxiliary ->
              if Term.irrelevant_field info index then Term.erased
              else auxiliary)
            auxiliaries );
      let body = ref (Term.Con info.constructors.(0)) in
      Array.iteri
        (fun index auxiliary ->
          body :=
            Term.App
              ( !body,
                if Term.irrelevant_field info index then Term.Def Term.erased
                else over (Term.Def auxiliary) ))
        auxiliaries;
      Term.Body !body)
  in
  let rec bound count tree =
    if count = 0 then tree else bound (count - 1) (Term.Bind tree)
  in
  let source = bound inner.level leaf in
  Session.install e id source;
  (* The eager eta body above passes every binder to both auxiliaries
     in order. Keep this evidence only for visible binary records. *)
  (match leaf with
  | Term.Body _
    when count = 2 && inner.level > 0 && inner.level <= 32
         && not (Term.irrelevant_field info 0 || Term.irrelevant_field info 1)
    ->
      let global = Term.global e.core id in
      if not global.Term.sealed then
        global.call_plan <-
          Term.Pair_call
            {
              source;
              arity = inner.level;
              record = data;
              first = auxiliaries.(0);
              second = auxiliaries.(1);
            }
  | _ -> ());
  (* Agda's [inferMissingClause]: a field with a tactic that no clause
     defines is the solution its tactic finds, once the given fields are
     defined. Its earlier fields are projections of the definition. *)
  let infer index () =
    let self =
      let rec go value slot =
        if slot = inner.level then value
        else
          go
            (Eval.apply e.core value (Context.slot_value e.core inner slot))
            (slot + 1)
      in
      go (Eval.eval e.core [] (Term.Def id)) 0
    in
    let rec field position type_ =
      match Eval.force e.core type_ with
      | Term.VPi (binder, domain, closure) when position = index ->
          Metas.omitted_meta e inner head binder closure domain
      | Term.VPi (_, _, closure) ->
          field (position + 1)
            (Eval.instantiate e.core closure
               (Eval.project e.core self position info.projections.(position)))
      | _ -> raise (Term.Internal "record constructor telescope")
    in
    let body =
      field 0
        (List.fold_left (Session.instantiate_pi e)
           (Term.global e.core info.constructors.(0)).Term.type_value parameters)
    in
    let rec bound count tree =
      if count = 0 then tree else bound (count - 1) (Term.Bind tree)
    in
    bound inner.level (Term.Body body)
  in
  let missing =
    List.map
      (fun (index, tactic) ->
        ( auxiliaries.(index),
          Printf.sprintf
            "incomplete pattern matching: no clause defines the field %s of %s"
            (field_name index) name,
          if tactic then Some (infer index) else None ))
      missing
  in
  let boundaries =
    match boundaries with
    | [] -> []
    | _ ->
        let body = over (Term.Def id) in
        List.map
          (fun (outer, family, left, right) : Session.Record_boundary.t ->
            {
              outer;
              later = inner.level - outer.Context.level - 1;
              family;
              body;
              left;
              right;
              record = data;
              info;
              auxiliaries;
              by_clause = [];
            })
          boundaries
  in
  ( missing,
    boundaries,
    List.filter (fun part -> part.clauses <> [])
    @@ List.sort
         (fun left right -> Int.compare left.first right.first)
         (List.init count (fun index ->
              {
                index;
                auxiliary = auxiliaries.(index);
                name = auxiliary_name index;
                token = tokens.(index);
                irrelevant =
                  Session.Ids.mem e.session.irrelevant auxiliaries.(index);
                first = first.(index);
                last = last.(index);
                clauses = List.rev groups.(index);
              })) )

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
