(* Reuse the checked syntax for a first field indexed by a record value.
   Expanding that value can duplicate an entire hierarchy of projections. *)
let compact_record e term value =
  e.Session.core.operand_capture = None
  && (not (Core.rewriting_active e.core))
  &&
  match Core.observed e.Session.core value with
  | Core.VDef (id, spine)
    when List.exists
           (function
             | Core.EApp { Core.operand_raw = Core.VCon (_, _ :: _) } -> true
             | _ -> false)
           spine -> (
      match Core.spine_view [] term with
      | Core.Def head, _ when head = id ->
          Option.fold ~none:false
            ~some:(fun info -> info.Core.record)
            (Session.datatype_of e id)
      | _ -> false)
  | _ -> false

let rec mentions_global id = function
  | Core.Def other | Core.Con other -> other = id
  | Core.Var _ | Core.Meta _ | Core.Lit _ -> false
  | Core.Lam (_, body) -> mentions_global id body
  | Core.Pi (_, domain, body) ->
      mentions_global id domain || mentions_global id body
  | Core.App (fn, argument) ->
      mentions_global id fn || mentions_global id argument
  | Core.Proj (record, _, _) -> mentions_global id record
  | Core.Sort (Core.Universe level | Core.Proposition level | Core.Strict level)
    ->
      mentions_global id level
  | Core.Sort
      ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
      | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
      false

(* Before its last field a record may only open a module, name one, and give
   a simple definition: one clause that matches nothing, with a body and
   without local definitions. Upstream binds these by let in the type of
   the constructor, and a let takes nothing else. *)
let rec before_field e (list : Parse.declaration list) =
  let simple (clause : Parse.clause) =
    clause.withs = [] && clause.rewrites = [] && clause.using_ = []
    && clause.with_patterns = [] && clause.where_ = None && clause.rhs <> None
  in
  let rec variable (atom : Parse.expr) =
    match atom.form with
    | Parse.Underscore -> true
    | Parse.Ident -> (
        atom.first = atom.last
        &&
        match Scope.find e.Session.scope (Session.text e atom.first) with
        | Some { entity = Session.Constructors _ | Session.Synonym _; _ } ->
            false
        | _ -> true)
    (* Preserve implicit and instance lambdas, checking the binder inside. *)
    | Parse.Braces inner | Parse.Double_braces inner -> variable inner
    | _ -> false
  in
  let defines (clause : Parse.clause) =
    match clause.lhs.form with
    | Parse.Ident -> clause.lhs.first = clause.lhs.last
    | _ -> false
  in
  let applies name (clause : Parse.clause) =
    match clause.lhs.form with
    | Parse.Raw_app
        ({ form = Parse.Paren ({ form = Parse.Ident; _ } as head); _ } :: args)
      ->
        head.first = head.last
        && String.equal (Session.text e head.first) (Session.text e name)
        && List.for_all variable args
    | Parse.Raw_app atoms -> List.for_all variable atoms
    | _ -> defines clause
  in
  match list with
  | [] -> ()
  | {
      decl =
        Parse.Open _ | Parse.Module_alias _ | Parse.Fixity _ | Parse.Syntax _;
      _;
    }
    :: rest ->
      before_field e rest
  | { decl = Parse.Block ((Parse.Private | Parse.Instance_block), inner); _ }
    :: rest ->
      before_field e inner;
      before_field e rest
  | { decl = Parse.Signature { names = [ name ]; _ }; _ }
    :: { decl = Parse.Clause clause; _ }
    :: rest
    when simple clause && applies name clause ->
      before_field e rest
  | { decl = Parse.Clause clause; _ } :: rest
    when simple clause && defines clause ->
      before_field e rest
  | declaration :: _ ->
      Session.fail e declaration.token
        "this declaration cannot stand before the last field of a record"

(* [body] elaborates the declarations that follow the fields: the body of the
   record's module, in a context and with the fields put in scope by
   [prepare], and answers what that body exports. [between] elaborates
   declarations that stand before a field, for the fields after them. *)
let record ~body:elaborate ~between e ctx token name params signature body =
  let id, inner =
    match (signature, Datatypes.existing_datatype e name) with
    | Some signature, None ->
        let id =
          Datatypes.data_header e ctx token name params signature
            ~is_record:true
        in
        (id, Datatypes.reopen_parameters e ctx id params token)
    | Some _, Some id when List.mem id e.Session.headers ->
        e.headers <- List.filter (fun other -> other <> id) e.headers;
        (id, Datatypes.reopen_parameters e ctx id params token)
    | Some _, Some _ ->
        Session.fail e name ("duplicate definition of " ^ Session.text e name)
    | None, Some id ->
        Datatypes.untyped_parameters e params;
        (id, Datatypes.reopen_parameters e ctx id params token)
    | None, None ->
        Session.fail e name
          ("the record " ^ Session.text e name ^ " has no signature")
  in
  match body with
  | None ->
      (* A signature alone: the fields must follow in this block. *)
      if not (Session.is_pending e id) then e.pending <- (id, name) :: e.pending
  | Some body ->
      e.pending <- List.filter (fun (other, _) -> other <> id) e.pending;
      let info = Option.get (Session.datatype_of e id) in
      if not info.Core.record then
        Session.fail e name "a datatype cannot be defined as a record";
      let outer_fixities = e.fixities and outer_notations = e.field_notations in
      let record_fixities =
        Session.declared_fixities e (Scope.no_names ()) body
      in
      let field_fixity spelling =
        match Session.Names.find_opt spelling record_fixities with
        | None -> Mixfix.default_fixity
        | Some fixity -> fixity
      in
      e.fixities <-
        Session.Names.fold Session.Names.add record_fixities outer_fixities;
      let sort = Datatypes.data_sort e inner id in
      (* With Prop disabled, [Set] is the bottom ordinary sort. Agda's
         [leqSort] compares an open sort to it by equality. *)
      let fixes_open_sort =
        match sort with
        | Core.VUniverse (Core.VLevel (0, [])) -> not (Options.prop e.options)
        | _ -> false
      in
      let constructor_info = ref None in
      let eta = ref None in
      let pattern = ref false in
      let inductive = ref false in
      let coinductive = ref false in
      let fields = ref [] in
      let overlapping = ref [] in
      let instances = ref [] in
      let fielded = ref inner in
      let sorts = ref [] in
      let rest = ref [] in
      (* A declaration before a field is elaborated twice. Here it is known
         to the fields that follow, over the fields so far as variables and
         without being exported; with the rest of the body it is elaborated
         again over a value of the record, as what the module holds. *)
      let last_field =
        List.fold_left
          (fun (index, last) (declaration : Parse.declaration) ->
            ( index + 1,
              match declaration.decl with
              | Parse.Block (Parse.Field, _) -> index
              | _ -> last ))
          (0, -1) body
        |> snd
      in
      let scope = e.scope and exports = e.exports in
      let declared = e.declared and defined = e.defined in
      let before = ref [] in
      let elaborate_pending () =
        match List.rev !before with
        | [] -> ()
        | declarations ->
            before := [];
            before_field e declarations;
            between !fielded declarations
      in
      List.iteri
        (fun index (declaration : Parse.declaration) ->
          match declaration.decl with
          (* Only [instance constructor c] is a record directive. Keep
             other instance blocks intact for the record module. *)
          | Parse.Block
              ( Parse.Instance_block,
                [ { decl = Parse.Record_constructor constructor; _ } ] ) ->
              constructor_info := Some (constructor, true)
          | Parse.Record_constructor constructor ->
              constructor_info := Some (constructor, false)
          | Parse.Record_directive directive -> (
              match Session.text e directive with
              | ("eta-equality" | "no-eta-equality") as spelling ->
                  if !eta = None then eta := Some (spelling = "eta-equality")
              | "inductive" -> inductive := true
              | "pattern" -> pattern := true
              | "coinductive" -> coinductive := true
              | other ->
                  Session.unsupported e directive ("record directive " ^ other))
          | Parse.Block (Parse.Field, signatures) ->
              elaborate_pending ();
              (* [overlap {{x}} : A]: instance fields whose candidates may
                 overlap. *)
              let signatures =
                List.concat_map
                  (fun (field : Parse.declaration) ->
                    match field.decl with
                    (* The block makes the projection an instance. The
                       signature independently chooses whether constructor
                       application searches for the field as well. *)
                    | Parse.Block (Parse.Instance_block, inner) ->
                        List.map
                          (fun (inner : Parse.declaration) ->
                            (match inner.decl with
                            | Parse.Signature
                                {
                                  names;
                                  visibility = Parse.Explicit | Parse.Instance;
                                  _;
                                } ->
                                List.iter
                                  (fun name ->
                                    instances :=
                                      Session.text e name :: !instances)
                                  names
                            | _ ->
                                Session.fail e inner.token
                                  "expected an explicit or instance field \
                                   signature");
                            inner)
                          inner
                    | Parse.Block (Parse.Overlap, inner) ->
                        List.map
                          (fun (inner : Parse.declaration) ->
                            (match inner.decl with
                            | Parse.Signature
                                { names; visibility = Parse.Instance; _ } ->
                                List.iter
                                  (fun name ->
                                    overlapping :=
                                      Session.text e name :: !overlapping)
                                  names
                            | _ ->
                                Session.fail e inner.token
                                  "only instance fields can overlap");
                            inner)
                          inner
                    | _ -> [ field ])
                  signatures
              in
              List.iter
                (fun (field : Parse.declaration) ->
                  match field.decl with
                  | Parse.Signature
                      { names; type_; irrelevant; visibility; erasure; tactic }
                    ->
                      List.iter
                        (fun field_name ->
                          let spelling = Session.text e field_name in
                          if Context.lookup !fielded spelling >= 0 then
                            Session.fail e field_name
                              ("duplicate definition of " ^ spelling
                             ^ ": it is a variable bound here");
                          Session.fresh e field_name spelling Session.Field;
                          let mark = Core.meta_count e.core in
                          (* The field's tactic solves the argument of the
                             constructor when it is omitted. *)
                          let tactic =
                            Option.map
                              (fun (tactic : Parse.expr) ->
                                Expression.check e !fielded tactic
                                  (Session.eval e !fielded
                                     (Quotation.tactic_type e tactic.first)))
                              (Metas.hidden_tactic e
                                 (Operators.visibility_of visibility)
                                 tactic)
                          in
                          (* A generalizable variable in a field's type is a
                             hidden argument of that field. *)
                          let term, field_sort =
                            match
                              Generalization.signature ~sorts:true
                                ~compile_time:
                                  (not (Options.without_k e.options))
                                e !fielded type_
                            with
                            | term, sort, 0 -> (term, sort)
                            | term, _, _ -> (
                                try (term, Kernel.core_sort e !fielded term)
                                with Kernel.Ill_typed reason ->
                                  Session.fail e field_name
                                    ("the type of this field is not \
                                      well-formed after generalization: "
                                   ^ reason))
                          in
                          (* Upstream checks the universe while it checks
                             the field's type, so the check may solve
                             levels. *)
                          Core.solve_sort_leq
                            ~open_sort:(fun meta ->
                              (not fixes_open_sort)
                              && Sizes.open_sort_level e ~first:mark meta)
                            e.core !fielded.Context.level field_sort sort;
                          Metas.finish_declaration e mark;
                          let spelling = Session.text e field_name in
                          (* A field in Prop is irrelevant: all its values are
                             equal, so its projection is the erased value. *)
                          let irrelevant =
                            irrelevant
                            ||
                            match field_sort with
                            | Core.VProposition _ | Core.VProposition_omega _ ->
                                true
                            | _ -> false
                          in
                          let binder =
                            {
                              Core.name = spelling;
                              Core.visibility =
                                Operators.visibility_of visibility;
                              Core.irrelevant;
                              Core.erased = Option.is_some erasure;
                              Core.tactic;
                              Core.transport_levels = Core.Unknown_levels;
                            }
                          in
                          Metas.refuse_tactic_binder e field_name binder;
                          fields := (spelling, binder, term) :: !fields;
                          sorts :=
                            ( field_sort,
                              !fielded.Context.level,
                              !fielded.Context.env )
                            :: !sorts;
                          (fielded :=
                             let value = Session.eval e !fielded term in
                             let written =
                               if
                                 !fielded.level = inner.level
                                 && compact_record e term value
                               then Some term
                               else None
                             in
                             Context.bind ?written e.core !fielded spelling
                               binder value);
                          if String.contains spelling '_' then
                            Option.iter
                              (fun notation ->
                                e.field_notations <-
                                  (!fielded.Context.telescope, notation)
                                  :: e.field_notations)
                              (Mixfix.notation spelling (field_fixity spelling)))
                        names
                  | _ -> Session.fail e field.token "expected a field signature")
                signatures
          | Parse.Fixity _ | Parse.Pragma -> ()
          | _ ->
              if index < last_field then before := declaration :: !before;
              rest := declaration :: !rest)
        body;
      e.scope <- scope;
      e.exports <- exports;
      e.declared <- declared;
      e.defined <- defined;
      e.field_notations <- outer_notations;
      let fields = List.rev !fields in
      List.iter
        (fun (field_sort, level, env) ->
          let fits =
            match (sort, field_sort) with
            (* A size field fits in any record (Agda's [fitsIn]). *)
            | _, Core.VSize_universe -> true
            (* Setω bounds every finite Set level, including levels
               computed from fields. Compare in the field's own context
               so the sort family and any omega index are still checked. *)
            | Core.VOmega _, _ -> Core.sort_leq e.core level field_sort sort
            | ( _,
                ( Core.VUniverse (Core.VLevel (_, []))
                | Core.VProposition (Core.VLevel (_, []))
                | Core.VOmega _ | Core.VStrict_omega _
                | Core.VProposition_omega _ | Core.VInterval_universe
                | Core.VLevel_universe ) ) ->
                Core.sort_leq e.core inner.level field_sort sort
            | _ -> (
                let term = Core.quote e.core level (Core.VSort field_sort) in
                if Core.free_in_prefix (level - inner.Context.level) term then
                  Session.fail e token
                    "a field's universe cannot depend on earlier fields";
                (* The extra entries are never read, so reuse the existing
                   environment to interpret the outer indices. *)
                match Core.eval e.core env term with
                | Core.VSort strengthened ->
                    Core.sort_leq e.core inner.level strengthened sort
                | _ -> raise (Core.Internal "field sort"))
          in
          if not fits then
            Session.fail e token
              "a field does not fit in the universe of its record")
        !sorts;
      (* Constructor: fields → R params. *)
      let count = List.length fields in
      let target =
        let rec apply term slot =
          if slot = inner.level then term
          else
            apply
              (Core.App (term, Core.Var (inner.level + count - 1 - slot)))
              (slot + 1)
        in
        apply (Core.Def id) 0
      in
      let constructor_type =
        List.fold_right
          (fun (_, binder, term) body -> Core.Pi (binder, term, body))
          fields target
      in
      let closed = Context.close_hidden inner constructor_type in
      let display =
        match !constructor_info with
        | Some (constructor, _) -> Session.text e constructor
        | None -> Session.text e name ^ ".constructor"
      in
      let constructor =
        Core.add_global e.core
          ~name:(Session.qualified e display)
          ~type_:closed
          ~type_value:(Core.eval e.core [] closed)
          (Core.Constructor
             {
               Core.datatype = id;
               Core.ordinal = 0;
               Core.parameters = inner.level;
               Core.fields = count;
               Core.index_fields = None;
             })
      in
      if e.root then e.session.definitions <- e.session.definitions + 1;
      info.constructors <- [| constructor |];
      if e.compile_time > 0 then
        Session.Ids.replace e.session.erased constructor ();
      (* Projections. *)
      let record_type =
        let rec apply value slot =
          if slot = inner.level then value
          else
            apply
              (Core.apply e.core value
                 (Context.slot_value e.Session.core inner slot))
              (slot + 1)
        in
        apply (Core.eval e.core [] (Core.Def id)) 0
      in
      let with_record =
        Session.bind e inner "" (Core.explicit "r") record_type
      in
      let record_value = Core.VRigid (inner.level, []) in
      let projections = Array.make count 0 in
      let transport_parameters =
        if
          Options.cubical_compatible e.options
          && (not !coinductive) && inner.level > 0
          && (match sort with Core.VUniverse _ -> true | _ -> false)
          && List.for_all
               (function Core.VUniverse _, _, _ -> true | _ -> false)
               !sorts
          && List.for_all
               (fun (_, (b : Core.binder), _) ->
                 not (b.Core.irrelevant || b.erased))
               fields
        then Array.make count Core.Needs_filler
        else [||]
      in
      let field_sorts =
        if Array.length transport_parameters = 0 then [||]
        else Array.of_list !sorts
      in
      let projection_env = ref inner.env in
      let space = ref (Scope.empty ()) in
      List.iteri
        (fun index (spelling, (binder : Core.binder), term) ->
          let field_type = Core.eval e.core !projection_env term in
          let field_term =
            if
              index = 0
              && compact_record e term field_type
              && Array.length transport_parameters = 0
            then
              Quotation.map_variables ~lambda_annotations:true e.core
                (fun n i -> Core.Var (n + i + 1))
                term
            else Session.quote e with_record field_type
          in
          (match field_term with
          | Core.App (Core.Var slot, Core.Proj (Core.Var 0, 0, first))
            when index = 1
                 && first = projections.(0)
                 && slot > 0 && slot <= inner.level
                 && Array.length transport_parameters > 0 -> (
              let position = inner.level - slot in
              match (transport_parameters.(0), field_sorts.(count - 1)) with
              | Core.Type_parameter _, (Core.VUniverse level, _, _) ->
                  transport_parameters.(index) <-
                    Core.Family_parameter
                      { position; first_level = Session.quote e inner level }
              | _ ->
                  transport_parameters.(index) <- Core.Type_parameter position)
          | Core.Var slot
          | Core.App (Core.Var slot, Core.Proj (Core.Var 0, _, _))
            when slot > 0 && slot <= inner.level
                 && Array.length transport_parameters > 0 ->
              transport_parameters.(index) <-
                Core.Type_parameter (inner.level - slot)
          | Core.Pi _
            when !eta = Some false && (not !pattern)
                 && Array.length transport_parameters > 0
                 && not (Core.free_in 0 field_term) -> (
              match field_sorts.(count - index - 1) with
              | Core.VUniverse level, _, _ ->
                  let level = Session.quote e with_record level in
                  transport_parameters.(index) <-
                    Core.Function_field { level; domain = field_term }
              | _ -> ())
          | (Core.App _ | Core.Proj _ | Core.Pi _)
            when Array.length transport_parameters > 0
                 && not (Core.free_in 0 field_term) -> (
              match field_sorts.(count - index - 1) with
              | Core.VUniverse level, _, _ ->
                  let level = Session.quote e with_record level in
                  transport_parameters.(index) <-
                    Core.Independent_field { level; domain = field_term }
              | _ -> ())
          | _ -> ());
          let closed =
            Context.close_hidden inner
              (Core.Pi
                 ( Core.explicit "r",
                   Session.quote e inner record_type,
                   field_term ))
          in
          let projection =
            Core.add_global e.core
              ~name:(Session.qualified e (Session.text e name ^ "." ^ spelling))
              ~type_:closed
              ~type_value:(Core.eval e.core [] closed)
              (Core.Function
                 { Core.tree = None; Core.constant = None; Core.builtin = None })
          in
          if e.root then e.session.definitions <- e.session.definitions + 1;
          Session.note_declaration e
            ~module_name:(Session.qualified e (Session.text e name))
            spelling projection;
          (Core.global e.core projection).Core.declared_fixity <-
            Option.map Session.reflected_fixity
              (Session.Names.find_opt spelling record_fixities);
          projections.(index) <- projection;
          (* Proper projections retain their status even when projection-like
             optimisation is disabled. Irrelevant projections keep parameters. *)
          if not binder.Core.irrelevant then
            (Core.global e.core projection).Core.projection_status <-
              Core.Projection_at inner.level;
          if List.mem spelling !instances then
            Session.Ids.replace e.session.instance_projections projection ();
          if List.mem spelling !overlapping then
            Session.Ids.replace e.session.overlap projection
              Session.Field_overlap;
          Session.Ids.replace e.session.fields projection (id, index);
          Session.Ids.replace e.session.field_names projection ();
          (* The projection of a field in Prop is a proof, so it can be used
             wherever its type can. *)
          if
            binder.irrelevant
            && not (Session.proposition e with_record field_type)
          then Session.Ids.replace e.session.irrelevant projection ();
          (* The projection of an erased field is an erased definition. *)
          if binder.erased || e.compile_time > 0 then
            Session.Ids.replace e.session.erased projection ();
          let rec wrap count tree =
            if count = 0 then tree else wrap (count - 1) (Core.Bind tree)
          in
          Session.install e projection
            (wrap (inner.level + 1)
               (Core.Body (Core.Proj (Core.Var 0, index, projection))));
          projection_env :=
            {
              Core.operand_raw =
                Core.project e.core record_value index projection;
            }
            :: !projection_env;
          space :=
            Scope.add !space spelling
              (Scope.entry
                 (Session.global_entity projection ctx.Context.level
                    (inner.level + 1 - ctx.level))
                 (field_fixity spelling)))
        fields;
      info.projections <- projections;
      info.transport_parameters <- transport_parameters;
      info.irrelevant <-
        Array.of_list
          (List.map
             (fun (_, (binder : Core.binder), _) -> binder.Core.irrelevant)
             fields);
      (* A coinductive record is declared recursive as well. *)
      Positivity.complete
        ~inductive:(!inductive || !coinductive)
        ~eta_policy:
          (if !coinductive || !eta <> None then Session.Fixed_eta
           else if !pattern then Session.Infer_eta_with_pattern
           else Session.Infer_eta)
        e token [| token |] id;
      let recursive =
        List.exists (fun (_, _, term) -> mentions_global id term) fields
      in
      (* Until the group's positivity check determines guardedness, keep
         eta off for direct recursion.
         A coinductive record has no eta: Agda ignores [eta-equality] on it
         with a warning, as expanding an infinite value need not stop. Only
         an ETA pragma turns eta on. No clause can match on it. *)
      info.eta <-
        (match !eta with
        | _ when !coinductive -> false
        | Some eta -> eta
        | None -> not recursive);
      if !coinductive then Session.Ids.replace e.session.coinductive id ();
      if !coinductive && !eta = Some false then
        Session.Ids.replace e.session.eta_refused id ();
      (* The positivity check handles automatic eta once all recursive
         paths are known. *)
      if !coinductive || (!eta = Some false && not !pattern) then
        Session.Ids.replace e.session.unmatchable id ();
      if !inductive || recursive then
        Session.Ids.replace e.session.inductive_records id ();
      info.defined <- true;
      (let own, others =
         List.partition (fun (other, _, _) -> other = id) e.deferred
       in
       e.deferred <- others;
       if own <> [] then
         Metas.finish_declaration e (Core.meta_count e.core)
           ~also:(List.map (fun (_, first, last) -> (first, last)) own));
      (* What follows the fields is the rest of the record's module. It is
         elaborated over the parameters, hidden as they are for a projection,
         and one value of the record; a field there is the projection of that
         value. *)
      (match List.rev !rest with
      | [] -> ()
      | declarations ->
          let hidden =
            {
              inner with
              Context.binders = List.map Context.hide_parameter inner.binders;
            }
          in
          let over = Session.bind e hidden "" (Core.explicit "r") record_type in
          let prepare () =
            List.iteri
              (fun index (spelling, _, _) ->
                e.scope <-
                  Scope.add e.scope spelling
                    (Scope.entry
                       (Session.global_entity projections.(index)
                          over.Context.level 0)
                       (field_fixity spelling)))
              fields
          in
          let field_record = e.field_record in
          e.field_record <- Some (id, inner.level);
          let contents =
            elaborate over ~prepare (Session.text e name) declarations
          in
          e.field_record <- field_record;
          Scope.fold_names contents () (fun spelling entry () ->
              space := Scope.add !space spelling entry);
          Scope.fold_modules contents () (fun spelling inner () ->
              space := Scope.add_module !space [ spelling ] inner));
      (* The constructor's name is in scope after the record, not inside it. *)
      (match !constructor_info with
      | Some (named, instance_constructor) ->
          Session.fresh e named (Session.text e named) Session.Constructor;
          Session.declare e (Session.text e named)
            (Session.plain_constructors [ constructor ]);
          if instance_constructor then Instances.register e named constructor
      | None -> ());
      e.fixities <- outer_fixities;
      (* [R.constructor] names the constructor, named or not. The keyword
         cannot be written unqualified, so only the qualified name reaches
         it. *)
      space :=
        Scope.add !space "constructor"
          (Scope.entry
             (Session.plain_constructors [ constructor ])
             Mixfix.default_fixity);
      let space = Scope.name_module !space (Session.text e name) in
      let space =
        Scope.identify space (Session.qualified e (Session.text e name))
      in
      e.scope <- Scope.add_module e.scope [ Session.text e name ] space;
      if not e.private_ then
        e.exports <- Scope.add_module e.exports [ Session.text e name ] space;
      Positivity.close e
