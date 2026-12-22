let before_field = Records_fields.before_field

(* Reuse the checked syntax for a first field indexed by a record value.
   Expanding that value can duplicate an entire hierarchy of projections. *)
let compact_record (e : Session.state) term value =
  e.core.operand_capture = None
  && (not (Eval.rewriting_active e.core))
  &&
  match Eval.observed e.core value with
  | Term.VDef (id, spine)
    when List.exists
           (function
             | Term.EApp { Term.operand_raw } -> (
                 match Eval.observed e.core operand_raw with
                 | Term.VCon (_, _ :: _) -> true
                 | _ -> false)
             | _ -> false)
           spine -> (
      match Term.spine_view [] term with
      | Term.Def head, _ when head = id ->
          Option.fold ~none:false
            ~some:(fun info -> info.Term.record)
            (Session.datatype_of e id)
      | _ -> false)
  | _ -> false

let rec mentions_global id = function
  | Term.Def other | Term.Con other -> other = id
  | Term.Var _ | Term.Meta _ | Term.Lit _ -> false
  | Term.Lam (_, body) -> mentions_global id body
  | Term.Pi (_, domain, body) ->
      mentions_global id domain || mentions_global id body
  | Term.App (fn, argument) ->
      mentions_global id fn || mentions_global id argument
  | Term.Proj (record, _, _) -> mentions_global id record
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      mentions_global id level
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      false

(* Register each projection according to the block containing its signature.
   Constructor search independently follows the binder's visibility. *)
type registration = Ordinary | Overlap | Instance of int

(* [body] elaborates the declarations that follow the fields: the body of the
   record's module, in a context and with the fields put in scope by
   [prepare], and answers what that body exports. [between] elaborates
   declarations that stand before a field, for the fields after them. *)
let record ~body:elaborate ~between (e : Session.state) ctx token name params
    signature body =
  let id, inner =
    match (signature, Datatypes.existing_datatype e name) with
    | Some signature, None ->
        let id =
          Datatypes.data_header e ctx token name params signature
            ~is_record:true
        in
        (id, Datatypes.reopen_parameters e ctx id params token)
    | Some _, Some id when List.mem id e.headers ->
        e.headers <- List.filter (fun other -> other <> id) e.headers;
        (id, Datatypes.reopen_parameters e ctx id params token)
    | Some _, Some _ ->
        Session.fail e name ("duplicate definition of " ^ Session.text e name)
    | None, Some id ->
        Datatypes.untyped_parameters e params;
        (id, Datatypes.reopen_parameters ~separate:true e ctx id params token)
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
      if not info.Term.record then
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
        | Term.VUniverse (Term.VLevel (0, [])) -> not (Options.prop e.options)
        | _ -> false
      in
      let constructor_info = ref None in
      let eta = ref None in
      let pattern = ref false in
      let inductive = ref false in
      let coinductive = ref false in
      let fields = ref [] in
      let fielded = ref inner in
      let sorts = ref [] in
      let rest = ref [] in
      (* A declaration before a field is elaborated twice. Here it is known
         to the fields that follow, over the fields so far as variables and
         without being exported; with the rest of the body it is elaborated
         again over a value of the record, as what the module holds. *)
      let last_field = Records_fields.last_field body in
      let scope = e.scope and exports = e.exports in
      let declared = e.declared and defined = e.defined in
      let defer_fields = ref (Records_fields.has_open_parameters e id) in
      let fields_mark = Term.meta_count e.core in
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
              let signature role (field : Parse.declaration) =
                match field.decl with
                | Parse.Signature
                    { names; type_; irrelevant; visibility; erasure; tactic } ->
                    let registration =
                      match (role, visibility) with
                      | `Field, _ -> fun _ -> Ordinary
                      | `Instance, (Parse.Explicit | Parse.Instance) ->
                          fun name -> Instance name
                      | `Instance, _ ->
                          Session.fail e field.token
                            "expected an explicit or instance field signature"
                      | `Overlap, Parse.Instance -> fun _ -> Overlap
                      | `Overlap, _ ->
                          Session.fail e field.token
                            "only instance fields can overlap"
                    in
                    List.iter
                      (fun field_name ->
                        let spelling = Session.text e field_name in
                        if Context.lookup !fielded spelling >= 0 then
                          Session.fail e field_name
                            ("duplicate definition of " ^ spelling
                           ^ ": it is a variable bound here");
                        Session.fresh e field_name spelling Session.Field;
                        let mark = Term.meta_count e.core in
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
                                (Option.is_some erasure
                                || not (Options.without_k e.options))
                              e !fielded type_
                          with
                          | term, sort, 0 -> (term, sort)
                          | term, _, _ -> (
                              try (term, Kernel.core_sort e !fielded term)
                              with Kernel.Ill_typed reason ->
                                Session.fail e field_name
                                  ("the type of this field is not well-formed \
                                    after generalization: " ^ reason))
                        in
                        (* Upstream checks the universe while it checks
                             the field's type, so the check may solve
                             levels. *)
                        Unify.solve_sort_leq
                          ~open_sort:(fun meta ->
                            (not fixes_open_sort)
                            && Sizes.open_sort_level e ~first:mark meta)
                          e.core !fielded.Context.level field_sort sort;
                        (* A later field can constrain an implicit level even
                           when the sort bound left no postponed equation.
                           Keep settling each field and finish the open
                           telescope before checking all the sort bounds. *)
                        if
                          (not !defer_fields)
                          && Metas.has_open_meta e mark (Term.meta_count e.core)
                        then defer_fields := true;
                        Metas.finish_declaration ~defer:!defer_fields e mark;
                        let spelling = Session.text e field_name in
                        (* A field in Prop is irrelevant: all its values are
                             equal, so its projection is the erased value. *)
                        let irrelevant =
                          irrelevant
                          ||
                          match field_sort with
                          | Term.VProposition _ | Term.VProposition_omega _ ->
                              true
                          | _ -> false
                        in
                        let binder =
                          {
                            Term.name = spelling;
                            Term.visibility = Operators.visibility_of visibility;
                            Term.irrelevant;
                            Term.erased = Option.is_some erasure;
                            Term.tactic;
                            Term.transport_levels = Term.Unknown_levels;
                          }
                        in
                        Metas.refuse_tactic_binder e field_name binder;
                        fields :=
                          (registration field_name, binder, term) :: !fields;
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
                           Context.bind ?written e.core !fielded spelling binder
                             value);
                        if String.contains spelling '_' then
                          Option.iter
                            (fun notation ->
                              e.field_notations <-
                                (!fielded.Context.telescope, notation)
                                :: e.field_notations)
                            (Mixfix.notation spelling (field_fixity spelling)))
                      names
                | _ -> Session.fail e field.token "expected a field signature"
              in
              List.iter
                (fun (field : Parse.declaration) ->
                  match field.decl with
                  | Parse.Block (Parse.Instance_block, inner) ->
                      List.iter (signature `Instance) inner
                  | Parse.Block (Parse.Overlap, inner) ->
                      List.iter (signature `Overlap) inner
                  | _ -> signature `Field field)
                signatures
          | Parse.Fixity _ | Parse.Pragma -> ()
          | _ ->
              if index < last_field then before := declaration :: !before;
              rest := declaration :: !rest)
        body;
      if !defer_fields then Metas.finish_declaration e fields_mark;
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
            | _, Term.VSize_universe -> true
            (* Setω bounds every finite Set level, including levels
               computed from fields. Compare in the field's own context
               so the sort family and any omega index are still checked. *)
            | Term.VOmega _, _ -> Unify.sort_leq e.core level field_sort sort
            | ( _,
                ( Term.VUniverse (Term.VLevel (_, []))
                | Term.VProposition (Term.VLevel (_, []))
                | Term.VOmega _ | Term.VStrict_omega _
                | Term.VProposition_omega _ | Term.VInterval_universe
                | Term.VLevel_universe ) ) ->
                Unify.sort_leq e.core inner.level field_sort sort
            | _ -> (
                let term = Eval.quote e.core level (Term.VSort field_sort) in
                if Term.free_in_prefix (level - inner.Context.level) term then
                  Session.fail e token
                    "a field's universe cannot depend on earlier fields";
                (* The extra entries are never read, so reuse the existing
                   environment to interpret the outer indices. *)
                match Eval.eval e.core env term with
                | Term.VSort strengthened ->
                    Unify.sort_leq e.core inner.level strengthened sort
                | _ -> raise (Term.Internal "field sort"))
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
              (Term.App (term, Term.Var (inner.level + count - 1 - slot)))
              (slot + 1)
        in
        apply (Term.Def id) 0
      in
      let constructor_type =
        List.fold_right
          (fun (_, binder, term) body -> Term.Pi (binder, term, body))
          fields target
      in
      (* Erase the record's own constructor parameters, leaving
         enclosing modules and the field telescope unchanged. *)
      let parameters =
        if Options.erasure e.options then Context.erase_from ctx.level inner
        else inner
      in
      let closed = Context.close_hidden parameters constructor_type in
      let display =
        match !constructor_info with
        | Some (constructor, _) -> Session.text e constructor
        | None -> Session.text e name ^ ".constructor"
      in
      let constructor =
        Term.add_global e.core
          ~name:(Session.qualified e display)
          ~type_:closed
          ~type_value:(Eval.eval e.core [] closed)
          (Term.Constructor
             {
               Term.datatype = id;
               Term.ordinal = 0;
               Term.parameters = inner.level;
               Term.fields = count;
               Term.index_fields = None;
             })
      in
      if e.root then e.session.definitions <- e.session.definitions + 1;
      (* The record constructor already carries the written field domains. *)
      if count > 0 then
        Session.Ids.replace e.session.constructor_signatures constructor closed;
      info.constructors <- [| constructor |];
      if e.compile_time > 0 then
        Session.Ids.replace e.session.erased constructor ();
      (* Projections. *)
      (* Under --erasure, projection types erase all parameters but retain
         the receiver. Only --erase-record-parameters extends this rule to
         ordinary definitions in the record module. *)
      let projection_context =
        if Options.erasure e.options then Context.erase_from 0 inner else inner
      in
      let record_type =
        let rec apply value slot =
          if slot = inner.level then value
          else
            apply
              (Eval.apply e.core value (Context.slot_value e.core inner slot))
              (slot + 1)
        in
        apply (Eval.eval e.core [] (Term.Def id)) 0
      in
      let with_record =
        Session.bind e inner "" (Term.explicit "r") record_type
      in
      let record_value = Term.VRigid (inner.level, []) in
      let projections = Array.make count 0 in
      let transport_parameters =
        if
          Options.cubical_compatible e.options
          && (not !coinductive) && inner.level > 0
          && (match sort with Term.VUniverse _ -> true | _ -> false)
          && List.for_all
               (function Term.VUniverse _, _, _ -> true | _ -> false)
               !sorts
          && List.for_all
               (fun (_, (b : Term.binder), _) ->
                 not (b.Term.irrelevant || b.erased))
               fields
        then Array.make count Term.Needs_filler
        else [||]
      in
      let field_sorts =
        if Array.length transport_parameters = 0 then [||]
        else Array.of_list !sorts
      in
      let projection_env = ref inner.env in
      let space = ref (Scope.empty ()) in
      List.iteri
        (fun index (registration, (binder : Term.binder), term) ->
          let spelling = binder.name in
          let field_type = Eval.eval e.core !projection_env term in
          let field_term =
            if
              index = 0
              && compact_record e term field_type
              && Array.length transport_parameters = 0
            then
              Quotation.map_variables ~lambda_annotations:true e.core
                (fun n i -> Term.Var (n + i + 1))
                term
            else Session.quote e with_record field_type
          in
          (match field_term with
          | _
            when !eta = Some false && (not !pattern)
                 && Array.length transport_parameters > 0 ->
              transport_parameters.(index) <-
                (match field_sorts.(count - index - 1) with
                | Term.VUniverse level, _, _
                  when not (Term.free_in 0 field_term) ->
                    let level = Session.quote e with_record level in
                    if Term.free_in 0 level then Term.Copattern_filler
                    else Term.Copattern_field { level; domain = field_term }
                | _ -> Term.Copattern_filler)
          | Term.App (Term.Var slot, Term.Proj (Term.Var 0, 0, first))
            when index = 1
                 && first = projections.(0)
                 && slot > 0 && slot <= inner.level
                 && Array.length transport_parameters > 0 -> (
              let position = inner.level - slot in
              match (transport_parameters.(0), field_sorts.(count - 1)) with
              | Term.Type_parameter _, (Term.VUniverse level, _, _) ->
                  transport_parameters.(index) <-
                    Term.Family_parameter
                      { position; first_level = Session.quote e inner level }
              | _ ->
                  transport_parameters.(index) <- Term.Type_parameter position)
          | Term.Var slot
          | Term.App (Term.Var slot, Term.Proj (Term.Var 0, _, _))
            when slot > 0 && slot <= inner.level
                 && Array.length transport_parameters > 0 ->
              transport_parameters.(index) <-
                Term.Type_parameter (inner.level - slot)
          | (Term.App _ | Term.Proj _ | Term.Pi _)
            when Array.length transport_parameters > 0
                 && not (Term.free_in 0 field_term) -> (
              match field_sorts.(count - index - 1) with
              | Term.VUniverse level, _, _ ->
                  let level = Session.quote e with_record level in
                  transport_parameters.(index) <-
                    Term.Independent_field { level; domain = field_term }
              | _ -> ())
          | _ -> ());
          let closed =
            Context.close_hidden projection_context
              (Term.Pi
                 ( Term.explicit "r",
                   Session.quote e inner record_type,
                   field_term ))
          in
          let projection =
            Term.add_global e.core
              ~name:(Session.qualified e (Session.text e name ^ "." ^ spelling))
              ~type_:closed
              ~type_value:(Eval.eval e.core [] closed)
              (Term.Function
                 { Term.tree = None; Term.constant = None; Term.builtin = None })
          in
          if e.root then e.session.definitions <- e.session.definitions + 1;
          Session.note_declaration e
            ~module_name:(Session.qualified e (Session.text e name))
            spelling projection;
          (Term.global e.core projection).Term.declared_fixity <-
            Option.map Session.reflected_fixity
              (Session.Names.find_opt spelling record_fixities);
          projections.(index) <- projection;
          (* Proper projections retain their status even when projection-like
             optimisation is disabled. Irrelevant projections keep parameters. *)
          if not binder.irrelevant then
            (Term.global e.core projection).Term.projection_status <-
              Term.Projection_at inner.level;
          (match registration with
          | Ordinary -> ()
          | Instance token ->
              Instances.register_projection e token projection with_record.level
                field_type
          | Overlap ->
              Session.Ids.replace e.session.overlap projection
                Session.Field_overlap);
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
            if count = 0 then tree else wrap (count - 1) (Term.Bind tree)
          in
          Session.install e projection
            (wrap (inner.level + 1)
               (Term.Body (Term.Proj (Term.Var 0, index, projection))));
          projection_env :=
            {
              Term.operand_raw =
                Eval.project e.core record_value index projection;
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
             (fun (_, (binder : Term.binder), _) -> binder.irrelevant)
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
         Metas.finish_declaration e (Term.meta_count e.core)
           ~also:(List.map (fun (_, first, last) -> (first, last)) own));
      (* A projection normally witnesses the module's parameter types. Under
         plain --erasure the projection takes erased arguments. Keep the
         module's own telescope for applications and section copies. *)
      let erase_module = Options.erase_record_parameters e.options in
      let separate =
        inner.level > 0 && Options.erasure e.options && not erase_module
      in
      if separate || !rest <> [] then (
        let parameters = if erase_module then projection_context else inner in
        let binders = List.map Context.hide_parameter parameters.binders in
        let over =
          Session.bind e
            { parameters with binders }
            "" (Term.explicit "r") record_type
        in
        if separate then
          space := Session.declared_section e over ~prefix:ctx.level !space;
        match List.rev !rest with
        | [] -> ()
        | declarations ->
            let prepare () =
              List.iteri
                (fun index (_, (binder : Term.binder), _) ->
                  let spelling = binder.name in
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
            (* A public opening can export another field of the same name.
               Keep the local projection available to copatterns and let
               ordinary uses resolve the entire overload set. *)
            Scope.fold_names contents () (fun spelling entry () ->
                let binding =
                  match Scope.find !space spelling with
                  | Some field
                    when Imports.compatible_export e field.entity entry.entity
                    ->
                      Imports.overlay e field entry
                  | _ -> entry
                in
                space := Scope.add !space spelling binding);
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
