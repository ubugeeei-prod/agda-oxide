open Core
open Context
open Session
open Operators
open Metas
open Datatypes

let rec mentions_global id = function
  | Def other | Con other -> other = id
  | Var _ | Meta _ | Lit _ -> false
  | Lam (_, body) -> mentions_global id body
  | Pi (_, domain, body) -> mentions_global id domain || mentions_global id body
  | App (fn, argument) -> mentions_global id fn || mentions_global id argument
  | Proj (record, _, _) -> mentions_global id record
  | Sort (Universe level | Proposition level | Strict level) ->
      mentions_global id level
  | Sort
      ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
      | Level_universe | Size_universe ) ->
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
        match Scope.find e.scope (text e atom.first) with
        | Some { entity = Constructors _ | Synonym _; _ } -> false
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
        && String.equal (text e head.first) (text e name)
        && List.for_all variable args
    | Parse.Raw_app atoms -> List.for_all variable atoms
    | _ -> defines clause
  in
  match list with
  | [] -> ()
  | {
      decl =
        ( Parse.Open _ | Parse.Module_alias _ | Parse.Fixity _ | Parse.Pragma
        | Parse.Syntax _ );
      _;
    }
    :: rest ->
      before_field e rest
  | { decl = Parse.Block (Parse.Private, inner); _ } :: rest ->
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
      fail e declaration.token
        "this declaration cannot stand before the last field of a record"

(* [body] elaborates the declarations that follow the fields: the body of the
   record's module, in a context and with the fields put in scope by
   [prepare], and answers what that body exports. [between] elaborates
   declarations that stand before a field, for the fields after them. *)
let record ~body:elaborate ~between e ctx token name params signature body =
  let id, inner =
    match (signature, existing_datatype e name) with
    | Some signature, None ->
        let id =
          data_header e ctx token name params signature ~is_record:true
        in
        (id, reopen_parameters e ctx id params token)
    | Some _, Some id when List.mem id e.headers ->
        e.headers <- List.filter (fun other -> other <> id) e.headers;
        (id, reopen_parameters e ctx id params token)
    | Some _, Some _ -> fail e name ("duplicate definition of " ^ text e name)
    | None, Some id ->
        untyped_parameters e params;
        (id, reopen_parameters e ctx id params token)
    | None, None ->
        fail e name ("the record " ^ text e name ^ " has no signature")
  in
  match body with
  | None ->
      (* A signature alone: the fields must follow in this block. *)
      if not (is_pending e id) then e.pending <- (id, name) :: e.pending
  | Some body ->
      e.pending <- List.filter (fun (other, _) -> other <> id) e.pending;
      let info = Option.get (datatype_of e id) in
      if not info.record then
        fail e name "a datatype cannot be defined as a record";
      let outer_fixities = e.fixities and outer_notations = e.field_notations in
      let record_fixities = declared_fixities e (Scope.no_names ()) body in
      let field_fixity spelling =
        match Names.find_opt spelling record_fixities with
        | None -> Mixfix.default_fixity
        | Some fixity -> fixity
      in
      e.fixities <- Names.fold Names.add record_fixities outer_fixities;
      let sort = data_sort e inner id in
      let constructor_name = ref None in
      let eta = ref None in
      let pattern = ref false in
      let inductive = ref false in
      let coinductive = ref false in
      let fields = ref [] in
      let overlapping = ref [] in
      let instances = ref [] in
      let fielded = ref inner in
      let total = ref sort in
      let sorts = ref [] in
      let rest = ref [] in
      (* A declaration before a field is elaborated twice. Here it is known
         to the fields that follow, over the fields so far as variables and
         without being exported; with the rest of the body it is elaborated
         again over a value of the record, as what the module holds. *)
      (* [instance constructor c]: the constructor is an instance, as
         Agda.Builtin.Unit's [tt]. *)
      let instance_constructor =
        List.exists
          (fun (declaration : Parse.declaration) ->
            match declaration.decl with
            | Parse.Block (Parse.Instance_block, inner) ->
                List.exists
                  (fun (inner : Parse.declaration) ->
                    match inner.decl with
                    | Parse.Record_constructor _ -> true
                    | _ -> false)
                  inner
            | _ -> false)
          body
      in
      let body = flatten_instances body in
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
          | Parse.Record_constructor constructor ->
              constructor_name := Some constructor
          | Parse.Record_directive directive -> (
              match text e directive with
              | ("eta-equality" | "no-eta-equality") as spelling ->
                  if !eta = None then eta := Some (spelling = "eta-equality")
              | "inductive" -> inductive := true
              | "pattern" -> pattern := true
              | "coinductive" -> coinductive := true
              | other -> unsupported e directive ("record directive " ^ other))
          | Parse.Block (Parse.Field, signatures) ->
              elaborate_pending ();
              (* [overlap {{x}} : A]: instance fields whose candidates may
                 overlap. *)
              let signatures =
                List.concat_map
                  (fun (field : Parse.declaration) ->
                    match field.decl with
                    (* [field instance p : P] declares the projection an
                       instance; the field itself is ordinary. *)
                    | Parse.Block (Parse.Instance_block, inner) ->
                        List.map
                          (fun (inner : Parse.declaration) ->
                            (match inner.decl with
                            | Parse.Signature
                                { names; visibility = Parse.Explicit; _ } ->
                                List.iter
                                  (fun name ->
                                    instances := text e name :: !instances)
                                  names
                            | _ ->
                                fail e inner.token
                                  "expected an explicit field signature");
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
                                    overlapping := text e name :: !overlapping)
                                  names
                            | _ ->
                                fail e inner.token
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
                          let spelling = text e field_name in
                          if lookup !fielded spelling >= 0 then
                            fail e field_name
                              ("duplicate definition of " ^ spelling
                             ^ ": it is a variable bound here");
                          fresh e field_name spelling Field;
                          let mark = Core.meta_count e.core in
                          (* The field's tactic solves the argument of the
                             constructor when it is omitted. *)
                          let tactic =
                            Option.map
                              (fun (tactic : Parse.expr) ->
                                Expression.check e !fielded tactic
                                  (eval e !fielded
                                     (Quotation.tactic_type e tactic.first)))
                              (Metas.hidden_tactic e (visibility_of visibility)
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
                                  fail e field_name
                                    ("the type of this field is not \
                                      well-formed after generalization: "
                                   ^ reason))
                          in
                          finish_declaration e mark;
                          let spelling = text e field_name in
                          (* A field in Prop is irrelevant: all its values are
                             equal, so its projection is the erased value. *)
                          let irrelevant =
                            irrelevant
                            ||
                            match field_sort with
                            | VProposition _ | VProposition_omega _ -> true
                            | _ -> false
                          in
                          let binder =
                            {
                              name = spelling;
                              visibility = visibility_of visibility;
                              irrelevant;
                              erased = Option.is_some erasure;
                              tactic;
                              transport_levels = Unknown_levels;
                            }
                          in
                          Metas.refuse_tactic_binder e field_name binder;
                          fields := (spelling, binder, term) :: !fields;
                          sorts :=
                            (field_sort, !fielded.level, !fielded.env) :: !sorts;
                          fielded :=
                            bind e !fielded spelling binder
                              (eval e !fielded term);
                          if String.contains spelling '_' then
                            Option.iter
                              (fun notation ->
                                e.field_notations <-
                                  (!fielded.telescope, notation)
                                  :: e.field_notations)
                              (Mixfix.notation spelling (field_fixity spelling)))
                        names
                  | _ -> fail e field.token "expected a field signature")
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
          (* A field's sort may not depend on earlier fields. *)
          let strengthened =
            match field_sort with
            | VUniverse (VLevel (_, []))
            | VProposition (VLevel (_, []))
            | VOmega _ | VStrict_omega _ | VProposition_omega _
            | VInterval_universe | VLevel_universe | VSize_universe ->
                field_sort
            | _ -> (
                let term = Core.quote e.core level (VSort field_sort) in
                if Core.free_in_prefix (level - inner.level) term then
                  fail e token
                    "a field's universe cannot depend on earlier fields";
                (* The extra entries are never read, so reuse the existing
                   environment to interpret the outer indices. *)
                match Core.eval e.core env term with
                | VSort strengthened -> strengthened
                | _ -> raise (Internal "field sort"))
          in
          (* A size field fits in any record (Agda's [fitsIn]). *)
          if
            (match strengthened with VSize_universe -> false | _ -> true)
            && not (Core.sort_leq e.core inner.level strengthened !total)
          then fail e token "a field does not fit in the universe of its record")
        !sorts;
      (* Constructor: fields → R params. *)
      let count = List.length fields in
      let target =
        let rec apply term slot =
          if slot = inner.level then term
          else
            apply (App (term, Var (inner.level + count - 1 - slot))) (slot + 1)
        in
        apply (Def id) 0
      in
      let constructor_type =
        List.fold_right
          (fun (_, binder, term) body -> Pi (binder, term, body))
          fields target
      in
      let closed = close_hidden inner constructor_type in
      let display =
        match !constructor_name with
        | Some constructor -> text e constructor
        | None -> text e name ^ ".constructor"
      in
      let constructor =
        Core.add_global e.core ~name:(qualified e display) ~type_:closed
          ~type_value:(Core.eval e.core [] closed)
          (Constructor
             {
               datatype = id;
               ordinal = 0;
               parameters = inner.level;
               fields = count;
               index_fields = None;
             })
      in
      if e.root then e.session.definitions <- e.session.definitions + 1;
      info.constructors <- [| constructor |];
      if e.compile_time > 0 then Ids.replace e.session.erased constructor ();
      (* Projections. *)
      let record_type =
        let rec apply value slot =
          if slot = inner.level then value
          else apply (Core.apply e.core value (slot_value inner slot)) (slot + 1)
        in
        apply (Core.eval e.core [] (Def id)) 0
      in
      let with_record = bind e inner "" (Core.explicit "r") record_type in
      let record_value = VRigid (inner.level, []) in
      let projections = Array.make count 0 in
      let transport_parameters =
        if
          Options.cubical_compatible e.options
          && (not !coinductive) && inner.level > 0
          && (match !total with VUniverse _ -> true | _ -> false)
          && List.for_all
               (function VUniverse _, _, _ -> true | _ -> false)
               !sorts
          && List.for_all
               (fun (_, (b : binder), _) -> not (b.irrelevant || b.erased))
               fields
        then Array.make count Needs_filler
        else [||]
      in
      let field_sorts =
        if Array.length transport_parameters = 0 then [||]
        else Array.of_list !sorts
      in
      let projection_env = ref inner.env in
      let space = ref (Scope.empty ()) in
      List.iteri
        (fun index (spelling, (binder : binder), term) ->
          let field_type = Core.eval e.core !projection_env term in
          let field_term = quote e with_record field_type in
          (match field_term with
          | App (Var slot, Proj (Var 0, 0, first))
            when index = 1
                 && first = projections.(0)
                 && slot > 0 && slot <= inner.level
                 && Array.length transport_parameters > 0 -> (
              let position = inner.level - slot in
              match (transport_parameters.(0), field_sorts.(count - 1)) with
              | Type_parameter _, (VUniverse level, _, _) ->
                  transport_parameters.(index) <-
                    Family_parameter
                      { position; first_level = quote e inner level }
              | _ -> transport_parameters.(index) <- Type_parameter position)
          | (Var slot | App (Var slot, Proj (Var 0, _, _)))
            when slot > 0 && slot <= inner.level
                 && Array.length transport_parameters > 0 ->
              transport_parameters.(index) <- Type_parameter (inner.level - slot)
          | Pi _
            when !eta = Some false && (not !pattern)
                 && Array.length transport_parameters > 0
                 && not (Core.free_in 0 field_term) -> (
              match field_sorts.(count - index - 1) with
              | VUniverse level, _, _ ->
                  let level = quote e with_record level in
                  transport_parameters.(index) <-
                    Function_field { level; domain = field_term }
              | _ -> ())
          | (App _ | Proj _)
            when Array.length transport_parameters > 0
                 && not (Core.free_in 0 field_term) -> (
              match field_sorts.(count - index - 1) with
              | VUniverse level, _, _ ->
                  let level = quote e with_record level in
                  transport_parameters.(index) <-
                    Independent_field { level; domain = field_term }
              | _ -> ())
          | _ -> ());
          let closed =
            close_hidden inner
              (Pi (Core.explicit "r", quote e inner record_type, field_term))
          in
          let projection =
            Core.add_global e.core
              ~name:(qualified e (text e name ^ "." ^ spelling))
              ~type_:closed
              ~type_value:(Core.eval e.core [] closed)
              (Function { tree = None; constant = None; builtin = None })
          in
          if e.root then e.session.definitions <- e.session.definitions + 1;
          (Core.global e.core projection).declared_fixity <-
            Option.map reflected_fixity
              (Names.find_opt spelling record_fixities);
          projections.(index) <- projection;
          (* Proper projections retain their status even when projection-like
             optimisation is disabled. Irrelevant projections keep parameters. *)
          if not binder.irrelevant then
            (Core.global e.core projection).projection_status <-
              Core.Projection_at inner.level;
          if List.mem spelling !instances then
            Ids.replace e.session.instance_projections projection ();
          if List.mem spelling !overlapping then
            Ids.replace e.session.overlap projection Field_overlap;
          Ids.replace e.session.fields projection (id, index);
          Ids.replace e.session.field_names projection ();
          (* The projection of a field in Prop is a proof, so it can be used
             wherever its type can. *)
          if binder.irrelevant && not (proposition e with_record field_type)
          then Ids.replace e.session.irrelevant projection ();
          (* The projection of an erased field is an erased definition. *)
          if binder.erased || e.compile_time > 0 then
            Ids.replace e.session.erased projection ();
          let rec wrap count tree =
            if count = 0 then tree else wrap (count - 1) (Bind tree)
          in
          install e projection
            (wrap (inner.level + 1) (Body (Proj (Var 0, index, projection))));
          projection_env :=
            Core.project e.core record_value index projection :: !projection_env;
          space :=
            Scope.add !space spelling
              (Scope.entry
                 (global_entity projection ctx.level
                    (inner.level + 1 - ctx.level))
                 (field_fixity spelling)))
        fields;
      info.projections <- projections;
      info.transport_parameters <- transport_parameters;
      info.irrelevant <-
        Array.of_list
          (List.map (fun (_, (binder : binder), _) -> binder.irrelevant) fields);
      (* A coinductive record is declared recursive as well. *)
      Positivity.complete
        ~inductive:(!inductive || !coinductive)
        ~eta_policy:
          (if !coinductive || !eta <> None then Fixed_eta
           else if !pattern then Infer_eta_with_pattern
           else Infer_eta)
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
      if !coinductive then Ids.replace e.session.coinductive id ();
      if !coinductive && !eta = Some false then
        Ids.replace e.session.eta_refused id ();
      (* The positivity check handles automatic eta once all recursive
         paths are known. *)
      if !coinductive || (!eta = Some false && not !pattern) then
        Ids.replace e.session.unmatchable id ();
      if !inductive || recursive then
        Ids.replace e.session.inductive_records id ();
      info.defined <- true;
      (let own, others =
         List.partition (fun (other, _, _) -> other = id) e.deferred
       in
       e.deferred <- others;
       if own <> [] then
         finish_declaration e (Core.meta_count e.core)
           ~also:(List.map (fun (_, first, last) -> (first, last)) own));
      (* What follows the fields is the rest of the record's module. It is
         elaborated over the parameters, hidden as they are for a projection,
         and one value of the record; a field there is the projection of that
         value. *)
      (match List.rev !rest with
      | [] -> ()
      | declarations ->
          let hidden =
            { inner with binders = List.map hide_parameter inner.binders }
          in
          let over = bind e hidden "" (Core.explicit "r") record_type in
          let prepare () =
            List.iteri
              (fun index (spelling, _, _) ->
                e.scope <-
                  Scope.add e.scope spelling
                    (Scope.entry
                       (global_entity projections.(index) over.level 0)
                       (field_fixity spelling)))
              fields
          in
          let field_record = e.field_record in
          e.field_record <- Some (id, inner.level);
          let contents = elaborate over ~prepare (text e name) declarations in
          e.field_record <- field_record;
          Scope.fold_names contents () (fun spelling entry () ->
              space := Scope.add !space spelling entry);
          Scope.fold_modules contents () (fun spelling inner () ->
              space := Scope.add_module !space [ spelling ] inner));
      (* The constructor's name is in scope after the record, not inside it. *)
      (match !constructor_name with
      | Some named ->
          fresh e named (text e named) Constructor;
          declare e (text e named) (plain_constructors [ constructor ]);
          if instance_constructor then Instances.register e named constructor
      | None -> ());
      e.fixities <- outer_fixities;
      (* [R.constructor] names the constructor, named or not. The keyword
         cannot be written unqualified, so only the qualified name reaches
         it. *)
      space :=
        Scope.add !space "constructor"
          (Scope.entry
             (plain_constructors [ constructor ])
             Mixfix.default_fixity);
      let space = Scope.name_module !space (text e name) in
      let space = Scope.identify space (qualified e (text e name)) in
      e.scope <- Scope.add_module e.scope [ text e name ] space;
      if not e.private_ then
        e.exports <- Scope.add_module e.exports [ text e name ] space;
      Positivity.close e
