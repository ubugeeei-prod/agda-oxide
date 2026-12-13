open Core
open Context
open Session
open Operators

let record_pattern_type e ctx token entity type_ =
  match (entity, Core.force e.core type_) with
  | Some (Constructors [ { constructor = id; _ } ]), (VFlex _ as unknown) ->
      let info = constructor_of e id in
      let data = info.datatype in
      if Core.eta_record e.core data then (
        let rec apply remaining value type_ =
          if remaining = 0 then value
          else
            match Core.force e.core type_ with
            | VPi (_, domain, closure) ->
                Core.tick e.core;
                let arg = eval e ctx (Metas.typed_meta e ctx token domain) in
                apply (remaining - 1)
                  (Core.apply e.core value arg)
                  (Core.instantiate e.core closure arg)
            | _ -> raise (Internal "record parameter telescope")
        in
        let inferred =
          apply info.parameters
            (VDef (data, []))
            (Core.global e.core data).type_value
        in
        unify e ctx token inferred unknown;
        inferred)
      else unknown
  | _, known -> known

(* Take a value of a record type apart by a constructor pattern. A record
   with eta is its constructor applied to its projections, so the pattern
   cannot fail: each name it binds becomes a definition, local to what
   follows, whose value is the projection. The pattern is read as a clause
   pattern, so pattern synonyms, hidden fields, and fields given by name
   take part, and a hidden field that is not written is a wildcard. *)
let rec visit_pattern ~irrelevant_error e ctx (tree : Parse.expr Mixfix.tree)
    term type_ (variable @ local) =
  visit ~binder:(Core.explicit "") ~irrelevant_error e ctx
    (Patterns.pattern_of_tree e ctx tree)
    term type_ variable

(* [binder] is the field the pattern stands for. *)
and visit ~binder ~irrelevant_error e ctx pattern term type_ (variable @ local)
    =
  if Option.is_some irrelevant_error then Core.tick e.core;
  match pattern with
  | P_wild -> ()
  | P_var (name, token) -> variable token name binder term type_
  | P_con (ids, arguments, token) -> (
      (* Eta justifies projecting a record's fields, but it does not grant
         permission to split an irrelevant field, even for an unused name. *)
      if binder.irrelevant then
        fail e token "cannot match on an irrelevant argument";
      let entity = Some (plain_constructors ids) in
      match record_pattern_type e ctx token entity type_ with
      | VDef (data, spine) -> (
          match datatype_of e data with
          | Some ({ record = true; eta = true; _ } as info)
            when List.mem info.constructors.(0) ids ->
              let constructor = info.constructors.(0) in
              warn_overloaded_constructor e token ids constructor;
              let binders = Patterns.field_binders e constructor in
              let placed = Patterns.align e token binders arguments in
              let value = eval e ctx term in
              let parameters =
                take info.parameters (arguments_of_spine spine) @ [ value ]
              in
              let rec fields field binders placed (variable @ local) =
                match (binders, placed) with
                | (binder : binder) :: binders, pattern :: rest ->
                    (* The type of a field is its projection's type at the
                       record's parameters and at the value. *)
                    let field_type () =
                      List.fold_left (instantiate_pi e)
                        (Core.global e.core info.projections.(field)).type_value
                        parameters
                    in
                    let projection =
                      Proj (term, field, info.projections.(field))
                    in
                    (match pattern with
                    | P_wild when binder.visibility = Instance ->
                        (* An instance field that is not written still
                           makes a candidate. *)
                        variable token "" binder projection (field_type ())
                    | P_wild -> ()
                    | pattern ->
                        (match irrelevant_error with
                        | Some error when info.irrelevant.(field) ->
                            unsupported e token error
                        | _ -> ());
                        visit ~binder ~irrelevant_error e ctx pattern projection
                          (field_type ()) variable);
                    fields (field + 1) binders rest variable
                | _ -> ()
              in
              fields 0 binders placed variable
          | _ ->
              fail e token
                "a pattern binder needs the constructor of a record with eta")
      | _ ->
          fail e token
            "a pattern binder needs the constructor of a record with eta")
  | P_literal (_, token) | P_absurd token | P_as (_, token, _) ->
      fail e token "this is not a pattern for a binder"
  | P_dot expr -> fail e expr.first "this is not a pattern for a binder"

let bind_pattern ?(lambda = false) e ctx tree term type_ =
  let irrelevant_error =
    if lambda then Some "an irrelevant record field in a lambda binder"
    else None
  in
  (* Consecutive let patterns can shadow each other, but each pattern
     must bind each name at most once. *)
  let names = ref (Spellings.of_list []) in
  visit_pattern ~irrelevant_error e ctx tree term type_
    (fun token spelling (binder : binder) term type_ ->
      let define spelling =
        let id = add_function e ctx spelling (quote e ctx type_) in
        (* A local name has the same relevance as its projection. As with
           record projections, proofs in Prop remain usable as proofs. *)
        if binder.irrelevant && not (proposition e ctx type_) then
          Ids.replace e.session.irrelevant id ();
        if binder.erased || erased_reference e term then
          Ids.replace e.session.erased id ();
        let rec wrap count tree =
          if count = 0 then tree else wrap (count - 1) (Bind tree)
        in
        install e id (wrap ctx.level (Body term));
        capture_let_value e id;
        id
      in
      (* A lambda binder's instance fields are candidates in its body, as
         those of a clause pattern are. An irrelevant one serves only
         irrelevant goals. *)
      let candidate id name =
        if lambda && binder.visibility = Instance then
          Instances.register_scoped ~irrelevant:binder.irrelevant e ctx token
            name id ctx.level
      in
      if spelling = "" then candidate (define "") None
      else (
        if Spellings.mem spelling (if lambda then e.declared else !names) then
          fail e token ("repeated pattern variable: " ^ spelling);
        if not lambda then names := Spellings.add spelling !names;
        let id = define spelling in
        declare e spelling (global_entity id ctx.level 0);
        candidate id (Some spelling)))

(* Projection names live only in the rest of this binder's scope. The
   argument itself occupies the most recent slot. *)
let scoped_pattern ?(lambda = false) e ctx pattern domain continue =
  let scope = e.scope and exports = e.exports in
  let defined = e.defined and declared = e.declared in
  let private_ = e.private_ in
  e.private_ <- true;
  e.defined <- [];
  if lambda then e.declared <- Spellings.of_list [];
  let scoped_instances = e.scoped_instances in
  bind_pattern ~lambda e ctx
    (tree_of ~sections:false ~constructors:true e ctx pattern)
    (Var 0) domain;
  let result = continue (hide e.defined ctx) in
  e.scoped_instances <- scoped_instances;
  e.scope <- scope;
  e.exports <- exports;
  e.defined <- defined;
  e.declared <- declared;
  e.private_ <- private_;
  result
