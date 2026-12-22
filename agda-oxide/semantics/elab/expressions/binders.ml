(* Only inspect the pattern head while the binder type is open. *)
let pattern_head e ctx pattern =
  let rec outer (expr : Parse.expr) =
    match expr.form with
    | Paren inner ->
        Term.tick e.Session.core;
        outer inner
    | _ -> expr
  in
  match
    Operators.tree_of ~sections:false ~constructors:true e ctx (outer pattern)
  with
  | Mixfix.Operator (name, origin, _) -> (
      match Patterns.pattern_operator e origin name with
      | Some { entity; _ } -> Some entity
      | None -> None)
  | Mixfix.Apply (Mixfix.Leaf ({ form = Parse.Ident; _ } as head), _) ->
      Session.find_entity e head
  | _ -> None

let infers_record_domain e ctx pattern =
  match pattern_head e ctx pattern with
  | Some (Session.Constructors [ { constructor = id; fixed = None } ]) ->
      Term.eta_record e.core (Session.constructor_of e id).datatype
  | _ -> false

(* A pattern directive allows projections once the enclosing application
   has determined the domain. It does not license inferring a non-eta
   record from the pattern or reconstructing it from those projections. *)
let waits_for_open_domain e ctx pattern = function
  | Term.Sort _ -> not (infers_record_domain e ctx pattern)
  | _ -> (
      match pattern_head e ctx pattern with
      | Some (Session.Constructors [ { constructor = id; _ } ]) -> (
          let data = (Session.constructor_of e id).datatype in
          match Session.datatype_of e data with
          | Some { Term.record = true; defined = true; eta = false; _ } ->
              not (Session.Ids.mem e.session.unmatchable data)
          | _ -> false)
      | _ -> false)

let record_pattern_type e ctx token ids type_ =
  let known = Eval.force e.Session.core type_ in
  (* Only a record pattern can bind fields by projection. An overloaded
     constructor of a completed non-record datatype cannot participate.
     Retain every possible record, including those without eta. *)
  let ids =
    match (known, ids) with
    | Term.VFlex _, _ :: _ :: _ ->
        List.filter
          (fun id ->
            Term.tick e.core;
            let info = Session.constructor_of e id in
            match Session.datatype_of e info.datatype with
            | Some { Term.record = false; defined = true; _ } -> false
            | _ -> true)
          ids
    | _ -> ids
  in
  match (ids, known) with
  | [ id ], (Term.VFlex _ as unknown) ->
      let info = Session.constructor_of e id in
      let data = info.Term.datatype in
      if Term.eta_record e.core data then (
        let rec apply remaining value type_ =
          if remaining = 0 then value
          else
            match Eval.force e.core type_ with
            | Term.VPi (_, domain, closure) ->
                Term.tick e.core;
                let arg =
                  Session.eval e ctx (Metas.typed_meta e ctx token domain)
                in
                apply (remaining - 1)
                  (Eval.apply e.core value arg)
                  (Eval.instantiate e.core closure arg)
            | _ -> raise (Term.Internal "record parameter telescope")
        in
        let inferred =
          apply info.parameters
            (Term.VDef (data, []))
            (Term.global e.core data).Term.type_value
        in
        Session.unify e ctx token inferred unknown;
        inferred)
      else unknown
  | _, known -> known

(* A pattern directive permits projecting an inductive record even when
   eta is disabled. Keep inductive proof elimination out of this path. *)
let permits_pattern e ctx data receiver =
  let state = e.Session.session in
  if Session.Ids.mem state.unmatchable data then false
  else if not (Session.Ids.mem state.inductive_records data) then true
  else if (Term.global e.core data).Term.sealed then false
  else
    match Option.map (Eval.force e.core) (Session.type_of e ctx receiver) with
    | Some (Term.VSort (Term.VUniverse _ | Term.VOmega _)) -> true
    | _ -> false

(* Take a value of a record type apart by a constructor pattern. A record
   with eta is its constructor applied to its projections, so the pattern
   cannot fail: each name it binds becomes a definition, local to what
   follows, whose value is the projection. The pattern is read as a clause
   pattern, so pattern synonyms, hidden fields, and fields given by name
   take part, and a hidden field that is not written is a wildcard. *)
let rec visit_pattern ~irrelevant_error
    ?(charge = Option.is_some irrelevant_error) e ctx
    (tree : Parse.expr Mixfix.tree) term type_ (variable @ local) =
  visit ~binder:(Term.explicit "") ~charge ~irrelevant_error e ctx
    (Patterns.pattern_of_tree e ctx tree)
    term type_ variable

(* [binder] is the field the pattern stands for. *)
and visit ~binder ~charge ~irrelevant_error e ctx pattern term type_
    (variable @ local) =
  if charge then Term.tick e.Session.core;
  match pattern with
  | Session.P_wild -> ()
  | Session.P_var (name, token) -> variable token name binder term type_
  | Session.P_con (ids, arguments, token)
  | Session.P_forced (ids, arguments, token) -> (
      (* Eta justifies projecting a record's fields, but it does not grant
         permission to split an irrelevant field, even for an unused name. *)
      if binder.Term.irrelevant then
        Session.fail e token "cannot match on an irrelevant argument";
      match record_pattern_type e ctx token ids type_ with
      | Term.VDef (data, spine) as receiver -> (
          match Session.datatype_of e data with
          | Some ({ Term.record = true; _ } as info)
            when (info.eta
                 || (info.defined && permits_pattern e ctx data receiver))
                 && (List.mem info.Term.constructors.(0) ids
                    || Lex.matches e.tokens token "record"
                       && info.defined
                       && not (Session.Ids.mem e.session.unmatchable data)) ->
              (* The record can be private even when a public function
                 returns it. Check the named fields against the receiver. *)
              (* A record can allow patterns without eta.
                 Bind the projections and keep the original scrutinee.
                 Never equate it with its constructor reconstruction. *)
              let constructor = info.constructors.(0) in
              Session.note_global e token constructor;
              Session.warn_overloaded_constructor e token ids constructor;
              let binders = Patterns.field_binders e constructor in
              let placed = Patterns.align e token binders arguments in
              let value = Session.eval e ctx term in
              let parameters =
                Context.take info.parameters
                  (Session.arguments_of_spine e spine)
                @ [ value ]
              in
              let rec fields field binders placed (variable @ local) =
                match (binders, placed) with
                | (binder : Term.binder) :: binders, pattern :: rest ->
                    (* The type of a field is its projection's type at the
                       record's parameters and at the value. *)
                    let field_type () =
                      List.fold_left (Session.instantiate_pi e)
                        (Term.global e.core info.projections.(field))
                          .Term.type_value parameters
                    in
                    let projection =
                      Term.Proj (term, field, info.projections.(field))
                    in
                    (match pattern with
                    | Session.P_wild when binder.Term.visibility = Term.Instance
                      ->
                        (* An instance field that is not written still
                           makes a candidate. *)
                        variable token "" binder projection (field_type ())
                    | Session.P_wild -> ()
                    | pattern ->
                        (match irrelevant_error with
                        | Some error when info.irrelevant.(field) ->
                            Session.unsupported e token error
                        | _ -> ());
                        visit ~binder ~charge ~irrelevant_error e ctx pattern
                          projection (field_type ()) variable);
                    fields (field + 1) binders rest variable
                | _ -> ()
              in
              fields 0 binders placed variable
          | _ ->
              Session.fail e token
                "a pattern binder needs the constructor of a record with eta")
      | _ ->
          Session.fail e token
            "a pattern binder needs the constructor of a record with eta")
  | Session.P_as (name, token, inner) ->
      variable token name binder term type_;
      (* The alias already names this slot, including any instance it
         supplies. The subpattern can still introduce its own fields. *)
      visit
        ~binder:{ binder with visibility = Term.Explicit }
        ~charge ~irrelevant_error e ctx inner term type_ variable
  | Session.P_literal (_, token) | Session.P_absurd token ->
      Session.fail e token "this is not a pattern for a binder"
  | Session.P_dot expr ->
      Session.fail e expr.first "this is not a pattern for a binder"

(* Nested proofs can have large calls in both indices of their inferred
   type. Recognize the shape of the completed relation, without assuming
   any equality between those indices or dropping either of them. *)
let indexed_relation e = function
  | Term.VDef (id, [ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ])
    when id >= 0 && id < e.Session.core.scope.completed_globals -> (
      let data = Term.global e.core id in
      (not data.sealed)
      &&
      match data.definition with
      | Term.Datatype
          {
            record = false;
            defined = true;
            indices = 2;
            constructors = [| _ |];
            _;
          } ->
          true
      | _ -> false)
  | _ -> false

(* A projected proposition can reduce to a function type. Keep its
   binary relation only when the receiver selects a different completed
   function before the two operands arrive. A plain predicate may ignore
   a field of its input. Its type still needs ordinary readback. *)
let projected_relation core result = function
  | Term.VCall
      ( f,
        [
          Term.EApp
            {
              operand_raw =
                Term.VCall
                  ( g,
                    Term.EApp _ :: Term.EApp _ :: (Term.EApp _ :: _ as prefix),
                    Term.VCon (p, [ _; first ]) );
            };
          Term.EApp _;
        ],
        _ )
    when f >= 0
         && f < core.Term.scope.completed_globals
         && g >= 0
         && g < core.scope.completed_globals
         && p >= 0
         && Term.eta_record core (Term.constructor_info core p).datatype
         && (not ((Term.global core f).sealed || (Term.global core g).sealed))
         && Eval.force core first.operand_raw == result
         && List.compare_length_with prefix 32 <= 0
         && List.for_all (function Term.EApp _ -> true | _ -> false) prefix -> (
      let fn = Eval.apply_spine core (Eval.eval core [] (Term.Def g)) prefix in
      match Eval.force core fn with
      | Term.VDef (id, _) ->
          id <> g && id >= 0
          && id < core.scope.completed_globals
          && not (Term.global core id).sealed
      | _ -> false)
  | _ -> false

(* A nested clause may still be retractable when a local proof maps
   both endpoints through a record constructor. Keep its calls in the
   signature owned by the clause, so rollback discards them together. *)
let mapped_records core = function
  | Term.VDef
      ( _,
        [
          Term.EApp { operand_raw = Term.VCall (f, _, Term.VCon (c, _)) };
          Term.EApp { operand_raw = Term.VCall (g, _, Term.VCon (d, _)) };
          _;
          _;
        ] ) ->
      f = g && c = d && f >= 0
      && f < core.Term.scope.completed_globals
      && (not (Term.global core f).sealed)
      && c >= 0
      && Term.eta_record core (Term.constructor_info core c).datatype
  | _ -> false

(* Inverting a proof can leave both indices behind solved variables.
   Inspect one solution on each side. Preserve the two applications
   separately, even when they build the same record in different ways. *)
let solved_records core = function
  | Term.VDef
      ( id,
        Term.EApp { operand_raw = Term.VFlex (i, _) as x }
        :: Term.EApp { operand_raw = Term.VFlex (j, _) as y }
        :: rest )
    when core.Term.operand_capture = None
         && (not (Eval.rewriting_active core))
         && Term.meta_solved core i && Term.meta_solved core j -> (
      let ready f =
        f >= 0
        && f < core.scope.completed_globals
        && not (Term.global core f).sealed
      in
      match (Eval.expose_solution core x, Eval.expose_solution core y) with
      | ( (Term.VCall (f, _, Term.VCon (c, _)) as a),
          (Term.VCall (g, _, Term.VCon (d, _)) as b) )
        when ready f && ready g && c = d && c >= 0
             && Term.eta_record core (Term.constructor_info core c).datatype ->
          Some
            (Term.VDef
               ( id,
                 Term.EApp { operand_raw = a }
                 :: Term.EApp { operand_raw = b }
                 :: rest ))
      | _ -> None)
  | _ -> None

(* Keep checked calls in generated let signatures and inferred where
   types lifted over clause variables. Unfolding the proof fields here
   makes the enclosing clause compare their normal forms to the original
   call, even when the arguments are identical. *)
let local_type e (ctx : Session.ctx) type_ =
  let core = e.Session.core in
  if
    core.faces.path >= 0 || core.scope.reading_line
    || not (e.shadowing || (e.defer_local_types && e.where_prefix > 0))
  then Session.quote e ctx type_
  else if
    core.call_inference = Term.Lossy
    && (not e.shadowing) && e.nesting > 1 && e.unfolding.block < 0
    && not core.scope.reading_endpoint
  then
    if indexed_relation e type_ then
      if core.solution_trail = None || mapped_records core type_ then
        Eval.quote_let core ctx.level type_
      else
        match solved_records core type_ with
        | Some relation -> Eval.quote_let core ctx.level relation
        | None -> Session.quote e ctx type_
    else if core.solution_trail <> None then Session.quote e ctx type_
    else
      match type_ with
      (* Once the function type is exposed, preserve the predicates
         on its domain and result for the enclosing application. *)
      | Term.VPi _ -> Eval.quote_let core ctx.level type_
      | Term.VCall _ -> (
          (* Expose the record before retaining its parameter calls. Keeping
           the outer alias could infer fields that its body ignores. *)
          match Eval.force core type_ with
          | Term.VPi _ as result when projected_relation core result type_ ->
              Eval.quote_let core ctx.level type_
          | Term.VPi _ as result -> Eval.quote_let core ctx.level result
          | Term.VDef (id, _) as record
            when id >= 0
                 && id < core.scope.completed_globals
                 && Term.eta_record core id ->
              Eval.quote_let core ctx.level record
          | _ -> Session.quote e ctx type_)
      | _ -> Session.quote e ctx type_
  else if
    core.call_inference = Term.Unique
    || e.shadowing
       && core.call_inference = Term.Lossy
       &&
       match type_ with
       | Term.VCall
           (_, [ Term.EApp _; Term.EApp _ ], (Term.VDef _ | Term.VBlocked _)) ->
           true
       (* Quoting a local equality by its expanded endpoints can
             duplicate the complete proof of each argument. *)
       | Term.VCall (_, _, Term.VDef (id, _ :: _)) | Term.VDef (id, _ :: _) ->
           id >= 0
           && id < core.scope.completed_globals
           && core.solution_trail = None
           && (not core.scope.reading_endpoint)
           && Session.builtin e "EQUALITY" = Some id
       | _ -> false
  then Eval.quote_let core ctx.level type_
  else Session.quote e ctx type_

(* Build the codomain before closing an inferred local lambda. Once
   its indices have expanded, local_type cannot recover the calls. *)
let lambda_codomain e ctx type_ =
  if
    (e.Session.core.call_inference = Term.Lossy
    || e.nesting > 1 && e.unfolding.block < 0
       && (not
             (e.unfolding.abstract || e.unfolding.everything
            || e.core.scope.reading_endpoint))
       && Session.Ids.length e.session.macros = 0)
    && (not e.shadowing) && indexed_relation e type_
  then local_type e ctx type_
  else Session.quote e ctx type_

(* A pattern can name a map between two selected families. Keep the
   calls in its local signature so checking the result can recover
   indices which do not occur in the carrier alone. *)
let pattern_type e (ctx : Session.ctx) term type_ =
  let core = e.Session.core in
  match (term, type_) with
  | ( Term.Proj _,
      Term.VPi
        ( { visibility = Term.Explicit; _ },
          Term.VCall
            ( _,
              Term.EApp
                { operand_raw = Term.VCall (_, _, Term.VCon (_, [ _; field ])) }
              :: _,
              (Term.VDef (id, _ :: _) as image) ),
          _ ) )
    when core.call_inference = Term.Lossy
         && core.faces.path < 0
         && (not core.scope.reading_line)
         && (not core.scope.reading_endpoint)
         && id >= 0
         && id < core.scope.completed_globals
         && Term.eta_record core id
         &&
         match field.operand_raw with
         | Term.VCall (_, _, v) -> v == image
         | _ -> false ->
      Eval.quote_let core ctx.level type_
  | _ -> local_type e ctx type_

let bind_pattern ?(lambda = false) e ctx tree term type_ =
  (* Consecutive let patterns can shadow each other, but each pattern
     must bind each name at most once. *)
  let names = ref (Session.Spellings.of_list []) in
  visit_pattern ~charge:lambda ~irrelevant_error:None e ctx tree term type_
    (fun token spelling (binder : Term.binder) term type_ ->
      let define spelling =
        let id =
          let ty =
            if lambda then Session.quote e ctx type_
            else pattern_type e ctx term type_
          in
          Session.add_function e ctx spelling ty
        in
        (* A local name has the same relevance as its projection. As with
           record projections, proofs in Prop remain usable as proofs. *)
        if binder.Term.irrelevant && not (Session.proposition e ctx type_) then (
          Session.Ids.replace e.Session.session.irrelevant id ();
          (* The local projection stands for a variable. An irrelevant
             enclosing definition cannot make a lambda variable relevant. *)
          if lambda then
            Session.Ids.replace e.session.irrelevant_lambda id e.erasing);
        if binder.erased || Session.erased_reference e term then
          Session.Ids.replace e.session.erased id ();
        let rec wrap count tree =
          if count = 0 then tree else wrap (count - 1) (Term.Bind tree)
        in
        Session.install e id (wrap ctx.Context.level (Term.Body term));
        (match term with
        | Term.Proj _ when e.shadowing && not lambda ->
            (Term.global e.core id).projection_status <- Term.Pattern_projection
        | _ -> ());
        Session.capture_let_value e id;
        id
      in
      (* A lambda binder's instance fields are candidates in its body, as
         those of a clause pattern are. An irrelevant one serves only
         irrelevant goals. *)
      let candidate id name =
        if lambda && binder.visibility = Term.Instance then
          Instances.register_scoped ~irrelevant:binder.irrelevant e ctx token
            name id ctx.level
      in
      if spelling = "" then candidate (define "") None
      else (
        if
          Session.Spellings.mem spelling (if lambda then e.declared else !names)
        then Session.fail e token ("repeated pattern variable: " ^ spelling);
        if not lambda then names := Session.Spellings.add spelling !names;
        let id = define spelling in
        Session.declare e spelling (Session.global_entity id ctx.level 0);
        candidate id (Some spelling)))

(* Projection names live only in the rest of this binder's scope. The
   argument itself occupies the most recent slot. *)
let scoped_pattern ?(lambda = false) e ctx pattern domain continue =
  let scope = e.Session.scope and exports = e.exports in
  let defined = e.defined and declared = e.declared in
  let private_ = e.private_ in
  e.private_ <- true;
  e.defined <- [];
  if lambda then e.declared <- Session.Spellings.of_list [];
  let scoped_instances = e.scoped_instances in
  (* A pattern binder introduces local projections of its argument. They
     remain projections in the public type of an abstract declaration.
     Restore the block before checking the remainder of the binder. *)
  let tree =
    Operators.tree_of ~sections:false ~constructors:true e ctx pattern
  in
  (match e.sealing with
  | Session.Sealing_abstract ->
      e.sealing <- Session.Transparent;
      Fun.protect
        ~finally:(fun () -> e.sealing <- Session.Sealing_abstract)
        (fun () -> bind_pattern ~lambda e ctx tree (Term.Var 0) domain)
  | _ -> bind_pattern ~lambda e ctx tree (Term.Var 0) domain);
  let result = continue (Context.hide e.defined ctx) in
  e.scoped_instances <- scoped_instances;
  e.scope <- scope;
  e.exports <- exports;
  e.defined <- defined;
  e.declared <- declared;
  e.private_ <- private_;
  result

(* A later operand can supply the domains in [λ f (@0 x y) (mk p) → …]
   or [λ f (mk x) (mk y) → …]. Inspect only a prefix ending in a
   record pattern. Leave all pattern and quantity checks to replay. *)
let waits_for_record_input (e : Session.state) (ctx : Context.t)
    (expr : Parse.expr) expected =
  match expr.form with
  (* A polymorphic map can get its input family from the next operand.
     Opening the pair early leaves its second field abstract, so a nested
     pattern cannot see the record's permission to split without eta. *)
  | Parse.Lambda
      ( ( [ { visibility = Explicit; pattern = Some _; type_ = None; _ } ]
        | [
            { visibility = Implicit; pattern = None; type_ = None; _ };
            { visibility = Explicit; pattern = Some _; type_ = None; _ };
          ] ),
        _ )
    when match Eval.force e.core expected with
         | Term.VPi ({ visibility = Implicit; erased = true; _ }, _, body) -> (
             let next =
               Eval.instantiate e.core body (Term.VRigid (ctx.level, []))
             in
             match Eval.force e.core next with
             | Term.VPi ({ visibility = Explicit; _ }, domain, _) -> (
                 match Eval.force e.core domain with
                 | Term.VFlex _ -> true
                 | _ -> false)
             | _ -> false)
         | _ -> false ->
      true
  (* A pair reconstructed under a pattern may take erased type
     parameters from the expected result. Inferring its constructor
     parameters before that result is known creates runtime holes. *)
  | Parse.Lambda
      ( [ { visibility = Explicit; pattern = Some _; type_ = None; _ } ],
        { form = Raw_app _; _ } )
    when e.compile_time = 0 && Options.erasure e.options -> (
      match Eval.force e.core expected with
      | Term.VPi ({ visibility = Explicit; _ }, _, body) -> (
          match
            Eval.force e.core
              (Eval.instantiate e.core body (Term.VRigid (ctx.level, [])))
          with
          | Term.VFlex _ ->
              List.exists
                (fun (b : Term.binder) ->
                  Term.tick e.core;
                  b.erased)
                ctx.binders
          | _ -> false)
      | _ -> false)
  (* In [λ f (@0 y p) → f [ y ] [ p ]], inferring f from its
     constructed arguments loses the dependency of p's type on y.
     Let the enclosing result supply the function's telescope. *)
  | Parse.Lambda
      ( {
          visibility = Explicit;
          names = [ name ];
          pattern = None;
          type_ = None;
          _;
        }
        :: { visibility = Explicit; erasure; pattern = None; type_ = None; _ }
        :: _,
        { form = Raw_app ({ form = Ident; first; last; _ } :: _ :: _); _ } )
    when Parse.is_erased erasure && first = last
         && Lex.matches e.tokens first (Session.text e name)
         &&
         match Eval.force e.core expected with
         | Term.VPi ({ visibility = Explicit; _ }, input, _) -> (
             match Eval.force e.core input with
             | Term.VFlex _ -> true
             | _ -> false)
         | _ -> false ->
      true
  | Parse.Lambda
      ( { visibility = Explicit; names = [ _ ]; pattern = None; type_ = None; _ }
        :: (_ :: _ :: _ as rest),
        _ ) -> (
      let rec patterns = function
        | [ { Parse.visibility = Explicit; pattern = Some _; type_ = None; _ } ]
          ->
            true
        | {
            Parse.visibility = Explicit;
            type_ = None;
            pattern;
            names;
            erasure;
            _;
          }
          :: tail
          when Option.is_some pattern
               || (match names with [ _ ] -> true | _ -> false)
                  && Parse.is_erased erasure ->
            Term.tick e.core;
            patterns tail
        | _ -> false
      in
      let rec waiting level result = function
        | [] -> false
        | (b : Parse.binding) :: tail -> (
            Term.tick e.core;
            match Eval.force e.core result with
            | Term.VFlex _ -> true
            | Term.VPi ({ visibility = Explicit; erased; _ }, domain, body)
              when erased || not (Parse.is_erased b.erasure) ->
                (Option.is_some b.pattern
                &&
                match Eval.force e.core domain with
                | Term.VFlex _ -> true
                | _ -> false)
                || tail <> []
                   && waiting (level + 1)
                        (Eval.instantiate e.core body (Term.VRigid (level, [])))
                        tail
            | _ -> false)
      in
      patterns rest
      &&
      match Eval.force e.core expected with
      | Term.VPi ({ visibility = Explicit; _ }, _, body) ->
          waiting (ctx.level + 1)
            (Eval.instantiate e.core body (Term.VRigid (ctx.level, [])))
            rest
      | _ -> false)
  (* In [λ f → record { value = f x .fst }], inferring the application
     before the input type is known can force a runtime argument
     even when the supplied function erases it. *)
  | Parse.Lambda
      ( [
          {
            visibility = Explicit;
            names = [ name ];
            pattern = None;
            type_ = None;
            _;
          };
        ],
        { form = Record_expr fields; _ } ) -> (
      let projected (_, (field : Parse.expr)) =
        Term.tick e.core;
        match field.form with
        | Parse.Raw_app
            ({ form = Ident; first; last; _ } :: _ :: { form = Dot _; _ } :: _)
          ->
            first = last && Lex.matches e.tokens first (Session.text e name)
        | _ -> false
      in
      List.exists projected fields
      &&
      match Eval.force e.core expected with
      | Term.VPi ({ visibility = Explicit; _ }, input, _) -> (
          match Eval.force e.core input with Term.VFlex _ -> true | _ -> false)
      | _ -> false)
  | _ -> false
