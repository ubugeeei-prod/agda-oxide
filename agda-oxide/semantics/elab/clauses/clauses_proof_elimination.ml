(* Whether a pattern of a row at [slot] stands at the split [variable],
   directly or through a variable it was unified with. *)
let at_split (e : Session.state) ctx variable slot =
  slot = variable
  ||
  match Eval.force e.core (Context.slot_value e.core ctx slot) with
  | Term.VRigid (other, []) -> other = variable
  | _ -> false

(* The rows of a branch of a split on [variable]. A row that has no
   constructor, literal, or dot pattern there is not exact in the branch
   (Agda's [isTrivialPattern] at the leaf). *)
let mark_inexact e ctx variable (rows : Session.row list) =
  let at = at_split e ctx variable in
  List.map
    (fun (row : Session.row) ->
      if
        row.inexact
        || List.exists (fun (_, slot) -> at slot) row.active
        || List.exists (fun (_, slot) -> at slot) row.dots
      then row
      else { row with Session.inexact = true })
    rows

(* A split demanded only by erased clauses is a compile-time operation.
   A later run-time row can still demand this split independently. *)
let erased_split e (p : Session.problem) variable =
  List.for_all
    (fun (row : Session.row) ->
      row.erased_pattern
      || not
           (List.exists
              (fun (_, slot) -> at_split e p.ctx variable slot)
              row.active))
    p.rows

(* Agda's [CoverageNoExactSplit], for a clause used at a leaf where it is not
   exact. *)
let inexact_clause e (p : Session.problem) (row : Session.row) =
  let node = row.rhs.node in
  match node.Session.catchall with
  | _ when not row.inexact -> ()
  | Session.Needed _ -> ()
  | Session.Marked token -> node.catchall <- Session.Needed token
  | Session.Unmarked ->
      (* A clause of a pattern-matching lambda starts at its first pattern. *)
      let token =
        match node.patterns with
        | first :: _ when Lex.kind e.Session.tokens node.token = Lex.Lambda ->
            first.Session.origin
        | _ -> node.token
      in
      (* Agda reports the clauses of a definition together, once. *)
      let message =
        "Exact splitting is enabled, but the following clauses could not be \
         preserved as definitional equalities in the translation to a case tree\n\
         when checking the definition of "
        ^ Term.short_name (Term.global e.core p.owner).Term.name
      in
      if
        not
          (List.exists
             (fun (report : Warnings.report) ->
               report.warning = CoverageNoExactSplit
               && String.equal report.message message)
             e.warnings)
      then Session.warn e token CoverageNoExactSplit message

exception Undecided_split of int * string

(* No split of a clause could be decided. A definition whose signature still
   has open metavariables may wait for them, as upstream postpones checking
   it. *)
exception Stuck_split of int * string

(* A pattern lambda can split a constructor field whose type is a
   projection from a postponed instance. Resolve that receiver in its
   original scope before inspecting the datatype. A pattern must never
   determine the instance by the constructor it names. *)
let rec resolve_split_domain e domain =
  match Heads.force_indexed_type e domain with
  | Term.VFlex (meta, spine)
    when List.exists
           (function Term.EProj _ -> true | Term.EApp _ -> false)
           spine
         && Instances.resolve_blocker e meta ->
      Term.tick e.Session.core;
      resolve_split_domain e domain
  | _ -> ()

(* The enclosing use of a local helper can constrain the carrier of a
   hidden record by an equation on its projection. Before the final split,
   expand that typed receiver and retry the equations. The constructor
   pattern supplies no information about the carrier. *)
let retry_projected_domain (e : Session.state) domain =
  match Eval.force e.core domain with
  | Term.VFlex (meta, Term.EProj (field, projection) :: _)
    when Metas.expand_projected_type e meta field projection ->
      Metas.settle_pending ~defer:true e
  | _ -> ()

(* Agda checks both the motive and the telescope after the scrutinee.
   A pending argument is still part of the motive's function type. *)
let check_fibrant_split e (p : Session.problem) variable data token =
  if
    Options.two_level e.Session.options
    && (match Session.datatype_of e data with
       | Some { Term.record = false; _ } -> true
       | _ -> false)
    && Indices.datatype_sort_is e data (function
         | Term.VUniverse _ | Term.VOmega _ -> true
         | _ -> false)
  then (
    let permitted ctx ~domain type_ =
      match Option.map (Eval.force e.core) (Session.type_of e ctx type_) with
      | Some
          (Term.VSort
            ( Term.VUniverse _ | Term.VOmega _ | Term.VProposition _
            | Term.VProposition_omega _ )) ->
          true
      | Some (Term.VSort Term.VInterval_universe) -> domain
      | _ -> false
    in
    (* A trailing unannotated binder can have a known sort before its
       domain is solved. Its own outstanding universe obligation still
       checks the solution. The interval exception for these binders is
       also a permitted domain. Inspect the codomain under a fresh slot. *)
    let pending_binder () =
      match Eval.force e.core p.target with
      | Term.VPi (binder, domain, body) when e.defer_local_types -> (
          match Eval.force e.core domain with
          | Term.VFlex (meta, args)
            when List.exists
                   (fun obligation ->
                     Term.tick e.core;
                     match
                       ( obligation.Session.obligation_meta,
                         obligation.obligation_type )
                     with
                     | Term.VFlex (id, original), Term.VSort (Term.VUniverse _)
                       ->
                         obligation.obligation_binder && id = meta
                         && List.equal
                              (fun a b ->
                                Term.tick e.core;
                                match (a, b) with
                                | Term.EApp _, Term.EApp _ -> true
                                | _ -> false)
                              original args
                     | _ -> false)
                   e.obligations -> (
              let inner = Session.bind e p.ctx "" binder domain in
              let result =
                Eval.instantiate e.core body (Term.VRigid (p.ctx.level, []))
              in
              match
                Option.map (Eval.force e.core) (Session.type_of e inner result)
              with
              | Some (Term.VSort (Term.VUniverse _ | Term.VOmega _)) -> true
              | _ -> false)
          | _ -> false)
      | _ -> false
    in
    let reject target =
      raise
        (Undecided_split
           ( token,
             "Cannot eliminate fibrant type "
             ^ Session.show e p.ctx (Context.slot_type p.ctx variable)
             ^ " unless " ^ target ^ " is also fibrant" ))
    in
    (* A level metavariable in the codomain can block the exact sort of
       a Pi. Two ordinary fibrant sorts still form a fibrant function
       type at every level, including a dependent omega. The interval
       domain exception does not extend to an unknown codomain level. *)
    let fibrant_function () =
      match Eval.force e.core p.target with
      | Term.VPi (binder, domain, body)
        when permitted p.ctx ~domain:false domain ->
          let inner = Session.bind e p.ctx "" binder domain in
          permitted inner ~domain:false
            (Eval.instantiate e.core body (Term.VRigid (p.ctx.level, [])))
      | _ -> false
    in
    if
      not
        (permitted p.ctx ~domain:false p.target
        || pending_binder () || fibrant_function ())
    then reject "target type";
    let rec check count = function
      | ty :: rest when count > 0 ->
          Term.tick e.core;
          if not (permitted p.ctx ~domain:true ty) then
            reject ("context type " ^ Session.show e p.ctx ty);
          check (count - 1) rest
      | _ -> ()
    in
    check (p.ctx.level - variable - 1) p.ctx.types)

let proposition_datatype e data =
  Indices.datatype_sort_is e data (function
    | Term.VProposition _ | Term.VProposition_omega _ -> true
    | _ -> false)

(* Agda builds an indexed transport clause when a split can solve its index
   by substitution. This recognizes one bare-variable equation in Set with
   a nullary constructor and a Set context after the solved variable. *)
let has_variable_index_transport (e : Session.state) (p : Session.problem)
    variable data cases =
  match
    ( Session.datatype_of e data,
      Eval.force e.core (Context.slot_type p.ctx variable) )
  with
  | ( Some { Term.record = false; Term.indices = 1; _ },
      Term.VDef (_, Term.EApp index :: _) )
    when Indices.datatype_sort_is e data (function
           | Term.VUniverse _ -> true
           | _ -> false) -> (
      let index = Eval.force_operand e.core index in
      match Eval.force e.core index with
      | Term.VRigid (index, [])
        when index < variable && Context.slot_bound p.ctx index ->
          let rec in_set remaining = function
            | _ when remaining = 0 -> true
            | domain :: rest -> (
                Term.tick e.core;
                match
                  Option.map (Eval.force e.core)
                    (Session.type_of e p.ctx domain)
                with
                | Some (Term.VSort (Term.VUniverse _)) ->
                    in_set (remaining - 1) rest
                | _ -> false)
            | [] -> false
          in
          in_set (variable - index)
            (Context.drop (p.ctx.level - variable) p.ctx.types)
          && Array.exists
               (function
                 | _, 0, Indices.Refined (ctx, _) ->
                     not (Context.slot_bound ctx index)
                 | _ -> false)
               cases
      | _ -> false)
  | _ -> false

(* The transport fills arguments after the split, including trailing
   arguments that the case compiler has yet to introduce. Agda's telescope
   filler refuses Prop and Propω even when the family of types is constant. *)
let check_prop_transport e (p : Session.problem) (row : Session.row) variable
    data cases =
  if
    Options.prop e.Session.options
    && (Options.cubical_compatible e.options
       || Options.cubical e.options <> `None)
  then
    let prop_domain ctx domain =
      Term.tick e.core;
      match Option.map (Eval.force e.core) (Session.type_of e ctx domain) with
      | Some
          (Term.VSort
            ((Term.VProposition _ | Term.VProposition_omega _) as sort)) ->
          Some (ctx, domain, sort)
      | _ -> None
    in
    let rec check_tail ctx type_ =
      match type_ with
      | Term.VPi (binder, domain, closure) -> (
          match prop_domain ctx domain with
          | Some _ as found -> found
          | None -> (
              let body =
                Eval.instantiate e.core closure
                  (Term.VRigid (ctx.Context.level, []))
              in
              match Eval.force e.core body with
              | Term.VPi _ as tail ->
                  check_tail (Session.bind e ctx "" binder domain) tail
              | _ -> None))
      | _ -> None
    in
    let suffix =
      List.rev (Context.take (p.ctx.level - variable - 1) p.ctx.types)
    in
    let proof =
      match List.find_map (prop_domain p.ctx) suffix with
      | Some _ as found -> found
      | None -> check_tail p.ctx (Eval.force e.core p.target)
    in
    match proof with
    | Some (ctx, domain, sort)
      when has_variable_index_transport e p variable data cases ->
        let function_name =
          Term.short_name (Term.global e.core p.owner).Term.name
        in
        Session.fail e row.rhs.node.token
          ("cannot generate a transport clause for " ^ function_name
         ^ ": a later argument has type " ^ Session.show e ctx domain ^ " in "
          ^ Session.show e ctx (Term.VSort sort))
    | _ -> ()

(* Whether [slot] is [variable] or an alias that a decomposed constructor
   introduced for it. *)
let aliases e (p : Session.problem) variable slot =
  slot = variable
  ||
  match Context.slot_value e.Session.core p.ctx slot with
  | Term.VRigid (other, []) -> other = variable
  | _ -> false

(* A decomposed irrelevant field can carry evidence for unification, but
   its erased alias is never a variable to split. *)
let erased_field e (p : Session.problem) slot =
  (not (Context.slot_bound p.ctx slot))
  && (Context.slot_binder p.ctx slot).Term.irrelevant
  &&
  match Context.slot_value e.Session.core p.ctx slot with
  | Term.VDef (erased, _) -> erased = Term.erased
  | _ -> false

let empty_argument e (p : Session.problem) =
  let rec find slot =
    if slot >= p.ctx.level then None
    else if Context.slot_bound p.ctx slot && Indices.uninhabited e p slot then
      match Eval.force e.Session.core (Context.slot_type p.ctx slot) with
      | Term.VDef (data, _) ->
          let info = Option.get (Session.datatype_of e data) in
          Some
            (Term.Split
               {
                 slot;
                 data;
                 branches =
                   Iarray.init (Array.length info.Term.constructors) (fun _ ->
                       None);
                 index_refinements = None;
               })
      | _ -> raise (Term.Internal "empty slot type")
    else if erased_field e p slot && Indices.uninhabited e p slot then
      (* An irrelevant field cannot be split, but its empty type still
         leaves no value for this case. *)
      Some Term.Unreachable
    else find (slot + 1)
  in
  find p.flexible

(* Keep data shapes and variables determined by index equations on variables
   that were already in scope. Newly introduced fields have their own branch
   slots. *)
let index_refinements (e : Session.state) (before : Session.ctx) split
    (after : Session.ctx) =
  let fields = after.Context.level - before.Context.level in
  (* Under --sized-types the successor of sizes is a constructor here, as
     in Agda's termination checker ([termToPattern]). *)
  let successor =
    match Session.builtin e "SIZESUC" with
    | Some id when Options.sized_types e.options -> id
    | _ -> -1
  in
  let rec structural ?(dots = true) value =
    Term.tick e.core;
    match Eval.force e.core value with
    | Term.VLit (Term.Nat _ | Term.Wide_nat _) | Term.VRigid (_, []) -> true
    | Term.VDef (id, [ Term.EApp inner ]) when id = successor ->
        let inner = Eval.force_operand e.core inner in
        structural ~dots inner
    | Term.VBlocked (id, (_ :: _ as spine), k)
      when dots && k = Term.rigid && id >= 0 && e.core.faces.path < 0
           && Session.Ids.length e.session.higher_inductive = 0
           && Session.copied_from e.session id < 0
           && (not (Session.Ids.mem e.session.fields id))
           && (not (Session.Ids.mem e.session.inline id))
           && (not (Eval.rewriting_active e.core))
           && not (Term.global e.core id).Term.sealed -> (
        (* Agda's [termToPattern] retains a rigid application as a dot.
           A checked index can identify that whole application, never one
           of its arguments. Preserve only first-order inputs. *)
        match (Term.global e.core id).Term.definition with
        | Term.Function { tree = Some _; builtin = None; _ } ->
            List.for_all
              (function
                | Term.EApp arg ->
                    structural ~dots:false (Eval.force_operand e.core arg)
                | Term.EProj _ -> false)
              spine
        | _ -> false)
    | Term.VCon (id, args) -> (
        let constructor = Session.constructor_of e id in
        match Session.datatype_of e constructor.Term.datatype with
        | Some info
          when (not info.Term.record)
               || Term.eta_record e.core constructor.datatype
                  && not
                       (Session.Ids.mem e.session.coinductive
                          constructor.datatype) ->
            (* An eta wrapper preserves the shapes in its fields, even at the
               root of an index. Only data inside it can witness descent. *)
            List.length args = constructor.fields
            && Eval.for_all_values e.core (structural ~dots) args
        | _ -> false)
    | _ -> false
  in
  let rec collect index found before_bound after_bound values =
    match (before_bound, after_bound, values) with
    | [], [], [] -> List.rev found
    | was_bound :: before, bound :: after_bound, value :: values ->
        let value = Eval.force_operand e.core value in
        Term.tick e.core;
        let found =
          if was_bound && (not bound) && index <> split then
            match Eval.force e.core value with
            | ( Term.VLit (Term.Nat _ | Term.Wide_nat _)
              | Term.VCon _ | Term.VDef _ | Term.VBlocked _ ) as shape
              when structural shape ->
                (index, Session.quote e after shape) :: found
            (* An index equation can also identify two variables. *)
            | Term.VRigid (_, []) as alias ->
                (index, Session.quote e after alias) :: found
            | _ -> found
          else found
        in
        collect (index + 1) found before after_bound values
    | _ -> raise (Term.Internal "index refinement context")
  in
  let after_bound = Context.drop fields after.bound in
  if after_bound == before.bound then []
  else
    collect fields [] before.bound after_bound (Context.drop fields after.env)

(* The branch environment also contains fields from earlier splits.
   Keep their refined constructors in the owner's argument slots, but
   do not pass the fields themselves as additional arguments. *)
let owner_arguments (e : Session.state) (p : Session.problem) env =
  let rec collect slot exposed args = function
    | [] -> (
        match exposed with
        | [] -> args
        | _ -> raise (Term.Internal "missing path owner argument"))
    | (value as cell) :: rest -> (
        let value = Eval.force_operand e.core value in
        Term.tick e.core;
        match exposed with
        | arg :: tail when arg.Session.exposed_slot = slot ->
            collect (slot - 1) tail (value :: args) rest
        | _ when slot < p.flexible -> Eval.rev_values e.core (cell :: rest) args
        | _ -> collect (slot - 1) exposed args rest)
  in
  collect (p.ctx.level - 1) p.exposed [] env

(* The owner is still under construction. A direct face can already
   run a checked point or line branch, even at a generic position. *)
let boundary_call (e : Session.state) (p : Session.problem) token data points
    variable env =
  let args = owner_arguments e p env in
  let earlier id fields =
    let info = Session.constructor_of e id in
    if info.Term.datatype <> data then
      Session.unsupported e token "a foreign path endpoint";
    match points.(info.ordinal) with
    | Some (count, tree) when List.compare_length_with fields count = 0 ->
        Eval.run e.core p.owner tree
          (Eval.push_fields fields env)
          (p.ctx.level + count) [] args
    | _ -> Session.unsupported e token "a forward path endpoint"
  in
  match
    Eval.force_operand e.core (List.nth env (p.ctx.level - 1 - variable))
  with
  | Term.VCon (id, fields) -> earlier id fields
  | value -> (
      match Eval.path_constructor e.core value with
      | Some (id, fields, _) -> earlier id fields
      | None -> Eval.apply_global e.core p.owner args)

let path_boundary interval_slot at_zero at_one =
  { Session.interval_slot; abstracted_at = None; at_zero; at_one }

(* Recheck completed calls in the refined environment. Expanding them
   inside a binder, data parameter or equality index can duplicate proofs. *)
let refresh_target e ctx target =
  let core = e.Session.core in
  let quote =
    if
      (e.nesting > 1
      || e.unfolding.block < 0
         && (not (e.unfolding.abstract || e.unfolding.everything))
         && Session.Ids.length e.session.macros = 0
         &&
         match target with
         | Term.VPi _ -> true
         | Term.VDef (id, _ :: _)
           when id >= 0 && id < core.scope.completed_globals -> (
             match Session.datatype_of e id with
             | Some ({ Term.record = false; defined = true; _ } as data) -> (
                 match (data.indices, data.constructors) with
                 | 0, _ -> true
                 | 2, [| c |] -> (Session.constructor_of e c).Term.fields = 1
                 | _ -> false)
             | _ -> false)
         | _ -> false)
      && core.call_inference = Term.Unique
      && core.faces.path < 0
      && (not (core.scope.reading_line || core.scope.reading_endpoint))
      && core.scope.completed_globals > 0
    then Eval.quote_let
    else Eval.quote_signature
  in
  Eval.eval core ctx.Context.env (quote core ctx.level target)

let apply_endpoint (e : Session.state) p ctx boundary endpoint =
  let first =
    Option.value boundary.Session.abstracted_at
      ~default:(boundary.interval_slot + 1)
  in
  let rec later reversed = function
    | [] -> reversed
    | arg :: rest ->
        Term.tick e.core;
        let slot = arg.Session.exposed_slot in
        later
          (if slot >= first then Context.slot_value e.core ctx slot :: reversed
           else reversed)
          rest
  in
  List.fold_left (Eval.apply e.core)
    (refresh_target e ctx endpoint)
    (later [] p.Session.exposed)

(* Restrict one coordinate, leaving every other coordinate generic.
   A field split rebuilds the surrounding constructors first. *)
let recursive_boundary e (p : Session.problem) ctx fields slot call =
  let face name =
    let point =
      match Session.builtin e name with
      | Some id -> Term.VDef (id, [])
      | None -> raise (Term.Internal "a path split without its endpoints")
    in
    let at = Session.refine e ctx ~flexible:p.flexible slot point in
    call (Context.drop fields at.Context.env)
  in
  path_boundary slot (face "IZERO") (face "IONE")

let public_owner e owner =
  let definition = Term.global e.Session.core owner in
  match Scope.find e.exports (Term.short_name definition.Term.name) with
  | Some { entity = Session.Global { id; _ }; _ } -> id = owner
  | _ -> false

(* An interval in a missing branch must be a path argument of the
   declaration itself. Refining an earlier constructor can expose a
   path in just this branch, where no clause ever bound its interval. *)
let declared_path_argument e (p : Session.problem) =
  let arity = p.flexible + List.length p.exposed in
  let rec reach slot type_ =
    Term.tick e.Session.core;
    if slot = arity then Option.is_some (Session.path_type e type_)
    else
      let arg = Term.VRigid (slot, []) in
      match Eval.force e.core type_ with
      | Term.VPi (_, _, closure) ->
          reach (slot + 1) (Eval.instantiate e.core closure arg)
      | other -> (
          match Session.path_type e other with
          | Some (_, family, _, _) ->
              reach (slot + 1) (Eval.apply e.core family arg)
          | None -> false)
  in
  reach 0 (Term.global e.core p.owner).Term.type_value

(* An indexed constructor split can generate a transport of the result.
   A runtime transport cannot use an erased variable as its type family.
   Check on both sides of refinement, which can replace an erased index
   with a relevant one. *)
let check_indexed_motive e (row : Session.row) token before target after result
    =
  if
    Options.erasure e.Session.options
    && e.compile_time = 0 && (not row.erased_pattern)
    && (Options.without_k e.options || Options.cubical_compatible e.options)
  then (
    let rec erased_head ctx type_ =
      Term.tick e.core;
      match Eval.force e.core type_ with
      | (Term.VRigid (slot, []) | Term.VRigid (slot, Term.EApp _ :: _))
        when slot >= 0 && slot < ctx.Context.level ->
          (Context.slot_binder ctx slot).erased
      | Term.VPi (binder, domain, _) ->
          (not binder.erased) && erased_head ctx domain
      | _ -> false
    in
    let rec check ctx type_ patterns =
      Term.tick e.core;
      match (patterns, Eval.force e.core type_) with
      | pattern :: rest, Term.VPi (binder, domain, body) ->
          let patterns =
            if
              Patterns.matches_argument binder pattern.Session.visibility
                pattern.argument
            then rest
            else patterns
          in
          let slot = ctx.Context.level in
          let ctx = Session.bind e ctx binder.name binder domain in
          check ctx
            (Eval.instantiate e.core body (Term.VRigid (slot, [])))
            patterns
      | [], _ when erased_head ctx type_ ->
          Session.fail e token
            ("This clause has target type " ^ Session.show e ctx type_
           ^ " which is not usable at the required modality")
      | _ -> ()
    in
    check after result row.rest;
    check before target row.rest)

(* Agda's coverage checker tries strict patterns before lazy ones. A
   constructor inferred by index unification in one row makes that
   column lazy across rows. Recognize a direct index followed by a
   constructor column before splitting the index from the first row. *)
let lazy_index (e : Session.state) (p : Session.problem) slot =
  let forced (_, _, outcome) =
    Term.tick e.core;
    match outcome with
    | Indices.Refined (ctx, _) -> Option.is_some (Patterns.canonical e ctx slot)
    | Indices.Undecided _ | Indices.Excluded -> false
  in
  let rec candidates inferred = function
    | [] -> inferred
    | (row : Session.row) :: rows -> (
        Term.tick e.core;
        match row.rest with
        | {
            Session.pattern = Session.P_con _;
            visibility = Term.Explicit;
            argument = None;
            _;
          }
          :: _ ->
            candidates (inferred || row.active = []) rows
        | _ -> false)
  in
  slot >= p.flexible
  && Indices.direct_argument p slot
  && candidates false p.rows
  && (let binder = Context.slot_binder p.ctx slot in
      not (binder.Term.erased || binder.irrelevant))
  &&
  match Eval.force e.core p.target with
  | Term.VPi
      ( { visibility = Term.Explicit; erased = false; irrelevant = false; _ },
        domain,
        _ ) -> (
      match Eval.observed e.core (Eval.force e.core domain) with
      | Term.VDef
          (data, Term.EApp { Term.operand_raw = Term.VRigid (index, []) } :: _)
        when index = slot -> (
          match Session.datatype_of e data with
          | Some { Term.indices = 1; _ } -> (
              match Indices.cases_of_type e p.ctx ~flexible:0 domain with
              | Some (_, cases) ->
                  Array.length cases > 0 && Array.for_all forced cases
              | None -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false
