include Eval_deferred
include Eval_faces
include Eval_fields
include Eval_glue
include Eval_identity
include Eval_interval
include Eval_levels
include Eval_limits
include Eval_literals
include Eval_naturals
include Eval_paths
include Eval_primitives
include Eval_projection
include Eval_quotation
include Eval_readback
include Eval_rewriting
include Eval_sealed
include Eval_operands
module Abstractions = Eval_abstractions
module Application = Eval_application
module Clauses = Eval_clauses
module Deferred = Eval_deferred
module Faces = Eval_faces
module Fields = Eval_fields
module Fibres = Eval_fibres
module Function = Eval_function
module Glue = Eval_glue
module Identity = Eval_identity
module Interval = Eval_interval
module Levels = Eval_levels
module Limits = Eval_limits
module Retained = Eval_retained
module Literals = Eval_literals
module Naturals = Eval_naturals
module Operands = Eval_operands
module Paths = Eval_paths
module Primitives = Eval_primitives
module Projection = Eval_projection
module Quotation = Eval_quotation
module Readback = Eval_readback
module Compositions = Eval_compositions
module Repeats = Eval_repeats
module Rewriting = Eval_rewriting
module Sealed = Eval_sealed
module Transport = Eval_transport

(* Share one stateless record of recursive entry points across rules. *)
let rec engine : Operands.engine @ portable =
  {
    eval;
    apply;
    force;
    apply_all;
    instantiate;
    apply_global;
    project;
    eval_application_from;
    leaf_body;
    leaf_eval;
    apply_body;
    open_record_line;
  }

and eval st env term =
  match term with
  | Term.Var index -> read_cell st env index
  | Term.Def id -> Sealed.global_value engine st id
  | Term.Con id ->
      if id = st.Term.nat_zero then Term.VLit (Term.Nat 0)
      else Term.VCon (id, [])
  | Term.Meta id -> (
      match st.metas.(id).Term.solution with
      | Some value -> value
      | None -> Term.VFlex (id, []))
  | Term.Lam (binder, body) -> Term.VLam (binder, { Term.env; Term.body })
  | Term.Pi (binder, domain, body) ->
      Term.VPi (binder, eval st env domain, { Term.env; Term.body })
  | (Term.App _ | Term.Proj _) when Calls.needs_expression_scope st ->
      Calls.within st (fun () -> eval st env term)
  (* A dependent path family [fun i -> B (p i)] can become constant
     after solving B. Only skip the checked argument if a bounded walk
     proves that the lambda never reads its binding. *)
  | Term.App (Term.Var index, operand)
    when Fields.path_application st operand
         && st.operand_capture = None
         && not (rewriting_active st) ->
      let fn =
        match read_cell st env index with
        | Term.VFlex _ as v -> Application.force engine st v
        | v -> v
      in
      let argument =
        match fn with
        | Term.VLam (_, c) when term_slots 0 c.Term.body land 1 = 0 ->
            Term.VDef (Term.erased, [])
        | _ -> eval st env operand
      in
      Application.apply engine st fn argument
  (* Readback can share both occurrences of a large argument. In this
     binary call they are evaluated consecutively in the same environment.
     Preserve both argument positions, even when the function is stuck. *)
  | Term.App (Term.App ((Term.Def _ as fn), (Term.App _ as x)), y)
    when x == y && st.operand_capture = None && not (rewriting_active st) ->
      let arg = eval st env x in
      eval_application_from st env env 0 fn arg [ arg ]
  | Term.App (Term.App (head, Term.Var previous), Term.Var index)
    when previous = index + 1
         && st.operand_capture = None
         && st.call_inference = Term.Unique -> (
      let supplied = drop_variables env index in
      match supplied with
      | _ :: _ :: tail ->
          Application.eval_variable_call engine st env supplied tail index head
      | _ -> raise (Term.Internal "unbound variable"))
  | Term.App
      ((Term.App (Term.App (Term.Def id, a), b) as fn), (Term.App _ as arg))
    when st.call_inference = Term.Unique
         && st.operand_capture = None
         && not (rewriting_active st) -> (
      let result = descending_result st id in
      if result < 0 then
        Deferred.eval_index_or_apply engine st env term fn id a b arg
          Application.eval_application
      else
        let y = eval st env b in
        let x = eval st env a in
        match (x, y) with
        | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as n),
            Term.VLit ((Term.Nat _ | Term.Wide_nat _) as m) )
          when Term.compare_literals n m < 0 ->
            Term.tick st;
            eval st [] (Term.Con result)
        | _ -> Sealed.apply_global engine st id [ x; y; eval st env arg ])
  | Term.App (_, operand)
    when st.Term.demand_depth > 0 && maybe_costly operand
         && demand_head st term [] >= 0 ->
      Deferred.demand_call engine st env (demand_head st term []) term []
  | Term.App (fn, operand) -> (
      (* Most operands are variables: read them without the stack check,
         poll, and dispatch that a call to [eval] pays on entry. *)
      let argument =
        match (fn, operand) with
        | _, Term.Var index -> read_cell st env index
        | Term.App (Term.Con c, _), Term.App _ ->
            Deferred.second_field engine st env c operand
        | (Term.App _ | Term.Var _), Term.App _
          when Deferred.discarded_call st env fn operand ->
            Deferred.unread
        | _ -> eval st env operand
      in
      match fn with
      | Term.App _ | Term.Def _ -> (
          match st.operand_capture with
          | Some capture ->
              Quotation.captured_application engine st capture env fn operand
                argument
          | None ->
              Deferred.start_application engine st env fn operand argument
                Application.eval_application)
      | _ -> Application.apply engine st (eval st env fn) argument)
  | Term.Proj (Term.Var slot, field, projection) ->
      Projection.project engine st (read_cell st env slot) field projection
  | Term.Proj (Term.Proj (Term.App ((Term.Proj _ as fn), arg), i, p), j, q)
    when st.operand_capture = None && not (rewriting_active st) ->
      Projection.project_application engine st env fn arg i p j q
  | Term.Proj (Term.App ((Term.Proj _ as fn), arg), i, p)
    when st.operand_capture = None && not (rewriting_active st) ->
      Projection.project_application engine st env fn arg i p (-1) (-1)
  | Term.Proj (record, field, projection) ->
      Projection.project engine st (eval st env record) field projection
  | Term.Sort sort -> Term.VSort (Levels.eval_sort engine st env sort)
  | Term.Lit literal -> Term.VLit literal

(* Reading a spine from right to left often visits the enclosing
   variables in order. [tail] is [env] without its first [next] cells.
   Read each ascending run in one pass, restarting for earlier slots. *)
and eval_application_from st env tail next head first rest =
  match head with
  | Term.App (fn, Term.Var index) -> (
      let cursor =
        if index = next then tail
        else if index > next then drop_variables tail (index - next)
        else drop_variables env index
      in
      match cursor with
      | value :: tail ->
          eval_application_from st env tail (index + 1) fn
            (force_operand st value) (first :: rest)
      | [] -> raise (Term.Internal "unbound variable"))
  | Term.App (fn, argument) ->
      Deferred.collect_argument engine st env tail next head fn argument first
        rest
  | Term.Def id -> (
      let global = st.Term.globals.(id) in
      match global.Term.definition with
      | Term.Function _ when Sealed.indirect_call st id global ->
          Sealed.closed_call engine st id (first :: rest)
      | Term.Function
          { Term.tree = Some (Term.Bind tree); Term.builtin = None; _ }
        when direct_case_entry st.evaluation global.call_plan rest ->
          (* The collector already holds [first] outside [rest]. A body can
             use its bindings immediately. Other nodes can get stuck or
             rewrite and need the original call, including surplus arguments. *)
          Term.enter st;
          let value =
            match global.call_plan with
            | Term.Field_call plan when plan.after_first == tree -> (
                let #(record, surplus) =
                  field_argument plan.remaining_binders first rest
                in
                match record with
                | This record ->
                    Term.tick st;
                    Application.apply_all engine st
                      (Projection.project engine st record plan.field
                         plan.projection)
                      surplus
                | Null ->
                    let all = first :: rest in
                    Rewriting.stuck_run engine st id all
                      (Term.VDef (id, Term.spine_of all)))
            | _ -> (
                match rest with
                | [] ->
                    Clauses.run engine st id tree
                      [ { Term.operand_raw = first } ]
                      1 [] [ first ]
                | _ -> (
                    let #(leaf, env, size, surplus) =
                      bind_call tree [ { Term.operand_raw = first } ] 1 rest
                    in
                    match leaf with
                    | Term.Body body ->
                        Clauses.leaf_body engine st id body env surplus
                    | _ ->
                        Clauses.run engine st id leaf env size surplus
                          (first :: rest)))
          in
          st.depth <- st.depth - 1;
          Sealed.retain_unique st id first rest value
      | Term.Primitive Term.Level_suc when rest = [] ->
          Levels.level_successor engine st first
      | Term.Primitive Term.Level_max as definition -> (
          match rest with
          | [ right ] -> Levels.level_maximum engine st first right
          | _ -> Sealed.apply_definition engine st id definition (first :: rest)
          )
      | (Term.Axiom | Term.Datatype _) as definition when rewriting_active st ->
          Sealed.apply_definition engine st id definition (first :: rest)
      | Term.Axiom | Term.Datatype _ ->
          (* Without rewrite rules, nothing is live across the spine. *)
          Term.VDef
            ( id,
              List.fold_left
                (fun spine value ->
                  Term.EApp { Term.operand_raw = value } :: spine)
                [ Term.EApp { Term.operand_raw = first } ]
                rest )
      | Term.Function _ -> Sealed.apply_global engine st id (first :: rest)
      | definition ->
          Sealed.apply_definition engine st id definition (first :: rest))
  (* A plain constructor conses each operand onto its fields. Build
     the final field list directly, leaving numeral forcing to [apply]. *)
  | Term.Con id when id <> st.nat_zero && id <> st.nat_suc ->
      Term.VCon (id, rev_operands rest [ { Term.operand_raw = first } ])
  | _ -> Application.apply_from engine st (eval st env head) first rest

and apply_global st id arguments = Sealed.apply_global engine st id arguments

and leaf_body st id body env arguments =
  Clauses.leaf_body engine st id body env arguments

and leaf_eval st id env body = Clauses.leaf_eval engine st id env body

and instantiate st closure argument =
  Application.instantiate engine st closure argument

and apply_all st fn arguments = Application.apply_all engine st fn arguments

and apply_body st env body argument rest =
  Application.apply_body engine st env body argument rest

and apply st fn argument =
  Application.apply_resuming Sealed.resume engine st fn argument

and project st record field projection =
  Projection.project engine st record field projection

and open_record_line st family = Fields.open_record_line engine st family
and force st value = Application.force engine st value

let observed st value = Eval_observation.observed force st value
let observed_spine st spine = Eval_observation.observed_spine force st spine
let observed_fields st fields = Eval_observation.observed_fields force st fields

let eval_variable_call st env supplied tail index head =
  Application.eval_variable_call engine st env supplied tail index head

let eval_meta_slice st id supplied tail count =
  Application.eval_meta_slice engine st id supplied tail count

let eval_application st env head first rest =
  Application.eval_application engine st env head first rest

let eval_path st env id level family left right path first rest =
  Application.eval_path engine st env id level family left right path first rest

let stuck_path st env id level family left right original first point path rest
    =
  Application.stuck_path engine st env id level family left right original first
    point path rest

let instantiate_body st env body argument =
  Application.instantiate_body engine st env body argument

let apply_from st fn argument rest =
  Application.apply_from engine st fn argument rest

let path_constructor st value = Application.path_constructor engine st value

let apply_with_operand st fn argument operand =
  Application.apply_with_operand engine st fn argument operand

let apply_elim st value elim = Application.apply_elim engine st value elim
let apply_spine st value spine = Application.apply_spine engine st value spine
let expose_solution st value = Application.expose_solution engine st value
let reapply st id spine = Application.reapply engine st id spine

let force_field_transport st id spine =
  Application.force_field_transport engine st id spine

let case_body st body env arguments =
  Clauses.case_body engine st body env arguments

let field_parameters st env parameters =
  Clauses.field_parameters engine st env parameters

let run st id tree env size arguments all =
  Clauses.run engine st id tree env size arguments all

let run_literal st id slot cases fallback env size arguments all =
  Clauses.run_literal engine st id slot cases fallback env size arguments all

let demand_operand st env tail next head fn argument first rest =
  Deferred.demand_operand engine st env tail next head fn argument first rest

let demand_call st env id term evaluated =
  Deferred.demand_call engine st env id term evaluated

let demand_run st env id all demand cells size remaining =
  Deferred.demand_run engine st env id all demand cells size remaining

let demand_branch st env id all branches ordinal fields cells size remaining =
  Deferred.demand_branch engine st env id all branches ordinal fields cells size
    remaining

let demand_fallback st env id all =
  Deferred.demand_fallback engine st env id all

let demand_values st env cells = Deferred.demand_values engine st env cells

let demand_env st env cells reads =
  Deferred.demand_env engine st env cells reads

let demand_force st env cell = Deferred.demand_force engine st env cell

let composition st id names level type_ face sides base rest arguments =
  Faces.composition engine st id names level type_ face sides base rest
    arguments

let compose_successors st id level type_ face sides base arguments =
  Faces.compose_successors engine st id level type_ face sides base arguments

let nat_walls st literal peel size sides =
  Faces.nat_walls engine st literal peel size sides

let heterogeneous_composition st ~transport ~composition names level family face
    sides base rest =
  Faces.heterogeneous_composition engine st ~transport ~composition names level
    family face sides base rest

let split_path_composition st fn data comp face sides base rest codomain =
  Faces.split_path_composition engine st fn data comp face sides base rest
    codomain

let split_composition st fn data comp face sides base rest slot env projection =
  Faces.split_composition engine st fn data comp face sides base rest slot env
    projection

let project_composition st id spine head parameters face sides base field
    projection =
  Compositions.project_composition engine st id spine head parameters face sides
    base field projection

let transport_second st id names size face la a lb b first second =
  Fields.transport_second engine st id names size face la a lb b first second

let project_transport st ~defer id spine family face base field projection =
  Fields.project_transport engine st ~defer id spine family face base field
    projection

let project_transport_line st ~defer id spine family face base field projection
    =
  Fields.project_transport_line engine st ~defer id spine family face base field
    projection

let transport_field st id size face level arg field =
  Function.transport_field engine st id size face level arg field

let abstract_line st size = Function.abstract_line engine st size

let close_transport_line st size ordinary value =
  Function.close_transport_line engine st size ordinary value

let endpoint_faces st size face = Function.endpoint_faces engine st size face

let transport_line st names size line =
  Function.transport_line engine st names size line

let type_in_universe st level value =
  Function.type_in_universe engine st level value

let transport_function st id names size level levels face base domain codomain
    argument =
  Function.transport_function engine st id names size level levels face base
    domain codomain argument

let transport_universe st id names size la sides a base =
  Glue.transport_universe engine st id names size la sides a base

let transport_uniform_glue st names size kit la lt a face side equiv extent base
    =
  Glue.transport_uniform_glue engine st names size kit la lt a face side equiv
    extent base

let transport_glue st id names size kit family la lt a side equiv base =
  Glue.transport_glue engine st id names size kit family la lt a side equiv base

let glue_select st snd inputs body point erased =
  Glue.glue_select engine st snd inputs body point erased

let glue_forward st field projection base e =
  Glue.glue_forward engine st field projection base e

let glue_centre st kit transported final =
  Glue.glue_centre engine st kit transported final

let identity_split st data fn = Identity.identity_split engine st data fn

let identity_line st names level carrier base kind =
  Identity.identity_line engine st names level carrier base kind

let same_endpoint st u v = Identity.same_endpoint engine st u v

let identity_index st names data con endpoint proof =
  Identity.identity_index engine st names data con endpoint proof

let observed_tag st id data slot scrutinee =
  Identity.observed_tag engine st id data slot scrutinee

let split_index_transport st fn data slot env args =
  Identity.split_index_transport engine st fn data slot env args

let eliminate_type_index st names slot branch result codomain carrier x index
    args =
  Identity.eliminate_type_index engine st names slot branch result codomain
    carrier x index args

let closed_point st v = Identity.closed_point engine st v

let eliminate_index st root fn slot a env args branch result codomain names make
    x index base depth =
  Identity.eliminate_index engine st root fn slot a env args branch result
    codomain names make x index base depth

let erase_endpoints st left right =
  Interval.erase_endpoints engine st left right

let apply_injective st id refl arguments =
  Interval.apply_injective engine st id refl arguments

let interval_connection st id primitive left right arguments =
  Interval.interval_connection engine st id primitive left right arguments

let interval_negation st id names operand arguments =
  Interval.interval_negation engine st id names operand arguments

let face_forall st id names line arguments =
  Interval.face_forall engine st id names line arguments

let uniform_face st names size body =
  Interval.uniform_face engine st names size body

let project_field_call st record field projection =
  Interval.project_field_call engine st record field projection

let glue_image st equiv_fun la lt base family equiv element =
  Interval.glue_image engine st equiv_fun la lt base family equiv element

let transport_back st names transport level family element =
  Interval.transport_back engine st names transport level family element

let transport_side st names transport ~reverse level family element =
  Interval.transport_side engine st names transport ~reverse level family
    element

let sub_out st id inclusion face partial element rest arguments =
  Interval.sub_out engine st id inclusion face partial element rest arguments

let path_apply st id left right path point rest arguments =
  Interval.path_apply engine st id left right path point rest arguments

let path_transport st head spine = Interval.path_transport engine st head spine
let path_body st path point = Interval.path_body engine st path point

let partial_union st id left_face right_face left right rest arguments =
  Interval.partial_union engine st id left_face right_face left right rest
    arguments

let eval_sort st env value = Levels.eval_sort engine st env value
let level_view st value = Levels.level_view engine st value
let level_parts st value = Levels.level_parts engine st value
let level_shift st value offset = Levels.level_shift engine st value offset
let level_successor st value = Levels.level_successor engine st value
let level_maximum st left right = Levels.level_maximum engine st left right
let same_atom st left right = Levels.same_atom engine st left right
let rigid_bound st value = Limits.rigid_bound engine st value
let transport_bound st family = Limits.transport_bound engine st family
let variable_bound st live value = Limits.variable_bound engine st live value

let builtin_nat st id builtin arguments =
  Naturals.builtin_nat engine st id builtin arguments

let observe_binary_call st observer producer x y =
  Naturals.observe_binary_call engine st observer producer x y

let transport_constructor st id names size face source head parameters
    constructor fields =
  Paths.transport_constructor engine st id names size face source head
    parameters constructor fields

let apply_strict st id strict arguments =
  Primitives.apply_strict engine st id strict arguments

let apply_text st id operation arguments =
  Primitives.apply_text engine st id operation arguments

let apply_name st id operation arguments =
  Primitives.apply_name engine st id operation arguments

let apply_float st id operation arguments =
  Primitives.apply_float engine st id operation arguments

let apply_word st id operation arguments =
  Primitives.apply_word engine st id operation arguments

let string_from_list st constructors value =
  Primitives.string_from_list engine st constructors value

let project_application st env fn arg i p j q =
  Projection.project_application engine st env fn arg i p j q

let project_identity_cast st fn prefix con family motive arg projection =
  Projection.project_identity_cast engine st fn prefix con family motive arg
    projection

let project_copattern st id spine field =
  Projection.project_copattern engine st id spine field

let readback_matches st level query value =
  Quotation.readback_matches engine st level query value

let readback_has_meta st level pending value =
  Quotation.readback_has_meta engine st level pending value

let readback_may_call st level member value =
  Quotation.readback_may_call engine st level member value

let quote_binder st level binder closure =
  Quotation.quote_binder engine st level binder closure

let quote_shared st quotation level value =
  Quotation.quote_shared engine st quotation level value

let read_back st quotation level value =
  Quotation.read_back engine st quotation level value

let quote_elims st quotation level head spine =
  Quotation.quote_elims engine st quotation level head spine

let quote st level value = Quotation.quote engine st level value
let quote_slot shared st = Quotation.quote ~shared engine st
let quote_type shared unique = Quotation.quote_signature ~shared ~unique engine
let quote_for_split st = Quotation.quote_signature ~unique:Records engine st
let quote_signature st level v = Quotation.quote_signature engine st level v
let quote_let st = Quotation.quote_signature ~unique:Completed engine st
let quote_faces st level value = Quotation.quote_faces engine st level value

let apply_tactic ?last st env source hole =
  Quotation.apply_tactic ?last engine st env source hole

let force_for_quote st value = Readback.force_for_quote engine st value

let mentions_parent st parent value =
  Readback.mentions_parent engine st parent value

let readback_occurs st query visit level value =
  Readback.readback_occurs engine st query visit level value

let quote_line st level value = Readback.quote_line engine st level value

let quote_part st recent level value =
  Readback.quote_part engine st recent level value

let quote_node st recent level value =
  Readback.quote_node engine st recent level value

let quote_spine st recent level head spine =
  Readback.quote_spine engine st recent level head spine

let quote_full_solution st meta level value =
  Readback.quote_full_solution engine st meta level value

let stuck_run st id arguments stuck =
  Rewriting.stuck_run engine st id arguments stuck

let rewrite st id arguments stuck =
  Rewriting.rewrite engine st id arguments stuck

let try_rewrite st arguments count stuck blocker rules =
  Rewriting.try_rewrite engine st arguments count stuck blocker rules

let match_rewrite st bound pattern value =
  Rewriting.match_rewrite engine st bound pattern value

let match_all st bound patterns values =
  Rewriting.match_all engine st bound patterns values

let same_value st first_order left right =
  Rewriting.same_value engine st first_order left right

let match_literal st literal value =
  Rewriting.match_literal engine st literal value

let global_value st id = Sealed.global_value engine st id

let apply_definition st id definition arguments =
  Sealed.apply_definition engine st id definition arguments

let transport st id names level family face base rest arguments =
  Transport.transport engine st id names level family face base rest arguments

let reduce_transport st id names level family face base rest arguments =
  Transport.reduce_transport engine st id names level family face base rest
    arguments

let is_hit_box st data carrier extent =
  Transport.is_hit_box engine st data carrier extent

let transport_box st id comp names level family face extent walls bottom =
  Transport.transport_box engine st id comp names level family face extent walls
    bottom

let transport_path st id names size level family x y face base j rest =
  Transport.transport_path engine st id names size level family x y face base j
    rest
