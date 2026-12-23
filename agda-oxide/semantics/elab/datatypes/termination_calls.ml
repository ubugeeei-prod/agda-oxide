module Matrix = Termination_matrix
module Eliminations = Termination_eliminations
module Expansion = Termination_expansion
module Group = Termination_group
module Projections = Termination_projections
module Reduction = Termination_reduction
module Shape = Termination_shape
module Visited = Shared_visits

let group_member = Termination_terms.group_member

(* Where a term stands in a clause of [caller], whose parameter patterns are
   [parameters] as values. The term is open over [env], which has [size]
   variables. [guarded] is false in an argument of a function or a
   variable. *)
type site = {
  caller : int;
  parameters : Term.value list Lazy.t;
  env : Term.operand list;
  size : int;
  guarded : bool;
}

(* One expansion of a metavariable fixes the caller and its parameter
   patterns. Repeated occurrences add the same edges only in the same
   environment and guarding position. *)
type expansion = {
  expanded_env : Term.operand list;
  guarded_visits : Visited.t;
  unguarded_visits : Visited.t;
}

type t = {
  state : Session.state;
  captures : (int * Term.value option Iarray.t) list;
  group : Group.t;
  matrix : Matrix.t;
  shapes : Shape.t;
  eliminations : Eliminations.t;
  reduction : Reduction.t;
  mutable expansion : expansion option;
}

let create ?(captures = []) state group matrix shapes reduction =
  {
    state;
    captures;
    group;
    matrix;
    shapes;
    eliminations = Eliminations.create state group;
    reduction;
    expansion = None;
  }

let unguarded site =
  if site.guarded then { site with guarded = false } else site

let under_binder site =
  let variable = Term.VRigid (site.size, []) in
  {
    site with
    env = { Term.operand_raw = variable } :: site.env;
    size = site.size + 1;
  }

(* A term read back from a value is open over plain variables. *)
let read_back site = { site with env = Expansion.identity site.size }
let has_paths t = t.state.core.faces.path >= 0

let is_path_apply t id =
  has_paths t
  && (Term.global t.state.core id).Term.definition
     = Term.Primitive Term.Path_apply

(* Record a call from the caller of [site], with the shapes of the call's
   arguments. *)
let record t site ~corner callee shapes =
  t.matrix.record ~corner site.caller
    (Lazy.force site.parameters)
    site.size callee shapes

let record_call t site ~projections callee arguments =
  let corner =
    Group.corner t.group ~guarded:site.guarded site.caller projections
  in
  let shapes = List.map (Shape.shape t.shapes site.env) arguments in
  List.iter
    (fun leaf -> record t site ~corner leaf shapes)
    (Group.leaves t.group callee)

(* Record a call from [body], the clause of [callee] that a split selected,
   to the helper generated for its with-expression. [values] are the shapes
   of the [count] variables of the body, newest first. *)
let record_helper t site callee count values body arguments =
  let { state = e; group; _ } = t in
  match Term.spine_view [] body with
  | Term.Def helper, inputs
    when Session.Ids.find_opt e.with_parents helper = Some callee
         && Group.same_component group helper site.caller
         && not (List.exists (Group.is_recursive group callee count) inputs) ->
      let passed = function
        | Term.Var index ->
            Term.charge e.core index;
            List.nth values index
        | _ -> t.matrix.opaque
      in
      record t site
        ~corner:(Group.corner group ~guarded:false site.caller 0)
        helper
        (List.map passed inputs
        @ List.map (Shape.shape t.shapes site.env) arguments);
      true
  | _ -> false

(* A with-clause can refine a record index to a projection of another
   capture. When a call immediately splits that reconstructed record
   again, compare the fields passed to the generated helper. The parent
   call still visits every argument. Never look through a computed field
   or omit a call in a local definition or a with-expression. *)
let record_through_split t site callee arguments =
  let { state = e; group; _ } = t in
  let core = e.core and opaque = t.matrix.opaque in
  let shape = Shape.shape t.shapes site.env in
  let shape_of_variable = function
    | Term.Var index as argument ->
        Term.charge core index;
        shape argument
    | _ -> opaque
  in
  let splits_record data branches =
    Iarray.length branches = 1
    && Session.Ids.mem e.session.inductive_records data
    && not (Term.eta_record core data)
  in
  let is_projection field =
    match field.Term.operand_raw with
    | Term.VRigid (_, [ Term.EProj _ ]) -> true
    | _ -> false
  in
  let bare_variable field =
    match field.Term.operand_raw with
    | Term.VRigid (_, []) as value -> value
    | _ -> opaque
  in
  (* [values] are the [count] values bound so far, newest first. *)
  let rec after_split count values tree arguments =
    Term.tick core;
    match (tree, arguments) with
    | Term.Bind rest, argument :: arguments ->
        let values = shape_of_variable argument :: values in
        after_split (count + 1) values rest arguments
    | Term.Bound (term, rest), _
      when not (Group.is_recursive group callee count term) ->
        after_split (count + 1) (opaque :: values) rest arguments
    | Term.Body body, _ ->
        record_helper t site callee count values body arguments
    | _ -> false
  in
  let rec before_split count values tree arguments =
    Term.tick core;
    match (tree, arguments, values) with
    | Term.Bind rest, argument :: arguments, _ ->
        let values = shape_of_variable argument :: values in
        before_split (count + 1) values rest arguments
    | ( Term.Split { slot; data; branches; index_refinements = None },
        _,
        Term.VCon (id, fields) :: _ )
      when slot = count - 1 && splits_record data branches -> (
        match Iarray.get branches 0 with
        | Some (arity, rest)
          when (Term.constructor_info core id).Term.datatype = data
               && List.compare_length_with fields arity = 0
               && List.exists is_projection fields ->
            Term.charge core arity;
            after_split (count + arity)
              (List.map bare_variable fields @ values)
              rest arguments
        | _ -> false)
    | _ -> false
  in
  List.mem_assoc site.caller t.captures
  && Session.Ids.length e.with_parents > 0
  && List.exists
       (fun (id, _, _, tree) ->
         Term.tick core;
         id = callee && before_split 0 [] tree arguments)
       group.functions

(* The metavariable [term] as the term that solved it, over plain variables.
   A pending expansion is read elsewhere. *)
let expand_meta t site term =
  match Shape.expand_meta t.shapes site.size site.env term with
  | Null -> None
  | This expanded -> (
      match Expansion.expansion_size t.state.core expanded with
      | `Pending -> None
      | (`Small | `Large) as extent -> Some (expanded, extent))

let is_constructor term =
  match Term.spine_view [] term with Term.Con _, _ -> true | _ -> false

(* Record every call to the group in [term]. *)
let rec inspect t site term =
  match (t.expansion, term) with
  | Some expansion, Term.App _ when site.env == expansion.expanded_env ->
      let seen =
        if site.guarded then expansion.guarded_visits
        else expansion.unguarded_visits
      in
      Visited.visit t.state.core seen term ~hit:() (fun () ->
          inspect_term t site term)
      [@nontail]
  | _ -> inspect_term t site term

and inspect_all t site terms = List.iter (inspect t site) terms

and inspect_term t site term =
  match Eliminations.field_call t.eliminations term with
  | Some call ->
      inspect_field_call t (unguarded site) ~guarded:site.guarded call
  | None ->
      let unfolded =
        match term with
        | Term.App _ | Term.Def _ | Term.Meta _ -> unfold t site term
        | _ -> term
      in
      if unfolded != term then inspect t site unfolded
      else inspect_structure t site term

(* A call to the function of a field, which interval applications can eliminate as
   well. *)
and inspect_field_call t site ~guarded { callee; arguments; paths; rest } =
  List.iter
    (fun { Eliminations.level; family; left; right } ->
      inspect_endpoint t site right;
      inspect_endpoint t site left;
      inspect t site family;
      inspect t site level)
    paths;
  (* An interval application can select a non-recursive clause, just as an
     ordinary application does. Still inspect every argument and both
     endpoints for recursive calls. *)
  let discharged =
    paths <> [] && rest = []
    && Hashtbl.length t.group.copatterns = 0
    && Option.is_some
         (Reduction.reduce_away t.reduction site.caller callee site.env
            arguments)
  in
  if not discharged then
    record_call t { site with guarded } ~projections:0 callee arguments;
  inspect_all t site arguments;
  inspect_all t site (Eliminations.applied_arguments rest)

(* The endpoint of a path is implicit in its application: look through the
   constructors and helpers that inference put around it. *)
and inspect_endpoint t site term =
  Term.tick t.state.core;
  match Term.spine_view [] term with
  | Term.Con _, arguments -> List.iter (inspect_endpoint t site) arguments
  | Term.Meta _, _ -> (
      match Shape.expand_meta t.shapes site.size site.env term with
      | Null -> ()
      | This expanded -> (
          match Expansion.expansion_size t.state.core expanded with
          | `Pending -> inspect t site term
          | `Small | `Large -> inspect_endpoint t (read_back site) expanded))
  | _ -> (
      match
        Reduction.forward t.reduction site.caller site.parameters site.env
          site.size term
      with
      | Some arguments -> inspect_all t site arguments
      | None -> inspect t site term)

(* Inlining a congruence can drop its motive, which itself contains recursive
   calls. Inspect those calls under any missing binders before substituting
   the actual path into the body. *)
and unfold t site term =
  let { env; size; _ } = site in
  let site = unguarded site in
  if t.group.guarded_group then Shape.inlined t.shapes env size term
  else if not (has_paths t) then
    let visit_result family = inspect t (read_back site) family in
    Shape.inlined t.shapes ~visit_result env size term
  else
    let visit_unused depth argument =
      let rec extend remaining site =
        if remaining = 0 then inspect t site argument
        else extend (remaining - 1) (under_binder site)
      in
      extend depth site
    in
    Shape.inlined t.shapes ~visit_unused env size term

and inspect_structure t site term =
  match term with
  | Term.App _ | Term.Def _ | Term.Meta _ ->
      if t.group.guarded_group then inspect_eliminations t site term
      else inspect_application t site term
  | Term.Proj (receiver, _, projection) ->
      if t.group.guarded_group then inspect_eliminations t site term
      else inspect_receiver t site projection receiver
  | Term.Lam (_, body) -> inspect t (under_binder site) body
  | Term.Pi (_, domain, body) ->
      inspect t site domain;
      inspect t (under_binder site) body
  | Term.Sort (Term.Universe level | Term.Proposition level | Term.Strict level)
    ->
      inspect t (unguarded site) level
  | Term.Var _ | Term.Con _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      ()

(* In a guarded group, a call counts the projections that eliminate it. *)
and inspect_eliminations t site term =
  let is_member callee = group_member callee t.group.functions in
  let outside = unguarded site in
  let head, eliminations = Eliminations.view t.state term in
  let head, eliminations =
    match Eliminations.through_paths t.state head eliminations with
    | (Term.Def callee as path), spine, (_ :: _ as paths) when is_member callee
      ->
        (* An interval application eliminates the path even when its clauses
           are ordinary patterns rather than fields. The implicit terms stay
           outside the guarded position. *)
        List.iter
          (fun { Eliminations.level; family; left; right } ->
            inspect_all t outside [ level; family; left; right ])
          paths;
        (path, spine)
    | _ -> (head, eliminations)
  in
  let arguments = Eliminations.applied_arguments eliminations in
  match head with
  | Term.Def callee when is_member callee -> (
      let reduced =
        if List.for_all Eliminations.is_application eliminations then
          Reduction.reduce_away t.reduction site.caller callee site.env
            arguments
        else None
      in
      match reduced with
      | Some kept ->
          List.iter
            (fun { Reduction.argument; _ } -> inspect t outside argument)
            kept
      | None ->
          let guards = function
            | Eliminations.Project (record, field) ->
                Eliminations.is_guarding t.eliminations record field
            | Eliminations.Apply _ -> false
          in
          let projections = List.length (List.filter guards eliminations) in
          record_call t site ~projections callee arguments;
          inspect_all t outside arguments)
  | Term.Meta _ ->
      Option.iter
        (fun (expanded, _) -> inspect t (read_back site) expanded)
        (expand_meta t site term)
  | Term.Con _ -> inspect_all t site arguments
  | Term.Def _ | Term.Var _ -> inspect_all t outside arguments
  | _ ->
      inspect t outside head;
      inspect_all t outside arguments

(* Agda's guardedness: a constructor keeps it for its arguments, the record of
   a projection keeps it, and any other argument loses it. *)
and inspect_application t site term =
  let outside = unguarded site in
  let head, arguments = Term.spine_view [] term in
  match head with
  | Term.Def callee when group_member callee t.group.functions -> (
      match
        Reduction.reduce_away t.reduction site.caller callee site.env arguments
      with
      | Some kept ->
          List.iter
            (fun { Reduction.argument; is_right_side } ->
              inspect t (if is_right_side then site else outside) argument)
            kept
      | None ->
          if not (record_through_split t site callee arguments) then
            record_call t site ~projections:0 callee arguments;
          inspect_all t outside arguments)
  | Term.Meta _ -> inspect_solution t site term
  | Term.Def id ->
      let applies_path = is_path_apply t id in
      let receiver =
        match Projections.canonical_projection t.state id with
        | Some (parameters, _) -> parameters
        | None -> -1
      in
      List.iteri
        (fun index argument ->
          if applies_path && (index = 2 || index = 3) then
            inspect_endpoint t outside argument
          else if index = receiver then inspect_receiver t site id argument
          else inspect t outside argument)
        arguments
  | Term.Con _ -> inspect_all t site arguments
  | _ ->
      inspect t outside head;
      inspect_all t outside arguments

(* A solved metavariable may hide calls: inspect its value, which is a term
   over the variables in scope. *)
and inspect_solution t site term =
  let e = t.state in
  match expand_meta t site term with
  | None -> ()
  (* Composition can infer a constructor around the endpoint of a local path
     in a with-clause. Its readback has already reduced the interval
     application. *)
  | Some (expanded, _)
    when has_paths t
         && Session.Ids.mem e.with_parents site.caller
         && is_constructor expanded ->
      inspect_endpoint t (unguarded (read_back site)) expanded
  | Some (expanded, extent)
    when extent = `Small || has_paths t || Eval.rewriting_active e.core ->
      inspect t (read_back site) expanded
  | Some (expanded, _) ->
      let site = read_back site and enclosing = t.expansion in
      t.expansion <-
        Some
          {
            expanded_env = site.env;
            guarded_visits = Visited.create ();
            unguarded_visits = Visited.create ();
          };
      Fun.protect
        ~finally:(fun () -> t.expansion <- enclosing)
        (fun () -> inspect t site expanded)

(* The record that [projection] projects. A call that only selects the field
   of a copattern definition leaves just its arguments. *)
and inspect_receiver t site projection receiver =
  let outside = unguarded site in
  let selects field callee arguments =
    let projected =
      { Reduction.field; parameters = site.parameters; size = site.size }
    in
    group_member callee t.group.functions
    && Option.is_some
         (Reduction.reduce_away ~projected t.reduction site.caller callee
            site.env arguments)
  in
  let field =
    if t.group.guarded_group || Hashtbl.length t.group.copatterns = 0 then None
    else Session.Ids.find_opt t.state.session.fields projection
  in
  match (field, Term.spine_view [] receiver) with
  | Some field, (Term.Def callee, arguments) when selects field callee arguments
    ->
      inspect_all t outside arguments
  | Some field, (Term.Def id, [ level; family; left; right; path; point ])
    when is_path_apply t id -> (
      (* The interval belongs to the receiver. Check its implicit arguments
         just as for an unprojected path application. *)
      match Term.spine_view [] path with
      | Term.Def callee, arguments
        when selects field callee (arguments @ [ point ]) ->
          inspect t outside level;
          inspect t outside family;
          inspect_endpoint t outside left;
          inspect_endpoint t outside right;
          inspect_all t outside arguments;
          inspect t outside point
      | _ -> inspect t site receiver)
  | _ -> inspect t site receiver
