module Terms = Termination_terms
module SizeChange = Size_change

type member = int * int * Term.function_ * Term.tree

type t = {
  functions : member list;
  restore : unit -> unit;
  component : (int, int) Hashtbl.t;
  roots : int list;
  cyclic : (int, unit) Hashtbl.t;
  confirmed : (int, unit) Hashtbl.t;
  recursive : int -> int -> Term.term -> bool;
  has_calls : Term.tree -> bool;
  with_confirmed : 'a. (unit -> 'a) -> 'a;
  copatterns : (int, int * int iarray) Hashtbl.t;
  parents : (int, int * int * int) Hashtbl.t;
  leaves : int -> int list;
  guarded_group : bool;
  cutoff : int;
  corner : guarded:bool -> int -> int -> SizeChange.order;
}

(* Guardedness, as Agda checks it. A clause that defines a value by
   copatterns under k recursive projections of coinductive records, such as
   [tl (repeat a) = repeat a], may make a call that is eliminated by fewer
   such projections: the difference is how far the call is guarded. Agda
   adds it to every call matrix as one more parameter, compared only with
   itself, and counts it as evidence of termination only under
   --guardedness. A call in an argument of a function or a variable is not
   guarded at all. *)

let rec mentioned found = function
  | Term.Def id -> id :: found
  | Term.Var _ | Term.Con _ | Term.Meta _ | Term.Lit _
  | Term.Sort
      ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
      | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
      found
  | Term.Lam (_, body)
  | Term.Proj (body, _, _)
  | Term.Sort (Term.Universe body | Term.Proposition body | Term.Strict body) ->
      mentioned found body
  | Term.Pi (_, domain, body) -> mentioned (mentioned found domain) body
  | Term.App (fn, argument) -> mentioned (mentioned found fn) argument

(* Whether a field is a recursive projection of a coinductive record, which
   is what guards a call. [♭] always is. *)
let coinductive_projection e record field =
  Session.Ids.mem e.Session.session.coinductive record
  && (Session.builtin e "INFINITY" = Some record
     ||
     match Session.datatype_of e record with
     | Some info when field >= 0 && field < Array.length info.Term.projections
       ->
         let projection = info.projections.(field) in
         if Session.Ids.mem e.session.occurrences record then
           Session.Ids.mem e.session.guarding_projections projection
         else
           (* A definition in the record module can be checked before
              positivity closes the group (Agda #2975). Only a direct
              occurrence in the field type witnesses recursion here. *)
           let rec direct count = function
             | Term.Pi (_, _, body) when count > 0 -> direct (count - 1) body
             | term when count = 0 -> List.mem record (mentioned [] term)
             | _ -> false
           in
           direct (info.parameters + 1)
             (Term.global e.core projection).Term.type_
     | _ -> false)

(* An elimination of a call: an argument, or the projection of a field of a
   record. *)
type elimination = Apply of Term.term | Project of int * int

(* How a call that projects is compared: through the function of a field,
   or as any other term. *)
type field_call =
  | Field of
      int
      * Term.term list
      * (Term.term * Term.term * Term.term * Term.term) list
      * elimination list
  | Ordinary

let rec copattern_of = function
  | Term.Bind rest -> copattern_of rest
  | Term.Copattern { record; fields } -> Some (record, fields)
  | Term.Body _ | Term.Bound _ | Term.Split _ | Term.Split_literal _
  | Term.Unreachable ->
      None

(* Whether a type ends in a datatype or a record. Without K, Agda does not
   count the guardedness of a function whose result is not one. *)
let ends_in_data e type_ =
  let rec go level value =
    Term.tick e.Session.core;
    match Eval.force e.core value with
    | Term.VPi (_, _, closure) ->
        go (level + 1)
          (Eval.instantiate e.core closure (Term.VRigid (level, [])))
    | Term.VDef (id, _) as value -> (
        match Session.path_type e value with
        | Some (_, family, _, _) ->
            (* Agda's telViewPath also opens interval binders before
               setMasks classifies the final result. *)
            go (level + 1) (Eval.apply e.core family (Term.VRigid (level, [])))
        | None -> Option.is_some (Session.datatype_of e id))
    | _ -> false
  in
  go 0 type_

(* A dependent projection with two universe levels already has five
   arguments. Longer consumers can carry the same proof in several
   inferred parameters. Bound the look through the application. *)
let rec completed_application core arity = function
  | Term.App (fn, _) when arity < 32 ->
      completed_application core (arity + 1) fn
  | Term.Def id ->
      arity >= 5 && id >= 0 && id < core.Term.scope.completed_globals
  | _ -> false

(* A local consumer may receive the same proof in two inferred indices
   and again in its explicit arguments. The variable itself cannot be
   a group member. Still scan every argument for calls. *)
let local_consumer = function
  | Term.App
      (Term.App (Term.App (Term.App (Term.Var _, Term.App _), Term.App _), _), _)
    ->
      true
  | _ -> false

let create e group =
  let core = e.Session.core in
  let functions =
    List.filter_map
      (fun (id, token) ->
        match (Term.global core id).Term.definition with
        | Term.Function ({ Term.tree = Some tree; _ } as fn) ->
            Some (id, token, fn, tree)
        | _ -> None)
      group
  in
  (* Calls are compared, and clauses read, without unfolding the functions
     being checked. *)
  let remove () =
    List.iter
      (fun (id, _, (fn : Term.function_), _) ->
        match Session.Ids.find_opt e.session.let_values id with
        | Some Session.Inline_let -> ()
        | Some Session.Pattern_let | None -> fn.tree <- None)
      functions;
    Term.withhold_definitions e.Session.core
  in
  remove ();
  let restore () =
    List.iter
      (fun (_, _, (fn : Term.function_), tree) -> fn.tree <- Some tree)
      functions
  in
  (* Agda checks each strongly connected component of the group by itself,
     and a clause is recursive when it mentions a function of its own
     component ([Agda.Termination.RecCheck]). The edges are the functions
     of the group that a function's type and clauses mention. *)
  let first_member = Terms.first_member functions in
  (* The definitions a clause mentions, as RecCheck reads them: an instance
     that search found is the term it found, not the solution's value,
     which has already unfolded it. *)
  (* A clause starts under plain variables. Its solved arguments can
     unfold a large proof of a path even when it can only reach
     earlier definitions. This ordering holds for every inference mode.
     Still inspect the original instance terms below. *)
  let rec clause_mentions fuel count found term =
    let instantiate () =
      Terms.mentioned_members core functions found
        (Unify.instantiate_solved core count term)
    in
    let found =
      if
        (* A previously trusted constant can contain an infinite tail.
           The raw scan still follows solutions that can mention this
           group, without normalizing earlier closed definitions. *)
        (core.faces.path >= 0
        || Session.Ids.length e.session.assumed_terminating > 0)
        && core.operand_capture = None
        && not (Eval.rewriting_active core)
      then Terms.clause_members core first_member functions count found term
      else if
        (* Two function fields can share large proofs through the
           inferred projection arguments in their bodies. Charge the
           full clause scan instead of materializing those proofs. *)
        core.call_inference = Term.Unique
        && (not core.retain_calls)
        && core.operand_capture = None
        && (not (Eval.rewriting_active core))
        &&
        match term with
        | Term.App (Term.App (Term.Con id, Term.Lam _), Term.Lam _) ->
            id >= 0 && id < core.scope.completed_globals
        | _ -> false
      then
        let boundary = min first_member core.scope.completed_globals in
        Terms.clause_members core boundary functions count found term
      else if
        core.call_inference = Term.Lossy
        && core.operand_capture = None
        && not (Eval.rewriting_active core)
      then
        Terms.clause_members ~bounded:true core first_member functions count
          found term
      else if
        core.scope.completed_globals > 0
        && (Session.Ids.length e.session.instance_terms > 0
           || core.call_inference = Term.Unique
              && (not core.retain_calls)
              && (completed_application core 0 term || local_consumer term))
        && core.operand_capture = None
        && not (Eval.rewriting_active core)
      then
        (* A completed proof or dictionary can occur in every solved
           argument. Always inspect original instances below.
           A large closure can capture unrelated terms that readback
           never uses. Share the bounded probe across the clause and
           its solutions. On exhaustion inspect the full solution. *)
        let boundary = min first_member core.scope.completed_globals in
        if core.call_inference = Term.Unique then
          Terms.clause_members ~bounded:true core boundary functions count found
            term
        else if Terms.may_reach_member core boundary [] term then instantiate ()
        else found
      else if
        core.call_inference = Term.Unique
        && core.scope.completed_globals > 0
        && core.operand_capture = None
        && (not (Eval.rewriting_active core))
        &&
        match term with
        | Term.App (Term.App (Term.App (Term.Def id, _), _), Term.App _) ->
            id >= 0
            && id < core.scope.completed_globals
            && Eval.first_field core id
        | _ -> false
      then
        (* The family of an inner projection can contain a long-running
           proof. Only skip its expansion when the bounded scan proves
           every argument and solved term independent of this group. *)
        let boundary = min first_member core.scope.completed_globals in
        if
          Terms.may_reach_member ~mode:(Terms.retained_scan ()) core boundary []
            term
        then instantiate ()
        else found
      else instantiate ()
    in
    let rec metas found = function
      | Term.Meta meta when fuel > 0 -> (
          match Session.Ids.find_opt e.session.instance_terms meta with
          | Some (count, term) -> clause_mentions (fuel - 1) count found term
          | None -> found)
      | Term.App (fn, argument) -> metas (metas found fn) argument
      | Term.Lam (_, body) | Term.Proj (body, _, _) -> metas found body
      | Term.Pi (_, domain, body) -> metas (metas found domain) body
      | Term.Sort
          (Term.Universe level | Term.Proposition level | Term.Strict level) ->
          metas found level
      | Term.Var _ | Term.Def _ | Term.Con _ | Term.Lit _ | Term.Meta _
      | Term.Sort
          ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
          | Term.Interval_universe | Term.Level_universe | Term.Size_universe )
        ->
          found
    in
    if Session.Ids.length e.session.instance_terms = 0 then found
    else metas found term
  in
  let component = Hashtbl.create 8 in
  (* The roots of the components in the order Agda checks them: each after
     those it calls. A component is cyclic when it has a call inside. *)
  let roots = ref [] and cyclic = Hashtbl.create 8 in
  (* The functions of the group that a function's type and clauses
     mention. *)
  let successors_of id tree =
    let found =
      ref
        (Terms.mentioned_members core functions []
           (Term.global core id).Term.type_)
    in
    let rec visit count = function
      | Term.Bind rest -> visit (count + 1) rest
      | Term.Bound (term, rest) ->
          found := clause_mentions 8 count !found term;
          visit (count + 1) rest
      | Term.Body term -> found := clause_mentions 8 count !found term
      | Term.Split { branches; _ } ->
          Iarray.iter
            (function
              | Some (fields, subtree) -> visit (count + fields) subtree
              | None -> ())
            branches
      | Term.Split_literal { cases; fallback; _ } ->
          Iarray.iter (fun (_, subtree) -> visit count subtree) cases;
          visit count fallback
      | Term.Copattern { fields; _ } ->
          Iarray.iter (fun field -> found := field :: !found) fields
      | Term.Unreachable -> ()
    in
    Term.tick core;
    visit 0 tree;
    List.filter (fun other -> Terms.group_member other functions) !found
  in
  (match functions with
  | [ (id, _, _, tree) ] -> (
      (* Most groups are one function. Agda checks it only when it mentions
         itself. The size-change walk would otherwise expand every callee
         of a clause that holds a metavariable and record nothing. *)
      Hashtbl.replace component id id;
      roots := [ id ];
      try
        if List.mem id (successors_of id tree) then Hashtbl.replace cyclic id ()
      with error ->
        restore ();
        raise error)
  | _ -> (
      try
        let successors = Hashtbl.create 8 in
        List.iter
          (fun (id, _, _, tree) ->
            Hashtbl.replace successors id (successors_of id tree))
          functions;
        (* Tarjan's algorithm over the group, which is bounded by its size. *)
        let index = Hashtbl.create 8 and low = Hashtbl.create 8 in
        let stack = ref [] and counter = ref 0 in
        let rec connect id =
          Hashtbl.replace index id !counter;
          Hashtbl.replace low id !counter;
          incr counter;
          stack := id :: !stack;
          List.iter
            (fun next ->
              Term.tick core;
              if not (Hashtbl.mem index next) then (
                connect next;
                Hashtbl.replace low id
                  (min (Hashtbl.find low id) (Hashtbl.find low next)))
              else if not (Hashtbl.mem component next) then
                Hashtbl.replace low id
                  (min (Hashtbl.find low id) (Hashtbl.find index next)))
            (Option.value ~default:[] (Hashtbl.find_opt successors id));
          if Hashtbl.find low id = Hashtbl.find index id then (
            roots := id :: !roots;
            let rec pop () =
              match !stack with
              | member :: rest ->
                  stack := rest;
                  Hashtbl.replace component member id;
                  if member <> id then (
                    Hashtbl.replace cyclic id ();
                    pop ())
              | [] -> ()
            in
            pop ();
            if
              List.mem id
                (Option.value ~default:[] (Hashtbl.find_opt successors id))
            then Hashtbl.replace cyclic id ())
        in
        List.iter
          (fun (id, _, _, _) -> if not (Hashtbl.mem index id) then connect id)
          functions;
        roots := List.rev !roots
      with error ->
        restore ();
        raise error));
  (* Whether Agda has confirmed that a component terminates: one without a
     cycle at once, another once it is checked. *)
  let confirmed = Hashtbl.create 8 in
  (* A clause is recursive when it mentions a function of its own
     component. *)
  let recursive id count term =
    let root = Hashtbl.find_opt component id in
    List.exists
      (fun other -> Hashtbl.find_opt component other = root)
      (clause_mentions 8 count [] term)
  in
  (* Scan before reconstructing branch environments. Metavariables still
     need the regular walk to examine their instantiated terms. *)
  let rec has_calls tree =
    Term.tick core;
    match tree with
    | Term.Bind rest -> has_calls rest
    | Term.Bound (term, rest) -> Terms.may_call functions term || has_calls rest
    | Term.Split { branches; _ } ->
        Iarray.exists
          (function Some (_, subtree) -> has_calls subtree | None -> false)
          branches
    | Term.Split_literal { cases; fallback; _ } ->
        Iarray.exists (fun (_, subtree) -> has_calls subtree) cases
        || has_calls fallback
    | Term.Body term -> Terms.may_call functions term
    | Term.Unreachable | Term.Copattern _ -> false
  in
  (* While Agda checks a component, it unfolds only the functions whose
     termination it has confirmed: none of the component, and those of the
     components it calls that passed. *)
  let with_confirmed evaluate =
    List.iter
      (fun (id, _, (fn : Term.function_), tree) ->
        match Hashtbl.find_opt component id with
        | Some root when Hashtbl.mem confirmed root -> fn.tree <- Some tree
        | _ -> ())
      functions;
    Fun.protect ~finally:remove evaluate
  in
  (* A definition by copatterns is defined by the functions of its fields.
     A call to it is a call to each of them, as Agda's clauses for those
     fields are clauses of the one function. *)
  let copatterns = Hashtbl.create 4 in
  List.iter
    (fun (id, _, _, tree) ->
      match copattern_of tree with
      | Some found -> Hashtbl.replace copatterns id found
      | None -> (
          (* An eta record's fields are defined by the same functions,
             though the definition is the constructor applied to them. *)
          match Session.Ids.find_opt e.session.copattern_fields id with
          | Some (record, fields) ->
              Hashtbl.replace copatterns id
                (record, Iarray.init (Array.length fields) (Array.get fields))
          | None -> ()))
    functions;
  let parents = Hashtbl.create 4 in
  Hashtbl.iter
    (fun id (record, fields) ->
      Iarray.iteri
        (fun field auxiliary ->
          if auxiliary <> Term.erased then
            Hashtbl.replace parents auxiliary (id, record, field))
        fields)
    copatterns;
  let rec leaves id =
    match Hashtbl.find_opt copatterns id with
    | None -> if Terms.group_member id functions then [ id ] else []
    | Some (_, fields) ->
        Iarray.fold_right
          (fun auxiliary found ->
            if auxiliary = Term.erased then found else leaves auxiliary @ found)
          fields []
  in
  (* How many recursive coinductive projections define a function, and the
     function whose type Agda reads for it. *)
  let rec depth id =
    match Hashtbl.find_opt parents id with
    | None -> (0, id)
    | Some (parent, record, field) ->
        let count, root = depth parent in
        ( (if coinductive_projection e record field then count + 1 else count),
          root )
  in
  let guarded_group =
    Options.guardedness e.options
    && List.exists (fun (id, _, _, _) -> fst (depth id) > 0) functions
  in
  (* The guardedness of a call from [caller] that is eliminated by
     [projections] recursive coinductive projections. *)
  let cutoff = Options.termination_depth e.options - 1 in
  (* Agda's guardedness of a call, the corner of its matrix: unknown in an
     argument of a function or a variable, and otherwise the number of
     recursive coinductive projections that define [caller] less the
     [projections] that eliminate the call. agx counts them in guarded groups
     only, where the corner can be evidence of termination. *)
  let corner ~guarded caller projections =
    if not guarded then SizeChange.unknown
    else if not guarded_group then SizeChange.decrease ~usable:true 0
    else
      let count, root = depth caller in
      if
        Options.without_k e.options
        (* The copattern planner has checked the record after all
           interval patterns. Its declared type can still end in PathP. *)
        && (not (Hashtbl.mem copatterns root))
        && not (ends_in_data e (Term.global core root).Term.type_value)
      then SizeChange.unknown
      else SizeChange.decr ~cutoff ~usable:true (count - projections)
  in
  {
    functions;
    restore;
    component;
    roots = !roots;
    cyclic;
    confirmed;
    recursive;
    has_calls;
    with_confirmed;
    copatterns;
    parents;
    leaves;
    guarded_group;
    cutoff;
    corner;
  }
