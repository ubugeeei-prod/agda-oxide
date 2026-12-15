type member = int * int * Core.function_ * Core.tree

type t = {
  functions : member list;
  restore : unit -> unit;
  component : (int, int) Hashtbl.t;
  roots : int list;
  cyclic : (int, unit) Hashtbl.t;
  confirmed : (int, unit) Hashtbl.t;
  recursive : int -> int -> Core.term -> bool;
  has_calls : Core.tree -> bool;
  with_confirmed : 'a. (unit -> 'a) -> 'a;
  copatterns : (int, int * int iarray) Hashtbl.t;
  parents : (int, int * int * int) Hashtbl.t;
  leaves : int -> int list;
  guarded_group : bool;
  cutoff : int;
  corner : guarded:bool -> int -> int -> Size_change.order;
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
  | Core.Def id -> id :: found
  | Core.Var _ | Core.Con _ | Core.Meta _ | Core.Lit _
  | Core.Sort
      ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
      | Core.Interval_universe | Core.Level_universe | Core.Size_universe ) ->
      found
  | Core.Lam (_, body)
  | Core.Proj (body, _, _)
  | Core.Sort (Core.Universe body | Core.Proposition body | Core.Strict body) ->
      mentioned found body
  | Core.Pi (_, domain, body) -> mentioned (mentioned found domain) body
  | Core.App (fn, argument) -> mentioned (mentioned found fn) argument

(* Whether a field is a recursive projection of a coinductive record, which
   is what guards a call. [♭] always is. *)
let coinductive_projection e record field =
  Session.Ids.mem e.Session.session.coinductive record
  && (Session.builtin e "INFINITY" = Some record
     ||
     match Session.datatype_of e record with
     | Some info when field >= 0 && field < Array.length info.Core.projections
       ->
         let projection = info.projections.(field) in
         if Session.Ids.mem e.session.occurrences record then
           Session.Ids.mem e.session.guarding_projections projection
         else
           (* A definition in the record module can be checked before
              positivity closes the group (Agda #2975). Only a direct
              occurrence in the field type witnesses recursion here. *)
           let rec direct count = function
             | Core.Pi (_, _, body) when count > 0 -> direct (count - 1) body
             | term when count = 0 -> List.mem record (mentioned [] term)
             | _ -> false
           in
           direct (info.parameters + 1)
             (Core.global e.core projection).Core.type_
     | _ -> false)

(* An elimination of a call: an argument, or the projection of a field of a
   record. *)
type elimination = Apply of Core.term | Project of int * int

(* How a call that projects is compared: through the function of a field,
   or as any other term. *)
type field_call =
  | Field of
      int
      * Core.term list
      * (Core.term * Core.term * Core.term * Core.term) list
      * elimination list
  | Ordinary

let rec copattern_of = function
  | Core.Bind rest -> copattern_of rest
  | Core.Copattern { record; fields } -> Some (record, fields)
  | Core.Body _ | Core.Bound _ | Core.Split _ | Core.Split_literal _
  | Core.Unreachable ->
      None

(* Whether a type ends in a datatype or a record. Without K, Agda does not
   count the guardedness of a function whose result is not one. *)
let ends_in_data e type_ =
  let rec go level value =
    Core.tick e.Session.core;
    match Core.force e.core value with
    | Core.VPi (_, _, closure) ->
        go (level + 1)
          (Core.instantiate e.core closure (Core.VRigid (level, [])))
    | Core.VDef (id, _) as value -> (
        match Session.path_type e value with
        | Some (_, family, _, _) ->
            (* Agda's telViewPath also opens interval binders before
               setMasks classifies the final result. *)
            go (level + 1) (Core.apply e.core family (Core.VRigid (level, [])))
        | None -> Option.is_some (Session.datatype_of e id))
    | _ -> false
  in
  go 0 type_

let create e group =
  let core = e.Session.core in
  let functions =
    List.filter_map
      (fun (id, token) ->
        match (Core.global core id).Core.definition with
        | Core.Function ({ Core.tree = Some tree; _ } as fn) ->
            Some (id, token, fn, tree)
        | _ -> None)
      group
  in
  (* Calls are compared, and clauses read, without unfolding the functions
     being checked. *)
  let remove () =
    List.iter
      (fun (id, _, (fn : Core.function_), _) ->
        match Session.Ids.find_opt e.session.let_values id with
        | Some Session.Inline_let -> ()
        | Some Session.Pattern_let | None -> fn.Core.tree <- None)
      functions
  in
  remove ();
  let restore () =
    List.iter
      (fun (_, _, (fn : Core.function_), tree) -> fn.Core.tree <- Some tree)
      functions
  in
  (* Agda checks each strongly connected component of the group by itself,
     and a clause is recursive when it mentions a function of its own
     component ([Agda.Termination.RecCheck]). The edges are the functions
     of the group that a function's type and clauses mention. *)
  (* The definitions a clause mentions, as RecCheck reads them: an instance
     that search found is the term it found, not the solution's value,
     which has already unfolded it. *)
  let rec clause_mentions fuel count found term =
    let found =
      Termination_terms.mentioned_members core functions found
        (Core.instantiate_solved core count term)
    in
    let rec metas found = function
      | Core.Meta meta when fuel > 0 -> (
          match Session.Ids.find_opt e.session.instance_terms meta with
          | Some (count, term) -> clause_mentions (fuel - 1) count found term
          | None -> found)
      | Core.App (fn, argument) -> metas (metas found fn) argument
      | Core.Lam (_, body) | Core.Proj (body, _, _) -> metas found body
      | Core.Pi (_, domain, body) -> metas (metas found domain) body
      | Core.Sort
          (Core.Universe level | Core.Proposition level | Core.Strict level) ->
          metas found level
      | Core.Var _ | Core.Def _ | Core.Con _ | Core.Lit _ | Core.Meta _
      | Core.Sort
          ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
          | Core.Interval_universe | Core.Level_universe | Core.Size_universe )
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
  (match functions with
  | [ (id, _, _, _) ] ->
      (* Most groups are one function. Without a self-call the walk records
         nothing, so its clauses need not be read for one. *)
      Hashtbl.replace component id id;
      Hashtbl.replace cyclic id ();
      roots := [ id ]
  | _ -> (
      try
        let successors = Hashtbl.create 8 in
        List.iter
          (fun (id, _, _, tree) ->
            let found =
              ref
                (Termination_terms.mentioned_members core functions []
                   (Core.global core id).Core.type_)
            in
            let rec visit count = function
              | Core.Bind rest -> visit (count + 1) rest
              | Core.Bound (term, rest) ->
                  found := clause_mentions 8 count !found term;
                  visit (count + 1) rest
              | Core.Body term -> found := clause_mentions 8 count !found term
              | Core.Split { branches; _ } ->
                  Iarray.iter
                    (function
                      | Some (fields, subtree) -> visit (count + fields) subtree
                      | None -> ())
                    branches
              | Core.Split_literal { cases; fallback; _ } ->
                  Iarray.iter (fun (_, subtree) -> visit count subtree) cases;
                  visit count fallback
              | Core.Copattern { fields; _ } ->
                  Iarray.iter (fun field -> found := field :: !found) fields
              | Core.Unreachable -> ()
            in
            Core.tick core;
            visit 0 tree;
            Hashtbl.replace successors id
              (List.filter
                 (fun other -> Termination_terms.group_member other functions)
                 !found))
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
              Core.tick core;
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
    Core.tick core;
    match tree with
    | Core.Bind rest -> has_calls rest
    | Core.Bound (term, rest) ->
        Termination_terms.may_call functions term || has_calls rest
    | Core.Split { branches; _ } ->
        Iarray.exists
          (function Some (_, subtree) -> has_calls subtree | None -> false)
          branches
    | Core.Split_literal { cases; fallback; _ } ->
        Iarray.exists (fun (_, subtree) -> has_calls subtree) cases
        || has_calls fallback
    | Core.Body term -> Termination_terms.may_call functions term
    | Core.Unreachable | Core.Copattern _ -> false
  in
  (* While Agda checks a component, it unfolds only the functions whose
     termination it has confirmed: none of the component, and those of the
     components it calls that passed. *)
  let with_confirmed evaluate =
    List.iter
      (fun (id, _, (fn : Core.function_), tree) ->
        match Hashtbl.find_opt component id with
        | Some root when Hashtbl.mem confirmed root -> fn.Core.tree <- Some tree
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
          if auxiliary <> Core.erased then
            Hashtbl.replace parents auxiliary (id, record, field))
        fields)
    copatterns;
  let rec leaves id =
    match Hashtbl.find_opt copatterns id with
    | None -> if Termination_terms.group_member id functions then [ id ] else []
    | Some (_, fields) ->
        Iarray.fold_right
          (fun auxiliary found ->
            if auxiliary = Core.erased then found else leaves auxiliary @ found)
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
    if not guarded then Size_change.unknown
    else if not guarded_group then Size_change.decrease ~usable:true 0
    else
      let count, root = depth caller in
      if
        Options.without_k e.options
        (* The copattern planner has checked the record after all
           interval patterns. Its declared type can still end in PathP. *)
        && (not (Hashtbl.mem copatterns root))
        && not (ends_in_data e (Core.global core root).Core.type_value)
      then Size_change.unknown
      else Size_change.decr ~cutoff ~usable:true (count - projections)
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
