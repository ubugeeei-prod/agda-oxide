include Datatype_headers
include Datatype_faces
module Targets = Datatype_targets
module Constructors = Datatype_constructors

(* A constructor can mention an alias whose body fixes its universe
   later in this block. Check every saved hole and the original universe
   inequality before leaving the block, even if other groups have closed. *)
let with_mutual_sorts e check =
  let outer = e.Session.mutual_sorts in
  e.mutual_sorts <- Some [];
  let check_pending (entry : Session.pending_constructor_sort) =
    Term.tick e.core;
    if not (Unify.sort_leq e.core entry.depth entry.actual entry.expected) then
      Constructors.refuse_universe e entry.origin
  in
  Fun.protect
    ~finally:(fun () -> e.mutual_sorts <- outer)
    (fun () ->
      check ();
      match e.mutual_sorts with
      | None | Some [] -> ()
      | Some pending ->
          let pending = List.rev pending in
          Metas.finish_declaration e (Term.meta_count e.core)
            ~also:(List.map (fun entry -> entry.Session.holes) pending);
          List.iter check_pending pending)

(* Check positivity, and then what the header left open to the constructors.
   [origin] is where the header's type is written. *)
let complete (datatype : Targets.datatype) ~token ~origin
    (constructors : Constructors.t) =
  let { Targets.state = e; id; info; parameters; sort; _ } = datatype in
  let per_constructor f = Array.of_list (List.map f constructors.checked) in
  info.constructors <-
    per_constructor (fun (c : Constructors.constructor) -> c.id);
  Positivity.complete
    ~written:(per_constructor (fun c -> c.written))
    e token
    (per_constructor (fun c -> c.origin))
    id;
  info.defined <- true;
  if finish_header e id && info.indices > 0 && Options.without_k e.options then
    index_sorts e parameters origin
      (instantiate_parameters e parameters id)
      sort;
  (* A constructor preceding the one that solved the level still has to fit.
     Retry only blocked comparisons, in declaration order. *)
  List.iter
    (Constructors.check_blocked_sort datatype)
    constructors.blocked_sorts

(* The constructor module inherits the enclosing section's parameters.
   Datatype parameters remain arguments of the constructors, outside the
   module telescope. *)
let constructor_module (datatype : Targets.datatype) entries =
  let e = datatype.state in
  let name = Session.text e datatype.name in
  let space =
    List.fold_left
      (fun space (spelling, id) ->
        Scope.add space spelling (Constructors.scope_entry e spelling id))
      (Scope.empty ()) entries
  in
  let space = Scope.identify space (Session.qualified e name) in
  let space =
    match e.sections with
    | (_, level) :: _ when level > 0 && level = datatype.outer.level ->
        Session.declared_section e datatype.outer ~prefix:level space
    | _ -> space
  in
  Scope.name_module space name

(* Put the constructors in scope, by themselves and in the datatype's
   module. *)
let publish (datatype : Targets.datatype) ~instances
    (constructors : Constructors.t) =
  let e = datatype.state in
  List.iter
    (fun ({ token; id; _ } : Constructors.constructor) ->
      if List.mem token instances then Instances.register e token id)
    constructors.checked;
  let entries =
    List.map
      (fun ({ token; id; _ } : Constructors.constructor) ->
        (Session.text e token, id))
      constructors.checked
  in
  let space = constructor_module datatype entries in
  List.iter
    (fun (spelling, id) ->
      Session.declare e spelling (Session.plain_constructors [ id ]))
    entries;
  publish_module e (Session.text e datatype.name) space

let data (e : Session.state) outer token name params signature constructors =
  let id, parameters = open_definition e outer token name params signature in
  match constructors with
  | None -> await_definition e id name
  | Some declarations ->
      definition_found e id;
      let info = Option.get (Session.datatype_of e id) in
      if info.Term.record then
        Session.fail e name "a record cannot be defined as a datatype";
      let sort = data_sort e parameters id in
      let datatype =
        { Targets.state = e; id; name; info; outer; parameters; sort }
      in
      let constructors = Constructors.check datatype declarations in
      let origin =
        match signature with
        | Some (type_ : Parse.expr) -> type_.first
        | None -> name
      in
      complete datatype ~token ~origin constructors;
      let instances = instance_constructors declarations in
      publish datatype ~instances constructors;
      Positivity.close e
