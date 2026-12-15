module IntOption = Int_option

type engine = {
  mutable revision : int;
  mutable next_id : int;
  mutable active : reader list;
  max_steps : int;
  max_depth : int;
  mutable remaining_steps : int;
  mutable depth : int;
}

and reader = {
  engine : engine;
  mutable open_ : bool;
  mutable dependencies : dependency list;
  seen : IntOption.t array;
}

and dependency = Dependency : 'a query * int -> dependency
and 'a recipe = Input | Derived of (reader -> 'a)

and 'a query = {
  engine : engine;
  id : IntOption.value;
  equal : 'a -> 'a -> bool;
  recipe : 'a recipe;
  mutable value : 'a option;
  mutable dependencies : dependency list;
  mutable verified_at : int;
  mutable changed_at : int;
  mutable running : bool;
  mutable executions : int;
}

and 'a input = 'a query

exception Cycle of int

type resource = Work_steps | Dependency_depth

exception Resource_exhausted of resource

(* A reader is the only route to inputs during evaluation, even when a callback
   captures a different engine. Mode-safe thread-local state keeps independent
   threads and preemptible fibers isolated without a process-global flag. *)
let evaluating = Domain.Safe.TLS.new_key (fun () -> false)

let create ?(max_steps = 1_000_000) ?(max_depth = 256) () =
  if max_steps < 0 || max_depth < 0 then
    invalid_arg "Incremental.create: negative resource limit";
  {
    revision = 0;
    next_id = 0;
    active = [];
    max_steps;
    max_depth;
    remaining_steps = 0;
    depth = 0;
  }

let fresh_id engine =
  let encoded = IntOption.of_int engine.next_id in
  if IntOption.is_none encoded then
    invalid_arg "Incremental: identity space exhausted";
  engine.next_id <- engine.next_id + 1;
  IntOption.get encoded

let input engine ~equal value =
  {
    engine;
    id = fresh_id engine;
    equal;
    recipe = Input;
    value = Some value;
    dependencies = [];
    verified_at = engine.revision;
    changed_at = engine.revision;
    running = false;
    executions = 0;
  }

let source input = input

let derive engine ~equal compute =
  {
    engine;
    id = fresh_id engine;
    equal;
    recipe = Derived compute;
    value = None;
    dependencies = [];
    verified_at = -1;
    changed_at = -1;
    running = false;
    executions = 0;
  }

let same_engine expected actual =
  if expected != actual then invalid_arg "Incremental: mixed engines"

let set engine (input : 'a input) value =
  same_engine engine input.engine;
  if Domain.Safe.TLS.get evaluating then
    invalid_arg "Incremental.set: mutation during a query";
  match (input.recipe, input.value) with
  | Input, Some previous ->
      if not (input.equal previous value) then (
        if engine.revision = max_int then
          invalid_arg "Incremental: revision space exhausted";
        engine.revision <- engine.revision + 1;
        input.value <- Some value;
        input.changed_at <- engine.revision;
        input.verified_at <- engine.revision)
  | _ -> invalid_arg "Incremental.set: expected an input"

let cached query =
  match query.value with
  | Some value -> value
  | None -> failwith "Incremental: verified query has no result"

type membership = Recorded | Vacant of int | Uncached

(* Dependency deduplication is optional. Four probes in a 16-slot cache bound
   its cost. A full probe window records another dependency instead of guessing
   membership or growing a table. Query identities are nonnegative. *)
let rec probe_membership seen id slot remaining =
  let entry = seen.(slot) in
  if IntOption.matches entry id then Recorded
  else if IntOption.is_none entry then Vacant slot
  else if remaining = 1 then Uncached
  else probe_membership seen id ((slot + 1) land 15) (remaining - 1)

let membership seen id =
  probe_membership seen id (IntOption.to_int id land 15) 4

let rec ensure : type a. a query -> a =
 fun query ->
  if query.engine.remaining_steps = 0 then raise (Resource_exhausted Work_steps);
  query.engine.remaining_steps <- query.engine.remaining_steps - 1;
  if query.running then raise (Cycle (IntOption.to_int query.id));
  if query.verified_at = query.engine.revision then cached query
  else
    match query.recipe with
    | Input ->
        query.verified_at <- query.engine.revision;
        cached query
    | Derived compute ->
        if query.engine.depth = query.engine.max_depth then
          raise (Resource_exhausted Dependency_depth);
        query.engine.depth <- query.engine.depth + 1;
        query.running <- true;
        Fun.protect
          ~finally:(fun () ->
            query.running <- false;
            query.engine.depth <- query.engine.depth - 1)
          (fun () ->
            let unchanged =
              Option.is_some query.value
              && List.for_all
                   (fun (Dependency (dependency, observed)) ->
                     let _ = ensure dependency in
                     dependency.changed_at = observed)
                   query.dependencies
            in
            if unchanged then (
              query.verified_at <- query.engine.revision;
              cached query)
            else
              let reader =
                {
                  engine = query.engine;
                  open_ = true;
                  dependencies = [];
                  seen = Array.make 16 IntOption.none;
                }
              in
              let previous_active = query.engine.active in
              query.engine.active <- reader :: previous_active;
              query.executions <- min (max_int - 1) query.executions + 1;
              let result =
                Fun.protect
                  ~finally:(fun () ->
                    reader.open_ <- false;
                    query.engine.active <- previous_active)
                  (fun () -> compute reader)
              in
              (* Compare before publishing. Exceptions never install partial results.
             Equal results preserve their identity and original change revision. *)
              let value, changed_at =
                match query.value with
                | Some previous when query.equal previous result ->
                    (previous, query.changed_at)
                | _ -> (result, query.engine.revision)
              in
              query.value <- Some value;
              query.changed_at <- changed_at;
              query.dependencies <- List.rev reader.dependencies;
              query.verified_at <- query.engine.revision;
              value)

let read (reader : reader) (query : 'a query) =
  same_engine reader.engine query.engine;
  if not reader.open_ then invalid_arg "Incremental.read: expired reader";
  (match reader.engine.active with
  | current :: _ when current == reader -> ()
  | _ -> invalid_arg "Incremental.read: reader belongs to another evaluation");
  let value = ensure query in
  (match membership reader.seen query.id with
  | Recorded -> ()
  | (Vacant _ | Uncached) as entry -> (
      reader.dependencies <-
        Dependency (query, query.changed_at) :: reader.dependencies;
      match entry with
      | Vacant slot -> reader.seen.(slot) <- IntOption.some query.id
      | Recorded | Uncached -> ()));
  value

let get engine (query : 'a query) =
  same_engine engine query.engine;
  if Domain.Safe.TLS.get evaluating then
    invalid_arg "Incremental.get: use the supplied reader in a query";
  engine.remaining_steps <- engine.max_steps;
  Domain.Safe.TLS.set evaluating true;
  match ensure query with
  | result ->
      Domain.Safe.TLS.set evaluating false;
      result
  | exception error ->
      Domain.Safe.TLS.set evaluating false;
      raise error

let executions query = query.executions
