(* The checks that a computation leaves for later. A trial or [noConstraints]
   settles its own and keeps those from before it as they were. *)

type t = {
  obligations : Session.obligation list;
  constructors : Session.constructor_obligation list;
  instances : Session.instance_obligation list;
  sizes : Session.size_constraint list;
  domains : Session.size_domain_check list;
}

let current (e : Session.state) =
  {
    obligations = e.obligations;
    constructors = e.constructor_obligations;
    instances = e.instance_obligations;
    sizes = !(e.size_constraints);
    domains = !(e.size_domain_checks);
  }

(* Whether nothing was added since [before], nor taken away. *)
let unchanged (e : Session.state) before =
  e.obligations == before.obligations
  && e.constructor_obligations == before.constructors
  && e.instance_obligations == before.instances
  && !(e.size_constraints) == before.sizes
  && !(e.size_domain_checks) == before.domains

(* Check new solutions and lambdas whose domains they settled. Agda
   checks both at once, inside [catchTC]; agx defers them. The obligations
   from [before] the computation are left for later. *)
let settle (r : Tc_run.t) before =
  let e = r.e in
  (* New obligations are put in front of the earlier ones. *)
  let rec fresh earlier = function
    | obligations when obligations == earlier -> []
    | obligation :: rest -> obligation :: fresh earlier rest
    | [] -> []
  in
  e.obligations <- fresh before.obligations e.obligations;
  Fun.protect
    ~finally:(fun () -> e.obligations <- e.obligations @ before.obligations)
    (fun () -> Metas.settle e);
  e.constructor_obligations <-
    fresh before.constructors e.constructor_obligations;
  Fun.protect
    ~finally:(fun () ->
      e.constructor_obligations <-
        e.constructor_obligations @ before.constructors)
    (fun () -> ignore (Metas.settle_constructors e))

(* Retry only the instance goals introduced by this branch. A delayed
   instance mismatch must not turn into a successful fallback. *)
let settle_instances (r : Tc_run.t) first earlier =
  let e = r.e in
  let rec collect acc = function
    | (goal : Session.instance_obligation) :: rest
      when goal.instance_token = r.token
           && goal.instance_path == e.path
           && Metas.instance_meta goal >= first ->
        Term.tick e.core;
        collect (goal :: acc) rest
    | tail when tail == earlier ->
        e.instance_obligations <- [];
        Fun.protect ~finally:(fun () ->
            e.instance_obligations <- e.instance_obligations @ earlier)
        @@ fun () ->
        let attempt = Instances.attempt ~record_from:first in
        List.iter
          (fun goal ->
            if not (Instances.run_obligation attempt e ~final:false goal) then
              e.instance_obligations <- goal :: e.instance_obligations)
          acc
    | _ -> ()
  in
  let unresolved () =
    Session.unsupported e r.token
      "catchTC of a computation that leaves constraints"
  in
  try
    collect [] e.instance_obligations;
    match Unify.retry e.core with None -> () | Some _ -> unresolved ()
  with
  | Term.Mismatch -> unresolved ()
  | Session.Error d when not (Quotation.refused d) -> unresolved ()

(* The equations that a branch put in front of those from [before]. *)
let added_equations (r : Tc_run.t) ~before =
  let core = r.e.core in
  let rec collect added pending =
    if pending == before then List.rev added
    else
      match pending with
      | [] ->
          Session.unsupported r.e r.token
            "catchTC across a changed constraint queue"
      | equation :: rest ->
          Term.tick core;
          collect (equation :: added) rest
  in
  collect [] core.postponed

let is_level_bound (e : Session.state) (equation : Term.postponed) =
  Term.tick e.core;
  (not equation.guarded)
  &&
  match (Eval.force e.core equation.left, Eval.force e.core equation.right) with
  | Term.VLevel _, (Term.VFlex _ | Term.VRigid _ | Term.VLevel _)
  | (Term.VFlex _ | Term.VRigid _), Term.VLevel _ ->
      true
  | _ -> false
