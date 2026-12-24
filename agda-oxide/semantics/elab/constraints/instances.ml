include Instances_candidates
include Instances_specificity
include Instances_resolution
module Frozen = Instances_frozen_parameters
module Blockers = Instances_blockers
module Search = Instances_search
module Trials = Instances_trials
module Witness = Instances_witness

let collect, index_candidates = Instances_sources.(collect, index_candidates)
let exists_meta, mentions_fresh = Witness.(exists_meta, mentions_fresh)
let equation_blockers = Witness.equation_blockers
let attempt = Search.attempt

let check ?(bound = false) e ctx candidate goal =
  Trials.check { (Trials.comparison ()) with bound } e ctx candidate goal

let select ~bound e ctx token ~depth ~relevant goal candidates =
  Search.select { Search.e; ctx; token; bound; depth; relevant } goal candidates

(* Conversion may solve an erased argument from a checked witness.
   Search still compares its result with that solution. *)
let irrelevant_evidence e ctx token =
  Term.set_origin e.Session.core token;
  let id = Term.meta_count e.core in
  let meta = Context.fresh_meta e.core ctx in
  Term.mark_irrelevant_goal e.core id;
  meta

(* As in Agda's [computeGeneralization], defer irrelevant goals until
   variables are bound, lest [NonZero m] specialize [NonZero ?n]. *)
let resolve ?meta e ctx token ~irrelevant domain =
  let meta =
    match meta with
    | Some meta -> meta
    | None when irrelevant -> irrelevant_evidence e ctx token
    | None ->
        Term.set_origin e.Session.core token;
        (* A relevant goal keeps its spine in the instance obligation.
           Generalization reconstructs the original bound slots instead. *)
        if Option.is_some e.generalizing then Context.fresh_meta e.core ctx
        else Context.fresh_typed_meta e.core ctx
  in
  Term.set_origin e.core token;
  Search.require
    {
      Search.e;
      ctx;
      token;
      bound = false;
      depth = 0;
      relevant = not irrelevant;
    }
    ~deferred:(irrelevant && e.generalizing <> None)
    (Session.eval e ctx meta) domain;
  meta

(* Capture the binder's quantity when creating the obligation. A deferred
   search restores this mode even after the application has been checked. *)
let resolve_binder ?meta e ctx token (binder : Term.binder) domain =
  let ctx = Context.argument_scope binder ctx in
  Session.erased_position e binder.erased (fun () ->
      resolve ?meta e ctx token ~irrelevant:binder.irrelevant domain)

(* Check an application with instance search postponed, then search for the
   instances it asked for, as Agda's [postponeInstanceConstraints] does. *)
let postponing (e : Session.state) run =
  e.instance_postponing <- e.instance_postponing + 1;
  let result =
    Fun.protect run ~finally:(fun () ->
        e.instance_postponing <- e.instance_postponing - 1)
  in
  if e.instance_postponing = 0 then
    while Metas.settle_instances e do
      ()
    done;
  result
