type diagnostic = Session.diagnostic = {
  path : string;
  source : Source.t;
  start : int;
  length : int;
  line : int;
  column : int;
  message : string;
}

exception Error = Session.Error

type import_error = Session.import_error =
  | Import_limit of string
  | Import_read of string

type library = Session.library =
  | No_library
  | Library of { file : string; flags : string list }
  | Library_error of string

type import = Session.import =
  | Missing
  | Loaded of string * Source.t * library
  | Conflicting_sources of string * string
  | Refused of import_error

type loader = Session.loader

exception Import_failed of import_error

(* An imported module exhausted the budget of its own check. The diagnostic
   locates the last position that check recorded; its message is empty. *)
exception Import_exhausted of Term.resource * diagnostic

type goal = Session.goal

type interaction = Session.interaction = {
  goal : goal -> Parse.expr -> int -> unit;
  probe_token : int;
  probe : goal -> Term.term -> unit;
  waiting : Term.postponed -> unit;
}

type session = Session.session

(* Modules and files. *)

let add_sort name universe scope =
  Scope.add scope name
    (Scope.entry (Session.Sort_name universe) Mixfix.default_fixity)

let add_set set_id scope =
  let set =
    Scope.entry (Session.Sort_name Session.Set_name) Mixfix.default_fixity
  in
  Scope.add scope "Set" { set with quoted = [ Term.Defined_name set_id ] }

let primitive_module set_id =
  let add scope name entity fixity =
    Scope.add scope name (Scope.entry entity fixity)
  in
  let scope =
    Scope.empty () |> add_set set_id
    |> add_sort "Setω" Session.Omega_name
    |> add_sort "SSet" Session.Strict_name
    |> add_sort "SSetω" Session.Strict_omega_name
  in
  let scope =
    scope
    |> add_sort "Prop" Session.Prop_name
    |> add_sort "Propω" Session.Prop_omega_name
  in
  let scope =
    add scope "Level"
      (Session.global_entity Term.level_type 0 0)
      Mixfix.default_fixity
  in
  let scope =
    add scope "LevelUniv" (Session.Sort_name Session.Level_universe_name)
      Mixfix.default_fixity
  in
  let scope =
    add scope "lzero"
      (Session.global_entity Term.level_zero 0 0)
      Mixfix.default_fixity
  in
  let scope =
    add scope "lsuc"
      (Session.global_entity Term.level_suc 0 0)
      Mixfix.default_fixity
  in
  add scope "_⊔_"
    (Session.global_entity Term.level_max 0 0)
    { Mixfix.associativity = Mixfix.Left; level = 6.0 }

(* The core reserves entries through [erased]. Set follows them before
   the first definition from a source file. *)
let first_definition = Term.erased + 2

let session ?eval_mode ?max_steps ?max_depth ?(safe = false)
    ?(rewriting = false) () =
  let core = Term.create ?eval_mode ?max_steps ?max_depth () in
  (* Agda's PrimitiveSort has a stable QName and a type even though
     ordinary sort applications elaborate directly to Sort. *)
  let set_id =
    let type_ =
      Term.Sort
        (Term.Universe
           (Term.App (Term.Def Term.level_suc, Term.Def Term.level_zero)))
    in
    let set = Term.VSort (Term.VUniverse Term.zero_level) in
    Term.add_global core ~name:"Agda.Primitive.Set" ~type_
      ~type_value:(Term.VSort (Term.VUniverse (Operators.closed_level 1)))
      (Term.Function
         { Term.tree = None; Term.constant = Some set; Term.builtin = None })
  in
  assert (Term.global_count core = first_definition);
  {
    Session.core;
    Session.set_id;
    Session.default_options = Options.initial ~safe ~rewriting;
    Session.primitives =
      Scope.identify (primitive_module set_id) "Agda.Primitive";
    Session.modules = Hashtbl.create 64;
    Session.loaded = Interface.view ();
    Session.view = Interface.view ();
    Session.interfaces = 0;
    Session.generalizables = [||];
    Session.generalizable_count = 0;
    Session.definitions = 0;
    Session.debug_trace = ([], 0);
    Session.next_synonym_warning_id = -1;
    Session.section_count = 0;
    Session.next_copied_name = 0;
    Session.irrelevant = Session.Ids.create 16;
    Session.irrelevant_lambda = Session.Ids.create 1;
    Session.macros = Session.Ids.create 4;
    Session.erased = Session.Ids.create 16;
    Session.generalized = Session.Ids.create 16;
    Session.kept_types = Session.Ids.create 16;
    Session.literal_names = Session.Ids.create 4;
    Session.fields = Session.Ids.create 64;
    Session.module_parameters = Session.Ids.create 64;
    Session.applied_records = Session.Ids.create 8;
    Session.applied_copies = [||];
    Session.field_names = Session.Ids.create 64;
    Session.field_origins = Session.Ids.create 16;
    Session.display_targets = Session.Ids.create 1;
    Session.not_projection_like = Session.Ids.create 8;
    Session.assumed_terminating = Session.Ids.create 8;
    Session.terminating_scope = false;
    Session.field_scoped = Session.Ids.create 8;
    Session.bound_copies = Session.Ids.create 8;
    Session.section_types = Session.Ids.create 8;
    Session.datatype_sections = Session.Ids.create 64;
    Session.module_sections = Hashtbl.create 64;
    Session.inline = Session.Ids.create 16;
    Session.let_values = Session.Ids.create 8;
    Session.overlap = Session.Ids.create 8;
    Session.unmatchable = Session.Ids.create 8;
    Session.higher_inductive = Session.Ids.create 8;
    Session.seals = Session.Ids.create 16;
    Session.unfoldings = Session.Ids.create 8;
    Session.instance_terms = Session.Ids.create 16;
    Session.constructor_signatures = Session.Ids.create 16;
    Session.meta_names = Session.Ids.create 16;
    Session.instance_projections = Session.Ids.create 4;
    Session.instance_registrations = Session.Ids.create 64;
    Session.copattern_fields = Session.Ids.create 8;
    Session.shown = [];
    Session.bound_generalized = [];
    Session.coinductive = Session.Ids.create 8;
    Session.guarding_projections = Session.Ids.create 8;
    Session.eta_refused = Session.Ids.create 8;
    Session.inductive_records = Session.Ids.create 8;
    Session.polarities = Session.Ids.create 8;
    Session.occurrences = Session.Ids.create 64;
    Session.open_sorts = Session.Ids.create 8;
  }

(* Definitions of the checked file itself, without its imports. *)
let definitions session = session.Session.definitions
let debug_messages session = List.rev (fst session.Session.debug_trace)

(* Goals, as seen by a proof search. *)
let goal_names goal = goal.Session.goal_ctx.names

let goal_visibility goal =
  match Eval.force goal.Session.goal_core goal.goal_type with
  | Term.VPi (binder, _, _) -> Some binder.Term.visibility
  | _ -> None

let goal_accepts goal index =
  index >= 0
  && index < goal.Session.goal_ctx.level
  && Unify.convertible goal.goal_core goal.goal_ctx.level
       (List.nth goal.goal_ctx.types index)
       goal.goal_type

let goal_enter goal name =
  match Eval.force goal.Session.goal_core goal.goal_type with
  | Term.VPi (binder, domain, closure) ->
      let ctx = goal.goal_ctx in
      {
        goal with
        Session.goal_ctx =
          Context.bind goal.goal_core ctx name { binder with Term.name } domain;
        Session.goal_type =
          Eval.instantiate goal.goal_core closure
            (Term.VRigid (ctx.Context.level, []));
      }
  | _ -> invalid_arg "Elab.goal_enter: the goal is not a function type"

let core (session : session) = session.Session.core

(* A definition with what it withholds outside its scope. *)
let withheld_definition (session : session) id =
  let global = Term.global session.Session.core id in
  match (global.Term.definition, Session.Ids.find_opt session.seals id) with
  | Term.Function fn, Some seal when global.sealed ->
      Term.Function { fn with Term.tree = seal.Session.withheld }
  | Term.Datatype info, Some seal when global.sealed ->
      Term.Datatype { info with Term.eta = seal.Session.eta }
  | definition, _ -> definition

(* A copy of a session with writable entries of its own: the kernel's
   entries and every table. Terms, values, and scopes are immutable and stay
   shared. [view] is the copy's view of the module being checked. *)
let fork_session (state : session) ~fuel ~view ~bound_generalized ~debug_trace =
  {
    Session.core = Term.fork state.Session.core ~fuel;
    Session.default_options = state.default_options;
    Session.primitives = state.primitives;
    Session.set_id = state.set_id;
    Session.modules = Hashtbl.copy state.modules;
    Session.loaded = Interface.fork state.loaded;
    Session.view;
    Session.interfaces = state.interfaces;
    Session.generalizables = Array.copy state.generalizables;
    Session.generalizable_count = state.generalizable_count;
    Session.definitions = state.definitions;
    Session.debug_trace;
    Session.next_synonym_warning_id = state.next_synonym_warning_id;
    Session.section_count = state.section_count;
    Session.next_copied_name = state.next_copied_name;
    Session.literal_names = Session.Ids.copy state.literal_names;
    Session.irrelevant = Session.Ids.copy state.irrelevant;
    Session.irrelevant_lambda = Session.Ids.copy state.irrelevant_lambda;
    Session.macros = Session.Ids.copy state.macros;
    Session.erased = Session.Ids.copy state.erased;
    Session.fields = Session.Ids.copy state.fields;
    Session.module_parameters = Session.Ids.copy state.module_parameters;
    Session.applied_records = Session.Ids.copy state.applied_records;
    Session.applied_copies = Array.copy state.applied_copies;
    Session.field_names = Session.Ids.copy state.field_names;
    Session.field_origins = Session.Ids.copy state.field_origins;
    Session.display_targets = Session.Ids.copy state.display_targets;
    Session.not_projection_like = Session.Ids.copy state.not_projection_like;
    Session.assumed_terminating = Session.Ids.copy state.assumed_terminating;
    Session.terminating_scope = false;
    Session.field_scoped = Session.Ids.copy state.field_scoped;
    Session.bound_copies = Session.Ids.copy state.bound_copies;
    Session.section_types = Session.Ids.copy state.section_types;
    Session.datatype_sections = Session.Ids.copy state.datatype_sections;
    Session.module_sections = Hashtbl.copy state.module_sections;
    Session.inline = Session.Ids.copy state.inline;
    Session.let_values = Session.Ids.copy state.let_values;
    Session.overlap = Session.Ids.copy state.overlap;
    Session.unmatchable = Session.Ids.copy state.unmatchable;
    Session.higher_inductive = Session.Ids.copy state.higher_inductive;
    Session.coinductive = Session.Ids.copy state.coinductive;
    Session.guarding_projections = Session.Ids.copy state.guarding_projections;
    Session.eta_refused = Session.Ids.copy state.eta_refused;
    Session.inductive_records = Session.Ids.copy state.inductive_records;
    Session.polarities = Session.Ids.copy state.polarities;
    Session.occurrences = Session.Ids.copy state.occurrences;
    Session.open_sorts = Session.Ids.copy state.open_sorts;
    Session.kept_types = Session.Ids.copy state.kept_types;
    Session.generalized = Session.Ids.copy state.generalized;
    Session.seals = Session.Ids.copy state.seals;
    Session.unfoldings = Session.Ids.copy state.unfoldings;
    Session.instance_terms = Session.Ids.copy state.instance_terms;
    Session.constructor_signatures =
      Session.Ids.copy state.constructor_signatures;
    Session.meta_names = Session.Ids.copy state.meta_names;
    Session.instance_projections = Session.Ids.copy state.instance_projections;
    Session.instance_registrations =
      Session.Ids.copy state.instance_registrations;
    Session.copattern_fields = Session.Ids.copy state.copattern_fields;
    Session.shown = state.shown;
    Session.bound_generalized;
  }

module Import_snapshot : sig @@ portable
  (** The checker state after a root's leading imports. Each module, the root
      included, has a step budget of its own, so a restoration charges nothing
      for the saved modules. It is refused when a budget is smaller than one of
      their recorded costs, where checking them again would run out. *)

  type t : immutable_data
  type serial

  val capture : session -> t option
  val fits : t -> max_steps:int -> bool
  val restore : t -> max_steps:int -> session option
  val capture_serial : session -> allow_large:bool -> serial option
  val is_large : serial -> bool
  val serial_fits : serial -> max_steps:int -> bool
  val restore_serial : serial -> max_steps:int -> session option

  val capture_forked : session -> serial option
  (** A structural checkpoint of any size, for a cache that bounds what it
      retains itself. Refused where [capture_serial] refuses, except that a
      cheap import is kept too. *)

  val serial_steps : serial -> int
  (** The kernel steps that checking the saved modules took in all, including
      the root's own work before the checkpoint. *)

  val serial_entries : serial -> int
  (** Kernel globals and metavariables that the checkpoint holds. *)
end = struct
  (* [work] sums the recorded costs; [largest] is the costliest module. *)
  type cost = { work : int; largest : int }
  type t = { image : string; cost : cost }

  type serial =
    | Encoded of t
    | Forked of { state : session; cost : cost; large : bool }

  let fork state ~fuel =
    fork_session state ~fuel ~view:(Interface.view ()) ~bound_generalized:[]
      ~debug_trace:([], 0)

  let capture_with ?(min_steps = 1_024) (session : session) capture =
    let core = session.Session.core in
    let own = core.Term.max_steps - Term.remaining_steps core in
    let cost =
      Hashtbl.fold
        (fun _ state cost ->
          match state with
          | Session.Checked interface ->
              {
                work = cost.work + interface.Interface.cost;
                largest = max cost.largest interface.cost;
              }
          | Session.Checking -> cost)
        session.modules
        { work = own; largest = own }
    in
    if
      session.core.depth <> 0
      || session.core.postponed <> []
      || Option.is_some session.core.solution_trail
      || session.core.preserved_meta_scopes <> []
      || session.core.signature_mark <> 0
      || Option.is_some session.core.operand_capture
      || session.definitions <> 0 || cost.work < min_steps
    then None
    else
      try
        let modules = Hashtbl.copy session.modules in
        Hashtbl.filter_map_inplace
          (fun _ -> function
            | Session.Checking -> None
            | Session.Checked _ as state -> Some state)
          modules;
        let saved : session =
          {
            session with
            Session.modules;
            Session.view = Interface.view ();
            Session.debug_trace = ([], 0);
          }
        in
        Some (capture saved cost)
      with Failure _ | Invalid_argument _ | Out_of_memory | Stack_overflow ->
        None

  let encode (state : session) limit finish =
    let state =
      {
        state with
        Session.core =
          {
            state.core with
            Term.evaluation =
              Term.fresh_evaluation_cache state.Session.core.evaluation;
            Term.scope = Term.evaluation_scope ();
          };
      }
    in
    let buffer = Bytes.create limit in
    (* Images stay in this process. Preserve sharing, with suspended
       computations refused by the closure-free encoder. *)
    let length = Marshal.to_buffer buffer 0 limit state [] in
    finish buffer length

  let encoded state cost =
    let image =
      encode state
        (2 * 1024 * 1024)
        (fun buffer length -> Bytes.sub_string buffer 0 length)
    in
    { image; cost }

  let capture session = capture_with session encoded

  let ready_to_share (state : session) =
    Array.for_all
      (fun variable ->
        List.for_all Lazy.is_val variable.Session.variable_telescope)
      state.Session.generalizables

  let large cost entries = cost.work > 65_536 || entries > 4_096

  let capture_serial session ~allow_large =
    capture_with session (fun state cost ->
        let entries =
          Term.global_count state.Session.core + Term.meta_count state.core
        in
        let large = large cost entries in
        let fits =
          (not large)
          || (allow_large && cost.work <= 524_288 && entries <= 65_536)
        in
        if fits && ready_to_share state then
          Forked { state = fork state ~fuel:state.core.fuel; cost; large }
        else Encoded (encoded state cost))

  let entries (state : session) =
    Term.global_count state.Session.core + Term.meta_count state.core

  (* [capture_with] keeps [Failure] and allocation failures from escaping;
     a state that cannot be shared yet is refused rather than encoded. *)
  let capture_forked session =
    Option.join
      (capture_with ~min_steps:0 session (fun state cost ->
           if ready_to_share state then
             Some
               (Forked
                  {
                    state = fork state ~fuel:state.core.fuel;
                    cost;
                    large = large cost (entries state);
                  })
           else None))

  let serial_cost = function Encoded { cost; _ } | Forked { cost; _ } -> cost
  let serial_steps serial = (serial_cost serial).work

  let serial_entries = function
    | Encoded _ -> 0
    | Forked { state; _ } -> entries state

  let is_large = function Encoded _ -> false | Forked { large; _ } -> large
  let fits snapshot ~max_steps = snapshot.cost.largest <= max_steps

  let serial_fits snapshot ~max_steps =
    (serial_cost snapshot).largest <= max_steps

  (* The root is checked again from its start with a budget of its own. *)
  let with_budget (session : session) ~max_steps =
    session.Session.core.max_steps <- max_steps;
    session.core.fuel <- max_steps;
    session

  let restore snapshot ~max_steps =
    if not (fits snapshot ~max_steps) then None
    else
      match (Marshal.from_string snapshot.image 0 : session) with
      | session -> Some (with_budget session ~max_steps)
      | exception (Failure _ | Invalid_argument _ | Out_of_memory) -> None

  let restore_serial snapshot ~max_steps =
    match snapshot with
    | Encoded image -> restore image ~max_steps
    | Forked { state; cost; _ } when cost.largest <= max_steps -> (
        try Some (with_budget (fork state ~fuel:max_steps) ~max_steps)
        with Out_of_memory -> None)
    | Forked _ -> None
end
