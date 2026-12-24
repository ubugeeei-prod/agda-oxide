(* One run of the TC interpreter: what it may see and define, the holes it
   made, and the values whose syntax it withholds. *)

(* A failure of the computation: Agda's [typeError], a failed [unify], or a
   type error while checking an unquoted term. [catchTC] recovers from it. *)
exception Failed of string

(* An unquote error, outside the failures handled by catchTC. *)
exception Commit_after_definition

let commit_error = "Cannot use commitTC after declaring new definitions"

(* Definitions owned by one invocation of the TC interpreter. *)
type generation = {
  (* Names that [unquoteDecl] or [freshName] made and that are not declared
     yet, with the token that names each in the declaration, if any. *)
  reserved : (int, int option) Hashtbl.t;
  (* The functions that [defineFun] may define: the names of [unquoteDef]
     and the functions declared here. *)
  definable : (int, unit) Hashtbl.t;
  (* The names the declaration must leave defined, newest first. *)
  mutable told : int list;
  (* Reserving a name alone does not declare it. *)
  mutable dirty : bool;
  (* The names the declaration brings into scope, with their tokens. *)
  mutable scoped : (int * int) list;
  mutable next_key : int;
  tactic : bool;
  (* The datatype of [unquoteDecl data] and the constructors it names. *)
  mutable data : (int * int list) option;
}

(* Agda numbers term variables, then the clause telescope, then outer
   variables. [slots] maps each telescope index to its level at [base]. *)
type clause_scope = {
  slots : int option array;
  base : int;
  outer : Session.ctx;
}

type quotation_origin =
  | Instance_body of Session.ctx
  | Product_component of Session.ctx
  | Other_context
  | Original_context
  | Inferred_hole
  | Restricted_application of int * Term.term

type exclusions =
  | No_exclusions
  | One_exclusion of int
  | Several_exclusions
  | Functions of int list

type hole = Term.term * Term.value * Session.ctx * Term.term option

type local_hole =
  | Domain of int
  | Index of int * int * Session.obligation
  | Pattern of Session.obligation * Session.obligation
  | Telescope of Term.value * Term.term * int * Session.obligation list

type t = {
  excluded : exclusions;
  strict : bool;
  speculating : bool;
  e : Session.state;
  token : int;
  kit : Quotation.kit;
  holes : hole Session.Generated.t ref;
  queried : (int * int option) ref;
  (* The holes that [unify] gave a call checked at their type: the
     metavariable, its solution and the range of those made meanwhile. *)
  typed : (int * Term.value * int * int) list ref;
  local_domains : local_hole Session.Generated.t ref;
  unit : int;
  operations : (int * string) list;
  pattern_lambda : int Lazy.t;
  withheld : bool ref;
  (* Term, type, context size and origin by key. *)
  stand_ins :
    (int, Term.term * Term.term Lazy.t * int * quotation_origin) Hashtbl.t;
  (* [withNormalisation]'s setting for operations that process their result. *)
  normalising : bool ref;
  (* [inContext] extends the original context. *)
  origin : Session.ctx;
  (* Hidden lambdas inserted after variable resolution have no number. *)
  inserted : int list;
  (* Most tactics never declare a name. *)
  generation : generation Lazy.t;
  (* A surrounding unification trial could undo a successful TC action
     without restoring its evidence table. *)
  owns_trials : bool;
  (* Number of active reversible TC computations. *)
  catching : int ref;
  handled : bool;
  (* Within a generated clause: where its variables are. *)
  clause : clause_scope option;
}

(* [catchTC] and [runSpeculative] nest inside the core's solution
   trail. The trail handles assignments, fresh metas and equations.
   Keep the elaborator queues and the interpreter's reflection keys at
   the same rollback point. Fuel spent in a discarded branch stays spent.

   The result runs an action from this point, and returns to it. *)
let checkpoint r =
  let e = r.e in
  let core = e.Session.core in
  let first = Term.meta_count core in
  let limit = ref first in
  let stand_ins = Hashtbl.length r.stand_ins in
  let kept cell =
    let value = !cell in
    fun () -> cell := value
  in
  let holes = kept r.holes
  and queried = kept r.queried
  and typed = kept r.typed
  and local_domains = kept r.local_domains
  and withheld = kept r.withheld
  and sizes = kept e.size_constraints
  and size_domains = kept e.size_domain_checks in
  let {
    Session.obligations;
    constructor_obligations;
    instance_obligations;
    unquoted;
    warnings;
    deferred_usages;
    user_warning_sites;
    _;
  } =
    e
  in
  let debug_trace = e.session.debug_trace in
  let operand_capture = core.operand_capture in
  let restore () =
    holes ();
    queried ();
    typed ();
    local_domains ();
    withheld ();
    sizes ();
    size_domains ();
    for key = Hashtbl.length r.stand_ins - 1 downto stand_ins do
      Hashtbl.remove r.stand_ins key
    done;
    (* A later fresh meta may reuse a discarded sort's index. *)
    for meta = first to !limit - 1 do
      Session.Ids.remove e.session.open_sorts meta;
      Session.Ids.remove e.session.instance_terms meta
    done;
    e.obligations <- obligations;
    e.constructor_obligations <- constructor_obligations;
    e.instance_obligations <- instance_obligations;
    e.unquoted <- unquoted;
    e.warnings <- warnings;
    e.deferred_usages <- deferred_usages;
    e.user_warning_sites <- user_warning_sites;
    e.session.debug_trace <- debug_trace;
    core.operand_capture <- operand_capture
  in
  (* An action changes its own copies of the mutable tables. *)
  let copy_tables () =
    (* Input positions carry prior operands across a nested action. *)
    core.operand_capture <-
      Option.map
        (fun (capture : Term.operand_capture) ->
          { capture with operands = Array.copy capture.operands })
        operand_capture;
    e.user_warning_sites <-
      Option.map
        (fun table ->
          Term.charge core (Session.Ids.length table);
          Session.Ids.copy table)
        user_warning_sites
  in
  let within action =
    let depth = Term.depth core in
    Term.enter core;
    incr r.catching;
    Fun.protect
      ~finally:(fun () ->
        limit := Term.meta_count core;
        decr r.catching;
        Term.restore_depth core depth)
      (fun () ->
        copy_tables ();
        action ())
  in
  (within, restore)

(* A keyed stand-in allows unquoting at its checked type. *)
let withhold_as origin r (ctx : Session.ctx) value type_ =
  let key = Hashtbl.length r.stand_ins in
  let core = r.e.core in
  Hashtbl.replace r.stand_ins key
    ( Eval.quote core ctx.Context.level value,
      lazy (Eval.quote core ctx.level (Lazy.force type_)),
      ctx.level,
      match origin with
      | Instance_body _ | Product_component _ -> origin
      | _ -> if ctx.env != r.origin.env then Other_context else origin );
  r.withheld := true;
  Term.VDef
    ( Term.erased,
      [ Term.EApp { Term.operand_raw = Term.VLit (Term.Metavariable key) } ] )

let withhold ?(inferred_hole = false) r ctx value type_ =
  withhold_as
    (if inferred_hole then Inferred_hole else Original_context)
    r ctx value type_

(* A withheld value that is never unquoted, such as a function's clauses. *)
let withheld_value r =
  r.withheld := true;
  Term.VDef (Term.erased, [])

let caught r = { r with handled = true }

(* Whether every definition may be unfolded. *)
let unrestricted r = r.excluded = No_exclusions

(* Whether solutions are neither being tried nor captured, so that waiting
   constraints can be settled for good. *)
let settles (e : Session.state) =
  e.core.solution_trail = None && e.core.operand_capture = None

(* Whether [ctx] is the context where the metaprogram was called. *)
let at_origin r (ctx : Session.ctx) = ctx.env == r.origin.env

(* Whether reflected variables are the positions of the context itself. *)
let plain_numbering r = r.kit.order = None && r.clause = None && r.inserted = []

let restricts_functions r =
  match r.excluded with Functions _ -> true | _ -> false

(* What follows a computation: the functions that take its result, and the
   use of a local declaration after its last operation. *)
type continuation =
  | Done
  | Then of Term.value * continuation
  | Final_local of (Session.ctx -> unit)

(* The result of a computation, with its checked syntax where that is known. *)
type returned =
  | Evaluated of Term.value
  | With_operand of Term.value * Term.closure

let returned_value = function
  | Evaluated value | With_operand (value, _) -> value
