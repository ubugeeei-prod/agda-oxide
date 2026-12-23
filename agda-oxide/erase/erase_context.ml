module Ir = Erase_ir

exception Refuse of string

let refuse message = raise_notrace (Refuse message)

(* How a definition reaches the lowered program. [arity] is the number of
   arguments a saturated call takes, and [mask] marks the erased ones. *)
type classification =
  | Type_like
  | Function_def of { arity : int; mask : bool array }
  | Selector of {
      arity : int;
      mask : bool array;
      scrutinee : int;
      on_false : int;
      on_true : int;
    }
  | Builtin_op of { arity : int; mask : bool array; op : Ir.primitive }
  | Constructor_def of { arity : int; mask : bool array; shape : Ir.shape }
  | Proof of { arity : int; refl : int }
  | Foreign_def of string
  | Erased_def

(* The state of one lowering pass. *)
type context = {
  checked : Check.t;
  natural : (int * int) option;
  boolean : (int * int) option;
  foreign : (string, string) Hashtbl.t;
  classes : (int, classification) Hashtbl.t;
  queued : (int, unit) Hashtbl.t;
  mutable queue : int list;
  mutable trusted : string list;
  mutable fresh : int;
  mutable fuel : int;
  proofs : (int, bool) Hashtbl.t;
  inspected : (int, unit) Hashtbl.t;
      (** Datatypes whose values the lowered code splits or projects. *)
  uninspected : (int, unit) Hashtbl.t;
      (** Datatypes that the first pass never inspected, erased in the second. *)
  consulted : (int, unit) Hashtbl.t;
      (** Datatypes whose erasure the pass looked up in [uninspected]. *)
}

let create checked (foreign : Ir.foreign) =
  let table = Hashtbl.create 16 in
  List.iter
    (fun ({ agda_name; code } : Ir.binding) ->
      Hashtbl.replace table agda_name code)
    foreign.bindings;
  {
    checked;
    natural = Check.Hir.natural_constructors checked;
    boolean = Check.Hir.boolean_constructors checked;
    foreign = table;
    classes = Hashtbl.create 64;
    queued = Hashtbl.create 64;
    queue = [];
    trusted = [];
    fresh = 0;
    fuel = 4_000_000;
    proofs = Hashtbl.create 16;
    inspected = Hashtbl.create 64;
    uninspected = Hashtbl.create 1;
    consulted = Hashtbl.create 16;
  }

let fresh ctx =
  let local = ctx.fresh in
  ctx.fresh <- local + 1;
  local

let spend ctx =
  ctx.fuel <- ctx.fuel - 1;
  if ctx.fuel < 0 then refuse "the lowering budget is exhausted"

let enqueue ctx id =
  if not (Hashtbl.mem ctx.queued id) then (
    Hashtbl.replace ctx.queued id ();
    ctx.queue <- id :: ctx.queue)

(* {1 The checked arena} *)

let name ctx id = Check.Hir.global_name ctx.checked id

let definition ctx id =
  if id < 0 || id >= Check.Hir.global_count ctx.checked then
    refuse "a reference outside the checked arena";
  Check.Hir.compiled_definition ctx.checked id

let short_name full =
  match String.rindex_opt full '.' with
  | Some at when at + 1 < String.length full ->
      String.sub full (at + 1) (String.length full - at - 1)
  | _ -> full

let datatype_info ctx id =
  match definition ctx id with
  | _, Term.Datatype info -> info
  | _ -> refuse (name ctx id ^ " is not a datatype")

let constructor_tag ctx id =
  match definition ctx id with
  | _, Term.Constructor info -> info.ordinal
  | _ -> refuse (name ctx id ^ " is not a constructor")

let datatype_of ctx constructor =
  match Check.Hir.compiled_definition ctx.checked constructor with
  | _, Term.Constructor info -> info.datatype
  | _ -> -1

(* A datatype as its constructors name it: a module application copies a
   datatype under a new name whose constructors keep the original. *)
let canonical ctx id =
  match Check.Hir.compiled_definition ctx.checked id with
  | _, Term.Datatype { constructors = [||]; _ } -> id
  | _, Term.Datatype info -> datatype_of ctx info.constructors.(0)
  | _ -> id

(* Whether [id] is the datatype of a builtin, given its two constructors. *)
let is_builtin ctx constructors id =
  match constructors with
  | Some (first, _) -> datatype_of ctx first = id
  | None -> false

let natural_datatype ctx id = is_builtin ctx ctx.natural id
let boolean_datatype ctx id = is_builtin ctx ctx.boolean id

(* {1 Inspected datatypes} *)

(* The code reads a value of [data], so a later pass must not erase it. *)
let inspect ctx data = Hashtbl.replace ctx.inspected (canonical ctx data) ()

let uninspected ctx id =
  let id = canonical ctx id in
  Hashtbl.replace ctx.consulted id ();
  Hashtbl.mem ctx.uninspected id
