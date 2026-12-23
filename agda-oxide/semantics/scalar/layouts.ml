(* The checked shapes that scalar lowering represents. Everything else is
   refused, so later stages match on these values alone. *)

module Hir = Check.Hir

type refusal = Unsupported of string | Resource_limit

exception Refused of refusal

let unsupported message = raise_notrace (Refused (Unsupported message))

let definition checked id =
  if id < Hir.first_definition || id >= Hir.global_count checked then
    unsupported "global outside the checked HIR";
  Hir.definition checked id

let earlier ~owner id =
  if id >= owner then unsupported "reference must precede its caller"

type arithmetic = Plus | Minus | Times
type natural = { datatype : int; zero : int; suc : int }
type boolean = { datatype : int; false_ : int; true_ : int }

let explicit (binder : Term.binder) =
  binder.visibility = Term.Explicit && not (binder.irrelevant || binder.erased)

(* {1 Datatypes} *)

(* The constructors of the builtin [name], when [datatype] is that builtin. *)
let builtin_constructors checked datatype name =
  match definition checked datatype with
  | _, Term.Datatype info
    when info.defined && (not info.record) && info.parameters = 0
         && info.indices = 0
         && String.equal (Hir.global_name checked datatype) name ->
      Some info.constructors
  | _ -> None

let is_constructor checked id ~datatype ~ordinal ~fields name =
  let builds_datatype = function
    | Term.Def result -> fields = 0 && result = datatype
    | Term.Pi (binder, Term.Def domain, Term.Def result) ->
        fields = 1 && domain = datatype && result = datatype && explicit binder
    | _ -> false
  in
  match definition checked id with
  | type_, Term.Constructor info ->
      info.datatype = datatype && info.ordinal = ordinal && info.parameters = 0
      && info.fields = fields
      && String.equal (Hir.global_name checked id) name
      && builds_datatype type_
  | _ -> false

let boolean_layout checked datatype =
  let constructor = is_constructor checked ~datatype ~fields:0 in
  match builtin_constructors checked datatype "Agda.Builtin.Bool.Bool" with
  | Some [| false_; true_ |]
    when constructor false_ ~ordinal:0 "Agda.Builtin.Bool.false"
         && constructor true_ ~ordinal:1 "Agda.Builtin.Bool.true" ->
      if Hir.rewrites_boolean checked ~false_ ~true_ then
        unsupported "Boolean constructors have active rewrite rules";
      { datatype; false_; true_ }
  | Some _ -> unsupported "Boolean constructor representation"
  | None -> unsupported "entry must return the checked builtin Boolean type"

let reject_rewrites checked id =
  if Hir.rewrites checked id then
    unsupported "natural definition has active rewrite rules"

let natural_layout checked datatype =
  let constructor = is_constructor checked ~datatype in
  match builtin_constructors checked datatype "Agda.Builtin.Nat.Nat" with
  | Some [| zero; suc |]
    when constructor zero ~ordinal:0 ~fields:0 "Agda.Builtin.Nat.zero"
         && constructor suc ~ordinal:1 ~fields:1 "Agda.Builtin.Nat.suc" ->
      reject_rewrites checked zero;
      reject_rewrites checked suc;
      { datatype; zero; suc }
  | Some _ -> unsupported "natural constructor representation"
  | None -> unsupported "entry must return the checked builtin natural type"

(* {1 Definitions} *)

(* A definition without arguments whose clause is one body, with the datatype
   it returns. *)
let closed_body checked id =
  match definition checked id with
  | ( Term.Def datatype,
      Term.Function
        { tree = Some (Term.Body body); constant = None; builtin = None } ) ->
      Some (datatype, body)
  | _ -> None

(* The type and case tree of a function defined by ordinary clauses. *)
let defined_function checked id =
  match definition checked id with
  | ( signature,
      Term.Function { tree = Some tree; constant = None; builtin = None } ) ->
      Some (signature, tree)
  | _ -> None

(* Whether a type is [arity] explicit arguments and a result, all of one
   datatype. *)
let rec is_operation ~datatype ~arity = function
  | Term.Pi (binder, Term.Def domain, codomain)
    when arity > 0 && domain = datatype && explicit binder ->
      is_operation ~datatype ~arity:(arity - 1) codomain
  | Term.Def result -> arity = 0 && result = datatype
  | _ -> false

let arithmetic checked datatype id =
  match definition checked id with
  | ( signature,
      Term.Function { tree = Some _; constant = None; builtin = Some builtin } )
    when is_operation ~datatype ~arity:2 signature -> (
      reject_rewrites checked id;
      match builtin with
      | Term.Nat_plus -> Plus
      | Term.Nat_minus -> Minus
      | Term.Nat_times -> Times
      | _ -> unsupported "unsupported natural builtin")
  | _ -> unsupported "expected a checked natural arithmetic builtin"

(* The caller validates [datatype] with [natural_layout] and admits the case
   tree separately. *)
let natural_function checked ~datatype ~arity id =
  match defined_function checked id with
  | Some (signature, tree)
    when arity > 0 && arity <= 64 && is_operation ~datatype ~arity signature ->
      reject_rewrites checked id;
      tree
  | _ -> unsupported "expected a saturated explicit natural function"

(* The caller checks the datatype. *)
let natural_body checked id =
  match closed_body checked id with
  | Some closed ->
      reject_rewrites checked id;
      closed
  | None -> unsupported "expected a closed natural definition"
