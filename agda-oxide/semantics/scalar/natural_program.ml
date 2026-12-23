(* A checked first-order natural program. The entire reachable program,
   including both arms of each case, is admitted before any call is
   specialized. A self edge stays finite in this representation. All other
   references must point to earlier definitions. *)

let definition, earlier, unsupported = Layouts.(definition, earlier, unsupported)

type expression =
  | Literal of int
  | Variable of int
  | Successor of expression
  | Arithmetic of Layouts.arithmetic * expression * expression
  | Call of target * expression list

and target = Self | Earlier of tree

and tree =
  | Return of expression
  | Bind of tree
  | Alias of int * tree
  | Split of { variable : int; zero : tree; successor : tree }

let visit_budget = 256

let charge remaining n =
  if !remaining < n then raise_notrace (Layouts.Refused Layouts.Resource_limit);
  remaining := !remaining - n

type admission = {
  checked : Check.t;
  layout : Layouts.natural;
  remaining : int ref;
}

(* The definition being read and the number of variables bound around the
   term. *)
type scope = { owner : int; size : int }

let extend scope = { scope with size = scope.size + 1 }

let rec term st scope expr =
  charge st.remaining 1;
  match expr with
  | Term.Lit (Term.Nat n) when n >= 0 -> Literal n
  | Term.Con id when id = st.layout.zero -> Literal 0
  | Term.App (Term.Con id, arg) when id = st.layout.suc ->
      Successor (term st scope arg)
  | Term.Var index when index >= 0 && index < scope.size -> Variable index
  | Term.Def id ->
      earlier ~owner:scope.owner id;
      let datatype, body = Layouts.natural_body st.checked id in
      if datatype <> st.layout.datatype then
        unsupported "expected a natural definition";
      term st { owner = id; size = 0 } body
  | Term.App (head, arg) -> application st scope head [ arg ] 1
  | _ -> unsupported "unsupported natural expression"

and application st scope head args arity =
  match head with
  | Term.App (head, arg) when arity < 64 ->
      charge st.remaining 1;
      application st scope head (arg :: args) (arity + 1)
  | Term.Def id -> (
      if id <> scope.owner then earlier ~owner:scope.owner id;
      match (definition st.checked id, args) with
      | (_, Term.Function { builtin = Some _; _ }), [ x; y ] ->
          let op = Layouts.arithmetic st.checked st.layout.datatype id in
          Arithmetic (op, term st scope x, term st scope y)
      | _ ->
          let tree =
            Layouts.natural_function st.checked ~datatype:st.layout.datatype
              ~arity id
          in
          let target =
            if id = scope.owner then Self
            else
              Earlier (branch st { owner = id; size = 0 } ~pending:arity tree)
          in
          Call (target, List.map (term st scope) args))
  | _ ->
      unsupported
        "expected a first-order natural call with at most 64 arguments"

(* Slots count from the oldest binding. Variables count from the newest. A
   successor introduces its predecessor before the [pending] arguments
   arrive. *)
and branch st scope ~pending tree =
  charge st.remaining 1;
  match tree with
  | Term.Body body when pending = 0 -> Return (term st scope body)
  | Term.Bind rest when pending > 0 ->
      Bind (branch st (extend scope) ~pending:(pending - 1) rest)
  | Term.Bound (Term.Var i, rest) when i >= 0 && i < scope.size ->
      Alias (i, branch st (extend scope) ~pending rest)
  | Term.Split
      {
        slot;
        data;
        branches = [: Some (0, zero); Some (1, suc) :];
        index_refinements = None;
      }
    when data = st.layout.datatype && slot >= 0 && slot < scope.size ->
      let successor = branch st (extend scope) ~pending suc in
      let zero = branch st scope ~pending zero in
      Split { variable = scope.size - 1 - slot; zero; successor }
  | _ ->
      unsupported
        "expected a saturated natural function with exhaustive constructor \
         splits"

let admit checked entry =
  let datatype, body = Layouts.natural_body checked entry in
  let layout = Layouts.natural_layout checked datatype in
  term
    { checked; layout; remaining = ref visit_budget }
    { owner = entry; size = 0 }
    body
