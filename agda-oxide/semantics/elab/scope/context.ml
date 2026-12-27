type t = {
  level : int;
  (* A partially refined record may refer to later constructor fields. *)
  first_partial : int;
  (* Inside a flat argument, the slots below this one must be flat to be
     used. Zero elsewhere. *)
  flat_from : int;
  env : Term.operand list;
  types : Term.value list;
  names : string list;
  name_indices : int Scope.Names.t list;
  binders : Term.binder list;
  telescope : Term.term Lazy.t list;
  bound : bool list;
}

let empty () =
  {
    level = 0;
    first_partial = max_int;
    flat_from = 0;
    env = [];
    types = [];
    names = [];
    name_indices = [];
    binders = [];
    telescope = [];
    bound = [];
  }

let index_threshold = 32

let push_name level name names indices =
  match indices with
  | index :: _ -> Scope.Names.add name level index :: indices
  | [] when level + 1 = index_threshold ->
      let _, index =
        List.fold_left
          (fun (slot, index) name ->
            (slot + 1, Scope.Names.add name slot index))
          (0, Scope.no_names ())
          (List.rev names)
      in
      [ Scope.Names.add name level index ]
  | [] -> []

let with_names ctx names =
  if names == ctx.names then ctx
  else
    let name_indices =
      if ctx.level < index_threshold then []
      else
        let rec rebuild level previous indices = function
          | [] -> indices
          | name :: rest ->
              let indices = push_name level name previous indices in
              let previous =
                if level + 1 < index_threshold then name :: previous else []
              in
              rebuild (level + 1) previous indices rest
        in
        rebuild 0 [] [] (List.rev names)
    in
    { ctx with names; name_indices }

(* Reclosing the context can change the codomain. Drop its level and the
   tactic, which only runs for omitted arguments of the original Pi. *)
let context_binder (binder : Term.binder) =
  match (binder.tactic, binder.transport_levels) with
  | None, Term.Unknown_levels -> binder
  | _ ->
      {
        binder with
        Term.tactic = None;
        Term.transport_levels = Term.Unknown_levels;
      }

(* A variable: the new slot evaluates to itself. An inaccessible slot keeps
   its de Bruijn position but is excluded from the scope of new metavariables.
   Closing a local signature should retain in-scope family calls when lossy
   unification is enabled. Expanding the images can unfold a whole proof
   even when the local definition only needs the surrounding telescope. *)
let bind ?written ?(accessible = true) ?(quote = Eval.quote_signature) core ctx
    name binder type_ =
  let binder = context_binder binder in
  {
    level = ctx.level + 1;
    first_partial = ctx.first_partial;
    flat_from = ctx.flat_from;
    env = { Term.operand_raw = Term.VRigid (ctx.level, []) } :: ctx.env;
    types = type_ :: ctx.types;
    names = name :: ctx.names;
    name_indices = push_name ctx.level name ctx.names ctx.name_indices;
    binders = binder :: ctx.binders;
    telescope =
      (match written with
      | Some term -> Lazy.from_val term
      | None -> lazy (Eval.quote_local quote core ctx.level type_))
      :: ctx.telescope;
    bound = accessible :: ctx.bound;
  }

(* A definition evaluates to [value]. Its type can still be abstracted
   over a nested declaration, just like the type of a bound variable.
   Preserve the same in-scope calls in both telescopes. *)
let define core ctx name binder type_ value =
  let binder = context_binder binder in
  {
    level = ctx.level + 1;
    first_partial = ctx.first_partial;
    flat_from = ctx.flat_from;
    env = { Term.operand_raw = value } :: ctx.env;
    types = type_ :: ctx.types;
    names = name :: ctx.names;
    name_indices = push_name ctx.level name ctx.names ctx.name_indices;
    binders = binder :: ctx.binders;
    telescope =
      lazy (Eval.quote_local Eval.quote_signature core ctx.level type_)
      :: ctx.telescope;
    bound = false :: ctx.bound;
  }

let eval core ctx term =
  match term with
  | (Term.App _ | Term.Proj _) when core.Term.faces.path >= 0 ->
      Eval.with_record_lines core (fun () -> Eval.eval core ctx.env term)
  | _ -> Eval.eval core ctx.env term

let quote core ctx value = Eval.quote core ctx.level value

(* The names that terms in [ctx] are shown with, newest first. As Agda
   does, an older variable keeps its name and a later one with the same
   name takes the first free subscript, so two different [A]s show as [A]
   and [A₁]. A slot defined as another variable shows that variable. Any
   other definition, such as a variable that a split refined, is not a
   variable of Agda's context and takes no name from the others. *)
let display ctx =
  let shown = Array.make ctx.level "" in
  let used = Hashtbl.create 16 in
  let rec with_subscript name suffix =
    let candidate = name ^ Print.subscript suffix in
    if Hashtbl.mem used candidate then with_subscript name (suffix + 1)
    else candidate
  in
  let take_name name =
    let name =
      if name = "" || name = "_" || not (Hashtbl.mem used name) then name
      else with_subscript name 1
    in
    Hashtbl.replace used name ();
    name
  in
  let rec assign level (binders : Term.binder list) (env : Term.operand list) =
    match (binders, env) with
    | binder :: binders, cell :: env when level >= 0 ->
        assign (level - 1) binders env;
        shown.(level) <-
          (* Display only: a cell that is not a plain variable takes no name. *)
          (match cell.operand_raw with
          | VRigid (target, []) when target = level -> take_name binder.name
          | VRigid (target, []) when target < level && target >= 0 ->
              shown.(target)
          | _ -> binder.name)
    | _ -> ()
  in
  assign (ctx.level - 1) ctx.binders ctx.env;
  List.init ctx.level (fun index -> shown.(ctx.level - 1 - index))

let show core ctx value = Print.print core (display ctx) (quote core ctx value)
let show_term core ctx term = Print.print core (display ctx) term

let slot_value core ctx slot =
  Eval.force_operand core (List.nth ctx.env (ctx.level - 1 - slot))

let slot_type ctx slot = List.nth ctx.types (ctx.level - 1 - slot)
let slot_binder ctx slot = List.nth ctx.binders (ctx.level - 1 - slot)
let slot_bound ctx slot = List.nth ctx.bound (ctx.level - 1 - slot)

module Aliases = Context_aliases

(* A metavariable is applied to the accessible variables in scope, oldest
   first. Defined slots are not arguments. A new metavariable may take a
   projection of a refined slot instead, which reads the slot's value
   through [fresh]. *)
let applied_meta ~split_pairs (fresh : Term.t or_null) ctx id =
  let rec apply argument index bound env =
    match (bound, env) with
    | [], [] -> Term.Meta id
    | accessible :: bound, cell :: env ->
        let fn = apply argument (index + 1) bound env in
        if accessible then argument fn index cell else fn
    | _ -> raise (Term.Internal "metavariable context")
  in
  let argument =
    match fresh with
    | Null -> fun fn index _ -> Term.App (fn, Term.var index)
    | This core ->
        let { level; env; bound; _ } = ctx in
        let scope = { Pair_slots.core; level; env; bound } in
        fun fn index cell ->
          Context_pairs.apply_to_slot scope ~split_pairs fn
            ~slot:(level - 1 - index)
            (Term.var index) cell
  in
  apply argument 0 ctx.bound ctx.env

let meta_term ctx id = applied_meta ~split_pairs:false Null ctx id

let fresh_meta_term core ctx id =
  applied_meta ~split_pairs:false (This core) ctx id

(* The typed obligation retains the full spine. Generalized metas must
   keep one argument per bound slot so [meta_term] can reconstruct them. *)
let[@inline never] fresh_typed_meta core ctx =
  applied_meta ~split_pairs:true (This core) ctx (Term.fresh_meta core)

let[@inline never] fresh_meta core ctx =
  fresh_meta_term core ctx (Term.fresh_meta core)

(* The same context with the slots from [level] on erased. *)
let erase_from level ctx =
  let rec mark slot = function
    | [] -> []
    | (binder : Term.binder) :: rest ->
        (if slot >= level then { binder with Term.erased = true } else binder)
        :: mark (slot - 1) rest
  in
  { ctx with binders = mark (ctx.level - 1) ctx.binders }

(* The same context with the slots from [level] on flat. *)
let flatten_from level ctx =
  let rec mark slot = function
    | [] -> []
    | (binder : Term.binder) :: rest ->
        (if slot >= level then { binder with Term.flat = true } else binder)
        :: mark (slot - 1) rest
  in
  { ctx with binders = mark (ctx.level - 1) ctx.binders }

(* The scope of an argument with this binder. A flat argument may only use
   flat variables, and so may the solutions of its metavariables. *)
let argument_scope (binder : Term.binder) ctx =
  if binder.flat then
    {
      ctx with
      flat_from = ctx.level;
      bound =
        List.map2
          (fun bound (binder : Term.binder) -> bound && binder.flat)
          ctx.bound ctx.binders;
    }
  else ctx

(* Whether the current position can use the slot: outside flat arguments any,
   inside them a flat one, or one that a match identified with it. *)
let flat_use ctx slot =
  slot >= ctx.flat_from || (slot_binder ctx slot).Term.flat
  ||
  match (List.nth ctx.env (ctx.level - 1 - slot)).Term.operand_raw with
  | Term.VRigid (other, []) when other <> slot ->
      (slot_binder ctx other).Term.flat
  | _ -> false

(* The same context with its erased variables out of the scope of new
   metavariables. *)
let without_erased ctx =
  if List.exists (fun (binder : Term.binder) -> binder.erased) ctx.binders then
    {
      ctx with
      bound =
        List.map2
          (fun bound (binder : Term.binder) -> bound && not binder.erased)
          ctx.bound ctx.binders;
    }
  else ctx

let rec local index name = function
  | [] -> -1
  | candidate :: rest ->
      if String.equal candidate name then index else local (index + 1) name rest

let lookup ctx name =
  match ctx.name_indices with
  | [] -> local 0 name ctx.names
  | index :: _ -> (
      match Scope.Names.find_opt name index with
      | None -> -1
      | Some slot -> ctx.level - 1 - slot)

(* Names defined by an inner declaration shadow variables of the same name. *)
let hide names ctx =
  if names = [] then ctx
  else
    with_names ctx
      (List.map
         (fun name -> if List.mem name names then "" else name)
         ctx.names)

(* Re-evaluate a value after slots were given definitions: variables that now
   have definitions are replaced by them. *)
let refresh core ctx value =
  Eval.eval core ctx.env
    (Eval.quote_before core ~before:max_int ctx.level value)

(* The oldest of [slot] and the slots that no longer stand for themselves,
   which are the definitions and the variables refined earlier. *)
let oldest_refined ctx slot =
  let rec walk level oldest (env : Term.operand list) bound =
    match (env, bound) with
    | [], [] -> oldest
    | { operand_raw = VRigid (self, []) } :: env, true :: bound
      when self = level ->
        walk (level - 1) oldest env bound
    | _ :: env, _ :: bound -> walk (level - 1) (min level oldest) env bound
    | _ -> 0
  in
  walk (ctx.level - 1) slot ctx.env ctx.bound

(* Whether evaluation of the types in [ctx] depends on nothing but its slots,
   so that a type older than every refined slot stays as it is. *)
let has_ordinary_types (core : Term.t) ctx =
  ctx.level <= 64
  && core.call_inference = Unique
  && core.faces.path < 0
  && core.operand_capture = None
  && (not core.scope.reading_line)
  && (not core.scope.reading_endpoint)
  && not (Eval.rewriting_active core)

(* Give [slot] the definition [value] and renew what can mention it. The slots
   from [flexible] on can. A [fresh] slot is mentioned by no type yet.

   A partial split passes [keep_bound]: its slot still stands for the
   projections it leaves undetermined. Later refinements then start at the
   oldest partial record, which can mention newer fields. *)
let refine core ctx ?(keep_bound = false) ?(fresh = false) ~flexible slot value
    =
  let index = ctx.level - 1 - slot in
  let replace_at_index replacement list =
    List.mapi (fun i kept -> if i = index then replacement else kept) list
  in
  let env = replace_at_index { Term.operand_raw = value } ctx.env in
  let bound =
    if keep_bound then ctx.bound else replace_at_index false ctx.bound
  in
  let first_partial =
    if keep_bound then min slot ctx.first_partial else ctx.first_partial
  in
  (* How many of the newest slots, and of their types, to renew. *)
  let recent = ctx.level - min flexible first_partial in
  let is_ordinary =
    first_partial = max_int && (not keep_bound) && has_ordinary_types core ctx
  in
  let recent_types =
    if not is_ordinary then recent
    else if fresh then 0
    else min recent (ctx.level - oldest_refined ctx slot)
  in
  (* A later split can revisit an earlier field's entire proof.
     Keep completed calls and substitute through their arguments. *)
  let retention : Eval.Quotation.retention =
    if
      is_ordinary
      && recent_types > index + 1
      && core.scope.completed_globals > 0
    then Completed
    else Records
  in
  let types = Eval.Quotation.shared () and cells = Eval.Quotation.shared () in
  let renew_type i type_ =
    if i < recent_types then
      Eval.quote_type types retention core ctx.level type_ |> Eval.eval core env
    else type_
  in
  let renew_cell i cell =
    (* A partial refinement can still refer to projections of the old slot.
       Re-evaluating that slot's new value would just read those fields back. *)
    let is_partial = keep_bound && i = index in
    if i < recent && not is_partial then
      Aliases.renew ~shared:cells core ctx.level env bound ctx.binders cell
    else cell
  in
  {
    ctx with
    first_partial;
    env = List.mapi renew_cell env;
    types = List.mapi renew_type ctx.types;
    bound;
  }

let mentions core ctx slot value =
  Term.free_in (ctx.level - 1 - slot) (Eval.quote core ctx.level value)

(* Visit the level of every free variable of [term], a term over [size] slots.

   [record_slot] holds an eta record one of whose fields is being solved. Its
   projections below [before_field] do not depend on that field. In a nested
   pair, neither do the heads after fewer than [before_tail] tails. *)
let (iter_free_levels @ portable) ?(record_slot = -1) ?(before_field = 0)
    ?(before_tail = 0) size (visit @ local) term =
  let is_record depth index =
    index >= depth && size - 1 - (index - depth) = record_slot
  in
  (* In a chain of dependent pairs only heads strictly before the
     target are independent of it. The final tail can still depend on it. *)
  let rec is_earlier_tail depth remaining (term : Term.term) =
    match term with
    | Var index -> is_record depth index
    | Proj (parent, 1, _) when remaining > 1 ->
        is_earlier_tail depth (remaining - 1) parent
    | _ -> false
  in
  let rec go depth (term : Term.term) =
    match term with
    | Var index -> if index >= depth then visit (size - 1 - (index - depth))
    | Def _ | Con _ | Meta _ | Lit _
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ->
        ()
    | Lam (_, body) -> go (depth + 1) body
    | Pi (_, domain, body) ->
        go depth domain;
        go (depth + 1) body
    | App (fn, argument) ->
        go depth fn;
        go depth argument
    | Proj (parent, 0, _)
      when before_tail > 0 && is_earlier_tail depth before_tail parent ->
        ()
    | Proj (Var index, field, _)
      when field < before_field && is_record depth index ->
        (* In an eta record telescope an earlier projection is independent
           of the field being solved, also under a local binder. *)
        ()
    | Proj (record, _, _) -> go depth record
    | Sort (Universe level | Proposition level | Strict level) -> go depth level
  in
  go 0 term [@nontail]

let rec take count list =
  if count = 0 then []
  else
    match list with [] -> [] | head :: rest -> head :: take (count - 1) rest

let rec drop count list =
  if count = 0 then list
  else match list with [] -> [] | _ :: rest -> drop (count - 1) rest

(* The first [level] slots. *)
let truncate ctx level =
  let count = ctx.level - level in
  {
    level;
    first_partial =
      (if ctx.first_partial < level then ctx.first_partial else max_int);
    flat_from = ctx.flat_from;
    env = drop count ctx.env;
    types = drop count ctx.types;
    names = drop count ctx.names;
    name_indices = drop count ctx.name_indices;
    binders = drop count ctx.binders;
    telescope = drop count ctx.telescope;
    bound = drop count ctx.bound;
  }

(* Abstract a type over every slot, outermost first. *)
let close ctx term =
  List.fold_left2
    (fun body binder type_ -> Term.Pi (binder, Lazy.force type_, body))
    term ctx.binders ctx.telescope

(* Abstract a type over the slots from [level] up. *)
let close_above level ctx term =
  let rec go count binders telescope term =
    if count = 0 then term
    else
      match (binders, telescope) with
      | binder :: binders, type_ :: telescope ->
          go (count - 1) binders telescope
            (Term.Pi (binder, Lazy.force type_, term))
      | _ -> term
  in
  go (ctx.level - level) ctx.binders ctx.telescope term

(* As in Agda's hideOrKeepInstance, ordinary parameters become implicit
   and instance parameters remain available to instance search. *)
let hide_parameter (binder : Term.binder) =
  match binder.visibility with
  | Term.Explicit -> { binder with Term.visibility = Term.Implicit }
  | Term.Implicit | Term.Instance -> binder

let close_hidden ctx term =
  List.fold_left2
    (fun body binder type_ ->
      Term.Pi (hide_parameter binder, Lazy.force type_, body))
    term ctx.binders ctx.telescope

(* As upstream's [addConstant] closes a copy that still projects: every
   slot hidden except instance ones, and with [keep_last] the last slot, the
   record value the copy was given, as it is. *)
let close_projection_copy ~keep_last ctx term =
  let _, closed =
    List.fold_left2
      (fun (last, body) (binder : Term.binder) type_ ->
        let binder =
          if last && keep_last then binder else hide_parameter binder
        in
        (false, Term.Pi (binder, Lazy.force type_, body)))
      (true, term) ctx.binders ctx.telescope
  in
  closed

let generic_names level =
  List.init level (fun index -> "x" ^ string_of_int index)
