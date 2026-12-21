type t = {
  level : int;
  (* A partially refined record may refer to later constructor fields. *)
  first_partial : int;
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
  match (binder.Term.tactic, binder.transport_levels) with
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
    env = { Term.operand_raw = Term.VRigid (ctx.level, []) } :: ctx.env;
    types = type_ :: ctx.types;
    names = name :: ctx.names;
    name_indices = push_name ctx.level name ctx.names ctx.name_indices;
    binders = binder :: ctx.binders;
    telescope =
      (match written with
      | Some term -> Lazy.from_val term
      | None -> lazy (quote core ctx.level type_))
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
    env = { Term.operand_raw = value } :: ctx.env;
    types = type_ :: ctx.types;
    names = name :: ctx.names;
    name_indices = push_name ctx.level name ctx.names ctx.name_indices;
    binders = binder :: ctx.binders;
    telescope =
      lazy (Eval.quote_signature core ctx.level type_) :: ctx.telescope;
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
  let rec choose name suffix =
    let candidate = name ^ Print.subscript suffix in
    if Hashtbl.mem used candidate then choose name (suffix + 1) else candidate
  in
  let rec assign level binders env =
    match (binders, env) with
    | (binder : Term.binder) :: binders, value :: env when level >= 0 ->
        (* Display only: a cell that is not a plain variable takes no name. *)
        let value = value.Term.operand_raw in
        assign (level - 1) binders env;
        shown.(level) <-
          (match value with
          | Term.VRigid (target, []) when target = level ->
              let name = binder.Term.name in
              let name =
                if name = "" || name = "_" || not (Hashtbl.mem used name) then
                  name
                else choose name 1
              in
              Hashtbl.replace used name ();
              name
          | Term.VRigid (target, []) when target < level && target >= 0 ->
              shown.(target)
          | _ -> binder.Term.name)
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

module Pairs = Context_pairs

(* After matching both indices, the two copied projections are already
   available through the earlier argument. Only the remaining evidence
   needs an argument of its own. Both pairs have been checked for eta. *)
let fixed_indices core ctx owner constructor second nested outer inner =
  match (outer, inner) with
  | (Term.VCon _ | Term.VLit _), (Term.VCon _ | Term.VLit _) -> true
  | ( Term.VRigid (x, [ Term.EProj (0, first) ]),
      Term.VRigid (y, [ Term.EProj (0, next); Term.EProj (1, parent) ]) ) ->
      let head id =
        let data = (Term.constructor_info core id).Term.datatype in
        (Term.datatype_info core data).Term.projections.(0)
      in
      x = y && x >= 0 && x < owner && parent = second
      && first = head constructor
      && next = head nested
      && slot_bound ctx x
  | _ -> false

(* A metavariable is applied to the accessible variables in scope, oldest
   first. Defined slots are not arguments. A new metavariable may take a
   projection of a refined slot instead, which reads the slot's value
   through [fresh]. *)
let applied_meta ~split_pairs (fresh : Term.t or_null) ctx id =
  let rec go index bound env =
    match (bound, env) with
    | [], [] -> Term.Meta id
    | accessible :: rest, cell :: cells -> (
        let fn = go (index + 1) rest cells in
        if not accessible then fn
        else
          let variable = Term.var index in
          (* After refining an eta pair, the first projection can be
             the only free part of this slot. Passing the computed
             second component would make the spine a non-pattern. This
             includes a constructor fixed by the split or a local call such
             as [f x] after matching a point-preservation proof on refl.
             Only choose arguments when creating a new meta. *)
          match fresh with
          | Null -> Term.App (fn, variable)
          | This core -> (
              match Eval.observed core (Eval.force_operand core cell) with
              | Term.VCon
                  ( constructor,
                    ([
                       {
                         Term.operand_raw =
                           ( Term.VBlocked _ | Term.VLit _ | Term.VDef _
                           | Term.VCon _
                           | Term.VRigid (_, Term.EApp _ :: _) );
                       };
                       {
                         Term.operand_raw =
                           Term.VRigid (owner, [ Term.EProj (0, projection) ]);
                       };
                     ] as fields) )
                when owner = ctx.level - 1 - index
                     && Rename.refined_eta_source core constructor fields = Null
                ->
                  if split_pairs then
                    Pairs.apply core ~level:ctx.level ~env:ctx.env
                      ~bound:ctx.bound fn variable owner constructor projection
                      fields
                  else Term.App (fn, Term.Proj (variable, 0, projection))
              (* A constructor with fields or a local application such as
                   [f (inl x)] fixes the first field. Its arguments are in
                   the refined context, while the second projection remains
                   free. *)
              | Term.VCon
                  ( _,
                    [
                      {
                        Term.operand_raw =
                          Term.VRigid (owner, [ Term.EProj (1, projection) ]);
                      };
                      {
                        Term.operand_raw =
                          ( Term.VCon (_, _ :: _)
                          | Term.VRigid (_, Term.EApp _ :: _) );
                      };
                    ] )
                when owner = ctx.level - 1 - index ->
                  Term.App (fn, Term.Proj (variable, 1, projection))
              | Term.VCon
                  ( constructor,
                    [
                      {
                        Term.operand_raw =
                          Term.VRigid (source, [ Term.EProj (1, second) ]);
                      };
                      {
                        Term.operand_raw =
                          Term.VCon (nested, ([ _; _ ] as fields));
                      };
                    ] )
                when split_pairs && source < ctx.level - 1 - index ->
                  let owner = ctx.level - 1 - index in
                  let arg =
                    Pairs.copied_suffix core ~level:ctx.level ~bound:ctx.bound
                      ~env:ctx.env variable owner constructor nested source
                      second fields
                  in
                  Term.App (fn, arg)
              | Term.VCon
                  ( constructor,
                    [
                      { Term.operand_raw = right };
                      { Term.operand_raw = Term.VRigid (source, []) };
                    ] )
                when split_pairs ->
                  let owner = ctx.level - 1 - index in
                  let arg =
                    match
                      Pairs.parameter_tail core ~level:ctx.level ~env:ctx.env
                        ~bound:ctx.bound variable owner constructor 1 source
                        right
                    with
                    | Null -> variable
                    | This tail -> tail
                  in
                  Term.App (fn, arg)
              (* Two refined pairs can share a head. If it is already an
                 argument in its own right, only the second pair's tail
                 is independent. Never change an existing meta's spine. *)
              | Term.VCon
                  ( constructor,
                    [
                      {
                        Term.operand_raw =
                          Term.VRigid (owner, [ Term.EProj (1, second) ]);
                      };
                      {
                        Term.operand_raw =
                          Term.VRigid (source, [ Term.EProj (0, first) ]);
                      };
                    ] )
                when split_pairs
                     && owner = ctx.level - 1 - index
                     && source >= 0 && source < owner
                     && core.Term.operand_capture = None
                     && (not (Eval.rewriting_active core))
                     && Pairs.pair_first core constructor second = Some first ->
                  let arg =
                    if
                      Pairs.supplied_head core (ctx.level - 1 - source) first fn
                    then Term.Proj (variable, 1, second)
                    else variable
                  in
                  Term.App (fn, arg)
              (* A rigid blocked call or a newly split nullary head
                 fixes the first field. For a constant function require
                 a literal constructor body, so no field is captured. *)
              | Term.VCon
                  ( constructor,
                    [
                      {
                        Term.operand_raw =
                          Term.VRigid (owner, [ Term.EProj (1, projection) ]);
                      };
                      { Term.operand_raw = head };
                    ] )
                when owner = ctx.level - 1 - index
                     && (match head with
                        | Term.VBlocked (_, _, blocker) -> blocker = Term.rigid
                        | Term.VCon (_, [])
                        | Term.VLam
                            ( {
                                visibility = Term.Explicit;
                                erased = false;
                                irrelevant = false;
                                tactic = None;
                                transport_levels =
                                  Term.Unknown_levels | Term.Closed_levels _;
                                _;
                              },
                              { body = Term.Con _; _ } ) ->
                            split_pairs
                            && core.Term.operand_capture = None
                            && not (Eval.rewriting_active core)
                        | _ -> false)
                     && Pairs.eta_pair core constructor projection ->
                  Term.App (fn, Term.Proj (variable, 1, projection))
              (* A split can fix both first fields of a nested pair, as
                 in [(rflₙ , (rflₙ , p.snd.snd))]. Only the innermost
                 second projection remains free. *)
              | Term.VCon
                  ( constructor,
                    [
                      {
                        Term.operand_raw =
                          Term.VCon
                            ( nested,
                              [
                                {
                                  Term.operand_raw =
                                    Term.VRigid
                                      ( owner,
                                        [
                                          Term.EProj (1, tail);
                                          Term.EProj (1, second);
                                        ] );
                                };
                                { Term.operand_raw = inner };
                              ] );
                      };
                      { Term.operand_raw = outer };
                    ] )
                when owner = ctx.level - 1 - index
                     && core.Term.operand_capture = None
                     && (not (Eval.rewriting_active core))
                     && Pairs.eta_pair core constructor second
                     && Pairs.eta_pair core nested tail
                     && fixed_indices core ctx owner constructor second nested
                          outer inner ->
                  Term.App
                    (fn, Term.Proj (Term.Proj (variable, 1, second), 1, tail))
              | Term.VCon
                  ( constructor,
                    [
                      { Term.operand_raw = Term.VCon _ as tail };
                      { Term.operand_raw = Term.VCon (_, (_ :: _ as args)) };
                    ] )
                when split_pairs ->
                  Pairs.indexed_tail core ~level:ctx.level ~bound:ctx.bound fn
                    variable
                    (ctx.level - 1 - index)
                    constructor args tail
              | value when split_pairs ->
                  Pairs.copied_heads core ~level:ctx.level ~bound:ctx.bound
                    ~env:ctx.env fn variable
                    (ctx.level - 1 - index)
                    value
              | _ -> Term.App (fn, variable)))
    | _ -> raise (Term.Internal "metavariable context")
  in
  go 0 ctx.bound ctx.env

let meta_term ctx id = applied_meta ~split_pairs:false Null ctx id

let fresh_meta_term core ctx id =
  applied_meta ~split_pairs:false (This core) ctx id

(* The typed obligation retains the full spine. Generalized metas must
   keep one argument per bound slot so [meta_term] can reconstruct them. *)
let[@inline never] fresh_typed_meta core ctx =
  applied_meta ~split_pairs:true (This core) ctx (Term.fresh_meta core)

let[@inline never] fresh_meta core ctx =
  fresh_meta_term core ctx (Term.fresh_meta core)

(* The same context with its erased variables out of the scope of new
   metavariables. *)
(* The same context with the slots from [level] on erased. *)
let erase_from level ctx =
  let rec mark slot = function
    | [] -> []
    | (binder : Term.binder) :: rest ->
        (if slot >= level then { binder with Term.erased = true } else binder)
        :: mark (slot - 1) rest
  in
  { ctx with binders = mark (ctx.level - 1) ctx.binders }

let without_erased ctx =
  if List.exists (fun (binder : Term.binder) -> binder.Term.erased) ctx.binders
  then
    {
      ctx with
      bound =
        List.map2
          (fun bound (binder : Term.binder) -> bound && not binder.Term.erased)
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
  Eval.eval core ctx.env (Eval.quote core ctx.level value)

(* Give [slot] the definition [value] and re-evaluate the values and types of
   the slots at or above [flexible]. Earlier partial refinements can also
   mention a field introduced by a later split. Refresh from the oldest
   such record without making its other fields flexible.
   A partial record refinement keeps the original slot available for the
   projections it did not determine. *)
let refine core ctx ?(keep_bound = false) ~flexible slot value =
  let index = ctx.level - 1 - slot in
  let env =
    List.mapi
      (fun i v -> if i = index then { Term.operand_raw = value } else v)
      ctx.env
  in
  let bound =
    if keep_bound then ctx.bound
    else List.mapi (fun i b -> if i = index then false else b) ctx.bound
  in
  let first_partial =
    if keep_bound then min slot ctx.first_partial else ctx.first_partial
  in
  let recent = ctx.level - min flexible first_partial in
  (* Types in the unchanged prefix can only mention earlier levels. A
     definition or an earlier refinement can refer to a newer constructor
     field, so stop at the first slot that is no longer its own variable. *)
  let type_limit =
    if
      ctx.level <= 64 && first_partial = max_int && (not keep_bound)
      && core.Term.call_inference = Term.Unique
      && core.faces.path < 0
      && core.operand_capture = None
      && (not core.scope.reading_line)
      && (not core.scope.reading_endpoint)
      && not (Eval.rewriting_active core)
    then
      let rec earlier pos first env bound =
        match (env, bound) with
        | [], [] -> first
        | { Term.operand_raw = Term.VRigid (i, []) } :: env, true :: bound
          when i = pos ->
            earlier (pos - 1) first env bound
        | _ :: env, _ :: bound -> earlier (pos - 1) (min first pos) env bound
        | _ -> 0
      in
      min recent (ctx.level - earlier (ctx.level - 1) slot ctx.env ctx.bound)
    else recent
  in
  let renew_recent quote skip values =
    List.mapi
      (fun i value ->
        if i < type_limit && i <> skip then
          Eval.eval core env (quote core ctx.level value)
        else value)
      values
  in
  (* A partial refinement can still refer to projections of the old slot.
     Re-evaluating that slot's new value would just read those fields back. *)
  let keep = if keep_bound then index else -1 in
  {
    ctx with
    first_partial;
    env =
      List.mapi
        (fun i cell ->
          if i < recent && i <> keep then
            {
              Term.operand_raw =
                Eval.eval core env
                  (Eval.quote core ctx.level (Eval.force_operand core cell));
            }
          else cell)
        env;
    types = renew_recent Eval.quote_for_split (-1) ctx.types;
    bound;
  }

let mentions core ctx slot value =
  Term.free_in (ctx.level - 1 - slot) (Eval.quote core ctx.level value)

let (iter_free_levels @ portable) ?(record_slot = -1) ?(before_field = 0)
    ?(before_tail = 0) size (visit @ local) term =
  (* In a chain of dependent pairs only heads strictly before the
     target are independent of it. The final tail can still depend on it. *)
  let rec earlier depth remaining = function
    | Term.Var i -> i >= depth && size - 1 - (i - depth) = record_slot
    | Term.Proj (parent, 1, _) when remaining > 1 ->
        earlier depth (remaining - 1) parent
    | _ -> false
  in
  let rec go depth = function
    | Term.Var index -> if index >= depth then visit (size - 1 - (index - depth))
    | Term.Def _ | Term.Con _ | Term.Meta _ | Term.Lit _
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        ()
    | Term.Lam (_, body) -> go (depth + 1) body
    | Term.Pi (_, domain, body) ->
        go depth domain;
        go (depth + 1) body
    | Term.App (fn, argument) ->
        go depth fn;
        go depth argument
    | Term.Proj (parent, 0, _)
      when before_tail > 0 && earlier depth before_tail parent ->
        ()
    | Term.Proj (Term.Var index, field, _)
      when field < before_field && index >= depth
           && size - 1 - (index - depth) = record_slot ->
        (* In an eta record telescope an earlier projection is independent
           of the field being solved, also under a local binder. *)
        ()
    | Term.Proj (record, _, _) -> go depth record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        go depth level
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
  match binder.Term.visibility with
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
