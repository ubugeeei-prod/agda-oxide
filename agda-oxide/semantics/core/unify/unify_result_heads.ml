module Variance = Unify_variance

(* Upstream [Agda.TypeChecking.Injectivity]. What the body of a clause
   returns, read before the clause applies. *)
type head =
  | Head_constant of int
  | Head_argument of int
  | Head_rigid of int
  | Head_pi
  | Head_sort
  | Head_unknown

(* What the patterns above a body have matched so far. A clause tree fills
   and clears a cell while it is walked. *)
type pattern_cell =
  | Hole
  | Matched of int * pattern_cell ref list
  | Matched_literal of Term.literal
  | Forced of Term.term * slot list

and slot =
  | Argument of int * pattern_cell ref
  | Field of pattern_cell ref
  | Computed of Term.term * slot list

(* The body returns a variable bound below a constructor pattern. *)
exception Not_injective

let literal_head st = function
  | (Term.Nat _ | Term.Wide_nat _) as number when st.Term.nat_zero >= 0 ->
      Head_constant
        (if Term.natural_zero number then st.nat_zero else st.nat_suc)
  | _ -> Head_unknown

(* An eta record pattern exposes fields even for a neutral argument.
   Follow a single such split only for a saturated call whose body has
   a fixed datatype or pair head. Field aliases do not consume arguments. *)
let eta_result_head st id tree arguments =
  (* Notation such as [pair = Σ] can introduce a plain alias. Only a
     fixed datatype head survives, never a variable or another split. *)
  let datatype_head term =
    match Variance.application_head term with
    | Term.Def head when head <> Term.erased -> (
        match (Term.global st head).Term.definition with
        | Term.Datatype _ -> Head_constant head
        | _ -> Head_unknown)
    | _ -> Head_unknown
  in
  let rec walk split arity tree =
    Term.tick st;
    match tree with
    | Term.Bind rest -> walk split (arity + 1) rest
    | Term.Split { slot; data; branches; index_refinements = None }
      when (not split) && slot < arity && Term.eta_record st data
           && Iarray.length branches = 1 -> (
        match Iarray.get branches 0 with
        | Some (_, rest) -> walk true arity rest
        | None -> Head_unknown)
    | Term.Bound (Term.Var _, rest) when split -> walk true arity rest
    | Term.Body term when split && List.compare_length_with arguments arity = 0
      -> (
        match Term.spine_view [] term with
        | Term.Con c, [ _; _ ]
          when (not (Term.global st c).sealed)
               && Term.eta_record st (Term.constructor_info st c).datatype ->
            Head_constant c
        | Term.Def head, args when head <> Term.erased -> (
            match Term.global st head with
            | { Term.definition = Term.Datatype _; _ } -> Head_constant head
            | {
             Term.sealed = false;
             Term.definition =
               Term.Function { Term.tree = Some alias; Term.builtin = None; _ };
             _;
            } -> (
                match Variance.alias_body 0 alias with
                | Some (count, body)
                  when List.compare_length_with args count >= 0 ->
                    datatype_head body
                | _ -> Head_unknown)
            | _ -> Head_unknown)
        | _ -> Head_unknown)
    | _ -> Head_unknown
  in
  if (Term.global st id).Term.sealed || Eval.rewriting_active st then
    Head_unknown
  else walk false 0 tree

(* Upstream [headSymbol] of a clause body, with the clause's patterns in
   place of its variables. *)
let rec cell_head st cell =
  match !cell with
  | Hole -> None
  | Matched (constructor, _) -> Some (Head_constant constructor)
  | Matched_literal literal -> Some (literal_head st literal)
  | Forced (term, slots) -> Some (body_head st slots term [])

and body_head st slots term arguments =
  Term.tick st;
  match term with
  | Term.App (fn, argument) -> body_head st slots fn (argument :: arguments)
  | Term.Var index -> (
      match (arguments, List.nth_opt slots index) with
      | _ :: _, _ | _, None -> Head_unknown
      | [], Some (Argument (position, cell)) -> (
          match cell_head st cell with
          | None -> Head_argument position
          | Some head -> head)
      | [], Some (Field cell) -> (
          (* Upstream only inverts a variable bound directly by a clause
             pattern. *)
          match cell_head st cell with
          | None -> raise Not_injective
          | Some head -> head)
      | [], Some (Computed (term, slots)) -> body_head st slots term [])
  | Term.Con constructor -> Head_constant constructor
  | Term.Lit literal -> literal_head st literal
  | Term.Def id when id = Term.erased -> Head_unknown
  | Term.Def id -> (
      match (Term.global st id).Term.definition with
      | Term.Datatype _ | Term.Axiom -> Head_constant id
      | Term.Function { Term.tree = Some tree; Term.builtin = None; _ } -> (
          match Variance.alias_body 0 tree with
          | Some (arity, body) when arity <= List.length arguments -> (
              let surplus = List.drop arity arguments in
              (* Charge forwarded arguments again on each unfolding. *)
              if surplus <> [] then Term.charge st (List.length surplus);
              let rec strip arguments = function
                | Term.App (fn, _) -> strip (arguments + 1) fn
                | head -> (head, arguments)
              in
              match strip 0 body with
              | Term.Var index, extra when index < arity -> (
                  let argument = List.nth arguments (arity - 1 - index) in
                  (* In [apply tree x = tree x], the supplied constructor
                     survives application. An arbitrary function need not. *)
                  if extra = 0 && surplus = [] then
                    body_head st slots argument []
                  else
                    match Variance.application_head argument with
                    | Term.Con constructor -> Head_constant constructor
                    | _ -> Head_unknown)
              (* A point-free alias may forward the remaining arguments
                 to another alias. Its bound variables are not clause slots. *)
              | _ -> body_head st [] body surplus)
          | None -> eta_result_head st id tree arguments
          | Some _ -> Head_unknown)
      | _ -> Head_unknown)
  | Term.Pi _ -> Head_pi
  | Term.Sort _ -> Head_sort
  | Term.Lam _ | Term.Meta _ | Term.Proj _ -> Head_unknown

(* Numeric notation applies a projected method to a literal and its
   evidence. One public alias can stand for the projection. Only the
   computed result identifies a constructor: a user instance may map
   the literal to a completely different number. *)
let numeral_projection st id =
  let projection = function
    | Term.Function
        {
          Term.builtin = None;
          Term.tree =
            Some
              (Term.Bind
                (Term.Bind
                  (Term.Bind (Term.Body (Term.Proj (Term.Var 0, _, _))))));
          _;
        } ->
        true
    | _ -> false
  in
  match (Term.global st id).Term.definition with
  | Term.Function
      { Term.builtin = None; Term.tree = Some (Term.Body (Term.Def target)); _ }
    when target <> Term.erased ->
      projection (Term.global st target).Term.definition
  | definition -> projection definition

(* A numeral conversion has three parameters, a literal and evidence.
   Only a projection-like converter can expose the literal here. *)
let projects_numeral st prefix =
  match Term.spine4 prefix with
  | Term.Applied4
      (Term.Def converter, _, _, _, Term.Lit (Term.Nat _ | Term.Wide_nat _)) ->
      converter <> Term.erased
      && st.Term.operand_capture = None
      && (not (Eval.rewriting_active st))
      && numeral_projection st converter
  | _ -> false

(* A projected method such as dependent pair notation can hide a
   datatype. Follow at most one public alias and a short telescope. *)
let projects_method st body =
  let rec head = function
    | Term.App (fn, _) ->
        Term.tick st;
        head fn
    | term -> term
  in
  let rec projects depth aliases = function
    | Term.Bind rest when depth > 0 ->
        Term.tick st;
        projects (depth - 1) aliases rest
    | Term.Body (Term.Proj (Term.Var _, _, _)) -> true
    | Term.Body term when aliases > 0 -> (
        match head term with
        | Term.Def id -> method_head depth (aliases - 1) id
        | _ -> false)
    | _ -> false
  and method_head depth aliases id =
    id >= 0
    &&
    match Term.global st id with
    | {
     Term.sealed = false;
     definition = Term.Function { tree = Some tree; builtin = None; _ };
     _;
    } ->
        projects depth aliases tree
    | _ -> false
  in
  st.Term.operand_capture = None
  && (not (Eval.rewriting_active st))
  &&
  match head body with
  | Term.Def id -> method_head 16 1 id
  | Term.Proj _ -> true
  | _ -> false

let clause_head st slots body =
  match (body_head st slots body [], body) with
  | Head_unknown, Term.App (prefix, _)
    when projects_numeral st prefix || projects_method st body -> (
      let env =
        List.mapi
          (fun index _ ->
            Term.tick st;
            { Term.operand_raw = Term.VRigid (index, []) })
          slots
      in
      match Eval.force st (Eval.eval st env body) with
      | Term.VLit lit when projects_numeral st prefix -> literal_head st lit
      | Term.VCon (constructor, _) when projects_numeral st prefix ->
          Head_constant constructor
      | Term.VDef (id, _) when id >= 0 && not (Term.global st id).Term.sealed
        -> (
          match (Term.global st id).Term.definition with
          | Term.Datatype _ -> Head_constant id
          | _ -> Head_unknown)
      | _ -> Head_unknown)
  | head, _ -> head
