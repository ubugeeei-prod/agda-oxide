module Positions = Rename_positions

(* Composition still has both maps in scope when its hidden carrier has
   been pruned. Reopen only the direct application under a plain binder. *)
let composition = function
  | Term.VLam
      ( {
          visibility = Term.Explicit;
          erased = false;
          flat = false;
          irrelevant = false;
          tactic = None;
          transport_levels = Term.Unknown_levels | Term.Closed_levels _;
          _;
        },
        { body = Term.App (Term.Var f, Term.App (Term.Var g, Term.Var 0)); _ }
      ) ->
      f > 0 && g > 0
  | _ -> false

let rec projected_result st = function
  | [ Term.EProj _ ] -> true
  | (Term.EApp _ | Term.EProj _) :: args ->
      Term.tick st;
      projected_result st args
  | _ -> false

let pair_projection st field projection domain =
  Term.tick st;
  match Eval.force st domain with
  | Term.VDef (data, _)
    when data >= 0 && data < Term.global_count st && Term.eta_record st data ->
      let info = Term.datatype_info st data in
      info.defined
      && Array.length info.projections = 2
      && info.projections.(field) = projection
      && not (Term.irrelevant_field info field)
  | _ -> false

(* A bound can be the projection of a closed operation on a pair.
   Use only the public result type and the active family budget. *)
let family_projection st (inverse @ local) result =
  match (inverse, result) with
  | ( Positions.Sparse (_, Positions.Limited _),
      Term.VBlocked
        ( head,
          Term.EProj (field, projection) :: (Term.EApp _ :: _ as args),
          blocker ) )
    when st.Term.faces.path < 0 && Positions.binary field && head >= 0
         && head < Term.global_count st
         && blocker = Term.undefined head -> (
      match Term.global st head with
      | {
       sealed = true;
       definition = Term.Function { tree = None; _ };
       type_value;
       _;
      } -> (
          let rec apply left = function
            | [] -> This type_value
            | Term.EApp x :: xs when left > 0 -> (
                Term.tick st;
                match apply (left - 1) xs with
                | This (Term.VPi (b, _, body))
                  when not (b.erased || b.irrelevant) ->
                    This (Eval.instantiate st body (Eval.force_operand st x))
                | _ -> Null)
            | _ -> Null
          in
          match apply 8 args with
          | This v -> pair_projection st field projection v
          | Null -> false)
      | _ -> false)
  | _ -> false

(* A section can hide a binary relation or its successor universe
   inside the type of a dependent pair. Recheck the entire family
   under the original inverse with a single bounded traversal. *)
let pruned_family st = function
  | Term.VLevel (0, [ (Term.VRigid (_, []), 1) ]) -> true
  | Term.VLevel (0, (([ _; _ ] | [ _; _; _ ]) as atoms)) ->
      List.for_all
        (function Term.VRigid (_, []), 0 -> true | _ -> false)
        atoms
  | Term.VPi (b, _, _) ->
      b.visibility = Term.Explicit
      && (not (b.erased || b.irrelevant))
      && b.tactic = None
  | Term.VRigid (_, [ Term.EApp _; Term.EApp _ ]) -> true
  (* For a sealed pair operation inspect only its public type. *)
  | Term.VBlocked
      (head, [ Term.EProj (field, projection); Term.EApp _ ], blocker)
    when Positions.binary field && head >= 0
         && head < Term.global_count st
         && blocker = Term.undefined head -> (
      match Term.global st head with
      | {
       sealed = true;
       definition = Term.Function { tree = None; _ };
       type_ = Term.Pi (binder, Term.Def input, Term.Def output);
       type_value = Term.VPi (_, domain, _);
       _;
      }
        when input = output
             && binder.visibility = Term.Explicit
             && (not (binder.erased || binder.irrelevant))
             && binder.tactic = None ->
          pair_projection st field projection domain
      | _ -> false)
  (* The image of a subtype predicate can be a fully applied
     postulate [{l : Level} → I → Set l → Set l]. The enclosing
     section's parameters need not occur in the image. *)
  | Term.VDef (id, [ Term.EApp _; Term.EApp _; Term.EApp _ ])
    when id >= 0 && id < Term.global_count st -> (
      let plain visibility (b : Term.binder) =
        b.visibility = visibility
        && (not (b.erased || b.irrelevant))
        && b.tactic = None
      in
      match Term.global st id with
      | {
       definition = Term.Axiom;
       sealed = false;
       type_ =
         Term.Pi
           ( level,
             Term.Def level_type,
             Term.Pi
               ( index,
                 Term.Def _,
                 Term.Pi
                   ( carrier,
                     Term.Sort (Term.Universe (Term.Var 1)),
                     Term.Sort (Term.Universe (Term.Var 2)) ) ) );
       _;
      } ->
          level_type = Term.level_type
          && plain Term.Implicit level && plain Term.Explicit index
          && plain Term.Explicit carrier
      | _ -> false)
  | Term.VDef (id, [ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ])
    when id >= 0 && id < Term.global_count st -> (
      match (Term.global st id).definition with
      | Term.Datatype d ->
          d.defined && d.indices = 0 && d.parameters = 4 && d.record && d.eta
          && Array.length d.projections = 2
      | _ -> false)
  | _ -> false
