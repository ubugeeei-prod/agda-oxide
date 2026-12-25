module Metavariables = Unify_metavariables
module RigidPairs = Unify_rigid_pairs

let invertible_record = Unify_unused_fields.invertible_record
let force st operand = Eval.force st (Eval.force_operand st operand)

(* Whether two arguments are the same variable. *)
let same_argument st a b =
  Term.tick st;
  match (a, b) with
  | Term.EApp a, Term.EApp b -> (
      match (force st a, force st b) with
      | Term.VRigid (x, []), Term.VRigid (y, []) -> x = y
      | _ -> false)
  | _ -> false

(* Combine [fst (?f Γ) = x] and [snd (?f Γ) = y] only for identical
   variable spines. Record eta recovers the receiver if x and y project
   its two fields. Ordinary assignment checks scope in either case. *)
let complete_pair st projection level meta args first x =
  match RigidPairs.eta_pair projection st first with
  | None -> false
  | Some info ->
      let sibling left right =
        match (Eval.force st left, Eval.force st right) with
        | Term.VFlex (other, Term.EProj (1, second) :: rest), y
          when other = meta
               && second = info.Term.projections.(1)
               && List.equal (same_argument st) args rest -> (
            match (x, y) with
            | _ when RigidPairs.paired_fields st level first second x y ->
                Metavariables.assign st level meta args
                  (Term.VCon
                     ( info.constructors.(0),
                       [ { Term.operand_raw = y }; { Term.operand_raw = x } ] ))
            | ( Term.VRigid (a, [ Term.EProj (0, p) ]),
                Term.VRigid (b, [ Term.EProj (1, q) ]) )
              when a = b && p = first && q = second ->
                Metavariables.assign st level meta args (Term.VRigid (a, []))
            | _ -> false)
        | _ -> false
      in
      List.exists
        (fun (p : Term.postponed) ->
          Term.tick st;
          p.Term.level = level
          && (not (Metavariables.waits_on_guard st p))
          && (sibling p.left p.right || sibling p.right p.left))
        st.postponed

(* Whether the equation [left = right] applies [meta] to [args] and two fresh
   variables, and agrees with its solution [body] there. *)
let confirms st same level meta body args left right =
  match Eval.force st left with
  | Term.VFlex
      (id, (Term.EApp _ :: Term.EApp y :: Term.EApp x :: prefix as spine))
    when id = meta && List.equal (same_argument st) args prefix -> (
      match (force st x, force st y) with
      | Term.VRigid (a, []), Term.VRigid (b, []) when a = level - 1 && b = level
        ->
          let env =
            List.map
              (function Term.EApp op -> op | Term.EProj _ -> raise Exit)
              spine
          in
          same st (level + 1) (Eval.eval st env body) right
      | _ -> false)
  | _ -> false

let rec has_companion st same level meta body args = function
  | [] -> false
  | (eq : Term.postponed) :: rest ->
      Term.tick st;
      eq.level = level + 1
      && (not (Metavariables.waits_on_guard st eq))
      && (confirms st same level meta body args eq.left eq.right
         || confirms st same level meta body args eq.right eq.left)
      || has_companion st same level meta body args rest

(* A pair eliminator can leave [?B Γ (fst (f Γ)) (snd (f Γ)) z = T]
   while [f] is being defined. Both projections contain a variable of
   Γ absent from T. Without this pruning witness the motive is ambiguous.
   Before committing, check it against the other equation from the
   eliminator's body, where the two fields are independent variables. *)
let projected_call st projection same level meta spine value =
  match spine with
  | Term.EApp z :: Term.EApp y :: Term.EApp x :: args -> (
      match (force st z, force st x, force st y) with
      | ( Term.VRigid (fresh, []),
          Term.VBlocked (f, Term.EProj (0, p) :: xs, i),
          Term.VBlocked (g, Term.EProj (1, q) :: ys, j) )
        when fresh = level - 1
             && f >= 0 && f = g && i = j
             && i = Term.undefined f
             && st.operand_capture = None
             && (not (Metavariables.contains st meta st.preserved_meta_scopes))
             && Metavariables.clause_neutral st f
             && (not (Eval.rewriting_active st))
             && List.equal (same_argument st) args xs
             && List.equal (same_argument st) args ys -> (
          match
            ( RigidPairs.eta_pair projection st p,
              Metavariables.argument_heads st [] 0 true args )
          with
          | Some info, Metavariables.Variables (_, variables, true)
            when info.Term.projections.(1) = q
                 && not (Metavariables.contains st fresh variables) -> (
              match Rename.invert st args with
              | None -> false
              | Some (arity, map) ->
                  let width = arity + 3 in
                  let map = stack_ ((fresh, width - 1) :: map) in
                  let body = Rename.rename st meta width level map value in
                  let used = Rename.free_variables width body in
                  Metavariables.contains st (width - 1) used
                  && List.compare_length_with used arity <= 0
                  && has_companion st same level meta body args st.postponed
                  && Metavariables.install st meta width body)
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Look through one retained call per projection. Invert the original
   spine so every argument must still be distinct and in scope. *)
let observed arg =
  match arg.Term.operand_raw with Term.VCall (_, _, v) -> v | v -> v

let bare a = function Term.VRigid (x, []) -> x = a | _ -> false

(* The wrapper can also carry the source alongside a second field. *)
let wrapped a = function
  | Term.VCon (_, [ x; y ]) -> bare a x.operand_raw || bare a y.operand_raw
  | v -> bare a v

let allows_trailing = function
  | Term.VDef _ | Term.VRigid (_, Term.EApp _ :: _) | Term.VPi _ -> true
  | _ -> false

let can_rebuild st a = function
  | Term.VRigid (source, []) -> source = a
  | Term.VRigid (_, Term.EApp _ :: _) | Term.VPi _ -> true
  | Term.VCon (outer, [ arg ]) ->
      wrapped a arg.operand_raw
      && (Term.constructor_info st outer).Term.fields = 1
  | Term.VBlocked (_, Term.EApp _ :: _, k) when k = Term.rigid -> true
  | Term.VBlocked (_, Term.EProj _ :: _, _) -> true
  | Term.VDef (id, _) -> id <> Term.erased
  | _ -> false

let rec reconstruct_pair st projection level meta spine value = function
  | Term.EApp { Term.operand_raw = Term.VRigid (_, []) } :: rest
    when allows_trailing value ->
      Term.tick st;
      reconstruct_pair st projection level meta spine value rest
  | Term.EApp x :: Term.EApp y :: _ -> (
      match (observed x, observed y) with
      | ( Term.VRigid (a, [ Term.EProj (i, p) ]),
          Term.VRigid (b, [ Term.EProj (j, q) ]) )
        when a = b && can_rebuild st a value ->
          let expand fst snd =
            match RigidPairs.eta_pair projection st fst with
            | Some info when info.Term.projections.(1) = snd -> (
                match Rename.invert st spine with
                | Some (arity, map) ->
                    let body =
                      Rename.rename_pair st meta arity level map ~source:a
                        ~constructor:info.constructors.(0) value
                    in
                    Metavariables.install st meta arity body
                | None -> false)
            | _ -> false
          in
          if i = 1 && j = 0 then expand q p else i = 0 && j = 1 && expand p q
      | _ -> false)
  | _ -> false

(* In [?g Γ (pair (p x) (q x)) = x] the argument stores both
   projections in one record. Expand x by eta, in declaration order,
   then let ordinary pattern inversion project the packed argument.
   Its inverse must still account for the entire spine. *)
let unpack_pair st projection level meta spine source constructor first second =
  let expand p q =
    match RigidPairs.eta_pair projection st p with
    | Some info when info.Term.projections.(1) = q ->
        let field index id = Term.VRigid (source, [ Term.EProj (index, id) ]) in
        Metavariables.assign st level meta spine
          (Term.VCon
             ( info.constructors.(0),
               [
                 { Term.operand_raw = field 1 q };
                 { Term.operand_raw = field 0 p };
               ] ))
    | _ -> false
  in
  (Term.constructor_info st constructor).Term.fields = 2
  && invertible_record st constructor
  &&
  match (Eval.force st first, Eval.force st second) with
  | ( Term.VRigid (a, [ Term.EProj (i, p) ]),
      Term.VRigid (b, [ Term.EProj (j, q) ]) )
    when a = source && b = source ->
      if i = 0 && j = 1 then expand p q else i = 1 && j = 0 && expand q p
  | _ -> false

let image_steps = 8192

(* Whether ordinary assignment would copy a large image into [meta]. The
   steps of an abandoned read stay charged. *)
let large_image st meta level spine value =
  let saved = st.Term.fuel and depth = st.depth in
  let limit = min saved image_steps in
  st.fuel <- limit;
  let settle large =
    st.fuel <- saved - (limit - st.fuel);
    st.depth <- depth;
    large
  in
  match Rename.limited_image st meta level spine value with
  | _ -> settle false
  | exception Rename.Wait_for_head -> settle true
  | exception Term.Resource_exhausted Term.Steps when saved > limit ->
      st.fuel <- 0;
      settle true
  | exception (Exit | Term.Mismatch) -> settle false
  | exception error ->
      ignore (settle false);
      raise error

(* Give the unknown fields of a record the projections of a finished call,
   by its name. Reading its image back instead can repeat a whole proof in
   every field. A small image is copied as usual, since a later comparison
   can then read its fields without evaluating the call again. *)
let assign_fields st (can_solve @ local) level constructor fields id arguments
    image =
  let unknown field =
    match Eval.expose_solution st (Eval.force_operand st field) with
    | Term.VFlex (meta, spine)
      when Term.meta_birth st meta >= st.Term.scope.completed_metas
           && not
                (st.metas.(meta).kept || Term.meta_frozen st meta
               || Term.meta_solved st meta) ->
        Some (meta, spine)
    | _ -> None
  in
  let data = (Term.constructor_info st constructor).datatype in
  let info = Term.datatype_info st data in
  let count = List.length fields in
  let rec unknowns acc = function
    | [] -> acc
    | field :: rest -> (
        Term.tick st;
        match unknown field with
        | Some (meta, _) when List.mem_assoc meta acc -> []
        | Some hole -> unknowns (hole :: acc) rest
        | None -> [])
  in
  let rec named = function
    | [] -> Some []
    | (meta, spine) :: rest -> (
        match Rename.retained_call st meta level spine id arguments with
        | Some { Rename.arity; Rename.body } ->
            Option.map (fun rest -> (meta, arity, body) :: rest) (named rest)
        | None -> None)
  in
  let large holes =
    match Eval.force st image with
    | Term.VCon (other, values)
      when other = constructor && List.compare_lengths values holes = 0 ->
        List.exists2
          (fun (meta, spine) value ->
            large_image st meta level spine (Eval.force_operand st value))
          holes (List.rev values)
    | _ -> true
  in
  info.defined && Term.eta_record st data
  && count = Array.length info.projections
  && count > 1
  && (not (List.exists (Term.irrelevant_field info) (List.init count Fun.id)))
  &&
  match unknowns [] fields with
  | [] -> false
  | holes -> (
      (* Asking a read-only comparison makes it start again. *)
      can_solve ()
      &&
      match named holes with
      | Some solutions when large holes ->
          List.iteri
            (fun index (meta, arity, body) ->
              ignore
                (Metavariables.install st meta arity
                   (Term.Proj (body, index, info.projections.(index)))))
            solutions;
          true
      | _ -> false)

let name_fields st (can_solve @ local) level left right =
  match (left, right) with
  | Term.VCon (constructor, fields), Term.VCall (id, arguments, image)
  | Term.VCall (id, arguments, image), Term.VCon (constructor, fields) ->
      st.Term.call_inference = Term.Lossy
      && st.faces.path < 0 && st.retain_calls && st.operand_capture = None
      && id >= 0
      && id < st.scope.completed_globals
      && (not (st.scope.reading_line || st.scope.reading_endpoint))
      && (not (Eval.rewriting_active st || (Term.global st id).sealed))
      && assign_fields st can_solve level constructor fields id arguments image
  | _ -> false
