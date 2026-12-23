(* Generalizing over an earlier level variable creates metas, but the type's
   own telescope can still determine its sort. Recognize the types whose sort
   is fixed; any other type remains undecided. *)

(* The checked telescope of a type. Below [depth] of its binders, a variable's
   index leads back to the binder that declares it. A result such as B in
   [f : A → B] can be several binders away from its declaration, and the
   written arrow need not mention the level of B. *)
type telescope = { e : Session.state; type_ : Term.term }

let binder_domain { e; type_ } slot =
  let rec find slot = function
    | Term.Pi (_, domain, _) when slot = 0 -> Some domain
    | Term.Pi (_, _, body) when slot > 0 ->
        Term.tick e.core;
        find (slot - 1) body
    | _ -> None
  in
  find slot type_

let declared_as telescope ~depth index id =
  match binder_domain telescope (depth - index - 1) with
  | Some (Term.Def domain) -> domain = id
  | _ -> false

let is_level telescope ~depth index =
  declared_as telescope ~depth index Term.level_type

let is_carrier telescope ~depth index =
  match binder_domain telescope (depth - index - 1) with
  | Some (Term.Sort (Term.Universe (Term.Var _))) -> true
  | _ -> false

let has_open_level core depth level =
  Eval.readback_has_meta core depth (fun _ -> true) level

(* A predicate alias can hide the arrow [A → Set u]. Only reduce
   applications to known binders, and require the same carrier and
   result level after reduction. *)

(* A family of predicates may return a record of propositions
   at the written level. Its checked signature fixes the sort. *)
let is_record_at_level (e : Session.state) ~depth ~level_slot record spine =
  let core = e.core in
  let is_written_level operand =
    match Eval.force core (Eval.force_operand core operand) with
    | Term.VRigid (slot, []) -> slot = level_slot
    | _ -> false
  in
  let has_two_parameters () =
    match Session.datatype_of e record with
    | Some { record = true; defined = true; parameters = 2; indices = 0; _ } ->
        true
    | _ -> false
  in
  let has_closed_sort () =
    match
      Session.spine_type e (Term.global core record).type_value
        (Eval.eval core [] (Term.Def record))
        (List.rev spine)
    with
    | Some (Term.VSort (Term.VUniverse level)) ->
        not (has_open_level core (depth + 1) level)
    | _ -> false
  in
  match spine with
  | [ Term.EApp _; Term.EApp level ] ->
      record >= 0 && has_two_parameters () && is_written_level level
      && has_closed_sort ()
  | _ -> false

let is_predicate telescope ~depth id arguments =
  let e = telescope.e in
  let core = e.core in
  let in_telescope index = index >= 0 && index < depth in
  let slot index = depth - index - 1 in
  let is_variable index value =
    match Eval.force core value with
    | Term.VRigid (found, []) -> found = slot index
    | _ -> false
  in
  let returns_sort ~level body =
    match Eval.force core body with
    | Term.VSort (Term.VUniverse found) ->
        Eval.quote core (depth + 1) found = Term.Var (level + 1)
    | Term.VDef (record, spine) ->
        is_record_at_level e ~depth ~level_slot:(slot level) record spine
    | _ -> false
  in
  match arguments with
  | [ Term.Var parameter; Term.Var carrier; Term.Var level ]
    when in_telescope parameter && in_telescope carrier && in_telescope level
         && is_level telescope ~depth parameter
         && is_carrier telescope ~depth carrier
         && is_level telescope ~depth level -> (
      let alias =
        List.fold_left
          (fun value index ->
            Eval.apply core value (Term.VRigid (slot index, [])))
          (Eval.eval core [] (Term.Def id))
          [ parameter; carrier; level ]
      in
      match Eval.force core alias with
      | Term.VPi (_, domain, closure) when is_variable carrier domain ->
          returns_sort ~level
            (Eval.instantiate core closure (Term.VRigid (depth, [])))
      | _ -> false)
  | _ -> false

(* Follow a datatype's type to its sort, and trace a variable level back to
   the binder of the argument that supplies it. *)
let is_applied_family telescope ~depth type_ arguments =
  let rec follow supplied type_ arguments =
    Term.tick telescope.e.core;
    match (type_, arguments) with
    | Term.Pi (_, _, body), Term.Var index :: rest
      when index >= 0 && index < depth ->
        follow (index :: supplied) body rest
    | Term.Sort (Term.Universe (Term.Def level)), [] -> level = Term.level_zero
    | Term.Sort (Term.Universe (Term.Var level)), [] when level >= 0 ->
        Option.fold ~none:false
          ~some:(is_level telescope ~depth)
          (List.nth_opt supplied level)
    | _ -> false
  in
  follow [] type_ arguments

(* Closed nullary types and saturated indexed families have declared sorts. *)
let is_fixed_application telescope ~depth application =
  let core = telescope.e.core in
  match Term.spine_view [] application with
  | Term.Def id, arguments when id >= 0 && id < core.global_count -> (
      let family = Term.global core id in
      match family.definition with
      | Term.Datatype { defined = true; parameters; indices; _ }
        when (indices > 0 || arguments = [])
             && List.compare_length_with arguments (parameters + indices) = 0 ->
          is_applied_family telescope ~depth family.type_ arguments
      | Term.Function _ -> is_predicate telescope ~depth id arguments
      | _ -> false)
  | _ -> false

(* The application of a completed datatype to two variables. *)
let is_binary_datatype telescope ~depth id ~first ~second =
  let family = Term.global telescope.e.core id in
  match (family.definition, family.type_) with
  (* A type [{u : Level} → Set u → Set u]
     fixes the sort of [D A] at the level of the carrier A. *)
  | ( Term.Datatype { defined = true; parameters = 2; indices = 0; _ },
      Term.Pi
        ( _,
          Term.Def level,
          Term.Pi
            ( _,
              Term.Sort (Term.Universe (Term.Var 0)),
              Term.Sort (Term.Universe (Term.Var 1)) ) ) ) ->
      level = Term.level_type && is_carrier telescope ~depth second
  (* For [R u v] the record signature determines the result sort.
     The second parameter may have a closed named type such as
     Nat. Require that exact domain in the generalized telescope. *)
  | ( Term.Datatype
        { defined = true; record = true; parameters = 2; indices = 0; _ },
      Term.Pi
        ( _,
          Term.Def level,
          Term.Pi (_, Term.Def domain, Term.Sort (Term.Universe _)) ) ) ->
      level = Term.level_type
      && is_level telescope ~depth first
      && declared_as telescope ~depth second domain
  | _ -> false

(* Whether the type below [depth] binders has the sort that they declare. *)
let rec is_explicit telescope depth type_ =
  let e = telescope.e in
  match type_ with
  | Term.Def id ->
      id = Term.level_type
      || (depth > 0 && is_fixed_application telescope ~depth type_)
  | Term.Sort (Term.Universe (Term.Var _)) -> true
  | Term.Sort (Term.Universe (Term.Def id)) -> id = Term.level_zero
  | Term.Var index -> is_carrier telescope ~depth index
  | Term.App (Term.App (Term.Def id, Term.Var first), Term.Var second)
    when id >= 0 && id < e.core.global_count && first > second && first < depth
    ->
      is_binary_datatype telescope ~depth id ~first ~second
  (* In [∀ a → R a a] both arguments of R determine the same
     carrier. Check the generalized relation and the inferred domain
     together, accounting for the binder added by each Pi. *)
  | Term.Pi
      ( _,
        Term.Pi
          ( _,
            Term.Var left,
            Term.Pi (_, Term.Var right, Term.Sort (Term.Universe (Term.Var _)))
          ),
        Term.Pi
          ( _,
            Term.Var domain,
            Term.App (Term.App (Term.Var 1, Term.Var 0), Term.Var 0) ) ) ->
      right = left + 1 && domain = right && is_carrier telescope ~depth left
  (* A homogeneous path has a rigid level, carrier and endpoints. *)
  | Term.App
      ( Term.App
          (Term.App (Term.App (Term.Def id, Term.Var _), Term.Var _), Term.Var _),
        Term.Var _ ) ->
      Session.builtin e "PATH" = Some id
  (* A closed named domain such as the interval has a checked
     sort even when the codomain generalizes a level. *)
  | Term.Pi
      ( _,
        (Term.Def _ | Term.Sort (Term.Universe (Term.Var _)) | Term.Var _),
        body )
  (* In [(x : A) → B x → Set ℓ] the generalized telescope also
     binds [B : A → Set ℓ′]. Its application to x has a fixed sort. *)
  | Term.Pi
      (_, Term.Pi (_, Term.Var _, Term.Sort (Term.Universe (Term.Var _))), body)
  | Term.Pi (_, Term.App (Term.Var _, Term.Var 0), body) ->
      is_explicit telescope (depth + 1) body
  | Term.App _ -> is_fixed_application telescope ~depth type_
  | _ -> false

(* The written forms whose telescope [is_explicit] examines. *)

let is_plain_binder ?(inferred = false) (binder : Parse.binding) =
  binder.visibility = Parse.Explicit
  && (not binder.irrelevant) && binder.erasure = None && binder.pattern = None
  && binder.tactic = None && binder.local = None
  &&
  match (binder.names, binder.type_) with
  | [ _ ], Some { form = Parse.Ident; _ } -> true
  | [ _ ], None -> inferred
  | _ -> false

let rec is_written_plainly (type_ : Parse.expr) =
  match type_.form with
  (* An underscore in a universe application stands for a level.
     A bare underscore could still require generalizing a sort. *)
  | Ident
  | Raw_app [ { form = Ident; _ }; { form = Ident | Underscore; _ } ]
  | Raw_app [ { form = Ident; _ }; { form = Ident; _ }; { form = Ident; _ } ] ->
      true
  | Arrow
      ( {
          form = Ident | Raw_app [ { form = Ident; _ }; { form = Ident; _ } ];
          _;
        },
        body ) ->
      is_written_plainly body
  | Pi ([ binder ], ({ form = Raw_app [ _; _; _ ]; _ } as body)) ->
      is_plain_binder ~inferred:true binder && is_written_plainly body
  | Pi
      ( [ binder ],
        {
          form =
            Arrow
              ( {
                  form = Raw_app [ { form = Ident; _ }; { form = Ident; _ } ];
                  _;
                },
                body );
          _;
        } ) ->
      is_plain_binder binder && is_written_plainly body
  | _ -> false

(* An opened projection, or a family that a telescope of projections takes.
   Read it back and check the sort of the full type. *)

let has_known_sort (e : Session.state) (ctx : Session.ctx) ~large value =
  match Session.type_of e ctx value with
  | Some (Term.VSort (Term.VUniverse level)) ->
      not (has_open_level e.core ctx.level level)
  | Some (Term.VSort (Term.VOmega _)) -> large
  | _ -> false

let is_record_application (e : Session.state) (ctx : Session.ctx) value depth
    application =
  let head, arguments = Term.spine_view [] application in
  let is_bound = function
    | Term.Var index -> index >= 0 && index < depth
    | _ -> false
  in
  Term.charge e.core (List.length arguments);
  List.for_all is_bound arguments
  &&
  match head with
  | Term.Def id when id >= 0 -> (
      match Session.datatype_of e id with
      | Some { record = true; defined = true; indices = 0; parameters; _ } ->
          List.compare_length_with arguments parameters = 0
          && has_known_sort e ctx ~large:true value
      | _ -> false)
  | Term.Proj (Term.Var _, _, _) -> has_known_sort e ctx ~large:false value
  | _ -> false

let rec is_projected_telescope (e : Session.state) ctx value depth type_ =
  Term.tick e.core;
  match type_ with
  | Term.Pi
      ( _,
        Term.Def id,
        Term.Pi
          ( _,
            Term.Proj (Term.Var _, _, _),
            Term.Sort (Term.Universe (Term.Var 1)) ) )
    when id = Term.level_type ->
      has_known_sort e ctx ~large:true value
  | Term.Pi
      ( _,
        ( Term.Proj _ | Term.App _
        | Term.Pi
            ( _,
              Term.Sort (Term.Universe (Term.Var _)),
              Term.Sort (Term.Universe (Term.Var _)) ) ),
        body ) ->
      is_projected_telescope e ctx value (depth + 1) body
  | Term.Pi (_, Term.Def id, body) when id = Term.level_type ->
      is_projected_telescope e ctx value (depth + 1) body
  | Term.App _ -> is_record_application e ctx value depth type_
  | _ -> false

let is_projected_family (e : Session.state) (ctx : Session.ctx)
    (source : Parse.expr) type_ =
  match source.form with
  | Raw_app [ { form = Ident; _ }; { form = Ident; _ } ]
  | Raw_app [ { form = Ident; _ }; { form = Ident; _ }; { form = Ident; _ } ]
    -> (
      let value = Session.eval e ctx type_ in
      match Eval.force e.core value with
      | Term.VRigid (_, [ Term.EProj _ ]) ->
          has_known_sort e ctx ~large:false value
      | _ ->
          is_projected_telescope e ctx value ctx.level
            (Session.quote e ctx value))
  | _ -> false

(* Whether the written type, checked as [type_], fixes its own sort. *)
let is_fixed e ctx source type_ =
  (is_written_plainly source && is_explicit { e; type_ } 0 type_)
  || is_projected_family e ctx source type_
