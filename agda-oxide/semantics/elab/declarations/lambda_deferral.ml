(* What a pattern-matching lambda leaves to the declaration around it. The
   type of a branch, or a metavariable in it, can depend on an operand or a
   result that is only known there. *)

(* In [apply (step x) (case y of λ where …)], the application result
   can select [step]. Its input type is the result type of the branches.
   Let the enclosing declaration check those choices once the case
   function is available for conversion. *)
let feeds_constructor (e : Session.state) (ctx : Session.ctx) expected =
  let consumes meta (choice : Session.constructor_obligation) =
    Term.tick e.core;
    match choice.constructor_candidates with
    | _ :: _ :: _ -> (
        match Eval.force e.core choice.constructor_type with
        | Term.VPi (_, input, _) -> (
            match Eval.force e.core input with
            | Term.VFlex (other, _) -> meta = other
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  e.constructor_obligations <> []
  &&
  match Eval.force e.core expected with
  | Term.VPi (_, _, body) -> (
      let result = Eval.instantiate e.core body (Term.VRigid (ctx.level, [])) in
      match Eval.force e.core result with
      | Term.VFlex (meta, _) ->
          List.exists (consumes meta) e.constructor_obligations
      | _ -> false)
  | _ -> false

(* A branch placeholder can get its type from a later dependent
   field. Check coverage now and leave its obligation to the enclosing
   definition, whose metavariable range includes this helper. *)
let rec awaits_result (e : Session.state) ~signature level type_ =
  Term.tick e.core;
  match Eval.force e.core type_ with
  | Term.VPi (_, _, body) ->
      awaits_result e ~signature (level + 1)
        (Eval.instantiate e.core body (Term.VRigid (level, [])))
  | Term.VFlex _ -> not signature
  (* Comparing a type family with the other endpoint of an
     equality can determine levels in its branches. The helper
     has to be available before conversion can open them. *)
  | Term.VSort (Term.VUniverse _) -> true
  (* A record law can be replayed before the operation it mentions.
     The enclosing definition retries the equations after installing
     the operation and still checks every remaining hole. *)
  | result -> (not signature) && Metas.solution_has_meta e level result

let has_placeholder_body (node : Session.node) =
  match node.body with
  | Some { Parse.form = Parse.Underscore; _ } -> true
  | _ -> false

(* Whether the enclosing declaration settles the metavariables in the
   branches. *)
let metas (e : Session.state) (ctx : Session.ctx) expected nodes =
  (* With a known domain the family is checked in the signature
     itself. Its levels are still in the signature's pending range. *)
  let within_signature () =
    match e.generalizing with
    | Some { created = []; _ } when Option.is_none e.quoted_patterns ->
        awaits_result e ~signature:true ctx.level expected
    | _ -> false
  in
  (* A later operand or the expected result can still select
     a branch's instance. Its obligations remain due in the
     enclosing declaration. *)
  let within_body () =
    (Term.postponed e.core <> [] && feeds_constructor e ctx expected)
    || Option.is_none e.generalizing
       && awaits_result e ~signature:false ctx.level expected
    || List.exists has_placeholder_body nodes
  in
  within_signature () || (e.nesting > 0 && within_body ())

(* A size bound on a copattern can still depend on the enclosing
   application's result. Its declaration owns the helper's metas. *)
let size (e : Session.state) expected =
  let is_open = function
    | Term.EApp operand -> (
        Term.tick e.core;
        match Eval.force e.core (Eval.force_operand e.core operand) with
        | Term.VFlex (meta, _) -> Sizes.constrained e meta
        | _ -> false)
    | Term.EProj _ -> false
  in
  !(e.size_constraints) <> []
  &&
  match Eval.force e.core expected with
  | Term.VDef (_, spine) -> List.exists is_open spine
  | _ -> false
