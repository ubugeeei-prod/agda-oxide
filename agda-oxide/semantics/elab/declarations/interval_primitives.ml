(* The operations of Agda.Primitive.Cubical on the interval, on partial
   elements, and along paths. *)

let install, builtin, builtin_id =
  Intrinsic_request.(install, builtin, builtin_id)

let arrow = Signature_terms.arrow

let lattice request operation =
  let interval = builtin request "INTERVAL" in
  install request (arrow interval @@ arrow interval interval) operation

let negation request =
  let interval = builtin request "INTERVAL" in
  install request (arrow interval interval)
    (Term.Interval_negation (Intrinsic_shapes.endpoints request))

(* Only the embedded Agda.Builtin.Cubical.Sub declares it. *)
let sub_out (request : Intrinsic_request.t) =
  Cubical_signatures.require_embedded request.state request.token request.name
    "Agda.Builtin.Cubical.Sub";
  Term.Primitive (Term.Sub_out (builtin_id request "SUBIN"))

(* Only the embedded Agda.Primitive.Cubical declares the partial union and
   the Kan operations, with upstream's types. *)
let kan (request : Intrinsic_request.t) =
  ignore (builtin_id request "ISONE");
  if not (String.equal request.state.qualifier "Agda.Primitive.Cubical") then
    Intrinsic_request.fail request
      (request.name ^ " is declared only by Agda.Primitive.Cubical");
  let endpoints = Intrinsic_shapes.endpoints request in
  let operation operation =
    Term.Kan
      ( operation,
        {
          interval = builtin_id request "INTERVAL";
          endpoints;
          negation = builtin_id request "primINeg";
        } )
  in
  Term.Primitive
    (match request.name with
    | "primPOr" -> Term.Partial_union endpoints
    | "primTransp" -> operation Term.Transport
    | "primHComp" -> operation Term.Homogeneous_composition
    | _ ->
        (* [primComp] reduces to [primHComp] and [primTransp], which
           Agda.Primitive.Cubical declares after it. Its applications stay
           stuck until [complete_composition] names them. *)
        Term.Unevaluated)

(* Once Agda.Primitive.Cubical has declared [primTransp] and then
   [primHComp] as [composition], [primComp] reduces to them. *)
let complete_composition (e : Session.state) names ~composition =
  match (Session.builtin e "primComp", Session.builtin e "primTransp") with
  | Some id, Some transport ->
      (Term.global e.core id).Term.definition <-
        Term.Primitive
          (Term.Kan (Term.Composition { transport; composition }, names))
  | _ -> ()

let define (request : Intrinsic_request.t) =
  match request.name with
  | "primIMin" -> Some (lattice request Term.Interval_min)
  | "primIMax" -> Some (lattice request Term.Interval_max)
  | "primINeg" -> Some (negation request)
  | "primSubOut" -> Some (sub_out request)
  | "primPOr" | "primTransp" | "primHComp" | "primComp" -> Some (kan request)
  | _ -> None
