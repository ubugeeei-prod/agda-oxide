(* Strict application, the lemma that relates it to ordinary application,
   and the erasure of equality proofs. *)

let var, apply, set, level = Signature_terms.(var, apply, set, level)
let explicit, implicit, arrow = Signature_terms.(explicit, implicit, arrow)

(* [{a b : Level} {A : Set a} {B : A → Set b} (x : A) (f : (y : A) → B y) →
   result] *)
let strict_application result =
  implicit "a" level @@ implicit "b" level
  @@ implicit "A" (set (var 1))
  @@ implicit "B" (arrow (var 0) (set (var 2)))
  @@ explicit "x" (var 1)
  @@ explicit "f" (explicit "y" (var 2) (apply (var 2) [ var 0 ]))
  @@ result

(* [B x], below the binders of [strict_application]. *)
let applied_family = apply (var 2) [ var 1 ]

let force request =
  Intrinsic_request.install request
    (strict_application applied_family)
    (Term.Strict Term.Force)

let force_in_scope (request : Intrinsic_request.t) =
  let e = request.state in
  match Scope.find e.scope "primForce" with
  | Some
      {
        entity =
          Session.Global { id; prefix = 0; parameters = 0; reexported = false };
        _;
      }
    when (Term.global e.core id).Term.definition
         = Term.Primitive (Term.Strict Term.Force) ->
      Term.Def id
  | _ ->
      Intrinsic_request.fail request "primForceLemma needs primForce in scope"

(* [primForce x f ≡ f x] *)
let force_lemma request =
  let force = force_in_scope request in
  let equality, refl = Intrinsic_request.identity request in
  let forced = apply force [ var 5; var 4; var 3; var 2; var 1; var 0 ] in
  let applied = apply (var 0) [ var 1 ] in
  Intrinsic_request.install request
    (strict_application
       (apply (Term.Def equality) [ var 4; applied_family; forced; applied ]))
    (Term.Strict (Term.Force_lemma refl))

(* [{a : Level} {A : Set a} {x y : A} → x ≡ y → x ≡ y] *)
let erase_equality (request : Intrinsic_request.t) =
  let e = request.state in
  if Options.without_k e.options then (
    if Options.safe e.options then
      Session.fail_warning e request.token SafeFlagWithoutKFlagPrimEraseEquality
        "Cannot use primEraseEquality with safe and without-K flags.";
    Session.warn e request.token WithoutKFlagPrimEraseEquality
      "Using primEraseEquality with the without-K flag is inconsistent.");
  let equality, refl = Intrinsic_request.identity request in
  let equal depth =
    apply (Term.Def equality)
      [ var (depth + 3); var (depth + 2); var (depth + 1); var depth ]
  in
  Intrinsic_request.install request
    (implicit "a" level
    @@ implicit "A" (set (var 0))
    @@ implicit "x" (var 0)
    @@ implicit "y" (var 1)
    @@ arrow (equal 0) (equal 1))
    (Term.Erase_equality refl)

let define (request : Intrinsic_request.t) =
  match request.name with
  | "primForce" -> Some (force request)
  | "primForceLemma" -> Some (force_lemma request)
  | "primEraseEquality" -> Some (erase_equality request)
  | _ -> None
