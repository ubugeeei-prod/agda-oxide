(* The constructors that primitives build and inspect. Each datatype was
   checked when its builtin was bound; here its constructors get their
   roles. *)

let fail, builtin, builtin_id = Intrinsic_request.(fail, builtin, builtin_id)
let zero, apply = Signature_terms.(zero, apply)

let fields (request : Intrinsic_request.t) constructor =
  (Term.constructor_info request.state.core constructor).Term.fields

(* The constructors of a container of [element], the empty one first, and
   the container's type. [Builtin_datatypes.element_container] checked the
   datatype and both constructor types at binding time. Specialize the
   optional level argument to zero. *)
let container (request : Intrinsic_request.t) role ~present_fields element =
  let data = builtin_id request role in
  let info = Term.datatype_info request.state.core data in
  let malformed () =
    fail request ("primitive needs the standard " ^ role ^ " shape")
  in
  match info.Term.constructors with
  | [| first; second |] when info.indices = 0 && not info.record ->
      let absent, present =
        if fields request first = 0 then (first, second) else (second, first)
      in
      if fields request absent <> 0 || fields request present <> present_fields
      then malformed ();
      let levels =
        match info.parameters with 1 -> [] | 2 -> [ zero ] | _ -> malformed ()
      in
      (absent, present, apply (Term.Def data) (levels @ [ element ]))
  | _ -> malformed ()

let char_list request =
  let nil, cons, chars =
    container request "LIST" ~present_fields:2 (builtin request "CHAR")
  in
  ({ Term.nil; cons }, chars)

let optional request =
  let none, some, _ =
    container request "MAYBE" ~present_fields:1 (builtin request "FLOAT")
  in
  { Term.none; some }

let integers request =
  {
    Term.pos = builtin_id request "INTEGERPOS";
    negsuc = builtin_id request "INTEGERNEGSUC";
  }

let pair (request : Intrinsic_request.t) =
  let sigma = builtin_id request "SIGMA" in
  let info = Term.datatype_info request.state.core sigma in
  match info.Term.constructors with
  | [| pair |]
    when info.record && info.parameters = 4 && info.indices = 0
         && fields request pair = 2
         && Intrinsic_request.has_type request pair
              (Signature_terms.pair_constructor_type (Term.Def sigma)) ->
      pair
  | _ -> fail request "primitive needs the standard SIGMA shape"

(* The result types that the numeric and reflection primitives use. *)

let maybe_type request element =
  apply (builtin request "MAYBE") [ zero; element ]

let pair_type request first second =
  Signature_terms.product (builtin request "SIGMA") first second

let endpoints request : Term.interval_names =
  {
    zero = builtin_id request "IZERO";
    one = builtin_id request "IONE";
    min = builtin_id request "primIMin";
    max = builtin_id request "primIMax";
  }
