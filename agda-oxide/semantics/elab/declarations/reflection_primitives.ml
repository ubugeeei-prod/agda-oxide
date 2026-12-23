(* The primitives on reflected names and metavariables. Those without a
   kernel operation keep their type and stay neutral. *)

let install, builtin = Intrinsic_request.(install, builtin)
let arrow = Signature_terms.arrow

let compare_names request operation =
  let name = builtin request "QNAME" in
  install request
    (arrow name @@ arrow name (Intrinsic_request.boolean request))
    (Term.Name_operation operation)

let show_name request =
  install request
    (arrow (builtin request "QNAME") (builtin request "STRING"))
    (Term.Name_operation Term.Show_name)

let name_fixity request =
  let signature = arrow (builtin request "QNAME") (builtin request "FIXITY") in
  let constructor = Intrinsic_request.builtin_id request in
  install request signature
    (Term.Name_operation
       (Term.Name_fixity
          {
            make = constructor "FIXITYFIXITY";
            left_assoc = constructor "ASSOCLEFT";
            right_assoc = constructor "ASSOCRIGHT";
            non_assoc = constructor "ASSOCNON";
            related = constructor "PRECRELATED";
            unrelated = constructor "PRECUNRELATED";
          }))

let name_words request =
  let word = builtin request "WORD64" in
  install request
    (arrow (builtin request "QNAME")
       (Intrinsic_shapes.pair_type request word word))
    Term.Name_to_words

let compare_metas request =
  let meta = builtin request "AGDAMETA" in
  install request
    (arrow meta @@ arrow meta (builtin request "BOOL"))
    Term.Unevaluated

let convert_meta request ~target =
  install request
    (arrow (builtin request "AGDAMETA") (builtin request target))
    Term.Unevaluated

let define (request : Intrinsic_request.t) =
  match request.name with
  | "primQNameEquality" -> Some (compare_names request Term.Name_equal)
  | "primQNameLess" -> Some (compare_names request Term.Name_less)
  | "primShowQName" -> Some (show_name request)
  | "primQNameFixity" -> Some (name_fixity request)
  | "primQNameToWord64s" -> Some (name_words request)
  | "primMetaEquality" | "primMetaLess" -> Some (compare_metas request)
  | "primShowMeta" -> Some (convert_meta request ~target:"STRING")
  | "primMetaToNat" -> Some (convert_meta request ~target:"NATURAL")
  | _ -> None
