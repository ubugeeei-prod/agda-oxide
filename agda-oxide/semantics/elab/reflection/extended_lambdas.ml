(* The quotation of a closed pattern lambda with one argument. The source
   rows supply their order and telescope names, the checked tree supplies the
   selected constructors and bodies. The helper's name is never exposed. *)

module Kit = Quotation_kit

let construct, list, arg = Kit.(construct, list, arg)

let refuse e (kit : Kit.kit) =
  Session.unsupported e kit.token "quotation of this pattern lambda"

let zero = Term.Lit (Term.Nat 0)

(* The binder, the domain and the matching tree of the helper [global]. *)
let helper e kit (global : Term.global) arguments =
  match (global.type_, global.definition, arguments) with
  | ( Term.Pi (binder, domain, _),
      Term.Function { tree = Some (Term.Bind tree); _ },
      [] ) ->
      (binder, domain, tree)
  | _ -> refuse e kit

(* What [tree] does with the constructor that [info] describes. *)
let selected_body e kit tree (info : Term.constructor) =
  match tree with
  | Term.Split { slot = 0; data; branches; _ } when data = info.datatype -> (
      match Iarray.get branches info.ordinal with
      | Some (count, Term.Body body) when count = info.fields -> body
      | Some (1, Term.Bound (Term.Var 0, Term.Body body)) when info.fields = 1
        ->
          Written_terms.substitute e.Session.core [ Term.Var 0 ] body
      | _ -> refuse e kit)
  | _ -> refuse e kit

let quote ~reflect e (kit : Kit.kit) id arguments rows =
  let core = e.Session.core in
  let need = Kit.need e kit.token in
  let global = Term.global core id in
  let binder, domain, tree = helper e kit global arguments in
  let closed = Kit.closed_scope e kit in
  let telescope name binder type_ =
    let sigma = Term.datatype_info core (need "SIGMA") in
    let type_ = reflect closed type_ None in
    list kit
      [
        construct sigma.constructors.(0)
          [ Term.Lit (Term.text name); arg kit binder type_ ];
      ]
  in
  let patterns binder pattern = list kit [ arg kit binder pattern ] in
  (* The telescope, the patterns and the scope below a constructor. *)
  let fields constructor written =
    match (written, (Term.global core constructor).type_) with
    | [], Term.Def _ -> (list kit [], list kit [], closed)
    | ( [ { Session.pattern = Session.P_var (name, _); _ } ],
        Term.Pi (field, type_, Term.Def _) ) ->
        ( telescope name field type_,
          patterns field (construct (need "AGDAPATVAR") [ zero ]),
          Kit.under closed (Some (Eval.eval core [] type_)) )
    | _ -> refuse e kit
  in
  let clause = function
    | [ { Session.pattern = Session.P_absurd _; _ } ] when global.absurd_lambda
      ->
        construct (need "AGDACLAUSEABSURD")
          [
            telescope "()" binder domain;
            patterns binder (construct (need "AGDAPATABSURD") [ zero ]);
          ]
    | [ { Session.pattern = Session.P_con ([ constructor ], written, _); _ } ]
      ->
        let info = Term.constructor_info core constructor in
        let datatype = Term.datatype_info core info.datatype in
        if datatype.parameters <> 0 || datatype.indices <> 0 then refuse e kit;
        let body = selected_body e kit tree info in
        let telescope, below, scope = fields constructor written in
        let pattern =
          construct (need "AGDAPATCON")
            [ Term.Lit (Term.Name (Term.Defined_name constructor)); below ]
        in
        let body =
          Eta_contraction.eta_contract e
            (Solved_terms.instantiate ~read_back:true e kit.token info.fields
               scope.Kit.env body)
        in
        construct (need "AGDACLAUSECLAUSE")
          [ telescope; patterns binder pattern; reflect scope body None ]
    | _ -> refuse e kit
  in
  construct (need "AGDATERMEXTLAM")
    [ list kit (List.map clause rows); list kit [] ]
