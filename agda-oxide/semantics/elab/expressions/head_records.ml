(* A record can witness a path between maps. If the first field
   proves pointwise agreement, checking it first can identify the
   maps from just one observation. Let the path fix both endpoints. *)
let rec path_witness (e : Session.state) expected (atom : Parse.expr) =
  match atom.form with
  | Parse.Paren inner ->
      Term.tick e.core;
      path_witness e expected inner
  | Parse.Record_expr
      (( _,
         {
           form =
             Parse.Lambda
               ( [ { visibility = Explicit; type_ = None; pattern = None; _ } ],
                 _ );
           _;
         } )
      :: _) ->
      Options.cubical e.options <> `None
      && Option.is_some (Session.path_type e expected)
  | _ -> false

(* In [pack _ _ f (λ p → h p)] the target can fix both carriers
   and expose hidden binders after [p]. The function may itself
   be a field of a record literal. *)
let record_law (e : Session.state) expected (atom : Parse.expr) =
  let module Operands = Head_operands in
  (match atom.form with
  | Parse.Record_expr _ -> true
  | _ -> Operands.written_function atom)
  &&
  match Eval.force e.core expected with
  | Term.VDef (data, _) -> (
      match Session.datatype_of e data with
      | Some { Term.record = true; defined = true; _ } -> true
      | _ -> false)
  | _ -> false

(* The proof in [f _ _ (λ i → ...)] can run a macro which inspects
   its goal. Let the target fix the two holes before checking its body.
   Only look through a bounded number of written applications. *)
let indexed_macro (e : Session.state) ctx (arguments : Operators.argument list)
    =
  let hole (arg : Operators.argument) =
    match arg.arg_tree with
    | Mixfix.Leaf { form = Parse.Underscore; _ } ->
        arg.arg_visibility = Term.Explicit && arg.arg_checker = None
    | _ -> false
  in
  match arguments with
  | [
   a;
   b;
   {
     arg_tree = Mixfix.Leaf { form = Parse.Lambda (_, body); _ };
     arg_visibility = Term.Explicit;
     arg_checker = None;
     arg_binders = [];
     _;
   };
  ]
    when hole a && hole b
         && Options.cubical e.options <> `None
         && Session.Ids.length e.session.macros > 0 ->
      let remaining = ref 64 in
      let rec contains (expr : Parse.expr) =
        if !remaining = 0 then false
        else (
          decr remaining;
          Term.tick e.core;
          match expr.form with
          | Parse.Raw_app parts -> scan parts
          | Parse.Paren inner -> contains inner
          | Parse.Ident -> Option.is_some (Head_names.macro_entity e ctx expr)
          | _ -> false)
      and scan = function
        | [] -> false
        | part :: rest -> !remaining > 0 && (contains part || scan rest)
      in
      contains body
  | _ -> false

(* In [combine _ ... (pass λ { ... })], the result can fix the
   missing map before the clauses apply it to a constructor. Scan
   once after a leading explicit hole. *)
let map_before_proof (e : Session.state) expected arguments =
  let module Operands = Head_operands in
  match arguments with
  | [
   {
     Operators.arg_visibility = Term.Explicit;
     arg_tree = Mixfix.Leaf { form = Parse.Ident; _ };
     _;
   };
   { arg_visibility = Term.Explicit; arg_tree; arg_checker = None; _ };
  ]
    when Options.cubical e.options <> `None
         && Option.is_some (Session.path_type e expected) ->
      Operands.clausal_operand arg_tree
  | {
      Operators.arg_tree = Mixfix.Leaf { form = Parse.Underscore; _ };
      arg_visibility = Term.Explicit;
      arg_checker = None;
      _;
    }
    :: rest ->
      let rec last = function
        | [] -> false
        | [ (argument : Operators.argument) ] ->
            argument.arg_checker = None
            && (Operands.clausal_operand argument.arg_tree
               || argument.arg_visibility = Term.Explicit
                  &&
                  match argument.arg_tree with
                  | Mixfix.Leaf atom ->
                      path_witness e expected atom || record_law e expected atom
                  | _ -> false)
        | _ :: tail ->
            Term.tick e.core;
            last tail
      in
      last rest
  | _ -> false

(* In [apply (apply q refl) p], check [p] before the result comparison
   splits the earlier witness into independent record projections. *)
let prioritize_input (e : Session.state) ctx operands domain argument =
  let module Order = Head_order in
  Order.supplies_input e ctx operands domain argument
  ||
  match operands with
  | Order.Waiting (first, witness, Unrestricted) :: earlier
    when first.arg_binders = [] && first.arg_checker = None
         && (match first.arg_tree with
            | Mixfix.Leaf { form = Parse.Paren _; _ } ->
                Order.named_operand first.arg_tree
            | _ -> false)
         && Order.named_operand argument.arg_tree
         && List.for_all (function Order.Ready _ -> true | _ -> false) earlier
         && (not (Head_operands.macro_operand e ctx first))
         && not (Head_operands.macro_operand e ctx argument) -> (
      match Eval.force e.core domain with
      | Term.VBlocked (_, Term.EApp _ :: Term.EApp _ :: _, meta) when meta >= 0
        -> (
          match Eval.force e.core witness with
          | Term.VDef (id, _) when id >= 0 -> Term.eta_record e.core id
          | _ -> false)
      | _ -> false)
  | _ -> false

(* A pattern-defined relation may have to wait for a later source
   witness before either of its arguments can be split. *)
let relation_clauses (e : Session.state) (ctx : Context.t) domain first rest =
  Options.two_level e.options
  && Head_order.has_clauses first
  && List.exists Head_order.has_clauses rest
  && Head_operands.unknown_domain e ctx.level domain
  && Head_order.returns_type e ctx.level domain

(* For an inverse and two laws, the section only observes the
   forward map at images of the inverse. Let the target pair fix that map
   before either law can specialize it to a particular image. *)
let inverse_map (e : Session.state) expected domain (closure : Term.closure)
    (rest : Operators.argument list) =
  match (domain, rest, closure.body) with
  | ( Term.VPi ({ visibility = Term.Explicit; _ }, _, _),
      [
        { arg_visibility = Term.Explicit; _ };
        { arg_visibility = Term.Explicit; _ };
      ],
      Term.Pi
        ( { visibility = Term.Explicit; _ },
          section,
          Term.Pi
            ( { visibility = Term.Explicit; _ },
              retraction,
              Term.App (_, Term.Var 3) ) ) )
    when Options.cubical e.options = `None -> (
      (* In [f g H K] the result is indexed by [f]. Both laws
         mention the two maps. Inferred parameters may capture all
         variables, so this test only determines the checking order. *)
      let budget = ref 1024 in
      Term.term_reads budget 0 retraction land 0b110 = 0b110
      && Term.term_reads budget 0 section land 0b11 = 0b11
      && !budget >= 0
      &&
      match Eval.force e.core expected with
      | Term.VDef (id, _) when id >= 0 && Term.eta_record e.core id ->
          Array.length (Term.datatype_info e.core id).projections = 2
      | _ -> false)
  | _ -> false

(* A dependent index can select a proof type before a trailing hidden
   binder. Let the target record supply the path carrier before checking
   the independent proof, including any nested reflexivity witnesses. *)
let indexed_path_record (e : Session.state) expected (closure : Term.closure)
    (rest : Operators.argument list) =
  match (rest, closure.body) with
  | ( [ { arg_visibility = Term.Explicit; _ } ],
      Term.Pi
        ( { visibility = Term.Explicit; _ },
          _,
          Term.Pi ({ visibility = Term.Implicit; _ }, _, _) ) )
    when Options.cubical e.options <> `None -> (
      match Eval.force e.core expected with
      | Term.VDef (data, Term.EApp carrier :: _) -> (
          match Session.datatype_of e data with
          | Some { Term.record = true; defined = true; _ } ->
              Option.is_some
                (Session.path_type e (Eval.force_operand e.core carrier))
          | _ -> false)
      | _ -> false)
  | _ -> false

(* In [lift (λ b → law (λ x → fst b x)) e], the target of the map
   packaged by [e] can supply hidden binders of [fst b]. Check the record
   first only if it does not depend on the family. *)
let family_map (e : Session.state) (ctx : Context.t) family binder domain
    (closure : Term.closure) input =
  let module Order = Head_order in
  Order.has_lambda family
  && Head_operands.unknown_domain e ctx.level domain
  && Order.returns_type e ctx.level domain
  &&
  match Eval.force e.core domain with
  | Term.VPi ({ visibility = Term.Explicit; _ }, carrier, _) -> (
      let variable = Term.VRigid (ctx.level, []) in
      let record =
        Eval.eval e.core ({ Term.operand_raw = variable } :: closure.env) input
      in
      match Eval.force e.core record with
      | Term.VDef (id, _ :: Term.EApp field :: _)
        when id >= 0 && Term.eta_record e.core id
             && Array.length (Term.datatype_info e.core id).projections = 2 -> (
          match Eval.force e.core (Eval.force_operand e.core field) with
          | Term.VPi ({ visibility = Term.Explicit; _ }, _, result) -> (
              match
                ( Eval.force e.core carrier,
                  Eval.force e.core (Eval.instantiate e.core result variable) )
              with
              | Term.VFlex (a, _), Term.VFlex (b, _) ->
                  a = b
                  && not
                       (Term.free_in 0 input
                       && Session.mentions e
                            (Session.bind e ctx "" binder domain)
                            ctx.level record)
              | _ -> false)
          | _ -> false)
      | _ -> false)
  | _ -> false
