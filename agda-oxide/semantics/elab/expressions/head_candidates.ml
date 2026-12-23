(* Which of the constructors that share a name an application can mean, from
   evidence that checks none of its operands. *)

(* {1 Operands}

   A type head is the datatype that a type is an application of, or -1 when
   it is not known to be one. *)

let datatype_head e = function
  | Term.VDef (id, _) when Session.datatype_of e id <> None -> id
  | _ -> -1

(* The head past the hidden arguments of an operand. *)
let rec operand_head e level type_ =
  match Eval.force e.Session.core type_ with
  | Term.VPi (binder, _, closure) when binder.visibility <> Term.Explicit ->
      Term.tick e.core;
      operand_head e (level + 1)
        (Eval.instantiate e.core closure (Term.VRigid (level, [])))
  | other -> datatype_head e other

let name_head ~inspect_constructors e ctx (name : Parse.expr) =
  let level = ctx.Context.level in
  let index =
    if name.first = name.last then
      Context.lookup ctx (Session.text e name.first)
    else -1
  in
  if index >= 0 then operand_head e level (List.nth ctx.types index)
  else
    match Option.map Session.alias_target (Session.find_entity e name) with
    | Some (Session.Global { id; prefix; _ }) ->
        let _, type_ = Head_names.global_reference e ctx id prefix in
        operand_head e level type_
    | Some (Session.Constructors uses) when inspect_constructors -> (
        match Session.constructor_ids uses with
        | [ id ] -> operand_head e level (Term.global e.core id).Term.type_value
        | _ -> -1)
    | Some (Session.Generalizable index)
      when (not inspect_constructors) && e.generalizing <> None ->
        let _, type_ = e.hooks.generalize e index in
        operand_head e level type_
    | _ -> -1

(* A nested constructor such as [succ (succ z)] preserves the known
   datatype of [z] when every visible meaning has type [D → D].
   Keep this evidence local to instance trials. *)
let preserves_head e id =
  Term.tick e.Session.core;
  match (Term.global e.core id).Term.type_ with
  | Term.Pi ({ visibility = Term.Explicit; _ }, Term.Def input, Term.Def output)
    ->
      input = output && (Session.constructor_of e id).Term.datatype = output
  | _ -> false

let rec atom_head ~inspect_constructors e ctx (expr : Parse.expr) =
  match expr.form with
  | Parse.Ident -> name_head ~inspect_constructors e ctx expr
  | Parse.Paren inner -> atom_head ~inspect_constructors e ctx inner
  | Parse.Raw_app [ ({ form = Parse.Ident; _ } as head); argument ]
    when inspect_constructors -> (
      match Head_operands.operand_entity e ctx head with
      | Some (Session.Constructors (_ :: _ as uses))
        when List.for_all (preserves_head e) (Session.constructor_ids uses) -> (
          match Operators.tree_of e ctx expr with
          | Mixfix.Apply (Mixfix.Leaf fn, [ Mixfix.Leaf arg ])
            when fn == head && arg == argument ->
              atom_head ~inspect_constructors e ctx arg
          | _ -> -1)
      | _ -> -1)
  | _ -> -1

(* The heads of the explicit operands, in order. *)
let argument_heads ~inspect_constructors e ctx arguments =
  List.filter_map
    (fun (argument : Operators.argument) ->
      Term.tick e.Session.core;
      match argument with
      | { arg_visibility = Term.Implicit | Term.Instance; _ } -> None
      | { arg_tree = Mixfix.Leaf atom; arg_binders = []; arg_checker = None; _ }
        ->
          Some (atom_head ~inspect_constructors e ctx atom)
      | {
       arg_tree = Mixfix.Section_operand (_, slot);
       arg_binders = [];
       arg_checker = None;
       _;
      } ->
          Some (operand_head e ctx.Context.level (Context.slot_type ctx slot))
      | _ -> Some (-1))
    arguments

(* {1 Candidates} *)

(* Whether a constructor of this type can take operands with these heads.
   An unknown head on either side agrees with every other. *)
let rec accepts_heads e level heads type_ =
  let core = e.Session.core in
  let fresh = Term.VRigid (level, []) in
  match heads with
  | [] -> true
  | actual :: rest -> (
      Term.tick core;
      match Eval.force core type_ with
      | Term.VPi ({ visibility = Term.Explicit; _ }, domain, closure) ->
          (actual < 0
          ||
          let expected = operand_head e level domain in
          expected < 0 || actual = expected)
          && (rest = []
             || accepts_heads e (level + 1) rest
                  (Eval.instantiate core closure fresh))
      | Term.VPi (_, _, closure) ->
          accepts_heads e (level + 1) heads
            (Eval.instantiate core closure fresh)
      | target -> (
          (* A path constructor can consume a visible interval after
             its fields. Keep that candidate until the expected
             datatype or another rigid operand selects the owner. *)
          match Session.path_type e target with
          | Some (_, family, _, _) ->
              (actual < 0 || Session.builtin e "INTERVAL" = Some actual)
              && (rest = []
                 || accepts_heads e (level + 1) rest
                      (Eval.apply core family fresh))
          | None -> false))

(* A visible identifier gives a type head without checking its expression.
   Use only rigid datatype heads as evidence against a candidate. In
   particular, a result that depends on a constructor parameter may stay
   unknown until that constructor's term is actually checked. *)
let constructor_argument_check ~inspect_constructors e ctx arguments =
  let heads = argument_heads ~inspect_constructors e ctx arguments in
  if
    heads = []
    || (inspect_constructors && List.for_all (fun head -> head < 0) heads)
  then None
  else
    Some
      (fun id ->
        Term.tick e.Session.core;
        accepts_heads e ctx.Context.level heads
          (Term.global e.core id).Term.type_value)

(* The only candidate that the operands leave, if they leave just one. *)
let constructor_from_arguments e ctx ids arguments =
  match
    constructor_argument_check ~inspect_constructors:false e ctx arguments
  with
  | None -> None
  | Some matches ->
      let rec choose selected = function
        | [] -> selected
        | id :: rest ->
            if matches id then
              match selected with
              | None -> choose (Some id) rest
              | Some _ -> None
            else choose selected rest
      in
      choose None ids

(* Overloaded path constructors are owned by the datatype at a fresh
   point of the path family. The resulting head is only a candidate
   filter. The ordinary application check still verifies every endpoint. *)
let rec constructor_result_head e level type_ =
  Term.tick e.Session.core;
  match Head_elimination.force_indexed_type e type_ with
  | Term.VPi (_, _, closure) ->
      constructor_result_head e (level + 1)
        (Eval.instantiate e.core closure (Term.VRigid (level, [])))
  | Term.VDef (data, _) when Session.datatype_of e data <> None -> Some data
  | Term.VDef _ as target -> (
      match Session.path_type e target with
      | Some (_, family, _, _) ->
          constructor_result_head e (level + 1)
            (Eval.apply e.core family (Term.VRigid (level, [])))
      | None -> None)
  | _ -> None
