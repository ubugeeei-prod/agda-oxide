let macro_head (e : Session.state) ctx atom =
  let rec head (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner -> head inner
    | Parse.Raw_app (fn :: _) -> head fn
    | _ -> Option.is_some (Head_names.macro_entity e ctx expr)
  in
  Session.Ids.length e.session.macros > 0 && head atom

let macro_operand e ctx = function
  | {
      Operators.arg_tree = Mixfix.Leaf atom | Mixfix.Apply (Mixfix.Leaf atom, _);
      arg_checker = None;
      arg_binders = [];
      arg_visibility = Term.Explicit;
      _;
    } ->
      macro_head e ctx atom
  | _ -> false

(* A proof macro can need both endpoints before a composition instance
   determines the relation. Search only for this direct class argument. *)
let open_relation (e : Session.state) domain =
  match Eval.force e.core domain with
  | Term.VFlex (id, Term.EApp _ :: Term.EApp _ :: _)
    when Options.cubical e.options <> `None ->
      Some id
  | _ -> None

let check_operand check (e : Session.state) ctx fn arg domain =
  if Session.Ids.length e.session.macros > 0 && macro_operand e ctx arg then (
    Option.iter
      (fun id -> ignore (Instances.resolve_index e fn id))
      (open_relation e domain);
    let rec first (expr : Parse.expr) =
      match expr.form with
      | Parse.Paren inner -> first inner
      | Parse.Raw_app (head :: _) -> first head
      | _ -> expr.first
    in
    let token =
      match arg.arg_tree with
      | Mixfix.Leaf atom | Mixfix.Apply (Mixfix.Leaf atom, _) -> first atom
      | tree -> Operators.tree_token e tree
    in
    let previous = e.operand_goal in
    e.operand_goal <- Some (token, fn, domain);
    Fun.protect
      ~finally:(fun () -> e.operand_goal <- previous)
      (fun () -> check e ctx arg domain))
  else check e ctx arg domain

(* In [subst P (solve R) z] and [subst2 P p (solve R) z], keep
   planning after P. The final argument z and the expected result
   can determine the two endpoints of the proof. *)
let before_macro (e : Session.state) ctx domain rest =
  match (domain, rest) with
  | Term.VPi _, proof :: (_ :: _ as later) -> (
      macro_operand e ctx proof
      ||
      match later with
      | second :: _ :: _ -> macro_operand e ctx second
      | _ -> false)
  | _ -> false

(* In [cong f (solve R)] check f first. The path appears in the
   dependent result family, so keep a typed placeholder for it while
   comparing the two images. Check the proof against that placeholder. *)
let maps_macro e ctx domain expected rest =
  match (domain, rest) with
  | Term.VPi _, proof :: _ ->
      macro_operand e ctx proof && Option.is_some (Session.path_type e expected)
  | _ -> false

let path_macro e ctx domain argument =
  macro_operand e ctx argument && Option.is_some (Session.path_type e domain)

(* In [subst P (solve R) ∘ f] the last argument to the consumer is a
   proof macro. The producer and the type of the composition give the
   macro its endpoints. Only inspect the direct argument of the call. *)
let macro_consumer (e : Session.state) ctx tree =
  let rec written (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner -> written inner
    | Parse.Raw_app (_ :: arguments) -> List.exists (macro_head e ctx) arguments
    | _ -> false
  in
  let argument = function
    | Mixfix.Leaf atom | Mixfix.Apply (Mixfix.Leaf atom, _) ->
        macro_head e ctx atom
    | _ -> false
  in
  Session.Ids.length e.session.macros > 0
  &&
  match tree with
  | Mixfix.Leaf atom -> written atom
  | Mixfix.Apply (_, arguments) -> List.exists argument arguments
  | _ -> false

let proof_operand e ctx (argument : Operators.argument) =
  macro_operand e ctx argument
  ||
  match argument.arg_tree with
  | Mixfix.Operator (_, _, arguments) ->
      List.exists
        (function Mixfix.Leaf atom -> macro_head e ctx atom | _ -> false)
        arguments
  | tree -> macro_consumer e ctx tree

(* Whether a proof macro occurs in an operand or in a tuple such as
   [(u , solve R)]. *)
let contains_macro (e : Session.state) ctx (argument : Operators.argument) =
  let rec contains = function
    | Mixfix.Leaf { Parse.form = Parse.Paren inner; _ } ->
        Term.tick e.core;
        contains (Operators.tree_of e ctx inner)
    | Mixfix.Leaf atom | Mixfix.Apply (Mixfix.Leaf atom, _) ->
        macro_head e ctx atom
    | Mixfix.Operator (_, _, arguments) -> List.exists contains arguments
    | _ -> false
  in
  Session.Ids.length e.session.macros > 0
  && argument.arg_checker = None
  && contains argument.arg_tree

let equality_goal e domain =
  Option.is_some (Session.path_type e domain)
  ||
  match Eval.force e.Session.core domain with
  | Term.VDef (id, _) -> Session.builtin e "EQUALITY" = Some id
  | _ -> false

(* A later argument can determine a shared index or the carrier of
   a product inspected by a proof macro. *)
let indexed_proof e domain =
  equality_goal e domain
  ||
  match Eval.force e.Session.core domain with
  | Term.VPi ({ visibility = Term.Explicit; _ }, _, _)
    when Options.cubical e.options <> `None ->
      true
  | Term.VDef (id, Term.EApp _ :: Term.EApp _ :: _) when id <> Term.erased -> (
      match (Term.global e.core id).definition with
      | Term.Datatype _ -> true
      | _ -> false)
  | _ -> false
