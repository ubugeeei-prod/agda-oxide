(* The head of an application tree with the arguments that the tree gives
   it. Quoting forms, sections and notations supply a head of their own. *)

let written_arguments e arguments = List.map (Operators.argument_of e) arguments

(* An explicit argument that is a whole operand of an operator. *)
let operand tree =
  {
    Operators.arg_visibility = Term.Explicit;
    arg_name = None;
    arg_tree = tree;
    arg_binders = [];
    arg_checker = None;
  }

(* In [(_,_) x], a parenthesis around the constructor name
   must not force selection before the arguments are available. *)
let ungrouped_constructor (e : Session.state) ctx head =
  let rec ungroup (expr : Parse.expr) =
    match expr.form with
    | Parse.Paren inner ->
        Term.tick e.core;
        ungroup inner
    | Parse.Ident
      when expr.first = expr.last
           && Context.lookup ctx (Session.text e expr.first) < 0 -> (
        match Session.find_entity e expr with
        | Some (Session.Constructors (_ :: _ :: _)) -> Mixfix.Leaf expr
        | _ -> head)
    | _ -> head
  in
  match head with
  | Mixfix.Leaf { Parse.form = Parse.Paren inner; _ } -> ungroup inner
  | _ -> head

(* Agda infers the quoted term, then reflects it. *)
let quoted_term (rules : Expression_context.checker) (e : Session.state) ctx
    token quoted =
  let outer = e.quoted_patterns in
  e.quoted_patterns <- Some (Session.Ids.create 4);
  let reflected, type_ =
    Fun.protect
      ~finally:(fun () -> e.quoted_patterns <- outer)
      (fun () ->
        let term, type_ = rules.infer_tree e ctx quoted in
        Metas.settle_pending ~defer:true e;
        Quotation.quote_term e ctx token term type_)
  in
  Heads.Head_term (reflected, type_)

let is_quotation e keyword operand =
  match (Session.text e keyword, operand) with
  | "quote", Mixfix.Leaf _ | ("quoteTerm" | "unquote"), _ -> true
  | _ -> false

let quotation rules (e : Session.state) ctx keyword operand =
  match (Session.text e keyword, operand) with
  | "quote", Mixfix.Leaf name ->
      let literal, type_ = Heads.name_literal e ctx keyword name in
      Heads.Head_term (Term.Lit literal, type_)
  | "quoteTerm", quoted -> quoted_term rules e ctx keyword quoted
  | _, tactic ->
      let type_ = Session.eval e ctx (Session.fresh_meta e ctx) in
      let term = e.hooks.unquote e ctx keyword tactic type_ in
      Heads.Head_term (term, type_)

(* Agda names the binders of a section [section]. They bring no source name
   into scope. *)
let bind_operand (e : Session.state) ctx =
  let binder = Term.explicit "section" in
  let domain = Session.eval e ctx (Session.fresh_meta e ctx) in
  (binder, domain, Session.bind e ctx "" binder domain)

(* A section with one missing operand. [body] is its operator, applied under
   the binder of that operand. *)
let section (rules : Expression_context.checker) e ctx body =
  let binder, domain, inner = bind_operand e ctx in
  let body, body_type = rules.infer_tree e inner body in
  let codomain =
    { Term.env = ctx.Context.env; body = Session.quote e inner body_type }
  in
  Heads.Head_term (Term.Lam (binder, body), Term.VPi (binder, domain, codomain))

(* A section without its first and last operands. *)
let section_between_ends (rules : Expression_context.checker) e ctx body =
  let left_binder, left_type, left_ctx = bind_operand e ctx in
  let right_binder, right_type, inner = bind_operand e left_ctx in
  let body, body_type = rules.infer_tree e inner body in
  let codomain =
    Term.Pi
      ( right_binder,
        Session.quote e left_ctx right_type,
        Session.quote e inner body_type )
  in
  Heads.Head_term
    ( Term.Lam (left_binder, Term.Lam (right_binder, body)),
      Term.VPi
        (left_binder, left_type, { Term.env = ctx.Context.env; body = codomain })
    )

let notation e ctx name origin =
  match Operators.notation_entry e ctx name origin with
  | Some { entity = Session.Notation notation; _ } -> Some notation
  | _ -> None

(* A notation from a [syntax] declaration: its target applied to the
   holes in the target's order, with the names in binder holes bound in
   the argument they belong to. A qualified one, as [x SR.≈⟨ p ⟩ y],
   is the notation of that module. *)
let expand_notation e ctx (origin : Parse.expr) arguments
    (notation : Session.notation) =
  let token = origin.first in
  (* A plain delimiter may also belong to an operator with open
     holes. A qualified syntax declaration still needs every operand. *)
  if
    List.exists
      (function Mixfix.Section_operand _ -> true | _ -> false)
      arguments
  then Session.fail e token "a notation can only be used with all of its parts";
  let holes = Array.of_list arguments in
  let binder index =
    if index = Session.anonymous_binder then
      { Parse.first = token; last = token; form = Underscore }
    else
      match holes.(index) with
      | Mixfix.Leaf
          ({ form = Parse.Ident | Parse.Underscore; _ } as atom : Parse.expr)
        when atom.first = atom.last ->
          atom
      | Mixfix.Leaf ({ form = Parse.Paren _ | Parse.As _; _ } as atom) -> atom
      | tree ->
          Session.fail e
            (Operators.tree_token e tree)
            "this notation binds a variable here: a name is expected"
  in
  let argument (visibility, arg_name, binders, body) =
    {
      Operators.arg_visibility = Operators.visibility_of visibility;
      arg_name;
      arg_tree = holes.(body);
      arg_binders = List.map binder binders;
      arg_checker = None;
    }
  in
  ( Heads.head_of_use e ctx token notation.target,
    List.map argument notation.plan )

let operator e ctx (origin : Parse.expr) name =
  let head =
    if not (Operators.qualified_operator origin) then
      Heads.head_of_name e ctx origin.first name
    else
      match
        Option.bind (Session.qualifier e origin) (fun scope ->
            Scope.find scope name)
      with
      | Some entry -> Heads.head_of_use e ctx origin.first entry.entity
      | None -> Session.fail e origin.first ("not in scope: " ^ name)
  in
  Session.note_parts e origin.first name;
  head

let rec head_of_tree (rules : Expression_context.checker) (e : Session.state)
    ctx (tree : Parse.expr Mixfix.tree) =
  match Heads.apply_macro e ctx tree None with
  | Some (term, type_) -> (Heads.Head_term (term, type_), [])
  | None -> ordinary_head rules e ctx tree

and ordinary_head rules e ctx tree =
  match tree with
  | Mixfix.Section_operand (origin, level) ->
      (Heads.head_of_local e ctx origin.last (ctx.Context.level - level - 1), [])
  | Mixfix.Leaf atom -> (
      match Heads.head_of_atom e ctx atom with
      | Some head -> (head, [])
      | None ->
          let term, type_ = rules.infer e ctx atom in
          (Heads.Head_term (term, type_), []))
  | Mixfix.Apply
      (Mixfix.Leaf { form = Parse.Quote; first = keyword; _ }, operand :: rest)
    when is_quotation e keyword operand ->
      let head = quotation rules e ctx keyword operand in
      (head, written_arguments e rest)
  | Mixfix.Apply (head, arguments) ->
      let head = ungrouped_constructor e ctx head in
      let head, earlier = head_of_tree rules e ctx head in
      (head, earlier @ written_arguments e arguments)
  | Mixfix.Section_ends (name, left, right, arguments) ->
      let operands =
        Operators.section_ends_operands ctx.level left right arguments
      in
      let body = Mixfix.Operator (name, left, operands) in
      (section_between_ends rules e ctx body, [])
  | Mixfix.Section_holes (name, origin, holes, arguments) ->
      (* [C [_≈_]]: bind the open holes from left to right. *)
      let body =
        Operators.section_first_hole ctx.level name origin holes arguments
      in
      (section rules e ctx body, [])
  | Mixfix.Section
      (((Mixfix.Before | Mixfix.Within _) as side), name, origin, arguments) ->
      (* [(_∙ e)] and [[ e ,_]] *)
      let operands =
        Operators.section_operands ctx.level side origin arguments
      in
      (section rules e ctx (Mixfix.Operator (name, origin, operands)), [])
  | Mixfix.Operator (name, origin, arguments) -> (
      match notation e ctx name origin with
      | Some notation -> expand_notation e ctx origin arguments notation
      | None -> (operator e ctx origin name, List.map operand arguments))
  | Mixfix.Section (Mixfix.After, name, origin, arguments) ->
      (* With the last operand missing, [(e ∙_)], this is the operator applied
         to the operands that are there. *)
      (operator e ctx origin name, List.map operand arguments)
