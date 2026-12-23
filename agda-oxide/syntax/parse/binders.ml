(* Bindings of lambdas, quantifiers and telescopes: [x], [.x], [{x y}],
   [(x {y} : A)], [{A = X}], and the pattern [(a , b)]. Every reader takes the
   bindings before it, newest first, and adds its own. *)

module Tokens = Grammar_tokens
module Lookahead = Binding_lookahead

(* The readers of the terms inside bindings. *)
type terms = {
  atom : Cursor.cursor -> Concrete.expr;
  expression : Cursor.cursor -> Concrete.expr;
}

type attributes = {
  irrelevant : bool;
  erasure : Concrete.erasure option;
  tactic : Concrete.expr option;
}

let[@inline] with_attributes { irrelevant; erasure; tactic }
    (binding : Concrete.binding) =
  { binding with irrelevant; erasure; tactic }

(* {2 Attributes} *)

let at_tactic (cursor : Cursor.cursor) =
  Cursor.raw_kind cursor (cursor.position + 1) = Lex.Left_paren
  && Cursor.raw_kind cursor (cursor.position + 2) = Lex.Keyword
  && Cursor.matches cursor (cursor.position + 2) "tactic"

(* [@(tactic t)], from its [@] to its closing parenthesis. *)
let tactic_attribute terms cursor ~is_repeated =
  let at = Cursor.take cursor in
  ignore (Cursor.take cursor);
  ignore (Cursor.take cursor);
  if is_repeated then
    Cursor.fail_at at "unsupported syntax: a second tactic attribute";
  let inner = terms.expression cursor in
  Cursor.expect cursor Lex.Right_paren;
  Cursor.node cursor at (Paren inner)

(* Binder relevance is independent of erasure and tactic attributes.
   Declarations retain their own attribute grammar. A dot before the binder
   makes it [irrelevant] and counts as its relevance annotation. *)
let attributes terms cursor ~binder ~irrelevant =
  let rec read ~has_relevance attributes =
    if Cursor.kind cursor <> Lex.At then attributes
    else if at_tactic cursor then
      let is_repeated = Option.is_some attributes.tactic in
      let tactic = Some (tactic_attribute terms cursor ~is_repeated) in
      read ~has_relevance { attributes with tactic }
    else if binder && Tokens.relevance_attribute cursor then
      let marked = Tokens.take_relevance cursor ~seen:has_relevance in
      let irrelevant = attributes.irrelevant || marked in
      read ~has_relevance:true { attributes with irrelevant }
    else if binder && Option.is_some attributes.erasure then
      Cursor.fail cursor "conflicting erasure annotations"
    else
      let erasure = Some (Tokens.erased ~binder cursor) in
      read ~has_relevance { attributes with erasure }
  in
  read ~has_relevance:irrelevant { irrelevant; erasure = None; tactic = None }

(* {2 Single bindings} *)

let free_binding cursor visibility : Concrete.binding =
  { (Concrete.plain_binding [ Tokens.binder_name cursor ]) with visibility }

(* A lambda binder that takes its argument apart: [λ (a , b) → …]. *)
let pattern_binding terms cursor visibility : Concrete.binding =
  let pattern = Some (terms.atom cursor) in
  { (Concrete.plain_binding []) with visibility; pattern }

(* [λ p@(a , b) → …] names the argument and takes it apart. *)
let named_pattern_binding terms cursor : Concrete.binding =
  let name = Cursor.take cursor in
  ignore (Cursor.take cursor);
  let pattern = Some (terms.atom cursor) in
  { (Concrete.plain_binding [ name ]) with pattern }

(* [λ {A = X} → …] binds the hidden argument named [A] as [X]. It can also
   give the type of the binder, as in [λ {A = X : T} → …]. *)
let named_argument_binding terms cursor visibility : Concrete.binding =
  let argument = Cursor.take cursor in
  ignore (Cursor.take cursor);
  let name = Tokens.binder_name cursor in
  let form : Concrete.form =
    if Lex.kind cursor.tokens name = Lex.Underscore then Underscore else Ident
  in
  Cursor.spend cursor;
  Cursor.spend cursor;
  let binder : Concrete.expr = { first = name; last = name; form } in
  let type_ =
    if Cursor.accept cursor Lex.Colon then Some (terms.expression cursor)
    else None
  in
  (* The argument's name and the binder, for the checker to match. *)
  let pattern : Concrete.expr =
    { first = argument; last = name; form = Named (argument, binder) }
  in
  {
    (Concrete.plain_binding [ name ]) with
    visibility;
    type_;
    pattern = Some pattern;
  }

(* {2 Typed groups} *)

(* Binders of one visibility that share the type of their group: names, or one
   pattern with at most one name for it. *)
type part = {
  visibility : Concrete.visibility;
  names : int list;
  pattern : Concrete.expr option;
}

(* [x {y z} p@(a , b)] up to the colon, newest part first. *)
let parts terms cursor visibility =
  let add_names visibility names parts =
    if names = [] then parts
    else { visibility; names = List.rev names; pattern = None } :: parts
  in
  let rec read ~hidden visibility names parts =
    let add_pattern pattern_names =
      let pattern = Some (terms.atom cursor) in
      let parts =
        { visibility; names = pattern_names; pattern }
        :: add_names visibility names parts
      in
      read ~hidden visibility [] parts
    in
    match Cursor.kind cursor with
    | Lex.Colon when not hidden -> add_names visibility names parts
    | (Lex.Right_brace | Lex.Right_instance) when hidden ->
        add_names visibility names parts
    | (Lex.Left_brace | Lex.Left_instance) when visibility = Concrete.Explicit
      ->
        let parts = add_names visibility names parts in
        let inner = Tokens.hidden_open cursor in
        let parts = read ~hidden:true inner [] parts in
        Tokens.close_group cursor inner;
        read ~hidden visibility [] parts
    | Lex.Left_paren -> add_pattern []
    | Lex.Name when Cursor.raw_kind cursor (cursor.position + 1) = Lex.At ->
        let name = Cursor.take cursor in
        ignore (Cursor.take cursor);
        add_pattern [ name ]
    | _ -> read ~hidden visibility (Tokens.binder_name cursor :: names) parts
  in
  read ~hidden:false visibility [] []

(* [x {y} : A)] after the opening delimiter and the attributes. *)
let typed_parts terms cursor visibility attributes reversed =
  let parts = parts terms cursor visibility in
  ignore (Cursor.take cursor);
  let type_ = Some (terms.expression cursor) in
  Tokens.close_group cursor visibility;
  let add reversed { visibility; names; pattern } =
    with_attributes attributes
      { (Concrete.plain_binding names) with visibility; type_; pattern }
    :: reversed
  in
  List.fold_left add reversed (List.rev parts)

(* A group that [Lookahead.at_typed_binding] recognized. *)
let typed_bindings terms cursor reversed =
  let irrelevant = Cursor.accept cursor Lex.Dot in
  let visibility =
    match Cursor.kind cursor with
    | Lex.Left_paren ->
        ignore (Cursor.take cursor);
        Concrete.Explicit
    | Lex.Left_brace | Lex.Left_instance -> Tokens.hidden_open cursor
    | _ -> Cursor.fail cursor "expected a binding"
  in
  let attributes = attributes terms cursor ~binder:true ~irrelevant in
  if visibility <> Explicit && Lookahead.at_named_argument cursor then (
    let binding = named_argument_binding terms cursor visibility in
    Tokens.close_group cursor visibility;
    with_attributes attributes binding :: reversed)
  else typed_parts terms cursor visibility attributes reversed

(* {2 Free groups} *)

(* [x y)] or [@0 x}] after the opening delimiter: names without a type. *)
let free_group ?(lambda_patterns = false) terms cursor visibility ~irrelevant
    reversed =
  let attributes = attributes terms cursor ~binder:true ~irrelevant in
  let { irrelevant; erasure; tactic } = attributes in
  let is_explicit = visibility = Concrete.Explicit in
  let is_unrestricted =
    match erasure with
    | Some { quantity = Omega; _ } -> is_explicit
    | _ -> false
  in
  let takes_patterns =
    lambda_patterns && (not irrelevant)
    && if is_explicit then is_unrestricted && tactic = None else erasure = None
  in
  let is_plain = (not irrelevant) && erasure = None && tactic = None in
  let rec read reversed =
    if Tokens.closes_group cursor visibility then reversed
    else if takes_patterns && Cursor.kind cursor = Lex.Left_paren then
      let binding = pattern_binding terms cursor visibility in
      read ({ binding with erasure } :: reversed)
    else if
      takes_patterns && is_unrestricted && Lookahead.at_named_pattern cursor
    then
      let binding = named_pattern_binding terms cursor in
      read ({ binding with erasure } :: reversed)
    else if is_plain && (not is_explicit) && Lookahead.at_named_argument cursor
    then
      (* It stands alone in its braces. *)
      named_argument_binding terms cursor visibility :: reversed
    else
      let binding = free_binding cursor visibility in
      read (with_attributes attributes binding :: reversed)
  in
  let group = read reversed in
  Tokens.close_group cursor visibility;
  if group == reversed then Cursor.fail cursor "expected a hidden binder name";
  group

(* {2 Sequences} *)

(* [.x], [.(x y)], and [.{x}]. *)
let irrelevant_bindings terms cursor reversed =
  ignore (Cursor.take cursor);
  let group visibility =
    free_group terms cursor visibility ~irrelevant:true reversed
  in
  match Cursor.kind cursor with
  | Lex.Name | Lex.Underscore ->
      { (free_binding cursor Explicit) with irrelevant = true } :: reversed
  | Lex.Left_paren ->
      ignore (Cursor.take cursor);
      group Explicit
  | Lex.Left_brace | Lex.Left_instance -> group (Tokens.hidden_open cursor)
  | _ -> Cursor.fail cursor "expected an irrelevant binder"

(* An untyped group in parentheses, or [Null] for a local declaration. *)
let parenthesized_bindings terms (cursor : Cursor.cursor) ~lambda_patterns
    ~stop_at_let reversed : Concrete.binding list or_null =
  let next = cursor.position + 1 in
  let group ~lambda_patterns =
    ignore (Cursor.take cursor);
    free_group ~lambda_patterns terms cursor Explicit ~irrelevant:false reversed
  in
  if Cursor.raw_kind cursor next = Lex.At then This (group ~lambda_patterns)
    (* [(open M e)]: left to the module header, which knows declarations. *)
  else if Cursor.matches cursor next "open" then Null
  else if stop_at_let && Tokens.starts_parenthesized cursor "let" then Null
  else if lambda_patterns then
    This (pattern_binding terms cursor Explicit :: reversed)
    (* [∀ (x) → B] binds [x] like [∀ x → B]. *)
  else if Lookahead.parenthesized_name cursor then
    This (group ~lambda_patterns:false)
  else Cursor.unsupported cursor "pattern-matching binder"

(* The next binding or group, or [Null] where the bindings end. *)
let next_bindings terms cursor ~lambda_patterns ~stop_at_let reversed :
    Concrete.binding list or_null =
  if lambda_patterns && Lambda.absurd_lambda_visibility cursor <> None then Null
  else if Lookahead.at_typed_binding cursor then
    This (typed_bindings terms cursor reversed)
  else
    match Cursor.kind cursor with
    | Lex.Name when lambda_patterns && Lookahead.at_named_pattern cursor ->
        This (named_pattern_binding terms cursor :: reversed)
    | Lex.Name | Lex.Underscore ->
        This (free_binding cursor Explicit :: reversed)
    | Lex.Left_brace | Lex.Left_instance ->
        let visibility = Tokens.hidden_open cursor in
        This
          (free_group ~lambda_patterns terms cursor visibility ~irrelevant:false
             reversed)
    | Lex.Dot -> This (irrelevant_bindings terms cursor reversed)
    | Lex.Left_paren ->
        parenthesized_bindings terms cursor ~lambda_patterns ~stop_at_let
          reversed
    | _ -> Null

(* Binders after a lambda or quantifier: names, hidden names, typed groups. *)
let binders ?(lambda_patterns = false) ?(stop_at_let = false) terms cursor =
  let rec read reversed =
    match next_bindings terms cursor ~lambda_patterns ~stop_at_let reversed with
    | This reversed -> read reversed
    | Null -> List.rev reversed
  in
  read []

(* The typed groups at the start of a function type. *)
let telescope terms cursor =
  let rec read reversed =
    if Lookahead.at_typed_binding cursor then
      read (typed_bindings terms cursor reversed)
    else List.rev reversed
  in
  read []
