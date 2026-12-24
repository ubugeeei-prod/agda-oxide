type visibility = Explicit | Implicit | Instance

(* [Flat] is the cohesion [@♭]. A binder has at most one of the three. *)
type quantity = Zero | Omega | Flat
type erasure = { at : int; annotation : int; quantity : quantity }

let is_erased = function Some { quantity = Zero; _ } -> true | _ -> false
let is_flat = function Some { quantity = Flat; _ } -> true | _ -> false

type expr = { first : int; last : int; form : form }

and form =
  | Ident
  | Literal
  | Question
  | Underscore
  | Raw_app of expr list
  | Paren of expr
  | Braces of expr
  | Double_braces of expr
  | Named of int * expr
  | Lambda of binding list * expr
  | Absurd_lambda of visibility
  | Ext_lambda of erasure option * lam_clause list
  | Pi of binding list * expr
  | Arrow of expr * expr
  | Erased_arrow of erasure * expr * expr
  | Let of declaration list * expr
  | Dot of expr
  | As of int * expr
  | Absurd
  | Record_expr of (int * expr) list
  | Record_from_modules of (int * expr) list * module_assignment list
  | Record_update of expr * (int * expr) list
  | Ellipsis
  (* [⦇ f a | g b ⦈]: alternatives in source order. An empty list denotes
     [⦇⦈] or [(|)]. *)
  | Idiom of expr list
  (* [i = i0] in parentheses: a face constraint of a cubical pattern. *)
  | Equal of expr * expr
  (* [quote], [quoteTerm], or [unquote]: a reflection keyword, applied to
     what follows it like a function. *)
  | Quote
  (* [50e3] or a decimal point joining the integer and fraction tokens. *)
  | Float
  (* A term that the checker generated rather than read, such as the body
     of a clause a metaprogram defines: a key into the checker's table of
     them. The parser never produces it. *)
  | Generated of int
  | Do of do_statement list * do_end
  (* The elaborator has already resolved the bind forms of this suffix. *)
  | Do_continuation of do_statement list * do_end
  (* [html⟦ … ⟧] under [--html-syntax]: the one node between the brackets. *)
  | Html of markup

(* Markup keeps token indices only. The inclusive interval of a node runs
   from its first token to its last, trivia between them included. *)
and markup = { markup_first : int; markup_last : int; node : markup_node }

and markup_node =
  | Html_element of {
      (* The name after [<]. *)
      tag : int;
      attributes : markup_attribute list;
      (* [None] for [<t … />]. Text that JSX reads as empty is dropped. *)
      children : markup list option;
    }
  (* A [Markup_text] token. *)
  | Html_text of int
  (* [{e}]: the Agda expression between the braces. *)
  | Html_splice of expr
  (* [{<t …>…</t>}]: an element in braces. *)
  | Html_nested of markup
  (* [<>…</>]: children without an element of their own. *)
  | Html_fragment of markup list

(* [name="text"], whose value is the string token, [name={…}], whose
   value is an [Html_splice] or [Html_nested] node, or a bare [name]. *)
and markup_attribute = { attribute : int; value : markup_value }
and markup_value = Html_quoted of int | Html_braced of markup | Html_bare

and do_statement =
  | Do_then of expr
  (* [let ds] without [in]: [ds] are in scope for the rest of the block. *)
  | Do_let of int * declaration list
  | Do_bind of { name : int; arrow : int; value : expr }
  (* [p ← e] with a pattern [p] that is not a single name, or any bind
     followed by [where] and the clauses for the values [p] does not match. *)
  | Do_match of {
      pattern : expr;
      arrow : int;
      value : expr;
      alternatives : lam_clause list;
    }

and do_end =
  | Do_result of expr
  | Do_absurd of { pattern : expr; arrow : int; value : expr }

and module_assignment = {
  module_name : expr;
  arguments : expr list;
  directive : directive;
}

and binding = {
  visibility : visibility;
  names : int list;
  type_ : expr option;
  irrelevant : bool;
  erasure : erasure option;
  (* [@(tactic t)]: the metaprogram that solves the argument when it is
     omitted. *)
  tactic : expr option;
  (* [((a , b) : T)] binds one unnamed variable and takes it apart: then
     [names] is empty and this is the pattern. [(p@(a , b) : T)] names the
     variable as well: then [names] is that one name. *)
  pattern : expr option;
  (* A module telescope can introduce local names without consuming an
     argument. Keep each let block together for signatures and fixities. *)
  local : telescope_declaration option;
}

and telescope_declaration =
  | Local_open of declaration
  | Local_let of int * declaration list

and lam_clause = {
  patterns : expr list;
  body : expr option;
  (* Only projection clauses synthesized by mixed copattern grouping
     carry a local block. It belongs to one leaf of the lambda. *)
  local_where : declaration list option;
}

and declaration = { token : int; decl : decl }

(* An argument of the function a [syntax] declaration is for: a hole, or
   [(λ x → B)], which binds the names [x] in the hole [B]. *)
and syntax_argument = {
  syntax_visibility : visibility;
  syntax_label : int option;
  syntax_binders : int list;
  syntax_body : int;
}

and decl =
  | Signature of {
      names : int list;
      type_ : expr;
      irrelevant : bool;
      visibility : visibility;
      erasure : erasure option;
      tactic : expr option;
    }
  | Clause of clause
  | Data of {
      erasure : erasure option;
      name : int;
      params : binding list;
      signature : expr option;
      constructors : declaration list option;
    }
  | Record of {
      erasure : erasure option;
      name : int;
      params : binding list;
      signature : expr option;
      body : declaration list option;
    }
  | Record_constructor of int
  | Record_directive of int
  | Fixity of { associativity : associativity; level : float; names : int list }
  | Import of {
      import_start : int;
      opened : bool;
      name : expr;
      arguments : expr list;
      alias : int option;
      directive : directive;
    }
  | Open of { name : expr; arguments : expr list; directive : directive }
  | Module of {
      erasure : erasure option;
      name : expr option;
      params : binding list;
      body : declaration list;
    }
  | Module_alias of {
      erasure : erasure option;
      opened : bool;
      name : int;
      params : binding list;
      target : expr;
      directive : directive;
    }
  | Block of block * declaration list
  | Pragma
  | Pattern_synonym of {
      name : int;
      parameters : (int * visibility) list;
      body : expr;
    }
  | Syntax of {
      name : int;
      arguments : syntax_argument list;
      notation : int list;
    }
  (* [unquoteDecl x y = e], [unquoteDef x = e], or
     [unquoteDecl data D constructor c₁ c₂ = e]: the names a metaprogram
     declares or defines. For [data], the first name is the datatype and the
     others are its constructors. *)
  | Unquote of { kind : unquote; names : int list; value : expr }
  (* [unfolding x y] at the start of an [opaque] block. *)
  | Unfolding of expr list

and associativity = Left | Right | Non
and unquote = Unquote_decl | Unquote_def | Unquote_data

and block =
  | Private
  | Abstract
  | Instance_block
  | Mutual
  | Interleaved
  | Postulate
  | Primitive
  | Variable
  | Field
  | Opaque
  | Macro
  (* [overlap ⦃ x ⦄ : A]: instance fields that may overlap. *)
  | Overlap

and clause = {
  (* Linked to the preceding pragma when grouping adjacent declarations. *)
  catchall : int option;
  lhs : expr;
  with_patterns : expr list;
  rewrites : expr list;
  using_ : (expr * expr) list;
  withs : with_expr list;
  rhs : expr option;
  where_ : where_block option;
}

and where_block =
  | Local_where of declaration list
  | Named_where of where_module

and where_module = {
  module_name : int option;
  module_token : int;
  body : declaration list;
}

and with_expr = {
  expression : expr;
  binder : int option;
  inversion : (expr * int) option;
  starts_group : bool;
  rewrites_after : expr list;
}

and directive = {
  using : item list option;
  hiding : item list;
  renaming : rename list;
  public_keywords : int list;
}

and item = { module_ : bool; name : int }
and rename = { from : item; to_ : int; fixity : rename_fixity option }

and rename_fixity = {
  associativity : associativity;
  level : float;
  token : int;
}

type ignored_attribute = Repeated_erasure of int | Absurd_attribute of int

type t = {
  tokens : Lex.t;
  preamble : declaration list;
  header : (expr * binding list) option;
  declarations : declaration list;
  has_imports_or_pragmas : bool;
  first_erasure : int option;
  first_cohesion : int option;
  relevance_attributes : int list;
  ignored_attributes : ignored_attribute list;
}

type diagnostic = { token : int; message : string }

exception Error of diagnostic
exception Resource_exhausted

(* Explicit names without a type or an annotation. *)
let[@inline] plain_binding names =
  {
    visibility = Explicit;
    names;
    type_ = None;
    irrelevant = false;
    erasure = None;
    tactic = None;
    pattern = None;
    local = None;
  }

let tokens (file : t) = file.tokens

(* The top-level module name and telescope, when the file declares one. *)
let header file = file.header

(* Pragmas and imports written before the module header. They are in scope of
   the header's telescope. Empty when the file has no header. *)
let preamble file = file.preamble

(* The module's declarations, after the header when there is one. *)
let declarations file = file.declarations
let first_erasure file = file.first_erasure
let first_cohesion file = file.first_cohesion
let relevance_attributes file = file.relevance_attributes

(* Copy the exact source spelling of a node's token interval. *)
let name_text tokens (expr : expr) =
  let first = Lex.token tokens expr.first in
  let last = Lex.token tokens expr.last in
  String.sub
    (Source.bytes (Lex.source tokens))
    first.#start
    (last.#start + last.#length - first.#start)

(* The Agda expressions that markup splices in, in source order. *)
let html_splices (root : markup) =
  let rec node reversed (markup : markup) =
    match markup.node with
    | Html_text _ -> reversed
    | Html_splice body -> body :: reversed
    | Html_nested element -> node reversed element
    | Html_fragment children -> List.fold_left node reversed children
    | Html_element { attributes; children; _ } ->
        let reversed =
          List.fold_left
            (fun reversed { value; _ } ->
              match value with
              | Html_quoted _ | Html_bare -> reversed
              | Html_braced braced -> node reversed braced)
            reversed attributes
        in
        List.fold_left node reversed (Option.value children ~default:[])
  in
  List.rev (node [] root)
