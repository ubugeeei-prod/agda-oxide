; Adapted from tree-sitter-agda's queries/highlights.scm (MIT,
; Copyright (c) 2018 LUA Ting-Gan) with Zed's capture names.

(integer) @number

(typed_binding (atom (qid) @variable))
(untyped_binding) @variable
(typed_binding (expr) @type)

(id) @function
(bid) @function
(function_name (atom (qid) @function))
(field_name) @property

[(data_name) (record_name)] @type

(SetN) @type

"import" @keyword
(module_name) @title

(pragma) @preproc
(comment) @comment

[
  "where"
  "data"
  "rewrite"
  "postulate"
  "public"
  "private"
  "tactic"
  "Prop"
  "quote"
  "renaming"
  "open"
  "in"
  "hiding"
  "constructor"
  "abstract"
  "let"
  "field"
  "mutual"
  "module"
  "infix"
  "infixl"
  "infixr"
  "record"
  "forall"
  "∀"
  "λ"
  "\\"
] @keyword

[
  "->"
  "→"
  "..."
  "…"
] @operator

[
  "("
  ")"
  "{"
  "}"
] @punctuation.bracket
