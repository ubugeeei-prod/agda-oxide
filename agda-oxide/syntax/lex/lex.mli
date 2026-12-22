@@ portable

(** Lossless tokens over one immutable source snapshot.

    Concrete tokens partition every source byte, including trivia and malformed
    input. Index [count] addresses a virtual zero-width EOF token. Accessors
    read stored fields directly; only [text] and [literal] copy spellings. *)

type t
(** The kinds, byte ranges, positions, and diagnostics of one scanned source. *)

(** {1 Scanning} *)

val scan :
  ?max_bytes:int ->
  ?max_tokens:int ->
  ?max_depth:int ->
  ?max_diagnostics:int ->
  Source.t ->
  t
(** Tokenize a whole source. Defaults bound the source to 16 MiB, tokens to a
    quarter of the byte bound or 1,000,000 if that is more, comment and hole
    nesting to 256, and retained diagnostics to 64. Exceeding a source, token,
    or nesting bound raises [Resource_exhausted]; diagnostics past their bound
    are only counted. Sources of 2 GiB or more are refused. A negative limit
    raises [Invalid_argument].

    Markup is an Ag2O extension. Only after a leading [OPTIONS] pragma names
    [--html-syntax] does a word that starts with [html⟦] open markup; without
    that pragma, no markup token is ever produced. Inside markup the scanner
    keeps a stack of modes: text between tags, the inside of a tag, and ordinary
    Agda between the braces of a splice. The braces of a splice nest. A splice
    that starts with [<] and a letter holds one element. A [⟧] between tags
    closes the innermost markup. Comments [{- … -}] are trivia in markup too.
    The mode stack is bounded by the nesting limit, and an unclosed block or
    splice is a diagnostic. *)

val markup : t -> bool
(** Whether a leading [OPTIONS] pragma enabled markup. *)

val scan_literate :
  path:string ->
  ?max_bytes:int ->
  ?max_tokens:int ->
  ?max_depth:int ->
  ?max_diagnostics:int ->
  Source.t ->
  t
(** Use [scan] for ordinary sources. Keep prose and delimiters as comment trivia
    in [.lagda.md], [.lagda] and [.lagda.tex]. A final Agda code block can
    extend to the end of the file. Missing code, unsupported literate formats
    and malformed blocks are errors. Limits cover the entire original source,
    including prose. *)

val source_suffixes : string list
(** The supported source extensions, each with its leading dot. *)

val source_suffix : string -> string option
(** The supported source extension including the leading dot. *)

type resource = Source_bytes | Tokens | Nesting

exception Resource_exhausted of resource
(** A scan exceeded the named bound. No partial token array is returned. *)

(** {1 Tokens} *)

type kind =
  | Name
  | Keyword
  | Decimal
  | String
  | Character
  | Whitespace
  | Newline
  | Bom
  | Line_comment
  | Block_comment
  | Pragma
  | Hole
  | Underscore
  | Left_paren
  | Right_paren
  | Left_brace
  | Right_brace
  | Dot
  | Semicolon
  | At
  | Colon
  | Equals
  | Arrow
  | Lambda
  | Forall
  | Bar
  | Invalid  (** Bytes that start no token; a diagnostic names the reason. *)
  | End  (** The virtual zero-width token at index [count]. *)
  | Left_instance
  | Right_instance
  | Natural  (** A whole number with underscores or a binary or hex radix. *)
  | Negative
  | Exponent
  | Markup_open  (** [html⟦], which starts markup under [--html-syntax]. *)
  | Markup_close  (** [⟧], which ends the markup that [html⟦] started. *)
  | Markup_text
      (** A run of text between tags. [literal] reads its JSX value. *)
  | Tag_open  (** [<] before a tag name in markup. *)
  | End_tag_open  (** [</] before the name of a closing tag. *)
  | Tag_close  (** [>] after a tag's attributes. *)
  | Self_close  (** [/>], which ends an element that has no children. *)

type token = private #{
  kind : kind;
  start : int;
  length : int;
  line : int;
  column : int;
}
(** A byte range with the one-based line and column of its first byte. Tabs
    advance the column to the next multiple of eight plus one. *)

val count : t -> int
(** Number of concrete tokens, trivia included. *)

val significant_count : t -> int
[@@zero_alloc strict]
(** Number of concrete tokens excluding trivia. *)

val iter_significant :
  t -> (position:int -> index:int -> begins_line:bool -> unit) @ local -> unit
(** Visit each non-trivia token in order, excluding EOF. [position] counts
    significant tokens from zero. [index] is the concrete token index.
    [begins_line] marks the first significant token to start on each line. *)

val token : t -> int -> token
[@@zero_alloc]
(** Index [count] returns a virtual zero-width EOF token. *)

val kind : t -> int -> kind [@@zero_alloc]
val line : t -> int -> int [@@zero_alloc]

val column : t -> int -> int
[@@zero_alloc]
(** Read a single field, with the same bounds and EOF behavior as [token]. *)

val text : t -> int -> string
(** Copy the spelling of a token. *)

val matches : t -> int -> string -> bool
[@@zero_alloc]
(** Whether a token is spelled exactly as the given word, without copying. *)

val natural : t -> int -> int
[@@zero_alloc]
(** Read the magnitude of an integer directly from source. Returns [-1] for a
    different token kind or a value outside the machine-integer range. *)

type literal = Text of string | Scalar of int

val literal : t -> int -> (literal, string) result
(** Decode the escapes of a string or character literal token. Rejected escapes
    and other token kinds return a message. A [Markup_text] token reads as the
    text JSX gives it: every line but the first loses its leading blanks, every
    line but the last loses its trailing blanks, lines left empty are dropped,
    and the rest are joined by single spaces. The references [&amp;], [&lt;],
    [&gt;], [&quot;], [&apos;], [&nbsp;], [&#N;] and [&#xH;] are decoded first;
    any other [&] stays. The result can be empty. *)

val is_trivia : kind -> bool
[@@zero_alloc]
(** Whitespace, line ends, a byte-order mark, and comments. Pragmas and holes
    are significant. *)

val kind_name : kind -> string
(** The lowercase [snake_case] name of a kind, as dumps and diagnostics print
    it. *)

val source : t -> Source.t

val tree : Tree.store -> t -> Tree.green
(** Materialize green leaves borrowing the same immutable source. *)

(** {1 Diagnostics} *)

type error =
  | Invalid_literate
  | Invalid_utf8
  | Control_character
  | Invalid_name
  | Unterminated_comment
  | Unterminated_literal
  | Unterminated_hole
  | Unterminated_markup  (** [html⟦] without its [⟧]. *)
  | Unterminated_splice  (** A [{] in markup without its [}]. *)
  | Invalid_markup  (** A byte that starts nothing inside a tag. *)

type diagnostic = { error : error; start : int; length : int }

val diagnostics : t -> diagnostic list
(** The retained diagnostics in the order the scanner reported them. *)

val has_errors : t -> bool
(** Whether any diagnostic was reported, retained or not. *)

val omitted_diagnostics : t -> int
(** Count the diagnostics dropped after [max_diagnostics] were retained. *)
