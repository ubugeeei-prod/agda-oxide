(** Lower a checked program to an untyped, erased IR.

    The input is the checker's arena after a successful check. Types, levels,
    erased and irrelevant arguments are removed, and each checked case tree
    becomes a statement that tests constructors in the same order as the
    evaluator. Every backend consumes this IR: the JavaScript emitter now, and
    the Wasm and native code generators next. Decision 1341 records the scheme
    and the guarantees the backends rely on: explicit erasure, case trees with
    their datatype and fields in order, builtin naturals as primitives,
    first-order known calls with explicit closures, and left-to-right
    evaluation. *)

(** {1 Lowering a program} *)

type binding = { agda_name : string; code : string }
(** A trusted [{-# COMPILE JS name = code #-}] binding of a postulate, or a
    [COMPILE WASM] one, by the qualified Agda name it binds. *)

type foreign = { bindings : binding list; blocks : string list }
(** The bindings and [{-# FOREIGN … #-}] blocks of one backend in the checked
    module and its imports. *)

val no_foreign : foreign

val foreign_pragmas :
  ?backend:string ->
  module_name:string ->
  path:string ->
  Source.t ->
  (foreign, string) result
(** Read the [COMPILE] and [FOREIGN] pragmas of one module's source for
    [backend], ["JS"] by default; the Wasm backend reads ["WASM"]. Other
    backends' pragmas are ignored. *)

val merge_foreign : foreign list -> foreign

type program
(** The definitions reachable from the exported roots, in arena order. *)

val top_level_names : Check.t -> module_name:string -> string list
(** The names [lower] exports by default: the module's top-level definitions,
    without the functions the elaborator generates for [with]. *)

val lower :
  ?roots:string list ->
  ?foreign:foreign ->
  Check.t ->
  module_name:string ->
  (program, string) result
(** Lower the top-level definitions of [module_name], or only the named [roots],
    and everything they reach. A definition that cannot be compiled, such as a
    postulate without a binding or an unsupported primitive, is an error naming
    it; nothing is replaced by a stub. *)

val lift : program -> program
(** Lift every [Lambda] to a new definition whose parameters are the locals it
    captured, in increasing order, followed by its own. The lambda becomes a
    [Closure] of that definition, and a lambda applied on the spot a direct
    [Call]. Afterwards every function is first-order, as native code needs; the
    JavaScript emitter accepts both forms. *)

(** {1 Reading a program} *)

type literal =
  | Natural of string  (** Decimal digits. *)
  | Text of string  (** UTF-8 bytes. *)
  | Character of int
  | Float of float
  | Word of string  (** Decimal digits below 2⁶⁴. *)
  | Boolean of bool

type shape =
  | Natural_zero
  | Natural_suc
  | Boolean_constructor of bool
  | Tagged of { datatype : int; tag : int; fields : int }
      (** A constructor of an ordinary datatype with its retained fields. *)
  | Record of { datatype : int; names : string array }
      (** A record constructor, with the property names of the retained fields
          in declaration order. *)

type primitive =
  | Nat_add
  | Nat_sub
  | Nat_mul
  | Nat_equal
  | Nat_less
  | Nat_div_helper
  | Nat_mod_helper
  | Char_to_nat
  | Nat_to_char
  | Char_equal
  | Char_property of string  (** The Haskell predicate's name, as [isLower]. *)
  | Char_upper
  | Char_lower
  | Show_char
  | Show_string
  | Show_nat
  | Show_int of { positive : int }  (** The tag of [pos]. *)
  | String_to_list of { nil : int; cons : int }
  | String_from_list of { nil : int; cons : int }
  | String_uncons of { nothing : int; just : int; pair : string array }
  | String_append
  | String_equal
  | Float_equal
  | Float_less
  | Float_le
  | Float_infinite
  | Float_nan
  | Float_negative_zero
  | Float_safe_integer
  | Float_add
  | Float_sub
  | Float_mul
  | Float_div
  | Float_negate
  | Float_sqrt
  | Float_from_nat
  | Word_to_nat
  | Word_from_nat
  | Force

type expr =
  | Local of int
  | Erased  (** The value of a type, a level or an erased argument. *)
  | Literal of literal
  | Constant of int  (** A definition with no retained parameter. *)
  | Call of int * expr list  (** A function with exactly its parameters. *)
  | Apply of expr * expr list  (** A curried call of an unknown function. *)
  | Lambda of int * expr
      (** A closure in place. [lift] turns each into a [Closure]. *)
  | If of expr * expr * expr * written
      (** [If (b, t, f, written)] is [t] when [b] is [true] and [f] otherwise;
          only the chosen branch is evaluated. A saturated call of a function
          such as [if_then_else_] becomes one. *)
  | Closure of int * expr list
      (** A lifted function and the values it captured. Applying the closure to
          one argument calls the function with the captured values followed by
          that argument. *)
  | Construct of shape * expr list
  | Field of expr * int * string
      (** A record field by its position among the retained fields, and its
          property name. *)
  | Primitive of primitive * expr list
  | Foreign of string  (** A trusted JavaScript expression. *)
  | Lazy_record of string array * expr array
      (** A record whose fields are computed on first projection. *)

and written = { condition : int; if_true : int; if_false : int }
(** Where the condition and the two branches of an [If] stood among the
    selector's arguments. A backend that evaluates all three, as a strict call
    does, evaluates them in this order. *)

type arm = { tag : int; binds : (int * string) list; body : stmt }
(** Each bind names a fresh local and the field it reads. A natural successor
    binds its predecessor under the name [pred]. *)

and stmt =
  | Return of expr
  | Let of int * expr * stmt
  | Switch of {
      scrutinee : int;
      datatype : int;
      kind : switch_kind;
      arms : arm list;
      default : stmt option;
    }
  | Literal_switch of {
      scrutinee : int;
      arms : (literal * stmt) list;
      default : stmt;
    }
  | Again of expr list  (** A self tail call with the new parameters. *)
  | Unreachable

and switch_kind =
  | Natural_switch
  | Boolean_switch
  | Tagged_switch
  | Record_split

type definition = {
  id : int;
  agda_name : string;
  parameters : int list;
  body : stmt;
  loops : bool;  (** Whether the body contains [Again]. *)
}

type ty =
  | Ty_natural
  | Ty_boolean
  | Ty_string
  | Ty_character
  | Ty_float
  | Ty_word
  | Ty_variable of string
  | Ty_data of int * ty list
  | Ty_function of ty list * ty
      (** A known function over its retained parameters. *)
  | Ty_closure of ty * ty  (** A curried closure. *)
  | Ty_unknown

type datatype = {
  data_id : int;
  data_name : string;
  generics : string list;
  constructors : (string * shape * ty list) list;
}

type export = { name : string; target : int; ty : ty; generic : string list }

val closed_value : Check.t -> Term.term -> (expr, string) result
(** Lower a closed term that calls no definition, such as a normal form of
    constructors and literals read back from the evaluator. *)

val definitions : program -> definition list
val exports : program -> export list
val datatypes : program -> datatype list
val blocks : program -> string list

val trusted : program -> string list
(** The qualified names of the foreign bindings the program uses. *)

(** {1 Traversal} *)

val operands : expr -> expr list
(** The expressions directly inside an expression, in evaluation order. *)

val expressions : stmt -> expr list
(** The expressions directly inside a statement, in evaluation order. *)

val continuations : stmt -> stmt list
(** The statements directly inside a statement, in the order of its arms. *)

(** {1 Folds over the characters of a string} *)

type string_fold = {
  head : int option;  (** The local bound to the character, if used. *)
  tail : int;  (** The local bound to the rest of the list. *)
  on_nil : stmt;  (** The body at the end of the list. *)
  on_cons : stmt;
      (** The body for a character. It mentions [tail] only as the first
          argument of [Again], which every [Again] in it has. *)
}

val string_fold : nil:int -> cons:int -> definition -> string_fold option
(** A definition whose first parameter is a list, with the constructor tags
    [nil] and [cons], that it splits once and consumes only through self tail
    calls on the rest. A backend may compile [Call (d, String_to_list s :: _)]
    to a loop over the code points of [s] that builds no list: the result is the
    same, because [primStringToList s] is exactly that list and the definition
    consumes it once, front to back (decision 1362). *)
