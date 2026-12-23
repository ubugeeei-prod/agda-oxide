type binding = { agda_name : string; code : string }
type foreign = { bindings : binding list; blocks : string list }

let no_foreign = { bindings = []; blocks = [] }

let merge_foreign parts =
  {
    bindings = List.concat_map (fun part -> part.bindings) parts;
    blocks = List.concat_map (fun part -> part.blocks) parts;
  }

type literal =
  | Natural of string
  | Text of string
  | Character of int
  | Float of float
  | Word of string
  | Boolean of bool

type shape =
  | Natural_zero
  | Natural_suc
  | Boolean_constructor of bool
  | Tagged of { datatype : int; tag : int; fields : int }
  | Record of { datatype : int; names : string array }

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
  | Char_property of string
  | Char_upper
  | Char_lower
  | Show_char
  | Show_string
  | Show_nat
  | Show_int of { positive : int }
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
  | Erased
  | Literal of literal
  | Constant of int
  | Call of int * expr list
  | Apply of expr * expr list
  | Lambda of int * expr
  | If of expr * expr * expr * written
  | Closure of int * expr list
  | Construct of shape * expr list
  | Field of expr * int * string
  | Primitive of primitive * expr list
  | Foreign of string
  | Lazy_record of string array * expr array

and written = { condition : int; if_true : int; if_false : int }

type arm = { tag : int; binds : (int * string) list; body : stmt }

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
  | Again of expr list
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
  loops : bool;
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
  | Ty_closure of ty * ty
  | Ty_unknown

type datatype = {
  data_id : int;
  data_name : string;
  generics : string list;
  constructors : (string * shape * ty list) list;
}

type export = { name : string; target : int; ty : ty; generic : string list }

type program = {
  definitions : definition list;
  exports : export list;
  datatypes : datatype list;
  blocks : string list;
  trusted : string list;
}

let definitions program = program.definitions
let exports program = program.exports
let datatypes program = program.datatypes
let blocks program = program.blocks
let trusted program = program.trusted

(* {1 Traversal} *)

(* The expressions directly inside an expression, in evaluation order. *)
let operands (e : expr) =
  match e with
  | Local _ | Erased | Literal _ | Constant _ | Foreign _ -> []
  | Call (_, args)
  | Construct (_, args)
  | Primitive (_, args)
  | Closure (_, args) ->
      args
  | Apply (fn, args) -> fn :: args
  | If (condition, yes, no, _) -> [ condition; yes; no ]
  | Lambda (_, body) -> [ body ]
  | Field (record, _, _) -> [ record ]
  | Lazy_record (_, values) -> Array.to_list values

(* The expressions directly inside a statement. *)
let expressions (s : stmt) =
  match s with
  | Return e | Let (_, e, _) -> [ e ]
  | Again args -> args
  | Switch _ | Literal_switch _ | Unreachable -> []

(* The statements directly inside a statement. *)
let continuations (s : stmt) =
  match s with
  | Return _ | Again _ | Unreachable -> []
  | Let (_, _, rest) -> [ rest ]
  | Switch { arms; default; _ } ->
      List.map (fun (arm : arm) -> arm.body) arms @ Option.to_list default
  | Literal_switch { arms; default; _ } -> List.map snd arms @ [ default ]
