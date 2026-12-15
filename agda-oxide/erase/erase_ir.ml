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

(* {1 Lambda lifting} *)

module Locals = Set.Make (Int)

let rec free (e : expr) =
  match e with
  | Local index -> Locals.singleton index
  | Erased | Literal _ | Constant _ | Foreign _ -> Locals.empty
  | Call (_, args)
  | Construct (_, args)
  | Primitive (_, args)
  | Closure (_, args) ->
      free_list args
  | Apply (fn, args) -> Locals.union (free fn) (free_list args)
  | If (c, t, f, _) -> free_list [ c; t; f ]
  | Lambda (bound, body) -> Locals.remove bound (free body)
  | Field (record, _, _) -> free record
  | Lazy_record (_, values) -> free_list (Array.to_list values)

and free_list args =
  List.fold_left (fun acc e -> Locals.union acc (free e)) Locals.empty args

let lift program =
  let next =
    ref
      (1
      + List.fold_left
          (fun acc (d : definition) -> max acc d.id)
          (-1) program.definitions)
  in
  let lifted = ref [] in
  let lift_definition (d : definition) =
    let count = ref 0 in
    let rec expr (e : expr) =
      match e with
      | Local _ | Erased | Literal _ | Constant _ | Foreign _ -> e
      | Call (id, args) -> Call (id, List.map expr args)
      | Apply (fn, args) -> (
          (* A lambda applied on the spot becomes a direct call. *)
          match (expr fn, List.map expr args) with
          | Closure (id, captured), first :: rest ->
              let call = Call (id, captured @ [ first ]) in
              if rest = [] then call else Apply (call, rest)
          | fn, args -> Apply (fn, args))
      | Construct (shape, args) -> Construct (shape, List.map expr args)
      | Primitive (op, args) -> Primitive (op, List.map expr args)
      | Closure (id, args) -> Closure (id, List.map expr args)
      | Field (record, index, name) -> Field (expr record, index, name)
      | If (c, t, f, written) -> If (expr c, expr t, expr f, written)
      | Lazy_record (names, values) -> Lazy_record (names, Array.map expr values)
      | Lambda (bound, body) ->
          let body = expr body in
          let captured = Locals.elements (Locals.remove bound (free body)) in
          let id = !next in
          incr next;
          incr count;
          lifted :=
            {
              id;
              agda_name = d.agda_name ^ "-λ" ^ string_of_int !count;
              parameters = captured @ [ bound ];
              body = Return body;
              loops = false;
            }
            :: !lifted;
          Closure (id, List.map (fun index -> Local index) captured)
    and stmt (s : stmt) =
      match s with
      | Return e -> Return (expr e)
      | Let (index, e, rest) -> Let (index, expr e, stmt rest)
      | Switch switch ->
          Switch
            {
              switch with
              arms =
                List.map
                  (fun (arm : arm) -> { arm with body = stmt arm.body })
                  switch.arms;
              default = Option.map stmt switch.default;
            }
      | Literal_switch switch ->
          Literal_switch
            {
              switch with
              arms =
                List.map (fun (value, body) -> (value, stmt body)) switch.arms;
              default = stmt switch.default;
            }
      | Again args -> Again (List.map expr args)
      | Unreachable -> Unreachable
    in
    { d with body = stmt d.body }
  in
  let definitions = List.map lift_definition program.definitions in
  { program with definitions = definitions @ List.rev !lifted }

(* {1 Folds over the characters of a string} *)

type string_fold = {
  head : int option;
  tail : int;
  on_nil : stmt;
  on_cons : stmt;
}

(* Whether [index] occurs in an expression or statement. *)
let rec mentions_expr index (e : expr) =
  match e with
  | Local i -> i = index
  | Erased | Literal _ | Constant _ | Foreign _ -> false
  | Call (_, args)
  | Construct (_, args)
  | Primitive (_, args)
  | Closure (_, args) ->
      List.exists (mentions_expr index) args
  | Apply (fn, args) -> List.exists (mentions_expr index) (fn :: args)
  | Lambda (_, body) -> mentions_expr index body
  | If (c, t, f, _) -> List.exists (mentions_expr index) [ c; t; f ]
  | Field (record, _, _) -> mentions_expr index record
  | Lazy_record (_, values) -> Array.exists (mentions_expr index) values

(* The statement mentions [index] only as the first argument of [Again], and
   every [Again] passes it there. *)
let rec tail_only index (s : stmt) =
  match s with
  | Return e -> not (mentions_expr index e)
  | Let (_, e, rest) -> (not (mentions_expr index e)) && tail_only index rest
  | Switch { scrutinee; arms; default; _ } ->
      scrutinee <> index
      && List.for_all (fun (arm : arm) -> tail_only index arm.body) arms
      && Option.fold ~none:true ~some:(tail_only index) default
  | Literal_switch { scrutinee; arms; default } ->
      scrutinee <> index
      && List.for_all (fun (_, body) -> tail_only index body) arms
      && tail_only index default
  | Again (Local first :: rest) ->
      first = index && not (List.exists (mentions_expr index) rest)
  | Again _ -> false
  | Unreachable -> true

let rec has_again (s : stmt) =
  match s with
  | Return _ | Unreachable -> false
  | Again _ -> true
  | Let (_, _, rest) -> has_again rest
  | Switch { arms; default; _ } ->
      List.exists (fun (arm : arm) -> has_again arm.body) arms
      || Option.fold ~none:false ~some:has_again default
  | Literal_switch { arms; default; _ } ->
      List.exists (fun (_, body) -> has_again body) arms || has_again default

let string_fold ~nil ~cons (d : definition) =
  match (d.parameters, d.body) with
  | ( list :: _,
      Switch
        { scrutinee; kind = Tagged_switch; arms = [ a; b ]; default = None; _ }
    )
    when scrutinee = list -> (
      let nil_arm, cons_arm =
        if a.tag = nil && b.tag = cons then (a, b) else (b, a)
      in
      let field name =
        List.find_map
          (fun (local, f) -> if String.equal f name then Some local else None)
          cons_arm.binds
      in
      let mentions_list s =
        let rec go (s : stmt) =
          match s with
          | Return e -> mentions_expr list e
          | Let (_, e, rest) -> mentions_expr list e || go rest
          | Switch { scrutinee; arms; default; _ } ->
              scrutinee = list
              || List.exists (fun (arm : arm) -> go arm.body) arms
              || Option.fold ~none:false ~some:go default
          | Literal_switch { scrutinee; arms; default } ->
              scrutinee = list
              || List.exists (fun (_, body) -> go body) arms
              || go default
          | Again args -> List.exists (mentions_expr list) args
          | Unreachable -> false
        in
        go s
      in
      match field "f1" with
      | Some tail
        when nil_arm.tag = nil && cons_arm.tag = cons && nil_arm.binds = []
             && List.for_all
                  (fun (_, f) -> String.equal f "f0" || String.equal f "f1")
                  cons_arm.binds
             && (not (has_again nil_arm.body))
             && tail_only tail cons_arm.body
             && (not (mentions_list nil_arm.body))
             && not (mentions_list cons_arm.body) ->
          Some
            {
              head = field "f0";
              tail;
              on_nil = nil_arm.body;
              on_cons = cons_arm.body;
            }
      | _ -> None)
  | _ -> None
