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

(* {1 Foreign pragmas} *)

let trim = String.trim

(* The text between [{-#] and [#-}], split at the first run of blanks. *)
let pragma_words text =
  let inner =
    if
      String.length text >= 6
      && String.starts_with ~prefix:"{-#" text
      && String.ends_with ~suffix:"#-}" text
    then String.sub text 3 (String.length text - 6)
    else text
  in
  let inner = trim inner in
  let split text =
    let length = String.length text in
    let rec stop index =
      if index < length && not (String.contains " \t\r\n" text.[index]) then
        stop (index + 1)
      else index
    in
    let at = stop 0 in
    (String.sub text 0 at, trim (String.sub text at (length - at)))
  in
  let keyword, rest = split inner in
  let backend, rest = split rest in
  (keyword, backend, rest)

let foreign_pragmas ?(backend = "JS") ~module_name ~path source =
  let tokens = Lex.scan_literate ~path source in
  if Lex.has_errors tokens then Error (path ^ ": lexical error in pragmas")
  else
    let bindings = ref [] and blocks = ref [] and failure = ref None in
    for index = 0 to Lex.count tokens - 1 do
      if Lex.kind tokens index = Lex.Pragma then
        match pragma_words (Lex.text tokens index) with
        | "COMPILE", target, rest when String.equal target backend -> (
            (* The name is one word, and may itself contain [=], as in
               [_>>=_]. *)
            let name, after =
              match String.index_from_opt rest 0 ' ' with
              | Some at ->
                  ( String.sub rest 0 at,
                    trim (String.sub rest at (String.length rest - at)) )
              | None -> (rest, "")
            in
            match String.length after with
            | length when length > 1 && after.[0] = '=' ->
                let code = trim (String.sub after 1 (length - 1)) in
                if name = "" || code = "" then
                  failure :=
                    Some (path ^ ": empty COMPILE " ^ backend ^ " pragma")
                else
                  bindings :=
                    { agda_name = module_name ^ "." ^ name; code } :: !bindings
            | _ ->
                failure :=
                  Some
                    (path ^ ": expected {-# COMPILE " ^ backend
                   ^ " name = code #-}"))
        | "FOREIGN", target, code when String.equal target backend ->
            blocks := code :: !blocks
        | _ -> ()
    done;
    match !failure with
    | Some message -> Error message
    | None -> Ok { bindings = List.rev !bindings; blocks = List.rev !blocks }

(* {1 Lowering} *)

exception Refuse of string

let refuse message = raise_notrace (Refuse message)

type classification =
  | Type_like
  | Function_def of { arity : int; mask : bool array }
  | Selector of {
      arity : int;
      mask : bool array;
      scrutinee : int;
      on_false : int;
      on_true : int;
    }
  | Builtin_op of { arity : int; mask : bool array; op : primitive }
  | Constructor_def of { arity : int; mask : bool array; shape : shape }
  | Proof of { arity : int; refl : int }
  | Foreign_def of string
  | Erased_def

type context = {
  checked : Check.t;
  natural : (int * int) option;
  boolean : (int * int) option;
  foreign : (string, string) Hashtbl.t;
  classes : (int, classification) Hashtbl.t;
  queued : (int, unit) Hashtbl.t;
  mutable queue : int list;
  mutable trusted : string list;
  mutable fresh : int;
  mutable fuel : int;
  proofs : (int, bool) Hashtbl.t;
  inspected : (int, unit) Hashtbl.t;
      (** Datatypes whose values the lowered code splits or projects. *)
  uninspected : (int, unit) Hashtbl.t;
      (** Datatypes that the first pass never inspected, erased in the second. *)
  consulted : (int, unit) Hashtbl.t;
      (** Datatypes whose erasure the pass looked up in [uninspected]. *)
}

let fresh ctx =
  let local = ctx.fresh in
  ctx.fresh <- local + 1;
  local

let spend ctx =
  ctx.fuel <- ctx.fuel - 1;
  if ctx.fuel < 0 then refuse "the lowering budget is exhausted"

let name ctx id = Check.Hir.global_name ctx.checked id

let definition ctx id =
  if id < 0 || id >= Check.Hir.global_count ctx.checked then
    refuse "a reference outside the checked arena";
  Check.Hir.compiled_definition ctx.checked id

let short_name full =
  match String.rindex_opt full '.' with
  | Some at when at + 1 < String.length full ->
      String.sub full (at + 1) (String.length full - at - 1)
  | _ -> full

let rec ends_in_prop = function
  | Core.Sort (Core.Proposition _ | Core.Proposition_omega _) -> true
  | Core.Pi (_, _, codomain) -> ends_in_prop codomain
  | _ -> false

let rec ends_in_sort = function
  | Core.Sort _ -> true
  | Core.Pi (_, _, codomain) -> ends_in_sort codomain
  | _ -> false

(* A domain whose inhabitants are types or levels. *)
let type_domain = function
  | Core.Def id when id = Core.level_type -> true
  | domain -> ends_in_sort domain

let rec drop_binders count = function
  | Core.Pi (_, _, codomain) when count > 0 -> drop_binders (count - 1) codomain
  | type_ -> type_

let rec type_head = function
  | Core.App (fn, _) -> type_head fn
  | Core.Def id -> Some id
  | _ -> None

(* A type whose values carry no information: a datatype or record with at
   most one constructor whose fields are all erasable, such as [_≡_], [⊤]
   and [⊥], or a function type into one, such as [¬ A]. A value of such a
   type can only be matched by its single constructor or refuted, so it is
   never computed. A datatype met again while deciding is assumed erasable:
   a single-constructor type built only from itself, such as [Acc], carries
   no information either. *)
let rec proof_type ctx type_ =
  match type_ with
  | Core.Pi (_, _, codomain) -> proof_type ctx codomain
  | _ -> (
      match type_head type_ with
      | None -> false
      | Some id -> (
          match Hashtbl.find_opt ctx.proofs id with
          | Some known -> known
          | None ->
              Hashtbl.replace ctx.proofs id true;
              let known = proof_datatype ctx id in
              Hashtbl.replace ctx.proofs id known;
              known))

and proof_datatype ctx id =
  let builtin =
    (match ctx.natural with
    | Some (zero, _) -> datatype_of ctx zero = id
    | None -> false)
    ||
    match ctx.boolean with
    | Some (false_, _) -> datatype_of ctx false_ = id
    | None -> false
  in
  (not builtin)
  && (uninspected ctx id
     ||
     match Check.Hir.compiled_definition ctx.checked id with
     (* A datatype in Prop: its values are definitionally irrelevant. *)
     | type_, Core.Datatype _ when ends_in_prop type_ -> true
     | _ -> (
         false
         ||
         match Check.Hir.compiled_definition ctx.checked id with
         | type_, Core.Function { tree = Some tree; _ } when ends_in_sort type_
           ->
             (* A type defined by a function, such as [¬ A = A → ⊥], is a proof
         type when every clause gives one. *)
             let rec leaves = function
               | Core.Body body -> proof_type ctx body
               | Core.Bind rest | Core.Bound (_, rest) -> leaves rest
               | Core.Split { branches; _ } ->
                   Iarray.for_all
                     (function
                       | None -> true | Some (_, subtree) -> leaves subtree)
                     branches
               | Core.Split_literal { cases; fallback; _ } ->
                   leaves fallback
                   && Iarray.for_all (fun (_, subtree) -> leaves subtree) cases
               | Core.Unreachable -> true
               | Core.Copattern _ -> false
             in
             leaves tree
         | _, Core.Datatype info when info.defined -> (
             match info.constructors with
             | [||] -> true
             | [| constructor |] -> (
                 match
                   Check.Hir.compiled_definition ctx.checked constructor
                 with
                 | type_, Core.Constructor c ->
                     let rec fields index type_ =
                       index >= c.fields
                       ||
                       match type_ with
                       | Core.Pi (binder, domain, codomain) ->
                           let irrelevant =
                             index < Array.length info.irrelevant
                             && info.irrelevant.(index)
                           in
                           (irrelevant || erasable ctx binder domain)
                           && fields (index + 1) codomain
                       | _ -> false
                     in
                     fields 0 (drop_binders c.parameters type_)
                 | _ -> false)
             | _ -> false)
         | _ -> false))

(* A datatype as its constructors name it: a module application copies a
   datatype under a new name whose constructors keep the original. *)
and canonical ctx id =
  match Check.Hir.compiled_definition ctx.checked id with
  | _, Core.Datatype { constructors = [||]; _ } -> id
  | _, Core.Datatype info -> datatype_of ctx info.constructors.(0)
  | _ -> id

and uninspected ctx id =
  let id = canonical ctx id in
  Hashtbl.replace ctx.consulted id ();
  Hashtbl.mem ctx.uninspected id

and datatype_of ctx constructor =
  match Check.Hir.compiled_definition ctx.checked constructor with
  | _, Core.Constructor info -> info.datatype
  | _ -> -1

(* A domain the elaborator left as a solved metavariable, such as the type
   of a generalized variable, by its solution. Only the shape matters here, so
   an applied solution's lambdas are dropped without substituting. *)
and solved ctx term =
  match term with
  | Core.Meta meta -> (
      match Check.Hir.meta_term ctx.checked meta with
      | Some solution -> solved ctx solution
      | None -> term)
  | Core.App (fn, _) -> (
      match solved ctx fn with
      | Core.Lam (_, body) -> solved ctx body
      | _ -> term)
  | _ -> term

and erasable ctx (binder : Core.binder) domain =
  let domain = solved ctx domain in
  binder.erased || binder.irrelevant || type_domain domain
  || proof_type ctx domain

(* A point-free definition gets its argument count and mask from its type.
   Follow visible, closed aliases to that telescope. Applied unary aliases
   can also close over their domain and result types. *)
let pointfree_telescope ctx type_ tree =
  match (type_, tree) with
  | (Core.Def _ | Core.App _), Core.Body _ ->
      let rec expose remaining = function
        | Core.Pi _ as telescope -> telescope
        | Core.Def alias when remaining > 0 -> (
            match Check.Hir.definition ctx.checked alias with
            | _, Core.Function { tree = Some (Core.Body body); _ }
              when not (Check.Hir.rewrites ctx.checked alias) ->
                spend ctx;
                expose (remaining - 1) body
            | _ -> type_)
        | Core.App _ as applied when remaining > 0 -> (
            spend ctx;
            let steps = min remaining ctx.fuel in
            match Check.Hir.pi_type ctx.checked ~steps applied with
            | Ok (Some (binder, Core.VDef (domain, []), Core.VDef (result, [])))
              ->
                (* Elaboration metadata can refer to the alias environment. *)
                let binder =
                  {
                    binder with
                    Core.tactic = None;
                    transport_levels = Core.Unknown_levels;
                  }
                in
                Core.Pi (binder, Core.Def domain, Core.Def result)
            | Ok _ | Error `Exhausted -> type_)
        | _ -> type_
      in
      expose 1024 type_
  | _ -> type_

(* Erasure of the first [count] binders of a type telescope. Binders that the
   telescope does not show syntactically are kept. *)
let telescope_mask ctx count type_ =
  let mask = Array.make count false in
  let rec walk index = function
    | Core.Pi (binder, domain, codomain) when index < count ->
        mask.(index) <- erasable ctx binder domain;
        walk (index + 1) codomain
    | _ -> ()
  in
  walk 0 type_;
  mask

let rec pi_count = function
  | Core.Pi (_, _, codomain) -> 1 + pi_count codomain
  | _ -> 0

(* The most arguments any path of a case tree binds. A path that binds fewer
   applies its body to the remaining parameters. *)
let tree_arity tree =
  let rec arity = function
    | Core.Bind rest -> 1 + arity rest
    | Core.Bound (_, rest) -> arity rest
    | Core.Split { branches; _ } ->
        Iarray.fold_left
          (fun found branch ->
            match branch with
            | None -> found
            | Some (_, subtree) -> max found (arity subtree))
          0 branches
    | Core.Split_literal { cases; fallback; _ } ->
        Iarray.fold_left
          (fun found (_, subtree) -> max found (arity subtree))
          (arity fallback) cases
    | Core.Body _ | Core.Copattern _ | Core.Unreachable -> 0
  in
  arity tree

let natural_datatype ctx id =
  match ctx.natural with
  | Some (zero, _) -> (
      match definition ctx zero with
      | _, Core.Constructor info -> info.datatype = id
      | _ -> false)
  | None -> false

let boolean_datatype ctx id =
  match ctx.boolean with
  | Some (false_, _) -> (
      match definition ctx false_ with
      | _, Core.Constructor info -> info.datatype = id
      | _ -> false)
  | None -> false

let datatype_info ctx id =
  match definition ctx id with
  | _, Core.Datatype info -> info
  | _ -> refuse (name ctx id ^ " is not a datatype")

(* The property names of a record's retained fields, by field ordinal. *)
let record_fields ctx data =
  let info = datatype_info ctx data in
  let constructor =
    if Array.length info.constructors = 1 then info.constructors.(0)
    else refuse ("record " ^ name ctx data ^ " has no constructor")
  in
  let type_, fields =
    match definition ctx constructor with
    | type_, Core.Constructor c -> (drop_binders c.parameters type_, c.fields)
    | _ -> refuse "record constructor"
  in
  let mask = telescope_mask ctx fields type_ in
  Array.init fields (fun field ->
      let irrelevant =
        field < Array.length info.irrelevant && info.irrelevant.(field)
      in
      if mask.(field) || irrelevant || field >= Array.length info.projections
      then None
      else Some (short_name (name ctx info.projections.(field))))

let retained names =
  Array.of_list (List.filter_map Fun.id (Array.to_list names))

let constructor_class ctx id (info : Core.constructor) type_ =
  let fields = info.fields in
  let field_type = drop_binders info.parameters type_ in
  let mask = telescope_mask ctx fields field_type in
  let data = datatype_info ctx info.datatype in
  if Check.Hir.rewrites ctx.checked id then
    refuse (name ctx id ^ " has active rewrite rules");
  let shape =
    match (ctx.natural, ctx.boolean) with
    | Some (zero, _), _ when id = zero -> Natural_zero
    | Some (_, suc), _ when id = suc -> Natural_suc
    | _, Some (false_, _) when id = false_ -> Boolean_constructor false
    | _, Some (_, true_) when id = true_ -> Boolean_constructor true
    | _ ->
        if data.record then (
          let names = record_fields ctx info.datatype in
          Array.iteri
            (fun field name -> if name = None then mask.(field) <- true)
            names;
          Record { datatype = info.datatype; names = retained names })
        else
          let kept =
            Array.fold_left (fun n e -> if e then n else n + 1) 0 mask
          in
          Tagged { datatype = info.datatype; tag = info.ordinal; fields = kept }
  in
  Constructor_def { arity = fields; mask; shape }

let constructor_tag ctx id =
  match definition ctx id with
  | _, Core.Constructor info -> info.ordinal
  | _ -> refuse (name ctx id ^ " is not a constructor")

let primitive_class ctx id type_ (primitive : Core.primitive) =
  let arity = pi_count type_ in
  let op op = Builtin_op { arity; mask = telescope_mask ctx arity type_; op } in
  match primitive with
  | Core.Level_type | Core.Level_zero | Core.Level_suc | Core.Level_max
  | Core.Text_type _ | Core.Word_type | Core.Interval_type ->
      Type_like
  | Core.Strict Core.Force -> op Force
  | Core.Strict (Core.Force_lemma refl) -> Proof { arity; refl }
  | Core.Erase_equality refl | Core.Conversion_injective (_, refl) ->
      Proof { arity; refl }
  | Core.Text_operation operation -> (
      match operation with
      | Core.Char_to_nat -> op Char_to_nat
      | Core.Nat_to_char -> op Nat_to_char
      | Core.Char_equal -> op Char_equal
      | Core.Char_property property ->
          op
            (Char_property
               (match property with
               | Core.Lower -> "isLower"
               | Core.Digit -> "isDigit"
               | Core.Alpha -> "isAlpha"
               | Core.Space -> "isSpace"
               | Core.Ascii -> "isAscii"
               | Core.Latin1 -> "isLatin1"
               | Core.Print -> "isPrint"
               | Core.Hex_digit -> "isHexDigit"))
      | Core.Char_upper -> op Char_upper
      | Core.Char_lower -> op Char_lower
      | Core.Show_char -> op Show_char
      | Core.Show_string -> op Show_string
      | Core.String_to_list { nil; cons } ->
          op
            (String_to_list
               {
                 nil = constructor_tag ctx nil;
                 cons = constructor_tag ctx cons;
               })
      | Core.String_from_list { nil; cons } ->
          (* The primitive reads the list, so its datatype is inspected. *)
          Hashtbl.replace ctx.inspected (canonical ctx (datatype_of ctx nil)) ();
          op
            (String_from_list
               {
                 nil = constructor_tag ctx nil;
                 cons = constructor_tag ctx cons;
               })
      | Core.String_uncons { nothing; just; pair } ->
          let pair_data =
            match definition ctx pair with
            | _, Core.Constructor info -> info.datatype
            | _ -> refuse "string pair constructor"
          in
          op
            (String_uncons
               {
                 nothing = constructor_tag ctx nothing;
                 just = constructor_tag ctx just;
                 pair = retained (record_fields ctx pair_data);
               })
      | Core.String_append -> op String_append
      | Core.String_equal -> op String_equal
      | Core.Show_nat -> op Show_nat
      | Core.Show_int { positive; _ } ->
          Hashtbl.replace ctx.inspected
            (canonical ctx (datatype_of ctx positive))
            ();
          op (Show_int { positive = constructor_tag ctx positive }))
  | Core.Word_operation Core.Word_to_nat -> op Word_to_nat
  | Core.Word_operation Core.Word_from_nat -> op Word_from_nat
  | Core.Float_operation operation -> (
      match operation with
      | Core.Float_equal -> op Float_equal
      | Core.Float_less -> op Float_less
      | Core.Float_le -> op Float_le
      | Core.Float_infinite -> op Float_infinite
      | Core.Float_nan -> op Float_nan
      | Core.Float_negative_zero -> op Float_negative_zero
      | Core.Float_safe_integer -> op Float_safe_integer
      | Core.Float_add -> op Float_add
      | Core.Float_sub -> op Float_sub
      | Core.Float_mul -> op Float_mul
      | Core.Float_div -> op Float_div
      | Core.Float_negate -> op Float_negate
      | Core.Float_sqrt -> op Float_sqrt
      | Core.Float_from_nat -> op Float_from_nat
      | _ -> refuse ("the Float primitive " ^ name ctx id ^ " is not compiled"))
  | _ -> refuse ("the primitive " ^ name ctx id ^ " is not compiled")

let builtin_op = function
  | Core.Nat_plus -> Nat_add
  | Core.Nat_minus -> Nat_sub
  | Core.Nat_times -> Nat_mul
  | Core.Nat_equal -> Nat_equal
  | Core.Nat_less -> Nat_less
  | Core.Nat_div_helper -> Nat_div_helper
  | Core.Nat_mod_helper -> Nat_mod_helper

(* A function that splits a Boolean argument and returns one of its other
   arguments, such as [if_then_else_]. Evaluating both of those arguments
   first, as a strict call would, can repeat the work of every recursive call
   inside them, so a saturated call selects one lazily instead. Returns the
   positions of the scrutinee and of the arguments chosen by [false] and
   [true]. *)
let boolean_selector ctx ~arity tree =
  let rec binds count = function
    | Core.Bind rest -> binds (count + 1) rest
    | rest -> (count, rest)
  in
  (* A branch may bind the remaining arguments before returning one; the
     split has no fields, so the environment then holds every argument. *)
  let chosen = function
    | Some (0, subtree) -> (
        match binds 0 subtree with
        | _, Core.Body (Core.Var index) when index < arity ->
            Some (arity - 1 - index)
        | _ -> None)
    | _ -> None
  in
  match (binds 0 tree, ctx.boolean) with
  | ( (count, Core.Split { slot; data; branches = [: first; second :]; _ }),
      Some (false_, _) )
    when slot < count && boolean_datatype ctx data -> (
      let total branch =
        match branch with
        | Some (0, subtree) -> count + fst (binds 0 subtree)
        | _ -> -1
      in
      match (chosen first, chosen second) with
      | Some i, Some j when total first = arity && total second = arity ->
          if constructor_tag ctx false_ = 0 then Some (slot, i, j)
          else Some (slot, j, i)
      | _ -> None)
  | _ -> None

let classify ctx id =
  match Hashtbl.find_opt ctx.classes id with
  | Some found -> found
  | None ->
      let found =
        if id = Core.erased then Erased_def
        else
          let type_, def = definition ctx id in
          let full = name ctx id in
          match def with
          | Core.Datatype _ -> Type_like
          | _ when ends_in_sort type_ -> Type_like
          | (Core.Function _ | Core.Axiom | Core.Primitive _)
            when proof_type ctx type_ ->
              Type_like
          | Core.Constructor info -> constructor_class ctx id info type_
          | Core.Primitive primitive -> primitive_class ctx id type_ primitive
          | Core.Function { builtin = Some builtin; tree; _ } ->
              let arity =
                match tree with Some tree -> tree_arity tree | None -> 2
              in
              Builtin_op
                {
                  arity;
                  mask = telescope_mask ctx arity type_;
                  op = builtin_op builtin;
                }
          | Core.Function { tree = Some tree; _ } -> (
              if Check.Hir.rewrites ctx.checked id then
                refuse (full ^ " has active rewrite rules");
              (* Eta-expand to the type's arity, so an alias such as
                 [_++_ = primStringAppend] is a function of two arguments. *)
              let type_ = pointfree_telescope ctx type_ tree in
              let arity = max (tree_arity tree) (pi_count type_) in
              let mask = telescope_mask ctx arity type_ in
              match boolean_selector ctx ~arity tree with
              | Some (scrutinee, on_false, on_true) ->
                  Selector { arity; mask; scrutinee; on_false; on_true }
              | None -> Function_def { arity; mask })
          | Core.Function { tree = None; _ } ->
              refuse (full ^ " has no clauses to compile")
          | Core.Axiom -> (
              match Hashtbl.find_opt ctx.foreign full with
              | Some code ->
                  if not (List.mem full ctx.trusted) then
                    ctx.trusted <- full :: ctx.trusted;
                  Foreign_def code
              | None ->
                  refuse
                    ("the postulate " ^ full
                   ^ " has no {-# COMPILE JS #-} binding"))
      in
      Hashtbl.replace ctx.classes id found;
      found

let retained_count mask =
  Array.fold_left (fun n erased -> if erased then n else n + 1) 0 mask

let enqueue ctx id =
  if not (Hashtbl.mem ctx.queued id) then (
    Hashtbl.replace ctx.queued id ();
    ctx.queue <- id :: ctx.queue)

let apply_rest head rest =
  match (head, rest) with
  | _, [] -> head
  | Erased, _ -> Erased
  | Apply (inner, before), _ ->
      Apply (inner, before @ List.map (fun a -> a ()) rest)
  | _ -> Apply (head, List.map (fun a -> a ()) rest)

(* Take [arity] arguments, skipping erased ones, eta-expanding a partial
   application, and apply the result to any further arguments. *)
let saturate ctx ~arity ~mask args build =
  let rec take index args kept =
    if index = arity then apply_rest (build (List.rev kept)) args
    else
      match args with
      | argument :: rest ->
          take (index + 1) rest
            (if mask.(index) then kept else argument () :: kept)
      | [] ->
          let local = fresh ctx in
          Lambda
            ( local,
              take (index + 1) []
                (if mask.(index) then kept else Local local :: kept) )
  in
  take 0 args []

let literal ctx = function
  | Core.Nat n -> Literal (Natural (string_of_int n))
  | Core.Wide_nat n -> Literal (Natural (Natural.to_string n))
  | Core.Text (bytes, start) -> Literal (Text (Core.text_contents bytes start))
  | Core.Character scalar -> Literal (Character scalar)
  | Core.Word { high; low } -> Literal (Word (Core.word_text ~high ~low))
  | Core.Float x -> Literal (Float x)
  | Core.Name _ | Core.Metavariable _ ->
      ignore ctx;
      refuse "reflected names and metavariables are not compiled"

let atomic = function
  | Local _ | Erased | Literal _ | Constant _ | Foreign _ -> true
  | _ -> false

let rec lookup env index =
  match env with
  | value :: rest -> if index = 0 then value else lookup rest (index - 1)
  | [] -> refuse "a variable outside its scope"

let rec lower ctx env term = lower_spine ctx env term []

and lower_spine ctx env term args =
  spend ctx;
  match term with
  | Core.App (fn, argument) ->
      lower_spine ctx env fn ((fun () -> lower ctx env argument) :: args)
  | Core.Var index -> apply_rest (lookup env index) args
  | Core.Lam (_, body) -> (
      match args with
      | argument :: rest ->
          let value = argument () in
          if atomic value then apply_rest (lower ctx (value :: env) body) rest
          else
            let local = fresh ctx in
            apply_rest
              (Apply
                 (Lambda (local, lower ctx (Local local :: env) body), [ value ]))
              rest
      | [] ->
          let local = fresh ctx in
          Lambda (local, lower ctx (Local local :: env) body))
  | Core.Def id -> global ctx id args
  | Core.Con id -> global ctx id args
  | Core.Meta meta -> (
      match Check.Hir.meta_term ctx.checked meta with
      | Some solution -> lower_spine ctx [] solution args
      | None -> refuse "an unsolved metavariable")
  | Core.Lit value -> apply_rest (literal ctx value) args
  | Core.Pi _ | Core.Sort _ -> Erased
  | Core.Proj (record, field, projection) ->
      let value = lower ctx env record in
      apply_rest (project ctx value field projection) args

and project ctx value field projection =
  match value with
  | Erased ->
      (* Projecting an erased record is an inspection too. *)
      (match definition ctx projection with
      | type_, _ -> (
          let rec record_of = function
            | Core.Pi (binder, domain, codomain) ->
                if binder.Core.visibility = Core.Explicit then head domain
                else record_of codomain
            | _ -> None
          and head = function
            | Core.Def id -> Some id
            | Core.App (fn, _) -> head fn
            | _ -> None
          in
          match record_of type_ with
          | Some data -> Hashtbl.replace ctx.inspected (canonical ctx data) ()
          | None -> ()));
      Erased
  | _ -> (
      let data =
        match definition ctx projection with
        | type_, _ -> (
            let rec record_of = function
              | Core.Pi (binder, domain, codomain) ->
                  if binder.Core.visibility = Core.Explicit then head domain
                  else record_of codomain
              | _ -> None
            and head = function
              | Core.Def id -> Some id
              | Core.App (fn, _) -> head fn
              | _ -> None
            in
            match record_of type_ with
            | Some data -> data
            | None -> refuse "projection without a record type")
      in
      Hashtbl.replace ctx.inspected (canonical ctx data) ();
      let names = record_fields ctx data in
      match if field < Array.length names then names.(field) else None with
      | Some name ->
          (* The position counts only the retained fields before it. *)
          let position = ref 0 in
          for earlier = 0 to field - 1 do
            if names.(earlier) <> None then incr position
          done;
          Field (value, !position, name)
      | None -> Erased)

and global ctx id args =
  match classify ctx id with
  | Type_like | Erased_def -> Erased
  | Foreign_def code -> apply_rest (Foreign code) args
  | Selector { arity; scrutinee; on_false; on_true; _ }
    when List.length args >= arity ->
      let nth index = (List.nth args index) () in
      let condition = nth scrutinee in
      let written =
        { condition = scrutinee; if_true = on_true; if_false = on_false }
      in
      let chosen = If (condition, nth on_true, nth on_false, written) in
      apply_rest chosen (List.filteri (fun index _ -> index >= arity) args)
  | Selector { arity; mask; _ } | Function_def { arity; mask } ->
      enqueue ctx id;
      if retained_count mask = 0 then
        saturate ctx ~arity ~mask args (fun _ -> Constant id)
      else saturate ctx ~arity ~mask args (fun kept -> Call (id, kept))
  | Builtin_op { arity; mask; op } ->
      saturate ctx ~arity ~mask args (fun kept -> Primitive (op, kept))
  | Constructor_def { arity; mask; shape } ->
      saturate ctx ~arity ~mask args (fun kept -> Construct (shape, kept))
  | Proof { arity; refl } ->
      let mask = Array.make arity true in
      saturate ctx ~arity ~mask args (fun _ -> global ctx refl [])

(* {2 Case trees} *)

type tree_scope = {
  self : int;
  arity : int;
  mask : bool array;
  parameters : int array;
  mutable loops : bool;
}

let parameter_value scope index =
  if scope.mask.(index) then Erased else Local scope.parameters.(index)

let tail ctx scope env term =
  let rec spine term args =
    match term with
    | Core.App (fn, argument) -> spine fn (argument :: args)
    | Core.Def id when id = scope.self && List.length args = scope.arity ->
        let kept =
          List.filteri (fun index _ -> not scope.mask.(index)) args
          |> List.map (lower ctx env)
        in
        if kept = [] then None
        else (
          scope.loops <- true;
          Some (Again kept))
    | _ -> None
  in
  match spine term [] with
  | Some again -> again
  | None -> Return (lower ctx env term)

let bind_value ctx value rest =
  if atomic value then rest value
  else
    let local = fresh ctx in
    Let (local, value, rest (Local local))

let scrutinee_local env size slot =
  if slot < 0 || slot >= size then
    refuse "a split outside the case tree's scope";
  lookup env (size - 1 - slot)

let count_fields present =
  List.fold_left (fun acc (_, (count, _)) -> acc + count) 0 present

let rec lower_tree ctx scope env size next bound tree =
  spend ctx;
  match tree with
  | Core.Body term when next < scope.arity ->
      let rest =
        List.init (scope.arity - next) (fun offset ->
            let value = parameter_value scope (next + offset) in
            fun () -> value)
      in
      Return (lower_spine ctx env term rest)
  | Core.Body term -> tail ctx scope env term
  | Core.Bind rest ->
      if next >= scope.arity then refuse "a case tree binds too many arguments";
      let value = parameter_value scope next in
      lower_tree ctx scope (value :: env) (size + 1) (next + 1)
        (bound @ [ value ]) rest
  | Core.Bound (term, rest) ->
      bind_value ctx (lower ctx env term) (fun value ->
          lower_tree ctx scope (value :: env) (size + 1) next bound rest)
  | Core.Unreachable -> Unreachable
  | Core.Copattern { record; fields } ->
      let names = record_fields ctx record in
      let values = ref [] and kept = ref [] in
      Iarray.iteri
        (fun field helper ->
          match if field < Array.length names then names.(field) else None with
          | None -> ()
          | Some name ->
              let value =
                if helper = Core.erased then Erased
                else global ctx helper (List.map (fun v () -> v) bound)
              in
              kept := name :: !kept;
              values := value :: !values)
        fields;
      let names = Array.of_list (List.rev !kept) in
      let values = Array.of_list (List.rev !values) in
      let info = datatype_info ctx record in
      if info.eta then
        Return
          (Construct (Record { datatype = record; names }, Array.to_list values))
      else Return (Lazy_record (names, values))
  | Core.Split_literal { slot; cases; fallback } -> (
      match scrutinee_local env size slot with
      | Local scrutinee ->
          let arms =
            Iarray.to_list cases
            |> List.map (fun (value, subtree) ->
                   let value =
                     match literal ctx value with
                     | Literal value -> value
                     | _ -> refuse "literal pattern"
                   in
                   (value, lower_tree ctx scope env size next bound subtree))
          in
          Literal_switch
            {
              scrutinee;
              arms;
              default = lower_tree ctx scope env size next bound fallback;
            }
      | _ -> refuse "a literal split on an erased argument")
  | Core.Split { slot; data; branches; _ } -> (
      let present =
        Iarray.to_list branches
        |> List.mapi (fun ordinal branch -> (ordinal, branch))
        |> List.filter_map (fun (ordinal, branch) ->
               Option.map (fun b -> (ordinal, b)) branch)
      in
      match scrutinee_local env size slot with
      | Erased -> (
          (* Matching an erased value is still an inspection: a datatype
             erased only because nothing inspected it must be kept. *)
          if count_fields present > 0 then
            Hashtbl.replace ctx.inspected (canonical ctx data) ();
          match present with
          | [ (_, (count, subtree)) ] ->
              let rec push count env =
                if count = 0 then env else push (count - 1) (Erased :: env)
              in
              lower_tree ctx scope (push count env) (size + count) next bound
                subtree
          | [] -> Unreachable
          | _ ->
              (* Erasing this datatype was wrong for this program: say so,
                 so that the next pass keeps it. *)
              Hashtbl.replace ctx.inspected (canonical ctx data) ();
              refuse "a split on an erased argument with several branches")
      | Local scrutinee ->
          Hashtbl.replace ctx.inspected (canonical ctx data) ();
          let info = datatype_info ctx data in
          let constructor ordinal =
            if ordinal < Array.length info.constructors then
              info.constructors.(ordinal)
            else refuse "a branch without a constructor"
          in
          let kind =
            if natural_datatype ctx data then Natural_switch
            else if boolean_datatype ctx data then Boolean_switch
            else if info.record then Record_split
            else Tagged_switch
          in
          let arm (ordinal, (count, subtree)) =
            let id = constructor ordinal in
            let tag, field_names =
              match kind with
              | Natural_switch ->
                  let suc =
                    match ctx.natural with Some (_, s) -> s | None -> -1
                  in
                  if id = suc then (1, [| Some "pred" |]) else (0, [||])
              | Boolean_switch ->
                  let true_ =
                    match ctx.boolean with Some (_, t) -> t | None -> -1
                  in
                  ((if id = true_ then 1 else 0), [||])
              | Record_split -> (0, record_fields ctx data)
              | Tagged_switch -> (
                  match classify ctx id with
                  | Constructor_def { mask; _ } ->
                      let next = ref 0 in
                      ( ordinal,
                        Array.map
                          (fun erased ->
                            if erased then None
                            else
                              let field = "f" ^ string_of_int !next in
                              incr next;
                              Some field)
                          mask )
                  | _ -> refuse "a constructor branch")
            in
            if Array.length field_names <> count then
              refuse
                ("a branch of " ^ name ctx id
               ^ " binds an unexpected field count");
            let binds = ref [] in
            let env =
              Array.fold_left
                (fun env field ->
                  match field with
                  | None -> Erased :: env
                  | Some field ->
                      let local = fresh ctx in
                      binds := (local, field) :: !binds;
                      Local local :: env)
                env field_names
            in
            {
              tag;
              binds = List.rev !binds;
              body = lower_tree ctx scope env (size + count) next bound subtree;
            }
          in
          let arms = List.map arm present in
          let complete = List.length present = Array.length info.constructors in
          Switch
            {
              scrutinee;
              datatype = data;
              kind;
              arms;
              default = (if complete then None else Some Unreachable);
            }
      | _ -> refuse "a split on a computed value")

let lower_definition ctx id =
  match classify ctx id with
  | Function_def { arity; mask } | Selector { arity; mask; _ } -> (
      match definition ctx id with
      | _, Core.Function { tree = Some tree; _ } ->
          let parameters = Array.init arity (fun _ -> fresh ctx) in
          let scope = { self = id; arity; mask; parameters; loops = false } in
          let body = lower_tree ctx scope [] 0 0 [] tree in
          {
            id;
            agda_name = name ctx id;
            parameters =
              Array.to_list parameters
              |> List.filteri (fun index _ -> not mask.(index));
            body;
            loops = scope.loops;
          }
      | _ -> refuse (name ctx id ^ " has no clauses to compile"))
  | _ -> refuse (name ctx id ^ " is not a function")

(* {2 Types for declarations} *)

let builtin_type ctx id =
  if natural_datatype ctx id then Some Ty_natural
  else if boolean_datatype ctx id then Some Ty_boolean
  else
    match definition ctx id with
    | _, Core.Primitive (Core.Text_type Core.String_type) -> Some Ty_string
    | _, Core.Primitive (Core.Text_type Core.Character_type) ->
        Some Ty_character
    | _, Core.Primitive Core.Word_type -> Some Ty_word
    | _ -> (
        match name ctx id with
        | "Agda.Builtin.String.String" -> Some Ty_string
        | "Agda.Builtin.Char.Char" -> Some Ty_character
        | "Agda.Builtin.Word.Word64" -> Some Ty_word
        | "Agda.Builtin.Float.Float" -> Some Ty_float
        | _ -> None)

(* Which datatype parameters are types, the generic parameters of its
   declaration. *)
let generic_parameters ctx data =
  let type_, info =
    match definition ctx data with
    | type_, Core.Datatype info -> (type_, info)
    | _ -> refuse "datatype"
  in
  let rec walk index acc = function
    | Core.Pi (binder, domain, codomain) when index < info.parameters ->
        let generic =
          if ends_in_sort domain then
            Some
              (if binder.Core.name = "" || binder.name = "_" then
                 "T" ^ string_of_int index
               else binder.name)
          else None
        in
        walk (index + 1) (generic :: acc) codomain
    | _ -> List.rev acc
  in
  walk 0 [] type_

let rec ty_of ctx env term =
  let rec spine term args =
    match term with
    | Core.App (fn, argument) -> spine fn (argument :: args)
    | Core.Var index -> (
        match List.nth_opt env index with Some ty -> ty | None -> Ty_unknown)
    | Core.Def id -> (
        match builtin_type ctx id with
        | Some ty -> ty
        | None -> (
            match definition ctx id with
            | _, Core.Datatype _ ->
                let generics = generic_parameters ctx id in
                let args =
                  List.filteri
                    (fun index _ ->
                      match List.nth_opt generics index with
                      | Some (Some _) -> true
                      | _ -> false)
                    args
                  |> List.map (ty_of ctx env)
                in
                Ty_data (id, args)
            | _, Core.Function { tree = Some tree; _ } -> (
                (* Unfold a type alias such as [A × B = Σ A (λ _ → B)]. *)
                spend ctx;
                let rec binds count = function
                  | Core.Bind rest -> binds (count + 1) rest
                  | Core.Body body when count = List.length args -> Some body
                  | _ -> None
                in
                match binds 0 tree with
                | Some body ->
                    ty_of ctx (List.rev_map (ty_of ctx env) args) body
                | None -> Ty_unknown)
            | _ -> Ty_unknown))
    | Core.Lam (_, body) when args = [] -> ty_of ctx (Ty_unknown :: env) body
    | Core.Pi (binder, domain, codomain) when args = [] ->
        let argument =
          if erasable ctx binder domain then Ty_unknown
          else ty_of ctx env domain
        in
        Ty_closure (argument, ty_of ctx (Ty_unknown :: env) codomain)
    | _ -> Ty_unknown
  in
  match spine term [] with ty -> ty | exception Refuse _ -> Ty_unknown

let generic_name used name =
  let base =
    if name = "" || name = "_" then "T"
    else
      String.map
        (fun c ->
          match c with
          | 'A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '_' -> c
          | _ -> '_')
        name
  in
  let base = match base.[0] with '0' .. '9' -> "T" ^ base | _ -> base in
  let rec pick n =
    let candidate = if n = 0 then base else base ^ string_of_int n in
    if List.mem candidate !used then pick (n + 1)
    else (
      used := candidate :: !used;
      candidate)
  in
  pick 0

(* The declaration type of a function over its first [arity] binders. *)
let export_type ctx ~arity ~mask type_ =
  let used = ref [] in
  let rec walk index env params type_ =
    if index = arity then
      let result = ty_of ctx env type_ in
      (List.rev params, result)
    else
      match type_ with
      | Core.Pi (binder, domain, codomain) ->
          if mask.(index) then
            let ty =
              if ends_in_sort domain then
                Ty_variable (generic_name used binder.Core.name)
              else Ty_unknown
            in
            walk (index + 1) (ty :: env) params codomain
          else
            walk (index + 1) (Ty_unknown :: env)
              (ty_of ctx env domain :: params)
              codomain
      | _ ->
          (* Arguments the telescope does not show, such as those of a type
             alias, are kept and unknown. *)
          let rest =
            List.init (arity - index) (fun offset ->
                if mask.(index + offset) then None else Some Ty_unknown)
            |> List.filter_map Fun.id
          in
          (List.rev_append params rest, Ty_unknown)
  in
  let params, result = walk 0 [] [] type_ in
  let generic = List.rev !used in
  if retained_count mask = 0 then (result, generic)
  else (Ty_function (params, result), generic)

let datatype_declaration ctx data =
  let info = datatype_info ctx data in
  let generics = generic_parameters ctx data in
  let names = List.filter_map Fun.id generics in
  let constructors =
    Array.to_list info.constructors
    |> List.filter_map (fun id ->
           match (classify ctx id, definition ctx id) with
           | Constructor_def { arity; mask; shape }, (type_, Core.Constructor c)
             ->
               let rec params index env type_ =
                 match type_ with
                 | Core.Pi (_, _, codomain) when index < c.parameters ->
                     let ty =
                       match List.nth_opt generics index with
                       | Some (Some name) -> Ty_variable name
                       | _ -> Ty_unknown
                     in
                     params (index + 1) (ty :: env) codomain
                 | _ -> (env, type_)
               in
               let env, fields = params 0 [] type_ in
               let rec field index env acc type_ =
                 if index = arity then List.rev acc
                 else
                   match type_ with
                   | Core.Pi (_, domain, codomain) ->
                       let acc =
                         if mask.(index) then acc
                         else ty_of ctx env domain :: acc
                       in
                       field (index + 1) (Ty_unknown :: env) acc codomain
                   | _ -> List.rev acc
               in
               Some (short_name (name ctx id), shape, field 0 env [] fields)
           | _ -> None
           | exception Refuse _ -> None)
  in
  { data_id = data; data_name = name ctx data; generics = names; constructors }

let rec referenced acc = function
  | Ty_data (id, args) -> List.fold_left referenced (id :: acc) args
  | Ty_function (params, result) ->
      List.fold_left referenced (referenced acc result) params
  | Ty_closure (a, b) -> referenced (referenced acc a) b
  | _ -> acc

let collect_datatypes ctx exports =
  let seen = Hashtbl.create 16 in
  let found = ref [] in
  let rec visit id =
    if not (Hashtbl.mem seen id) then (
      Hashtbl.replace seen id ();
      match datatype_declaration ctx id with
      | declaration ->
          found := declaration :: !found;
          List.iter
            (fun (_, _, fields) ->
              List.iter (fun ty -> List.iter visit (referenced [] ty)) fields)
            declaration.constructors
      | exception Refuse _ -> ())
  in
  List.iter (fun export -> List.iter visit (referenced [] export.ty)) exports;
  List.sort (fun a b -> compare a.data_id b.data_id) !found

(* {2 Programs} *)

(* The elaborator names a with-function [f-with-n]. *)
let generated name =
  match String.rindex_opt name '-' with
  | Some at when at >= 5 && at + 1 < String.length name ->
      String.sub name (at - 5) 5 = "-with"
      && String.for_all
           (function '0' .. '9' -> true | _ -> false)
           (String.sub name (at + 1) (String.length name - at - 1))
  | _ -> false

let top_level ~module_name full =
  let prefix = module_name ^ "." in
  String.starts_with ~prefix full
  &&
  let rest =
    String.sub full (String.length prefix)
      (String.length full - String.length prefix)
  in
  rest <> "" && (not (String.contains rest '.')) && not (generated rest)

let top_level_names checked ~module_name =
  let prefix = String.length module_name + 1 in
  List.init
    (Check.Hir.global_count checked - Check.Hir.first_definition)
    (fun index ->
      Check.Hir.global_name checked (index + Check.Hir.first_definition))
  |> List.filter (top_level ~module_name)
  |> List.map (fun full -> String.sub full prefix (String.length full - prefix))
  |> List.sort_uniq String.compare

let context checked foreign =
  let table = Hashtbl.create 16 in
  List.iter
    (fun ({ agda_name; code } : binding) ->
      Hashtbl.replace table agda_name code)
    foreign.bindings;
  {
    checked;
    natural = Check.Hir.natural_constructors checked;
    boolean = Check.Hir.boolean_constructors checked;
    foreign = table;
    classes = Hashtbl.create 64;
    queued = Hashtbl.create 64;
    queue = [];
    trusted = [];
    fresh = 0;
    fuel = 4_000_000;
    proofs = Hashtbl.create 16;
    inspected = Hashtbl.create 64;
    uninspected = Hashtbl.create 1;
    consulted = Hashtbl.create 16;
  }

let closed_value checked term =
  let ctx = context checked no_foreign in
  match lower ctx [] term with
  | value ->
      if ctx.queue = [] then Ok value else Error "the value calls a definition"
  | exception Refuse message -> Error message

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

let rec unknown_in = function
  | Ty_unknown -> true
  | Ty_data (_, args) -> List.exists unknown_in args
  | Ty_function (params, result) -> List.exists unknown_in (result :: params)
  | Ty_closure (a, b) -> unknown_in a || unknown_in b
  | Ty_natural | Ty_boolean | Ty_string | Ty_character | Ty_float | Ty_word
  | Ty_variable _ ->
      false

let lower_once ?roots ~foreign ctx checked ~module_name =
  try
    if Check.Hir.rewriting_active checked then
      refuse "the module has active rewrite rules";
    List.iter
      (fun ({ agda_name; _ } : binding) ->
        let found = ref false in
        for id = 0 to Check.Hir.global_count checked - 1 do
          if String.equal (name ctx id) agda_name then
            match definition ctx id with
            | _, Core.Axiom -> found := true
            | _ ->
                refuse ("COMPILE JS may bind only a postulate, not " ^ agda_name)
        done;
        if not !found then refuse ("COMPILE JS names no postulate " ^ agda_name))
      foreign.bindings;
    let candidates =
      List.init
        (Check.Hir.global_count checked - Check.Hir.first_definition)
        (fun index -> index + Check.Hir.first_definition)
      |> List.filter (fun id -> top_level ~module_name (name ctx id))
    in
    let selected =
      match roots with
      | None -> candidates
      | Some roots ->
          List.map
            (fun root ->
              let full = module_name ^ "." ^ root in
              match
                List.find_opt
                  (fun id -> String.equal (name ctx id) full)
                  candidates
              with
              | Some id -> id
              | None -> refuse ("no top-level definition named " ^ root))
            roots
    in
    let exports =
      List.filter_map
        (fun id ->
          match classify ctx id with
          (* A function whose arguments are all erased runs when the
             module is imported, so one that only refutes an absurd
             argument, such as [⊥-elim], is not exported. *)
          | (Function_def { arity; mask } | Selector { arity; mask; _ })
            when arity > 0 && retained_count mask = 0 ->
              None
          | Function_def { arity; mask } | Selector { arity; mask; _ } ->
              enqueue ctx id;
              let type_, declared = definition ctx id in
              let type_ =
                match declared with
                | Core.Function { tree = Some tree; _ } ->
                    pointfree_telescope ctx type_ tree
                | _ -> type_
              in
              let ty, generic = export_type ctx ~arity ~mask type_ in
              Some { name = short_name (name ctx id); target = id; ty; generic }
          | _ -> None)
        selected
    in
    let lowered = Hashtbl.create 64 in
    let rec drain () =
      match ctx.queue with
      | [] -> ()
      | id :: rest ->
          ctx.queue <- rest;
          if not (Hashtbl.mem lowered id) then
            Hashtbl.replace lowered id (lower_definition ctx id);
          drain ()
    in
    drain ();
    let definitions =
      Hashtbl.fold (fun _ definition acc -> definition :: acc) lowered []
      |> List.sort (fun a b -> compare a.id b.id)
    in
    Ok
      {
        definitions;
        exports;
        datatypes = collect_datatypes ctx exports;
        blocks = foreign.blocks;
        trusted = List.sort String.compare ctx.trusted;
      }
  with
  | Refuse message -> Error message
  | Core.Resource_exhausted _ ->
      Error "the checker's budget ran out while lowering"

(* A whole program can erase the values of a datatype it never inspects:
   no split and no projection reads one, so no result depends on which value
   it is. Start by erasing every datatype except those an export's type names,
   whose values JavaScript reads, lower, and keep each erased datatype that the
   lowered code inspects after all; repeat until nothing changes. Proofs that
   only inspect each other, such as the cases of [≤-trans], vanish together.
   A program with foreign bindings keeps everything, since foreign code may
   inspect any value. Values of a datatype in Prop are always erased. *)
let lower ?roots ?(foreign = no_foreign) checked ~module_name =
  let first = context checked foreign in
  match lower_once ?roots ~foreign first checked ~module_name with
  | Error _ as error -> error
  | Ok program when program.trusted <> [] -> Ok program
  (* JavaScript may read any value an export returns or takes. When an
     export's type is not fully known, as for a component behind a type
     alias, its datatypes cannot be listed, so nothing more is erased. *)
  | Ok program
    when List.exists
           (fun (export : export) -> unknown_in export.ty)
           program.exports ->
      Ok program
  | Ok program ->
      let exported = Hashtbl.create 16 in
      List.iter
        (fun data -> Hashtbl.replace exported (canonical first data.data_id) ())
        program.datatypes;
      let erased = Hashtbl.create 64 in
      for
        id = Check.Hir.first_definition to Check.Hir.global_count checked - 1
      do
        match Check.Hir.compiled_definition checked id with
        | _, Core.Datatype info
          when info.defined && not (Hashtbl.mem exported (canonical first id))
          ->
            Hashtbl.replace erased (canonical first id) ()
        | _ -> ()
      done;
      let rec iterate rounds =
        let ctx = context checked foreign in
        Hashtbl.iter (fun id () -> Hashtbl.replace ctx.uninspected id ()) erased;
        let result = lower_once ?roots ~foreign ctx checked ~module_name in
        let kept =
          Hashtbl.fold
            (fun id () acc ->
              if Hashtbl.mem ctx.inspected id then id :: acc else acc)
            erased []
        in
        match kept with
        | [] -> result
        | _ when rounds = 0 -> Ok program
        | _ ->
            List.iter (Hashtbl.remove erased) kept;
            iterate (rounds - 1)
      in
      (* A pass differs from the first only where it looks up a datatype it
         erases. When the first pass looked up none of them, every later
         pass repeats it, so its program is the result. *)
      let consulted id () found = found || Hashtbl.mem first.consulted id in
      if Hashtbl.fold consulted erased false then iterate 64 else Ok program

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
