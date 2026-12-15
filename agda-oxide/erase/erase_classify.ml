module Ir = Erase_ir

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
  | Builtin_op of { arity : int; mask : bool array; op : Ir.primitive }
  | Constructor_def of { arity : int; mask : bool array; shape : Ir.shape }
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
  | Term.Sort (Term.Proposition _ | Term.Proposition_omega _) -> true
  | Term.Pi (_, _, codomain) -> ends_in_prop codomain
  | _ -> false

let rec ends_in_sort = function
  | Term.Sort _ -> true
  | Term.Pi (_, _, codomain) -> ends_in_sort codomain
  | _ -> false

(* A domain whose inhabitants are types or levels. *)
let type_domain = function
  | Term.Def id when id = Term.level_type -> true
  | domain -> ends_in_sort domain

let rec drop_binders count = function
  | Term.Pi (_, _, codomain) when count > 0 -> drop_binders (count - 1) codomain
  | type_ -> type_

let rec type_head = function
  | Term.App (fn, _) -> type_head fn
  | Term.Def id -> Some id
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
  | Term.Pi (_, _, codomain) -> proof_type ctx codomain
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
     | type_, Term.Datatype _ when ends_in_prop type_ -> true
     | _ -> (
         false
         ||
         match Check.Hir.compiled_definition ctx.checked id with
         | type_, Term.Function { tree = Some tree; _ } when ends_in_sort type_
           ->
             (* A type defined by a function, such as [¬ A = A → ⊥], is a proof
         type when every clause gives one. *)
             let rec leaves = function
               | Term.Body body -> proof_type ctx body
               | Term.Bind rest | Term.Bound (_, rest) -> leaves rest
               | Term.Split { branches; _ } ->
                   Iarray.for_all
                     (function
                       | None -> true | Some (_, subtree) -> leaves subtree)
                     branches
               | Term.Split_literal { cases; fallback; _ } ->
                   leaves fallback
                   && Iarray.for_all (fun (_, subtree) -> leaves subtree) cases
               | Term.Unreachable -> true
               | Term.Copattern _ -> false
             in
             leaves tree
         | _, Term.Datatype info when info.defined -> (
             match info.constructors with
             | [||] -> true
             | [| constructor |] -> (
                 match
                   Check.Hir.compiled_definition ctx.checked constructor
                 with
                 | type_, Term.Constructor c ->
                     let rec fields index type_ =
                       index >= c.fields
                       ||
                       match type_ with
                       | Term.Pi (binder, domain, codomain) ->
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
  | _, Term.Datatype { constructors = [||]; _ } -> id
  | _, Term.Datatype info -> datatype_of ctx info.constructors.(0)
  | _ -> id

and uninspected ctx id =
  let id = canonical ctx id in
  Hashtbl.replace ctx.consulted id ();
  Hashtbl.mem ctx.uninspected id

and datatype_of ctx constructor =
  match Check.Hir.compiled_definition ctx.checked constructor with
  | _, Term.Constructor info -> info.datatype
  | _ -> -1

(* A domain the elaborator left as a solved metavariable, such as the type
   of a generalized variable, by its solution. Only the shape matters here, so
   an applied solution's lambdas are dropped without substituting. *)
and solved ctx term =
  match term with
  | Term.Meta meta -> (
      match Check.Hir.meta_term ctx.checked meta with
      | Some solution -> solved ctx solution
      | None -> term)
  | Term.App (fn, _) -> (
      match solved ctx fn with
      | Term.Lam (_, body) -> solved ctx body
      | _ -> term)
  | _ -> term

and erasable ctx (binder : Term.binder) domain =
  let domain = solved ctx domain in
  binder.erased || binder.irrelevant || type_domain domain
  || proof_type ctx domain

(* A point-free definition gets its argument count and mask from its type.
   Follow visible, closed aliases to that telescope. Applied unary aliases
   can also close over their domain and result types. *)
let pointfree_telescope ctx type_ tree =
  match (type_, tree) with
  | (Term.Def _ | Term.App _), Term.Body _ ->
      let rec expose remaining = function
        | Term.Pi _ as telescope -> telescope
        | Term.Def alias when remaining > 0 -> (
            match Check.Hir.definition ctx.checked alias with
            | _, Term.Function { tree = Some (Term.Body body); _ }
              when not (Check.Hir.rewrites ctx.checked alias) ->
                spend ctx;
                expose (remaining - 1) body
            | _ -> type_)
        | Term.App _ as applied when remaining > 0 -> (
            spend ctx;
            let steps = min remaining ctx.fuel in
            match Check.Hir.pi_type ctx.checked ~steps applied with
            | Ok (Some (binder, Term.VDef (domain, []), Term.VDef (result, [])))
              ->
                (* Elaboration metadata can refer to the alias environment. *)
                let binder =
                  {
                    binder with
                    Term.tactic = None;
                    transport_levels = Term.Unknown_levels;
                  }
                in
                Term.Pi (binder, Term.Def domain, Term.Def result)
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
    | Term.Pi (binder, domain, codomain) when index < count ->
        mask.(index) <- erasable ctx binder domain;
        walk (index + 1) codomain
    | _ -> ()
  in
  walk 0 type_;
  mask

let rec pi_count = function
  | Term.Pi (_, _, codomain) -> 1 + pi_count codomain
  | _ -> 0

(* The most arguments any path of a case tree binds. A path that binds fewer
   applies its body to the remaining parameters. *)
let tree_arity tree =
  let rec arity = function
    | Term.Bind rest -> 1 + arity rest
    | Term.Bound (_, rest) -> arity rest
    | Term.Split { branches; _ } ->
        Iarray.fold_left
          (fun found branch ->
            match branch with
            | None -> found
            | Some (_, subtree) -> max found (arity subtree))
          0 branches
    | Term.Split_literal { cases; fallback; _ } ->
        Iarray.fold_left
          (fun found (_, subtree) -> max found (arity subtree))
          (arity fallback) cases
    | Term.Body _ | Term.Copattern _ | Term.Unreachable -> 0
  in
  arity tree

let natural_datatype ctx id =
  match ctx.natural with
  | Some (zero, _) -> (
      match definition ctx zero with
      | _, Term.Constructor info -> info.datatype = id
      | _ -> false)
  | None -> false

let boolean_datatype ctx id =
  match ctx.boolean with
  | Some (false_, _) -> (
      match definition ctx false_ with
      | _, Term.Constructor info -> info.datatype = id
      | _ -> false)
  | None -> false

let datatype_info ctx id =
  match definition ctx id with
  | _, Term.Datatype info -> info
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
    | type_, Term.Constructor c -> (drop_binders c.parameters type_, c.fields)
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

let constructor_class ctx id (info : Term.constructor) type_ =
  let fields = info.fields in
  let field_type = drop_binders info.parameters type_ in
  let mask = telescope_mask ctx fields field_type in
  let data = datatype_info ctx info.datatype in
  if Check.Hir.rewrites ctx.checked id then
    refuse (name ctx id ^ " has active rewrite rules");
  let shape =
    match (ctx.natural, ctx.boolean) with
    | Some (zero, _), _ when id = zero -> Ir.Natural_zero
    | Some (_, suc), _ when id = suc -> Ir.Natural_suc
    | _, Some (false_, _) when id = false_ -> Ir.Boolean_constructor false
    | _, Some (_, true_) when id = true_ -> Ir.Boolean_constructor true
    | _ ->
        if data.record then (
          let names = record_fields ctx info.datatype in
          Array.iteri
            (fun field name -> if name = None then mask.(field) <- true)
            names;
          Ir.Record { datatype = info.datatype; names = retained names })
        else
          let kept =
            Array.fold_left (fun n e -> if e then n else n + 1) 0 mask
          in
          Ir.Tagged
            { datatype = info.datatype; tag = info.ordinal; fields = kept }
  in
  Constructor_def { arity = fields; mask; shape }

let constructor_tag ctx id =
  match definition ctx id with
  | _, Term.Constructor info -> info.ordinal
  | _ -> refuse (name ctx id ^ " is not a constructor")

let primitive_class ctx id type_ (primitive : Term.primitive) =
  let arity = pi_count type_ in
  let op op = Builtin_op { arity; mask = telescope_mask ctx arity type_; op } in
  match primitive with
  | Term.Level_type | Term.Level_zero | Term.Level_suc | Term.Level_max
  | Term.Text_type _ | Term.Word_type | Term.Interval_type ->
      Type_like
  | Term.Strict Term.Force -> op Ir.Force
  | Term.Strict (Term.Force_lemma refl) -> Proof { arity; refl }
  | Term.Erase_equality refl | Term.Conversion_injective (_, refl) ->
      Proof { arity; refl }
  | Term.Text_operation operation -> (
      match operation with
      | Term.Char_to_nat -> op Ir.Char_to_nat
      | Term.Nat_to_char -> op Ir.Nat_to_char
      | Term.Char_equal -> op Ir.Char_equal
      | Term.Char_property property ->
          op
            (Ir.Char_property
               (match property with
               | Term.Lower -> "isLower"
               | Term.Digit -> "isDigit"
               | Term.Alpha -> "isAlpha"
               | Term.Space -> "isSpace"
               | Term.Ascii -> "isAscii"
               | Term.Latin1 -> "isLatin1"
               | Term.Print -> "isPrint"
               | Term.Hex_digit -> "isHexDigit"))
      | Term.Char_upper -> op Ir.Char_upper
      | Term.Char_lower -> op Ir.Char_lower
      | Term.Show_char -> op Ir.Show_char
      | Term.Show_string -> op Ir.Show_string
      | Term.String_to_list { nil; cons } ->
          op
            (Ir.String_to_list
               {
                 nil = constructor_tag ctx nil;
                 cons = constructor_tag ctx cons;
               })
      | Term.String_from_list { nil; cons } ->
          (* The primitive reads the list, so its datatype is inspected. *)
          Hashtbl.replace ctx.inspected (canonical ctx (datatype_of ctx nil)) ();
          op
            (Ir.String_from_list
               {
                 nil = constructor_tag ctx nil;
                 cons = constructor_tag ctx cons;
               })
      | Term.String_uncons { nothing; just; pair } ->
          let pair_data =
            match definition ctx pair with
            | _, Term.Constructor info -> info.datatype
            | _ -> refuse "string pair constructor"
          in
          op
            (Ir.String_uncons
               {
                 nothing = constructor_tag ctx nothing;
                 just = constructor_tag ctx just;
                 pair = retained (record_fields ctx pair_data);
               })
      | Term.String_append -> op Ir.String_append
      | Term.String_equal -> op Ir.String_equal
      | Term.Show_nat -> op Ir.Show_nat
      | Term.Show_int { positive; _ } ->
          Hashtbl.replace ctx.inspected
            (canonical ctx (datatype_of ctx positive))
            ();
          op (Ir.Show_int { positive = constructor_tag ctx positive }))
  | Term.Word_operation Term.Word_to_nat -> op Ir.Word_to_nat
  | Term.Word_operation Term.Word_from_nat -> op Ir.Word_from_nat
  | Term.Float_operation operation -> (
      match operation with
      | Term.Float_equal -> op Ir.Float_equal
      | Term.Float_less -> op Ir.Float_less
      | Term.Float_le -> op Ir.Float_le
      | Term.Float_infinite -> op Ir.Float_infinite
      | Term.Float_nan -> op Ir.Float_nan
      | Term.Float_negative_zero -> op Ir.Float_negative_zero
      | Term.Float_safe_integer -> op Ir.Float_safe_integer
      | Term.Float_add -> op Ir.Float_add
      | Term.Float_sub -> op Ir.Float_sub
      | Term.Float_mul -> op Ir.Float_mul
      | Term.Float_div -> op Ir.Float_div
      | Term.Float_negate -> op Ir.Float_negate
      | Term.Float_sqrt -> op Ir.Float_sqrt
      | Term.Float_from_nat -> op Ir.Float_from_nat
      | _ -> refuse ("the Float primitive " ^ name ctx id ^ " is not compiled"))
  | _ -> refuse ("the primitive " ^ name ctx id ^ " is not compiled")

let builtin_op = function
  | Term.Nat_plus -> Ir.Nat_add
  | Term.Nat_minus -> Ir.Nat_sub
  | Term.Nat_times -> Ir.Nat_mul
  | Term.Nat_equal -> Ir.Nat_equal
  | Term.Nat_less -> Ir.Nat_less
  | Term.Nat_div_helper -> Ir.Nat_div_helper
  | Term.Nat_mod_helper -> Ir.Nat_mod_helper

(* A function that splits a Boolean argument and returns one of its other
   arguments, such as [if_then_else_]. Evaluating both of those arguments
   first, as a strict call would, can repeat the work of every recursive call
   inside them, so a saturated call selects one lazily instead. Returns the
   positions of the scrutinee and of the arguments chosen by [false] and
   [true]. *)
let boolean_selector ctx ~arity tree =
  let rec binds count = function
    | Term.Bind rest -> binds (count + 1) rest
    | rest -> (count, rest)
  in
  (* A branch may bind the remaining arguments before returning one; the
     split has no fields, so the environment then holds every argument. *)
  let chosen = function
    | Some (0, subtree) -> (
        match binds 0 subtree with
        | _, Term.Body (Term.Var index) when index < arity ->
            Some (arity - 1 - index)
        | _ -> None)
    | _ -> None
  in
  match (binds 0 tree, ctx.boolean) with
  | ( (count, Term.Split { slot; data; branches = [: first; second :]; _ }),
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
        if id = Term.erased then Erased_def
        else
          let type_, def = definition ctx id in
          let full = name ctx id in
          match def with
          | Term.Datatype _ -> Type_like
          | _ when ends_in_sort type_ -> Type_like
          | (Term.Function _ | Term.Axiom | Term.Primitive _)
            when proof_type ctx type_ ->
              Type_like
          | Term.Constructor info -> constructor_class ctx id info type_
          | Term.Primitive primitive -> primitive_class ctx id type_ primitive
          | Term.Function { builtin = Some builtin; tree; _ } ->
              let arity =
                match tree with Some tree -> tree_arity tree | None -> 2
              in
              Builtin_op
                {
                  arity;
                  mask = telescope_mask ctx arity type_;
                  op = builtin_op builtin;
                }
          | Term.Function { tree = Some tree; _ } -> (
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
          | Term.Function { tree = None; _ } ->
              refuse (full ^ " has no clauses to compile")
          | Term.Axiom -> (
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
  | Ir.Erased, _ -> Ir.Erased
  | Ir.Apply (inner, before), _ ->
      Ir.Apply (inner, before @ List.map (fun a -> a ()) rest)
  | _ -> Ir.Apply (head, List.map (fun a -> a ()) rest)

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
          Ir.Lambda
            ( local,
              take (index + 1) []
                (if mask.(index) then kept else Ir.Local local :: kept) )
  in
  take 0 args []

let context checked (foreign : Ir.foreign) =
  let table = Hashtbl.create 16 in
  List.iter
    (fun ({ agda_name; code } : Ir.binding) ->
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
