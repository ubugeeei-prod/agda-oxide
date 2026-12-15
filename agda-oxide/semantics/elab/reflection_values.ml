(* A failure of the computation: Agda's [typeError], a failed [unify], or a
   type error while checking an unquoted term. [catchTC] recovers from it. *)
exception Failed of string

(* An unquote error, outside the failures handled by catchTC. *)
exception Commit_after_definition

let commit_error = "Cannot use commitTC after declaring new definitions"

(* Definitions owned by one invocation of the TC interpreter. *)
type generation = {
  (* Names that [unquoteDecl] or [freshName] made and that are not declared
     yet, with the token that names each in the declaration, if any. *)
  reserved : (int, int option) Hashtbl.t;
  (* The functions that [defineFun] may define: the names of [unquoteDef]
     and the functions declared here. *)
  definable : (int, unit) Hashtbl.t;
  (* The names the declaration must leave defined, newest first. *)
  mutable told : int list;
  (* Reserving a name alone does not declare it. *)
  mutable dirty : bool;
  (* The names the declaration brings into scope, with their tokens. *)
  mutable scoped : (int * int) list;
  mutable next_key : int;
  tactic : bool;
}

(* Where the variables of a generated clause are: Agda numbers the
   variables bound in the term first, then the clause telescope, then the
   context of the definition. [slots] are the slots of the telescope's
   variables by Agda's index, found by name in the context [base] long where
   the term starts. *)
type clause_scope = {
  slots : int option array;
  base : int;
  outer : Session.ctx;
}

type quotation_origin = Other_context | Original_context | Inferred_hole
type exclusions = No_exclusions | One_exclusion of int | Several_exclusions

type run = {
  excluded : exclusions;
  strict : bool;
  e : Session.state;
  token : int;
  kit : Quotation.kit;
  (* The holes that this run gave the computation, by metavariable: their
     term, their type, and the environment they belong to. *)
  holes : (Core.term * Core.value * Core.operand list) Session.Generated.t ref;
  unit : int;
  operations : (int * string) list;
  pattern_lambda : int Lazy.t;
  (* Whether the computation was given a value that agx withholds, such as
     a type from [getContext]. *)
  withheld : bool ref;
  (* The withheld terms, by key: term, type, context size and origin. *)
  stand_ins :
    (int, Core.term * Core.term Lazy.t * int * quotation_origin) Hashtbl.t;
  (* [withNormalisation]'s setting for operations that process their result. *)
  normalising : bool ref;
  (* The context the computation started in: [inContext] extends it. *)
  origin : Session.ctx;
  (* The slots of the hidden lambdas that unquoting a lambda inserted.
     Agda resolves a reflected variable before it inserts them, so they
     have no number. *)
  inserted : int list;
  (* Most tactics never declare a name. *)
  generation : generation Lazy.t;
  (* How many [catchTC] computations are running, whose effects a failure
     undoes. *)
  catching : int ref;
  (* Within a generated clause: where its variables are. *)
  clause : clause_scope option;
}

(* A withheld term: the reflection of [value], of type [type_], which Agda
   would build from the unreduced term it holds and agx cannot. It is an
   application of the erased stand-in to a key, which no computation can
   take apart. Unquoted, it is the value it stands for. *)
let withhold ?(inferred_hole = false) r (ctx : Session.ctx) value type_ =
  let key = Hashtbl.length r.stand_ins in
  let core = r.e.core in
  Hashtbl.replace r.stand_ins key
    ( Core.quote core ctx.Context.level value,
      lazy (Core.quote core ctx.level (Lazy.force type_)),
      ctx.level,
      if ctx.env != r.origin.env then Other_context
      else if inferred_hole then Inferred_hole
      else Original_context );
  r.withheld := true;
  Core.VDef
    ( Core.erased,
      [ Core.EApp { Core.operand_raw = Core.VLit (Core.Metavariable key) } ] )

(* A withheld value that is never unquoted, such as a function's clauses. *)
let withheld_value r =
  r.withheld := true;
  Core.VDef (Core.erased, [])

let need e token name =
  match Session.builtin e name with
  | Some id -> id
  | None ->
      Session.fail e token
        ("unquote needs the " ^ name ^ " builtin (Agda.Builtin.Reflection)")

(* A value with the fields of a constructor in order: the core keeps them
   last first. *)
let view r value =
  match Core.force r.e.core value with
  | Core.VCon (id, fields) -> Core.VCon (id, List.rev fields)
  | value -> value

(* A value that is not canonical. One that waits for a metavariable is a
   computation Agda postpones until the metavariable is solved; agx refuses
   it. *)
let non_canonical r ?value what =
  if !(r.withheld) then
    Session.unsupported r.e r.token
      "a metaprogram that inspects a withheld reflection";
  (match value with
  | Some (Core.VFlex _) ->
      Session.unsupported r.e r.token
        "a metaprogram that waits for a metavariable"
  | Some (Core.VBlocked (_, _, blocker)) when blocker >= 0 ->
      Session.unsupported r.e r.token
        "a metaprogram that waits for a metavariable"
  | _ -> ());
  Session.fail r.e r.token ("Cannot unquote non-canonical " ^ what)

let rec reverse_arguments r values = function
  | [] -> values
  | Core.EApp value :: spine ->
      reverse_arguments r
        (Core.force_operand r.e.Session.core value :: values)
        spine
  | Core.EProj _ :: _ -> non_canonical r "type checking computation"

let arguments r spine = reverse_arguments r [] spine

(* The items of a reflected list. *)
let rec items r value =
  Core.tick r.e.core;
  match view r value with
  | Core.VCon (nil, []) when nil = r.kit.nil -> []
  | Core.VCon (cons, [ item; rest ]) when cons = r.kit.cons ->
      let item = Core.force_operand r.e.Session.core item in
      let rest = Core.force_operand r.e.Session.core rest in
      item :: items r rest
  | value -> non_canonical r ~value "list"

let natural r value =
  match view r value with
  | Core.VLit (Core.Nat number) -> number
  | Core.VLit (Core.Wide_nat _) -> raise (Core.Resource_exhausted Core.Literal)
  | value -> non_canonical r ~value "natural number"

(* A name literal's definition, which need not be declared yet. *)
let declared_or_reserved r value =
  match view r value with
  | Core.VLit (Core.Name name) -> Core.name_target name
  | value -> non_canonical r ~value "name"

let name r value =
  match view r value with
  | Core.VLit (Core.Name (Core.Defined_name id | Core.Refixed_name (id, _)))
    when match (Core.global r.e.core id).Core.type_ with
         | Core.Def head -> head = Core.erased
         | _ -> false ->
      (* Agda fails internally on a name it has not declared yet. *)
      Session.unsupported r.e r.token "a name that is not declared yet"
  | Core.VLit (Core.Name name) ->
      let e = r.e in
      (match name with
      | Core.Copied_name { erased = true; spelling; _ }
        when e.Session.compile_time = 0 ->
          Session.fail e r.token
            ("[DefinitionIsErased] Identifier " ^ spelling
           ^ " is declared erased, so it cannot be used here")
      | _ -> ());
      let id = Core.name_target name in
      Heads.erased_use e r.token id;
      id
  | value -> non_canonical r ~value "name"

let visibility r value =
  match view r value with
  | Core.VCon (id, []) when id = r.kit.visible -> Core.Explicit
  | Core.VCon (id, []) when id = r.kit.hidden -> Core.Implicit
  | Core.VCon (id, []) when id = r.kit.instance -> Core.Instance
  | value -> non_canonical r ~value "visibility"

(* The visibility of a reflected [arg-info]. agx checks relevant arguments
   of quantity ω only. *)
let argument_info r value =
  match view r value with
  | Core.VCon (_, [ visibility_value; modality ]) -> (
      let visibility_value =
        Core.force_operand r.e.Session.core visibility_value
      in
      let modality = Core.force_operand r.e.Session.core modality in
      match view r modality with
      | Core.VCon (_, [ relevance; quantity ]) -> (
          let relevance = Core.force_operand r.e.Session.core relevance in
          let quantity = Core.force_operand r.e.Session.core quantity in
          match (view r relevance, view r quantity) with
          | Core.VCon (relevant, []), Core.VCon (omega, [])
            when relevant = r.kit.relevant && omega = r.kit.quantity ->
              visibility r visibility_value
          | _ ->
              Session.unsupported r.e r.token
                "unquoting an irrelevant or erased argument")
      | _ -> non_canonical r "modality")
  | _ -> non_canonical r "argument information"

(* The index in [ctx] of the variable that Agda numbers [index]. Agda
   numbers the variables of the context only, and not the hidden lambdas
   that unquoting a lambda inserted. In a generated clause, the variables
   bound in its term come first, then those of its telescope, then those of
   the definition's context. *)
let variable r (ctx : Session.ctx) index =
  (* Among the first [limit] positions of [ctx]: [Left] the position of
     the variable numbered [remaining], or [Right] how many are numbered. *)
  let rec find limit remaining position count = function
    | value :: rest when position < limit -> (
        let value = Core.force_operand r.e.Session.core value in
        match value with
        | Core.VRigid (slot, [])
          when slot = ctx.Context.level - 1 - position
               && not (List.mem slot r.inserted) ->
            if remaining = 0 then Either.Left position
            else find limit (remaining - 1) (position + 1) (count + 1) rest
        | _ -> find limit remaining (position + 1) count rest)
    | _ -> Either.Right count
  in
  match r.clause with
  | None -> (
      match find ctx.level index 0 0 ctx.env with
      | Either.Left position -> Some position
      | Either.Right _ -> None)
  | Some scope -> (
      match find (ctx.level - scope.base) index 0 0 ctx.env with
      | Either.Left position -> Some position
      | Either.Right count ->
          let index = index - count in
          let telescope = Array.length scope.slots in
          if index < telescope then
            Option.map (fun slot -> ctx.level - 1 - slot) scope.slots.(index)
          else
            Option.map
              (fun position -> ctx.level - scope.outer.level + position)
              (Quotation.agx_index r.e.Session.core scope.outer.level
                 scope.outer.env (index - telescope)))

let short_name name =
  List.nth
    (String.split_on_char '.' name)
    (List.length (String.split_on_char '.' name) - 1)

let placeholder token =
  { Parse.first = token; last = token; form = Parse.Underscore }

let projection r pattern_proj value =
  let e = r.e in
  match view r value with
  | Core.VCon (id, [ info; item ]) when id = r.kit.arg -> (
      let info = Core.force_operand r.e.Session.core info in
      let item = Core.force_operand r.e.Session.core item in
      match view r item with
      | Core.VCon (tag, [ field ]) when tag = pattern_proj ->
          let field = Core.force_operand r.e.Session.core field in
          if argument_info r info <> Core.Explicit then
            Session.unsupported e r.token "a hidden generated projection";
          let field = name r field in
          if not (Session.Ids.mem e.Session.session.fields field) then
            raise (Failed "proj applied to a name that is not a field");
          Some field
      | _ -> None)
  | _ -> None

let define_projected r ctx id spelling clauses =
  let e = r.e in
  let clause ((before, fields), rhs) =
    if fields = [] then
      Session.unsupported e r.token
        "generated clauses with and without projections";
    let rec project lhs = function
      | [] -> lhs
      | (field, after) :: rest ->
          Core.tick e.Session.core;
          let depth = Core.depth e.core in
          Core.enter e.core;
          let lhs =
            let atom =
              { Parse.first = r.token; last = r.token; form = Parse.Ident }
            in
            project (Patterns.Lhs_field (lhs, [ field ], atom, after)) rest
          in
          Core.restore_depth e.core depth;
          lhs
    in
    let lhs = project (Patterns.Lhs_name (spelling, r.token, before)) fields in
    let clause : Parse.clause =
      {
        lhs = placeholder r.token;
        catchall = None;
        with_patterns = [];
        rewrites = [];
        using_ = [];
        withs = [];
        rhs;
        where_ = None;
      }
    in
    (r.token, clause, lhs)
  in
  Definitions.define_group ~allow_named:false e ctx id spelling r.token
    (List.map clause clauses)

let text_of r value =
  match view r value with
  | Core.VLit (Core.Text (bytes, start)) -> Core.text_contents bytes start
  | value -> non_canonical r ~value "string"
