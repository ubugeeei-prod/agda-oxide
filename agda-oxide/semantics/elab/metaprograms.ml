open Core
open Context
open Session

(* Running metaprograms: Agda's [unquote] and its interpreter of the TC
   monad, [Agda.TypeChecking.Unquote]. A TC computation is a value whose
   head is one of the operations that Agda.Builtin.Reflection binds; the
   interpreter reduces it to that head and performs the operation. Every
   term it builds from a reflected term is checked by the ordinary
   elaborator, so unquoting never bypasses the checker. Each step is charged
   to the core's step budget, which bounds the work, and an exhausted budget
   stays a resource failure. An operation that agx does not implement is
   refused as unsupported. *)

(* A failure of the computation: Agda's [typeError], a failed [unify], or a
   type error while checking an unquoted term. [catchTC] recovers from it. *)
exception Failed of string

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
type clause_scope = { slots : int option array; base : int; outer : ctx }
type quotation_origin = Other_context | Original_context | Inferred_hole

type run = {
  e : state;
  token : int;
  kit : Quotation.kit;
  (* The holes that this run gave the computation, by metavariable: their
     term, their type, and the environment they belong to. *)
  holes : (term * value * value list) Generated.t ref;
  unit : int;
  operations : (int * string) list;
  pattern_lambda : int Lazy.t;
  (* Whether the computation was given a value that agx withholds, such as
     a type from [getContext]. *)
  withheld : bool ref;
  (* The withheld terms, by key: term, type, context size and origin. *)
  stand_ins : (int, term * term Lazy.t * int * quotation_origin) Hashtbl.t;
  (* [withNormalisation]'s setting for operations that process their result. *)
  normalising : bool ref;
  (* The context the computation started in: [inContext] extends it. *)
  origin : ctx;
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
let withhold ?(inferred_hole = false) r (ctx : ctx) value type_ =
  let key = Hashtbl.length r.stand_ins in
  let core = r.e.core in
  Hashtbl.replace r.stand_ins key
    ( Core.quote core ctx.level value,
      lazy (Core.quote core ctx.level (Lazy.force type_)),
      ctx.level,
      if ctx.env != r.origin.env then Other_context
      else if inferred_hole then Inferred_hole
      else Original_context );
  r.withheld := true;
  VDef (Core.erased, [ EApp (VLit (Metavariable key)) ])

(* A withheld value that is never unquoted, such as a function's clauses. *)
let withheld_value r =
  r.withheld := true;
  VDef (Core.erased, [])

let need e token name =
  match builtin e name with
  | Some id -> id
  | None ->
      fail e token
        ("unquote needs the " ^ name ^ " builtin (Agda.Builtin.Reflection)")

(* A value with the fields of a constructor in order: the core keeps them
   last first. *)
let view r value =
  match Core.force r.e.core value with
  | VCon (id, fields) -> VCon (id, List.rev fields)
  | value -> value

(* A value that is not canonical. One that waits for a metavariable is a
   computation Agda postpones until the metavariable is solved; agx refuses
   it. *)
let non_canonical r ?value what =
  if !(r.withheld) then
    unsupported r.e r.token "a metaprogram that inspects a withheld reflection";
  (match value with
  | Some (VFlex _) ->
      unsupported r.e r.token "a metaprogram that waits for a metavariable"
  | Some (VBlocked (_, _, blocker)) when blocker >= 0 ->
      unsupported r.e r.token "a metaprogram that waits for a metavariable"
  | _ -> ());
  fail r.e r.token ("Cannot unquote non-canonical " ^ what)

let arguments r spine =
  List.rev_map
    (function
      | EApp value -> value
      | EProj _ -> non_canonical r "type checking computation")
    spine

(* The items of a reflected list. *)
let rec items r value =
  tick r.e.core;
  match view r value with
  | VCon (nil, []) when nil = r.kit.nil -> []
  | VCon (cons, [ item; rest ]) when cons = r.kit.cons -> item :: items r rest
  | value -> non_canonical r ~value "list"

let natural r value =
  match view r value with
  | VLit (Nat number) -> number
  | VLit (Wide_nat _) -> raise (Resource_exhausted Literal)
  | value -> non_canonical r ~value "natural number"

(* A name literal's definition, which need not be declared yet. *)
let declared_or_reserved r value =
  match view r value with
  | VLit (Name name) -> Core.name_target name
  | value -> non_canonical r ~value "name"

let name r value =
  match view r value with
  | VLit (Name (Defined_name id | Refixed_name (id, _)))
    when match (Core.global r.e.core id).type_ with
         | Def head -> head = Core.erased
         | _ -> false ->
      (* Agda fails internally on a name it has not declared yet. *)
      unsupported r.e r.token "a name that is not declared yet"
  | VLit (Name name) ->
      let e = r.e in
      (match name with
      | Copied_name { erased = true; spelling; _ } when e.compile_time = 0 ->
          fail e r.token
            ("[DefinitionIsErased] Identifier " ^ spelling
           ^ " is declared erased, so it cannot be used here")
      | _ -> ());
      let id = Core.name_target name in
      Heads.erased_use e r.token id;
      id
  | value -> non_canonical r ~value "name"

let visibility r value =
  match view r value with
  | VCon (id, []) when id = r.kit.visible -> Explicit
  | VCon (id, []) when id = r.kit.hidden -> Implicit
  | VCon (id, []) when id = r.kit.instance -> Instance
  | value -> non_canonical r ~value "visibility"

(* The visibility of a reflected [arg-info]. agx checks relevant arguments
   of quantity ω only. *)
let argument_info r value =
  match view r value with
  | VCon (_, [ visibility_value; modality ]) -> (
      match view r modality with
      | VCon (_, [ relevance; quantity ]) -> (
          match (view r relevance, view r quantity) with
          | VCon (relevant, []), VCon (omega, [])
            when relevant = r.kit.relevant && omega = r.kit.quantity ->
              visibility r visibility_value
          | _ ->
              unsupported r.e r.token
                "unquoting an irrelevant or erased argument")
      | _ -> non_canonical r "modality")
  | _ -> non_canonical r "argument information"

(* The index in [ctx] of the variable that Agda numbers [index]. Agda
   numbers the variables of the context only, and not the hidden lambdas
   that unquoting a lambda inserted. In a generated clause, the variables
   bound in its term come first, then those of its telescope, then those of
   the definition's context. *)
let variable r (ctx : ctx) index =
  (* Among the first [limit] positions of [ctx]: [Left] the position of
     the variable numbered [remaining], or [Right] how many are numbered. *)
  let rec find limit remaining position count = function
    | value :: rest when position < limit -> (
        match value with
        | VRigid (slot, [])
          when slot = ctx.level - 1 - position && not (List.mem slot r.inserted)
          ->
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
              (Quotation.agx_index scope.outer.level scope.outer.env
                 (index - telescope)))

let short_name name =
  List.nth
    (String.split_on_char '.' name)
    (List.length (String.split_on_char '.' name) - 1)

let placeholder token =
  { Parse.first = token; last = token; form = Parse.Underscore }

let projection r pattern_proj value =
  let e = r.e in
  match view r value with
  | VCon (id, [ info; item ]) when id = r.kit.arg -> (
      match view r item with
      | VCon (tag, [ field ]) when tag = pattern_proj ->
          if argument_info r info <> Explicit then
            unsupported e r.token "a hidden generated projection";
          let field = name r field in
          if not (Ids.mem e.session.fields field) then
            raise (Failed "proj applied to a name that is not a field");
          Some field
      | _ -> None)
  | _ -> None

let define_projected r ctx id spelling clauses =
  let e = r.e in
  let clause ((before, fields), rhs) =
    if fields = [] then
      unsupported e r.token "generated clauses with and without projections";
    let rec project lhs = function
      | [] -> lhs
      | (field, after) :: rest ->
          tick e.core;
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

(* A reflected term as a term of type [expected] in [ctx], checked by the
   elaborator as Agda checks the abstract syntax it unquotes to. *)
let rec unreflect ?(infer = false) r ctx value expected =
  let e = r.e and kit = r.kit in
  tick e.core;
  let typed term type_ =
    Session.unify e ctx r.token type_ expected;
    term
  in
  match view r value with
  | VDef (id, [ EApp key ]) when id = Core.erased -> (
      match view r key with
      | VLit (Metavariable key) when Option.is_some r.clause -> (
          (* A projection-only clause can replay a quotation in its
             original context. Reflect and check the term again, without
             exposing its normalized shape to the metaprogram. *)
          let refuse () =
            unsupported e r.token "a withheld term in a generated clause"
          in
          match (r.clause, Hashtbl.find_opt r.stand_ins key) with
          | ( Some { slots = [||]; _ },
              Some (term, type_, _, (Original_context | Inferred_hole)) )
            when ctx.env == r.origin.env -> (
              let type_ = lazy (eval e ctx (Lazy.force type_)) in
              let reflect () =
                match Quotation.reflect_tc_term e ctx kit term type_ with
                | Some _ as result -> result
                | None ->
                    (* The field type can determine implicit arguments of
                       a quoted function. Read back those solutions before
                       retrying, including paths solved by eta expansion. *)
                    Session.unify e ctx r.token (Lazy.force type_) expected;
                    (* Solving a type argument can fix its universe only
                       when the solution's sort is checked. *)
                    Metas.settle e;
                    let term = quote e ctx (eval e ctx term) in
                    Quotation.reflect_tc_term e ctx kit
                      (Quotation.eta_contract ~paths:true e term)
                      type_
              in
              match reflect () with
              | Some reflected ->
                  unreflect r ctx (eval e ctx reflected) expected
              | None -> refuse ())
          | _ -> refuse ())
      | VLit (Metavariable key) when Hashtbl.mem r.stand_ins key -> (
          (* Like a reflected term, it is read by de Bruijn index in the
             context where it is unquoted. *)
          let term, type_, level, origin = Hashtbl.find r.stand_ins key in
          let at term =
            if
              level > ctx.level
              && Core.free_in_range ctx.level (level - ctx.level) term
            then raise (Failed "a reflected variable is out of scope");
            let env =
              List.init level (fun index ->
                  let target = ctx.level - 1 - index in
                  if target >= 0 then VRigid (target, [])
                  else VDef (Core.erased, []))
            in
            Core.eval e.core env term
          in
          let value = at term in
          match (origin, Core.force e.core expected) with
          | Inferred_hole, (VSort _ as sort)
            when ctx.env == r.origin.env
                 &&
                 match Core.force e.core value with
                 | VFlex _ -> true
                 | _ -> false ->
              (* An inferred macro result need not have a known sort yet.
                 Use the sort checked on the other side, including Setω,
                 and check the solution just like a typed hole. *)
              Metas.expect_meta_type e ctx r.token value sort;
              quote e ctx value
          | _ -> typed (quote e ctx value) (at (Lazy.force type_)))
      | value -> non_canonical r ~value "term")
  | VCon (id, [ index; spine ]) when id = kit.var -> (
      match variable r ctx (natural r index) with
      | Some index ->
          apply ~infer r ctx (var index) (List.nth ctx.types index) spine
            expected
      | None -> raise (Failed "a reflected variable is out of scope"))
  | VCon (id, [ defined; spine ]) when id = kit.def ->
      let id = name r defined in
      if id = e.session.set_id then
        let arguments = List.map (argument r) (items r spine) in
        let term, type_ =
          Heads.sort_application ~check:Expression.check_tree e ctx r.token
            Set_name arguments
        in
        typed term type_
      else (
        (match (Core.global e.core id).definition with
        | Constructor _ -> raise (Failed "def applied to a constructor")
        | Primitive (Kan _) ->
            (* Its side condition is checked only for written applications. *)
            unsupported e r.token "a cubical Kan operation in a reflected term"
        | _ -> ());
        let term, type_ =
          global_reference e ctx id
            (Quotation.free_parameters e { kit with outer = ctx.level } id)
        in
        apply ~infer r ctx term type_ spine expected)
  | VCon (id, [ constructor; spine ]) when id = kit.con -> (
      let id = name r constructor in
      match (Core.global e.core id).definition with
      | Constructor _ ->
          Heads.check_constructor ~apply:Expression.apply_arguments
            ~check:Expression.check_argument e ctx r.token
            ~use:(Written_use r.token) [ id ]
            (List.map (argument r) (items r spine))
            expected
      | _ -> raise (Failed "con applied to a name that is no constructor"))
  | VCon (id, [ visibility_value; abstraction ]) when id = kit.lam -> (
      let visibility = visibility r visibility_value in
      match (Core.force e.core expected, view r abstraction) with
      | VPi (binder, domain, closure), _
        when binder.visibility <> visibility && binder.visibility <> Explicit ->
          (* A hidden lambda is inserted, as for written lambdas. *)
          let inner = bind e ctx "" binder domain in
          Lam
            ( binder,
              unreflect
                { r with inserted = ctx.level :: r.inserted }
                inner value
                (Core.instantiate e.core closure (VRigid (ctx.level, []))) )
      | VPi (binder, domain, closure), VCon (_, [ text; body ])
        when binder.visibility = visibility ->
          let binder = { binder with name = text_of r text } in
          let inner = bind e ctx binder.name binder domain in
          Lam
            ( binder,
              unreflect r inner body
                (Core.instantiate e.core closure (VRigid (ctx.level, []))) )
      | _, VCon (_, [ text; _ ]) ->
          (* Agda's [checkLambda] without a usable target type: the lambda
             has a function type of new metavariables, which must equal the
             expected type. *)
          let type_in inner =
            Metas.typed_meta e inner r.token
              (VSort (Sizes.open_sort e (Metas.fresh_universe_level e inner)))
          in
          let binder = { (Core.explicit (text_of r text)) with visibility } in
          let domain = type_in ctx in
          let codomain =
            type_in (bind e ctx binder.name binder (eval e ctx domain))
          in
          let function_type = eval e ctx (Pi (binder, domain, codomain)) in
          Session.unify e ctx r.token function_type expected;
          unreflect r ctx value function_type
      | _, value -> non_canonical r ~value "abstraction")
  | VCon (id, [ _; _ ]) when id = kit.pi ->
      let term, sort = type_of r ctx value in
      typed term (VSort sort)
  | VCon (id, [ sort ]) when id = kit.sort -> (
      match view r sort with
      | VCon (id, [ level ]) when id = kit.sort_set ->
          let level = unreflect r ctx level (VDef (Core.level_type, [])) in
          typed (Sort (Universe level))
            (VSort (VUniverse (Core.level_successor e.core (eval e ctx level))))
      | VCon (id, [ number ]) when id = kit.sort_lit ->
          let number = natural r number in
          let rec level count =
            if count = 0 then Def Core.level_zero
            else App (Def Core.level_suc, level (count - 1))
          in
          if number > 1_000_000 then raise (Resource_exhausted Literal);
          typed
            (Sort (Universe (level number)))
            (VSort (VUniverse (VLevel (number + 1, []))))
      | _ -> unsupported e r.token "unquoting this sort")
  | VCon (id, [ literal ]) when id = kit.lit -> (
      let literal_type builtin_name = VDef (need e r.token builtin_name, []) in
      match view r literal with
      | VCon (id, [ value ]) -> (
          match view r value with
          | VLit ((Nat _ | Wide_nat _) as literal) when id = kit.literal_nat ->
              typed (Lit literal) (literal_type "NATURAL")
          | VLit (Text _ as literal) when id = kit.literal_string ->
              typed (Lit literal) (literal_type "STRING")
          | VLit (Character _ as literal) when id = kit.literal_char ->
              typed (Lit literal) (literal_type "CHAR")
          | VLit (Name _ as literal) when id = kit.literal_name ->
              typed (Lit literal) (literal_type "QNAME")
          | VLit (Float _ as literal) when id = kit.literal_float ->
              typed (Lit literal) (literal_type "FLOAT")
          (* Agda 2.8.0 fails internally on a reflected word literal. *)
          | _
            when not
                   (id = kit.literal_nat || id = kit.literal_float
                  || id = kit.literal_string || id = kit.literal_char
                  || id = kit.literal_name) ->
              unsupported e r.token "unquoting this literal"
          | value -> non_canonical r ~value "literal")
      | value -> non_canonical r ~value "literal")
  | VCon (id, [ meta; spine ]) when id = kit.meta -> (
      let hole =
        match (view r meta, items r spine) with
        | VLit (Metavariable meta), [] -> Generated.find_opt meta !(r.holes)
        | _ -> None
      in
      match hole with
      | Some (term, type_, env) when env == ctx.env -> typed term type_
      | _ ->
          unsupported e r.token
            "unquoting a metavariable other than the hole of the tactic")
  | VCon (id, []) when id = kit.unknown ->
      Metas.typed_meta e ctx r.token expected
  | VCon (id, [ clauses; spine ]) when id = Lazy.force r.pattern_lambda ->
      pattern_lambda r ctx (items r clauses) (items r spine) expected
  | value -> non_canonical r ~value "term"

(* Reuse the ordinary copattern planner for projection-only lambdas.
   A field may depend on another or belong to a record without eta. *)
and pattern_lambda r ctx clauses spine expected =
  let e = r.e in
  let absurd_clause = need e r.token "AGDACLAUSEABSURD"
  and absurd_pattern = need e r.token "AGDAPATABSURD" in
  match (List.map (view r) clauses, spine) with
  | [ VCon (clause, [ _; patterns ]) ], [] when clause = absurd_clause -> (
      match List.map (view r) (items r patterns) with
      | [ VCon (arg, [ info; pattern ]) ] when arg = r.kit.arg -> (
          match view r pattern with
          | VCon (id, [ _ ]) when id = absurd_pattern ->
              let absurd = { (placeholder r.token) with form = Parse.Absurd } in
              let pattern =
                match argument_info r info with
                | Explicit -> absurd
                | Implicit -> { absurd with form = Parse.Braces absurd }
                | Instance -> { absurd with form = Parse.Double_braces absurd }
              in
              (* A written [λ { () }]: it waits for its domain as Agda's
                 postponed lambda does. *)
              Expression.check e ctx
                {
                  absurd with
                  form =
                    Parse.Ext_lambda
                      (None, [ { patterns = [ pattern ]; body = None } ]);
                }
                expected
          | _ -> unsupported e r.token "unquoting a pattern-matching lambda")
      | _ -> unsupported e r.token "unquoting a pattern-matching lambda")
  | (_ :: _ as clauses), [] ->
      let refuse () =
        unsupported e r.token "unquoting a pattern-matching lambda"
      in
      let clause = need e r.token "AGDACLAUSECLAUSE" in
      let proj = need e r.token "AGDAPATPROJ" in
      let fields = function
        | VCon (id, [ telescope; patterns; body ])
          when id = clause && items r telescope = [] ->
            let field arg =
              match projection r proj arg with
              | Some id -> (id, [])
              | None -> refuse ()
            in
            let path = List.map field (items r patterns) in
            if path = [] then refuse ();
            (path, body)
        | _ -> refuse ()
      in
      let clauses = List.map fields clauses in
      if !(r.catching) > 0 then
        unsupported e r.token "a copattern lambda inside catchTC";
      (* There are no telescope entries. Keep the exact ambient context,
         including any enclosing clause's de Bruijn numbering. Scope the
         callbacks to this auxiliary, even when checking a field fails. *)
      let saved = e.generated in
      Fun.protect ~finally:(fun () -> e.generated <- saved) @@ fun () ->
      let register key (path, body) =
        let check inner domain =
          if inner.env != ctx.env then refuse ();
          unreflect r inner body domain
        in
        e.generated <- Generated.add key (Generated_term check) e.generated;
        ( ([], path),
          Some { (placeholder r.token) with form = Parse.Generated key } )
      in
      e.auxiliaries <- e.auxiliaries + 1;
      let name = Printf.sprintf "λ-%d" e.auxiliaries in
      let id = add_function e ctx name (quote e ctx expected) in
      define_projected r ctx id name (List.mapi register clauses);
      fst (global_reference e ctx id ctx.level)
  | _ -> unsupported e r.token "unquoting a pattern-matching lambda"

and text_of r value =
  match view r value with
  | VLit (Text (bytes, start)) -> Core.text_contents bytes start
  | value -> non_canonical r ~value "string"

(* A dependent product can live in Setω even when both sides have
   finite levels. Compute its sort before checking any enclosing type. *)
and type_of r ctx value =
  let e = r.e and kit = r.kit in
  match view r value with
  | VCon (id, [ domain; codomain ]) when id = kit.pi -> (
      match (view r domain, view r codomain) with
      | VCon (_, [ info; domain ]), VCon (_, [ text; codomain ]) ->
          let binder =
            {
              name = text_of r text;
              visibility = argument_info r info;
              irrelevant = false;
              erased = false;
              tactic = None;
              transport_levels = Unknown_levels;
            }
          in
          let domain, domain_sort = type_of r ctx domain in
          let inner = bind e ctx binder.name binder (eval e ctx domain) in
          let codomain, codomain_sort = type_of r inner codomain in
          let sort =
            try Core.pi_sort e.core ctx.level domain_sort codomain_sort
            with Invalid_function_sort ->
              raise
                (Failed
                   (Metas.function_sort_error e ctx domain_sort codomain_sort))
          in
          (Pi (binder, domain, codomain), sort)
      | _ -> non_canonical r "function type")
  | VCon (id, _) when id = kit.def -> (
      (* A descriptor such as [Desc ℓ a b] lives in Setω. Check the
         application before choosing its sort, as for a written type. *)
      let expected = eval e ctx (fresh_meta e ctx) in
      let term = unreflect r ctx value expected in
      match Core.force e.core expected with
      | VSort sort -> (term, sort)
      | VFlex _ ->
          let sort = Sizes.open_sort e (Metas.fresh_universe_level e ctx) in
          Session.unify e ctx r.token expected (VSort sort);
          (term, sort)
      | VBlocked _ -> unsupported e r.token "a blocked reflected sort"
      | other -> raise (Failed (show e ctx other ^ " is not a sort")))
  | _ ->
      let level = Metas.typed_meta e ctx r.token (VDef (Core.level_type, [])) in
      let sort = VUniverse (eval e ctx level) in
      (unreflect r ctx value (VSort sort), sort)

and argument r value =
  match view r value with
  | VCon (id, [ info; item ]) when id = r.kit.arg ->
      {
        Operators.arg_visibility = argument_info r info;
        arg_name = None;
        arg_tree = Mixfix.Leaf (stand_in r item);
        arg_binders = [];
        arg_checker = Some (fun ctx expected -> unreflect r ctx item expected);
      }
  | value -> non_canonical r ~value "argument"

(* What the application checker sees of a reflected argument: a
   pattern-matching lambda is a lambda, which it checks once the arguments
   after it have settled its domain, as Agda postpones it; anything else is
   an underscore. *)
and stand_in r item =
  match view r item with
  | VCon (id, _) when id = Lazy.force r.pattern_lambda ->
      { (placeholder r.token) with form = Parse.Ext_lambda (None, []) }
  | _ -> placeholder r.token

and apply ~infer r ctx term type_ spine expected =
  let arguments = List.map (argument r) (items r spine) in
  if infer then (
    (* inferType preserves trailing implicit binders. Only insert the
       arguments needed to reach a supplied operand. *)
    let term, type_ =
      Expression.apply_arguments r.e ctx r.token term type_ arguments
    in
    Session.unify r.e ctx r.token type_ expected;
    term)
  else
    Heads.check_application ~check:Expression.check_argument
      ~apply:Expression.apply_arguments r.e ctx r.token term type_ arguments
      expected

let new_generation ~tactic =
  {
    reserved = Hashtbl.create 4;
    definable = Hashtbl.create 4;
    told = [];
    scoped = [];
    next_key = 0;
    tactic;
  }

(* A failed catchTC branch cannot undo a new global. *)
let generating r what =
  if !(r.catching) > 0 then unsupported r.e r.token (what ^ " inside catchTC");
  Lazy.force r.generation

(* A name for a definition that is not declared yet. Agda's [freshName] and
   the names of [unquoteDecl] are names without a definition; agx reserves
   a global for each, which only a declaration of the metaprogram gives a
   type, and [name] refuses until then. *)
let reserve e spelling =
  Core.add_global e.core ~name:(qualified e spelling) ~type_:(Def Core.erased)
    ~type_value:(VDef (Core.erased, []))
    Axiom

let spelling_of r id = short_name (Core.global r.e.core id).name

(* Agda's [declareDef] and [declarePostulate]: the reflected type is checked
   in the context the declaration runs in, as a written signature is. A
   declared function must then be defined by [defineFun]. *)
let declare_definition r ~postulate argument type_ =
  let e = r.e in
  let generation =
    generating r (if postulate then "declarePostulate" else "declareDef")
  in
  match view r argument with
  | VCon (arg, [ info; name_value ]) when arg = r.kit.arg ->
      let visibility = argument_info r info in
      let id = declared_or_reserved r name_value in
      let spelling = spelling_of r id in
      let token =
        match Hashtbl.find_opt generation.reserved id with
        | Some token -> Option.value token ~default:r.token
        | None -> raise (Failed ("Multiple definitions of " ^ spelling ^ "."))
      in
      if visibility = Implicit then
        raise (Failed ("Cannot declare hidden function " ^ spelling));
      if visibility = Instance then
        unsupported e r.token "declaring an instance";
      if postulate && Options.safe e.options then
        fail e r.token ("Cannot postulate " ^ spelling ^ " with safe flag");
      let ctx = r.origin in
      let mark = Core.meta_count e.core in
      let term, _ = type_of r ctx type_ in
      Metas.finish_declaration ~defer:(not postulate) e mark;
      let limit = Core.meta_count e.core in
      let global = Core.global e.core id in
      let closed = close ctx term in
      global.type_ <- closed;
      global.type_value <- Core.eval e.core [] closed;
      if ctx.level > 0 then Ids.replace e.session.module_parameters id ctx.level;
      if e.root then e.session.definitions <- e.session.definitions + 1;
      Hashtbl.remove generation.reserved id;
      generation.told <- id :: generation.told;
      if not postulate then (
        global.definition <-
          Function { tree = None; constant = None; builtin = None };
        seal e id;
        Hashtbl.replace generation.definable id ();
        e.pending <- (id, token) :: e.pending;
        if limit > mark then e.deferred <- (id, mark, limit) :: e.deferred)
  | value -> non_canonical r ~value "argument"

(* The names of a reflected clause telescope, outermost first, made
   distinct: a written clause binds each variable by its name. *)
let telescope_names r telescope =
  let used = Hashtbl.create 8 in
  List.map
    (fun entry ->
      match view r entry with
      | VCon (_, [ text; _ ]) ->
          let written = text_of r text in
          let base = if written = "" || written = "_" then "z" else written in
          let rec pick count =
            let candidate =
              if count = 0 then base else base ^ string_of_int count
            in
            if Hashtbl.mem used candidate then pick (count + 1)
            else (
              Hashtbl.replace used candidate ();
              candidate)
          in
          pick 0
      | value -> non_canonical r ~value "telescope")
    (items r telescope)
  |> Array.of_list

(* A reflected clause as a written one, as Agda's [toAbstract] of
   [QNamed Clause] makes it: its patterns bind the telescope's variables by
   name, and its dot patterns and body are the reflected terms, checked
   where the clause compiler checks written ones. *)
let clause_node r generation value =
  let e = r.e in
  let clause = need e r.token "AGDACLAUSECLAUSE"
  and absurd_clause = need e r.token "AGDACLAUSEABSURD" in
  let telescope, patterns, body =
    match view r value with
    | VCon (id, [ telescope; patterns; body ]) when id = clause ->
        (telescope, patterns, Some body)
    | VCon (id, [ telescope; patterns ]) when id = absurd_clause ->
        (telescope, patterns, None)
    | value -> non_canonical r ~value "clause"
  in
  let names = telescope_names r telescope in
  let count = Array.length names in
  let register item =
    let key = generation.next_key in
    generation.next_key <- key + 1;
    e.generated <- Generated.add key item e.generated;
    { Parse.first = r.token; last = r.token; form = Parse.Generated key }
  in
  let generated term =
    let check (ctx : ctx) expected =
      let slots =
        Array.init count (fun index ->
            let found = Context.lookup ctx names.(count - 1 - index) in
            if found < 0 || ctx.level - 1 - found < r.origin.level then None
            else Some (ctx.level - 1 - found))
      in
      let scope = { slots; base = ctx.level; outer = r.origin } in
      unreflect { r with clause = Some scope } ctx term expected
    in
    register (Generated_term check)
  in
  let bound = Array.make count false in
  let variable index =
    if index >= count then
      unsupported e r.token "a pattern variable outside the clause telescope";
    bound.(count - 1 - index) <- true;
    names.(count - 1 - index)
  in
  let pattern_con = need e r.token "AGDAPATCON"
  and pattern_dot = need e r.token "AGDAPATDOT"
  and pattern_var = need e r.token "AGDAPATVAR"
  and pattern_lit = need e r.token "AGDAPATLIT"
  and pattern_proj = need e r.token "AGDAPATPROJ"
  and pattern_absurd = need e r.token "AGDAPATABSURD" in
  let rec pattern value =
    tick e.core;
    match view r value with
    | VCon (id, [ constructor; arguments ]) when id = pattern_con -> (
        let constructor = name r constructor in
        match (Core.global e.core constructor).definition with
        | Constructor _ ->
            P_con
              ([ constructor ], List.map argument (items r arguments), r.token)
        | _ -> raise (Failed "con applied to a name that is no constructor"))
    | VCon (id, [ term ]) when id = pattern_dot -> P_dot (generated term)
    | VCon (id, [ index ]) when id = pattern_var ->
        P_var (variable (natural r index), r.token)
    | VCon (id, [ index ]) when id = pattern_absurd ->
        ignore (variable (natural r index));
        P_absurd r.token
    | VCon (id, [ literal ]) when id = pattern_lit -> literal_pattern literal
    | VCon (id, [ _ ]) when id = pattern_proj ->
        unsupported e r.token "a generated projection pattern"
    | value -> non_canonical r ~value "pattern"
  and argument value =
    match view r value with
    | VCon (id, [ info; item ]) when id = r.kit.arg ->
        {
          visibility = argument_info r info;
          argument = None;
          pattern = pattern item;
          origin = r.token;
        }
    | value -> non_canonical r ~value "argument"
  and literal_pattern literal =
    match view r literal with
    | VCon (id, [ value ]) -> (
        match view r value with
        | VLit (Nat number) when id = r.kit.literal_nat -> (
            match (builtin e "ZERO", builtin e "SUC") with
            | Some zero, Some suc when number <= 256 ->
                let rec build count =
                  if count = 0 then P_con ([ zero ], [], r.token)
                  else
                    P_con
                      ( [ suc ],
                        [
                          {
                            visibility = Explicit;
                            argument = None;
                            pattern = build (count - 1);
                            origin = r.token;
                          };
                        ],
                        r.token )
                in
                build number
            | _ -> unsupported e r.token "this literal pattern")
        | VLit ((Text _ | Character _ | Name _) as literal)
          when id = r.kit.literal_string || id = r.kit.literal_char
               || id = r.kit.literal_name ->
            P_literal (literal, r.token)
        | _ -> unsupported e r.token "this literal pattern")
    | value -> non_canonical r ~value "literal"
  in
  let arguments = items r patterns in
  (* Keep the argument segment following each projection. The ordinary
     copattern planner peels one field at a time and checks that segment
     against the field's type, retaining its telescope bindings. *)
  let projected arg =
    let { visibility; pattern; _ } = argument arg in
    let expr = register (Generated_pattern pattern) in
    Mixfix.Leaf
      (match visibility with
      | Explicit -> expr
      | Implicit -> { expr with form = Parse.Braces expr }
      | Instance -> { expr with form = Parse.Double_braces expr })
  in
  let path, patterns =
    if
      List.exists
        (fun arg -> Option.is_some (projection r pattern_proj arg))
        arguments
    then
      let prepend (after, fields) arg =
        match projection r pattern_proj arg with
        | Some id -> ([], (id, after) :: fields)
        | None -> (projected arg :: after, fields)
      in
      (List.fold_left prepend ([], []) (List.rev arguments), [])
    else (([], []), List.map argument arguments)
  in
  (* Agda's [checkClauseTelescopeBindings]. *)
  (match
     List.filteri (fun index _ -> not bound.(index)) (Array.to_list names)
   with
  | [] -> ()
  | missing ->
      raise
        (Failed
           ("Missing bindings for telescope "
           ^ (if List.length missing = 1 then "variable " else "variables ")
           ^ String.concat ", " missing
           ^ ". All variables in the clause telescope must be bound in the \
              left-hand side.")));
  ( path,
    {
      token = r.token;
      catchall = Unmarked;
      patterns;
      with_patterns = [];
      rewrites = [];
      using_ = [];
      withs = [];
      body = Option.map generated body;
      where_ = None;
      children = [];
      used = false;
    } )

type continuation =
  | Done
  | Then of value * continuation
  | Final_local of (ctx -> unit)

(* Agda's [defineFun]: the clauses are checked as the written clauses of
   the function are, coverage and termination included. Only a function
   that the declaration may define, and that has no clauses yet, can be. *)
let define_function r name_value clauses continuation =
  let e = r.e in
  let generation = generating r "defineFun" in
  let id = declared_or_reserved r name_value in
  let spelling = spelling_of r id in
  if Hashtbl.mem generation.reserved id then
    raise (Failed ("Missing declaration for " ^ spelling));
  if not (Hashtbl.mem generation.definable id && is_pending e id) then
    unsupported e r.token "defining a function that the declaration does not";
  if clauses = [] then fail e r.token ("Missing definition for " ^ spelling);
  let nodes = List.map (clause_node r generation) clauses in
  let projected ((_, fields), _) = fields <> [] in
  (* Just as for written copatterns, the enclosing expression may fix
     implicit arguments in the signature. Only the last operation of
     the last declaration may do this. A nested computation has its
     own continuation and never sees the enclosing expression. *)
  (match (continuation, generation.scoped, e.pending) with
  | Final_local use, [ (local_id, token) ], [ (pending, _) ]
    when local_id = id && pending = id && !(r.withheld)
         && List.for_all projected nodes ->
      declare e (text e token) (global_entity id r.origin.level 0);
      generation.scoped <- [];
      let generated = e.generated in
      e.generated <- Generated.of_list [];
      Fun.protect
        ~finally:(fun () -> e.generated <- generated)
        (fun () ->
          use (hide e.defined r.origin);
          (* The use can fix both ends of a quoted function. Check the
             patterns that are ready before replaying the field bodies. *)
          ignore (Metas.settle_constructors e))
  | _ -> ());
  let outer = e.irrelevant_body in
  if Ids.mem e.session.irrelevant id then e.irrelevant_body <- true;
  Fun.protect
    ~finally:(fun () -> e.irrelevant_body <- outer)
    (fun () ->
      erased_position e (Ids.mem e.session.erased id) (fun () ->
          Definitions.checking_body e id (fun () ->
              if List.exists projected nodes then
                define_projected r r.origin id spelling
                  (List.map
                     (fun (path, (node : node)) -> (path, node.body))
                     nodes)
              else
                (* A later bind in the tactic can still constrain the
                   signature. The enclosing declaration owns these metas. *)
                Definitions.define_function ~defer_metas:generation.tactic e
                  r.origin id r.token (List.map snd nodes))));
  (* A tactic can immediately use the function in [unify], before its
     enclosing group is complete. Reject direct loops before evaluation.
     The ordinary group check still covers mutual calls. *)
  if generation.tactic then Termination.check e [ (id, r.token) ]

(* Agda's error message for [typeError]: the parts side by side. *)
let message r ctx parts =
  String.concat ""
    (List.map
       (fun part ->
         match view r part with
         | VCon (_, [ value ]) -> (
             match view r value with
             | VLit (Text (bytes, start)) -> Core.text_contents bytes start
             | VLit (Name (Defined_name id | Refixed_name (id, _))) ->
                 short_name (Core.global r.e.core id).name
             | VLit (Name (Copied_name { spelling; _ })) -> short_name spelling
             | _ when !(r.withheld) ->
                 unsupported r.e r.token
                   "an error that shows a term once a reflection is withheld"
             | value -> show r.e ctx value)
         | _ -> non_canonical r "error part")
       (items r parts))

(* A type error of the elaborator, which [catchTC] recovers from, and not a
   refusal of something agx does not support. *)
let recoverable (diagnostic : diagnostic) =
  not (String.starts_with ~prefix:"unsupported:" diagnostic.message)

type returned = Evaluated of value | With_operand of value * closure

let returned_value = function
  | Evaluated value | With_operand (value, _) -> value

let reflect_hole r ctx hole type_ =
  let meta =
    match Core.spine_view [] hole with
    | Meta meta, _ -> meta
    | _ -> raise (Internal "a tactic's hole is a metavariable")
  in
  r.holes := Generated.add meta (hole, type_, ctx.env) !(r.holes);
  let reflected =
    App (App (Con r.kit.meta, Lit (Metavariable meta)), Con r.kit.nil)
  in
  eval r.e ctx reflected

(* A constructor candidate can require a constant family to depend on a
   fresh binder. Fail that candidate before recursing on its arguments.
   Only a spine of bare variables gives an exact scope. *)
let wake_branch e =
  Core.wake e.core;
  let escapes level flex value =
    match Core.force e.core flex with
    | VFlex (_, spine) ->
        let rec collect slots = function
          | [] ->
              (* A sealed function is a neutral head here. Its own
                 clauses cannot become available to this trial. Preserve
                 genuine missing clauses and indirect blockers. *)
              let head =
                match Core.force e.core value with
                | VBlocked (id, spine, blocker)
                  when blocker = Core.undefined id
                       && (Core.global e.core id).sealed ->
                    VDef (id, spine)
                | value -> value
              in
              Core.rigid_outside e.core level slots head
          | EApp (VRigid (slot, [])) :: rest ->
              Core.tick e.core;
              collect (slot :: slots) rest
          | _ -> false
        in
        collect [] spine
    | _ -> false
  in
  List.iter
    (fun (eq : Core.postponed) ->
      if
        (not (Core.waits_on_guard e.core eq))
        && (escapes eq.level eq.left eq.right
           || escapes eq.level eq.right eq.left)
      then raise Mismatch)
    e.core.postponed

let rec run r ctx computation continuations =
  let e = r.e in
  tick e.core;
  match Core.force e.core computation with
  | VDef (id, spine) -> (
      match (List.assoc_opt id r.operations, arguments r spine) with
      | Some "AGDATCMRETURN", [ _; _; value ] -> (
          match Core.captured_operand e.core computation with
          | Some operand ->
              proceed_result r ctx (With_operand (value, operand)) continuations
          | None -> proceed r ctx value continuations)
      | Some "AGDATCMBIND", [ _; _; _; _; first; next ] ->
          run r ctx first (Then (next, continuations))
      | Some "AGDATCMUNIFY", [ left; right ] ->
          unify r ctx left right;
          if !(r.catching) > 0 then wake_branch e;
          proceed r ctx (VCon (r.unit, [])) continuations
      | Some "AGDATCMTYPEERROR", [ _; _; parts ] ->
          raise (Failed (message r ctx parts))
      | Some "AGDATCMCATCHERROR", [ _; _; first; handler ] ->
          proceed_result r ctx (catch r ctx first handler) continuations
      | Some "AGDATCMGETCONTEXT", [] ->
          proceed r ctx (eval e ctx (context r ctx)) continuations
      | Some "AGDATCMINFERTYPE", [ term ] ->
          let normalising = !(r.normalising) && can_reflect r term in
          let type_ = inferred r ctx term in
          let sort = lazy (sort_of r ctx type_) in
          let result =
            match view r term with
            | VCon (id, _) when id = r.kit.meta && not normalising ->
                (* [inferred] has checked that this is a hole from this run. *)
                withhold ~inferred_hole:true r ctx type_ sort
            | _ -> quote_value r ctx ~normalising type_ sort
          in
          proceed r ctx result continuations
      | Some "AGDATCMCHECKTYPE", [ term; type_ ]
        when match (view r term, view r type_) with
             | VCon (t, []), VCon (ty, []) ->
                 t = r.kit.unknown && ty = r.kit.unknown
             | _ -> false ->
          (* The descriptor can live in Setω. Infer its type from use,
             and check the solution against that type like a tactic hole. *)
          let domain = eval e ctx (fresh_meta e ctx) in
          let hole = Metas.typed_meta e ctx r.token domain in
          proceed r ctx (reflect_hole r ctx hole domain) continuations
      | Some "AGDATCMCHECKTYPE", [ term; type_ ] ->
          let normalising = !(r.normalising) && can_reflect r term in
          let type_ = eval e ctx (fst (type_of r ctx type_)) in
          let term = unreflect r ctx term type_ in
          proceed r ctx
            (quote_value r ctx ~normalising (eval e ctx term) (lazy type_))
            continuations
      | Some (("AGDATCMNORMALISE" | "AGDATCMREDUCE") as operation), [ term ] ->
          let type_ = eval e ctx (fresh_meta e ctx) in
          (* Both operations infer the reflected expression. Leave
             trailing hidden binders available to the reducer. *)
          let term = unreflect ~infer:true r ctx term type_ in
          (* A withheld type can have a representable normal form. Check
             for stand-ins after unquoting it in the caller's context. *)
          let value = eval e ctx term in
          let normalising =
            operation = "AGDATCMNORMALISE" && can_reflect r value
          in
          proceed r ctx
            (quote_value r ctx ~normalising value (lazy type_))
            continuations
      | Some "AGDATCMQUOTEOMEGATERM", [ type_; value ]
      | Some "AGDATCMQUOTETERM", [ _; type_; value ] ->
          let reflected =
            if mentions_stand_in r value then
              (* A lambda can close over a withheld value that its solved
                 metavariables discard. Require a fully representable normal
                 form before retaining it. Only expose it on request. *)
              let normal =
                match value with
                | VLam _ ->
                    Quotation.reflect_normal_form e ctx r.kit value (lazy type_)
                | _ -> None
              in
              match normal with
              | Some term when !(r.normalising) -> eval e ctx term
              | Some _ -> withhold r ctx value (lazy type_)
              | None ->
                  unsupported e r.token
                    "quoteTC of a value that holds a withheld term"
            else if !(r.normalising) then
              quote_value r ctx ~normalising:true value (lazy type_)
            else
              match
                Option.bind (Core.captured_operand e.core computation)
                  (fun operand ->
                    Quotation.reflect_operand
                      ~withhold:(fun v ty ->
                        quote e ctx (withhold r ctx v (lazy ty)))
                      e ctx r.kit r.token operand
                      (lazy type_))
              with
              | Some term -> eval e ctx term
              | None -> withhold r ctx value (lazy type_)
          in
          proceed r ctx reflected continuations
      | Some "AGDATCMUNQUOTETERM", [ _; type_; term ] ->
          let has_syntax = can_reflect r term in
          let body = unreflect r ctx term type_ in
          let value = eval e ctx body in
          if has_syntax then
            proceed_result r ctx
              (With_operand (value, { env = ctx.env; body }))
              continuations
          else proceed r ctx value continuations
      | Some "AGDATCMGETTYPE", [ name_value ] ->
          let id = name r name_value in
          let _, type_ =
            global_reference e ctx id
              (Quotation.free_parameters e { r.kit with outer = ctx.level } id)
          in
          proceed r ctx
            (withhold r ctx type_ (lazy (sort_of r ctx type_)))
            continuations
      | Some "AGDATCMGETDEFINITION", [ name_value ] ->
          proceed r ctx (definition r ctx (name r name_value)) continuations
      | Some "AGDATCMEXTENDCONTEXT", [ _; _; text; argument; computation ] ->
          let (binder : binder), domain = context_entry r ctx text argument in
          let inner = bind e ctx binder.name binder domain in
          (* Agda normalises the result before checking for an escape. *)
          let value = returned_value (run r inner computation Done) in
          if mentions_level e value ctx.level then
            raise
              (Failed
                 ("Local variable '" ^ (binder : binder).name
                ^ "' escaping in result of extendContext"));
          proceed r ctx value continuations
      | Some "AGDATCMINCONTEXT", [ _; _; telescope; computation ] ->
          let inner =
            List.fold_left
              (fun inner entry ->
                match view r entry with
                | VCon (_, [ text; argument ]) ->
                    let (binder : binder), domain =
                      context_entry r inner text argument
                    in
                    bind e inner binder.name binder domain
                | value -> non_canonical r ~value "telescope")
              r.origin
              (List.rev (items r telescope))
          in
          proceed_result r ctx (run r inner computation Done) continuations
      | Some "AGDATCMWITHNORMALISATION", [ _; _; flag; computation ] ->
          let previous = !(r.normalising) in
          r.normalising := boolean r flag;
          let value =
            Fun.protect
              ~finally:(fun () -> r.normalising := previous)
              (fun () -> run r ctx computation Done)
          in
          proceed_result r ctx value continuations
      | Some "AGDATCMASKNORMALISATION", [] ->
          proceed r ctx (bool_value r !(r.normalising)) continuations
      | Some "AGDATCMISMACRO", [ name_value ] ->
          proceed r ctx
            (bool_value r (Ids.mem e.session.macros (name r name_value)))
            continuations
      (* Agda's [NeedOptionAllowExec], which [catchTC] catches. agx refuses
         the option itself: the checker would run a program while it checks,
         and agx keeps process I/O out of it. *)
      | Some "AGDATCMEXEC", [ _; _; _ ] ->
          raise
            (Failed
               "Option --allow-exec needed to call external commands from \
                macros")
      | Some "AGDATCMDEBUGPRINT", [ _; _; _ ] ->
          proceed r ctx (VCon (r.unit, [])) continuations
      | Some "AGDATCMFRESHNAME", [ text ] ->
          let generation = generating r "freshName" in
          let id = reserve e (text_of r text) in
          Hashtbl.replace generation.reserved id None;
          proceed r ctx (VLit (Name (Defined_name id))) continuations
      | Some "AGDATCMDECLAREDEF", [ argument; type_ ] ->
          declare_definition r ~postulate:false argument type_;
          proceed r ctx (VCon (r.unit, [])) continuations
      | Some "AGDATCMDECLAREPOSTULATE", [ argument; type_ ] ->
          declare_definition r ~postulate:true argument type_;
          proceed r ctx (VCon (r.unit, [])) continuations
      | Some "AGDATCMDEFINEFUN", [ name_value; clauses ] ->
          define_function r name_value (items r clauses) continuations;
          proceed r ctx (VCon (r.unit, [])) continuations
      | Some _, _ ->
          unsupported e r.token
            ("the TC operation " ^ short_name (Core.global e.core id).name)
      | None, _ -> non_canonical r "type checking computation")
  | value -> non_canonical r ~value "type checking computation"

and can_reflect r value = (not !(r.withheld)) || not (mentions_stand_in r value)

and quote_value r ctx ~normalising value type_ =
  let reflected =
    if normalising then Quotation.reflect_normal_form r.e ctx r.kit value type_
    else None
  in
  match reflected with
  | Some term -> eval r.e ctx term
  | None -> withhold r ctx value type_

(* Agda's [inferExpr] of a reflected term: its type. *)
and inferred r ctx term =
  let e = r.e in
  let type_ = eval e ctx (fresh_meta e ctx) in
  ignore (unreflect ~infer:true r ctx term type_);
  type_

and sort_of r ctx type_ =
  reflected_sort r ctx (Core.quote r.e.core ctx.level type_)

and reflected_sort r ctx term =
  try VSort (Kernel.core_sort r.e ctx term)
  with Kernel.Ill_typed reason ->
    unsupported r.e r.token ("the sort of a reflected type: " ^ reason)

(* A name and a reflected [Arg Type] as a binder and its domain. *)
and context_entry r ctx text argument =
  match view r argument with
  | VCon (id, [ info; type_ ]) when id = r.kit.arg ->
      let visibility = argument_info r info in
      let domain, _ = type_of r ctx type_ in
      ({ (Core.explicit (text_of r text)) with visibility }, eval r.e ctx domain)
  | value -> non_canonical r ~value "argument"

and boolean r value =
  match (view r value, builtin r.e "TRUE", builtin r.e "FALSE") with
  | VCon (id, []), Some found, _ when id = found -> true
  | VCon (id, []), _, Some found when id = found -> false
  | value, _, _ -> non_canonical r ~value "boolean"

and bool_value r flag =
  VCon (need r.e r.token (if flag then "TRUE" else "FALSE"), [])

(* Agda's [getDefinition]. A function's clauses are withheld: agx's case
   trees are not the clauses Agda reflects. *)
and definition r ctx id =
  let e = r.e in
  let constructor name fields = VCon (need e r.token name, List.rev fields) in
  let names ids =
    eval e ctx
      (Quotation.list r.kit
         (List.map (fun id -> Lit (Name (Defined_name id))) ids))
  in
  match (Core.global e.core id).definition with
  | Datatype _ -> (
      let info = Core.datatype_info e.core id in
      let free =
        Quotation.free_parameters e { r.kit with outer = ctx.level } id
      in
      match datatype_of e id with
      | Some { record = true; _ } ->
          let constructor_id = info.constructors.(0) in
          let rec fields count type_ binders =
            if count = 0 then List.rev binders
            else
              match Core.force e.core type_ with
              | VPi (binder, _, closure) ->
                  fields (count - 1)
                    (Core.instantiate e.core closure Quotation.left_out)
                    (binder :: binders)
              | _ -> raise (Internal "record constructor telescope")
          in
          let _, rest =
            Quotation.skip e info.parameters
              (Core.global e.core constructor_id).type_value
          in
          let binders = fields (Array.length info.projections) rest [] in
          let projections =
            List.mapi
              (fun index (binder : binder) ->
                Quotation.arg r.kit binder
                  (Lit (Name (Defined_name info.projections.(index)))))
              binders
          in
          constructor "AGDADEFINITIONRECORDDEF"
            [
              VLit (Name (Defined_name constructor_id));
              eval e ctx (Quotation.list r.kit projections);
            ]
      | _ ->
          constructor "AGDADEFINITIONDATADEF"
            [
              VLit (Nat (info.parameters - free));
              names (Array.to_list info.constructors);
            ])
  | Constructor _ ->
      let quantity =
        if Ids.mem e.session.erased id then r.kit.quantity_zero
        else r.kit.quantity
      in
      constructor "AGDADEFINITIONDATACONSTRUCTOR"
        [
          VLit (Name (Defined_name (constructor_of e id).datatype));
          VCon (quantity, []);
        ]
  | Axiom -> constructor "AGDADEFINITIONPOSTULATE" []
  | Function _ when id = e.session.set_id ->
      constructor "AGDADEFINITIONPRIMITIVE" []
  | Primitive _ -> constructor "AGDADEFINITIONPRIMITIVE" []
  | Function _ -> constructor "AGDADEFINITIONFUNDEF" [ withheld_value r ]

(* Whether [value] holds a withheld term. *)
and mentions_stand_in r value =
  let e = r.e in
  let rec go value =
    tick e.core;
    match Core.force e.core value with
    | VCall _ | VField_transport _ -> assert false
    | VDef (id, _) when id = Core.erased -> true
    | VRigid (_, spine)
    | VFlex (_, spine)
    | VDef (_, spine)
    | VBlocked (_, spine, _) ->
        List.exists (function EApp value -> go value | EProj _ -> false) spine
    | VCon (_, fields) -> List.exists go fields
    | VLam (_, closure) -> List.exists go closure.env
    | VPi (_, domain, closure) -> go domain || List.exists go closure.env
    | VSort _ | VLit _ | VLevel _ -> false
  in
  go value

(* Whether [value] mentions the variable at [level]. *)
and mentions_level e value level =
  let quoted = Core.quote e.core (level + 1) value in
  Core.free_in 0 quoted

and proceed r ctx value = function
  | Done | Final_local _ -> Evaluated value
  | Then (next, rest) -> run r ctx (Core.apply r.e.core next value) rest

and proceed_result r ctx result continuations =
  match (result, continuations) with
  | Evaluated value, _ -> proceed r ctx value continuations
  | With_operand (value, operand), Then (next, rest) ->
      run r ctx (Core.apply_with_operand r.e.core next value operand) rest
  | With_operand _, (Done | Final_local _) -> result

(* Agda's [getContext]: the variables of the context, innermost first. A
   slot that a clause defines to a value is not a variable. The names and
   argument information are Agda's. The types are withheld: Agda reflects
   each as the unreduced term it holds, and agx holds evaluated types, so
   [IsJust nothing] would be [⊥]. A withheld type is a stand-in that no
   computation can take apart, and once one is handed out, any computation
   that is not canonical is refused rather than rejected. *)
and context r ctx =
  let e = r.e in
  let pair =
    (Core.datatype_info e.core (need e r.token "SIGMA")).constructors.(0)
  in
  let rec entries slot binders telescope env =
    match (binders, telescope, env) with
    | ( (binder : binder) :: binders,
        (type_ : term Lazy.t) :: telescope,
        value :: env ) -> (
        tick e.core;
        let rest () = entries (slot - 1) binders telescope env in
        match value with
        | VRigid (found, []) when found = slot ->
            let name = if binder.name = "" then "_" else binder.name in
            let type_ = Lazy.force type_ in
            let inner = Context.truncate ctx slot in
            let sort = lazy (reflected_sort r inner type_) in
            let stand = withhold r inner (eval e inner type_) sort in
            Quotation.construct pair
              [
                Lit (Core.text name);
                Quotation.arg r.kit binder (Core.quote e.core ctx.level stand);
              ]
            :: rest ()
        | _ -> rest ())
    | _ -> []
  in
  Quotation.list r.kit
    (entries (ctx.level - 1) ctx.binders ctx.telescope ctx.env)

(* Agda's [tcUnify] checks the two sides at a common type. A projected
   lambda needs the record type before its clauses can be planned. Use
   the type supplied by the hole on the right in that case. *)
and unify r ctx left right =
  let e = r.e in
  let type_ = eval e ctx (fresh_meta e ctx) in
  let left, right =
    match Core.force e.core left with
    | VCon (id, _)
      when id = Lazy.force r.pattern_lambda
           &&
           match Core.force e.core right with
           | VCon (tag, _) -> tag = r.kit.meta
           | _ -> false ->
        let right = unreflect r ctx right type_ in
        (unreflect r ctx left type_, right)
    | _ ->
        let left = unreflect r ctx left type_ in
        (left, unreflect r ctx right type_)
  in
  (try Core.equate e.core ctx.level (eval e ctx left) (eval e ctx right)
   with Mismatch ->
     raise
       (Failed
          (show e ctx (eval e ctx left) ^ " != " ^ show e ctx (eval e ctx right))));
  remember r ctx left right;
  remember r ctx right left

(* Keep the term that [unify] gave a hole, for [quoteTerm]. *)
and remember r ctx hole term =
  match Core.spine_view [] hole with
  | Meta meta, _ -> (
      match Generated.find_opt meta !(r.holes) with
      | Some (written, _, _) when written == hole ->
          r.e.unquoted <-
            (meta, (hole, term, ctx.level))
            :: List.remove_assoc meta r.e.unquoted
      | _ -> ())
  | _ -> ()

(* Check what the computation left that can be checked now: the types of
   the solutions it found and the lambdas whose domains they settled. Agda
   checks both at once, inside [catchTC]; agx defers them. The obligations
   from before the computation, [earlier] and [constructors], are left for
   later. *)
and settle_new r earlier constructors =
  let e = r.e in
  (* New obligations are put in front of the earlier ones. *)
  let rec fresh earlier = function
    | obligations when obligations == earlier -> []
    | obligation :: rest -> obligation :: fresh earlier rest
    | [] -> []
  in
  e.obligations <- fresh earlier e.obligations;
  Fun.protect
    ~finally:(fun () -> e.obligations <- e.obligations @ earlier)
    (fun () -> Metas.settle e);
  e.constructor_obligations <- fresh constructors e.constructor_obligations;
  Fun.protect
    ~finally:(fun () ->
      e.constructor_obligations <- e.constructor_obligations @ constructors)
    (fun () -> ignore (Metas.settle_constructors e))

(* [catchTC first handler]: the effects of a failed [first] are undone, as
   Agda restores its state. Unguarded level equations can follow the
   computation. Other unresolved constraints still prevent a commit. *)
and catch r ctx first handler =
  let e = r.e in
  let result = ref None in
  let pending = ref [] in
  (* Nested alternatives can wake their parents' equations. Keep unrelated
     equations from the enclosing declaration outside the outermost trial. *)
  let outer = e.core.postponed in
  let saved = if !(r.catching) = 0 then [] else outer in
  let holes = !(r.holes) and withheld = !(r.withheld) in
  let stand_ins = Hashtbl.length r.stand_ins in
  let obligations = e.obligations
  and unquoted = e.unquoted
  and constructor_obligations = e.constructor_obligations
  and instance_obligations = e.instance_obligations
  and warnings = e.warnings in
  let restore () =
    r.holes := holes;
    r.withheld := withheld;
    for key = Hashtbl.length r.stand_ins - 1 downto stand_ins do
      Hashtbl.remove r.stand_ins key
    done;
    e.obligations <- obligations;
    e.unquoted <- unquoted;
    e.constructor_obligations <- constructor_obligations;
    e.instance_obligations <- instance_obligations;
    e.warnings <- warnings
  in
  match
    Core.trial ~commit:true r.e.core (fun () ->
        e.core.postponed <- saved;
        incr r.catching;
        Fun.protect ~finally:(fun () -> decr r.catching) @@ fun () ->
        try
          result := Some (run r ctx first Done);
          settle_new r obligations constructor_obligations;
          (* Retry only the equations introduced by this branch. *)
          let rec recent acc pending =
            if pending == saved then List.rev acc
            else
              match pending with
              | [] ->
                  unsupported e r.token
                    "catchTC across a changed constraint queue"
              | eq :: rest ->
                  Core.tick e.core;
                  recent (eq :: acc) rest
          in
          e.core.postponed <- recent [] e.core.postponed;
          match Core.retry e.core with
          | Some _ -> raise Mismatch
          | None ->
              (* A bound such as [a = a ⊔ b] can be settled by a later
                 [unify]. Preserve the exact queue tail required by the
                 trial, then return the bounds to its caller on success. *)
              let level_bound (p : Core.postponed) =
                Core.tick e.core;
                (not p.guarded)
                &&
                match (Core.force e.core p.left, Core.force e.core p.right) with
                | VLevel _, (VFlex _ | VRigid _ | VLevel _)
                | (VFlex _ | VRigid _), VLevel _ ->
                    true
                | _ -> false
              in
              if List.for_all level_bound e.core.postponed then (
                pending := e.core.postponed;
                e.core.postponed <- outer)
        with
        | Failed _ -> raise Mismatch
        | Error diagnostic when recoverable diagnostic -> raise Mismatch)
  with
  | Fits ->
      e.core.postponed <- !pending @ e.core.postponed;
      Option.get !result
  | Different ->
      restore ();
      run r ctx handler Done
  | Waits ->
      unsupported r.e r.token "catchTC of a computation that leaves constraints"

let start e ctx token =
  let unit_type = need e token "UNIT" in
  {
    e;
    token;
    kit = Quotation.kit e token ~outer:ctx.level;
    holes = ref (Generated.of_list []);
    unit = (Core.datatype_info e.core unit_type).constructors.(0);
    operations =
      List.filter_map
        (fun operation ->
          Option.map (fun id -> (id, operation)) (builtin e operation))
        Pragmas.reflection_operations;
    pattern_lambda = lazy (need e token "AGDATERMEXTLAM");
    withheld = ref false;
    stand_ins = Hashtbl.create 4;
    normalising = ref false;
    origin = ctx;
    inserted = [];
    generation = lazy (new_generation ~tactic:true);
    catching = ref 0;
    clause = None;
  }

let capture_operands e (execute @ local) =
  match builtin e "AGDATCMQUOTETERM" with
  | Some quotation ->
      Core.with_operand_capture
        ?omega_quotation:(builtin e "AGDATCMQUOTEOMEGATERM")
        e.core ~quotation
        ~return:(builtin e "AGDATCMRETURN")
        execute
  | None -> execute ()

let check_generated r generation =
  let e = r.e and token = r.token in
  (* Agda's [isDefined] for each name the declaration told. *)
  List.iter
    (fun id ->
      let spelling = spelling_of r id in
      if Hashtbl.mem generation.reserved id then
        fail e token ("Unbound name: " ^ spelling)
      else
        match (Core.global e.core id).definition with
        | Function { tree = None; _ } when is_pending e id ->
            fail e token ("Missing definition for " ^ spelling)
        | _ -> ())
    (List.rev generation.told)

(* Agda's [unquoteTactic]: run [tactic] on [hole], a new metavariable of
   [type_] applied to the context, reflected as [meta x []]. *)
let run_on_hole r ctx (tactic @ local) hole type_ =
  let e = r.e in
  let reflected = reflect_hole r ctx hole type_ in
  let execute () =
    let computation = tactic reflected in
    ignore (run r ctx computation Done);
    if Lazy.is_val r.generation then check_generated r (Lazy.force r.generation)
  in
  let generated = e.generated in
  Fun.protect
    ~finally:(fun () -> e.generated <- generated)
    (fun () ->
      try capture_operands e execute
      with Failed message -> fail e r.token message) [@nontail]

(* The tactic of an omitted argument. *)
let run_tactic e ctx token tactic hole type_ =
  run_on_hole (start e ctx token) ctx (Core.apply e.core tactic) hole type_

(* [unquote tactic] against [expected]: the tactic, of type [Term → TC ⊤], is
   run on a new hole of type [expected], which is the result. *)
let unquote e ctx token tactic expected =
  let tactic =
    Expression.check_tree e ctx tactic
      (eval e ctx (Quotation.tactic_type e token))
  in
  let r = start e ctx token in
  let hole = Metas.typed_meta e ctx token expected in
  run_on_hole r ctx (Core.apply_tactic e.core ctx.env tactic) hole expected;
  hole

(* Agda's application of a macro: [m a₁ … aₙ] is [unquote (m a₁' … aₖ')]
   applied to [aₖ₊₁ … aₙ], where [a₁ … aₖ] are the arguments that fill the
   macro's telescope without its last argument, the hole. An argument whose
   domain is written [Term] is [quoteTerm aᵢ], one whose domain is [Name] is
   [quote aᵢ], and others are as written. [expected] is the type of the
   result when no arguments are left. *)
let macro e ctx (atom : Parse.expr) trees expected =
  let token = atom.first in
  let entity = Option.get (Heads.macro_entity e ctx atom) in
  let id, prefix =
    match entity with
    | Global { id; prefix; _ } -> (id, min prefix ctx.level)
    | _ -> raise (Internal "a macro is a global")
  in
  let term_type = builtin e "AGDATERM" and name_type = builtin e "QNAME" in
  (* The telescope as written, after the parameters supplied from the
     context and without the hole. *)
  let rec telescope skip = function
    | Pi (_, _, codomain) when skip > 0 -> telescope (skip - 1) codomain
    | Pi (binder, domain, (Pi _ as codomain)) ->
        (binder, domain) :: telescope 0 codomain
    | _ -> []
  in
  let quoting (domain : term) (argument : Operators.argument) =
    match (domain, argument.arg_tree) with
    | Def found, tree when Some found = term_type ->
        {
          argument with
          arg_checker =
            Some
              (fun ctx expected ->
                let term, type_ = Expression.infer_tree e ctx tree in
                let reflected, reflected_type =
                  Quotation.quote_term e ctx token term type_
                in
                Session.unify e ctx token reflected_type expected;
                reflected);
        }
    | Def found, Mixfix.Leaf name when Some found = name_type ->
        {
          argument with
          arg_checker =
            Some
              (fun ctx expected ->
                let literal, type_ = Heads.name_literal e ctx token name in
                Session.unify e ctx token type_ expected;
                Lit literal);
        }
    | Def found, _ when Some found = name_type ->
        fail e token "quote: not a defined name"
    | _, Mixfix.Leaf atom ->
        (* A macro can determine both ends of a function through checkType
           on its hole. Checking a pair pattern too soon would fix the
           result family using projections of the input. *)
        let rec inside (expr : Parse.expr) =
          match expr.form with
          | Parse.Paren inner -> inside inner
          | Parse.Lambda
              ( { pattern = Some _; visibility = Explicit; type_ = None; _ } :: _,
                _ ) ->
              {
                argument with
                arg_checker =
                  Some
                    (fun ctx expected ->
                      if Expression.waits_for_telescope e ctx expected then
                        Expression.postpone_lambda e ctx expr expected
                      else Expression.check e ctx expr expected);
              }
          | _ -> argument
        in
        inside atom
    | _ -> argument
  in
  (* Agda's [insertImplicit]: a hidden binder that no argument names is
     skipped; an argument that fits no binder ends the macro's arguments. *)
  let rec split binders (trees : Parse.expr Mixfix.tree list) taken =
    match (binders, trees) with
    | [], _ | _, [] -> (List.rev taken, trees)
    | ((binder : binder), domain) :: rest, tree :: later -> (
        let argument = Operators.argument_of e tree in
        let fits =
          argument.arg_visibility = binder.visibility
          &&
          match argument.arg_name with
          | None -> true
          | Some name -> String.equal name binder.name
        in
        if fits then split rest later (quoting domain argument :: taken)
        else
          match binder.visibility with
          | Explicit -> (List.rev taken, trees)
          | Implicit | Instance -> split rest trees taken)
  in
  let arguments, rest =
    split (telescope prefix (Core.global e.core id).type_) trees []
  in
  let head, head_type =
    match Heads.head_of_entity e ctx token entity with
    | Head_term (term, type_) -> (term, type_)
    | _ -> raise (Internal "a macro is a global")
  in
  let tactic =
    Heads.check_application ~check:Expression.check_argument
      ~apply:Expression.apply_arguments e ctx token head head_type arguments
      (eval e ctx (Quotation.tactic_type e token))
  in
  let r = start e ctx token in
  match (expected, rest) with
  | Some expected, [] ->
      let hole = Metas.typed_meta e ctx token expected in
      run_on_hole r ctx (Core.apply_tactic e.core ctx.env tactic) hole expected;
      (hole, expected, [])
  | _ ->
      (* Agda's [unquote v a b]: the hole is a function of new types, the
         arguments are checked against them, and then the tactic runs. *)
      let rest = List.map (Operators.argument_of e) rest in
      let rec telescope inner = function
        | [] -> fresh_meta e inner
        | (argument : Operators.argument) :: later ->
            let binder =
              { (Core.explicit "x") with visibility = argument.arg_visibility }
            in
            let domain =
              Metas.typed_meta e inner token
                (VSort (Sizes.open_sort e (Metas.fresh_universe_level e inner)))
            in
            Pi
              ( binder,
                domain,
                telescope (bind e inner "x" binder (eval e inner domain)) later
              )
      in
      let hole_type = eval e ctx (telescope ctx rest) in
      let hole = Metas.typed_meta e ctx token hole_type in
      let applied, type_ =
        Expression.apply_arguments e ctx token hole hole_type rest
      in
      (* As Agda checks the application against the type, before the
         tactic runs. *)
      Option.iter (Session.unify e ctx token type_) expected;
      run_on_hole r ctx (Core.apply_tactic e.core ctx.env tactic) hole hole_type;
      (applied, type_, [])

(* [TC ⊤]. *)
let tc_unit e token =
  App
    ( App (Def (need e token "AGDATCM"), Def Core.level_zero),
      Def (need e token "UNIT") )

(* Agda's [unquoteDecl x₁ … xₙ = m] and [unquoteDef x₁ … xₙ = m]. In [m],
   checked in compile-time mode against [TC ⊤], each [xᵢ] stands for its
   [Name]. [unquoteDecl] makes the names, which [m] must declare and define;
   [unquoteDef] takes the functions whose signatures are waiting for their
   clauses, which [m] must define. [m] runs in the context of the
   declaration, and every definition it generates is checked as a written
   one is. *)
let declarations ?before_final_clauses e ctx token (kind : Parse.unquote) names
    value =
  (match kind with
  | Parse.Unquote_data -> unsupported e token "unquoteDecl data"
  | Parse.Unquote_decl | Parse.Unquote_def -> ());
  let generation = new_generation ~tactic:false in
  let ids =
    List.map
      (fun name_token ->
        let spelling = text e name_token in
        match kind with
        | Parse.Unquote_def -> (
            match Definitions.function_of e spelling with
            | Some id
              when match (Core.global e.core id).definition with
                   | Function { tree = None; _ } -> true
                   | _ -> false ->
                Hashtbl.replace generation.definable id ();
                id
            | _ ->
                fail e name_token
                  ("Missing type signatures for unquoteDef " ^ spelling))
        | Parse.Unquote_decl | Parse.Unquote_data ->
            fresh e name_token spelling Definition;
            let id = reserve e spelling in
            Hashtbl.replace generation.reserved id (Some name_token);
            generation.scoped <- (id, name_token) :: generation.scoped;
            id)
      names
  in
  generation.told <- List.rev ids;
  let name_type = VDef (need e token "QNAME", []) in
  let inner =
    List.fold_left2
      (fun inner name_token id ->
        let spelling = text e name_token in
        Context.define e.core inner spelling (Core.explicit spelling) name_type
          (VLit (Name (Defined_name id))))
      ctx names ids
  in
  let computation =
    erased_position e true (fun () ->
        Expression.check e inner value (eval e inner (tc_unit e token)))
  in
  let r = { (start e ctx token) with generation = Lazy.from_val generation } in
  let continuation =
    match before_final_clauses with None -> Done | Some use -> Final_local use
  in
  Fun.protect
    ~finally:(fun () -> e.generated <- Generated.of_list [])
    (fun () ->
      (try
         capture_operands e (fun () ->
             ignore (run r ctx (eval e inner computation) continuation))
       with Failed message -> fail e token message);
      check_generated r generation);
  List.iter
    (fun (id, name_token) ->
      declare e (text e name_token) (global_entity id ctx.level 0))
    (List.rev generation.scoped)
