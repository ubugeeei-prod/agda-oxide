open Core
open Context
open Session
open Patterns

(* A function whose result is a record can be defined by giving each field of
   the result: [fst (pair n) = …] and [snd (pair n) = …] define [pair]. Each
   field becomes a function of its own over the arguments of [pair], and
   [pair] is the record's constructor applied to those functions. For a record
   with eta-equality that is the function the clauses describe, because every
   value of the record is its constructor applied to its projections.

   A value of a coinductive record cannot be unfolded like that: it may be
   infinite. Such a definition, as one of any record without eta, is a
   [Copattern] leaf that stays stuck until it is projected, and the
   projection runs the function of that field. *)

type part = {
  index : int;
  auxiliary : int;
  name : string;
  token : int;
  irrelevant : bool;
  first : int;
  last : int;
  clauses : (int * Parse.clause * lhs) list;
}

let projected (_, _, lhs) = match lhs with Lhs_field _ -> true | _ -> false

(* A split can determine that just one branch returns a record. Group
   projections with identical argument patterns into a copattern
   lambda checked at the refined branch type. Keep all field patterns
   and bodies for the ordinary projection planner. *)
let mixed_branches e ctx clauses =
  let same left right =
    match (left, right) with
    | Mixfix.Leaf (a : Parse.expr), Mixfix.Leaf (b : Parse.expr)
      when a.last - a.first = b.last - b.first ->
        let rec tokens i =
          if i > a.last then true
          else (
            Core.tick e.core;
            String.equal (text e i) (text e (b.first + i - a.first))
            && tokens (i + 1))
        in
        tokens a.first
    | _ -> false
  in
  let mentions spelling = function
    | Mixfix.Leaf (expr : Parse.expr) ->
        let rec mentions i =
          i <= expr.last
          &&
          (Core.tick e.core;
           String.equal (text e i) spelling || mentions (i + 1))
        in
        mentions expr.first
    | _ -> true
  in
  let field args (clause : Parse.clause) ids (atom : Parse.expr) after =
    let token = atom.first in
    (* The lambda resolves its projections inside the branch. Do not
       reinterpret a field as a dot pattern under a shadowing binder. *)
    let spelling = text e token in
    if
      clause.where_ <> None || clause.withs <> [] || clause.rewrites <> []
      || clause.using_ <> [] || clause.with_patterns <> []
      || List.exists (mentions spelling) args
      || not
           (match field_of e ctx atom with
           | Some (id, _) -> ids = [ id ]
           | _ -> false)
    then unsupported e token "a mixed projection clause in this form";
    let argument = function
      | Mixfix.Leaf expr -> expr
      | _ -> unsupported e token "an operator pattern after a mixed projection"
    in
    let patterns =
      { atom with form = Parse.Dot atom } :: List.map argument after
    in
    { Parse.patterns; body = clause.rhs }
  in
  (* Unroll nested projections to the same sequence of dotted fields
     that a copattern lambda would contain. Resolve each field before
     lowering, and never move it past an intervening binder. *)
  let flatten (token, clause, lhs) =
    let rec collect suffix = function
      | Lhs_field ((Lhs_name (_, _, args) as root), ids, atom, []) ->
          let after =
            List.concat_map
              (fun (ids, atom, after) ->
                Core.tick e.core;
                let part = field args clause ids atom after in
                List.map (fun pattern -> Mixfix.Leaf pattern) part.patterns)
              suffix
          in
          Lhs_field (root, ids, atom, after)
      | Lhs_field ((Lhs_field (_, _, _, []) as inner), ids, atom, after) ->
          Core.tick e.core;
          collect ((ids, atom, after) :: suffix) inner
      | _ -> lhs
    in
    match lhs with
    | Lhs_field (Lhs_field _, _, _, _) -> (token, clause, collect [] lhs)
    | _ -> (token, clause, lhs)
  in
  (* Cross another branch only when the first differing argument
     selects distinct constructors of the same datatype. An ordinary
     clause or a possibly overlapping pattern remains a barrier. *)
  let constructor = function
    | Mixfix.Leaf ({ Parse.form = Parse.Ident | Parse.Paren _; _ } as atom) -> (
        match pattern_of e ctx atom with
        | P_con ([ id ], _, _) -> Some id
        | _ -> None)
    | _ -> None
  in
  let rec disjoint left right =
    Core.tick e.core;
    match (left, right) with
    | a :: more, b :: rest when same a b -> disjoint more rest
    | a :: _, b :: _ -> (
        match (constructor a, constructor b) with
        | Some x, Some y when x <> y ->
            (constructor_of e x).datatype = (constructor_of e y).datatype
        | _ -> false)
    | _ -> false
  in
  (* One field can spell out a leading implicit parameter. Keep that
     pattern for the regular telescope check, and never introduce
     its name into a field that already uses the spelling. *)
  let explicit_name = function
    | Mixfix.Leaf
        {
          Parse.form =
            Parse.Braces
              { form = Parse.Named (_, ({ form = Parse.Ident; _ } as atom)); _ };
          _;
        }
      :: rest
      when atom.first = atom.last
           && match pattern_of e ctx atom with P_var _ -> true | _ -> false ->
        Some (text e atom.first, rest)
    | _ -> None
  in
  let absent name (clause : Parse.clause) =
    let unused (expr : Parse.expr) =
      let rec check i =
        Core.tick e.core;
        i > expr.last || ((not (String.equal name (text e i))) && check (i + 1))
      in
      check expr.first
    in
    unused clause.lhs && Option.fold ~none:true ~some:unused clause.rhs
  in
  let merge arguments previous args clause =
    if List.equal same arguments args then Some arguments
    else
      match (explicit_name arguments, explicit_name args) with
      | Some (name, rest), None
        when List.equal same rest args && absent name clause ->
          Some arguments
      | None, Some (name, rest)
        when List.equal same arguments rest
             && List.for_all (absent name) previous ->
          Some args
      | _ -> None
  in
  (* In [fst (f true x y)] and [snd (f true x .x) refl] only the
     constructor selects the outer branch. Keep the trailing patterns
     in the field clauses so splitting on [refl] can force [.x]. *)
  let split args following =
    let rec take suffix = function
      | Mixfix.Leaf ({ Parse.form = Ident | Underscore | Dot _; _ } as expr)
        :: rest
        when match argument_form expr with
             | #(_, (Braces _ | Double_braces _)) -> false
             | _ -> (
                 match pattern_of e ctx expr with
                 | P_var _ | P_wild | P_dot _ -> true
                 | _ -> false) ->
          Core.tick e.core;
          take (expr :: suffix) rest
      | head :: _ as reversed
        when suffix <> [] && Option.is_some (constructor head) ->
          let prefix = List.rev reversed in
          (* Do not collapse a projection in front of a possible catch-all.
             A whole-value clause may still need the trailing arguments. *)
          if
            List.for_all
              (fun (_, _, lhs) ->
                Core.tick e.core;
                match lhs with
                | Lhs_name (_, _, other) -> disjoint prefix other
                | Lhs_field _ -> true
                | Lhs_ellipsis -> false)
              following
          then (prefix, suffix)
          else (args, [])
      | _ -> (args, [])
    in
    take [] (List.rev args)
  in
  let branch args prefix suffix clause ids at after =
    let part = field args clause ids at after in
    (* An inner binder cannot shadow an outer variable or capture a
       reference in an earlier dot pattern. Check nested patterns too. *)
    let check name token =
      if List.exists (mentions name) prefix then
        unsupported e token "a shadowed variable in a mixed projection clause"
    in
    let rec names pattern =
      Core.tick e.core;
      match pattern with
      | P_var (name, token) -> check name token
      | P_as (name, token, nested) ->
          check name token;
          names nested
      | P_con (_, children, _) ->
          List.iter (fun (child : arg_pattern) -> names child.pattern) children
      | P_dot _ | P_literal _ | P_wild | P_absurd _ -> ()
    in
    List.iter (fun arg -> names (pattern_of e ctx arg)) suffix;
    List.iter (fun arg -> names (argument_pattern e ctx arg).pattern) after;
    { part with patterns = suffix @ part.patterns }
  in
  let rec collect name arguments previous fields skipped = function
    | ((_, clause, Lhs_field (Lhs_name (other, _, args), ids, token, after)) as
       entry)
      :: rest as all
      when String.equal name other -> (
        let prefix, suffix = split args rest in
        match merge arguments previous prefix clause with
        | Some arguments ->
            collect name arguments (clause :: previous)
              (branch args prefix suffix clause ids token after :: fields)
              skipped rest
        | None when disjoint arguments prefix ->
            collect name arguments previous fields (entry :: skipped) rest
        | None -> (arguments, List.rev fields, List.rev_append skipped all))
    | rest -> (arguments, List.rev fields, List.rev_append skipped rest)
  in
  let rec group acc = function
    | [] -> List.rev acc
    | (token, clause, Lhs_field (Lhs_name (name, head, args), ids, at, after))
      :: rest ->
        let prefix, suffix = split args rest in
        let args, fields, rest =
          collect name prefix [ clause ]
            [ branch args prefix suffix clause ids at after ]
            [] rest
        in
        let rhs =
          {
            Parse.first = at.first;
            last = at.last;
            form = Parse.Ext_lambda (None, fields);
          }
        in
        group
          ((token, { clause with rhs = Some rhs }, Lhs_name (name, head, args))
          :: acc)
          rest
    | (token, _, Lhs_field _) :: _ ->
        unsupported e token "a nested mixed projection"
    | entry :: rest -> group (entry :: acc) rest
  in
  group [] (List.map flatten clauses)

let hidden_pattern (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Leaf atom -> (
      let #(_, form) = argument_form atom in
      match form with
      | Parse.Braces _ | Parse.Double_braces _ -> true
      | _ -> false)
  | _ -> false

(* Match the written prefix against the function telescope only. Read
   visibility and labels without elaborating constructor patterns twice.
   As in [argument_pattern], only a bare name can be a hidden pun. *)
let remaining_prefix e arity binders before =
  let shape tree =
    let hidden modifier visibility (inner : Parse.expr) =
      let label =
        match inner.form with
        | Parse.Named (name, _) -> Some (text e name)
        | Parse.Ident
          when modifier = `Plain && inner.first = inner.last
               && Options.hidden_argument_puns e.options ->
            Some (text e inner.first)
        | _ -> None
      in
      (visibility, label)
    in
    match tree with
    | Mixfix.Leaf atom -> (
        let #(modifier, form) = argument_form atom in
        match form with
        | Parse.Braces inner -> hidden modifier Implicit inner
        | Parse.Double_braces inner -> hidden modifier Instance inner
        | _ -> (Explicit, None))
    | _ -> (Explicit, None)
  in
  let rec align count (binders : binder list) patterns =
    match patterns with
    | [] -> count
    | tree :: rest ->
        let visibility, argument = shape tree in
        let origin = Operators.tree_token e tree in
        let rec seek count (binders : binder list) =
          Core.tick e.core;
          match binders with
          | binder :: tail when matches_argument binder visibility argument ->
              align (count - 1) tail rest
          | binder :: tail when binder.visibility <> Explicit ->
              seek (count - 1) tail
          | _ ->
              fail e origin
                "unexpected hidden argument pattern before projection"
        in
        seek count binders
  in
  align arity (List.rev (take arity binders)) before

(* The field's first hidden pattern must not match a hidden argument
   of the function, even when their labels coincide. The context lists
   the function's final binders first. Prepend their wildcards in reverse
   order, stopping before the enclosing module's parameters. *)
let separate_hidden e token arity binders after =
  let wildcard : Parse.expr =
    { first = token; last = token; form = Parse.Underscore }
  in
  let rec insert remaining (binders : binder list) patterns =
    match binders with
    | binder :: rest when remaining > 0 && binder.visibility <> Explicit ->
        Core.tick e.core;
        let form =
          if binder.visibility = Instance then Parse.Double_braces wildcard
          else Parse.Braces wildcard
        in
        insert (remaining - 1) rest
          (Mixfix.Leaf { wildcard with form } :: patterns)
    | _ -> patterns
  in
  insert arity binders after

(* Take the innermost projection off a clause head: [π (f p̄) q̄] becomes the
   head [g p̄ q̄] of a clause of the function [g] that defines the field [π]
   of [f]. Projections around it stay in place and are taken off when [g] is
   defined in its turn. *)
let rec peel = function
  | Lhs_field (Lhs_name (_, head, before), field, token, after) ->
      Some
        ( field,
          token.first,
          before,
          after,
          fun name suffix -> Lhs_name (name, head, before @ suffix) )
  | Lhs_field (inner, field, token, after) ->
      Option.map
        (fun (first, first_token, before, innermost, rebuild) ->
          ( first,
            first_token,
            before,
            innermost,
            fun name suffix ->
              Lhs_field (rebuild name suffix, field, token, after) ))
        (peel inner)
  | Lhs_name _ | Lhs_ellipsis -> None

let rec open_result e (ctx : ctx) type_ =
  match Core.force e.core type_ with
  | VPi (binder, domain, closure) ->
      let variable = VRigid (ctx.level, []) in
      open_result e
        (bind e ctx "" binder domain)
        (Core.instantiate e.core closure variable)
  | result -> (ctx, result)

(* Split the clauses of [id] by the field they define, declare a function for
   each field, and make [id] the constructor applied to those functions. The
   parts come back in the order their fields are first given. *)
let plan ~path_field e (ctx : ctx) id name head
    (clauses : (int * Parse.clause * lhs) list) =
  let target = ref (Core.global e.core id).type_value in
  for slot = 0 to ctx.level - 1 do
    target := instantiate_pi e !target (slot_value ctx slot)
  done;
  (* Each interval pattern opens a path before the projection selects a
     field. Retain both faces of each dimension for the completed body. *)
  let rec open_paths (inner : ctx) result boundaries =
    let inner, result = open_result e inner result in
    match path_type e result with
    | None -> (inner, result, boundaries)
    | Some (_, family, x, y) ->
        Core.tick e.core;
        let interval = interval_type e head in
        open_paths
          (bind e inner "" (Core.explicit "") interval)
          (Core.apply e.core family (VRigid (inner.level, [])))
          ((inner, family, x, y) :: boundaries)
  in
  let inner, result, boundaries = open_paths ctx !target [] in
  let not_a_record () =
    fail e head
      (Printf.sprintf
         "%s cannot be defined by projections: its result type %s is not a \
          record type"
         name (show e inner result))
  in
  let data, info, spine =
    match result with
    | VDef (data, spine) -> (
        match datatype_of e data with
        | Some info when info.record && info.defined -> (data, info, spine)
        | _ -> not_a_record ())
    | _ -> not_a_record ()
  in
  let lazy_ = (not info.eta) || Ids.mem e.session.coinductive data in

  (* A record that clauses can match on without eta could then tell a
     value by copatterns from its constructor. *)
  if lazy_ && not (Ids.mem e.session.unmatchable data) then
    fail e head
      (Printf.sprintf "Copattern matching is disabled for record %s"
         (Core.short_name (Core.global e.core data).name));
  let arity = inner.level - ctx.level in
  let explicit =
    List.length
      (List.filter
         (fun (binder : binder) -> binder.visibility = Explicit)
         (take arity inner.binders))
  in
  let ends_hidden =
    match inner.binders with
    | binder :: _ when arity > 0 -> binder.visibility <> Explicit
    | _ -> false
  in
  let count = Array.length info.projections in
  let field_name index =
    Core.short_name (Core.global e.core info.projections.(index)).name
  in
  let auxiliary_name index = name ^ "-" ^ field_name index in
  let groups = Array.make count [] in
  let first = Array.make count (-1) in
  let last = Array.make count (-1) in
  let tokens = Array.make count head in
  let current = ref (-1) in
  List.iteri
    (fun position ((token, clause, lhs) as entry) ->
      match lhs with
      | Lhs_ellipsis ->
          if !current < 0 then
            fail e token "an ellipsis needs a preceding with clause";
          groups.(!current) <- entry :: groups.(!current);
          last.(!current) <- position
      | _ -> (
          match peel lhs with
          | None ->
              unsupported e token
                (Printf.sprintf
                   "clauses of %s both with and without a projection" name)
          | Some (candidates, field_token, before, after, rebuild) ->
              (* An overloaded projection stands for the field of the record
                 being defined, as in Agda's [disambiguateProjection]. *)
              let index =
                match
                  List.find_map
                    (fun field ->
                      match Ids.find_opt e.session.fields field with
                      | Some (record, index) when record = data -> Some index
                      | _ -> None)
                    candidates
                with
                | Some index -> index
                | None ->
                    fail e field_token
                      (Printf.sprintf "%s is not a field of the record type %s"
                         (Core.short_name
                            (Core.global e.core (List.hd candidates)).name)
                         (show e inner result))
              in
              let given =
                List.length
                  (List.filter
                     (fun pattern -> not (hidden_pattern pattern))
                     before)
              in
              if given <> explicit then
                fail e field_token
                  (Printf.sprintf
                     "the projection %s applies to %s after its %d explicit \
                      arguments, but %d are matched here"
                     (field_name index) name explicit given);
              let after =
                match after with
                | pattern :: _ when hidden_pattern pattern && ends_hidden ->
                    let remaining =
                      if List.length before = explicit then arity
                      else remaining_prefix e arity inner.binders before
                    in
                    separate_hidden e field_token remaining inner.binders after
                | _ -> after
              in
              if first.(index) < 0 then (
                first.(index) <- position;
                tokens.(index) <- field_token);
              last.(index) <- position;
              current := index;
              groups.(index) <-
                (token, clause, rebuild (auxiliary_name index) after)
                :: groups.(index)))
    clauses;
  (* Only omitted clauses need the constructor binders. Supplied fields
     are checked against their instantiated projection types below. *)
  let parameters = take info.parameters (arguments_of_spine spine) in
  let instance_fields = Array.make count false in
  let missing =
    if Array.for_all (function [] -> false | _ -> true) groups then []
    else
      let tactic_fields = Array.make count false in
      let rec fields index type_ =
        match Core.force e.core type_ with
        | VPi (binder, _, closure) when index < count ->
            instance_fields.(index) <- binder.visibility = Instance;
            tactic_fields.(index) <- Option.is_some binder.tactic;
            fields (index + 1)
              (Core.instantiate e.core closure (VRigid (index, [])))
        | _ -> ()
      in
      fields 0
        (List.fold_left (instantiate_pi e)
           (Core.global e.core info.constructors.(0)).type_value parameters);
      (* Instance search supplies omitted instance fields. Other omissions
         may be covered by an empty argument after the given clauses are
         checked. See [refute_missing]. *)
      List.filter_map
        (fun index ->
          if groups.(index) = [] && not instance_fields.(index) then
            Some (index, tactic_fields.(index))
          else None)
        (List.init count Fun.id)
  in
  (* Earlier fields appear as projections of this definition. *)
  let self =
    let rec go value slot =
      if slot = inner.level then value
      else go (Core.apply e.core value (slot_value inner slot)) (slot + 1)
    in
    go (Core.eval e.core [] (Def id)) 0
  in
  let auxiliaries =
    Array.mapi
      (fun index projection ->
        let type_ =
          List.fold_left (instantiate_pi e)
            (Core.global e.core projection).type_value (parameters @ [ self ])
        in
        let auxiliary =
          add_function e ctx (auxiliary_name index)
            (close_above ctx.level inner (quote e inner type_))
        in
        if Ids.mem e.session.irrelevant projection then
          Ids.replace e.session.irrelevant auxiliary ();
        (if groups.(index) = [] && instance_fields.(index) then
           let evidence =
             Instances.resolve e inner head
               ~irrelevant:(irrelevant_field info index)
               type_
           in
           let rec bound count tree =
             if count = 0 then tree else bound (count - 1) (Bind tree)
           in
           install e auxiliary (bound inner.level (Body evidence)));
        auxiliary)
      info.projections
  in
  let over term =
    let rec go term slot =
      if slot = inner.level then term
      else go (App (term, Var (inner.level - 1 - slot))) (slot + 1)
    in
    go term 0
  in
  (* An irrelevant field holds the one erased value, whatever its clauses
     say; they are checked all the same. *)
  let leaf =
    (* A projected path can use a sibling field at the same point,
       even after applying a field to arguments. Keep every nested
       copattern lazy so selecting one field cannot re-enter its caller. *)
    if lazy_ || path_field || boundaries <> [] then
      Copattern
        {
          record = data;
          fields =
            Iarray.init count (fun index ->
                if irrelevant_field info index then Core.erased
                else auxiliaries.(index));
        }
    else (
      Ids.replace e.session.copattern_fields id
        ( data,
          Array.mapi
            (fun index auxiliary ->
              if irrelevant_field info index then Core.erased else auxiliary)
            auxiliaries );
      let body = ref (Con info.constructors.(0)) in
      Array.iteri
        (fun index auxiliary ->
          body :=
            App
              ( !body,
                if irrelevant_field info index then Def Core.erased
                else over (Def auxiliary) ))
        auxiliaries;
      Body !body)
  in
  let rec bound count tree =
    if count = 0 then tree else bound (count - 1) (Bind tree)
  in
  let source = bound inner.level leaf in
  install e id source;
  (* The eager eta body above passes every binder to both auxiliaries
     in order. Keep this evidence only for visible binary records. *)
  (match leaf with
  | Body _
    when count = 2 && inner.level > 0 && inner.level <= 32
         && not (irrelevant_field info 0 || irrelevant_field info 1) ->
      let global = Core.global e.core id in
      if not global.sealed then
        global.call_plan <-
          Pair_call
            {
              source;
              arity = inner.level;
              record = data;
              first = auxiliaries.(0);
              second = auxiliaries.(1);
            }
  | _ -> ());
  (* Agda's [inferMissingClause]: a field with a tactic that no clause
     defines is the solution its tactic finds, once the given fields are
     defined. Its earlier fields are projections of the definition. *)
  let infer index () =
    let self =
      let rec go value slot =
        if slot = inner.level then value
        else go (Core.apply e.core value (slot_value inner slot)) (slot + 1)
      in
      go (Core.eval e.core [] (Def id)) 0
    in
    let rec field position type_ =
      match Core.force e.core type_ with
      | VPi (binder, domain, closure) when position = index ->
          Metas.omitted_meta e inner head binder closure domain
      | VPi (_, _, closure) ->
          field (position + 1)
            (Core.instantiate e.core closure
               (Core.project e.core self position info.projections.(position)))
      | _ -> raise (Internal "record constructor telescope")
    in
    let body =
      field 0
        (List.fold_left (instantiate_pi e)
           (Core.global e.core info.constructors.(0)).type_value parameters)
    in
    let rec bound count tree =
      if count = 0 then tree else bound (count - 1) (Bind tree)
    in
    bound inner.level (Body body)
  in
  let missing =
    List.map
      (fun (index, tactic) ->
        ( auxiliaries.(index),
          Printf.sprintf
            "incomplete pattern matching: no clause defines the field %s of %s"
            (field_name index) name,
          if tactic then Some (infer index) else None ))
      missing
  in
  let boundaries =
    match boundaries with
    | [] -> []
    | _ ->
        let body = over (Def id) in
        List.map
          (fun (outer, family, left, right) ->
            {
              Record_boundary.outer;
              later = inner.level - outer.level - 1;
              family;
              body;
              left;
              right;
              record = data;
              info;
              auxiliaries;
              by_clause = [];
            })
          boundaries
  in
  ( missing,
    boundaries,
    List.filter (fun part -> part.clauses <> [])
    @@ List.sort
         (fun left right -> Int.compare left.first right.first)
         (List.init count (fun index ->
              {
                index;
                auxiliary = auxiliaries.(index);
                name = auxiliary_name index;
                token = tokens.(index);
                irrelevant = Ids.mem e.session.irrelevant auxiliaries.(index);
                first = first.(index);
                last = last.(index);
                clauses = List.rev groups.(index);
              })) )

(* Abstract projected endpoints together with the scrutinees. A field
   split on an argument after the interval needs the same refinement
   in the endpoint, even when a neutral application would be stuck.
   Keep the interval slot fixed by requiring a variable-only prefix. *)
let clause_boundaries e ~outer (face : Record_boundary.t) (part : part) nodes =
  let variable (arg : arg_pattern) =
    match arg.pattern with P_var _ | P_wild -> true | _ -> false
  in
  let rec split remaining = function
    | [] -> false
    | arg :: rest when remaining > 0 ->
        variable arg && arg.visibility = Explicit && split (remaining - 1) rest
    | args ->
        List.exists
          (fun (arg : arg_pattern) ->
            match arg.pattern with P_con _ -> true | _ -> false)
          args
  in
  let by_clause =
    match nodes with
    | [ (node : node) ] when node.withs <> [] ->
        List.for_all variable node.patterns
    | _ :: _ :: _ when not (Ids.mem e.session.coinductive face.record) ->
        let prefix = face.outer.level - outer in
        List.for_all
          (fun (binder : binder) -> binder.visibility = Explicit)
          (take prefix face.outer.binders)
        && List.for_all
             (fun (node : node) ->
               node.withs = [] && node.rewrites = []
               && split (prefix + 1) node.patterns)
             nodes
    | _ -> false
  in
  if by_clause then
    let project value =
      Core.project e.core value part.index face.info.projections.(part.index)
    in
    [
      {
        interval_slot = face.outer.level;
        abstracted_at = None;
        at_zero = project face.left;
        at_one = project face.right;
      };
    ]
  else []

(* A field of a path may have clauses matching its first argument. A
   neutral argument can leave both applications stuck. Replay the
   branches only when the field's tree really splits on this binder.
   Earlier record patterns must be irrefutable. Count environment
   slots separately from arguments, since aliases and fields add slots. *)
let field_split e auxiliary before data =
  let rec walk count size last tree =
    Core.tick e.core;
    match tree with
    | Bind rest when count <= before -> walk (count + 1) (size + 1) size rest
    | Bound (Var _, rest) -> walk count (size + 1) last rest
    | Split { slot; data = owner; branches; index_refinements = None }
      when owner = data && count = before + 1 && slot = last ->
        Some branches
    | Split { data; branches; index_refinements = None; _ }
      when Core.eta_record e.core data && Iarray.length branches = 1 -> (
        match Iarray.get branches 0 with
        | Some (fields, rest) -> walk count (size + fields) last rest
        | None -> None)
    | _ -> None
  in
  match (Core.global e.core auxiliary).definition with
  | Function { tree = Some tree; _ } -> walk 0 0 (-1) tree
  | _ -> None

let covers_naturals e data branches =
  let covers id fields =
    let info = Core.constructor_info e.core id in
    info.datatype = data
    &&
    match Iarray.get branches info.ordinal with
    | Some (n, _) -> n = fields
    | None -> false
  in
  e.core.nat_zero >= 0 && e.core.nat_suc >= 0
  && Iarray.length branches = 2
  && covers e.core.nat_zero 0 && covers e.core.nat_suc 1

(* A case tree that splits the variable at [slot], of type [type_], down
   to an empty datatype: the variable itself, or a field of a record with
   eta, recursively. Upstream's coverage checker finds such a split for a
   field that no clause defines. [size] is the number of bound variables. *)
let rec refutation e size slot type_ =
  Core.tick e.core;
  match Core.force e.core type_ with
  | VDef (data, spine) -> (
      match datatype_of e data with
      | Some { record = false; defined = true; constructors = [||]; _ } ->
          Some
            (Split
               {
                 slot;
                 data;
                 branches = Iarray.of_list [];
                 index_refinements = None;
               })
      | Some ({ record = true; eta = true; defined = true; _ } as info)
        when Array.length info.constructors = 1 ->
          let constructor = info.constructors.(0) in
          let count = (constructor_of e constructor).fields in
          let rec fields position type_ =
            if position = count then None
            else
              match Core.force e.core type_ with
              | VPi (_, domain, closure) -> (
                  match
                    refutation e (size + count) (size + position) domain
                  with
                  | Some _ as found -> found
                  | None ->
                      fields (position + 1)
                        (Core.instantiate e.core closure
                           (VRigid (size + position, []))))
              | _ -> None
          in
          Option.map
            (fun subtree ->
              Split
                {
                  slot;
                  data;
                  branches = Iarray.of_list [ Some (count, subtree) ];
                  index_refinements = None;
                })
            (fields 0
               (List.fold_left (instantiate_pi e)
                  (Core.global e.core constructor).type_value
                  (take info.parameters (arguments_of_spine spine))))
      | _ -> None)
  | _ -> None

(* A field can split on a natural in the telescope before its path.
   Only replay a direct split on an argument of that telescope. *)
let outer_natural ?(complete = false) e (ctx : ctx) before auxiliary =
  let rec walk count = function
    | Bind tree when count < before ->
        Core.tick e.core;
        walk (count + 1) tree
    | Split { slot; data; branches; index_refinements = None }
      when slot < count && slot_bound ctx slot
           && (not (slot_binder ctx slot).irrelevant)
           && builtin e "NATURAL" = Some data
           && ((not complete) || covers_naturals e data branches) -> (
        match Core.force e.core (slot_type ctx slot) with
        | VDef (id, []) when id = data -> Some slot
        | _ -> None)
    | _ -> None
  in
  match (Core.global e.core auxiliary).definition with
  | Function { tree = Some tree; _ } when e.core.nat_suc >= 0 -> walk 0 tree
  | _ -> None

let refine_natural e (ctx : ctx) slot (check @ local) =
  check (refine e ctx ~flexible:slot slot (VLit (Nat 0)));
  let scope = bind e ctx "" (Core.explicit "") (slot_type ctx slot) in
  let successor = VCon (e.core.nat_suc, [ VRigid (ctx.level, []) ]) in
  check (refine e scope ~flexible:slot slot successor)

(* Evaluate the compiled clauses directly. Path application at an endpoint
   would return the declared value without consulting any clause. Check
   fields in telescope order, using path eta at a path-valued field. *)
let check_boundary e head
    {
      Record_boundary.outer = ctx;
      later;
      family;
      body;
      left;
      right;
      record;
      info;
      auxiliaries;
      by_clause;
    } =
  (* Descend only through fields themselves defined by copatterns.
     A whole no-eta value at the same type still needs conversion. *)
  let nested auxiliary record =
    match Ids.find_opt e.session.copattern_fields auxiliary with
    | Some (id, fields) when id = record -> Some fields
    | _ -> (
        let rec leaf = function
          | Bind tree -> leaf tree
          | Copattern { record = id; fields } when id = record ->
              Some (Iarray.to_array fields)
          | _ -> None
        in
        match (Core.global e.core auxiliary).definition with
        | Function { tree = Some tree; _ } -> leaf tree
        | _ -> None)
  in
  let check (name, expected) =
    let point =
      match builtin e name with
      | Some id -> VDef (id, [])
      | None -> fail e head ("a path needs the " ^ name ^ " builtin")
    in
    (* Check a whole face, leaving later arguments and intervals generic.
       A path between functions still takes arguments before projection. *)
    let rec face (ctx : ctx) env result expected remaining =
      if remaining = 0 then (ctx, env, result, expected)
      else
        let fresh = VRigid (ctx.level, []) in
        Core.tick e.core;
        let advance binder domain target =
          face
            (bind e ctx "" binder domain)
            (fresh :: env) target
            (Core.apply e.core expected fresh)
            (remaining - 1)
        in
        match Core.force e.core result with
        | VPi (binder, domain, closure) ->
            advance binder domain (Core.instantiate e.core closure fresh)
        | result -> (
            match path_type e result with
            | None ->
                unsupported e head "a varying path head at a record boundary"
            | Some (_, family, _, _) ->
                advance (Core.explicit "") (interval_type e head)
                  (Core.apply e.core family fresh))
    in
    let ctx, env, result, expected =
      face ctx (point :: ctx.env)
        (Core.apply e.core family point)
        expected later
    in
    let actual = Core.eval e.core env body in
    let parameters =
      match Core.force e.core result with
      | VDef (id, spine) when id = record ->
          take info.parameters (arguments_of_spine spine)
      | _ -> unsupported e head "a varying record head at a path endpoint"
    in
    let rec compare (info : datatype) auxiliaries parameters actual expected =
      let telescope =
        ref
          (List.fold_left (instantiate_pi e)
             (Core.global e.core info.constructors.(0)).type_value parameters)
      in
      Array.iteri
        (fun index projection ->
          Core.tick e.core;
          let field = Core.project e.core actual index projection in
          let domain =
            match Core.force e.core !telescope with
            | VPi (_, domain, _) -> domain
            | _ -> raise (Internal "record constructor telescope")
          in
          telescope := instantiate_pi e !telescope field;
          let rec checked = function
            | [] -> false
            | helper :: rest ->
                Core.tick e.core;
                helper = auxiliaries.(index) || checked rest
          in
          if not (irrelevant_field info index || checked by_clause) then (
            let target = Core.project e.core expected index projection in
            Core.set_origin e.core head;
            let typed () =
              Core.equate_argument e.core
                ~variable_type:(stack_ fun slot -> slot_type ctx slot)
                ctx.level domain field target [@nontail]
            in
            try
              match path_type e domain with
              | None -> (
                  match Core.force e.core domain with
                  | VDef (data, spine) -> (
                      match datatype_of e data with
                      | Some ({ record = true; _ } as child) -> (
                          match nested auxiliaries.(index) data with
                          | Some helpers ->
                              let depth = Core.depth e.core in
                              Core.enter e.core;
                              let parameters =
                                take child.parameters (arguments_of_spine spine)
                              in
                              compare child helpers parameters field target;
                              Core.restore_depth e.core depth
                          | None -> Core.equate e.core ctx.level field target)
                      | _ -> (
                          match (Core.global e.core data).definition with
                          | Primitive (Kan (Glue_type _, _)) ->
                              (* Compare the partial arguments of glued values
                                 on each face of their common extent. *)
                              typed ()
                          | _ -> Core.equate e.core ctx.level field target))
                  | VPi (binder, input, codomain) -> (
                      let check_at (scope : ctx) argument =
                        Core.equate_argument e.core
                          ~variable_type:(stack_ fun slot ->
                            slot_type scope slot)
                          scope.level
                          (Core.instantiate e.core codomain argument)
                          (Core.apply e.core field argument)
                          (Core.apply e.core target argument) [@nontail]
                      in
                      let split =
                        match Core.force e.core input with
                        | VDef (data, spine)
                          when (not binder.irrelevant)
                               && (builtin e "NATURAL" = Some data
                                  || Ids.mem e.session.higher_inductive data) ->
                            Option.map
                              (fun branches -> (data, spine, branches))
                              (field_split e auxiliaries.(index) (ctx.level + 1)
                                 data)
                        | _ -> None
                      in
                      match split with
                      | Some (data, [], branches)
                        when builtin e "NATURAL" = Some data
                             && covers_naturals e data branches ->
                          check_at ctx (VLit (Nat 0));
                          let successor =
                            VCon (e.core.nat_suc, [ VRigid (ctx.level, []) ])
                          in
                          check_at (bind e ctx "" binder input) successor
                      | Some (data, spine, branches)
                        when Ids.mem e.session.higher_inductive data
                             && (Core.datatype_info e.core data).indices = 0 ->
                          let cases =
                            Indices.path_cases e ctx head ~direct:true data
                              spine
                          in
                          if
                            Array.length cases = 0
                            || Array.length cases <> Iarray.length branches
                          then raise Mismatch;
                          Array.iteri
                            (fun ordinal (_, count, outcome) ->
                              Core.tick e.core;
                              match (Iarray.get branches ordinal, outcome) with
                              | Some (fields, _), Indices.Refined (scope, value)
                                when fields = count ->
                                  check_at scope value
                              | _ -> raise Mismatch)
                            cases
                      | _ -> (
                          match
                            outer_natural e ctx (ctx.level - later)
                              auxiliaries.(index)
                          with
                          | None -> typed ()
                          | Some slot ->
                              (* A field may have no inputs after refinement, as
                                 happens for a function out of Fin zero. *)
                              let check_at (inner : ctx) =
                                let input = refresh e inner input in
                                match
                                  refutation e (inner.level + 1) inner.level
                                    input
                                with
                                | Some _ -> ()
                                | None ->
                                    Core.equate_argument e.core
                                      ~variable_type:(stack_ fun k ->
                                        slot_type inner k)
                                      inner.level (refresh e inner domain)
                                      (refresh e inner field)
                                      (refresh e inner target) [@nontail]
                              in
                              refine_natural e ctx slot check_at))
                  | _ -> Core.equate e.core ctx.level field target)
              | Some _ -> (
                  let compare_path (scope : ctx) field target =
                    let fresh = VRigid (scope.level, []) in
                    Core.equate e.core (scope.level + 1)
                      (Core.apply e.core field fresh)
                      (Core.apply e.core target fresh)
                  in
                  (* Replay only a complete split on a natural before the
                     outer path. Compare the entire inner path in each
                     branch, keeping its interval fresh even under suc. *)
                  match
                    outer_natural ~complete:true e ctx (ctx.level - later)
                      auxiliaries.(index)
                  with
                  | None -> compare_path ctx field target
                  | Some slot ->
                      refine_natural e ctx slot (fun inner ->
                          compare_path inner (refresh e inner field)
                            (refresh e inner target)))
            with Mismatch ->
              fail e head
                (Printf.sprintf "%s != %s at the endpoint %s of the path"
                   (show e ctx field) (show e ctx target)
                   (if name = "IZERO" then "i0" else "i1"))))
        info.projections
    in
    compare info auxiliaries parameters actual expected
  in
  List.iter check [ ("IZERO", left); ("IONE", right) ]

(* Define each field that no clause gave by an absurd split on one of its
   arguments, or report it as missing. *)
let refute_missing e head missing =
  List.iter
    (fun (auxiliary, message, infer) ->
      let rec open_ size type_ =
        match Core.force e.core type_ with
        | VPi (_, domain, closure) -> (
            match refutation e (size + 1) size domain with
            | Some tree -> Some (Bind tree)
            | None ->
                Option.map
                  (fun tree -> Bind tree)
                  (open_ (size + 1)
                     (Core.instantiate e.core closure (VRigid (size, [])))))
        | _ -> None
      in
      match infer with
      | Some infer -> install e auxiliary (infer ())
      | None when not (Options.infer_absurd_clauses e.options) ->
          fail e head message
      | None -> (
          match open_ 0 (Core.global e.core auxiliary).type_value with
          | Some tree -> install e auxiliary tree
          | None -> fail e head message))
    missing

(* Hide the fields whose clauses are not all given before [part] begins, run
   [check], and show them again. Upstream checks clause by clause, so a clause
   sees every clause before it; a field hidden here is one of which upstream
   has seen only some clauses, and what is hidden cannot reduce. *)
let define e id (parts : part list) check =
  let defined = ref [] in
  List.iter
    (fun part ->
      let hidden =
        List.filter_map
          (fun (earlier : part) ->
            if earlier.last < part.first then None
            else
              match (Core.global e.core earlier.auxiliary).definition with
              | Function fn ->
                  let tree = fn.tree in
                  fn.tree <- None;
                  Some (fn, tree)
              | _ -> None)
          !defined
      in
      let enclosing = e.active_copatterns in
      e.active_copatterns <- id :: enclosing;
      if part.irrelevant then e.erasing <- e.erasing + 1;
      Fun.protect
        ~finally:(fun () ->
          e.active_copatterns <- enclosing;
          if part.irrelevant then e.erasing <- e.erasing - 1;
          List.iter (fun ((fn : function_), tree) -> fn.tree <- tree) hidden)
        (fun () -> check part);
      defined := part :: !defined)
    parts;
  (* A copattern definition shares its original parameters across
     clauses. Link the checked helpers after both fields are visible. *)
  match (Core.global e.core id).call_plan with
  | Pair_call plan -> (
      let first = Core.global e.core plan.first in
      let second = Core.global e.core plan.second in
      let link field source sibling =
        match field.call_plan with
        | Ordinary_call ->
            field.call_plan <- Pair_member { owner = id; source; sibling }
        | _ -> ()
      in
      match (first.definition, second.definition) with
      | ( Function { tree = Some a; builtin = None; _ },
          Function { tree = Some b; builtin = None; _ } ) ->
          link first a b;
          link second b a
      | _ -> ())
  | _ -> ()
