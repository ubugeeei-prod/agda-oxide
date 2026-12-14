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
  clauses : (int * Parse.clause * Patterns.lhs) list;
}

let projected (_, _, lhs) =
  match lhs with Patterns.Lhs_field _ -> true | _ -> false

let same_atom e (a : Parse.expr) (b : Parse.expr) =
  let rec tokens i =
    if i > a.last then true
    else (
      Core.tick e.Session.core;
      String.equal (Session.text e i) (Session.text e (b.first + i - a.first))
      && tokens (i + 1))
  in
  a.last - a.first = b.last - b.first && tokens a.first

(* In [fst (f (left x)), snd (f (left x)), …] grouping by field
   would hide the first projection until its other branches are known.
   Split first only for complete runs in declaration order. Each run
   must bind the same names and start with a fresh constructor. *)
let branch_fields e ctx data clauses =
  let plain (clause : Parse.clause) =
    clause.where_ = None && clause.withs = [] && clause.rewrites = []
    && clause.using_ = [] && clause.with_patterns = []
    && Option.is_some clause.rhs
  in
  let simple (child : Session.arg_pattern) =
    match child.pattern with
    | Session.P_var _ | Session.P_wild -> true
    | _ -> false
  in
  let fresh seen arg =
    match Patterns.pattern_of e ctx arg with
    | Session.P_con ([ id ], children, _)
      when (not (Session.Ids.mem seen id))
           && (not
                 (Core.eta_record e.core
                    (Session.constructor_of e id).Core.datatype))
           && List.for_all simple children ->
        Session.Ids.replace seen id ();
        true
    | _ -> false
  in
  (* A constructor may need the first field to determine its hidden
     parameters. Keep the shared field helpers for direct values. *)
  let needs_parameters first = function
    | ( _,
        { Parse.rhs = Some { form = Raw_app (head :: _ :: _); _ }; _ },
        Patterns.Lhs_field (_, [ field ], _, []) )
      when field <> first -> (
        Core.tick e.Session.core;
        match
          Option.map Session.alias_target (Session.named_entity e ctx head)
        with
        | Some (Session.Constructors uses) ->
            List.exists
              (fun use ->
                Core.tick e.core;
                (Session.constructor_of e use.Session.constructor)
                  .Core.parameters > 0)
              uses
        | _ -> false)
    | _ -> false
  in
  let run fields =
    let count = Array.length fields in
    let rec collect seen index first = function
      | [] -> index = 0
      | ( _,
          clause,
          Patterns.Lhs_field
            ( Patterns.Lhs_name
                (_, _, [ Mixfix.Leaf ({ form = Parse.Paren _; _ } as arg) ]),
              [ field ],
              atom,
              [] ) )
        :: rest
        when field = fields.(index) && plain clause ->
          Core.tick e.Session.core;
          (match Session.field_of e ctx atom with
          | Some (id, _) -> field = id
          | None -> false)
          &&
          if index = 0 then fresh seen arg && collect seen 1 (Some arg) rest
          else
            Option.fold ~none:false
              ~some:(fun start -> same_atom e start arg)
              first
            && collect seen ((index + 1) mod count) first rest
      | _ -> false
    in
    count >= 2
    && List.length clauses > count
    && List.exists (needs_parameters fields.(0)) clauses
    && collect (Session.Ids.create 4) 0 None clauses
  in
  match Session.datatype_of e data with
  | Some info
    when info.Core.record && info.eta && info.defined
         && not (Session.Ids.mem e.session.coinductive data) ->
      run info.projections
  | _ -> false

(* A split can determine that just one branch returns a record. Group
   projections with identical argument patterns into a copattern
   lambda checked at the refined branch type. Keep all field patterns
   and bodies for the ordinary projection planner. *)
let mixed_branches e ctx clauses =
  let only_fields = List.for_all projected clauses in
  let rec same left right =
    match (left, right) with
    | Mixfix.Leaf a, Mixfix.Leaf b -> same_atom e a b
    | Mixfix.Operator (f, a, xs), Mixfix.Operator (g, b, ys) ->
        Core.tick e.Session.core;
        String.equal f g
        && same (Mixfix.Leaf a) (Mixfix.Leaf b)
        && List.equal same xs ys
    | _ -> false
  in
  let rec mentions spelling = function
    | Mixfix.Leaf (expr : Parse.expr) ->
        let rec mentions i =
          i <= expr.last
          &&
          (Core.tick e.core;
           String.equal (Session.text e i) spelling || mentions (i + 1))
        in
        mentions expr.first
    | Mixfix.Operator (_, atom, args) ->
        Core.tick e.core;
        mentions spelling (Mixfix.Leaf atom)
        || List.exists (mentions spelling) args
    | _ -> true
  in
  let field args (clause : Parse.clause) ids (atom : Parse.expr) after =
    let token = atom.first in
    (* The lambda resolves its projections inside the branch. Do not
       reinterpret a field as a dot pattern under a shadowing binder. *)
    let spelling = Session.text e token in
    if
      clause.withs <> [] || clause.rewrites <> [] || clause.using_ <> []
      || clause.with_patterns <> []
      || List.exists (mentions spelling) args
      || not
           (match Session.field_of e ctx atom with
           | Some (id, _) -> ids = [ id ]
           | _ -> false)
    then Session.unsupported e token "a mixed projection clause in this form";
    let argument = function
      | Mixfix.Leaf expr -> expr
      | _ ->
          Session.unsupported e token
            "an operator pattern after a mixed projection"
    in
    let patterns =
      { atom with form = Parse.Dot atom } :: List.map argument after
    in
    let local_where =
      match clause.where_ with
      | None -> None
      | Some (Parse.Local_where locals) when Option.is_some clause.rhs ->
          Some locals
      | Some _ ->
          Session.unsupported e token "a mixed projection clause in this form"
    in
    { Parse.patterns; body = clause.rhs; local_where }
  in
  (* Unroll nested projections to the same sequence of dotted fields
     that a copattern lambda would contain. Resolve each field before
     lowering, and never move it past an intervening binder. *)
  let flatten (token, clause, lhs) =
    let rec collect suffix = function
      | Patterns.Lhs_field
          ((Patterns.Lhs_name (_, _, args) as root), ids, atom, []) ->
          let after =
            List.concat_map
              (fun (ids, atom, after) ->
                Core.tick e.core;
                let part = field args clause ids atom after in
                List.map (fun pattern -> Mixfix.Leaf pattern) part.patterns)
              suffix
          in
          Patterns.Lhs_field (root, ids, atom, after)
      | Patterns.Lhs_field
          ((Patterns.Lhs_field (_, _, _, []) as inner), ids, atom, after) ->
          Core.tick e.core;
          collect ((ids, atom, after) :: suffix) inner
      | _ -> lhs
    in
    match lhs with
    | Patterns.Lhs_field (Patterns.Lhs_field _, _, _, _) ->
        (token, clause, collect [] lhs)
    | _ -> (token, clause, lhs)
  in
  (* Cross another branch only when the first differing argument
     selects distinct constructors of the same datatype. An ordinary
     clause or a possibly overlapping pattern remains a barrier. *)
  let constructor = function
    | Mixfix.Leaf ({ Parse.form = Parse.Ident | Parse.Paren _; _ } as atom) -> (
        match Patterns.pattern_of e ctx atom with
        | Session.P_con ([ id ], _, _) -> Some id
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
            (Session.constructor_of e x).Core.datatype
            = (Session.constructor_of e y).Core.datatype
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
           &&
           match Patterns.pattern_of e ctx atom with
           | Session.P_var _ -> true
           | _ -> false ->
        Some (Session.text e atom.first, rest)
    | _ -> None
  in
  let absent name (clause : Parse.clause) =
    let unused (expr : Parse.expr) =
      let rec check i =
        Core.tick e.core;
        i > expr.last
        || ((not (String.equal name (Session.text e i))) && check (i + 1))
      in
      check expr.first
    in
    (* Do not introduce an omitted binder into a local block whose
       declarations may already refer to that name. *)
    clause.where_ = None && unused clause.lhs
    && Option.fold ~none:true ~some:unused clause.rhs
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
      (* The record witness after a constructor can use different field
         names or wildcards in each projection. Leave each irrefutable
         pattern inside its own clause, with coverage checked there. *)
      | Mixfix.Leaf ({ Parse.form = Paren _; _ } as expr) :: rest
        when only_fields
             &&
             match Patterns.pattern_of e ctx expr with
             | Session.P_con ([ id ], fields, _) ->
                 Core.eta_record e.core
                   (Session.constructor_of e id).Core.datatype
                 && List.for_all
                      (fun (arg : Session.arg_pattern) ->
                        match arg.pattern with
                        | Session.P_var _ | Session.P_wild -> true
                        | _ -> false)
                      fields
             | _ -> false ->
          Core.tick e.core;
          take (expr :: suffix) rest
      | Mixfix.Leaf ({ Parse.form = Ident | Underscore | Dot _; _ } as expr)
        :: rest
        when match Patterns.argument_form expr with
             | #(_, (Braces _ | Double_braces _)) -> false
             | _ -> (
                 match Patterns.pattern_of e ctx expr with
                 | Session.P_var _ | Session.P_wild | Session.P_dot _ -> true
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
                | Patterns.Lhs_name (_, _, other) -> disjoint prefix other
                | Patterns.Lhs_field _ -> true
                | Patterns.Lhs_ellipsis -> false)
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
        Session.unsupported e token
          "a shadowed variable in a mixed projection clause"
    in
    let rec names pattern =
      Core.tick e.core;
      match pattern with
      | Session.P_var (name, token) -> check name token
      | Session.P_as (name, token, nested) ->
          check name token;
          names nested
      | Session.P_con (_, children, _) | Session.P_forced (_, children, _) ->
          List.iter
            (fun (child : Session.arg_pattern) -> names child.Session.pattern)
            children
      | Session.P_dot _ | Session.P_literal _ | Session.P_wild
      | Session.P_absurd _ ->
          ()
    in
    List.iter (fun arg -> names (Patterns.pattern_of e ctx arg)) suffix;
    List.iter
      (fun arg -> names (Patterns.argument_pattern e ctx arg).Session.pattern)
      after;
    { part with patterns = suffix @ part.patterns }
  in
  let rec collect name arguments previous fields skipped = function
    | (( _,
         clause,
         Patterns.Lhs_field
           (Patterns.Lhs_name (other, _, args), ids, token, after) ) as entry)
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
    | ( token,
        clause,
        Patterns.Lhs_field (Patterns.Lhs_name (name, head, args), ids, at, after)
      )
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
          (( token,
             { clause with rhs = Some rhs; where_ = None },
             Patterns.Lhs_name (name, head, args) )
          :: acc)
          rest
    | (token, _, Patterns.Lhs_field _) :: _ ->
        Session.unsupported e token "a nested mixed projection"
    | entry :: rest -> group (entry :: acc) rest
  in
  group [] (List.map flatten clauses)

let hidden_pattern (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Leaf atom -> (
      let #(_, form) = Patterns.argument_form atom in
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
        | Parse.Named (name, _) -> Some (Session.text e name)
        | Parse.Ident
          when modifier = `Plain && inner.first = inner.last
               && Options.hidden_argument_puns e.Session.options ->
            Some (Session.text e inner.first)
        | _ -> None
      in
      (visibility, label)
    in
    match tree with
    | Mixfix.Leaf atom -> (
        let #(modifier, form) = Patterns.argument_form atom in
        match form with
        | Parse.Braces inner -> hidden modifier Core.Implicit inner
        | Parse.Double_braces inner -> hidden modifier Core.Instance inner
        | _ -> (Core.Explicit, None))
    | _ -> (Core.Explicit, None)
  in
  let rec align count (binders : Core.binder list) patterns =
    match patterns with
    | [] -> count
    | tree :: rest ->
        let visibility, argument = shape tree in
        let origin = Operators.tree_token e tree in
        let rec seek count (binders : Core.binder list) =
          Core.tick e.core;
          match binders with
          | binder :: tail
            when Patterns.matches_argument binder visibility argument ->
              align (count - 1) tail rest
          | binder :: tail when binder.Core.visibility <> Core.Explicit ->
              seek (count - 1) tail
          | _ ->
              Session.fail e origin
                "unexpected hidden argument pattern before projection"
        in
        seek count binders
  in
  align arity (List.rev (Context.take arity binders)) before

(* The field's first hidden pattern must not match a hidden argument
   of the function, even when their labels coincide. The context lists
   the function's final binders first. Prepend their wildcards in reverse
   order, stopping before the enclosing module's parameters. *)
let separate_hidden e token arity binders after =
  let wildcard : Parse.expr =
    { first = token; last = token; form = Parse.Underscore }
  in
  let rec insert remaining (binders : Core.binder list) patterns =
    match binders with
    | binder :: rest
      when remaining > 0 && binder.Core.visibility <> Core.Explicit ->
        Core.tick e.Session.core;
        let form =
          if binder.visibility = Core.Instance then Parse.Double_braces wildcard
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
  | Patterns.Lhs_field (Patterns.Lhs_name (_, head, before), field, token, after)
    ->
      Some
        ( field,
          token.first,
          before,
          after,
          fun name suffix -> Patterns.Lhs_name (name, head, before @ suffix) )
  | Patterns.Lhs_field (inner, field, token, after) ->
      Option.map
        (fun (first, first_token, before, innermost, rebuild) ->
          ( first,
            first_token,
            before,
            innermost,
            fun name suffix ->
              Patterns.Lhs_field (rebuild name suffix, field, token, after) ))
        (peel inner)
  | Patterns.Lhs_name _ | Patterns.Lhs_ellipsis -> None

let rec open_result e (ctx : Session.ctx) type_ =
  match Core.force e.Session.core type_ with
  | Core.VPi (binder, domain, closure) ->
      let variable = Core.VRigid (ctx.Context.level, []) in
      open_result e
        (Session.bind e ctx "" binder domain)
        (Core.instantiate e.core closure variable)
  | result -> (ctx, result)

(* Split the clauses of [id] by the field they define, declare a function for
   each field, and make [id] the constructor applied to those functions. The
   parts come back in the order their fields are first given. *)
let plan ~path_field e (ctx : Session.ctx) id name head
    (clauses : (int * Parse.clause * Patterns.lhs) list) =
  let target = ref (Core.global e.Session.core id).Core.type_value in
  for slot = 0 to ctx.Context.level - 1 do
    target :=
      Session.instantiate_pi e !target
        (Context.slot_value e.Session.core ctx slot)
  done;
  (* Each interval pattern opens a path before the projection selects a
     field. Retain both faces of each dimension for the completed body. *)
  let rec open_paths (inner : Session.ctx) result boundaries =
    let inner, result = open_result e inner result in
    match Session.path_type e result with
    | None -> (inner, result, boundaries)
    | Some (_, family, x, y) ->
        Core.tick e.core;
        let interval = Session.interval_type e head in
        open_paths
          (Session.bind e inner "" (Core.explicit "") interval)
          (Core.apply e.core family (Core.VRigid (inner.Context.level, [])))
          ((inner, family, x, y) :: boundaries)
  in
  let inner, result, boundaries = open_paths ctx !target [] in
  let not_a_record () =
    Session.fail e head
      (Printf.sprintf
         "%s cannot be defined by projections: its result type %s is not a \
          record type"
         name
         (Session.show e inner result))
  in
  let data, info, spine =
    match result with
    | Core.VDef (data, spine) -> (
        match Session.datatype_of e data with
        | Some info when info.Core.record && info.defined -> (data, info, spine)
        | _ -> not_a_record ())
    | _ -> not_a_record ()
  in
  let lazy_ =
    (not info.Core.eta) || Session.Ids.mem e.session.coinductive data
  in

  (* A record that clauses can match on without eta could then tell a
     value by copatterns from its constructor. *)
  if lazy_ && not (Session.Ids.mem e.session.unmatchable data) then
    Session.fail e head
      (Printf.sprintf "Copattern matching is disabled for record %s"
         (Core.short_name (Core.global e.core data).Core.name));
  let arity = inner.Context.level - ctx.level in
  let explicit =
    List.length
      (List.filter
         (fun (binder : Core.binder) -> binder.Core.visibility = Core.Explicit)
         (Context.take arity inner.binders))
  in
  let ends_hidden =
    match inner.binders with
    | binder :: _ when arity > 0 -> binder.Core.visibility <> Core.Explicit
    | _ -> false
  in
  let count = Array.length info.projections in
  let field_name index =
    Core.short_name (Core.global e.core info.projections.(index)).Core.name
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
      | Patterns.Lhs_ellipsis ->
          if !current < 0 then
            Session.fail e token "an ellipsis needs a preceding with clause";
          groups.(!current) <- entry :: groups.(!current);
          last.(!current) <- position
      | _ -> (
          match peel lhs with
          | None ->
              Session.unsupported e token
                (Printf.sprintf
                   "clauses of %s both with and without a projection" name)
          | Some (candidates, field_token, before, after, rebuild) ->
              (* An overloaded projection stands for the field of the record
                 being defined, as in Agda's [disambiguateProjection]. *)
              let index =
                match
                  List.find_map
                    (fun field ->
                      match Session.Ids.find_opt e.session.fields field with
                      | Some (record, index) when record = data -> Some index
                      | _ -> None)
                    candidates
                with
                | Some index -> index
                | None ->
                    Session.fail e field_token
                      (Printf.sprintf "%s is not a field of the record type %s"
                         (Core.short_name
                            (Core.global e.core (List.hd candidates)).Core.name)
                         (Session.show e inner result))
              in
              let given =
                List.length
                  (List.filter
                     (fun pattern -> not (hidden_pattern pattern))
                     before)
              in
              if given <> explicit then
                Session.fail e field_token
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
  let parameters =
    Context.take info.parameters (Session.arguments_of_spine e spine)
  in
  let instance_fields = Array.make count false in
  let missing =
    if Array.for_all (function [] -> false | _ -> true) groups then []
    else
      let tactic_fields = Array.make count false in
      let rec fields index type_ =
        match Core.force e.core type_ with
        | Core.VPi (binder, _, closure) when index < count ->
            instance_fields.(index) <- binder.Core.visibility = Core.Instance;
            tactic_fields.(index) <- Option.is_some binder.tactic;
            fields (index + 1)
              (Core.instantiate e.core closure (Core.VRigid (index, [])))
        | _ -> ()
      in
      fields 0
        (List.fold_left (Session.instantiate_pi e)
           (Core.global e.core info.constructors.(0)).Core.type_value parameters);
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
      else
        go
          (Core.apply e.core value
             (Context.slot_value e.Session.core inner slot))
          (slot + 1)
    in
    go (Core.eval e.core [] (Core.Def id)) 0
  in
  let auxiliaries =
    Array.mapi
      (fun index projection ->
        let type_ =
          List.fold_left (Session.instantiate_pi e)
            (Core.global e.core projection).Core.type_value
            (parameters @ [ self ])
        in
        (* Keep the family calls of the field type, as for a split's
           signature, so lossy inference can compare their arguments. *)
        let auxiliary =
          Session.add_function e ctx (auxiliary_name index)
            (Context.close_above ctx.level inner
               (Core.quote_signature e.core inner.Context.level type_))
        in
        if Session.Ids.mem e.session.irrelevant projection then
          Session.Ids.replace e.session.irrelevant auxiliary ();
        (if groups.(index) = [] && instance_fields.(index) then
           let evidence =
             Instances.resolve e inner head
               ~irrelevant:(Core.irrelevant_field info index)
               type_
           in
           let rec bound count tree =
             if count = 0 then tree else bound (count - 1) (Core.Bind tree)
           in
           Session.install e auxiliary (bound inner.level (Core.Body evidence)));
        auxiliary)
      info.projections
  in
  let over term =
    let rec go term slot =
      if slot = inner.level then term
      else go (Core.App (term, Core.Var (inner.level - 1 - slot))) (slot + 1)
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
      Core.Copattern
        {
          record = data;
          fields =
            Iarray.init count (fun index ->
                if Core.irrelevant_field info index then Core.erased
                else auxiliaries.(index));
        }
    else (
      Session.Ids.replace e.session.copattern_fields id
        ( data,
          Array.mapi
            (fun index auxiliary ->
              if Core.irrelevant_field info index then Core.erased
              else auxiliary)
            auxiliaries );
      let body = ref (Core.Con info.constructors.(0)) in
      Array.iteri
        (fun index auxiliary ->
          body :=
            Core.App
              ( !body,
                if Core.irrelevant_field info index then Core.Def Core.erased
                else over (Core.Def auxiliary) ))
        auxiliaries;
      Core.Body !body)
  in
  let rec bound count tree =
    if count = 0 then tree else bound (count - 1) (Core.Bind tree)
  in
  let source = bound inner.level leaf in
  Session.install e id source;
  (* The eager eta body above passes every binder to both auxiliaries
     in order. Keep this evidence only for visible binary records. *)
  (match leaf with
  | Core.Body _
    when count = 2 && inner.level > 0 && inner.level <= 32
         && not (Core.irrelevant_field info 0 || Core.irrelevant_field info 1)
    ->
      let global = Core.global e.core id in
      if not global.Core.sealed then
        global.call_plan <-
          Core.Pair_call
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
        else
          go
            (Core.apply e.core value
               (Context.slot_value e.Session.core inner slot))
            (slot + 1)
      in
      go (Core.eval e.core [] (Core.Def id)) 0
    in
    let rec field position type_ =
      match Core.force e.core type_ with
      | Core.VPi (binder, domain, closure) when position = index ->
          Metas.omitted_meta e inner head binder closure domain
      | Core.VPi (_, _, closure) ->
          field (position + 1)
            (Core.instantiate e.core closure
               (Core.project e.core self position info.projections.(position)))
      | _ -> raise (Core.Internal "record constructor telescope")
    in
    let body =
      field 0
        (List.fold_left (Session.instantiate_pi e)
           (Core.global e.core info.constructors.(0)).Core.type_value parameters)
    in
    let rec bound count tree =
      if count = 0 then tree else bound (count - 1) (Core.Bind tree)
    in
    bound inner.level (Core.Body body)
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
        let body = over (Core.Def id) in
        List.map
          (fun (outer, family, left, right) ->
            {
              Session.Record_boundary.outer;
              later = inner.level - outer.Context.level - 1;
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
                irrelevant =
                  Session.Ids.mem e.session.irrelevant auxiliaries.(index);
                first = first.(index);
                last = last.(index);
                clauses = List.rev groups.(index);
              })) )

(* Abstract projected endpoints together with the scrutinees. A field
   split on an argument after the interval needs the same refinement
   in the endpoint, even when a neutral application would be stuck.
   Keep the interval slot fixed by requiring a variable-only prefix. *)
let clause_boundaries e ~outer (face : Session.Record_boundary.t) (part : part)
    nodes =
  let variable (arg : Session.arg_pattern) =
    match arg.Session.pattern with
    | Session.P_var _ | Session.P_wild -> true
    | _ -> false
  in
  let rec split remaining = function
    | [] -> false
    | arg :: rest when remaining > 0 ->
        variable arg
        && arg.Session.visibility = Core.Explicit
        && split (remaining - 1) rest
    | args ->
        List.exists
          (fun (arg : Session.arg_pattern) ->
            match arg.Session.pattern with
            | Session.P_con _ -> true
            | _ -> false)
          args
  in
  let by_clause =
    match nodes with
    | [ (node : Session.node) ] when node.Session.withs <> [] ->
        List.for_all variable node.patterns
    | _ :: _ :: _
      when not (Session.Ids.mem e.Session.session.coinductive face.record) ->
        let prefix = face.outer.level - outer in
        List.for_all
          (fun (binder : Core.binder) -> binder.Core.visibility = Core.Explicit)
          (Context.take prefix face.outer.binders)
        && List.for_all
             (fun (node : Session.node) ->
               node.Session.withs = [] && node.rewrites = []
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
        Session.interval_slot = face.outer.level;
        Session.abstracted_at = None;
        Session.at_zero = project face.left;
        Session.at_one = project face.right;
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
    Core.tick e.Session.core;
    match tree with
    | Core.Bind rest when count <= before ->
        walk (count + 1) (size + 1) size rest
    | Core.Bound (Core.Var _, rest) -> walk count (size + 1) last rest
    | Core.Split { slot; data = owner; branches; index_refinements = None }
      when owner = data && count = before + 1 && slot = last ->
        Some branches
    | Core.Split { data; branches; index_refinements = None; _ }
      when Core.eta_record e.core data && Iarray.length branches = 1 -> (
        match Iarray.get branches 0 with
        | Some (fields, rest) -> walk count (size + fields) last rest
        | None -> None)
    | _ -> None
  in
  match (Core.global e.core auxiliary).Core.definition with
  | Core.Function { Core.tree = Some tree; _ } -> walk 0 0 (-1) tree
  | _ -> None

let covers_naturals e data branches =
  let covers id fields =
    let info = Core.constructor_info e.Session.core id in
    info.Core.datatype = data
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
  Core.tick e.Session.core;
  match Core.force e.core type_ with
  | Core.VDef (data, spine) -> (
      match Session.datatype_of e data with
      | Some
          {
            Core.record = false;
            Core.defined = true;
            Core.constructors = [||];
            _;
          } ->
          Some
            (Core.Split
               {
                 slot;
                 data;
                 branches = Iarray.of_list [];
                 index_refinements = None;
               })
      | Some
          ({ Core.record = true; Core.eta = true; Core.defined = true; _ } as
           info)
        when Array.length info.Core.constructors = 1 ->
          let constructor = info.constructors.(0) in
          let count = (Session.constructor_of e constructor).Core.fields in
          let rec fields position type_ =
            if position = count then None
            else
              match Core.force e.core type_ with
              | Core.VPi (_, domain, closure) -> (
                  match
                    refutation e (size + count) (size + position) domain
                  with
                  | Some _ as found -> found
                  | None ->
                      fields (position + 1)
                        (Core.instantiate e.core closure
                           (Core.VRigid (size + position, []))))
              | _ -> None
          in
          Option.map
            (fun subtree ->
              Core.Split
                {
                  slot;
                  data;
                  branches = Iarray.of_list [ Some (count, subtree) ];
                  index_refinements = None;
                })
            (fields 0
               (List.fold_left (Session.instantiate_pi e)
                  (Core.global e.core constructor).Core.type_value
                  (Context.take info.parameters
                     (Session.arguments_of_spine e spine))))
      | _ -> None)
  | _ -> None

(* A field can split on a natural in the telescope before its path.
   Only replay a direct split on an argument of that telescope. *)
let outer_natural ?(complete = false) e (ctx : Session.ctx) before auxiliary =
  let rec walk count = function
    | Core.Bind tree when count < before ->
        Core.tick e.Session.core;
        walk (count + 1) tree
    | Core.Split { slot; data; branches; index_refinements = None }
      when slot < count
           && Context.slot_bound ctx slot
           && (not (Context.slot_binder ctx slot).Core.irrelevant)
           && Session.builtin e "NATURAL" = Some data
           && ((not complete) || covers_naturals e data branches) -> (
        match Core.force e.core (Context.slot_type ctx slot) with
        | Core.VDef (id, []) when id = data -> Some slot
        | _ -> None)
    | _ -> None
  in
  match (Core.global e.core auxiliary).Core.definition with
  | Core.Function { Core.tree = Some tree; _ } when e.core.nat_suc >= 0 ->
      walk 0 tree
  | _ -> None

let refine_natural e (ctx : Session.ctx) slot (check @ local) =
  check (Session.refine e ctx ~flexible:slot slot (Core.VLit (Core.Nat 0)));
  let scope =
    Session.bind e ctx "" (Core.explicit "") (Context.slot_type ctx slot)
  in
  let successor =
    Core.VCon
      ( e.Session.core.nat_suc,
        [ { Core.operand_raw = Core.VRigid (ctx.Context.level, []) } ] )
  in
  check (Session.refine e scope ~flexible:slot slot successor)

(* Evaluate the compiled clauses directly. Path application at an endpoint
   would return the declared value without consulting any clause. Check
   fields in telescope order, using path eta at a path-valued field. *)
let check_boundary e head
    {
      Session.Record_boundary.outer = ctx;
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
    match Session.Ids.find_opt e.Session.session.copattern_fields auxiliary with
    | Some (id, fields) when id = record -> Some fields
    | _ -> (
        let rec leaf = function
          | Core.Bind tree -> leaf tree
          | Core.Copattern { record = id; fields } when id = record ->
              Some (Iarray.to_array fields)
          | _ -> None
        in
        match (Core.global e.core auxiliary).Core.definition with
        | Core.Function { Core.tree = Some tree; _ } -> leaf tree
        | _ -> None)
  in
  let check (name, expected) =
    let point =
      match Session.builtin e name with
      | Some id -> Core.VDef (id, [])
      | None -> Session.fail e head ("a path needs the " ^ name ^ " builtin")
    in
    (* Check a whole face, leaving later arguments and intervals generic.
       A path between functions still takes arguments before projection. *)
    let rec face (ctx : Session.ctx) env result expected remaining =
      if remaining = 0 then (ctx, env, result, expected)
      else
        let fresh = Core.VRigid (ctx.Context.level, []) in
        Core.tick e.core;
        let advance binder domain target =
          face
            (Session.bind e ctx "" binder domain)
            ({ Core.operand_raw = fresh } :: env)
            target
            (Core.apply e.core expected fresh)
            (remaining - 1)
        in
        match Core.force e.core result with
        | Core.VPi (binder, domain, closure) ->
            advance binder domain (Core.instantiate e.core closure fresh)
        | result -> (
            match Session.path_type e result with
            | None ->
                Session.unsupported e head
                  "a varying path head at a record boundary"
            | Some (_, family, _, _) ->
                advance (Core.explicit "")
                  (Session.interval_type e head)
                  (Core.apply e.core family fresh))
    in
    let ctx, env, result, expected =
      face ctx
        ({ Core.operand_raw = point } :: ctx.Context.env)
        (Core.apply e.core family point)
        expected later
    in
    let actual = Core.eval e.core env body in
    let parameters =
      match Core.force e.core result with
      | Core.VDef (id, spine) when id = record ->
          Context.take info.Core.parameters (Session.arguments_of_spine e spine)
      | _ ->
          Session.unsupported e head "a varying record head at a path endpoint"
    in
    let rec compare (info : Core.datatype) auxiliaries parameters actual
        expected =
      let telescope =
        ref
          (List.fold_left (Session.instantiate_pi e)
             (Core.global e.core info.Core.constructors.(0)).Core.type_value
             parameters)
      in
      Array.iteri
        (fun index projection ->
          Core.tick e.core;
          let field = Core.project e.core actual index projection in
          let domain =
            match Core.force e.core !telescope with
            | Core.VPi (_, domain, _) -> domain
            | _ -> raise (Core.Internal "record constructor telescope")
          in
          telescope := Session.instantiate_pi e !telescope field;
          let rec checked = function
            | [] -> false
            | helper :: rest ->
                Core.tick e.core;
                helper = auxiliaries.(index) || checked rest
          in
          if not (Core.irrelevant_field info index || checked by_clause) then (
            let target = Core.project e.core expected index projection in
            Core.set_origin e.core head;
            let typed () =
              Core.equate_argument e.core
                ~variable_type:(stack_ fun slot -> Context.slot_type ctx slot)
                ctx.Context.level domain field target [@nontail]
            in
            try
              match Session.path_type e domain with
              | None -> (
                  match Core.force e.core domain with
                  | Core.VDef (data, spine) -> (
                      match Session.datatype_of e data with
                      | Some ({ Core.record = true; _ } as child) -> (
                          match nested auxiliaries.(index) data with
                          | Some helpers ->
                              let depth = Core.depth e.core in
                              Core.enter e.core;
                              let parameters =
                                Context.take child.Core.parameters
                                  (Session.arguments_of_spine e spine)
                              in
                              compare child helpers parameters field target;
                              Core.restore_depth e.core depth
                          | None -> Core.equate e.core ctx.level field target)
                      | _ -> (
                          match (Core.global e.core data).Core.definition with
                          | Core.Primitive (Core.Kan (Core.Glue_type _, _)) ->
                              (* Compare the partial arguments of glued values
                                 on each face of their common extent. *)
                              typed ()
                          | _ -> Core.equate e.core ctx.level field target))
                  | Core.VPi (binder, input, codomain) -> (
                      let check_at (scope : Session.ctx) argument =
                        Core.equate_argument e.core
                          ~variable_type:(stack_ fun slot ->
                            Context.slot_type scope slot)
                          scope.Context.level
                          (Core.instantiate e.core codomain argument)
                          (Core.apply e.core field argument)
                          (Core.apply e.core target argument) [@nontail]
                      in
                      let split =
                        match Core.force e.core input with
                        | Core.VDef (data, spine)
                          when (not binder.Core.irrelevant)
                               && (Session.builtin e "NATURAL" = Some data
                                  || Session.Ids.mem e.session.higher_inductive
                                       data) ->
                            Option.map
                              (fun branches -> (data, spine, branches))
                              (field_split e auxiliaries.(index) (ctx.level + 1)
                                 data)
                        | _ -> None
                      in
                      match split with
                      | Some (data, [], branches)
                        when Session.builtin e "NATURAL" = Some data
                             && covers_naturals e data branches ->
                          check_at ctx (Core.VLit (Core.Nat 0));
                          let successor =
                            Core.VCon
                              ( e.core.nat_suc,
                                [
                                  {
                                    Core.operand_raw =
                                      Core.VRigid (ctx.level, []);
                                  };
                                ] )
                          in
                          check_at
                            (Session.bind e ctx "" binder input)
                            successor
                      | Some (data, spine, branches)
                        when Session.Ids.mem e.session.higher_inductive data
                             && (Core.datatype_info e.core data).Core.indices
                                = 0 ->
                          let cases =
                            Indices.path_cases e ctx head ~direct:true data
                              spine
                          in
                          if
                            Array.length cases = 0
                            || Array.length cases <> Iarray.length branches
                          then raise Core.Mismatch;
                          Array.iteri
                            (fun ordinal (_, count, outcome) ->
                              Core.tick e.core;
                              match (Iarray.get branches ordinal, outcome) with
                              | Some (fields, _), Indices.Refined (scope, value)
                                when fields = count ->
                                  check_at scope value
                              | _ -> raise Core.Mismatch)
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
                              let check_at (inner : Session.ctx) =
                                let input = Session.refresh e inner input in
                                match
                                  refutation e (inner.Context.level + 1)
                                    inner.level input
                                with
                                | Some _ -> ()
                                | None ->
                                    Core.equate_argument e.core
                                      ~variable_type:(stack_ fun k ->
                                        Context.slot_type inner k)
                                      inner.level
                                      (Session.refresh e inner domain)
                                      (Session.refresh e inner field)
                                      (Session.refresh e inner target)
                                    [@nontail]
                              in
                              refine_natural e ctx slot check_at))
                  | _ -> Core.equate e.core ctx.level field target)
              | Some _ -> (
                  let compare_path (scope : Session.ctx) field target =
                    let fresh = Core.VRigid (scope.Context.level, []) in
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
                          compare_path inner
                            (Session.refresh e inner field)
                            (Session.refresh e inner target)))
            with Core.Mismatch ->
              Session.fail e head
                (Printf.sprintf "%s != %s at the endpoint %s of the path"
                   (Session.show e ctx field)
                   (Session.show e ctx target)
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
        match Core.force e.Session.core type_ with
        | Core.VPi (_, domain, closure) -> (
            match refutation e (size + 1) size domain with
            | Some tree -> Some (Core.Bind tree)
            | None ->
                Option.map
                  (fun tree -> Core.Bind tree)
                  (open_ (size + 1)
                     (Core.instantiate e.core closure (Core.VRigid (size, []))))
            )
        | _ -> None
      in
      match infer with
      | Some infer -> Session.install e auxiliary (infer ())
      | None when not (Options.infer_absurd_clauses e.options) ->
          Session.fail e head message
      | None -> (
          match open_ 0 (Core.global e.core auxiliary).Core.type_value with
          | Some tree -> Session.install e auxiliary tree
          | None -> Session.fail e head message))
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
              match
                (Core.global e.Session.core earlier.auxiliary).Core.definition
              with
              | Core.Function fn ->
                  let tree = fn.Core.tree in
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
          List.iter
            (fun ((fn : Core.function_), tree) -> fn.Core.tree <- tree)
            hidden)
        (fun () -> check part);
      defined := part :: !defined)
    parts;
  (* A copattern definition shares its original parameters across
     clauses. Link the checked helpers after both fields are visible. *)
  match (Core.global e.core id).Core.call_plan with
  | Core.Pair_call plan -> (
      let first = Core.global e.core plan.first in
      let second = Core.global e.core plan.second in
      let link field source sibling =
        match field.Core.call_plan with
        | Core.Ordinary_call | Core.Demand_call _ ->
            field.call_plan <- Core.Pair_member { owner = id; source; sibling }
        | _ -> ()
      in
      match (first.Core.definition, second.Core.definition) with
      | ( Core.Function { Core.tree = Some a; Core.builtin = None; _ },
          Core.Function { Core.tree = Some b; Core.builtin = None; _ } ) ->
          link first a b;
          link second b a
      | _ -> ())
  | _ -> ()
