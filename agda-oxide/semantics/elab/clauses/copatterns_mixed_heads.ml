let projected (_, _, lhs) =
  match lhs with Patterns.Lhs_field _ -> true | _ -> false

let same_atom e (a : Parse.expr) (b : Parse.expr) =
  let rec tokens i =
    if i > a.last then true
    else (
      Term.tick e.Session.core;
      String.equal (Session.text e i) (Session.text e (b.first + i - a.first))
      && tokens (i + 1))
  in
  a.last - a.first = b.last - b.first && tokens a.first

(* A later branch can project again after the second field takes
   arguments, as in [fst (snd (f (suc n)) x i)]. *)
let nested_branches clauses =
  List.exists
    (function
      | _, _, Patterns.Lhs_field (Patterns.Lhs_field (_, _, _, _ :: _), _, _, _)
        ->
          true
      | _ -> false)
    clauses

(* A field can spell out leading implicit parameters. Keep that
   pattern for the regular telescope check, and never introduce
   its name into a field that already uses the spelling. *)
let explicit_name e ctx = function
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

(* In [fst (f (left x)), snd (f (left x)), …] grouping by field
   would hide the first projection until its other branches are known.
   Split first only for complete runs in declaration order. Each run
   must bind the same names and start with a fresh constructor. *)
let branch_fields (e : Session.state) ctx data clauses =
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
                 (Term.eta_record e.core
                    (Session.constructor_of e id).Term.datatype))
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
        Term.tick e.core;
        match
          Option.map Session.alias_target (Session.named_entity e ctx head)
        with
        | Some (Session.Constructors uses) ->
            List.exists
              (fun use ->
                Term.tick e.core;
                (Session.constructor_of e use.Session.constructor)
                  .Term.parameters > 0)
              uses
        | _ -> false)
    | _ -> false
  in
  (* Group a complete pair in each disjoint constructor branch.
     Checking all first fields together would hide even the first
     branch from its own dependent second field. *)
  let rec branch_argument args =
    match args with
    | [ Mixfix.Leaf ({ Parse.form = Parse.Ident | Parse.Paren _; _ } as arg) ]
      ->
        Some arg
    | _ -> (
        (* Only the final constructor selects a branch. The later
           merge still checks all named binders for agreement and capture. *)
        match explicit_name e ctx args with
        | Some (_, rest) ->
            Term.tick e.core;
            branch_argument rest
        | None -> None)
  in
  let pairs fields =
    (* The first component can itself be given by a complete pair of
       projections. Recognize that run for the branch test only. The
       lambda still checks both original clauses at the refined type. *)
    let same_arg a b =
      match (a, b) with
      | Mixfix.Leaf a, Mixfix.Leaf b -> same_atom e a b
      | _ -> false
    in
    let nested, clauses =
      match clauses with
      | ( tok,
          a,
          Patterns.Lhs_field
            ( (Patterns.Lhs_field (Patterns.Lhs_name (_, _, args), [ f ], _, [])
               as inner),
              [ i ],
              _,
              [] ) )
        :: ( _,
             b,
             Patterns.Lhs_field
               ( Patterns.Lhs_field
                   (Patterns.Lhs_name (_, _, more), [ g ], _, []),
                 [ j ],
                 _,
                 [] ) )
        :: rest
        when f = fields.(0)
             && f = g && i = f
             && j = fields.(1)
             && plain b
             && List.equal same_arg args more ->
          (true, (tok, a, inner) :: rest)
      | _ -> (false, clauses)
    in
    let argument = function
      | Mixfix.Leaf ({ Parse.form = Parse.Ident; _ } as atom)
        :: (_ :: _ as rest)
        when nested
             &&
             match Patterns.pattern_of e ctx atom with
             | Session.P_var _ -> true
             | _ -> false ->
          branch_argument rest
      | args -> branch_argument args
    in
    let seen = Session.Ids.create 4 in
    let rec collect start complete = function
      | [] -> complete
      | (_, clause, lhs) :: rest -> (
          Term.tick e.core;
          let inner, nested =
            match lhs with
            | Patterns.Lhs_field ((Patterns.Lhs_field _ as inner), _, _, _) ->
                (inner, true)
            | _ -> (lhs, false)
          in
          plain clause
          &&
          match inner with
          | Patterns.Lhs_field
              (Patterns.Lhs_name (_, _, args), [ field ], _, after) -> (
              match argument args with
              | None -> false
              | Some arg ->
                  if field = fields.(0) then
                    (complete || Option.is_none start)
                    && (not nested) && after = [] && fresh seen arg
                    && collect (Some arg) false rest
                  else
                    field = fields.(1)
                    && Option.fold ~none:false
                         ~some:(fun first -> same_atom e first arg)
                         start
                    && collect start true rest)
          | _ -> false)
    in
    (nested || nested_branches clauses)
    && collect None false clauses
    && Session.Ids.length seen > 1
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
          Term.tick e.core;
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
    when info.Term.record && info.eta && info.defined
         && not (Session.Ids.mem e.session.coinductive data) ->
      run info.projections
      || (Array.length info.projections = 2 && pairs info.projections)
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
    | Mixfix.Apply (f, xs), Mixfix.Apply (g, ys) ->
        Term.tick e.Session.core;
        same f g && List.equal same xs ys
    | Mixfix.Operator (f, a, xs), Mixfix.Operator (g, b, ys) ->
        Term.tick e.Session.core;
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
          (Term.tick e.core;
           String.equal (Session.text e i) spelling || mentions (i + 1))
        in
        mentions expr.first
    | Mixfix.Apply (head, args) ->
        Term.tick e.core;
        mentions spelling head || List.exists (mentions spelling) args
    | Mixfix.Operator (_, atom, args) ->
        Term.tick e.core;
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
      || ids = []
      || Session.fields_of e ctx atom <> ids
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
          ((Patterns.Lhs_name (_, _, args) as root), ids, atom, trailing) ->
          let scope = trailing @ args in
          let after =
            List.concat_map
              (fun (ids, atom, after) ->
                Term.tick e.core;
                let part = field scope clause ids atom after in
                List.map (fun pattern -> Mixfix.Leaf pattern) part.patterns)
              suffix
          in
          Patterns.Lhs_field (root, ids, atom, trailing @ after)
      | Patterns.Lhs_field
          ((Patterns.Lhs_field (_, _, _, []) as inner), ids, atom, after) ->
          Term.tick e.core;
          collect ((ids, atom, after) :: suffix) inner
      | _ -> lhs
    in
    match lhs with
    | Patterns.Lhs_field
        ( (Patterns.Lhs_field (Patterns.Lhs_name _, _, _, _ :: _) as inner),
          ids,
          atom,
          after ) ->
        (* The intervening arguments stay before the next projection.
           Include them in the check for a shadowed field name. *)
        (token, clause, collect [ (ids, atom, after) ] inner)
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
    Term.tick e.core;
    match (left, right) with
    | a :: more, b :: rest when same a b -> disjoint more rest
    | a :: _, b :: _ -> (
        match (constructor a, constructor b) with
        | Some x, Some y when x <> y ->
            (Session.constructor_of e x).Term.datatype
            = (Session.constructor_of e y).Term.datatype
        | _ -> false)
    | _ -> false
  in
  (* A positional implicit variable can also be omitted in sibling
     projections. Keep its original pattern and apply the same capture
     checks as for named implicits before joining the branches. *)
  let explicit_name = function
    | Mixfix.Leaf
        { Parse.form = Parse.Braces ({ form = Parse.Ident; _ } as atom); _ }
      :: rest
      when atom.first = atom.last -> (
        match Patterns.pattern_of e ctx atom with
        | Session.P_var (name, _) -> Some (name, rest)
        | _ -> None)
    | args -> explicit_name e ctx args
  in
  let absent name (clause : Parse.clause) =
    let unused (expr : Parse.expr) =
      let rec check i =
        Term.tick e.core;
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
  (* Projections can name different arguments of the same branch.
     A wildcard may take the other clause's variable only when the
     new binder cannot capture any occurrence in the receiving clauses. *)
  let align arguments previous args clause =
    let variable clauses = function
      | Mixfix.Leaf ({ Parse.form = Ident; _ } as expr) -> (
          match Patterns.pattern_of e ctx expr with
          | Session.P_var (name, _) -> List.for_all (absent name) clauses
          | _ -> false)
      | _ -> false
    in
    let rec loop acc left right =
      Term.tick e.core;
      match (left, right) with
      | [], [] -> Some (List.rev acc)
      | a :: xs, b :: ys when same a b -> loop (a :: acc) xs ys
      | Mixfix.Leaf { Parse.form = Underscore; _ } :: xs, b :: ys
        when variable previous b ->
          loop (b :: acc) xs ys
      | a :: xs, Mixfix.Leaf { Parse.form = Underscore; _ } :: ys
        when variable [ clause ] a ->
          loop (a :: acc) xs ys
      | _ -> None
    in
    loop [] arguments args
  in
  (* Each branch keeps the longer telescope. Only a common prefix of
     identical named binders may precede the extra implicit variables.
     Check each extra name against every clause that omitted it. *)
  let rec extends clauses longer shorter =
    Term.tick e.core;
    match explicit_name longer with
    | Some (name, rest) ->
        List.for_all (absent name) clauses && extends clauses rest shorter
    | None -> List.equal same longer shorter
  in
  let rec common left right =
    match (left, right) with
    | a :: xs, b :: ys when Option.is_some (explicit_name left) && same a b ->
        Term.tick e.core;
        common xs ys
    | _ -> #(left, right)
  in
  let merge arguments previous args clause =
    if List.equal same arguments args then Some arguments
    else
      let #(left, right) = common arguments args in
      match (explicit_name left, explicit_name right) with
      | Some _, None when extends [ clause ] left right -> Some arguments
      | None, Some _ when extends previous right left -> Some args
      | _ -> align arguments previous args clause
  in
  (* For disjointness the explicit constructors alone suffice. Keep
     conflicting named patterns as a barrier. *)
  let rec visible args =
    match explicit_name args with
    | Some (_, rest) ->
        Term.tick e.core;
        visible rest
    | None -> args
  in
  let separate prefix other =
    let #(left, right) = common prefix other in
    match (explicit_name left, explicit_name right) with
    | Some _, Some _ -> false
    | _ -> disjoint (visible left) (visible right)
  in
  (* In [fst (f true x y)] and [snd (f true x .x) refl] only the
     constructor selects the outer branch. Keep the trailing patterns
     in the field clauses so splitting on [refl] can force [.x]. *)
  let split args following =
    let rec take record_suffix suffix = function
      (* The record witness after a constructor can use different field
         names or wildcards in each projection. Leave each irrefutable
         pattern inside its own clause, with coverage checked there. *)
      | Mixfix.Leaf ({ Parse.form = Paren _; _ } as expr) :: rest
        when match Patterns.pattern_of e ctx expr with
             | Session.P_con ([ id ], fields, _) ->
                 Term.eta_record e.core
                   (Session.constructor_of e id).Term.datatype
                 && List.for_all
                      (fun (arg : Session.arg_pattern) ->
                        match arg.pattern with
                        | Session.P_var _ | Session.P_wild -> true
                        | _ -> false)
                      fields
             | _ -> false ->
          Term.tick e.core;
          take true (expr :: suffix) rest
      | Mixfix.Leaf
          ({ Parse.form = Ident | Underscore | Dot _ | Paren _; _ } as expr)
        :: rest
        when match Patterns.argument_form expr with
             | #(_, (Braces _ | Double_braces _)) -> false
             | _ -> (
                 match Patterns.pattern_of e ctx expr with
                 | Session.P_var _ | Session.P_wild | Session.P_dot _ -> true
                 | _ -> false) ->
          Term.tick e.core;
          take record_suffix (expr :: suffix) rest
      | head :: _ as reversed
        when suffix <> [] && Option.is_some (constructor head) ->
          let prefix = List.rev reversed in
          (* A whole-value clause may still need the trailing arguments.
             Move a record pattern only if every whole-value clause,
             even an earlier one, selects a disjoint branch. *)
          if
            List.for_all
              (fun (_, _, lhs) ->
                Term.tick e.core;
                match lhs with
                | Patterns.Lhs_name (_, _, other) -> separate prefix other
                | Patterns.Lhs_field _ -> true
                | Patterns.Lhs_ellipsis -> false)
              (if record_suffix && not only_fields then clauses else following)
          then (prefix, suffix)
          else (args, [])
      | _ -> (args, [])
    in
    take false [] (List.rev args)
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
      Term.tick e.core;
      match pattern with
      | Session.P_var (name, token) -> check name token
      | Session.P_as (name, token, nested) ->
          check name token;
          names nested
      | Session.P_con (_, children, _) | Session.P_forced (_, children, _) ->
          List.iter
            (fun (child : Session.arg_pattern) -> names child.pattern)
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
