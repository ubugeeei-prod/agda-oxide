let same_atom e (a : Parse.expr) (b : Parse.expr) =
  let rec same_tokens i =
    if i > a.last then true
    else (
      Term.tick e.Session.core;
      String.equal (Session.text e i) (Session.text e (b.first + i - a.first))
      && same_tokens (i + 1))
  in
  a.last - a.first = b.last - b.first && same_tokens a.first

(* Whether two arguments are written with the same tokens. *)
let rec same e left right =
  match (left, right) with
  | Mixfix.Leaf a, Mixfix.Leaf b -> same_atom e a b
  | Mixfix.Apply (f, xs), Mixfix.Apply (g, ys) ->
      Term.tick e.Session.core;
      same e f g && List.equal (same e) xs ys
  | Mixfix.Operator (f, a, xs), Mixfix.Operator (g, b, ys) ->
      Term.tick e.Session.core;
      String.equal f g
      && same e (Mixfix.Leaf a) (Mixfix.Leaf b)
      && List.equal (same e) xs ys
  | _ -> false

(* Whether any token of the argument has this spelling. *)
let rec mentions e spelling = function
  | Mixfix.Leaf (expr : Parse.expr) ->
      let rec occurs_from i =
        i <= expr.last
        &&
        (Term.tick e.Session.core;
         String.equal (Session.text e i) spelling || occurs_from (i + 1))
      in
      occurs_from expr.first
  | Mixfix.Apply (head, args) ->
      Term.tick e.Session.core;
      mentions e spelling head || List.exists (mentions e spelling) args
  | Mixfix.Operator (_, atom, args) ->
      Term.tick e.Session.core;
      mentions e spelling (Mixfix.Leaf atom)
      || List.exists (mentions e spelling) args
  | _ -> true

(* A variable or a wildcard, which matches every value. *)
let is_irrefutable (arg : Session.arg_pattern) =
  match arg.pattern with Session.P_var _ | Session.P_wild -> true | _ -> false

(* A field can spell out leading implicit parameters. Keep that
   pattern for the regular telescope check, and never introduce
   its name into a field that already uses the spelling. *)
let named_implicit e ctx = function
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

(* A positional implicit variable can also be omitted in sibling
   projections. Keep its original pattern and apply the same capture
   checks as for named implicits before joining the branches. *)
let leading_implicit e ctx = function
  | Mixfix.Leaf
      { Parse.form = Parse.Braces ({ form = Parse.Ident; _ } as atom); _ }
    :: rest
    when atom.first = atom.last -> (
      match Patterns.pattern_of e ctx atom with
      | Session.P_var (name, _) -> Some (name, rest)
      | _ -> None)
  | args -> named_implicit e ctx args

(* The constructor that an argument selects, if there is just one. *)
let constructor e ctx = function
  | Mixfix.Leaf ({ Parse.form = Parse.Ident | Parse.Paren _; _ } as atom) -> (
      match Patterns.pattern_of e ctx atom with
      | Session.P_con ([ id ], _, _) -> Some id
      | _ -> None)
  | _ -> None

(* Cross another branch only when the first differing argument
   selects distinct constructors of the same datatype. An ordinary
   clause or a possibly overlapping pattern remains a barrier. *)
let rec disjoint e ctx left right =
  Term.tick e.Session.core;
  match (left, right) with
  | a :: more, b :: rest when same e a b -> disjoint e ctx more rest
  | a :: _, b :: _ -> (
      match (constructor e ctx a, constructor e ctx b) with
      | Some x, Some y when x <> y ->
          (Session.constructor_of e x).Term.datatype
          = (Session.constructor_of e y).Term.datatype
      | _ -> false)
  | _ -> false

(* Whether the clause can receive a binder called [name] that it omitted. Do
   not introduce the binder into a local block whose declarations may already
   refer to that name. *)
let absent e name (clause : Parse.clause) =
  let is_unused (expr : Parse.expr) =
    let rec absent_from i =
      Term.tick e.Session.core;
      i > expr.last
      || ((not (String.equal name (Session.text e i))) && absent_from (i + 1))
    in
    absent_from expr.first
  in
  clause.where_ = None && is_unused clause.lhs
  && Option.fold ~none:true ~some:is_unused clause.rhs

(* Projections can name different arguments of the same branch.
   A wildcard may take the other clause's variable only when the
   new binder cannot capture any occurrence in the receiving clauses. *)
let align e ctx arguments previous args clause =
  let is_free_variable clauses = function
    | Mixfix.Leaf ({ Parse.form = Ident; _ } as expr) -> (
        match Patterns.pattern_of e ctx expr with
        | Session.P_var (name, _) -> List.for_all (absent e name) clauses
        | _ -> false)
    | _ -> false
  in
  let rec loop aligned left right =
    Term.tick e.Session.core;
    match (left, right) with
    | [], [] -> Some (List.rev aligned)
    | a :: xs, b :: ys when same e a b -> loop (a :: aligned) xs ys
    | Mixfix.Leaf { Parse.form = Underscore; _ } :: xs, b :: ys
      when is_free_variable previous b ->
        loop (b :: aligned) xs ys
    | a :: xs, Mixfix.Leaf { Parse.form = Underscore; _ } :: ys
      when is_free_variable [ clause ] a ->
        loop (a :: aligned) xs ys
    | _ -> None
  in
  loop [] arguments args

(* Whether [longer] is [shorter] after more implicit variables, none of which
   occurs in the [clauses] that omitted it. *)
let rec extends e ctx clauses longer shorter =
  Term.tick e.Session.core;
  match leading_implicit e ctx longer with
  | Some (name, rest) ->
      List.for_all (absent e name) clauses && extends e ctx clauses rest shorter
  | None -> List.equal (same e) longer shorter

(* What follows the implicit variables that both begin with. *)
let rec after_common_implicits e ctx left right =
  match (left, right) with
  | a :: xs, b :: ys
    when Option.is_some (leading_implicit e ctx left) && same e a b ->
      Term.tick e.Session.core;
      after_common_implicits e ctx xs ys
  | _ -> #(left, right)

(* The arguments of a branch that [clause], written with [args], joins. The
   [previous] clauses of the branch share [arguments]. Each branch keeps the
   longer telescope. Only a common prefix of identical named binders may
   precede the extra implicit variables. *)
let merge e ctx arguments previous args clause =
  if List.equal (same e) arguments args then Some arguments
  else
    let #(left, right) = after_common_implicits e ctx arguments args in
    match (leading_implicit e ctx left, leading_implicit e ctx right) with
    | Some _, None when extends e ctx [ clause ] left right -> Some arguments
    | None, Some _ when extends e ctx previous right left -> Some args
    | _ -> align e ctx arguments previous args clause

let rec without_implicits e ctx args =
  match leading_implicit e ctx args with
  | Some (_, rest) ->
      Term.tick e.Session.core;
      without_implicits e ctx rest
  | None -> args

(* Whether two clauses select different branches. The explicit constructors
   alone suffice. Keep conflicting named patterns as a barrier. *)
let separate e ctx prefix other =
  let #(left, right) = after_common_implicits e ctx prefix other in
  match (leading_implicit e ctx left, leading_implicit e ctx right) with
  | Some _, Some _ -> false
  | _ ->
      disjoint e ctx
        (without_implicits e ctx left)
        (without_implicits e ctx right)
