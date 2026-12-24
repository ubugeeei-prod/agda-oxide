module Headers = Datatype_headers
module Targets = Datatype_targets

type constructor = {
  id : int;
  token : int;
  origin : int;
  (* The type as written, for positivity, and the number of globals before it
     was elaborated. *)
  written : Term.term * int;
}

(* The constructors checked so far, newest first. *)
type t = {
  checked : constructor list;
  count : int;
  spellings : Session.Spellings.t;
  (* Universe checks blocked on a level that the header left open, as the
     token to blame and the constructor's sort. *)
  blocked_sorts : (int * Term.vsort) list;
}

let empty () =
  {
    checked = [];
    count = 0;
    spellings = Session.Spellings.of_list [];
    blocked_sorts = [];
  }

let fits (datatype : Targets.datatype) sort =
  Unify.sort_leq datatype.state.core datatype.parameters.level sort
    datatype.sort

let refuse_universe (e : Session.state) origin =
  Session.fail e origin
    "this constructor does not fit in the universe of its datatype"

let check_blocked_sort (datatype : Targets.datatype) (origin, sort) =
  if not (fits datatype sort) then refuse_universe datatype.state origin

(* Upstream checks that each argument of a constructor fits in the datatype's
   sort while it checks the constructor's type ([fitsIn]), so that check may
   solve the level of an argument's type before unsolved metavariables are
   reported. The combined sort of a dependent type can hide such a level
   behind a postponed equation, so compare the sort of each argument in its
   own context. Only a sort that does not yet fit and still has a
   metavariable needs this. *)
let solve_argument_levels (datatype : Targets.datatype) ~first type_ sort =
  let e = datatype.state in
  let core = e.core in
  let rec visit (ctx : Session.ctx) type_ =
    match Eval.force core type_ with
    | Term.VPi (binder, domain, closure) ->
        (match Kernel.infer_sort e ctx (Session.quote_type e ctx domain) with
        | domain_sort ->
            Unify.solve_sort_leq
              ~open_sort:(Sizes.open_sort_level e ~first)
              core ctx.level domain_sort datatype.sort
        | exception (Kernel.Ill_typed _ | Kernel.Unsolved_metavariable) -> ());
        visit
          (Session.bind e ctx "" binder domain)
          (Eval.instantiate core closure (Term.VRigid (ctx.level, [])))
    | _ -> ()
  in
  if
    Session.sort_has_meta e datatype.parameters.level sort
    && not (fits datatype sort)
  then visit datatype.parameters type_

(* The declaration of one or more constructors of the same type. *)
type signature = { written_type : Parse.expr; erased : bool }

(* A constructor's elaborated type. Its sort is inferred with it unless
   generalization added hidden arguments. *)
type elaborated = {
  term : Term.term;
  inferred_sort : Term.vsort;
  generalized : bool;
}

let mentions_earlier (e : Session.state) spellings (type_ : Parse.expr) =
  let is_earlier token =
    Session.Spellings.mem (Session.text e token) spellings
    && Lex.kind e.tokens token = Lex.Name
  in
  let rec search token =
    token <= type_.last && (is_earlier token || search (token + 1))
  in
  search type_.first

let elaborate_type (datatype : Targets.datatype) constructors signature token =
  let e = datatype.state in
  let compile_time = signature.erased || not (Options.without_k e.options) in
  match
    Generalization.signature ~sorts:true ~constructor:datatype.id ~compile_time
      e datatype.parameters signature.written_type
  with
  | term, inferred_sort, count ->
      { term; inferred_sort; generalized = count > 0 }
  | exception Session.Error _
    when Options.cubical e.options <> `None
         && mentions_earlier e constructors.spellings signature.written_type ->
      Targets.refuse_higher_inductive e token

(* The hidden arguments that generalization adds are constructor fields.
   Include their domains in the universe check. *)
let constructor_sort (datatype : Targets.datatype) token elaborated =
  let e = datatype.state in
  if not elaborated.generalized then elaborated.inferred_sort
  else
    try Kernel.core_sort e datatype.parameters elaborated.term
    with Kernel.Ill_typed reason ->
      Session.fail e token
        ("the constructor type is not well-formed after generalization: "
       ^ reason)

(* Settle the constructor's metavariables and return its sort. The sort can
   instead wait, with those metavariables, for a later signature of the mutual
   block. *)
type settled_sort = Settled of Term.vsort | Waits_for_block

let settle_sort (datatype : Targets.datatype) ~first ~origin token elaborated
    type_ early_sort =
  let e = datatype.state in
  Option.iter (solve_argument_levels datatype ~first type_) early_sort;
  let level = datatype.parameters.level in
  let waiting =
    match (e.mutual_sorts, early_sort) with
    | Some entries, Some sort
      when e.pending <> []
           && (not elaborated.generalized)
           && Term.meta_count e.core > first
           && Session.sort_has_meta e level sort ->
        Some (entries, sort)
    | _ -> None
  in
  Metas.finish_declaration ~defer:(Option.is_some waiting) e first;
  match waiting with
  | Some (entries, actual) ->
      let entry =
        {
          Session.holes = (first, Term.meta_count e.core);
          origin;
          depth = level;
          actual;
          expected = datatype.sort;
        }
      in
      e.mutual_sorts <- Some (entry :: entries);
      Waits_for_block
  | None ->
      (* A level in a generalized constructor can still look dependent until
         the target fixes its parameters. *)
      Settled
        (match early_sort with
        | Some sort -> sort
        | None -> constructor_sort datatype token elaborated)

(* The sort of a constructor that does not fit yet, when a parameter or level
   that the header left open can still make it fit. *)
let check_sort (datatype : Targets.datatype) origin sort =
  let e = datatype.state in
  let has_meta = Session.sort_has_meta e datatype.parameters.level in
  if fits datatype sort then None
  else if
    List.exists (fun (owner, _, _) -> owner = datatype.id) e.deferred
    && (has_meta sort || has_meta datatype.sort)
  then Some (origin, sort)
  else refuse_universe e origin

(* Indexed constructors without K keep the parameters' declared quantities.
   In all cases preserve the enclosing module. *)
let hidden_parameters (datatype : Targets.datatype) =
  let options = datatype.state.options in
  if
    Options.erasure options
    && (datatype.info.indices = 0 || not (Options.without_k options))
  then Context.erase_from datatype.outer.level datatype.parameters
  else datatype.parameters

let add_global (datatype : Targets.datatype) ~ordinal ~fields spelling type_
    ~written =
  let e = datatype.state in
  let type_ = Session.quote_type e datatype.parameters type_ in
  let index_fields =
    Headers.linear_index_fields e datatype.id datatype.info fields type_
  in
  let hidden = hidden_parameters datatype in
  let id =
    Headers.add_global e ~name:spelling
      ~type_:(Context.close_hidden hidden type_)
      (Term.Constructor
         {
           Term.datatype = datatype.id;
           ordinal;
           parameters = datatype.parameters.level;
           fields;
           index_fields;
         })
  in
  let signature = Context.close_hidden hidden written in
  if fields > 0 then
    Session.Ids.replace e.session.constructor_signatures id signature;
  (id, signature)

let scope_entry (e : Session.state) spelling id =
  Scope.entry
    (Session.plain_constructors [ id ])
    (Session.pending_fixity e spelling)

(* Later path endpoints can name earlier points. Keep overloads local until
   positivity has been checked. *)
let show_to_later_constructors (e : Session.state) spelling id =
  if Options.cubical e.options <> `None then
    e.scope <-
      Scope.add e.scope spelling
        (Session.add_overloads
           (scope_entry e spelling id)
           (Scope.find e.scope spelling))

let check_constructor (datatype : Targets.datatype) signature constructors token
    =
  let e = datatype.state in
  let first = Term.meta_count e.core and globals = Term.global_count e.core in
  let origin = signature.written_type.first in
  let elaborated = elaborate_type datatype constructors signature token in
  let early_sort =
    if Options.cumulativity e.options then None
    else Some (constructor_sort datatype token elaborated)
  in
  let type_ = Session.eval e datatype.parameters elaborated.term in
  (* The result fixes any omitted datatype parameters, which may still occur
     in the type of an inferred field. *)
  let fields = Targets.check datatype ~token ~origin type_ in
  let blocked_sort =
    match
      settle_sort datatype ~first ~origin token elaborated type_ early_sort
    with
    | Waits_for_block -> None
    | Settled sort -> check_sort datatype origin sort
  in
  let spelling = Session.text e token in
  if Session.Spellings.mem spelling constructors.spellings then
    Session.fail e token ("duplicate constructor " ^ spelling);
  Session.fresh e token spelling Session.Constructor;
  let id, written =
    add_global datatype ~ordinal:constructors.count ~fields spelling type_
      ~written:elaborated.term
  in
  show_to_later_constructors e spelling id;
  if signature.erased || e.compile_time > 0 then
    Session.Ids.replace e.session.erased id ();
  {
    checked =
      { id; token; origin; written = (written, globals) }
      :: constructors.checked;
    count = constructors.count + 1;
    spellings = Session.Spellings.add spelling constructors.spellings;
    blocked_sorts = Option.to_list blocked_sort @ constructors.blocked_sorts;
  }

let check_declaration (datatype : Targets.datatype) constructors
    (declaration : Parse.declaration) =
  let e = datatype.state in
  match declaration.decl with
  | Parse.Signature { names; type_; erasure; tactic; _ } ->
      Definitions.refuse_tactic e tactic;
      let signature =
        { written_type = type_; erased = Option.is_some erasure }
      in
      List.fold_left (check_constructor datatype signature) constructors names
  | _ ->
      Session.fail e declaration.token
        "only constructor signatures can appear in a datatype"

(* Check the constructors in order. In the result they stand in declaration
   order as well. *)
let check (datatype : Targets.datatype) declarations =
  let e = datatype.state in
  let scope = e.scope in
  let constructors =
    List.fold_left
      (check_declaration datatype)
      (empty ())
      (Headers.flatten_instances declarations)
  in
  if Options.cubical e.options <> `None then e.scope <- scope;
  {
    constructors with
    checked = List.rev constructors.checked;
    blocked_sorts = List.rev constructors.blocked_sorts;
  }
