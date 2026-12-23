(* Check a list of declarations in the order in which they are written.
   Consecutive clauses form one definition, a pragma belongs to what follows
   it, and a definition may wait for the use that fixes its type. *)

let ignore_binding _ _ _ = ()

(* Like fixity, [syntax] can wait for its target in the same block. *)
let syntax e (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Syntax { name; arguments; notation } ->
      let target = Session.text e name in
      if Option.is_none (Scope.find e.Session.scope target) then
        e.delayed_syntax <-
          { Session.target; Session.declaration } :: e.delayed_syntax
      else Notations.declare e declaration.token name arguments notation
  | _ -> raise (Term.Internal "not a syntax declaration")

(* Queue this block's later syntax when the target signature appears. *)
let later_syntax e declarations =
  let is_syntax (d : Parse.declaration) =
    match d.decl with Parse.Syntax _ -> true | _ -> false
  in
  if not (List.exists is_syntax declarations) then []
  else
    let rec collect names queued = function
      | [] -> List.rev queued
      | (declaration : Parse.declaration) :: rest -> (
          match declaration.decl with
          | Parse.Signature { names = tokens; _ } ->
              collect
                (List.fold_left
                   (fun acc token ->
                     Session.Spellings.add (Session.text e token) acc)
                   names tokens)
                queued rest
          | Parse.Syntax { name; _ } ->
              let target = Session.text e name in
              if
                Session.Spellings.mem target names
                && Option.is_none (Scope.find e.Session.scope target)
              then
                collect names
                  ({ Session.target; Session.declaration } :: queued)
                  rest
              else collect names queued rest
          | _ -> collect names queued rest)
    in
    collect (Session.Spellings.of_list []) [] declarations

(* Agda's mkFunDef inserts an underscore signature for a bare definition.
   A postponed pattern lambda must capture its own name before the enclosing
   use supplies its telescope. Keep direct inference for ordinary names
   absent from the body. Mixfix calls may use only parts of the name. *)
let declare_local_lambda e ctx (clause : Parse.clause) =
  match (clause.lhs, clause.rhs) with
  | ( { form = Parse.Ident; first; last },
      Some ({ form = Parse.Ext_lambda _; _ } as rhs) )
    when first = last && clause.where_ = None && clause.withs = []
         && clause.rewrites = [] && clause.using_ = []
         && clause.with_patterns = [] && clause.catchall = None ->
      let name = Session.text e first in
      let rec mentions i =
        i <= rhs.last
        &&
        (Term.tick e.core;
         Lex.matches e.tokens i name || mentions (i + 1))
      in
      if String.contains name '_' || mentions rhs.first then
        Definitions.declare_signature e ctx ~postulate:false first
          { Parse.first; last; form = Parse.Underscore }
  | _ -> ()

(* A checkpoint retains the outer bindings to restore, queued syntax
   and the context including names hidden up to this boundary. *)
type frame = {
  outer_fixities : Mixfix.fixity Session.Names.t;
  outer_polarities : Session.occurrence list Session.Names.t;
  outer_delayed : Session.delayed_syntax list;
  outer_postponed : Session.postponed_definition list option;
  queued : Session.delayed_syntax list;
  frame_ctx : Session.ctx;
  frame_hidden : string list;
}

let open_frame (e : Session.state) ctx declarations ~keyword =
  let outer_fixities = e.fixities in
  e.fixities <- Session.declared_fixities e outer_fixities declarations;
  (* A keyword block shares the POLARITY pragmas of the block around it,
     which looked into it. *)
  let outer_polarities = e.polarity_pragmas in
  if not keyword then
    e.polarity_pragmas <- Declaration_warnings.polarities e declarations;
  let outer_delayed = e.delayed_syntax in
  let queued = later_syntax e declarations in
  e.delayed_syntax <- queued;
  let outer_postponed = e.postponed_definitions in
  e.postponed_definitions <- Some [];
  {
    outer_fixities;
    outer_polarities;
    outer_delayed;
    outer_postponed;
    queued;
    frame_ctx = ctx;
    frame_hidden = [];
  }

let close_frame (e : Session.state) frame ~keyword =
  e.postponed_definitions <- frame.outer_postponed;
  e.fixities <- frame.outer_fixities;
  e.polarity_pragmas <- frame.outer_polarities;
  match e.delayed_syntax with
  (* A keyword block shares the names of the block around it. *)
  | { declaration = { decl = Parse.Syntax { name; _ }; _ }; _ } :: _
    when not keyword ->
      Session.fail e name ("not in scope: " ^ Session.text e name)
  | _ :: _ when not keyword ->
      raise (Term.Internal "delayed syntax declaration")
  | waiting -> e.delayed_syntax <- waiting @ frame.outer_delayed

type postulate_mode = [ `Instance | `Instance_block | `Ordinary ]

type declare_one =
  ?postulate_mode:postulate_mode ->
  ?before_final_clauses:(Session.ctx -> unit) ->
  Session.state ->
  Session.ctx ->
  Parse.declaration ->
  unit

(* Every signature must have its definition by the end of a block. *)
let require_definitions (e : Session.state) =
  match e.pending with
  | (_, missing) :: _ ->
      Session.fail e missing ("missing definition of " ^ Session.text e missing)
  | [] -> ()

type clause = int * Parse.clause * Patterns.lhs

(* A local definition whose type a later use can determine. *)
type waiting_definition = {
  signature : int * int;
  definition_ctx : Session.ctx;
  written_in : Session.written_scope;
  notations : (Term.term Lazy.t list * Mixfix.notation) list;
  clauses : clause list;
}

type progress = {
  e : Session.state;
  declare_one : declare_one;
  postulate_mode : postulate_mode;
  enclosing_use : (Session.ctx -> unit) option;
      (** Check the expression around local declarations, whose use of them can
          fix their types. *)
  frame : frame;
  boundary : (Parse.declaration list -> frame -> unit) option;
  mutable ctx : Session.ctx;
  mutable hidden : string list;
  mutable waiting : waiting_definition list;
      (** A later use can determine a local record's carrier or the domain of an
          interval pattern. Replay the whole group in its written scope so a
          later declaration may constrain the type but cannot add names. *)
}

(* Cubical systems and projected definitions need the enclosing expression
   even before their first check. *)
let use_before_final_clauses { e; enclosing_use; _ } =
  if Options.cubical e.options = `None then None else enclosing_use

let supply_use progress =
  Option.iter (fun use -> use progress.ctx) progress.enclosing_use

(* Finish the declaration at [token]: the names it defined come into scope. *)
let step progress token =
  let e = progress.e in
  Definitions.retry_postponed_definitions ~final:false e;
  (* Cached instances serve repeated demands within one declaration.
     Release them before the next one retains more values. *)
  Term.release_instances e.core;
  (* Outside let, a definition cannot take the name of a variable that is
     bound around it: a pattern variable or a module parameter. *)
  let refuse_bound name =
    if Context.lookup progress.ctx name >= 0 then
      Session.fail e token
        ("duplicate definition of " ^ name ^ ": it is a variable bound here")
  in
  if not e.shadowing then List.iter refuse_bound e.defined;
  progress.ctx <- Context.hide e.defined progress.ctx;
  progress.hidden <- e.defined @ progress.hidden;
  e.defined <- [];
  Session.conceal e

let reach_boundary progress remaining =
  match (progress.boundary, remaining, progress.waiting) with
  | Some reach, _ :: _, [] ->
      reach remaining
        {
          progress.frame with
          frame_ctx = progress.ctx;
          frame_hidden = progress.hidden;
        }
  | _ -> ()

(* The clauses at the head of a list. *)

let take_clauses e declarations =
  let rec take clauses catchall = function
    | ({ decl = Parse.Pragma; token } : Parse.declaration) :: rest
      when Pragmas.is_catchall e token ->
        if Option.is_none catchall then take clauses (Some token) rest
        else (
          Pragmas.invalid_catchall e token;
          take clauses catchall rest)
    | { decl = Parse.Clause clause; token } :: rest
      when not (Patterns.record_binding e clause) ->
        (* Agda retains no pragma range on the first clause. *)
        let clause =
          if Option.is_some catchall && clauses <> [] then
            { clause with catchall }
          else clause
        in
        take ((token, clause) :: clauses) None rest
    | rest ->
        Option.iter (Pragmas.invalid_catchall e) catchall;
        (List.rev clauses, rest)
  in
  take [] None declarations

(* Record for the editor what the names in a clause head refer to. *)
let note_clause_head e ctx ((_, source, lhs) : clause) =
  (* Projections in a clause head, as [fst (f x) = …]. *)
  let rec note_fields = function
    | Patterns.Lhs_field (inner, id :: _, (atom : Parse.expr), _) ->
        Session.note_components e atom;
        Session.note_global e atom.last id;
        note_fields inner
    | Patterns.Lhs_field (inner, [], _, _) -> note_fields inner
    | Patterns.Lhs_name _ | Patterns.Lhs_ellipsis -> ()
  in
  (* Postfix projections in a clause head, as [p .fst = …]. *)
  let rec note_postfix (expr : Parse.expr) =
    match expr.form with
    | Parse.Raw_app atoms -> List.iter note_postfix atoms
    | Parse.Paren inner -> note_postfix inner
    | Parse.Dot ({ form = Parse.Ident; _ } as field) ->
        Option.iter
          (fun (projection, _) -> Session.note_global e field.last projection)
          (Session.field_of e ctx field)
    | _ -> ()
  in
  note_fields lhs;
  note_postfix source.lhs;
  Option.iter
    (fun (name, head) ->
      Option.iter (Session.note_global e head) (Definitions.function_of e name))
    (Patterns.lhs_root lhs)

(* Whether every clause defines the function [id] and satisfies [admits]. *)
let all_define (e : Session.state) id clauses ~admits =
  let defines ((_, _, lhs) as clause : clause) =
    admits clause
    &&
    match Patterns.lhs_root lhs with
    | Some (name, _) -> Definitions.function_of e name = Some id
    | None -> false
  in
  clauses <> [] && List.for_all defines clauses

(* As upstream postpones a where definition stuck on a split, a final
   copattern definition sees the enclosing use first. The use can fix the
   record's parameters before a field splits. *)
let needs_use_first progress id clauses =
  let e = progress.e in
  let has_macro_body (source : Parse.clause) =
    Option.fold ~none:false ~some:(Heads.macro_head e progress.ctx) source.rhs
  in
  let is_system (source : Parse.clause) =
    match source.rhs with
    | Some { form = Parse.Ext_lambda (_, branches); _ } ->
        List.for_all Expression.face_clause branches
    | _ -> false
  in
  let cubical = Option.is_some (use_before_final_clauses progress) in
  Definitions.signature_open_count e id > 0
  && all_define e id clauses ~admits:(fun ((_, source, _) as clause) ->
         (Copatterns.projected clause && not (has_macro_body source))
         || (cubical && is_system source))

(* Whether the local function [id] takes an argument that a later use can
   turn into an interval point. *)
let has_pending_path_domain (e : Session.state) (ctx : Session.ctx) id =
  let type_ = ref (Term.global e.core id).Term.type_value in
  for slot = 0 to ctx.level - 1 do
    type_ :=
      Session.instantiate_pi e !type_ (Context.slot_value e.core ctx slot)
  done;
  match Eval.force e.core !type_ with
  | Term.VPi ({ Term.visibility = Term.Explicit; _ }, domain, body) ->
      Definitions.pending_path_domain e ctx domain body
  | _ -> false

let can_wait_for_use progress id clauses =
  let e = progress.e in
  let names_itself lhs =
    match Patterns.lhs_root lhs with
    | Some (name, _) -> name <> "_"
    | None -> false
  in
  e.defer_local_types && (not e.shadowing) && (not e.irrelevant_body)
  && e.compile_time = 0
  && all_define e id clauses ~admits:(fun ((_, source, lhs) as clause) ->
         Copatterns.projected clause && source.where_ = None && names_itself lhs)
  && (Option.is_some (use_before_final_clauses progress)
      && has_pending_path_domain e progress.ctx id
     || Definitions.signature_open_count e id > 0)

let define_clauses progress clauses ~last (on_binding @ local) =
  let e = progress.e in
  match (progress.enclosing_use, e.pending) with
  | Some _, [ ((id, _) as signature) ]
    when (not last) && can_wait_for_use progress id clauses ->
      let waiting =
        {
          signature;
          definition_ctx = progress.ctx;
          written_in = Definitions.current_scope e;
          notations = e.field_notations;
          clauses;
        }
      in
      progress.waiting <- waiting :: progress.waiting;
      e.pending <- []
  | use, pending ->
      (match (use, pending) with
      | Some use, [ (id, _) ] when last && needs_use_first progress id clauses
        ->
          use progress.ctx
      | _ -> ());
      Definitions.define_clauses e progress.ctx clauses on_binding

(* Check the definition at the head of the list and return what follows. *)
let check_clauses progress declarations (on_binding @ local) =
  let e = progress.e in
  (* A where helper sees preceding imports and opens. Declare it at its own
     position so they can also expose name conflicts. *)
  (match (progress.enclosing_use, declarations, e.pending) with
  | Some _, [ { Parse.decl = Parse.Clause clause; _ } ], []
    when Session.Spellings.is_empty e.declared ->
      declare_local_lambda e progress.ctx clause
  | _ -> ());
  let clauses, rest = take_clauses e declarations in
  let clauses =
    List.map
      (fun (token, clause) ->
        (token, clause, Patterns.lhs e progress.ctx clause))
      (Face_systems.join e clauses)
  in
  if Session.navigating e then
    List.iter (note_clause_head e progress.ctx) clauses;
  define_clauses progress clauses ~last:(rest = []) on_binding;
  (match clauses with (token, _, _) :: _ -> step progress token | [] -> ());
  rest

(* [record { x = a } = r] or [(a , b) = r] in a let block. *)
let check_record_binding progress token (clause : Parse.clause) =
  let is_plain =
    clause.withs = [] && clause.rewrites = [] && clause.using_ = []
    && clause.with_patterns = [] && clause.where_ = None && clause.rhs <> None
    && clause.catchall = None
  in
  if not is_plain then Session.fail progress.e token "not a valid let binding";
  Definitions.pattern_binding progress.e progress.ctx token clause;
  step progress token

let check_declaration ?before_final_clauses progress
    (declaration : Parse.declaration) =
  progress.declare_one ~postulate_mode:progress.postulate_mode
    ?before_final_clauses progress.e progress.ctx declaration

let assume_terminating (e : Session.state) id =
  Session.Ids.replace e.session.assumed_terminating id ()

(* Adjacent signatures form one implicit mutual group. Match all pending
   tokens before sealing the group ahead of its first body. *)
let check_non_terminating_signatures progress token declarations =
  let e = progress.e in
  let rec declare names = function
    | ({ Parse.decl = Parse.Signature group; _ } as signature) :: rest ->
        check_declaration progress signature;
        step progress signature.token;
        declare (List.rev_append group.names names) rest
    | { decl = Parse.Clause clause; _ } :: _ as rest
      when List.exists
             (fun name ->
               String.equal (Session.text e name)
                 (Session.text e clause.lhs.first))
             names ->
        Pragmas.seal_non_terminating e token names;
        rest
    | _ -> Session.unsupported e token "pragma NON_TERMINATING"
  in
  declare [] declarations

let rec check_all progress (declarations : Parse.declaration list)
    (on_binding @ local) =
  let e = progress.e in
  let is_queued declaration =
    List.exists
      (fun delayed -> delayed.Session.declaration == declaration)
      progress.frame.queued
  in
  reach_boundary progress declarations;
  match declarations with
  | [] -> ()
  | ({ decl = Parse.Pragma; _ } as pragma) :: rest ->
      check_pragma progress pragma rest on_binding
  | { decl = Parse.Clause clause; token } :: rest
    when Patterns.record_binding e clause ->
      check_record_binding progress token clause;
      check_all progress rest on_binding
  | { decl = Parse.Clause _; _ } :: _ ->
      let rest = check_clauses progress declarations on_binding in
      check_all progress rest on_binding
  | ({ decl = Parse.Syntax _; _ } as declaration) :: rest
    when is_queued declaration ->
      check_all progress rest on_binding
  | declaration :: rest -> check_single progress declaration rest on_binding

and check_single progress declaration rest (on_binding @ local) =
  let before_final_clauses =
    if rest = [] then use_before_final_clauses progress else None
  in
  check_declaration ?before_final_clauses progress declaration;
  step progress declaration.token;
  check_all progress rest on_binding

(* A pragma that marks what follows it. Agda assumes the mutual group of a
   TERMINATING definition terminates. Its clauses are checked and reduce as
   usual. *)
and check_pragma progress pragma following (on_binding @ local) =
  let e = progress.e in
  let token = pragma.token in
  let words = Pragmas.pragma_words (Pragmas.pragma_body e token) in
  let terminating =
    words = [ "TERMINATING" ] && Pragmas.terminating_allowed e
  in
  let defined (clause : Parse.clause) =
    Definitions.function_of e (Session.text e clause.lhs.first)
  in
  match following with
  | _ when words = [ "CATCHALL" ] ->
      let rest = check_clauses progress (pragma :: following) on_binding in
      check_all progress rest on_binding
  | ({ decl = Parse.Signature _; _ } as signature) :: rest when terminating ->
      check_declaration progress signature;
      List.iter (fun (id, _) -> assume_terminating e id) e.pending;
      step progress signature.token;
      check_all progress rest on_binding
  | { decl = Parse.Clause clause; _ } :: _
    when terminating && Option.is_some (defined clause) ->
      (* Between a signature and its first clause, the pragma marks the
         function that the clause defines. *)
      Option.iter (assume_terminating e) (defined clause);
      check_all progress following on_binding
  | ({
       decl =
         ( Parse.Unquote { kind = Parse.Unquote_decl; _ }
         | Parse.Block (Parse.Mutual, _) );
       _;
     } as group)
    :: rest
    when terminating ->
      e.session.terminating_scope <- true;
      Fun.protect
        ~finally:(fun () -> e.session.terminating_scope <- false)
        (fun () -> check_all progress [ group ] on_binding);
      check_all progress rest on_binding
  | { decl = Parse.Signature _; _ } :: _
    when Pragmas.non_terminating_signature e token words ->
      let rest = check_non_terminating_signatures progress token following in
      check_all progress rest on_binding
  | _ -> check_single progress pragma following on_binding

(* A where function with a missing type can be waiting for the enclosing
   expression to decide whether its patterns bind ordinary arguments or
   interval points. Supply that use before the last retry. *)
let settle_postponed_definitions progress =
  let e = progress.e in
  match (progress.enclosing_use, e.postponed_definitions) with
  | Some use, Some (_ :: _) ->
      use progress.ctx;
      let has_postponed () = Term.postponed e.core <> [] in
      let determines_operand () =
        e.constructor_obligations <> []
        || (e.instance_obligations <> [] && has_postponed ())
      in
      (* A delayed operand in the enclosing use can supply the entire
         telescope of a helper. Settle it before the last clause retry,
         just as for the instance determining a literal index. *)
      if Options.cubical e.options <> `None && determines_operand () then
        Metas.settle_pending ~defer:true e
      else if has_postponed () then Metas.retry_equations e
  | _ -> ()

let define_waiting (e : Session.state) definition =
  let outer = e.field_notations in
  e.field_notations <- definition.notations;
  e.pending <- definition.signature :: e.pending;
  Fun.protect
    ~finally:(fun () -> e.field_notations <- outer)
    (fun () ->
      Definitions.in_scope e definition.written_in (fun () ->
          Definitions.define_clauses e definition.definition_ctx
            definition.clauses ignore_binding))

(* Return the updated context and names hidden by declarations in order.
   [boundary] receives each remaining suffix before its first declaration.
   [resume] continues at such a boundary. *)
let check ?boundary ?resume ~(declare_one : declare_one) ~keyword
    ~postulate_mode ~before_retry:enclosing_use e ctx declarations
    (on_binding @ local) =
  let frame, declarations =
    match resume with
    | Some (frame, remaining) -> (frame, remaining)
    | None -> (open_frame e ctx declarations ~keyword, declarations)
  in
  let progress =
    {
      e;
      declare_one;
      postulate_mode;
      enclosing_use;
      frame;
      boundary;
      ctx = frame.frame_ctx;
      hidden = frame.frame_hidden;
      waiting = [];
    }
  in
  check_all progress declarations on_binding;
  settle_postponed_definitions progress;
  if progress.waiting <> [] then (
    supply_use progress;
    List.iter (define_waiting e) (List.rev progress.waiting));
  Definitions.retry_postponed_definitions ~final:true e;
  close_frame e frame ~keyword;
  (progress.ctx, progress.hidden)
