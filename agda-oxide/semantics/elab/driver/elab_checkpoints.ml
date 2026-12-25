(* Checkpoints between the root module's top-level declarations.

   An editor recheck after an edit can resume from the state after the
   declarations before the edit instead of checking the file again. A
   checkpoint is a private copy of everything the root's check holds at a
   boundary of its top level: the session with the kernel's entries, the
   module's elaboration state, the loop's frame, navigation, and what
   entering the module saved. A resumed check copies it again, so one
   checkpoint serves any number of checks.

   A resumed check must do what a check from the start does. It may resume
   only where the new file agrees with the checkpoint's file up to the
   boundary, byte for byte, token for token and declaration for
   declaration, and where everything the root's check computes from the
   whole file before its first declaration agrees: the fixities and
   POLARITY pragmas of the top level, the [syntax] declarations queued for
   later targets, and the checks of OPTIONS pragmas, erasure and warning
   settings. Syntactic warnings of the whole file are recomputed for the new
   file and replace those of the old one. The caller validates the imports
   and the budget. *)

(* What entering a module saved, restored when it is left. *)
type entered = {
  outer : Session.entity Scope.t Interface.view;
  view : Session.entity Scope.t Interface.view;
  first : int;
  before : int;
  pending : Term.postponed list;
  origin : int;
  level_universe : bool;
  omega_in_omega : bool;
  call_inference : Term.call_inference;
  rewriting : Term.rewriting;
  max_inversion_depth : int;
}

(* The whole-file checks before the root's first declaration: the options
   they ran with, the scope its top level started in, and the warnings
   before and after the syntactic pass over the whole file. *)
type prologue = {
  options : Options.t;
  start_scope : Session.entity Scope.t;
  before_pass : Warnings.report list;
  after_pass : Warnings.report list;
}

type t = {
  session : Session.session;
  state : Session.state;
  navigation : Resolutions.module_ option;
  ctx : Session.ctx;  (** The module's parameters. *)
  frame : Declarations.Frames.t;
  entered : entered;
  prologue : prologue;
  library : Session.library;
  imports_only : bool;
  source : Source.t;
  tokens : Lex.t;
  preamble : Parse.declaration list;
  header : (Parse.expr * Parse.binding list) option;
  prefix : Parse.declaration list;  (** The declarations before it. *)
  count : int;  (** How many: the boundary's index. *)
  token : int;  (** The first token of the next declaration. *)
  stop : int;  (** Its first byte. *)
  steps : int;  (** The root's steps before the boundary. *)
  largest : int;  (** The costliest checked import. *)
}

let declarations checkpoint = checkpoint.count
let stop checkpoint = checkpoint.stop
let steps checkpoint = checkpoint.steps
let source checkpoint = checkpoint.source

(* A check with this budget reaches the checkpoint: the root's steps before
   it and each import's own steps fit. *)
let fits checkpoint ~max_steps =
  checkpoint.steps <= max_steps && checkpoint.largest <= max_steps

let entries checkpoint =
  let core = checkpoint.session.Session.core in
  Term.global_count core + Term.meta_count core

(* A checkpoint keeps no callable of the check it was taken from: these
   stand in for the hooks, and a resumed check installs its own. *)
let refuse () = raise (Term.Internal "a checkpoint's hooks are never called")

let no_hooks : Session.hooks =
  {
    Session.local_block_term = (fun _ _ _ _ -> refuse ());
    local_block = (fun _ _ _ _ -> refuse ());
    named_where = (fun _ ~public:_ ~defer_export:_ ~outer:_ _ _ _ -> refuse ());
    extended_lambda = (fun _ _ _ _ -> refuse ());
    unquote = (fun _ _ _ _ _ -> refuse ());
    run_tactic = (fun ~result:_ _ _ _ _ _ _ -> refuse ());
    macro = (fun _ _ _ _ _ _ -> refuse ());
    with_abstraction = (fun _ _ _ _ -> refuse ());
    rewriting = (fun _ _ _ _ _ -> refuse ());
    load = (fun _ _ ~warning_token:_ _ -> refuse ());
    solve = None;
    interact = None;
    generalize = (fun _ _ -> refuse ());
    generalize_tree = (fun _ _ _ -> refuse ());
    capture_signature = (fun _ _ _ _ -> refuse ());
    resolve_constructor = (fun _ _ -> refuse ());
    force_lambda = (fun _ _ -> refuse ());
    resolve_instance = (fun _ ~final:_ _ -> refuse ());
    expand_projected = (fun _ _ _ _ -> refuse ());
    syntax = (fun _ _ -> refuse ());
  }

(* A copy of the session, the module's state, and navigation whose mutable
   parts are private. [tokens] replaces the file's tokens. *)
let fork_all (session : Session.session) (e : Session.state) entered navigation
    ~hooks ~tokens ~fuel =
  let view = Interface.fork session.Session.view in
  let copy =
    Elab_session.fork_session session ~fuel ~view
      ~bound_generalized:session.bound_generalized
      ~debug_trace:session.debug_trace
  in
  let navigation = Option.map (Resolutions.fork ~tokens) navigation in
  let state =
    {
      e with
      Session.session = copy;
      Session.hooks;
      Session.core = copy.Session.core;
      Session.tokens;
      Session.navigation;
      Session.fixed_constructors = Hashtbl.copy e.Session.fixed_constructors;
      Session.with_parents = Session.Ids.copy e.with_parents;
      Session.size_constraints = ref !(e.size_constraints);
      Session.size_domain_checks = ref !(e.size_domain_checks);
      Session.user_warning_sites =
        Option.map Session.Ids.copy e.user_warning_sites;
      Session.quoted_patterns = Option.map Session.Ids.copy e.quoted_patterns;
      (* A cache by physical identity of operator trees. *)
      Session.first_tokens = [||];
    }
  in
  let entered = { entered with view; outer = Interface.fork entered.outer } in
  (copy, state, navigation, entered)

(* A boundary where no declaration is under way: nothing the copy would
   share with the running check can still change, and every suspended
   computation it holds is already forced. *)
let quiet (e : Session.state) ctx (frame : Declarations.Frames.t) =
  let core = e.Session.core in
  let forced (ctx : Session.ctx) = List.for_all Lazy.is_val ctx.telescope in
  core.Term.depth = 0
  && Option.is_none core.solution_trail
  && core.preserved_meta_scopes = []
  && core.signature_mark = 0
  && Option.is_none core.operand_capture
  && core.demand_depth = 0
  && Option.is_none e.generalizing
  && Option.is_none e.point_split
  && (match e.clause_mode with Session.Complete -> true | _ -> false)
  && e.checked_clauses = []
  && (match e.postponed_definitions with Some [] -> true | _ -> false)
  && e.instance_obligations = []
  && e.constructor_obligations = []
  && e.obligations = [] && !(e.size_constraints) = []
  && !(e.size_domain_checks) = []
  && Option.is_none e.quoted_patterns
  && Session.Generated.is_empty e.generated
  && e.field_notations = [] && e.active_copatterns = [] && forced ctx
  && forced frame.ctx
  && Array.for_all
       (fun variable ->
         List.for_all Lazy.is_val variable.Session.variable_telescope)
       e.session.generalizables

let largest_import (session : Session.session) =
  Hashtbl.fold
    (fun _ state largest ->
      match state with
      | Session.Checked interface -> max largest interface.Interface.cost
      | Session.Checking -> largest)
    session.Session.modules 0

(* The declarations of [all] before its tail [remaining]. *)
let before (all : Parse.declaration list) remaining =
  let rec take taken count = function
    | rest when rest == remaining -> Some (List.rev taken, count)
    | [] -> None
    | declaration :: rest -> take (declaration :: taken) (count + 1) rest
  in
  take [] 0 all

let capture ~session ~(e : Session.state) ~ctx ~frame ~entered ~prologue
    ~library ~imports_only (file : Parse.t) remaining =
  match remaining with
  | [] -> None
  | (next : Parse.declaration) :: _ -> (
      let tokens = e.Session.tokens in
      let stop = (Lex.token tokens next.token).#start in
      let own =
        (* The warnings of the declarations so far are all theirs. *)
        let rec own = function
          | rest when rest == prologue.after_pass -> true
          | [] -> false
          | (report : Warnings.report) :: rest ->
              report.token < next.token && own rest
        in
        own e.warnings
      in
      match before (Parse.declarations file) remaining with
      | Some (prefix, count) when own && quiet e ctx frame -> (
          let core = e.core in
          try
            let session, state, navigation, entered =
              fork_all session e entered e.navigation ~hooks:no_hooks ~tokens
                ~fuel:core.Term.fuel
            in
            Some
              {
                session;
                state;
                navigation;
                ctx;
                frame;
                entered;
                prologue;
                library;
                imports_only;
                source = Lex.source tokens;
                tokens;
                preamble = Parse.preamble file;
                header = Parse.header file;
                prefix;
                count;
                token = next.token;
                stop;
                steps = core.max_steps - core.fuel;
                largest = largest_import session;
              }
          with Out_of_memory -> None)
      | Some _ | None -> None)

(* {1 Resuming} *)

(* A checkpoint that a new file admits, with what the new file changes in
   it: the declarations still to check, the syntactic warnings of the whole
   file, and the [syntax] declarations its top level queues. *)
type plan = {
  checkpoint : t;
  file : Parse.t;
  remaining : Parse.declaration list;
  after_pass : Warnings.report list;
  queued : Session.delayed_syntax list;
  steps : int;  (** The root's steps before the boundary in the new file. *)
  scans : Session.source_scan list;  (** Its searches of the new file. *)
}

(* The root's searches of its whole source before the boundary, repeated on
   the new file: each must find what it found, and the steps before the
   boundary change by what the searches now take. *)
let rescan scratch (scans : Session.source_scan list) =
  List.fold_right
    (fun (scan : Session.source_scan) found ->
      match found with
      | None -> None
      | Some (delta, scans) ->
          let core = Term.create ~max_steps:max_int () in
          let mentioned =
            Pragmas.possible_usage_warning
              { scratch with Session.core }
              scan.scanned
          in
          let charged = max_int - Term.remaining_steps core in
          if mentioned = scan.mentioned then
            Some (delta + charged - scan.charged, { scan with charged } :: scans)
          else None)
    scans
    (Some (0, []))

let same_tokens left right count =
  let rec same index =
    index >= count
    ||
    let a = Lex.token left index and b = Lex.token right index in
    a.#start = b.#start && a.#length = b.#length && a.#kind = b.#kind
    && same (index + 1)
  in
  same 0

let rec drop count = function
  | rest when count = 0 -> Some rest
  | [] -> None
  | _ :: rest -> drop (count - 1) rest

let rec same_prefix prefix declarations =
  match (prefix, declarations) with
  | [], _ -> true
  | (old : Parse.declaration) :: prefix, declaration :: declarations ->
      old = declaration && same_prefix prefix declarations
  | _ :: _, [] -> false

(* Every queued [syntax] declaration before the boundary is queued alike,
   and those after it wait for the same targets, which no declaration
   before the boundary declared. *)
let same_queue checkpoint queued =
  let early (delayed : Session.delayed_syntax) =
    delayed.declaration.token < checkpoint.token
  in
  let old_early, old_late = List.partition early checkpoint.frame.queued in
  let new_early, new_late = List.partition early queued in
  let target (delayed : Session.delayed_syntax) = delayed.target in
  old_early = new_early
  && List.map target old_late = List.map target new_late
  && List.for_all
       (fun delayed -> List.memq delayed checkpoint.state.delayed_syntax)
       old_late

(* The declarations of the new file from the boundary on, when the file is
   the checkpoint's up to there: same bytes, tokens and declarations, checked
   in the same way. *)
let remaining_declarations checkpoint ~path ~library ~navigating ~imports_only
    (file : Parse.t) =
  let tokens = Parse.tokens file in
  let source = Lex.source tokens in
  let declarations = Parse.declarations file in
  let same_check () =
    String.equal checkpoint.state.path path
    (* An embedded module may declare what only its exact text may. *)
    && Option.is_none (Library.find checkpoint.state.qualifier)
    && checkpoint.library = library
    && Option.is_some checkpoint.navigation = navigating
    && checkpoint.imports_only = imports_only
    && checkpoint.state.has_imports_or_pragmas = file.has_imports_or_pragmas
  in
  let same_text () =
    Source.length source >= checkpoint.stop
    && Source.equal_slice checkpoint.source ~start:0 source ~other_start:0
         ~length:checkpoint.stop
    && Lex.count tokens > checkpoint.token
    && same_tokens checkpoint.tokens tokens checkpoint.token
  in
  let erasure_allowed () =
    let options = checkpoint.prologue.options in
    (Option.is_none file.first_erasure || Options.erasure options)
    && (Option.is_none file.first_cohesion || Options.cohesion options)
  in
  (* Without a header, the leading OPTIONS pragmas are the first
     declarations: the boundary must come after them. *)
  let past_options () =
    Option.is_some checkpoint.header
    || List.exists
         (fun (declaration : Parse.declaration) ->
           match declaration.decl with Parse.Pragma -> false | _ -> true)
         checkpoint.prefix
  in
  let same_declarations () =
    checkpoint.preamble = Parse.preamble file
    && checkpoint.header = Parse.header file
    && same_prefix checkpoint.prefix declarations
  in
  if
    same_check () && same_text () && erasure_allowed () && past_options ()
    && same_declarations ()
  then
    match drop checkpoint.count declarations with
    | Some ({ token; _ } :: _) as remaining when token = checkpoint.token ->
        remaining
    | Some _ | None -> None
  else None

(* What the passes over a whole file find in the new one, if they find the
   same before the boundary. *)
let replan checkpoint (file : Parse.t) remaining =
  let { options; before_pass; start_scope; after_pass = passed } =
    checkpoint.prologue
  in
  let tokens = Parse.tokens file in
  let declarations = Parse.declarations file in
  let scratch =
    {
      checkpoint.state with
      Session.tokens;
      warnings = before_pass;
      options;
      scope = start_scope;
    }
  in
  if
    Option.is_some
      (Warning_triggers.refusal ~declarations
         ~relevance_attributes:file.relevance_attributes options tokens)
  then None
  else (
    Declaration_warnings.check scratch file;
    let after_pass = scratch.warnings in
    let fixities =
      Session.declared_fixities scratch checkpoint.frame.outer_fixities
        declarations
    in
    let polarities = Declaration_warnings.polarities scratch declarations in
    let queued = Declarations.Frames.later_syntax scratch declarations in
    let early (report : Warnings.report) = report.token < checkpoint.token in
    if
      Session.Names.equal ( = ) fixities checkpoint.state.fixities
      && Session.Names.equal ( = ) polarities checkpoint.state.polarity_pragmas
      && List.filter early after_pass = List.filter early passed
      && same_queue checkpoint queued
    then
      Option.map
        (fun (delta, scans) ->
          let steps = checkpoint.steps + delta in
          { checkpoint; file; remaining; after_pass; queued; steps; scans })
        (rescan scratch checkpoint.state.source_scans)
    else None)

(* The plan to continue from [checkpoint] in a new file, if it admits it. *)
let admit checkpoint ~path ~library ~navigating ~imports_only file =
  match
    remaining_declarations checkpoint ~path ~library ~navigating ~imports_only
      file
  with
  | None -> None
  | Some remaining -> (
      match replan checkpoint file remaining with
      | plan -> plan
      | exception _ -> None)

(* The state to continue from with a budget of [max_steps], or [None] when
   a check from the start would run out before the boundary. [hooks] makes
   the continuing check's hooks for its navigation. *)
let restore plan ~max_steps ~hooks =
  let checkpoint = plan.checkpoint in
  if plan.steps > max_steps || not (fits checkpoint ~max_steps) then None
  else
    match
      fork_all checkpoint.session checkpoint.state checkpoint.entered
        checkpoint.navigation ~hooks:no_hooks ~tokens:(Parse.tokens plan.file)
        ~fuel:(max_steps - plan.steps)
    with
    | exception Out_of_memory -> None
    | session, e, navigation, entered ->
        session.core.max_steps <- max_steps;
        let e =
          {
            e with
            Session.hooks = hooks (Option.map Resolutions.recorder navigation);
          }
        in
        let rec own = function
          | rest when rest == checkpoint.prologue.after_pass -> []
          | [] -> []
          | report :: rest -> report :: own rest
        in
        e.warnings <- own checkpoint.state.warnings @ plan.after_pass;
        e.source_scans <- plan.scans;
        let late (delayed : Session.delayed_syntax) =
          delayed.declaration.token >= checkpoint.token
        in
        e.delayed_syntax <-
          List.filter (fun delayed -> not (late delayed)) e.delayed_syntax
          @ List.filter late plan.queued;
        let frame = { checkpoint.frame with queued = plan.queued } in
        Some (session, e, entered, checkpoint.ctx, frame, plan.remaining)
