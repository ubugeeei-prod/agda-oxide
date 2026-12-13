open Core
open Context
open Session
open Operators
open Metas
open Patterns
open Telescopes
open Definitions
open Datatypes
open Records
open Pragmas
open Imports

(* An application copies the module, which is then a module of its own: two
   applications at different places are different modules, as Agda names
   each copy afresh. *)
let apply_module ?namespace ?(new_section = false) e ctx token contents filtered
    arguments =
  let applied =
    Applied_modules.apply ~apply_arguments:Expression.apply_arguments ?namespace
      ~new_section e ctx token contents filtered arguments
  in
  if arguments = [] then applied
  else Scope.reidentify applied (Printf.sprintf "%s:%d" (qualified e "_") token)

let ignore_anonymous _ _ = ()

(* A [syntax] declaration can precede its target in the same block, like a
   fixity declaration. It waits until the target is declared. *)
let syntax e (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Syntax { name; arguments; notation } ->
      let target = text e name in
      if Option.is_none (Scope.find e.scope target) then
        e.delayed_syntax <- { target; declaration } :: e.delayed_syntax
      else Notations.declare e declaration.token name arguments notation
  | _ -> raise (Internal "not a syntax declaration")

(* Consecutive clauses that differ only in their trailing face constraints,
   such as [f i (i = i0) = a] and [f i (i = i1) = b], define one system:
   [f i = λ { (i = i0) → a ; (i = i1) → b }]. Their common patterns must be
   written alike, and they must have no auxiliary declarations. *)
let face_systems e (clauses : (int * Parse.clause) list) =
  let split (clause : Parse.clause) =
    match clause.lhs.form with
    | Parse.Raw_app atoms
      when clause.with_patterns = [] && clause.rewrites = []
           && clause.using_ = [] && clause.withs = [] && clause.where_ = None
           && clause.rhs <> None -> (
        let face (atom : Parse.expr) =
          match atom.form with
          | Parse.Paren { form = Parse.Equal _; _ } -> true
          | _ -> false
        in
        let rec prefix = function
          | atom :: rest when not (face atom) ->
              let common, faces = prefix rest in
              (atom :: common, faces)
          | faces -> ([], faces)
        in
        match prefix atoms with
        | (_ :: _ as common), (_ :: _ as faces) when List.for_all face faces ->
            Some (common, faces)
        | _ -> None)
    | _ -> None
  in
  let spelling (atoms : Parse.expr list) =
    List.concat_map
      (fun (atom : Parse.expr) ->
        List.init
          (atom.last - atom.first + 1)
          (fun offset -> text e (atom.first + offset)))
      atoms
  in
  let rec group = function
    | [] -> []
    | ((token, (clause : Parse.clause)) as entry) :: rest -> (
        match split clause with
        | None -> entry :: group rest
        | Some (common, faces) ->
            let written = spelling common in
            let rec gather alternatives = function
              | (_, (next : Parse.clause)) :: more as remaining -> (
                  match split next with
                  | Some (other, next_faces)
                    when List.equal String.equal (spelling other) written ->
                      gather ((next_faces, next) :: alternatives) more
                  | _ -> (List.rev alternatives, remaining))
              | [] -> (List.rev alternatives, [])
            in
            let alternatives, remaining = gather [ (faces, clause) ] rest in
            let first = List.hd common
            and last = List.nth common (List.length common - 1) in
            let body =
              List.map
                (fun (faces, (clause : Parse.clause)) ->
                  { Parse.patterns = faces; body = clause.rhs })
                alternatives
            in
            let system : Parse.expr =
              {
                first = (List.hd faces).first;
                last = clause.lhs.last;
                form = Parse.Ext_lambda (None, body);
              }
            in
            let merged =
              {
                clause with
                lhs =
                  {
                    first = first.first;
                    last = last.last;
                    form = Parse.Raw_app common;
                  };
                rhs = Some system;
              }
            in
            (token, merged) :: group remaining)
  in
  group clauses

(* An interleaved block puts all clauses at the first clause's position,
   and all constructors at the first data body's position. Signatures
   stay in place, so a later signature does not enter an earlier scope. *)
let interleave e (inner : Parse.declaration list) =
  let order = ref [] in
  let emit group = order := group :: !order in
  let single entry = emit (ref [ entry ]) in
  let functions = ref (Scope.no_names ()) in
  let datatypes = ref (Scope.no_names ()) in
  let data_body (entry : Parse.declaration) name members =
    let spelling = text e name in
    match Names.find_opt spelling !datatypes with
    | None -> fail e name ("missing type signature for " ^ spelling)
    | Some (_, _, constructors) ->
        if !constructors = None then single entry;
        constructors :=
          Some
            (List.rev_append members (Option.value !constructors ~default:[]))
  in
  let rec target (expr : Parse.expr) =
    Core.tick e.core;
    match expr.form with
    | Parse.Arrow (_, body)
    | Parse.Pi (_, body)
    | Parse.Paren body
    | Parse.Erased_arrow (_, _, body) ->
        target body
    | Parse.Ident -> expr.first
    | Parse.Raw_app ({ form = Parse.Ident; first; _ } :: _) -> first
    | _ -> unsupported e expr.first "an anonymous constructor target"
  in
  let anonymous (member : Parse.declaration) =
    match member.decl with
    | Parse.Signature { type_; _ } -> (
        let result = target type_ in
        match Names.find_opt (text e result) !datatypes with
        | None -> fail e result "no matching data signature for constructor"
        | Some (name, _, _) ->
            let decl =
              Parse.Data
                {
                  erasure = None;
                  name;
                  params = [];
                  signature = None;
                  constructors = Some [];
                }
            in
            data_body { member with decl } name [ member ])
    | _ -> unsupported e member.token "an anonymous constructor declaration"
  in
  List.iter
    (fun (entry : Parse.declaration) ->
      Core.tick e.core;
      match entry.decl with
      | Parse.Signature { names; _ } ->
          List.iter
            (fun name ->
              let spelling = text e name in
              if Names.mem spelling !functions then
                fail e name ("duplicate signature for " ^ spelling);
              functions := Names.add spelling (ref []) !functions)
            names;
          single entry
      | Parse.Clause clause -> (
          let head =
            match clause.lhs.form with
            | Parse.Ident -> clause.lhs.first
            | Parse.Raw_app ({ form = Parse.Ident; first; _ } :: _) -> first
            | _ -> unsupported e entry.token "an interleaved clause head"
          in
          match Names.find_opt (text e head) !functions with
          | Some group ->
              if !group = [] then emit group;
              group := entry :: !group
          | None when clause.lhs.form = Parse.Ident -> single entry
          | None -> fail e head ("missing type signature for " ^ text e head))
      | Parse.Data { name; constructors = Some members; _ }
        when Lex.kind e.tokens name = Lex.Underscore ->
          List.iter anonymous members
      | Parse.Data { name; params; signature; constructors; _ } -> (
          if Option.is_some signature then (
            let spelling = text e name in
            if Names.mem spelling !datatypes then
              fail e name ("duplicate signature for " ^ spelling);
            datatypes := Names.add spelling (name, params, ref None) !datatypes);
          match constructors with
          | None -> single entry
          | Some members -> data_body entry name members)
      | Parse.Record _ -> single entry
      | _ ->
          unsupported e entry.token
            "a declaration in an interleaved mutual block")
    inner;
  let complete (entry : Parse.declaration) =
    match entry.decl with
    | Parse.Data ({ name; constructors = Some _; _ } as data) ->
        let _, params, members = Names.find (text e name) !datatypes in
        (* Agda reuses the data signature's binders even when a later
           constructor block spells its parameters differently. *)
        let params =
          if Option.is_some data.signature then params
          else
            List.map
              (fun (param : Parse.binding) ->
                {
                  param with
                  type_ = None;
                  erasure = None;
                  irrelevant = false;
                  tactic = None;
                })
              params
        in
        let constructors = Option.map List.rev !members in
        { entry with decl = Parse.Data { data with params; constructors } }
    | _ -> entry
  in
  List.fold_left
    (fun rest group -> List.rev_append (List.map complete !group) rest)
    [] !order

(* A notation competes with the other operators as soon as its target is
   declared. Queue later syntax for direct signatures in this block, using
   the same hook as syntax written before a target. Do not move a signature
   or cross the boundary of a nested declaration block. *)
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
                   (fun acc token -> Spellings.add (text e token) acc)
                   names tokens)
                queued rest
          | Parse.Syntax { name; _ } ->
              let target = text e name in
              if
                Spellings.mem target names
                && Option.is_none (Scope.find e.scope target)
              then collect names ({ target; declaration } :: queued) rest
              else collect names queued rest
          | _ -> collect names queued rest)
    in
    collect (Spellings.of_list []) [] declarations

(* Elaborate declarations in order. Return the context in which the names
   they define hide variables of the same name, and those names. *)
let rec declarations_hiding ?(keyword = false) ?(postulate_mode = `Ordinary)
    ?before_retry e ctx (list : Parse.declaration list) (on_anonymous @ local) =
  (* Cubical systems and projected definitions need the enclosing
     expression even before their first check. *)
  let before_final_clauses =
    match before_retry with
    | Some _ when Options.cubical e.options <> `None -> before_retry
    | _ -> None
  in
  let fixities = e.fixities in
  e.fixities <- declared_fixities e fixities list;
  (* A keyword block shares the POLARITY pragmas of the block around it,
     which looked into it. *)
  let polarity_pragmas = e.polarity_pragmas in
  if not keyword then
    e.polarity_pragmas <- Declaration_warnings.polarities e list;
  let delayed = e.delayed_syntax in
  let queued = later_syntax e list in
  e.delayed_syntax <- queued;
  let ctx = ref ctx in
  let hidden = ref [] in
  (* A projected path is checked as a group, before its interval
     binders become ordinary field arguments. A later use may supply
     the domain of a record pattern in a local path. *)
  let waiting_paths = ref [] in
  let local_path (ctx : ctx) id =
    let target = ref (Core.global e.core id).type_value in
    for slot = 0 to ctx.level - 1 do
      target := instantiate_pi e !target (slot_value ctx slot)
    done;
    match Core.force e.core !target with
    | VPi ({ visibility = Explicit; _ }, domain, body) ->
        pending_path_domain e ctx domain body
    | _ -> false
  in
  let outer_postponed = e.postponed_definitions in
  e.postponed_definitions <- Some [];
  let step token =
    retry_postponed_definitions ~final:false e;
    (* Outside let, a definition cannot take the name of a variable that is
       bound around it: a pattern variable or a module parameter. *)
    if not e.shadowing then
      List.iter
        (fun name ->
          if lookup !ctx name >= 0 then
            fail e token
              ("duplicate definition of " ^ name
             ^ ": it is a variable bound here"))
        e.defined;
    ctx := hide e.defined !ctx;
    hidden := e.defined @ !hidden;
    e.defined <- [];
    conceal e
  in
  (* A literal record pattern binds its fields immediately in a let. It
     cannot be grouped with the clauses of a surrounding definition. *)
  let record_binding (clause : Parse.clause) =
    e.shadowing
    && match clause.lhs.form with Record_expr _ -> true | _ -> false
  in
  let rec loop (list : Parse.declaration list) (on_anonymous @ local) =
    let prefix =
      match list with
      | { decl = Parse.Pragma; token } :: _ ->
          pragma_words (pragma_body e token)
      | _ -> []
    in
    match list with
    | [] -> ()
    | { decl = Parse.Clause clause; token } :: rest when record_binding clause
      ->
        if
          clause.withs <> [] || clause.rewrites <> [] || clause.using_ <> []
          || clause.with_patterns <> [] || clause.where_ <> None
          || clause.rhs = None || clause.catchall <> None
        then fail e token "not a valid let binding";
        pattern_binding e !ctx token clause;
        step token;
        loop rest on_anonymous
    | first :: _
      when match first.decl with
           | Parse.Clause _ -> true
           | Parse.Pragma -> prefix = [ "CATCHALL" ]
           | _ -> false ->
        let rec run clauses pending = function
          | ({ decl = Parse.Pragma; token } : Parse.declaration) :: rest
            when is_catchall e token -> (
              match pending with
              | None -> run clauses (Some token) rest
              | Some _ ->
                  invalid_catchall e token;
                  run clauses pending rest)
          | ({ decl = Parse.Clause clause; token } : Parse.declaration) :: rest
            when not (record_binding clause) ->
              (* Agda retains no pragma range on the first clause. *)
              let clause =
                match pending with
                | Some _ when clauses <> [] ->
                    { clause with catchall = pending }
                | _ -> clause
              in
              run ((token, clause) :: clauses) None rest
          | rest ->
              Option.iter (invalid_catchall e) pending;
              (List.rev clauses, rest)
        in
        let clauses, rest = run [] None list in
        let clauses =
          List.map
            (fun (token, clause) -> (token, clause, lhs e !ctx clause))
            (face_systems e clauses)
        in
        (match (before_final_clauses, rest, e.pending) with
        | Some use, [], [ (id, _) ]
          when clauses <> []
               && signature_open_count e id > 0
               && List.for_all
                    (fun ((_, (source : Parse.clause), lhs) as clause) ->
                      (Copatterns.projected clause
                      ||
                      match source.rhs with
                      | Some { form = Parse.Ext_lambda (_, clauses); _ } ->
                          List.for_all Expression.face_clause clauses
                      | _ -> false)
                      &&
                      match lhs_root lhs with
                      | Some (name, _) -> function_of e name = Some id
                      | None -> false)
                    clauses ->
            use !ctx
        | _ -> ());
        (match (before_final_clauses, rest, e.pending) with
        | Some _, _ :: _, [ ((id, _) as entry) ]
          when e.defer_local_types && (not e.shadowing)
               && (not e.irrelevant_body) && e.compile_time = 0 && clauses <> []
               && List.for_all
                    (fun ((_, (source : Parse.clause), lhs) as clause) ->
                      Copatterns.projected clause
                      && source.where_ = None
                      &&
                      match lhs_root lhs with
                      | Some (name, _) ->
                          name <> "_" && function_of e name = Some id
                      | None -> false)
                    clauses
               && local_path !ctx id ->
            waiting_paths :=
              (entry, !ctx, current_scope e, e.field_notations, clauses)
              :: !waiting_paths;
            e.pending <- []
        | _ -> define_clauses e !ctx clauses on_anonymous);
        (match clauses with (token, _, _) :: _ -> step token | [] -> ());
        loop rest on_anonymous
    | { decl = Parse.Pragma; token }
      :: ({ decl = Parse.Signature { names = [ name ]; _ }; _ } as signature)
      :: ({ decl = Parse.Clause clause; _ } :: _ as rest)
      when prefix = [ "NON_TERMINATING" ]
           && non_terminating_signature e
           && String.equal (text e name) (text e clause.lhs.first) ->
        (* Seal before checking the clauses. Installation will retain the
           checked tree for code generation without exposing it to conversion. *)
        declare_one ~postulate_mode e !ctx signature;
        (match e.pending with
        | [ (id, declared) ] when declared = name ->
            withhold e id
              { owner = Non_terminating; withheld = None; eta = false }
        | _ -> unsupported e token "NON_TERMINATING in a mutual group");
        step signature.token;
        loop rest on_anonymous
    | ({ decl = Parse.Syntax _; _ } as declaration) :: rest
      when List.exists
             (fun delayed -> delayed.declaration == declaration)
             queued ->
        loop rest on_anonymous
    | declaration :: rest ->
        let before_final_clauses =
          if rest = [] then before_final_clauses else None
        in
        declare_one ~postulate_mode ?before_final_clauses e !ctx declaration;
        step declaration.token;
        loop rest on_anonymous
  in
  loop list on_anonymous;
  (* A where function with a missing type can be waiting for the
     enclosing expression to decide whether its patterns bind ordinary
     arguments or interval points. Supply that use before the last retry. *)
  (match (before_retry, e.postponed_definitions) with
  | Some use, Some (_ :: _) ->
      use !ctx;
      (* A neutral argument may have pruned a result metavariable.
         Retry the equation on its reduced spine before the final split
         asks for the inferred motive's sort. *)
      if Options.two_level e.options then retry_equations e
  | _ -> ());
  (match !waiting_paths with
  | [] -> ()
  | waiting ->
      Option.iter (fun use -> use !ctx) before_retry;
      List.iter
        (fun (entry, inner, written, notations, clauses) ->
          let outer = e.field_notations in
          e.field_notations <- notations;
          e.pending <- entry :: e.pending;
          Fun.protect
            ~finally:(fun () -> e.field_notations <- outer)
            (fun () ->
              in_scope e written (fun () ->
                  define_clauses e inner clauses ignore_anonymous)))
        (List.rev waiting));
  retry_postponed_definitions ~final:true e;
  e.postponed_definitions <- outer_postponed;
  e.fixities <- fixities;
  e.polarity_pragmas <- polarity_pragmas;
  (* A keyword block shares the names of the block around it. *)
  (match e.delayed_syntax with
  | { declaration; _ } :: _ when not keyword -> (
      match declaration.decl with
      | Parse.Syntax { name; _ } -> fail e name ("not in scope: " ^ text e name)
      | _ -> raise (Internal "delayed syntax declaration"))
  | waiting -> e.delayed_syntax <- waiting @ delayed);
  (!ctx, !hidden)

and declarations e ctx list =
  fst (declarations_hiding e ctx list ignore_anonymous)

and declare_one ?(postulate_mode = `Ordinary) ?before_final_clauses e ctx
    (declaration : Parse.declaration) =
  let token = declaration.token in
  match declaration.decl with
  | Parse.Clause _ -> raise (Internal "clauses are grouped by the caller")
  | Parse.Fixity _ -> ()
  | Parse.Pragma -> pragma e ctx token
  | Parse.Unquote { kind; names; value } ->
      Metaprograms.declarations ?before_final_clauses e ctx token kind names
        value
  | Parse.Unfolding _ ->
      fail e token
        "Unfolding declarations can only appear as the first declaration \
         immediately after `opaque`."
  | Parse.Signature { names; type_; irrelevant; visibility; erasure; tactic } ->
      refuse_tactic e tactic;
      if visibility <> Parse.Explicit then
        fail e token "only record fields can be declared hidden";
      (* A where helper has a deeper nesting than the enclosing instance.
         A local instance block registers its own signatures at block exit. *)
      let global_instance =
        match e.instance_block with
        | Some nesting -> nesting = e.nesting
        | None -> false
      in
      let declared id =
        register_macro e token id;
        if global_instance then (
          e.instance_declared <- id :: e.instance_declared;
          Instances.register ~prefix:ctx.level e token id)
      in
      List.iter
        (fun name ->
          declare_signature ~irrelevant ~erased:(Option.is_some erasure)
            ~declared e ctx ~postulate:false name type_)
        names
  | Parse.Block (kind, inner) -> (
      match kind with
      | Parse.Postulate ->
          forbid_postulates e token;
          postulates e ctx postulate_mode inner
      | Parse.Primitive ->
          if ctx.level <> 0 then
            unsupported e token
              "primitive declarations in a parameterized context";
          List.iter
            (fun (inner : Parse.declaration) ->
              match inner.decl with
              | Parse.Signature
                  {
                    names;
                    type_;
                    irrelevant = false;
                    visibility = Parse.Explicit;
                    erasure = None;
                    tactic = None;
                  } ->
                  List.iter
                    (fun token ->
                      let name = text e token in
                      fresh e token name Definition;
                      let mark = Core.meta_count e.core in
                      let term =
                        (* Only the embedded Agda.Primitive.Cubical declares
                           the Kan operations, and it leaves the sort of an
                           unused interval binder to upstream's type. *)
                        match kan_type e token name with
                        | Some expected -> expected
                        | None ->
                            let term, _, _ =
                              Generalization.signature e ctx type_
                            in
                            term
                      in
                      finish_declaration e mark;
                      let definition =
                        primitive e token name (eval e ctx term)
                      in
                      let id = add_function e ctx name term in
                      (Core.global e.core id).definition <- definition;
                      (match definition with
                      | Primitive (Word_operation Word_to_nat) ->
                          happened e (Interface.Bound ("WORD64TONAT", id))
                      | Primitive (Float_operation (Float_to_word _)) ->
                          happened e (Interface.Bound ("primFloatToWord64", id))
                      | Primitive (Text_operation Char_to_nat) ->
                          happened e (Interface.Bound ("CHARTONAT", id))
                      | Primitive (Text_operation (String_to_list _)) ->
                          happened e (Interface.Bound ("STRINGTOLIST", id))
                      | Primitive (Text_operation (String_from_list _)) ->
                          happened e (Interface.Bound ("STRINGFROMLIST", id))
                      (* Negation names the connections it produces. *)
                      | Primitive Interval_min ->
                          happened e (Interface.Bound ("primIMin", id))
                      | Primitive Interval_max ->
                          happened e (Interface.Bound ("primIMax", id))
                      | Primitive (Interval_negation _) ->
                          happened e (Interface.Bound ("primINeg", id))
                      | Primitive (Partial_union _) ->
                          e.core.faces <- { e.core.faces with union = id };
                          happened e (Interface.Bound ("primPOr", id))
                      | Primitive (Kan (Transport, _)) ->
                          e.core.faces <- { e.core.faces with transport = id };
                          happened e (Interface.Bound ("primTransp", id))
                      | Primitive (Kan (Homogeneous_composition, names)) ->
                          e.core.faces <- { e.core.faces with hcomp = id };
                          happened e (Interface.Bound ("primHComp", id));
                          complete_composition e names ~composition:id
                      | Primitive (Kan ((Glue_universe _ | Glue _), _)) ->
                          happened e (Interface.Bound (name, id))
                      | Primitive Unevaluated when name = "primComp" ->
                          happened e (Interface.Bound (name, id))
                      (* A property module finds the conversion it states
                         the injectivity of by its name. *)
                      | Primitive Unevaluated
                        when List.mem name
                               [ "primMetaToNat"; "primQNameToWord64s" ] ->
                          happened e (Interface.Bound (name, id))
                      | _ -> ());
                      declare e name (global_entity id 0 0))
                    names
              | _ ->
                  fail e inner.token
                    "only explicit relevant type signatures can declare \
                     primitives")
            inner
      | Parse.Variable ->
          List.iter
            (fun (inner : Parse.declaration) ->
              match inner.decl with
              | Parse.Signature
                  { names; type_; visibility; irrelevant; erasure; tactic } ->
                  refuse_tactic e tactic;
                  (* A variable can go unused. Check the shared type now,
                     before any of the names enter scope. Each later use
                     still needs fresh parameters for its dependencies. *)
                  let mark = Core.meta_count e.core in
                  ignore (Generalization.signature ~variable:"_" e ctx type_);
                  finish_declaration e mark;
                  let erased = Option.is_some erasure in
                  let visibility =
                    match visibility with
                    | Parse.Instance -> Instance
                    | Explicit | Implicit -> Implicit
                  in
                  List.iter
                    (fun name ->
                      declare_variable e ctx ~visibility ~irrelevant ~erased
                        name type_)
                    names
              | _ ->
                  fail e inner.token
                    "only type signatures can declare generalizable variables")
            inner
      | Parse.Private ->
          let private_ = e.private_ in
          e.private_ <- true;
          ignore (declarations_in_block e ctx inner);
          e.private_ <- private_
      | Parse.Mutual -> mutual e ctx inner
      | Parse.Interleaved -> (
          if e.pending <> [] then
            fail e token
              "an interleaved mutual block cannot complete an earlier signature";
          ignore (declarations_in_block e ctx (interleave e inner));
          match e.pending with
          | [] -> ()
          | (_, missing) :: _ ->
              fail e missing ("missing definition of " ^ text e missing))
      | Parse.Macro -> macros e ctx inner
      | Parse.Overlap -> unsupported e token "overlapping instance fields"
      | Parse.Abstract ->
          sealed_block e Sealing_abstract (fun () ->
              ignore (declarations_in_block e ctx inner))
      | Parse.Opaque ->
          let rec clauses names (inner : Parse.declaration list) =
            match inner with
            | { decl = Parse.Unfolding more; _ } :: rest ->
                clauses (names @ more) rest
            | rest -> (names, rest)
          in
          let names, inner = clauses [] inner in
          let block = opaque_block e ctx names in
          sealed_block e (Sealing_opaque block) (fun () ->
              ignore (declarations_in_block e ctx inner))
      | Parse.Instance_block -> instances e ctx token inner
      | Parse.Field ->
          fail e token "a field block belongs in a record declaration")
  | (Parse.Data _ | Parse.Record _)
    when e.sealing = Sealing_abstract && not e.unfolding.abstract ->
      (* Like upstream, an abstract datatype is checked where abstract
         definitions unfold, its signature included. *)
      with_unfolding e { concrete with abstract = true } (fun () ->
          declare_one e ctx declaration)
  | Parse.Data { erasure; name; signature; _ }
  | Parse.Record { erasure; name; signature; _ }
    when e.compile_time = 0
         && (Option.is_some erasure
            || signature = None
               && Option.fold ~none:false ~some:(Ids.mem e.session.erased)
                    (existing_datatype e name)) ->
      (* A separate body inherits its header's quantity. *)
      erased_position e true (fun () -> declare_one e ctx declaration)
  | Parse.Data { name; params; signature; constructors; _ } ->
      data e ctx token name params signature constructors
  | Parse.Record { name; params; signature; body; _ } ->
      record
        ~body:(fun over ~prepare qualifier list ->
          enclosed e ~outer:ctx.level ~qualifier ~prepare over list
            (fun _ contents -> contents))
        ~between:(fun fielded list ->
          let private_ = e.private_ and pending = e.pending in
          let hold = e.positivity_hold in
          if pending <> [] then e.positivity_hold <- hold + 1;
          e.private_ <- true;
          e.pending <- [];
          ignore (declarations e fielded list);
          (match e.pending with
          | (_, missing) :: _ ->
              fail e missing ("missing definition of " ^ text e missing)
          | [] -> ());
          e.positivity_hold <- hold;
          e.pending <- pending;
          e.private_ <- private_)
        e ctx token name params signature body
  | Parse.Record_constructor _ | Parse.Record_directive _ ->
      fail e token "this directive belongs in a record declaration"
  | Parse.Module { erasure = Some _; _ }
  | Parse.Module_alias { erasure = Some _; _ }
    when e.compile_time = 0 ->
      erased_position e true (fun () -> declare_one e ctx declaration)
  | Parse.Module { name; params; body; _ } ->
      module_ e ctx token name params body
  | Parse.Module_alias { opened; name; params; target; directive; _ } -> (
      (* A plain alias is filtered by its directive. An opened alias names
         the full application and uses the directive on the opening. *)
      let target, arguments =
        match target.form with
        | Parse.Ident -> (target, [])
        | Parse.Raw_app (({ form = Parse.Ident; _ } as head) :: arguments) ->
            (head, arguments)
        | _ -> fail e target.first "expected a module and its arguments"
      in
      match opened_module e target with
      | Some contents ->
          let namespace = text e name in
          let selected =
            if opened then contents
            else apply_directive e token contents directive
          in
          (* An alias copies its target as an application does, even with
             no arguments. *)
          let selected =
            if arguments = [] then
              Applied_modules.alias e token ~namespace selected
            else selected
          in
          let applied =
            match params with
            | [] ->
                apply_module ~namespace e ctx token contents selected arguments
            | _ ->
                (* The arguments of [M] may refer to this alias's own
                   parameters, which its members take first. *)
                let mark = Core.meta_count e.core in
                let scope = e.scope and exports = e.exports in
                let declared = e.declared in
                let inner =
                  bind_parameters ~generalize:true ~patterns:true e ctx params
                in
                let applied =
                  apply_module ~namespace ~new_section:true e inner token
                    contents selected arguments
                in
                (* An argument to the target can determine the type of one
                   of the alias's own parameters. *)
                finish_declaration e mark;
                e.scope <- scope;
                e.exports <- exports;
                e.declared <- declared;
                retag ctx.level applied
          in
          let applied = Scope.name_module applied namespace in
          let path = [ namespace ] in
          let applied = Scope.reidentify applied (qualified e namespace) in
          e.scope <- Scope.add_module e.scope path applied;
          if not e.private_ then
            e.exports <- Scope.add_module e.exports path applied;
          if opened then
            let public = Option.is_some directive.public_keyword in
            let selected = apply_directive e token applied directive in
            let selected =
              if params = [] && arguments = [] && public && ctx.level > 0 then
                foreign ~from:applied selected
              else selected
            in
            merge_scope e token ~public selected
      | None ->
          fail e target.first
            ("no module " ^ Parse.name_text e.tokens target ^ " in scope"))
  | Parse.Pattern_synonym { name; parameters; body } ->
      let spelling = text e name in
      fresh e name spelling Pattern_synonym;
      let synonym_warning_id = e.session.next_synonym_warning_id in
      e.session.next_synonym_warning_id <- synonym_warning_id - 1;
      let synonym =
        {
          synonym_warning_id;
          synonym_name = spelling;
          parameters =
            List.map
              (fun (parameter, visibility) ->
                (text e parameter, visibility_of visibility))
              parameters;
          stands_for = pattern_of e ctx body;
        }
      in
      Synonyms.validate e token synonym;
      declare e spelling (Synonym [ synonym ])
  | Parse.Syntax _ -> syntax e declaration
  | Parse.Import { import_start; opened; name; arguments; alias; directive }
    -> (
      let public = Option.is_some directive.public_keyword in
      let module_name = Parse.name_text e.tokens name in
      let loaded =
        e.hooks.load e token ~warning_token:import_start module_name
      in
      if arguments = [] then (
        let path =
          match alias with
          | Some alias -> [ text e alias ]
          | None -> components e name
        in
        let selected = apply_directive e token loaded directive in
        bind_file e module_name path ~opened ~renamed:(directive.renaming <> [])
          ~exported:loaded selected;
        if opened then
          merge_scope e token ~public
            (if public && ctx.level > 0 then foreign ~from:loaded selected
             else selected))
      else
        (* A file with parameters, given them where it is imported. What is
           opened, and what [as] names, is the file applied to the
           arguments; the file's own name is not bound. *)
        match (opened, alias) with
        | false, None ->
            fail e token
              "an import with arguments needs open, or as and a name for the \
               applied module"
        | _, Some alias ->
            let namespace = text e alias in
            let applied =
              apply_module ~namespace e ctx token loaded loaded arguments
            in
            bind_module e ~public:false namespace
              (if opened then applied
               else apply_directive e token applied directive);
            if opened then
              merge_scope e token ~public
                (apply_directive e token applied directive)
        | true, None ->
            merge_scope e token ~public
              (apply_module e ctx token loaded
                 (apply_directive e token loaded directive)
                 arguments))
  | Parse.Open { name; arguments; directive } -> (
      match opened_module e name with
      | Some contents ->
          let public = Option.is_some directive.public_keyword in
          let opened =
            apply_module e ctx token contents
              (apply_directive e token contents directive)
              arguments
          in
          merge_scope e token ~public
            (if arguments = [] && public && ctx.level > 0 then
               foreign ~from:contents opened
             else opened)
      | None ->
          fail e name.first
            ("no module " ^ Parse.name_text e.tokens name ^ " in scope"))

(* The definitions of an [abstract] or [opaque] block are sealed. *)
and sealed_block e sealing check =
  let outer = e.sealing in
  e.sealing <- sealing;
  Fun.protect
    ~finally:(fun () ->
      e.sealing <- outer;
      conceal e)
    check

(* A new opaque block unfolds itself, what its parent unfolds, and what the
   blocks of the names in its unfolding clauses unfold. A name that is not
   opaque unfolds nothing. As in Agda's [unambiguousConOrDef], a name that is
   not in scope, or that is not an unambiguous definition or constructor,
   only draws a warning. *)
and opaque_block e ctx (names : Parse.expr list) =
  let session = e.session in
  let block = Ids.length session.unfoldings in
  let inherited =
    match e.sealing with
    | Sealing_opaque parent -> Ids.find session.unfoldings parent
    | Transparent | Sealing_abstract -> []
  in
  let transparent (name : Parse.expr) blocks =
    warn e name.first UnfoldTransparentName
      ("The name "
      ^ Parse.name_text e.tokens name
      ^ ", mentioned by an unfolding clause, does not belong to an opaque \
         block. This has no effect.");
    blocks
  in
  let wrong_name (name : Parse.expr) blocks =
    warn e name.first UnfoldingWrongName
      ("Name in unfolding clause should be unambiguous defined name: "
      ^ Parse.name_text e.tokens name);
    blocks
  in
  let unfold blocks (name : Parse.expr) =
    if name.first = name.last && Context.lookup ctx (text e name.first) >= 0
    then wrong_name name blocks
    else
      match find_entity e name with
      | Some (Global { id; _ }) -> (
          match Ids.find_opt session.seals (opaque_original e id) with
          | Some { owner = Opaque_in other; _ } ->
              List.rev_append (Ids.find session.unfoldings other) blocks
          | _ -> transparent name blocks)
      | Some (Constructors [ _ ] | Sort_name _) -> transparent name blocks
      | Some (Constructors _ | Synonym _) -> wrong_name name blocks
      | Some _ -> fail e name.first "only opaque definitions can be unfolded"
      | None ->
          warn e name.first NotInScope
            ("Not in scope: " ^ Parse.name_text e.tokens name);
          blocks
  in
  let blocks = List.fold_left unfold (block :: inherited) names in
  Ids.replace session.unfoldings block (List.sort_uniq Int.compare blocks);
  block

(* What applying a module made of an opaque definition unfolds as the
   original does. A definition the user wrote is not followed: a transparent
   alias of an opaque name unfolds nothing. *)
and opaque_original e id =
  if Ids.mem e.session.seals id then id
  else
    let member = copied_from e.session id in
    if member < 0 then id else opaque_original e member

and declarations_in_block e ctx inner =
  (* Keyword blocks share the surrounding scope and pending signatures. The
     names they define hide variables after the block as well. *)
  let defined = e.defined in
  e.defined <- [];
  let ctx, hidden =
    declarations_hiding ~keyword:true e ctx inner ignore_anonymous
  in
  e.defined <- hidden @ defined;
  ctx

(* An embedded builtin module postulates what its BUILTIN pragmas then
   define, as Agda.Builtin.Coinduction does. *)
and forbid_postulates e token =
  if
    Options.safe e.options
    && not (String.starts_with ~prefix:"<builtin>/" e.path)
  then fail e token "postulates are not allowed with --safe"

(* The signatures of a postulate block. Postulated instances, named or not,
   are registered as they are declared; a pragma may follow them. *)
and postulates e ctx mode (inner : Parse.declaration list) =
  List.iter
    (fun (inner : Parse.declaration) ->
      match inner.decl with
      | Parse.Signature { names; type_; irrelevant; erasure; tactic; _ } ->
          refuse_tactic e tactic;
          let declared id =
            match mode with
            | `Ordinary -> ()
            | `Instance | `Instance_block ->
                if mode = `Instance_block then
                  e.instance_declared <- id :: e.instance_declared;
                Instances.register ~prefix:ctx.level e inner.token id
          in
          List.iter
            (fun name ->
              declare_signature ~irrelevant ~erased:(Option.is_some erasure)
                ~declared e ctx ~postulate:true name type_)
            names
      | Parse.Block (Parse.Instance_block, children) ->
          postulates e ctx
            (if mode = `Ordinary then `Instance else mode)
            children
      | Parse.Block (Parse.Private, children) ->
          let private_ = e.private_ in
          e.private_ <- true;
          postulates e ctx mode children;
          e.private_ <- private_
      | Parse.Pragma -> (
          match Declaration_warnings.pragma_words e inner.token with
          | "POLARITY" :: _ ->
              fail e inner.token
                "A `postulate` block can only contain type signatures, \
                 possibly under keywords `instance` and `private`"
          | _ -> pragma e ctx inner.token)
      | _ -> fail e inner.token "only type signatures can be postulated")
    inner

and instances e ctx token (inner : Parse.declaration list) =
  let local = e.nesting <> 0 && e.private_ in
  let nested (declaration : Parse.declaration) =
    match declaration.decl with
    | Parse.Block (Parse.Instance_block, _) -> true
    | _ -> false
  in
  (* An inline let can place the next instance keyword inside the implicit
     layout block of the preceding one. Its declarations use the same scope. *)
  let[@tail_mod_cons] rec flatten pending
      (declarations : Parse.declaration list) =
    match declarations with
    | [] -> (
        match pending with [] -> [] | rest :: pending -> flatten pending rest)
    | { decl = Parse.Block (Parse.Instance_block, children); _ } :: rest ->
        Core.tick e.core;
        flatten (rest :: pending) children
    | declaration :: rest ->
        Core.tick e.core;
        declaration :: flatten pending rest
  in
  let inner =
    if local && List.exists nested inner then flatten [] inner else inner
  in
  List.iter
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Parse.Signature _ | Parse.Clause _ | Parse.Open _ | Parse.Import _ -> ()
      | Parse.Block (Parse.Postulate, _) -> ()
      (* An overlap pragma may follow the instance it marks, as in Agda's
         Overlap1. *)
      | Parse.Pragma -> ()
      | _ ->
          unsupported e declaration.token
            "this declaration in an instance block")
    inner;
  let pending = e.pending and defined = e.defined in
  e.defined <- [];
  let block = e.instance_block and declared = e.instance_declared in
  if not local then e.instance_block <- Some e.nesting;
  let _, names =
    Fun.protect
      ~finally:(fun () -> e.instance_block <- block)
      (fun () ->
        (* A preceding open can supply names to a postulate, and its
           name must remain out of scope for earlier clauses. *)
        declarations_hiding ~postulate_mode:`Instance_block e ctx inner
          (fun token id ->
            if local then
              Instances.register_scoped e ctx token None id ctx.level
            else if not (List.mem id e.instance_declared) then
              (* An anonymous instance is no name in scope, and its
                 signature, if any, has already registered it. *)
              Instances.register ~prefix:ctx.level e token id))
  in
  (* A mutual block declares the signatures of its instance blocks first. *)
  if
    List.exists
      (fun (id, _) ->
        (not (is_pending e id)) && not (List.mem id e.instance_declared))
      pending
  then unsupported e token "an instance with a signature outside its block";
  List.iter
    (fun name ->
      match Scope.find e.scope name with
      | Some
          { entity = Global { id; parameters = 0; reexported = false; _ }; _ }
        when local && is_pending e id ->
          fail e token ("missing definition of instance " ^ name)
      | Some
          {
            entity = Global { id; prefix; parameters = 0; reexported = false };
            _;
          }
        when local ->
          if not (List.mem id e.instance_declared) then
            Instances.register_scoped e ctx token (Some name) id prefix
      | Some
          {
            entity = Global { id; prefix; parameters = 0; reexported = false };
            _;
          }
        when prefix = ctx.level ->
          if not (List.mem id e.instance_declared) then
            Instances.register ~prefix e token id
      | _ -> unsupported e token "this name in an instance block")
    names;
  e.instance_declared <- declared;
  e.defined <- names @ defined

(* A [macro] block: function definitions that an application runs on its
   quoted arguments and a hole. Agda allows only functions in it. *)
and macros e ctx (inner : Parse.declaration list) =
  List.iter
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Parse.Signature _ | Parse.Clause _ -> ()
      | _ ->
          unsupported e declaration.token
            "a declaration other than a function in a macro block")
    inner;
  let block = e.macro_block in
  e.macro_block <- Some e.nesting;
  Fun.protect
    ~finally:(fun () -> e.macro_block <- block)
    (fun () -> ignore (declarations_in_block e ctx inner))

and mutual e ctx (inner : Parse.declaration list) =
  (* As in Agda's [mkOldMutual], a module or a nested mutual block in a
     mutual block is refused: its position would be confusing. *)
  let rec refuse (declaration : Parse.declaration) =
    match declaration.decl with
    | Parse.Module _ ->
        fail e declaration.token
          "module definitions in mutual blocks are not supported"
    | Parse.Block ((Parse.Mutual | Parse.Interleaved), _) ->
        fail e declaration.token
          "mutual blocks in mutual blocks are not supported"
    | Parse.Block (_, inner) -> List.iter refuse inner
    | _ -> ()
  in
  List.iter refuse inner;
  (* Declare every signature and datatype header first, in source order, then
     check the rest: a body may use a name whose signature comes later. As
     Agda's nicifier distributes [private] and [abstract] over the
     declarations of such a block, the signatures and headers inside one take
     part too, declared with the block's access and sealing. *)
  let fixities = e.fixities in
  e.fixities <- declared_fixities e fixities inner;
  let rec header (declaration : Parse.declaration) =
    match declaration.decl with
    | Parse.Signature _ ->
        declare_one e ctx declaration;
        None
    | Parse.Data { erasure; name; params; signature = Some signature; _ }
    | Parse.Record { erasure; name; params; signature = Some signature; _ } ->
        let is_record =
          match declaration.decl with Parse.Record _ -> true | _ -> false
        in
        let id =
          erased_position e (Option.is_some erasure) (fun () ->
              data_header ~is_record e ctx declaration.token name params
                signature)
        in
        e.headers <- id :: e.headers;
        Some declaration
    | Parse.Block (Parse.Private, inner) ->
        let private_ = e.private_ in
        e.private_ <- true;
        let inner = List.filter_map header inner in
        e.private_ <- private_;
        Some { declaration with decl = Parse.Block (Parse.Private, inner) }
    | Parse.Block (Parse.Abstract, inner) ->
        let kept = ref [] in
        sealed_block e Sealing_abstract (fun () ->
            kept := List.filter_map header inner);
        let inner = !kept in
        Some { declaration with decl = Parse.Block (Parse.Abstract, inner) }
    (* A signature of a top-level instance block registers its instance as
       it is declared, so that a body before it in the block can use it. *)
    | Parse.Block (Parse.Instance_block, inner)
      when e.nesting = 0 && not e.private_ ->
        let block = e.instance_block in
        e.instance_block <- Some e.nesting;
        let inner =
          Fun.protect
            ~finally:(fun () -> e.instance_block <- block)
            (fun () -> List.filter_map header inner)
        in
        Some
          { declaration with decl = Parse.Block (Parse.Instance_block, inner) }
    | _ -> Some declaration
  in
  let rest = List.filter_map header inner in
  e.fixities <- fixities;
  ignore (declarations_in_block e (hide e.defined ctx) rest)

(* Check a module and pass its local context and exports to [finish] before
   leaving its scope. Exports are seen from a context of [outer] slots. *)
and enclosed :
    'a.
    state ->
    outer:int ->
    ?qualifier:string ->
    ?prepare:(unit -> unit) ->
    ctx ->
    Parse.declaration list ->
    (ctx -> entity Scope.t -> 'a) ->
    'a =
 fun e ~outer ?qualifier ?(prepare = fun () -> ()) inner body finish ->
  let scope = e.scope in
  let exports = e.exports in
  let pending = e.pending in
  let outer_qualifier = e.qualifier in
  let sections = e.sections in
  let defined = e.defined in
  let declared = e.declared in
  let private_ = e.private_ in
  let file_scope = e.file_scope in
  (* A mutual group open outside the module stays open inside it. *)
  let hold = e.positivity_hold in
  if pending <> [] then e.positivity_hold <- hold + 1;
  e.file_scope <- false;
  e.exports <- Scope.empty ();
  e.pending <- [];
  e.defined <- [];
  e.declared <- Spellings.of_list [];
  e.private_ <- false;
  e.session.section_count <- e.session.section_count + 1;
  e.sections <- (e.session.section_count, inner.level) :: sections;
  (match qualifier with
  | Some name ->
      e.qualifier <- qualified e name;
      (* Abstract definitions are visible from submodules. *)
      if e.unfolding.abstract then reveal e
  | None -> ());
  prepare ();
  let inner = declarations e inner body in
  (match e.pending with
  | (_, missing) :: _ ->
      fail e missing ("missing definition of " ^ text e missing)
  | [] -> ());
  (* A named module is one module wherever it is reached. *)
  let own =
    match qualifier with
    | Some _ ->
        Hashtbl.replace e.session.module_sections e.qualifier e.sections;
        Scope.identify (retag outer e.exports) e.qualifier
    | None -> retag outer e.exports
  in
  let result = finish inner own in
  e.positivity_hold <- hold;
  e.scope <- scope;
  e.exports <- exports;
  e.pending <- pending;
  e.sections <- sections;
  if not (String.equal e.qualifier outer_qualifier) then (
    e.qualifier <- outer_qualifier;
    if e.unfolding.abstract then reveal e);
  e.defined <- defined;
  e.declared <- declared;
  e.private_ <- private_;
  e.file_scope <- file_scope;
  result

and telescope_declaration e ctx = function
  | Parse.Local_open opened ->
      declare_one e ctx opened;
      ctx
  | Local_let (_, declarations)
    when List.for_all
           (fun (decl : Parse.declaration) ->
             match decl.decl with Open _ -> true | _ -> false)
           declarations ->
      List.iter (declare_one e ctx) declarations;
      ctx
  | Local_let (_, declarations) ->
      List.iter
        (fun (decl : Parse.declaration) ->
          match decl.decl with
          | Open _ | Fixity _ | Signature _ | Clause _ -> ()
          | _ ->
              unsupported e decl.token "this declaration in a module telescope")
        declarations;
      (* Only the local scope and shadowing of names survive to the
         next parameter. The bindings add no module argument or export. *)
      let inner, scope =
        e.hooks.local_block_term e ctx declarations (fun inner ->
            (inner, e.scope))
      in
      e.scope <- scope;
      inner

and module_ e ctx token name params body =
  let mark = Core.meta_count e.core in
  (* The names a pattern in the telescope binds are known inside the module
     and nowhere else. *)
  let scope = e.scope and exports = e.exports in
  let declared = e.declared in
  let inner =
    bind_parameters ~generalize:true ~infer_generalized:true ~patterns:true
      ~local:(telescope_declaration e) e ctx params
  in
  (* A parameter written without a type, as [{e}], may get its type from
     the body: what the telescope leaves open is due when the module ends. *)
  finish_declaration ~defer:true e mark;
  let limit = Core.meta_count e.core in
  let key = -(mark + 2) in
  if limit > mark then e.deferred <- (key, mark, limit) :: e.deferred;
  (* An abstract block does not reach into a module; an opaque one does. *)
  let sealing = e.sealing in
  if sealing = Sealing_abstract then e.sealing <- Transparent;
  let contents =
    enclosed e ~outer:ctx.level
      ?qualifier:
        (Option.map
           (fun (name : Parse.expr) -> Parse.name_text e.tokens name)
           name)
      inner body
      (fun _ contents ->
        match name with
        | None -> contents
        | Some _ -> declared_section e inner ~prefix:ctx.level contents)
  in
  e.sealing <- sealing;
  (let own, others =
     List.partition (fun (other, _, _) -> other = key) e.deferred
   in
   e.deferred <- others;
   if own <> [] then
     finish_declaration e (Core.meta_count e.core)
       ~also:(List.map (fun (_, first, last) -> (first, last)) own));
  e.scope <- scope;
  e.exports <- exports;
  e.declared <- declared;
  match name with
  | Some name ->
      let path = components e name in
      let contents = Scope.name_module contents (text e name.last) in
      e.scope <- Scope.add_module e.scope path contents;
      if not e.private_ then
        e.exports <- Scope.add_module e.exports path contents
  | None -> merge_scope e token ~public:(not e.private_) contents

(* The clause sees local names over all of its slots. Exported names take
   only the pattern variables and reconstruct their refined arguments. *)
let export_clause_module e ~outer original token contents =
  let rec unrefined count = function
    | _ when count = 0 -> true
    | true :: rest -> unrefined (count - 1) rest
    | _ -> false
  in
  if unrefined (original.level - outer) original.bound then retag outer contents
  else
    let selected = ref (truncate original outer) in
    let positions = ref (List.init outer (fun slot -> (slot, slot))) in
    let rename value =
      try
        Core.rename e.core (-1) !selected.level original.level !positions value
      with Exit ->
        unsupported e token
          "a named where module with a reordered dependent telescope"
    in
    (* A case tree may split an earlier argument last, allocating its
       fields after later binders that depend on them. Visit constructor
       arguments in source order and abstract each live slot only once. *)
    let seen = Array.make (original.level - outer) false in
    let bind_slot slot =
      if
        slot >= outer && slot < original.level
        && (not seen.(slot - outer))
        && slot_bound original slot
      then (
        seen.(slot - outer) <- true;
        let binder = slot_binder original slot in
        let current = !selected in
        let type_ =
          Core.eval e.core current.env (rename (slot_type original slot))
        in
        (* This telescope becomes the public signature of the helper.
           Keep the same family calls as in the refined slot types. *)
        selected :=
          Context.bind ~quote:Core.quote_signature e.core current binder.name
            binder type_;
        positions := (slot, current.level) :: !positions)
    in
    let rec visit = function
      | [] -> ()
      | value :: rest -> (
          Core.tick e.core;
          match value with
          | VRigid (slot, []) ->
              bind_slot slot;
              visit rest
          | VCon (_, fields) -> visit (List.rev_append fields rest)
          | _ -> visit rest)
    in
    for slot = outer to original.level - 1 do
      Core.tick e.core;
      if slot_bound original slot then bind_slot slot
      else
        match slot_value original slot with
        | VCon (_, fields) -> visit (List.rev fields)
        | _ -> ()
    done;
    let selected = !selected in
    let arguments =
      List.init (original.level - outer) (fun offset ->
          rename (slot_value original (outer + offset)))
    in
    let rec wrap count body =
      if count = 0 then body else wrap (count - 1) (Bind body)
    in
    let rec entity = function
      | Global ({ id; prefix; parameters; reexported = false } as entry)
        when prefix = original.level ->
          let original = Core.global e.core id in
          (match original.definition with
          | Function _ -> ()
          | _ ->
              unsupported e token
                "a named where module exporting a non-function declaration \
                 with matching");
          let head, type_ = global_reference e selected id outer in
          let body, type_ =
            List.fold_left
              (fun (head, type_) argument ->
                ( App (head, argument),
                  instantiate_pi e type_ (eval e selected argument) ))
              (head, type_) arguments
          in
          let type_ = close selected (quote e selected type_) in
          let wrapper =
            Core.add_global e.core ~name:original.name ~type_
              ~type_value:(Core.eval e.core [] type_)
              (Function
                 {
                   tree = Some (wrap selected.level (Body body));
                   constant = None;
                   builtin = None;
                 })
          in
          Global
            {
              entry with
              id = wrapper;
              prefix = outer;
              parameters = parameters + (selected.level - outer);
            }
      | Notation notation ->
          Notation { notation with target = entity notation.target }
      | Erased_alias target -> erase_alias (entity target)
      | other -> other
    in
    retag outer (Scope.map contents entity)

let named_where e ~public ~defer_export ~outer ctx
    (module_ : Parse.where_module) continue =
  let name = Option.map (text e) module_.module_name in
  (match name with
  | Some key
    when Scope.find_module e.scope [ key ] <> None
         || defer_export
            && List.exists
                 (fun (_, found, _, _) -> found = name)
                 e.clause_modules ->
      fail e module_.module_token ("duplicate definition of module " ^ key)
  | _ -> ());
  (* An anonymous module exports its public contents directly, even from a
     private parent. [enclosed] already excludes explicitly private names. *)
  let public = Option.is_none name || public in
  let shadowing = e.shadowing in
  let defer_local_types = e.defer_local_types in
  e.shadowing <- false;
  e.defer_local_types <- true;
  e.nesting <- e.nesting + 1;
  let result, contents =
    enclosed e ~outer ?qualifier:name ctx module_.body (fun inner _ ->
        e.shadowing <- shadowing;
        e.defer_local_types <- defer_local_types;
        let result = continue inner in
        let contents =
          export_clause_module e ~outer ctx module_.module_token e.exports
        in
        (result, contents))
  in
  e.nesting <- e.nesting - 1;
  if defer_export then
    e.clause_modules <-
      (module_.module_token, name, contents, public) :: e.clause_modules
  else install_where e module_.module_token name contents ~public;
  result

(* Local definitions are lifted over the whole context and stay private. *)
let local_block ~shadowing ~defer_types e ctx (list : Parse.declaration list)
    continue =
  let outer = e.shadowing in
  let defer_local_types = e.defer_local_types in
  e.shadowing <- shadowing;
  e.defer_local_types <- defer_local_types || defer_types;
  let scope = e.scope in
  let exports = e.exports in
  let pending = e.pending in
  let defined = e.defined in
  let declared = e.declared in
  let private_ = e.private_ in
  let scoped_instances = e.scoped_instances in
  let let_outer = e.let_outer in
  if shadowing then e.let_outer <- scope;
  e.pending <- [];
  e.defined <- [];
  e.declared <- Spellings.of_list [];
  e.private_ <- true;
  e.nesting <- e.nesting + 1;
  (* A use of a local record can determine a projected function's
     arity. A use of a system can similarly determine a level before
     checking overlaps substitutes endpoints into its metavariable.
     Check the enclosing expression once and still check every clause
     and the pending list before returning. *)
  let inner, checked =
    if shadowing || not defer_types then (declarations e ctx list, None)
    else
      let checked = ref None in
      let before_retry inner =
        if Option.is_none !checked then (
          e.defer_local_types <- defer_local_types;
          checked := Some (continue inner);
          e.defer_local_types <- true)
      in
      let inner, _ =
        declarations_hiding ~before_retry e ctx list ignore_anonymous
      in
      (inner, !checked)
  in
  (match e.pending with
  | (_, missing) :: _ ->
      fail e missing ("missing definition of " ^ text e missing)
  | [] -> ());
  e.shadowing <- outer;
  e.defer_local_types <- defer_local_types;
  e.let_outer <- let_outer;
  let result =
    match checked with Some result -> result | None -> continue inner
  in
  e.nesting <- e.nesting - 1;
  e.scope <- scope;
  e.exports <- exports;
  e.pending <- pending;
  e.defined <- defined;
  e.declared <- declared;
  e.private_ <- private_;
  e.scoped_instances <- scoped_instances;
  result

let map_lambda_tree ~visit ~slot ~offset ~rename_clause =
  let rec rewrite inner tree =
    visit ();
    match tree with
    | Unreachable -> Unreachable
    | Copattern _ as tree -> tree
    | Body term -> Body (rename_clause inner term)
    | Bind rest -> Bind (rewrite (inner + 1) rest)
    | Bound (term, rest) ->
        Bound (rename_clause inner term, rewrite (inner + 1) rest)
    | Split { slot = split; data; branches; index_refinements } ->
        let index_refinements =
          Option.map
            (fun facts ->
              Iarray.mapi
                (fun ordinal refinements ->
                  visit ();
                  match Iarray.get branches ordinal with
                  | None -> []
                  | Some (fields, _) ->
                      let inner = inner + fields in
                      List.map
                        (fun (index, term) ->
                          (offset ~inner index, rename_clause inner term))
                        refinements)
                facts)
            index_refinements
        in
        let branches =
          Iarray.map
            (fun branch ->
              visit ();
              Option.map
                (fun (fields, branch) ->
                  (fields, rewrite (inner + fields) branch))
                branch)
            branches
        in
        Split { slot = slot split; data; branches; index_refinements }
    | Split_literal { slot = split; cases; fallback } ->
        let cases =
          Iarray.map (fun (key, branch) -> (key, rewrite inner branch)) cases
        in
        Split_literal
          { slot = slot split; cases; fallback = rewrite inner fallback }
  in
  rewrite

(* Strengthen a checked, private helper over the captures used by its tree
   and type. Each retained binder also retains the captures in its domain. *)
let lambda_reference e (ctx : ctx) id =
  let original () = fst (Heads.global_reference e ctx id ctx.level) in
  let capture_count = ctx.level in
  let work = min 4_096 (Core.remaining_steps e.core / 4) in
  if
    capture_count = 0 || capture_count > work
    || Core.global_count e.core <> id + 1
  then original ()
  else
    let exception Keep in
    let work = ref work in
    let visit () =
      if !work = 0 then raise Keep;
      decr work;
      Core.tick e.core
    in
    let live = Array.make capture_count (-1) in
    let mark slot =
      if slot < 0 then raise Keep;
      if slot < capture_count then live.(slot) <- 0
    in
    let capture ~outer ~inner offset =
      if offset >= inner then mark (outer + inner - 1 - offset)
    in
    let rec inspect ~outer inner term =
      visit ();
      match term with
      | Var offset -> capture ~outer ~inner offset
      | Meta _ -> raise Keep
      | Def found when found = id -> raise Keep
      | Def _ | Con _ | Lit _
      | Sort
          ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
          | Level_universe | Size_universe ) ->
          ()
      | Lam (_, body) -> inspect ~outer (inner + 1) body
      | Pi (_, domain, body) ->
          inspect ~outer inner domain;
          inspect ~outer (inner + 1) body
      | App (head, argument) ->
          inspect ~outer inner head;
          inspect ~outer inner argument
      | Proj (value, _, _)
      | Sort (Universe value | Proposition value | Strict value) ->
          inspect ~outer inner value
    in
    let inspect_clause = inspect ~outer:capture_count in
    let rec examine inner tree =
      visit ();
      match tree with
      | Unreachable -> ()
      (* The functions of the fields take every capture. *)
      | Copattern _ -> raise Keep
      | Body term -> inspect_clause inner term
      | Bind rest -> examine (inner + 1) rest
      | Bound (term, rest) ->
          inspect_clause inner term;
          examine (inner + 1) rest
      | Split { slot; branches; index_refinements; _ } ->
          mark slot;
          Iarray.iteri
            (fun ordinal branch ->
              visit ();
              match branch with
              | None -> ()
              | Some (fields, branch) ->
                  let inner = inner + fields in
                  (match index_refinements with
                  | None -> ()
                  | Some facts ->
                      List.iter
                        (fun (offset, term) ->
                          capture ~outer:capture_count ~inner offset;
                          inspect_clause inner term)
                        (Iarray.get facts ordinal));
                  examine inner branch)
            branches
      | Split_literal { slot; cases; fallback } ->
          mark slot;
          Iarray.iter (fun (_, branch) -> examine inner branch) cases;
          examine inner fallback
    in
    let rec telescope slot bindings type_ tree =
      if slot = capture_count then (bindings, type_, tree)
      else (
        visit ();
        match (type_, tree) with
        | Pi (binder, domain, rest), Bind body ->
            telescope (slot + 1) ((slot, binder, domain) :: bindings) rest body
        | _ -> raise Keep)
    in
    try
      let global = Core.global e.core id in
      let fn, tree =
        match global.definition with
        | Function ({ tree = Some tree; constant = None; builtin = None } as fn)
          ->
            (fn, tree)
        | _ -> raise Keep
      in
      (* Metavariables solved since the helper was checked take every
         capture as an argument; their solutions show which are used. *)
      let zonk inner term =
        let env =
          List.init inner (fun index -> VRigid (inner - 1 - index, []))
        in
        Generalization.zonk e { ctx with level = inner; env } term
      in
      let rec zonk_tree inner = function
        | (Unreachable | Copattern _) as tree -> tree
        | Body term -> Body (zonk inner term)
        | Bind rest -> Bind (zonk_tree (inner + 1) rest)
        | Bound (term, rest) ->
            Bound (zonk inner term, zonk_tree (inner + 1) rest)
        | Split ({ branches; _ } as split) ->
            Split
              {
                split with
                branches =
                  Iarray.map
                    (Option.map (fun (fields, branch) ->
                         (fields, zonk_tree (inner + fields) branch)))
                    branches;
              }
        | Split_literal { slot; cases; fallback } ->
            Split_literal
              {
                slot;
                cases =
                  Iarray.map
                    (fun (key, branch) -> (key, zonk_tree inner branch))
                    cases;
                fallback = zonk_tree inner fallback;
              }
      in
      let tree = zonk_tree 0 tree in
      let bindings, type_, tree = telescope 0 [] (zonk 0 global.type_) tree in
      inspect_clause 0 type_;
      examine 0 tree;
      List.iter
        (fun (slot, _, domain) ->
          if live.(slot) >= 0 then inspect ~outer:slot 0 domain)
        bindings;
      let retained = ref 0 in
      for slot = 0 to capture_count - 1 do
        if live.(slot) >= 0 then (
          live.(slot) <- !retained;
          incr retained)
      done;
      if !retained = capture_count then raise Keep;
      let retained = !retained in
      let capture_slot slot =
        let position = live.(slot) in
        if position < 0 then raise Keep;
        position
      in
      let slot position =
        if position < capture_count then capture_slot position
        else retained + (position - capture_count)
      in
      let offset ~outer ~kept ~inner index =
        if index < inner then index
        else inner + kept - 1 - capture_slot (outer + inner - 1 - index)
      in
      let rec rename ~outer ~kept inner term =
        visit ();
        let same = rename ~outer ~kept in
        match term with
        | Var index -> Var (offset ~outer ~kept ~inner index)
        | Lam (binder, body) -> Lam (binder, same (inner + 1) body)
        | Pi (binder, domain, body) ->
            Pi
              ( map_binder_terms (same inner) binder,
                same inner domain,
                same (inner + 1) body )
        | App (head, argument) -> App (same inner head, same inner argument)
        | Proj (value, field, projection) ->
            Proj (same inner value, field, projection)
        | Sort (Universe level) -> Sort (Universe (same inner level))
        | Sort (Proposition level) -> Sort (Proposition (same inner level))
        | Sort (Strict level) -> Sort (Strict (same inner level))
        | ( Def _ | Con _ | Meta _ | Lit _
          | Sort
              ( Omega _ | Strict_omega _ | Proposition_omega _
              | Interval_universe | Level_universe | Size_universe ) ) as term
          ->
            term
      in
      let rename_clause = rename ~outer:capture_count ~kept:retained in
      let rewrite =
        map_lambda_tree ~visit ~slot
          ~offset:(offset ~outer:capture_count ~kept:retained)
          ~rename_clause
      in
      let closed =
        List.fold_left
          (fun body (slot, binder, domain) ->
            let kept = live.(slot) in
            if kept < 0 then body
            else
              Pi
                ( map_binder_terms (rename ~outer:slot ~kept 0) binder,
                  rename ~outer:slot ~kept 0 domain,
                  body ))
          (rename_clause 0 type_) bindings
      in
      let tree = wrap retained (rewrite 0 tree) in
      let type_value = Core.eval e.core [] closed in
      let reference = ref (Def id) in
      for slot = 0 to capture_count - 1 do
        if live.(slot) >= 0 then
          reference := App (!reference, Var (capture_count - 1 - slot))
      done;
      global.type_ <- closed;
      global.type_value <- type_value;
      fn.tree <- Some tree;
      !reference
    with Keep -> original ()

(* A clause lambda in a signature can mention generalizable variables
   in the branches even when its type mentions none. Insert their
   binders after the enclosing section and apply them at the use. *)
let signature_lambda e (ctx : ctx) id (g : generalization) =
  let global = Core.global e.core id in
  match global.definition with
  | Function ({ tree = Some tree; constant = None; builtin = None } as fn)
    when Core.global_count e.core = id + 1 && ctx.level >= g.outer.level ->
      let rec strip n type_ tree =
        if n = 0 then (type_, tree)
        else
          match (type_, tree) with
          | Pi (_, _, body), Bind rest -> strip (n - 1) body rest
          | _ -> raise (Internal "lambda context")
      in
      let type_, tree = strip ctx.level global.type_ tree in
      let rename_clause, close_type, arguments =
        Generalization.signature_scope e ctx g
      in
      let count = List.length arguments in
      if count = 0 then lambda_reference e ctx id
      else
        let prefix = g.outer.level in
        let slot i = if i < prefix then i else i + count in
        let offset ~inner i =
          if i < ctx.level - prefix + inner then i else i + count
        in
        let closed = close_type type_ in
        let tree =
          map_lambda_tree
            ~visit:(fun () -> Core.tick e.core)
            ~slot ~offset ~rename_clause 0 tree
        in
        let type_value = Core.eval e.core [] closed in
        global.type_ <- closed;
        global.type_value <- type_value;
        fn.tree <- Some (wrap (ctx.level + count) tree);
        signature_reference e ctx id prefix arguments
  | _ -> lambda_reference e ctx id

(* A pattern-matching lambda is an auxiliary function over the context. *)
let extended_lambda e ctx (expr : Parse.expr) expected =
  e.auxiliaries <- e.auxiliaries + 1;
  let name = Printf.sprintf "λ-%d" e.auxiliaries in
  let id = add_function e ctx name (quote e ctx expected) in
  match expr.form with
  | Parse.Ext_lambda (_, clauses)
    when List.exists (clause_projects e ctx) clauses ->
      (* Clauses that project the result define a record value by
         copatterns, as the clauses of a function do. *)
      let mine =
        List.map
          (fun (clause : Parse.lam_clause) ->
            let token =
              match clause.patterns with
              | atom :: _ -> atom.first
              | [] -> expr.first
            in
            let lhs =
              applied e ctx
                (Lhs_name (name, expr.first, []))
                (resolve_pattern_arguments e ctx clause.patterns)
            in
            ( token,
              {
                Parse.lhs = expr;
                catchall = None;
                with_patterns = [];
                rewrites = [];
                using_ = [];
                withs = [];
                rhs = clause.body;
                where_ = None;
              },
              lhs ))
          clauses
      in
      define_group ~allow_named:false e ctx id name expr.first mine;
      fst (global_reference e ctx id ctx.level)
  | _ -> (
      let node patterns body =
        {
          token = expr.first;
          catchall = Unmarked;
          patterns;
          with_patterns = [];
          rewrites = [];
          using_ = [];
          withs = [];
          body;
          where_ = None;
          children = [];
          used = false;
        }
      in
      let nodes =
        match expr.form with
        | Parse.Absurd_lambda visibility ->
            [
              node
                [
                  {
                    visibility = visibility_of visibility;
                    argument = None;
                    pattern = P_absurd expr.first;
                    origin = expr.first;
                  };
                ]
                None;
            ]
        | Parse.Ext_lambda (_, clauses) ->
            List.map
              (fun (clause : Parse.lam_clause) ->
                node
                  (List.map (argument_pattern e ctx)
                     (resolve_pattern_arguments e ctx clause.patterns))
                  clause.body)
              clauses
        | _ -> raise (Internal "not a pattern-matching lambda")
      in
      let before = Core.postponed e.core in
      define_function e ctx id expr.first nodes;
      (match expr.form with
      | Parse.Absurd_lambda _ -> (Core.global e.core id).absurd_lambda <- true
      | _ -> ());
      match e.generalizing with
      | Some ({ created = _ :: _; _ } as g) -> signature_lambda e ctx id g
      (* A path boundary can already have saved a call to the helper
         with every capture. Keep its arity until those equations run. *)
      | _ when Core.postponed e.core != before ->
          fst (Heads.global_reference e ctx id ctx.level)
      | _ -> lambda_reference e ctx id)
