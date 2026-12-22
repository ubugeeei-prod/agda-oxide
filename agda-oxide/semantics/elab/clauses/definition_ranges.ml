(* As upstream's mutual block, whose metavariables are frozen when it ends:
   a function other than [waiting] is declared without its clauses yet. *)
let mutual_block_open e waiting =
  List.exists (fun (other, _) -> not (List.mem other waiting)) e.Session.pending

(* A final attempt must compile a nested split here. Otherwise its
   helper could enter the enclosing declaration's retry queue. *)
let final_attempt (e : Session.state) check =
  let pending = e.postponed_definitions in
  e.postponed_definitions <- None;
  Fun.protect check ~finally:(fun () -> e.postponed_definitions <- pending)

(* A local body loses its unfolding permission on return. Check its
   postponed record patterns here, while the enclosing use can still
   determine indices in the signature and other implicit arguments. *)
let opaque_body (e : Session.state) check () =
  let mark = Term.meta_count e.core in
  check ();
  let due (o : Session.constructor_obligation) =
    o.constructor_meta >= mark
    &&
    match o.constructor_operands with
    | Session.Postponed_lambda { lambda = { form = Parse.Ext_lambda _; _ }; _ }
      -> (
        match Eval.force e.core o.constructor_type with
        | Term.VPi ({ visibility = Term.Explicit; _ }, domain, _) -> (
            match Eval.force e.core domain with
            | Term.VDef (id, _) when id >= 0 -> (
                match Session.datatype_of e id with
                | Some { Term.record = true; defined = true; _ } -> true
                | _ -> false)
            | _ -> false)
        | _ -> false)
    | _ -> false
  in
  if e.constructor_obligations <> [] then
    final_attempt e (fun () -> Metas.force_lambdas ~defer:true e due)

let scoped_body (e : Session.state) block check =
  if e.defer_local_types && block >= 0 && e.unfolding.block <> block then
    opaque_body e check
  else check

(* A synthetic signature shares its token with the clause. Its implicit
   arguments can depend on the type of a later bare definition. A later
   proof whose type is this definition can also constrain its body.
   Check the whole range at group closure, before termination. *)
let inferred_mutual_body e id token mark =
  let rec result = function
    | Term.Def head -> head = id
    | Term.Pi (_, _, body) | Term.App (body, _) ->
        Term.tick e.Session.core;
        result body
    | _ -> false
  in
  match e.Session.pending with
  | _ :: _ :: _ as pending ->
      Term.meta_count e.core > mark
      && List.exists
           (fun (owner, name) ->
             Term.tick e.core;
             if owner = id then name = token
             else result (Term.global e.core owner).Term.type_)
           pending
  | _ -> false

(* The open metavariables of the signature of [id]. *)
let signature_open_count e id =
  List.fold_left
    (fun count (other, first, limit) ->
      if other <> id then count
      else
        let count = ref count in
        for meta = first to limit - 1 do
          if
            not
              (Term.meta_solved e.Session.core meta
              || Term.meta_frozen e.core meta)
          then incr count
        done;
        !count)
    0 e.deferred

(* An unpatterned local definition can pass an open domain directly to
   a nested helper. Its first parenthesised argument may require a split
   before the use of the outer definition has supplied the domain. *)
let nested_split e id = function
  | [
      {
        Session.patterns = [];
        withs = [];
        where_ = Some (Parse.Local_where decls);
        _;
      };
    ] ->
      signature_open_count e id > 0
      && List.exists
           (fun d ->
             Term.tick e.core;
             match d.Parse.decl with
             | Parse.Clause
                 {
                   lhs =
                     {
                       form =
                         Parse.Raw_app (_ :: { form = Parse.Paren _; _ } :: _);
                       _;
                     };
                   _;
                 } ->
                 true
             | _ -> false)
           decls
  | _ -> false

(* The remaining clauses of a mutual block can still determine an earlier
   function's signature. Hand its open ranges to the next pending function
   so the last definition checks them before the group is closed. The
   inferred bodies can also have their own deferred range. *)
let signature_ranges e id =
  match e.Session.deferred with
  | [] -> []
  | ranges -> (
      let own, others =
        List.partition (fun (other, _, _) -> other = id) ranges
      in
      let next =
        match e.pending with
        | [] | [ _ ] -> None
        | _
          when own = [] || e.nesting <> 0 || e.defer_local_types
               || signature_open_count e id = 0 ->
            None
        | pending ->
            List.find_map
              (fun (other, _) ->
                if other = id then None
                else
                  match (Term.global e.core other).Term.definition with
                  | Term.Function _ -> Some other
                  | _ -> None)
              pending
      in
      match next with
      | None ->
          e.deferred <- others;
          List.map (fun (_, first, limit) -> (first, limit)) own
      | Some next ->
          e.deferred <-
            List.fold_left
              (fun rest (_, first, limit) -> (next, first, limit) :: rest)
              others own;
          [])

(* Until a recursive function has a tree, its call blocks a dependent
   result. Retry only for a variable in the first scrutinized argument.
   A pattern lambda applies its helper to the enclosing context before
   receiving the remaining arguments. Follow that one application only. *)
let split_argument (e : Session.state) parameters tree =
  let rec first count forward = function
    | Term.Bind rest ->
        Term.tick e.core;
        first (count + 1) forward rest
    | Term.Split { slot; _ } when slot >= 0 && slot < count -> Some slot
    | Term.Body body when forward ->
        let rec helper supplied = function
          | Term.App (fn, Term.Var i) when i = supplied && i < count ->
              Term.tick e.core;
              helper (supplied + 1) fn
          | Term.Def id
            when supplied = count && id >= 0
                 && List.exists
                      (fun (fn, _) ->
                        Term.tick e.core;
                        fn = id)
                      e.group -> (
              match (Term.global e.core id).definition with
              | Term.Function { tree = Some tree; _ } -> first 0 false tree
              | _ -> None)
          | _ -> None
        in
        helper 0 body
    | _ -> None
  in
  first parameters true tree
