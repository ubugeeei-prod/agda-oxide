(* Strict positivity, as Agda 2.8.0 checks it for a mutual group
   ([Agda.TypeChecking.Positivity]). Every datatype and record completed
   while some declaration of the group is still open joins the group, and
   so does every function created meanwhile that is linked to them by
   mentions. When nothing is open any more,
   [close] builds the occurrence graph of the group. Its nodes are the
   members and their argument positions; an edge says that its source
   occurs in the definition of its target, labelled with how it occurs.
   The label of a walk is the product of its edges, and that of a set of
   walks is their sum. A datatype is rejected when the walks from it back
   to itself are not all strictly positive. The walks from an argument
   position of a member to the member are how that argument occurs; they
   are stored for later groups. Arguments of functions outside any group
   are computed the same way, per strongly connected component of the
   functions, when an occurrence first passes through them. *)

include Positivity_graph

let scan, emit = Positivity_scan.(scan, emit)

(* In a record field such as [Equiv R (build p ...)], normalizing the
   builder can expand its entire proof tree. Keep both calls for the
   occurrence graph only when they predate the block and every input is
   a variable, a level join, or an eta expansion of a variable. *)
let built_field core first level domain =
  let earlier id = id >= 0 && id < first in
  let variable = function Term.Var _ -> true | _ -> false in
  let parameter = function
    | Term.App (Term.App (Term.Def join, x), y) when join = Term.level_max ->
        variable x && variable y
    | term -> variable term
  in
  let rec forwarded depth = function
    | Term.Lam (_, body) ->
        Term.tick core;
        forwarded (depth + 1) body
    | term ->
        let rec applied slot = function
          | Term.Var index -> slot = depth && index >= depth
          | Term.App (fn, Term.Var index) when index = slot ->
              applied (slot + 1) fn
          | _ -> false
        in
        applied 0 term
  in
  let call term =
    match Term.spine_view [] term with
    | Term.Def id, _ :: _ when earlier id -> (
        match (Term.global core id).Term.definition with
        | Term.Function _ -> true
        | _ -> false)
    | _ -> false
  in
  match domain with
  | Term.App (_, builder) when call builder && call domain -> (
      let field = Unify.instantiate_solved core level domain in
      match field with
      | Term.App (fn, builder) ->
          let _, args = Term.spine_view [] fn in
          let _, inputs = Term.spine_view [] builder in
          if List.for_all parameter args && List.for_all (forwarded 0) inputs
          then
            let env =
              List.init level (fun i ->
                  { Term.operand_raw = Term.VRigid (level - i - 1, []) })
            in
            match Eval.force core (Eval.eval core env builder) with
            | Term.VCon (_, _ :: _) -> Some field
            | _ -> None
          else None
      | _ -> None)
  | _ -> None

(* The fields of a constructor after its datatype parameters, as de Bruijn
   domains in order, and its target, in normal form: upstream normalises
   the constructor telescope before it computes occurrences, so a field
   [Sel true D] is [D], and solved metavariables are replaced by their
   solutions. [type_] is the closed type to read, as [written] gives it. *)
let telescope e g constructor type_ =
  let info = Session.constructor_of e constructor in
  let rec skip count term =
    if count = 0 then term
    else
      match term with
      | Term.Pi (_, _, body) -> skip (count - 1) body
      | _ -> raise (Term.Internal "constructor parameter telescope")
  in
  let rec each remaining term acc =
    if remaining = 0 then (List.rev acc, term)
    else
      match term with
      | Term.Pi (_, domain, rest) -> each (remaining - 1) rest (domain :: acc)
      | _ -> raise (Term.Internal "constructor field telescope")
  in
  (* A field indexed by a closed record builder over levels cannot hide
     a recursive occurrence in that builder: the definition predates the
     open block and the only arguments are variables. Keep this application
     compact while normalising every other index and the rest of the type. *)
  let compact domain level env =
    match Term.spine_view [] domain with
    | Term.Def head, args when head >= 0 && head < g.first_open -> (
        match Eval.observed e.core (Eval.eval e.core env domain) with
        | Term.VDef (id, spine)
          when head = id
               && List.length args = List.length spine
               && List.exists
                    (function
                      | Term.EApp { Term.operand_raw } -> (
                          match Eval.observed e.core operand_raw with
                          | Term.VCon (_, _ :: _) -> true
                          | _ -> false)
                      | _ -> false)
                    spine ->
            let preserve arg =
              match Term.spine_view [] arg with
              | Term.Def fn, xs when fn >= 0 && fn < g.first_open ->
                  List.for_all (function Term.Var _ -> true | _ -> false) xs
              | _ -> false
            in
            Some
              (List.fold_left
                 (fun fn arg ->
                   Term.tick e.core;
                   Term.App
                     ( fn,
                       if preserve arg then arg
                       else Eval.quote e.core level (Eval.eval e.core env arg)
                     ))
                 (Term.Def head) args)
        | _ -> None)
    | _ -> None
  in
  let rec first level env term =
    match term with
    | Term.Pi (_, domain, body) -> (
        Term.tick e.core;
        let env' = { Term.operand_raw = Term.VRigid (level, []) } :: env in
        if level = info.parameters then
          Option.map
            (fun field ->
              each (info.fields - 1)
                (Eval.quote e.core (level + 1) (Eval.eval e.core env' body))
                [ field ])
            (compact domain level env)
        else
          match Eval.eval e.core env domain with
          | Term.VDef (id, []) when id = Term.level_type ->
              first (level + 1) env' body
          | _ -> None)
    | _ -> None
  in
  (* A final field cannot occur in any later domain. Read every earlier
     field and the target normally with the original variable levels. *)
  let normalize_prefix last field =
    let rec visit i env fields = function
      | Term.Pi (_, _, target) when i = last ->
          let env = { Term.operand_raw = Term.VRigid (i, []) } :: env in
          let result = Eval.eval e.core env target in
          Some (List.rev (field :: fields), Eval.quote e.core (i + 1) result)
      | Term.Pi (_, domain, body) ->
          Term.tick e.core;
          let fields =
            if i < info.parameters then fields
            else Eval.quote e.core i (Eval.eval e.core env domain) :: fields
          in
          let env = { Term.operand_raw = Term.VRigid (i, []) } :: env in
          visit (i + 1) env fields body
      | _ -> None
    in
    visit 0 [] [] type_
  in
  let last () =
    let level = info.parameters + info.fields - 1 in
    let rec find i = function
      | Term.Pi (_, _, body) when i < level -> find (i + 1) body
      | Term.Pi (_, domain, _) ->
          Option.bind
            (built_field e.core g.first_open level domain)
            (normalize_prefix level)
      | _ -> None
    in
    find 0 type_
  in
  let fields =
    match Session.datatype_of e info.datatype with
    | Some { Term.record = true; _ }
      when info.fields > 0
           && e.core.operand_capture = None
           && not (Eval.rewriting_active e.core) -> (
        match first 0 [] type_ with
        | None when info.fields > 1 && e.core.call_inference = Term.Lossy ->
            last ()
        | fields -> fields)
    | _ -> None
  in
  match fields with
  | Some result -> result
  | None ->
      each info.Term.fields
        (skip info.parameters (Eval.quote e.core 0 (Eval.eval e.core [] type_)))
        []

(* The type of the first index of datatype [id]: [Size], [Size< j], or
   something else, as upstream's [isSizeType] tells them apart. *)
let first_index e id (info : Term.datatype) =
  let core = e.Session.core in
  let is name head = Session.builtin e name = Some head in
  let rec first level value =
    match Eval.force core value with
    | Term.VPi (_, domain, _) when level = info.parameters -> (
        match Eval.force core domain with
        | Term.VDef (head, []) when is "SIZE" head -> `Size
        | Term.VDef (head, [ _ ]) when is "SIZELT" head -> `Bounded
        | _ -> `Other)
    | Term.VPi (_, _, closure) ->
        first (level + 1)
          (Eval.instantiate core closure (Term.VRigid (level, [])))
    | _ -> `Other
  in
  if info.indices = 0 then `Other
  else first 0 (Term.global core id).Term.type_value

(* Upstream's [sizeIndex]: a first index of a size type counts as a
   parameter. *)
let size_index e id info =
  match first_index e id info with `Size | `Bounded -> 1 | `Other -> 0

(* The edges from the definition of datatype or record [id]. As upstream
   does, a sized index is a parameter: it occurs in the definition, and the
   first field of each constructor stands for it, unscanned. *)
let scan_datatype e g id (info : Term.datatype) written =
  let at =
    {
      target = node g (id, -1);
      known = guarding e id;
      unresolved = [];
      trail_before = [];
      trail_after = [ In_def_of id ];
      site = -1;
    }
  in
  let parameters = info.parameters in
  let sized = size_index e id info in
  let count = parameters + sized in
  for i = parameters to count - 1 do
    emit e g (node g (id, i)) at
  done;
  for i = count to parameters + info.indices - 1 do
    emit e g (node g (id, i)) (mixed at Is_index)
  done;
  let initial = List.init parameters (fun k -> Argument (parameters - 1 - k)) in
  (* In cubical-compatible modules Agda also checks the generated index
     transport constructor. Its index paths use the datatype's index
     domains as fields, even when no written field mentions a parameter.
     The endpoint applications of the datatype add only the already-known
     index occurrences and a strictly positive recursive occurrence. *)
  (if info.indices > 0 && Options.cubical_compatible e.Session.options then
     let rec indices ctx size type_ =
       if size < parameters + info.indices then (
         Term.tick e.core;
         match Eval.force e.core type_ with
         | Term.VPi (_, domain, closure) ->
             let ctx =
               if size < parameters then ctx
               else (
                 scan e g id ctx size at (Eval.quote e.core size domain);
                 Other :: ctx)
             in
             indices ctx (size + 1)
               (Eval.instantiate e.core closure (Term.VRigid (size, [])))
         | _ -> raise (Term.Internal "datatype index telescope"))
     in
     indices initial 0 (Term.global e.core id).Term.type_value);
  Array.iteri
    (fun ordinal constructor ->
      let at = { at with site = constructor } in
      let fields_at =
        if info.record then at else keep at (Con_arg_type constructor)
      in
      let domains, target =
        telescope e g constructor
          (constructor_type e written ordinal constructor)
      in
      let ctx, size =
        List.fold_left
          (fun (ctx, size) domain ->
            if size < count then (Argument size :: ctx, size + 1)
            else (
              scan e g id ctx size fields_at domain;
              (Other :: ctx, size + 1)))
          (initial, parameters) domains
      in
      match target with
      | Term.App
          ( Term.App (Term.App (Term.App (Term.Def path, _), family), left),
            right )
        when path <> id && Session.builtin e "PATHP" = Some path ->
          (* Path indices are fixed fields or projections and applications
             of earlier parameters to those fields. Their domains were
             scanned above. Inspect both endpoints in that context. *)
          (* A function-valued line introduces a field after its interval.
             Open even a named family before checking this field, just as
             the constructor target check does. *)
          let env =
            List.init size (fun i ->
                { Term.operand_raw = Term.VRigid (size - i - 1, []) })
          in
          let carrier =
            Eval.apply e.core
              (Eval.eval e.core env family)
              (Term.VRigid (size, []))
          in
          (match Eval.force e.core carrier with
          | Term.VPi (_, domain, _) ->
              scan e g id (Other :: ctx) (size + 1) fields_at
                (Eval.quote e.core (size + 1) domain)
          | _ -> ());
          let endpoint = keep at (Con_endpoint constructor) in
          scan e g id ctx size endpoint left;
          scan e g id ctx size endpoint right
      | _ when info.indices > 0 ->
          let _, arguments = Term.spine_view [] target in
          List.iteri
            (fun i index ->
              if i >= count then
                scan e g id ctx size (mixed at (Ind_arg_type constructor)) index)
            arguments
      | _ -> ())
    info.constructors

(* The occurrences a POLARITY pragma declares for postulate [id], after the
   [prefix] arguments of the enclosing context, which upstream's [abstract]
   makes [Mixed]. Upstream warns about polarities beyond the arguments of
   the type and keeps them; no occurrence reads them. *)
let declare_polarities e token id ~prefix occurrences =
  let given = List.length occurrences in
  let arguments = arity e id - prefix in
  if given > arguments then
    Session.warn e token TooManyPolarities
      (string_of_int (given - arguments)
      ^ " too many polarities given in the POLARITY pragma for " ^ name e id);
  Session.Ids.replace e.Session.session.occurrences id
    (Array.append (Array.make prefix Session.Mixed) (Array.of_list occurrences))

let inline_let e id =
  Session.Ids.find_opt e.Session.session.let_values id = Some Session.Inline_let

(* Record the completed datatype [id] in the open mutual group. [token]
   locates its definition and [origins] the type of each constructor for
   diagnostics. A record declared without [inductive] must not be
   recursive. [written] holds each constructor's closed type as elaboration
   produced it, before evaluation unfolded the functions in it, and the
   first global its elaboration created. Upstream keeps that type and
   normalises its fields without unfolding the functions of the block. A
   field that is a [Pi] only after unfolding, and the target, are read
   from the stored type, as upstream's [telView] reduces to expose them. So
   is a field with a local definition other than a simple let, and a
   field that mentions nothing created since the group opened. Keep a
   simple let in the written type so that it unfolds only after the
   functions of the block have become opaque. *)
let complete ?(inductive = true) ?(eta_policy = Session.Fixed_eta)
    ?(written = [||]) e token origins id =
  let info = Option.get (Session.datatype_of e id) in
  let combine ordinal (written, locals) =
    let constructor = info.Term.constructors.(ordinal) in
    (* Only a definition created since the group opened can be one of
       its functions; anything older unfolds in either type. Reading the
       stored domain otherwise saves normalising the written one. *)
    let start = e.Session.positivity_start in
    (* If the only globals since [start] are this datatype and its
       preceding constructors, no let can hide a mutual function.
       Reuse the stored substitution in that case. *)
    let standalone = id = start && locals = id + 1 + ordinal in
    let group = ref false and local = ref false in
    let written_matters term =
      group := false;
      local := false;
      iter_defs
        (fun other ->
          if other >= locals && (standalone || not (inline_let e other)) then
            local := true
          else if other >= start then group := true)
        term;
      !group && not !local
    in
    let rec go remaining written stored =
      if remaining = 0 then stored
      else
        match (written, stored) with
        | Term.Pi (binder, domain, written), Term.Pi (_, stored_domain, stored)
          ->
            let domain =
              if written_matters domain then domain else stored_domain
            in
            Term.Pi (binder, domain, go (remaining - 1) written stored)
        | _ -> stored
    in
    go
      (info.parameters + (Session.constructor_of e constructor).Term.fields)
      written (Term.global e.core constructor).Term.type_
  in
  e.positivity_group <-
    {
      Session.member = id;
      Session.member_token = token;
      Session.origins;
      Session.inductive;
      Session.eta_policy;
      Session.written = Array.mapi combine written;
    }
    :: e.positivity_group

(* Upstream's [sizePolarity] runs after the positivity check. When the
   first index of a datatype is [Size] and every constructor passes its
   check, the index is covariant, and as a side effect its occurrence
   becomes [JustPos] for later groups and those of the later indices are
   forgotten. *)
let sized_occurrences e id (info : Term.datatype) occurrences =
  let parameters = info.parameters in
  if Sizes.active e && first_index e id info = `Size then
    let polarities = Sizes.polarities e id in
    if
      parameters < Array.length polarities
      && polarities.(parameters) = Session.Covariant
    then
      Session.Ids.replace e.Session.session.occurrences id
        (Array.mapi
           (fun i occurrence ->
             if i < parameters then occurrence
             else if i = parameters then Session.Just_pos
             else Session.Mixed)
           occurrences)

let check_group e start group =
  let core = e.Session.core in
  let limit = Term.global_count core in
  let group =
    List.sort (fun a b -> compare a.Session.member b.Session.member) group
  in
  let datatypes = List.map (fun member -> member.Session.member) group in
  let entry id = List.find (fun member -> member.Session.member = id) group in
  (* The functions of the group that can lie on a walk through one of its
     datatypes: those linked to a datatype by mentions in either direction.
     A completed declaration outside the block has already advanced
     [start]. A signature in the block can precede the first datatype
     without mentioning it. Its argument nodes still carry occurrences
     from the datatype back to itself. *)
  let first = List.hd datatypes in
  let window =
    List.filter (analysable e) (List.init (limit - start) (fun k -> start + k))
  in
  let mentioned =
    List.map
      (fun id ->
        let found = ref [] in
        iter_definition e id (iter_defs (fun other -> found := other :: !found));
        (id, !found))
      window
  in
  let candidate = Hashtbl.create 16 in
  List.iter (fun id -> Hashtbl.replace candidate id ()) datatypes;
  List.iter
    (fun (id, found) ->
      (* Module copies and lifted lets may also have been created before
         the first header. Keep them transparent unless they mention a
         definition from that header onwards. *)
      if
        id > first
        || Session.copied_from e.session id < 0
           && not (Session.Ids.mem e.session.let_values id)
        || List.exists (fun other -> other >= first) found
      then Hashtbl.replace candidate id ())
    mentioned;
  let linked = Hashtbl.create 16 in
  let link a b =
    Hashtbl.replace linked a
      (b :: Option.value ~default:[] (Hashtbl.find_opt linked a))
  in
  let mention owner other =
    if other <> owner && Hashtbl.mem candidate other then (
      link owner other;
      link other owner)
  in
  List.iter
    (fun (id, found) ->
      if Hashtbl.mem candidate id then List.iter (mention id) found)
    mentioned;
  List.iter
    (fun id ->
      let { Session.written; _ } = entry id in
      Array.iteri
        (fun ordinal constructor ->
          iter_defs (mention id)
            (constructor_type e written ordinal constructor))
        (Option.get (Session.datatype_of e id)).Term.constructors)
    datatypes;
  let reached = Hashtbl.create 16 in
  let rec visit = function
    | [] -> ()
    | id :: rest ->
        if Hashtbl.mem reached id then visit rest
        else (
          Hashtbl.replace reached id ();
          visit
            (List.rev_append
               (Option.value ~default:[] (Hashtbl.find_opt linked id))
               rest))
  in
  visit datatypes;
  let functions =
    List.filter_map
      (fun id ->
        if Hashtbl.mem reached id then
          Option.map
            (fun (fn, tree) -> (id, fn, tree))
            (analysable_function e id)
        else None)
      window
  in
  let g =
    graph ~first_open:start e
      (datatypes @ List.map (fun (id, _, _) -> id) functions)
  in
  (* Upstream substitutes let values while normalising constructor types
     but leaves mutual functions opaque. Keep the let dependencies in the
     graph so that an alias cannot hide a function of the group. *)
  List.iter
    (fun (id, (fn : Term.function_), _) ->
      if not (inline_let e id) then fn.tree <- None)
    functions;
  Term.withhold_definitions e.Session.core;
  Fun.protect
    ~finally:(fun () ->
      List.iter
        (fun (_, (fn : Term.function_), tree) -> fn.tree <- Some tree)
        functions)
    (fun () ->
      List.iter
        (fun id ->
          scan_datatype e g id
            (Option.get (Session.datatype_of e id))
            (entry id).Session.written)
        datatypes);
  List.iter
    (fun (id, _, tree) -> Positivity_scan.scan_function e g id tree)
    functions;
  (* Simple lets remain on the walks through the group, but their
     argument occurrences are private. Searching backwards from
     each alias would visit every prefix of a chain again. *)
  let function_targets =
    List.fold_left
      (fun targets (id, _, _) ->
        if inline_let e id then targets else (id, arity e id) :: targets)
      [] functions
  in
  let results =
    closure e g
      (List.map
         (fun id ->
           let info = Option.get (Session.datatype_of e id) in
           (id, info.Term.parameters + info.indices))
         datatypes
      @ function_targets)
  in
  List.iter
    (fun (id, occurrences, _) ->
      Session.Ids.replace e.session.occurrences id occurrences;
      Option.iter
        (fun (info : Term.datatype) ->
          info.positive <-
            Array.init info.parameters (fun p ->
                not (not_strictly_positive occurrences.(p)));
          sized_occurrences e id info occurrences)
        (Session.datatype_of e id))
    results;
  let loop id =
    let _, _, loop = List.find (fun (other, _, _) -> other = id) results in
    loop
  in
  (* Agda's [checkStrictlyPositive] reports neither error under
     --no-positivity-check, but still infers eta for recursive records. *)
  let failing id =
    Options.positivity_check e.Session.options
    && not_strictly_positive (loop id)
  in
  match List.find_opt failing datatypes with
  | Some id ->
      let wrong, walk = reason g (node g (id, -1)) in
      let steps = List.map (describe_edge e) walk in
      let text =
        snd (List.hd steps)
        ^ String.concat ""
            (List.map
               (fun (verb, text) -> ", which " ^ verb ^ " " ^ text)
               (List.tl steps))
      in
      (* Point at the constructor type with the occurrence that is not
         strictly positive, or else at the reported definition. *)
      let location =
        if wrong.site < 0 then (entry id).Session.member_token
        else
          let constructor = Session.constructor_of e wrong.site in
          (entry constructor.Term.datatype).Session.origins.(constructor.ordinal)
      in
      Session.fail e location
        (name e id ^ " is not strictly positive, because it occurs " ^ text)
  | None ->
      (* Closure returns the sorted datatypes first. Only an unguarded
         recursive path disables automatic eta. A datatype such as List
         guards a recursive field, but an intervening record does not. *)
      let rec finish members results =
        match (members, results) with
        | [], _ -> ()
        | member :: members, (id, _, loop) :: rest
          when member.Session.member = id ->
            if
              (not member.inductive) && loop <> Session.Unused
              && Options.positivity_check e.Session.options
            then
              Session.fail e member.member_token
                ("Recursive record " ^ name e id
               ^ " needs to be declared as either inductive or coinductive");
            (match member.eta_policy with
            | Session.Fixed_eta -> ()
            | Session.Infer_eta | Session.Infer_eta_with_pattern ->
                let eta = loop = Session.Unused || loop = Session.Guard_pos in
                (Option.get (Session.datatype_of e id)).Term.eta <- eta;
                if (not eta) && member.eta_policy = Session.Infer_eta then
                  Session.Ids.replace e.session.unmatchable id ());
            finish members rest
        | _ -> raise (Term.Internal "positivity results out of order")
      in
      finish group results

(* Check the open group when none of its declarations is open any more, or
   unconditionally with [force] at the end of a file. *)
let close ?(force = false) e =
  if
    force
    || e.Session.pending = [] && e.headers = [] && e.nesting = 0
       && e.positivity_hold = 0
  then (
    let group = e.positivity_group and start = e.positivity_start in
    e.positivity_group <- [];
    e.positivity_start <- Term.global_count e.core;
    if group <> [] then check_group e start group)
