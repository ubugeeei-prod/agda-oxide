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
module Links = Positivity_links
module Telescope = Positivity_telescope

let scan, emit = Positivity_scan.(scan, emit)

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

let variable level = Term.VRigid (level, [])

(* In cubical-compatible modules Agda also checks the generated index
   transport constructor. Its index paths use the datatype's index
   domains as fields, even when no written field mentions a parameter.
   The endpoint applications of the datatype add only the already-known
   index occurrences and a strictly positive recursive occurrence. *)
let scan_index_transport e g id (info : Term.datatype) ctx at =
  let rec indices ctx size type_ =
    if size < info.parameters + info.indices then (
      Term.tick e.Session.core;
      match Eval.force e.core type_ with
      | Term.VPi (_, domain, closure) ->
          let ctx =
            if size < info.parameters then ctx
            else (
              scan e g id ctx size at
                (Telescope.read e ~first_open:g.first_open size domain);
              Other :: ctx)
          in
          indices ctx (size + 1)
            (Eval.instantiate e.core closure (variable size))
      | _ -> raise (Term.Internal "datatype index telescope"))
  in
  indices ctx 0 (Term.global e.core id).Term.type_value

(* The endpoints of a path constructor between [left] and [right]. Path
   indices are fixed fields or projections and applications of earlier
   parameters to those fields. Their domains were scanned already. *)
let scan_path e g id ctx size ~fields_at ~endpoint family left right =
  (* A function-valued line introduces a field after its interval.
     Open even a named family before checking this field, just as
     the constructor target check does. *)
  let env =
    List.init size (fun i -> { Term.operand_raw = variable (size - i - 1) })
  in
  let family = Eval.eval e.Session.core env family in
  (match Eval.force e.core (Eval.apply e.core family (variable size)) with
  | Term.VPi (_, domain, _) ->
      scan e g id (Other :: ctx) (size + 1) fields_at
        (Telescope.read e ~first_open:g.first_open (size + 1) domain)
  | _ -> ());
  scan e g id ctx size endpoint left;
  scan e g id ctx size endpoint right

(* The edges from a constructor. The first [bound] arguments of the datatype
   are parameters, and [ctx] holds those that the constructor quantifies
   over. *)
let scan_constructor e g id (info : Term.datatype) written ~bound ctx at ordinal
    constructor =
  let at = { at with site = constructor } in
  let fields_at =
    if info.record then at else keep at (Con_arg_type constructor)
  in
  let domains, target =
    Telescope.telescope e ~first_open:g.first_open constructor
      (constructor_type e written ordinal constructor)
  in
  let scan_field (ctx, size) domain =
    if size < bound then (Argument size :: ctx, size + 1)
    else (
      scan e g id ctx size fields_at domain;
      (Other :: ctx, size + 1))
  in
  let ctx, size = List.fold_left scan_field (ctx, info.parameters) domains in
  match target with
  | Term.App
      (Term.App (Term.App (Term.App (Term.Def path, _), family), left), right)
    when path <> id && Session.builtin e "PATHP" = Some path ->
      let endpoint = keep at (Con_endpoint constructor) in
      scan_path e g id ctx size ~fields_at ~endpoint family left right
  | _ when info.indices > 0 ->
      let at = mixed at (Ind_arg_type constructor) in
      let _, arguments = Term.spine_view [] target in
      List.iteri
        (fun i index -> if i >= bound then scan e g id ctx size at index)
        arguments
  | _ -> ()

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
  let bound = parameters + size_index e id info in
  for i = parameters to bound - 1 do
    emit e g (node g (id, i)) at
  done;
  for i = bound to parameters + info.indices - 1 do
    emit e g (node g (id, i)) (mixed at Is_index)
  done;
  let ctx = List.init parameters (fun k -> Argument (parameters - 1 - k)) in
  if info.indices > 0 && Options.cubical_compatible e.Session.options then
    scan_index_transport e g id info ctx at;
  Array.iteri
    (scan_constructor e g id info written ~bound ctx at)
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

(* The type to scan for a constructor of [id], from its [written] type and the
   first global that its elaboration created, [locals]. Upstream keeps the
   written type and normalises its fields without unfolding the functions of
   the block. A field that is a [Pi] only after unfolding, and the target, are
   read from the stored type, as upstream's [telView] reduces to expose them.
   So is a field with a local definition other than a simple let, and a
   field that mentions nothing created since the group opened. Keep a
   simple let in the written type so that it unfolds only after the
   functions of the block have become opaque. *)
let scanned_type e id (info : Term.datatype) ordinal (written, locals) =
  let constructor = info.constructors.(ordinal) in
  (* Only a definition created since the group opened can be one of
     its functions; anything older unfolds in either type. Reading the
     stored domain otherwise saves normalising the written one. *)
  let start = e.Session.positivity_start in
  (* If the only globals since [start] are this datatype and its
     preceding constructors, no let can hide a mutual function.
     Reuse the stored substitution in that case. *)
  let is_standalone = id = start && locals = id + 1 + ordinal in
  let keeps_written term =
    let mentions_group = ref false and mentions_local = ref false in
    iter_defs
      (fun other ->
        if other >= locals && (is_standalone || not (inline_let e other)) then
          mentions_local := true
        else if other >= start then mentions_group := true)
      term;
    !mentions_group && not !mentions_local
  in
  let rec combine remaining written stored =
    match (written, stored) with
    | _ when remaining = 0 -> stored
    | Term.Pi (binder, domain, written), Term.Pi (_, stored_domain, stored) ->
        let domain = if keeps_written domain then domain else stored_domain in
        Term.Pi (binder, domain, combine (remaining - 1) written stored)
    | _ -> stored
  in
  combine
    (info.parameters + (Session.constructor_of e constructor).Term.fields)
    written (Term.global e.core constructor).Term.type_

(* Record the completed datatype [id] in the open mutual group. [token]
   locates its definition and [origins] the type of each constructor for
   diagnostics. A record declared without [inductive] must not be
   recursive. [written] holds each constructor's closed type as elaboration
   produced it, before evaluation unfolded the functions in it, and the
   first global its elaboration created. *)
let complete ?(inductive = true) ?(eta_policy = Session.Fixed_eta)
    ?(written = [||]) e token origins id =
  let info = Option.get (Session.datatype_of e id) in
  let member =
    {
      Session.member = id;
      Session.member_token = token;
      Session.origins;
      Session.inductive;
      Session.eta_policy;
      Session.written = Array.mapi (scanned_type e id info) written;
    }
  in
  e.positivity_group <- member :: e.positivity_group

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

(* Scan the definitions of a group into its occurrence graph. Upstream
   substitutes let values while normalising constructor types
   but leaves mutual functions opaque. Keep the let dependencies in the
   graph so that an alias cannot hide a function of the group. *)
let scan_group e start (members : Session.positivity_member list) functions =
  let g =
    graph ~first_open:start e
      (List.map (fun member -> member.Session.member) members
      @ List.map (fun (id, _, _) -> id) functions)
  in
  let scan_member { Session.member = id; written; _ } =
    scan_datatype e g id (Option.get (Session.datatype_of e id)) written
  in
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
    (fun () -> List.iter scan_member members);
  List.iter
    (fun (id, _, tree) -> Positivity_scan.scan_function e g id tree)
    functions;
  g

(* How each member and function of the group occurs in itself and uses its
   arguments. The members come first, in order. Simple lets remain on the
   walks through the group, but their argument occurrences are private.
   Searching backwards from each alias would visit every prefix of a chain
   again. *)
let group_occurrences e g (members : Session.positivity_member list) functions =
  let function_targets =
    List.fold_left
      (fun targets (id, _, _) ->
        if inline_let e id then targets else (id, arity e id) :: targets)
      [] functions
  in
  let member_target { Session.member = id; _ } =
    let info = Option.get (Session.datatype_of e id) in
    (id, info.Term.parameters + info.indices)
  in
  closure e g (List.map member_target members @ function_targets)

let record_occurrences e (id, occurrences, _) =
  Session.Ids.replace e.Session.session.occurrences id occurrences;
  match Session.datatype_of e id with
  | None -> ()
  | Some info ->
      info.positive <-
        Array.init info.parameters (fun p ->
            not (not_strictly_positive occurrences.(p)));
      sized_occurrences e id info occurrences

(* Report the occurrence that makes the datatype [id] not strictly positive.
   Point at the constructor type that holds it, or else at the reported
   definition. *)
let refuse e g (members : Session.positivity_member list) id =
  let member_of id =
    List.find (fun member -> member.Session.member = id) members
  in
  let wrong, walk = reason g (node g (id, -1)) in
  let steps = List.map (describe_edge e) walk in
  let text =
    snd (List.hd steps)
    ^ String.concat ""
        (List.map
           (fun (verb, text) -> ", which " ^ verb ^ " " ^ text)
           (List.tl steps))
  in
  let location =
    if wrong.site < 0 then (member_of id).member_token
    else
      let constructor = Session.constructor_of e wrong.site in
      (member_of constructor.datatype).origins.(constructor.ordinal)
  in
  Session.fail e location
    (name e id ^ " is not strictly positive, because it occurs " ^ text)

(* Settle whether a member that occurs in itself as [loop] has eta. Only an
   unguarded recursive path disables automatic eta. A datatype such as List
   guards a recursive field, but an intervening record does not. *)
let settle_eta e ~enforced (member : Session.positivity_member) loop =
  let id = member.member in
  if (not member.inductive) && loop <> Session.Unused && enforced then
    Session.fail e member.member_token
      ("Recursive record " ^ name e id
     ^ " needs to be declared as either inductive or coinductive");
  match member.eta_policy with
  | Session.Fixed_eta -> ()
  | Session.Infer_eta | Session.Infer_eta_with_pattern ->
      let eta = loop = Session.Unused || loop = Session.Guard_pos in
      (Option.get (Session.datatype_of e id)).Term.eta <- eta;
      if (not eta) && member.eta_policy = Session.Infer_eta then
        Session.Ids.replace e.session.unmatchable id ()

(* Each member with how it occurs in itself. The results of the members come
   first, in order. *)
let rec member_loops members results =
  match (members, results) with
  | [], _ -> []
  | member :: members, (id, _, loop) :: results when member.Session.member = id
    ->
      (member, loop) :: member_loops members results
  | _ -> raise (Term.Internal "positivity results out of order")

let check_group e ~exempt start group =
  let members =
    List.sort (fun a b -> compare a.Session.member b.Session.member) group
  in
  let functions = Links.linked_functions e start members in
  let g = scan_group e start members functions in
  let results = group_occurrences e g members functions in
  List.iter (record_occurrences e) results;
  let loops = member_loops members results in
  (* Agda's [checkStrictlyPositive] reports neither error under
     --no-positivity-check or a NO_POSITIVITY_CHECK pragma in the mutual
     block, but still infers eta for recursive records. *)
  let enforced = Options.positivity_check e.Session.options && not exempt in
  if enforced then
    List.iter
      (fun (member, loop) ->
        if not_strictly_positive loop then
          refuse e g members member.Session.member)
      loops;
  List.iter (fun (member, loop) -> settle_eta e ~enforced member loop) loops

(* Check the open group when none of its declarations is open any more, or
   unconditionally with [force] at the end of a file. *)
let close ?(force = false) e =
  if
    force
    || e.Session.pending = [] && e.headers = [] && e.nesting = 0
       && e.positivity_hold = 0
  then (
    let group = e.positivity_group and start = e.positivity_start in
    let exempt = e.positivity_exempt in
    e.positivity_exempt <- false;
    e.positivity_group <- [];
    e.positivity_start <- Term.global_count e.core;
    if group <> [] then check_group e ~exempt start group)
