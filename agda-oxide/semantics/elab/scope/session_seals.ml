include Session_types

(* Abstract and opaque definitions. Outside the scope that may unfold it, a
   sealed function withholds its case tree and a sealed record its
   eta-equality. Switching scopes discloses and withholds them, so evaluation
   and conversion need not ask. *)

let concrete = { abstract = false; block = -1; everything = false }

let within ~module_ qualifier =
  let length = String.length module_ in
  String.equal qualifier module_
  || String.length qualifier > length
     && String.starts_with ~prefix:module_ qualifier
     && qualifier.[length] = '.'

let shows e (seal : seal) =
  let unfolding = e.unfolding in
  match seal.owner with
  | Non_terminating -> false
  | _ when unfolding.everything -> true
  | Abstract_in { file; module_ } ->
      unfolding.abstract && String.equal file e.path
      && within ~module_ e.qualifier
  | Opaque_in block -> (
      unfolding.block >= 0
      &&
      match Ids.find_opt e.session.unfoldings unfolding.block with
      | Some blocks -> List.mem block blocks
      | None -> false)

let withhold e id (seal : seal) =
  let global = Term.global e.core id in
  if not global.Term.sealed then (
    (match global.definition with
    | Term.Function fn ->
        Ids.replace e.session.seals id { seal with withheld = fn.Term.tree };
        fn.tree <- None
    | Term.Datatype info ->
        Ids.replace e.session.seals id { seal with eta = info.Term.eta };
        info.eta <- false
    | _ -> ());
    Term.withhold_definitions e.core;
    Term.drop_kept_constants e.core id;
    global.sealed <- true)

let disclose e id (seal : seal) =
  let global = Term.global e.core id in
  if global.Term.sealed then (
    (match global.definition with
    | Term.Function fn -> fn.Term.tree <- seal.withheld
    | Term.Datatype info -> info.Term.eta <- seal.eta
    | _ -> ());
    Ids.replace e.session.seals id { seal with withheld = None };
    Term.drop_kept_constants e.core id;
    global.sealed <- false)

(* Withhold what the current scope may not see. *)
let conceal e =
  let session = e.session in
  if session.shown <> [] then
    session.shown <-
      List.filter
        (fun id ->
          match Ids.find_opt session.seals id with
          | None -> false
          | Some seal ->
              shows e seal
              ||
              (withhold e id seal;
               false))
        session.shown

(* Make the sealed definitions agree with the current scope. *)
let reveal e =
  conceal e;
  let unfolding = e.unfolding in
  if unfolding.abstract || unfolding.block >= 0 || unfolding.everything then
    let session = e.session in
    let found =
      Ids.fold
        (fun id seal found ->
          if (Term.global e.core id).Term.sealed && shows e seal then
            (id, seal) :: found
          else found)
        session.seals []
    in
    List.iter
      (fun (id, seal) ->
        disclose e id seal;
        session.shown <- id :: session.shown)
      found

let with_unfolding e unfolding f =
  let outer = e.unfolding in
  if outer = unfolding then f ()
  else (
    e.unfolding <- unfolding;
    reveal e;
    Fun.protect
      ~finally:(fun () ->
        e.unfolding <- outer;
        reveal e)
      f)

(* A new definition is sealed as its block says. It starts out visible, and
   the next change of scope withholds it where it is not. *)
let seal e id =
  let owner =
    match e.sealing with
    | Transparent -> None
    | Sealing_abstract ->
        Some (Abstract_in { file = e.path; module_ = e.qualifier })
    | Sealing_opaque block -> Some (Opaque_in block)
  in
  match owner with
  | None -> ()
  | Some owner ->
      Ids.replace e.session.seals id { owner; withheld = None; eta = false };
      e.session.shown <- id :: e.session.shown
