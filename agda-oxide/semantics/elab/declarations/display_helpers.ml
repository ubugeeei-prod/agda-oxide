(* A primitive or function displayed through the owner of a nested
   helper, e.g. [compose _ (fill.system i u) = fill i u]. Variables
   in the left patterns may recur. Check their use as a set since
   display forms describe printing, not linear function clauses. *)

module Reader = Display_reader
module Targets = Display_targets

let require = Reader.require

type reader = { e : Session.state; c : Reader.cursor }

let name { e; c } =
  let name = Reader.name c in
  require (Reader.is_bare name && Scope.notations e.scope name = []);
  name

type reference = {
  owner : string;
  spelling : string;  (** the owner itself, or a member of it *)
  id : int;
}

let reference ({ e; c } as reader) =
  let first = c.index in
  let owner = name reader in
  if not (Reader.skip_if c Lex.Dot) then
    { owner; spelling = owner; id = Targets.global e.scope owner }
  else (
    require (c.index = first + 2);
    let member = name reader in
    {
      owner;
      spelling = owner ^ "." ^ member;
      id = Targets.global (Targets.owner_scope e owner) member;
    })

(* A variable or an underscore, added to the variables before it. *)
let atom ({ e; c } as reader) variables =
  if Reader.skip_if c Lex.Underscore then variables
  else
    let variable = name reader in
    match Scope.find e.scope variable with
    | None | Some { entity = Session.Generalizable _; _ } ->
        variable :: variables
    | _ -> raise Reader.Unsupported

let hidden { c; _ } read variables =
  Reader.skip c Lex.Left_brace;
  let variables = read variables in
  Reader.skip c Lex.Right_brace;
  variables

let rec arguments reader ~limit variables =
  match Reader.kind reader.c with
  | Lex.Name | Lex.Underscore ->
      require (limit > 0);
      arguments reader ~limit:(limit - 1) (atom reader variables)
  | _ -> variables

(* A member with clauses, whose owner is returned. *)
let helper ({ e; _ } as reader) =
  let { owner; spelling; id } = reference reader in
  require (owner <> spelling && Targets.has_clauses e id);
  owner

(* The patterns up to the equals sign: the owners of the helpers among them,
   and their variables. *)
let rec patterns ({ c; _ } as reader) ~limit owners variables =
  require (limit > 0);
  let next = patterns reader ~limit:(limit - 1) in
  match Reader.kind c with
  | Lex.Equals -> (owners, variables)
  | Lex.Left_brace -> next owners (hidden reader (atom reader) variables)
  | Lex.Left_paren ->
      let owner, variables =
        Reader.in_parentheses c (fun () ->
            let owner = helper reader in
            (owner, arguments reader ~limit:8 variables))
      in
      next (owner :: owners) variables
  | _ -> next owners (atom reader variables)

(* The family argument of a transport can be built by nested
   interval operations. Resolve each operation, and distinguish a
   fixed endpoint by identity from a display variable. *)
let transport_patterns ({ e; c } as reader) (endpoints : Term.interval_names) =
  let rec family depth =
    match Reader.kind c with
    | Lex.Name -> atom reader []
    | Lex.Left_paren when depth > 0 ->
        Reader.in_parentheses c (fun () ->
            ignore (helper reader);
            arguments reader ~limit:4 (family (depth - 1)))
    | _ -> raise Reader.Unsupported
  in
  let variables = family 2 in
  (if not (Reader.skip_if c Lex.Underscore) then
     let id = Targets.global e.scope (name reader) in
     require (id = endpoints.zero || id = endpoints.one));
  variables

let rec right_side ({ c; _ } as reader) ~limit variables =
  let read variables = name reader :: variables in
  match Reader.kind c with
  | Lex.End -> variables
  | kind ->
      require (limit > 0);
      let variables =
        if kind = Lex.Left_brace then hidden reader read variables
        else read variables
      in
      right_side reader ~limit:(limit - 1) variables

let check (e : Session.state) body =
  Reader.accepts @@ fun () ->
  let c = Reader.start body in
  let reader = { e; c } in
  let source = (reference reader).id in
  let is_displayed_through, variables =
    match (Term.global e.core source).definition with
    | Term.Function { tree = Some _; _ }
    | Term.Primitive (Term.Kan (Term.Homogeneous_composition, _)) ->
        let owners, variables = patterns reader ~limit:9 [] [] in
        ((fun target -> List.mem target.owner owners), variables)
    | Term.Primitive (Term.Kan (Term.Transport, names)) ->
        let variables = transport_patterns reader names.endpoints in
        ((fun target -> String.equal target.owner target.spelling), variables)
    | _ -> raise Reader.Unsupported
  in
  Reader.equals c;
  let target = reference reader in
  require (is_displayed_through target);
  require
    (Targets.is_application_target ~owner:target.owner e target.spelling
       target.id);
  let used = right_side reader ~limit:8 [] in
  used <> []
  && List.sort_uniq String.compare used
     = List.sort_uniq String.compare variables
  && Targets.add e source target.id
