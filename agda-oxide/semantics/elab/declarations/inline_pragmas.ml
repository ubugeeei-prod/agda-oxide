(* INLINE and NOINLINE change which calls termination and positivity inspect.
   Ordinary reduction keeps the same definition. *)

type request = { e : Session.state; token : int; word : string }

let is_inline { word; _ } = word = "INLINE"

let warn_useless { e; token; word } =
  Session.warn e token UselessPragma
    (word
   ^ " directive only works on functions or constructors of records that allow \
      copattern matching")

let refuse_coinductive { e; token; _ } =
  Session.unsupported e token "INLINE on a coinductive constructor"

let mark_function ({ e; _ } as request) id =
  match (Term.global e.core id).definition with
  | Term.Function _ ->
      if is_inline request then Session.Ids.replace e.session.inline id ()
      else Session.Ids.remove e.session.inline id
  | _ -> warn_useless request

let mark_constructor ({ e; _ } as request) id ~eta =
  let { Session.loaded; view; _ } = e.session in
  let mode =
    if not (is_inline request) then Interface.Not_inline
    else if eta then Interface.Inline_eta
    else Interface.Inline_non_eta
  in
  Interface.mark_constructor e.core ~loaded view id mode

(* The direct name and the record's [constructor] alias must mark the
   same constructor, including when NOINLINE cancels a previous mark. *)
let constructor ({ e; token; _ } as request) id =
  let data = (Session.constructor_of e id).datatype in
  if Session.Ids.mem e.session.coinductive data then refuse_coinductive request;
  match Session.datatype_of e data with
  | Some { defined = true; record; eta; _ } ->
      if record && (eta || Session.Ids.mem e.session.unmatchable data) then
        mark_constructor request id ~eta
      else warn_useless request
  | _ -> Session.unsupported e token "an unresolved record constructor"

let builds_coinductive (e : Session.state) id =
  match (Term.global e.core id).definition with
  | Term.Constructor { datatype; _ } ->
      Session.Ids.mem e.session.coinductive datatype
  | _ -> false

let unqualified request ctx name =
  let { e; token; _ } = request in
  match Scope.find e.scope name with
  | None -> Pragma_text.not_in_scope e token name
  | Some { entity = Session.Global { id; _ }; _ } -> mark_function request id
  | Some
      {
        entity = Session.Constructors [ { constructor = id; fixed = None } ];
        _;
      }
    when Context.lookup ctx name < 0 ->
      constructor request id
  (* Agda turns a clause that returns such a constructor into
     copattern clauses, which can make a call guarded. *)
  | Some { entity = Session.Constructors [ { constructor = id; _ } ]; _ }
    when builds_coinductive e id ->
      refuse_coinductive request
  (* Agda decides by the kind of constructor or name. *)
  | Some _ ->
      Session.undecided e token UselessPragma;
      if is_inline request then Session.undecided e token InlineNoExactSplit

(* The keyword [constructor] in a record namespace resolves to the
   constructor itself, even when the record gives it no unqualified name. *)
let record_constructor request name =
  let { e; token; _ } = request in
  let owner =
    match String.split_on_char '.' name with
    | [ owner; "constructor" ] when owner <> "" -> owner
    | _ -> Session.unsupported e token "a nested inline constructor path"
  in
  let scope = Scope.find_module e.scope [ owner ] in
  if Option.fold ~none:false ~some:(fun scope -> scope.Scope.ambiguous) scope
  then Session.unsupported e token "an ambiguous inline record module";
  match Option.bind scope (fun scope -> Scope.find scope "constructor") with
  | Some
      {
        entity = Session.Constructors [ { constructor = id; fixed = None } ];
        _;
      } ->
      constructor request id
  | None -> Session.fail e token ("[NotInScope] Not in scope: " ^ name)
  | Some _ ->
      Session.unsupported e token "an ambiguous inline record constructor"

(* Apply [word], INLINE or NOINLINE, to a name. Return false for a qualified
   name other than that of a record's constructor. *)
let apply e (ctx : Session.ctx) token ~word name =
  let request = { e; token; word } in
  if not (String.contains name '.') then (
    unqualified request ctx name;
    true)
  else if String.ends_with ~suffix:".constructor" name then (
    record_constructor request name;
    true)
  else false
