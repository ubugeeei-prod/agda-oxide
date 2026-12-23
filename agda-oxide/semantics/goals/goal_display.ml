(* Printed terms of an editor check with their names: each printed atom's
   byte range, what it stands for, and where it is declared. *)

type role =
  | Name of Navigation.kind
  | Bound
  | Goal of int
  | Metavariable
  | Sort
  | Literal

type span = {
  first : int;
  last : int;
  role : role;
  site : Navigation.site option;
}

type display = { text : string; spans : span list }

let plain text = { text; spans = [] }

let concat displays =
  let buffer = Buffer.create 64 in
  let spans =
    List.fold_left
      (fun spans display ->
        let offset = Buffer.length buffer in
        Buffer.add_string buffer display.text;
        List.rev_append
          (List.map
             (fun span ->
               {
                 span with
                 first = span.first + offset;
                 last = span.last + offset;
               })
             display.spans)
          spans)
      [] displays
  in
  { text = Buffer.contents buffer; spans = List.rev spans }

(* What names a printed term: the check's navigation, for the kinds and
   declarations of globals, and the goals by metavariable. *)
type context = {
  navigation : Check.navigation option;
  metas : (int, int) Hashtbl.t;
  mutable remaining : int;  (** Bytes of text left to print. *)
}

(* The kind of a global from its definition alone, when the check recorded
   no navigation. *)
let definition_kind core id =
  match (Term.global core id).Term.definition with
  | Term.Axiom -> Navigation.Postulate
  | Term.Function _ -> Navigation.Function
  | Term.Datatype { Term.record = true; _ } -> Navigation.Record
  | Term.Datatype _ -> Navigation.Datatype
  | Term.Constructor _ -> Navigation.Constructor
  | Term.Primitive _ -> Navigation.Primitive

let meta_name context meta =
  Option.map
    (fun number -> "?" ^ string_of_int number)
    (Hashtbl.find_opt context.metas meta)

(* Print a term over [names], newest first, with Agda's display of
   arguments, or with hidden ones in braces. [atom] receives every printed
   atom in order with the names in scope there. *)
let print ?(braced = false) ?(atom = fun _ _ -> ()) context core names term =
  if context.remaining <= 0 then plain "…"
  else
    let global id =
      match
        Option.bind context.navigation (fun recorded ->
            Check.navigation_global recorded id)
      with
      | Some (kind, site) -> (Name kind, site)
      | None -> (Name (definition_kind core id), None)
    in
    let spans = ref [] in
    let mark first last printed names =
      atom printed names;
      let role, site =
        match printed with
        | Print.Atom.Global id -> global id
        | Print.Atom.Variable _ -> (Bound, None)
        | Print.Atom.Metavariable meta -> (
            match Hashtbl.find_opt context.metas meta with
            | Some number -> (Goal number, None)
            | None -> (Metavariable, None))
        | Print.Atom.Literal -> (Literal, None)
        | Print.Atom.Sort -> (Sort, None)
      in
      spans := { first; last; role; site } :: !spans
    in
    let text =
      Print.print ~meta_name:(meta_name context)
        ~arguments:
          (if braced then Print.Arguments.Braced else Print.Arguments.Visible)
        ~mark core names term
    in
    context.remaining <- context.remaining - String.length text;
    { text; spans = List.rev !spans }

(* The names a goal's context is shown with, newest first. A variable that
   the clause does not bind, such as an inserted hidden argument, takes the
   name of its binder, as Agda shows it, made distinct from the others. *)
let shown_names (ctx : Context.t) =
  let written = List.filter (fun name -> name <> "") ctx.names in
  List.fold_left2
    (fun shown name (binder : Term.binder) ->
      let base = binder.Term.name in
      (if name <> "" then name
       else if base = "" || base = "_" then "_"
       else Forms.fresh (written @ shown) base)
      :: shown)
    [] (List.rev ctx.names) (List.rev ctx.binders)

(* Displaying is an extra of the editor. Where evaluation fails or exceeds
   its budget, something simpler is shown. *)
let is_failure = function
  | Term.Resource_exhausted _ | Term.Internal _ | Invalid_argument _ | Not_found
  | Failure _ | Stack_overflow ->
      true
  | _ -> false

let attempt ~otherwise compute =
  match compute () with
  | result -> result
  | exception error when is_failure error -> otherwise

(* Read a value back and print it. Only the reading may fail. *)
let show ~print core ~level names value =
  match Eval.quote core level value with
  | term -> print names term
  | exception error when is_failure error -> plain "…"

(* Print with the checker's state after the check, within a step allowance of
   its own, and restore its counters. *)
let with_own_steps (core : Term.t) body =
  let fuel = core.fuel and depth = core.depth in
  core.fuel <- 1_000_000;
  Fun.protect body ~finally:(fun () ->
      core.fuel <- fuel;
      core.depth <- depth)
