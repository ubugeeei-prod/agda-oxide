(* Consecutive clauses that differ only in their trailing face constraints,
   such as [f i (i = i0) = a] and [f i (i = i1) = b], define one system:
   [f i = λ { (i = i0) → a ; (i = i1) → b }]. Their common patterns must be
   written alike, and they must have no auxiliary declarations. *)

type face_clause = {
  common : Parse.expr list;  (** the function and its shared patterns *)
  faces : Parse.expr list;
  clause : Parse.clause;
}

let is_face (atom : Parse.expr) =
  match atom.form with
  | Parse.Paren { form = Parse.Equal _; _ } -> true
  | _ -> false

let has_only_a_body (clause : Parse.clause) =
  clause.with_patterns = [] && clause.rewrites = [] && clause.using_ = []
  && clause.withs = [] && clause.where_ = None && clause.rhs <> None

let rec split_at_face = function
  | atom :: rest when not (is_face atom) ->
      let common, faces = split_at_face rest in
      (atom :: common, faces)
  | faces -> ([], faces)

let face_clause (clause : Parse.clause) =
  match clause.lhs.form with
  | Parse.Raw_app atoms when has_only_a_body clause -> (
      match split_at_face atoms with
      | (_ :: _ as common), (_ :: _ as faces) when List.for_all is_face faces ->
          Some { common; faces; clause }
      | _ -> None)
  | _ -> None

let spelling e (atoms : Parse.expr list) =
  List.concat_map
    (fun (atom : Parse.expr) ->
      List.init
        (atom.last - atom.first + 1)
        (fun offset -> Session.text e (atom.first + offset)))
    atoms

(* The leading clauses whose common patterns are [written], and the rest. *)
let rec take_alternatives e written = function
  | (_, clause) :: rest as clauses -> (
      match face_clause clause with
      | Some alternative
        when List.equal String.equal (spelling e alternative.common) written ->
          let alternatives, remaining = take_alternatives e written rest in
          (alternative :: alternatives, remaining)
      | _ -> ([], clauses))
  | [] -> ([], [])

(* The clause [common = λ { faces → body ; … }]. *)
let merge first alternatives =
  let { common; faces; clause } = first in
  let head = List.hd common in
  let last = List.nth common (List.length common - 1) in
  let branch { faces; clause; _ } =
    { Parse.patterns = faces; body = clause.rhs; local_where = None }
  in
  let system : Parse.expr =
    {
      first = (List.hd faces).first;
      last = clause.lhs.last;
      form = Parse.Ext_lambda (None, List.map branch (first :: alternatives));
    }
  in
  let lhs : Parse.expr =
    { first = head.first; last = last.last; form = Parse.Raw_app common }
  in
  { clause with lhs; rhs = Some system }

let rec join e = function
  | [] -> []
  | ((token, clause) as entry) :: rest -> (
      match face_clause clause with
      | None -> entry :: join e rest
      | Some first ->
          let alternatives, remaining =
            take_alternatives e (spelling e first.common) rest
          in
          (token, merge first alternatives) :: join e remaining)
