type visibility = Explicit | Implicit | Instance

type t =
  | Name of string
  | Apply of t * t list
  | Lambda of visibility * string * t
  | Absurd_lambda of visibility
  | Record of (string * t) list
  | Natural of int

let rec size = function
  | Name _ | Absurd_lambda _ | Natural _ -> 1
  | Apply (head, arguments) ->
      List.fold_left
        (fun total argument -> total + size argument)
        (size head) arguments
  | Lambda (_, _, body) -> 1 + size body
  | Record fields ->
      List.fold_left (fun total (_, value) -> total + size value) 1 fields

let rec atomic = function
  | Name _ | Record _ | Natural _ -> true
  | Apply (head, []) -> atomic head
  | Apply _ | Lambda _ | Absurd_lambda _ -> false

exception Too_long

let render ?(limit = 64 * 1024) candidate =
  let build = Build.create ~initial_capacity:(min 64 limit) ~limit in
  let append text =
    if String.length text > limit - Build.length build then raise Too_long;
    Build.append build text
  in
  let binder visibility name =
    match visibility with
    | Explicit -> append name
    | Implicit ->
        append "{";
        append name;
        append "}"
    | Instance ->
        append "⦃ ";
        append name;
        append " ⦄"
  in
  let rec expression = function
    | Name name -> append name
    | Natural value -> append (string_of_int value)
    | Apply (head, []) -> expression head
    | Apply (head, arguments) ->
        argument head;
        List.iter
          (fun value ->
            append " ";
            argument value)
          arguments
    | Lambda (visibility, name, body) ->
        append "λ ";
        binder visibility name;
        lambdas body
    | Absurd_lambda visibility -> (
        match visibility with
        | Explicit -> append "λ ()"
        | Implicit -> append "λ {}"
        | Instance -> append "λ ⦃⦄")
    | Record fields ->
        append "record {";
        List.iteri
          (fun index (field, value) ->
            append (if index = 0 then " " else " ; ");
            append field;
            append " = ";
            expression value)
          fields;
        append " }"
  (* Further binders of the same lambda, then its body. *)
  and lambdas = function
    | Lambda (visibility, name, body) ->
        append " ";
        binder visibility name;
        lambdas body
    | body ->
        append " → ";
        expression body
  and argument value =
    if atomic value then expression value
    else (
      append "(";
      expression value;
      append ")")
  in
  expression candidate;
  Build.contents build
