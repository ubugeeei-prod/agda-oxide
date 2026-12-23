type visibility = Explicit | Implicit | Instance

type t =
  | Name of string
  | Apply of t * t list
  | Lambda of visibility * string * t
  | Absurd_lambda of visibility
  | Record of (string * t) list
  | Natural of int
  | Pi of visibility * string option * t * t

let rec size = function
  | Name _ | Absurd_lambda _ | Natural _ -> 1
  | Apply (head, arguments) ->
      List.fold_left
        (fun total argument -> total + size argument)
        (size head) arguments
  | Lambda (_, _, body) -> 1 + size body
  | Pi (_, _, domain, codomain) -> 1 + size domain + size codomain
  | Record fields ->
      List.fold_left (fun total (_, value) -> total + size value) 1 fields

let rec atomic = function
  | Name _ | Record _ | Natural _ -> true
  | Apply (head, []) -> atomic head
  | Apply _ | Lambda _ | Absurd_lambda _ | Pi _ -> false

(* The name parts of an unqualified operator with [holes] holes, such as
   [""; "∷"; ""] for [_∷_] with two. *)
let operator name holes =
  if String.contains name '.' || not (String.contains name '_') then None
  else
    let parts = String.split_on_char '_' name in
    if
      List.length parts - 1 = holes
      && List.exists (fun part -> part <> "") parts
    then Some parts
    else None

let rec mentions name = function
  | Name other -> String.equal name other
  | Natural _ | Absurd_lambda _ -> false
  | Apply (head, arguments) ->
      mentions name head || List.exists (mentions name) arguments
  | Lambda (_, _, body) -> mentions name body
  | Pi (_, _, domain, codomain) ->
      mentions name domain || mentions name codomain
  | Record fields -> List.exists (fun (_, value) -> mentions name value) fields

let rec split_last = function
  | [] -> None
  | [ last ] -> Some ([], last)
  | first :: rest ->
      Option.map (fun (init, last) -> (first :: init, last)) (split_last rest)

(* Also drops empty applications and flattens nested ones, so that
   [λ x → f x] contracts whatever way the body was built. *)
let rec eta = function
  | Lambda (visibility, name, body) -> (
      let body = eta body in
      match (visibility, body) with
      | Explicit, Apply (head, arguments) -> (
          match split_last arguments with
          | Some (init, Name last)
            when String.equal last name
                 && (not (mentions name head))
                 && not (List.exists (mentions name) init) ->
              if init = [] then head else Apply (head, init)
          | _ -> Lambda (visibility, name, body))
      | _ -> Lambda (visibility, name, body))
  | Apply (head, []) -> eta head
  | Apply (head, arguments) -> (
      match (eta head, List.map eta arguments) with
      | Apply (inner, first), arguments -> Apply (inner, first @ arguments)
      | head, arguments -> Apply (head, arguments))
  | Record fields ->
      Record (List.map (fun (field, value) -> (field, eta value)) fields)
  | Pi (visibility, name, domain, codomain) ->
      Pi (visibility, name, eta domain, eta codomain)
  | (Name _ | Natural _ | Absurd_lambda _) as expr -> expr

exception Too_long

type writer = { build : Build.t; limit : int }

let append writer text =
  if String.length text > writer.limit - Build.length writer.build then
    raise Too_long;
  Build.append writer.build text

let enclosed writer (opening, closing) emit =
  append writer opening;
  emit ();
  append writer closing

let parentheses = ("(", ")")

let hidden_brackets = function
  | Explicit -> None
  | Implicit -> Some ("{", "}")
  | Instance -> Some ("⦃ ", " ⦄")

let binder writer visibility name =
  match hidden_brackets visibility with
  | None -> append writer name
  | Some brackets -> enclosed writer brackets (fun () -> append writer name)

let rec expression writer = function
  | Name name -> append writer name
  | Natural value -> append writer (string_of_int value)
  | Apply (head, []) -> expression writer head
  | Apply (Name name, arguments) -> (
      match operator name (List.length arguments) with
      | Some parts -> mixfix writer parts arguments
      | None -> application writer (Name name) arguments)
  | Apply (head, arguments) -> application writer head arguments
  | Lambda (visibility, name, body) ->
      append writer "λ ";
      binder writer visibility name;
      lambdas writer body
  | Absurd_lambda Explicit -> append writer "λ ()"
  | Absurd_lambda Implicit -> append writer "λ {}"
  | Absurd_lambda Instance -> append writer "λ ⦃⦄"
  | Record fields ->
      append writer "record {";
      List.iteri
        (fun index (field, value) ->
          append writer (if index = 0 then " " else " ; ");
          append writer field;
          append writer " = ";
          expression writer value)
        fields;
      append writer " }"
  | Pi (visibility, name, domain, codomain) ->
      pi_domain writer visibility name domain;
      append writer " → ";
      expression writer codomain

and pi_domain writer visibility name domain =
  match (visibility, name, domain) with
  | Explicit, None, (Pi _ | Lambda _ | Absurd_lambda _) ->
      enclosed writer parentheses (fun () -> expression writer domain)
  | Explicit, None, _ -> expression writer domain
  | _ ->
      enclosed writer
        (Option.value (hidden_brackets visibility) ~default:parentheses)
        (fun () ->
          append writer (Option.value name ~default:"_");
          append writer " : ";
          expression writer domain)

and application writer head arguments =
  argument writer head;
  List.iter
    (fun value ->
      append writer " ";
      argument writer value)
    arguments

(* An operator's name parts and its arguments in turn, separated by spaces. *)
and mixfix writer parts arguments =
  let started = ref false in
  let token emit =
    if !started then append writer " ";
    started := true;
    emit ()
  in
  let name_part part =
    if part <> "" then token (fun () -> append writer part)
  in
  let rec interleave parts arguments =
    match (parts, arguments) with
    | part :: parts, value :: rest ->
        name_part part;
        token (fun () -> hole writer value);
        interleave parts rest
    | [ part ], [] -> name_part part
    | _ -> ()
  in
  interleave parts arguments

(* Further binders of the same lambda, then its body. *)
and lambdas writer = function
  | Lambda (visibility, name, body) ->
      append writer " ";
      binder writer visibility name;
      lambdas writer body
  | body ->
      append writer " → ";
      expression writer body

(* An operator's hole: an application binds tighter than any operator. *)
and hole writer = function
  | Apply (Name name, (_ :: _ as arguments)) as value
    when operator name (List.length arguments) = None ->
      expression writer value
  | value -> argument writer value

and argument writer value =
  if atomic value then expression writer value
  else enclosed writer parentheses (fun () -> expression writer value)

let render ?(limit = 64 * 1024) candidate =
  let build = Build.create ~initial_capacity:(min 64 limit) ~limit in
  expression { build; limit } candidate;
  Build.contents build
