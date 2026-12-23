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

(* Also drops empty applications and flattens nested ones, so that
   [λ x → f x] contracts whatever way the body was built. *)
let rec eta = function
  | Lambda (visibility, name, body) -> (
      let body = eta body in
      let rec split_last = function
        | [] -> None
        | [ last ] -> Some ([], last)
        | first :: rest ->
            Option.map
              (fun (init, last) -> (first :: init, last))
              (split_last rest)
      in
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

let render ?(limit = 64 * 1024) candidate =
  let build = Build.create ~initial_capacity:(min 64 limit) ~limit in
  let append text =
    if String.length text > limit - Build.length build then raise Too_long;
    Build.append build text
  in
  let enclosed (opening, closing) emit =
    append opening;
    emit ();
    append closing
  in
  let parentheses = ("(", ")") in
  let hidden_brackets = function
    | Explicit -> None
    | Implicit -> Some ("{", "}")
    | Instance -> Some ("⦃ ", " ⦄")
  in
  let binder visibility name =
    match hidden_brackets visibility with
    | None -> append name
    | Some brackets -> enclosed brackets (fun () -> append name)
  in
  let rec expression = function
    | Name name -> append name
    | Natural value -> append (string_of_int value)
    | Apply (head, []) -> expression head
    | Apply (Name name, arguments)
      when Option.is_some (operator name (List.length arguments)) ->
        let parts = Option.get (operator name (List.length arguments)) in
        (* The name parts and the arguments in turn, separated by spaces. *)
        let started = ref false in
        let token emit =
          if !started then append " ";
          started := true;
          emit ()
        in
        let rec mixfix parts arguments =
          match (parts, arguments) with
          | part :: parts, value :: rest ->
              if part <> "" then token (fun () -> append part);
              token (fun () -> hole value);
              mixfix parts rest
          | [ part ], [] -> if part <> "" then token (fun () -> append part)
          | _ -> ()
        in
        mixfix parts arguments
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
    | Pi (visibility, None, domain, codomain) when visibility = Explicit ->
        (match domain with
        | Pi _ | Lambda _ | Absurd_lambda _ ->
            enclosed parentheses (fun () -> expression domain)
        | _ -> expression domain);
        append " → ";
        expression codomain
    | Pi (visibility, name, domain, codomain) ->
        enclosed
          (Option.value (hidden_brackets visibility) ~default:parentheses)
          (fun () ->
            append (Option.value name ~default:"_");
            append " : ";
            expression domain);
        append " → ";
        expression codomain
  (* Further binders of the same lambda, then its body. *)
  and lambdas = function
    | Lambda (visibility, name, body) ->
        append " ";
        binder visibility name;
        lambdas body
    | body ->
        append " → ";
        expression body
  (* An operator's hole: an application binds tighter than any operator. *)
  and hole value =
    match value with
    | Apply (Name name, arguments)
      when arguments <> [] && operator name (List.length arguments) = None ->
        expression value
    | _ -> argument value
  and argument value =
    if atomic value then expression value
    else (
      append "(";
      expression value;
      append ")")
  in
  expression candidate;
  Build.contents build
