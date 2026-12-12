exception Framing_error of string
exception Invalid_request

let fail message = raise (Framing_error message)
let default_body_limit = 16 * 1024 * 1024

(* A parameter value without one pair of surrounding double quotes. *)
let unquote value =
  let length = String.length value in
  if length >= 2 && value.[0] = '"' && value.[length - 1] = '"' then
    String.sub value 1 (length - 2)
  else value

let validate_content_type value =
  let parts = String.split_on_char ';' (String.lowercase_ascii value) in
  List.iter
    (fun parameter ->
      match String.split_on_char '=' parameter with
      | [ name; value ] when String.trim name = "charset" ->
          let value = unquote (String.trim value) in
          if value <> "utf-8" && value <> "utf8" then
            fail "unsupported message character encoding"
      | _ -> ())
    (match parts with [] -> [] | _ :: parameters -> parameters)

(* The line reader admits only visible ASCII and tabs. Trim the horizontal
   whitespace around the decimal value without copying it out of the line. *)
let content_length ~max_bytes header start stop =
  let space i =
    match Bytes.get header i with ' ' | '\t' -> true | _ -> false
  in
  let mutable first = start in
  let mutable last = stop in
  while first < last && space first do
    first <- first + 1
  done;
  while first < last && space (last - 1) do
    last <- last - 1
  done;
  if first = last then fail "empty Content-Length";
  let limit = max_bytes / 10 in
  let mutable length = 0 in
  for position = first to last - 1 do
    let byte = Bytes.get header position in
    if byte < '0' || byte > '9' then fail "invalid Content-Length";
    let digit = Char.code byte - 48 in
    if length > limit || (length = limit && digit > max_bytes mod 10) then
      fail "message body byte budget exhausted";
    length <- (length * 10) + digit
  done;
  length

let field_colon header stop =
  let mutable colon = 0 in
  while colon < stop && Bytes.get header colon <> ':' do
    colon <- colon + 1
  done;
  if colon = 0 || colon = stop then fail "invalid message header field";
  colon

let field_is header colon name =
  let rec matches i =
    i = colon
    || (Char.lowercase_ascii (Bytes.get header i) = name.[i] && matches (i + 1))
  in
  colon = String.length name && matches 0

let header_limit = 8192

(* Allocate only after reading a field. Reuse this line buffer for the
   entire frame, growing at most twice even on a full-budget line. *)
let grow header length =
  let capacity =
    if length = 0 then 96 else if length < 1024 then 1024 else header_limit
  in
  let expanded = Bytes.create capacity in
  if length > 0 then Bytes.blit !header 0 expanded 0 length;
  header := expanded

(* Count both bytes of the terminator against the shared frame budget. *)
let header_line next_byte header consumed =
  let next () =
    if !consumed = header_limit then fail "message header byte budget exhausted";
    let byte = next_byte () in
    incr consumed;
    byte
  in
  let rec collect length =
    match next () with
    | '\r' ->
        if next () <> '\n' then fail "bare carriage return in message header";
        length
    | '\n' -> fail "message headers require CRLF"
    | byte ->
        if byte <> '\t' && (Char.code byte < 32 || Char.code byte > 126) then
          fail "invalid message header byte";
        if length = Bytes.length !header then grow header length;
        Bytes.set !header length byte;
        collect (length + 1)
  in
  try collect 0
  with End_of_file when !consumed > 0 -> fail "truncated message header"

let read_length ?(max_bytes = default_body_limit) next_byte =
  if max_bytes < 0 then invalid_arg "Json_rpc.read_length: negative limit";
  let header = ref Bytes.empty in
  let consumed = ref 0 in
  let line () = header_line next_byte header consumed in
  let rec headers count length content_type stop =
    if stop = 0 then length
    else (
      if count = 32 then fail "message header field budget exhausted";
      let colon = field_colon !header stop in
      let start = colon + 1 in
      if field_is !header colon "content-length" then (
        if Option.is_some length then fail "duplicate Content-Length";
        let value = content_length ~max_bytes !header start stop in
        headers (count + 1) (Some value) content_type (line ()))
      else if field_is !header colon "content-type" then (
        if content_type then fail "duplicate Content-Type";
        validate_content_type (Bytes.sub_string !header start (stop - start));
        headers (count + 1) length true (line ()))
      else headers (count + 1) length content_type (line ()))
  in
  match line () with
  | exception End_of_file -> None
  | first -> (
      match headers 0 None false first with
      | Some _ as length -> length
      | None -> fail "missing Content-Length")

let frame_header ?(max_bytes = default_body_limit) length =
  if max_bytes < 0 then invalid_arg "Json_rpc.frame_header: negative limit";
  if length < 0 then invalid_arg "Json_rpc.frame_header: negative length";
  if length > max_bytes then fail "message body byte budget exhausted";
  let prefix = "Content-Length: " in
  (* At most the decimal width of max_int, including one digit for zero. *)
  let rec digits n = if n < 10 then 1 else 1 + digits (n / 10) in
  let stop = String.length prefix + digits length in
  let header = Bytes.create (stop + 4) in
  Bytes.blit_string prefix 0 header 0 (String.length prefix);
  let mutable n = length in
  for i = stop - 1 downto String.length prefix do
    Bytes.set header i (Char.chr (Char.code '0' + (n mod 10)));
    n <- n / 10
  done;
  Bytes.blit_string "\r\n\r\n" 0 header stop 4;
  Bytes.unsafe_to_string header

type request = { id : Json.t option; method_ : string; params : Json.t option }

let as_option = function Null -> None | This value -> Some value

(* Null means unseen. Even an explicit JSON null ID is present as
   This Json.Null. Allocate the public options only after all checks pass. *)
let rec request_fields (method_ : string or_null) id params = function
  | [] -> (
      match method_ with
      | Null -> raise Invalid_request
      | This method_ ->
          { id = as_option id; method_; params = as_option params })
  | (name, value) :: rest -> (
      match String.length name with
      | 2 when name = "id" -> (
          match (id, value) with
          | Null, (Json.Null | Json.String _ | Json.Number _) ->
              request_fields method_ (This value) params rest
          | _ -> raise Invalid_request)
      | 6 when name = "method" -> (
          match (method_, value) with
          | Null, Json.String text -> request_fields (This text) id params rest
          | _ -> raise Invalid_request)
      | 6 when name = "params" -> (
          match (params, value) with
          | Null, (Json.Object _ | Json.Array _) ->
              request_fields method_ id (This value) rest
          | _ -> raise Invalid_request)
      | _ -> request_fields method_ id params rest)

let request = function
  | Json.Object fields -> (
      (* This lookup enforces the field budget before any other field can
         reject the request. The second traversal is therefore bounded. *)
      match Json.object_member fields "jsonrpc" with
      | Some (Json.String "2.0") -> request_fields Null Null Null fields
      | _ | (exception Json.Duplicate_member _) -> raise Invalid_request)
  | _ -> raise Invalid_request

let envelope fields = Json.object_ (("jsonrpc", Json.string "2.0") :: fields)
let response ~id result = envelope [ ("id", id); ("result", result) ]

let error ~id ~code message =
  envelope
    [
      ("id", id);
      ( "error",
        Json.object_
          [ ("code", Json.int code); ("message", Json.string message) ] );
    ]

let structured caller = function
  | Json.Object _ | Json.Array _ -> ()
  | _ -> invalid_arg (caller ^ ": expected structured parameters")

let call ~id ~method_ params =
  structured "Json_rpc.call" params;
  envelope [ ("id", id); ("method", Json.string method_); ("params", params) ]

let notification ~method_ params =
  structured "Json_rpc.notification" params;
  envelope [ ("method", Json.string method_); ("params", params) ]
