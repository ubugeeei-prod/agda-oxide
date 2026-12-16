(* Bounded HTTP/1.1 messages: RFC 9112 request heads, responses that close
   the connection, and the event stream format of the HTML standard. *)

type request = {
  method_ : string;
  path : string;
  query : string;
  headers : (string * string) list;
}

type error = Malformed of string | Too_large

let max_head_bytes = 8192
let max_headers = 64

(* {1 Requests} *)

let head_end bytes =
  let limit = min (String.length bytes) max_head_bytes in
  let rec scan k =
    if k >= limit then None
    else if bytes.[k] <> '\n' then scan (k + 1)
    else if k + 1 < String.length bytes && bytes.[k + 1] = '\n' then Some (k + 2)
    else if
      k + 2 < String.length bytes
      && bytes.[k + 1] = '\r'
      && bytes.[k + 2] = '\n'
    then Some (k + 3)
    else scan (k + 1)
  in
  scan 0

(* Lines without their CR LF or LF ends; the blank last line is dropped. *)
let lines head =
  String.split_on_char '\n' head
  |> List.map (fun line ->
         let length = String.length line in
         if length > 0 && line.[length - 1] = '\r' then
           String.sub line 0 (length - 1)
         else line)
  |> List.filter (fun line -> line <> "")

let token_char = function
  | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' -> true
  | '!' | '#' | '$' | '%' | '&' | '\'' | '*' | '+' | '-' | '.' | '^' | '_' | '`'
  | '|' | '~' ->
      true
  | _ -> false

let is_token text = text <> "" && String.for_all token_char text

(* Field values may hold visible characters, blanks and obs-text. *)
let field_char c = c = '\t' || (c >= ' ' && c <> '\127')
let blank c = c = ' ' || c = '\t'

let trim text =
  let length = String.length text in
  let rec first k = if k < length && blank text.[k] then first (k + 1) else k in
  let rec last k = if k > 0 && blank text.[k - 1] then last (k - 1) else k in
  let start = first 0 in
  let stop = last length in
  if stop <= start then "" else String.sub text start (stop - start)

let field line =
  match String.index_opt line ':' with
  | None -> Error (Malformed "header without a colon")
  | Some colon ->
      let name = String.sub line 0 colon in
      let value =
        String.sub line (colon + 1) (String.length line - colon - 1)
      in
      if not (is_token name) then Error (Malformed "invalid header name")
      else if not (String.for_all field_char value) then
        Error (Malformed "invalid header value")
      else Ok (String.lowercase_ascii name, trim value)

let request_line line =
  match String.split_on_char ' ' line with
  | [ method_; target; version ] ->
      if not (is_token method_) then Error (Malformed "invalid method")
      else if version <> "HTTP/1.1" && version <> "HTTP/1.0" then
        Error (Malformed "unsupported HTTP version")
      else if
        target = ""
        || target.[0] <> '/'
        || not (String.for_all (fun c -> c > ' ' && c < '\127') target)
      then Error (Malformed "invalid request target")
      else
        let path, query =
          match String.index_opt target '?' with
          | None -> (target, "")
          | Some at ->
              ( String.sub target 0 at,
                String.sub target (at + 1) (String.length target - at - 1) )
        in
        Ok (method_, path, query)
  | _ -> Error (Malformed "invalid request line")

let parse_head head =
  if String.length head > max_head_bytes then Error Too_large
  else
    match lines head with
    | [] -> Error (Malformed "empty request")
    | first :: fields ->
        if List.length fields > max_headers then Error Too_large
        else if List.exists (fun line -> blank line.[0]) fields then
          Error (Malformed "obsolete line folding")
        else
          Result.bind (request_line first) (fun (method_, path, query) ->
              let rec collect acc = function
                | [] -> Ok { method_; path; query; headers = List.rev acc }
                | line :: rest ->
                    Result.bind (field line) (fun pair ->
                        collect (pair :: acc) rest)
              in
              collect [] fields)

let header request name =
  match List.filter (fun (key, _) -> String.equal key name) request.headers with
  | [ (_, value) ] -> Some value
  | _ -> None

let content_length request =
  let count name =
    List.length (List.filter (fun (key, _) -> key = name) request.headers)
  in
  if count "transfer-encoding" > 0 then
    Error (Malformed "transfer codings are not supported")
  else
    match count "content-length" with
    | 0 -> Ok 0
    | 1 -> (
        let value = Option.get (header request "content-length") in
        if
          value = ""
          || String.length value > 15
          || not
               (String.for_all
                  (function '0' .. '9' -> true | _ -> false)
                  value)
        then Error (Malformed "invalid content length")
        else
          match int_of_string_opt value with
          | Some length -> Ok length
          | None -> Error (Malformed "invalid content length"))
    | _ -> Error (Malformed "repeated content length")

let hex_value = function
  | '0' .. '9' as c -> Some (Char.code c - Char.code '0')
  | 'a' .. 'f' as c -> Some (Char.code c - Char.code 'a' + 10)
  | 'A' .. 'F' as c -> Some (Char.code c - Char.code 'A' + 10)
  | _ -> None

let percent_decode text =
  let buffer = Buffer.create (String.length text) in
  let length = String.length text in
  let rec go k =
    if k >= length then Some (Buffer.contents buffer)
    else
      match text.[k] with
      | '+' ->
          Buffer.add_char buffer ' ';
          go (k + 1)
      | '%' -> (
          if k + 2 >= length then None
          else
            match (hex_value text.[k + 1], hex_value text.[k + 2]) with
            | Some high, Some low ->
                Buffer.add_char buffer (Char.chr ((high * 16) + low));
                go (k + 3)
            | _ -> None)
      | c ->
          Buffer.add_char buffer c;
          go (k + 1)
  in
  go 0

let query_parameter query name =
  String.split_on_char '&' query
  |> List.find_map (fun pair ->
         let key, value =
           match String.index_opt pair '=' with
           | None -> (pair, "")
           | Some at ->
               ( String.sub pair 0 at,
                 String.sub pair (at + 1) (String.length pair - at - 1) )
         in
         match percent_decode key with
         | Some key when String.equal key name -> Some (percent_decode value)
         | _ -> None)
  |> Option.join

(* {1 Responses} *)

let reason = function
  | 200 -> "OK"
  | 204 -> "No Content"
  | 400 -> "Bad Request"
  | 401 -> "Unauthorized"
  | 403 -> "Forbidden"
  | 404 -> "Not Found"
  | 405 -> "Method Not Allowed"
  | 408 -> "Request Timeout"
  | 413 -> "Content Too Large"
  | 415 -> "Unsupported Media Type"
  | 431 -> "Request Header Fields Too Large"
  | 503 -> "Service Unavailable"
  | _ -> "Status"

let check_line text =
  if String.exists (fun c -> c = '\r' || c = '\n') text then
    invalid_arg "Http: a header must not contain a line break"

let head ~status headers =
  let buffer = Buffer.create 256 in
  Buffer.add_string buffer
    (Printf.sprintf "HTTP/1.1 %d %s\r\n" status (reason status));
  List.iter
    (fun (name, value) ->
      check_line name;
      check_line value;
      Buffer.add_string buffer name;
      Buffer.add_string buffer ": ";
      Buffer.add_string buffer value;
      Buffer.add_string buffer "\r\n")
    headers;
  buffer

let response ~status ?(headers = []) body =
  let buffer = head ~status headers in
  Buffer.add_string buffer
    (Printf.sprintf "Content-Length: %d\r\nConnection: close\r\n\r\n"
       (String.length body));
  Buffer.add_string buffer body;
  Buffer.contents buffer

let stream_head ?(headers = []) () =
  let buffer =
    head ~status:200
      (("Content-Type", "text/event-stream; charset=utf-8")
      :: ("Cache-Control", "no-store")
      :: headers)
  in
  Buffer.add_string buffer "\r\n";
  Buffer.contents buffer

let event data =
  let buffer = Buffer.create (String.length data + 16) in
  let length = String.length data in
  let rec line start k =
    if k >= length then (
      Buffer.add_string buffer "data: ";
      Buffer.add_substring buffer data start (k - start);
      Buffer.add_string buffer "\n\n")
    else
      match data.[k] with
      | '\r' | '\n' ->
          Buffer.add_string buffer "data: ";
          Buffer.add_substring buffer data start (k - start);
          Buffer.add_char buffer '\n';
          let next =
            if data.[k] = '\r' && k + 1 < length && data.[k + 1] = '\n' then
              k + 2
            else k + 1
          in
          line next next
      | _ -> line start (k + 1)
  in
  line 0 0;
  Buffer.contents buffer

let comment text =
  check_line text;
  ": " ^ text ^ "\n\n"

(* {1 Secrets} *)

let equal_secret presented expected =
  let length = String.length expected in
  let difference = ref (String.length presented lxor length) in
  for k = 0 to length - 1 do
    let other =
      if k < String.length presented then Char.code presented.[k] else 0
    in
    difference := !difference lor (other lxor Char.code expected.[k])
  done;
  !difference = 0
