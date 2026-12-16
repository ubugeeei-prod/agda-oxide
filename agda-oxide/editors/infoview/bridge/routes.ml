(* The infoview's loopback server: the page, the event stream, and the
   message endpoint, behind the address, origin and token checks. *)

type config = { port : int; token : string }

type t =
  | Respond of string
  | Events
  | Message of { client : int; length : int }

let max_body = 1 lsl 20

let content_security_policy =
  "default-src 'none'; script-src 'self'; style-src 'self'; connect-src \
   'self'; img-src 'self' data:; base-uri 'none'; form-action 'none'; \
   frame-ancestors 'none'"

(* Every response: no caching, no sniffing, no referrers, no framing. *)
let common =
  [
    ("Cache-Control", "no-store");
    ("X-Content-Type-Options", "nosniff");
    ("Referrer-Policy", "no-referrer");
    ("Cross-Origin-Resource-Policy", "same-origin");
    ("X-Frame-Options", "DENY");
  ]

let refuse status =
  Http.response ~status
    ~headers:(("Content-Type", "text/plain; charset=utf-8") :: common)
    (Http.reason status ^ "\n")

let asset content_type body =
  Respond
    (Http.response ~status:200
       ~headers:
         (("Content-Type", content_type)
         :: ("Content-Security-Policy", content_security_policy)
         :: common)
       body)

let stream_head = Http.stream_head ~headers:(List.tl common) ()
let accepted = Http.response ~status:204 ~headers:common ""

let url config =
  Printf.sprintf "http://127.0.0.1:%d/#token=%s" config.port config.token

(* The server's own names: a rebinding DNS name or another port is refused. *)
let own_host config host =
  let host = String.lowercase_ascii host in
  List.mem host
    [
      Printf.sprintf "127.0.0.1:%d" config.port;
      Printf.sprintf "localhost:%d" config.port;
    ]

let same_origin config request =
  (match Http.header request "origin" with
  | None -> true
  | Some origin ->
      let origin = String.lowercase_ascii origin in
      List.mem origin
        [
          Printf.sprintf "http://127.0.0.1:%d" config.port;
          Printf.sprintf "http://localhost:%d" config.port;
        ])
  &&
  match Http.header request "sec-fetch-site" with
  | Some ("cross-site" | "same-site") -> false
  | Some _ | None -> true

let bearer request =
  match Http.header request "authorization" with
  | Some value when String.starts_with ~prefix:"Bearer " value ->
      Some (String.sub value 7 (String.length value - 7))
  | _ -> None

let authorized config = function
  | Some presented -> Http.equal_secret presented config.token
  | None -> false

let client request =
  match Http.header request "x-ag2o-client" with
  | Some value
    when value <> ""
         && String.length value <= 9
         && String.for_all (function '0' .. '9' -> true | _ -> false) value ->
      int_of_string_opt value
  | _ -> None

let json request =
  match Http.header request "content-type" with
  | Some value ->
      let value = String.lowercase_ascii value in
      value = "application/json"
      || String.starts_with ~prefix:"application/json;" value
  | None -> false

let message config (request : Http.request) =
  if not (authorized config (bearer request)) then Respond (refuse 401)
  else if not (json request) then Respond (refuse 415)
  else
    match (client request, Http.content_length request) with
    | None, _ | _, Error _ -> Respond (refuse 400)
    | Some _, Ok length when length > max_body -> Respond (refuse 413)
    | Some _, Ok 0 -> Respond (refuse 400)
    | Some client, Ok length -> Message { client; length }

let route config (request : Http.request) =
  match Http.header request "host" with
  | Some host when own_host config host && same_origin config request -> (
      match (request.method_, request.path) with
      | "GET", ("/" | "/index.html") ->
          asset "text/html; charset=utf-8" Infoview_assets.index_html
      | "GET", "/infoview.js" ->
          asset "text/javascript; charset=utf-8" Infoview_assets.infoview_js
      | "GET", "/infoview.css" ->
          asset "text/css; charset=utf-8" Infoview_assets.infoview_css
      | "GET", "/events" ->
          if authorized config (Http.query_parameter request.query "token") then
            Events
          else Respond (refuse 401)
      | "POST", "/rpc" -> message config request
      | ( _,
          ( "/" | "/index.html" | "/infoview.js" | "/infoview.css" | "/events"
          | "/rpc" ) ) ->
          Respond (refuse 405)
      | _ -> Respond (refuse 404))
  | _ -> Respond (refuse 403)
