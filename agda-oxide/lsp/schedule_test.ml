let describe, require, equal_int, assert_eq =
  Test.(describe, require, equal_int, assert_eq)

let object_, string, int = Json.(object_, string, int)

let body method_ ?id params =
  Json.render
    (object_
       ([ ("jsonrpc", string "2.0") ]
       @ (match id with Some id -> [ ("id", int id) ] | None -> [])
       @ [ ("method", string method_); ("params", params) ]))

let uri = "file:///work/Main.agda"
let document = object_ [ ("uri", string uri) ]

let position (line, character) =
  object_ [ ("line", int line); ("character", int character) ]

let change version ~start ~stop text =
  body "textDocument/didChange"
    (object_
       [
         ( "textDocument",
           object_ [ ("uri", string uri); ("version", int version) ] );
         ( "contentChanges",
           Json.array
             [
               object_
                 [
                   ( "range",
                     object_
                       [ ("start", position start); ("end", position stop) ] );
                   ("text", string text);
                 ];
             ] );
       ])

let cancel id = body "$/cancelRequest" (object_ [ ("id", int id) ])

let hover id at =
  body "textDocument/hover" ~id
    (object_ [ ("textDocument", document); ("position", position at) ])

let kinds queue =
  let rec take acc =
    match Schedule.pop queue with
    | None -> List.rev acc
    | Some (Schedule.Cancelled id) ->
        take (("cancelled " ^ Json.render id) :: acc)
    | Some (Schedule.Message { defer; value; _ }) ->
        let name =
          match Option.bind value (fun value -> Json.member value "method") with
          | Some (Json.String name) -> name
          | _ -> "malformed"
        in
        take ((if defer then name ^ " deferred" else name) :: acc)
  in
  take []

(* Run one scripted session and return what it sent. With [ahead], every
   remaining message counts as already waiting. *)
let run ~ahead ?files script =
  let pending = ref script and sent = ref [] in
  let next () =
    match !pending with
    | [] -> None
    | message :: rest ->
        pending := rest;
        Some message
  in
  let ready () = !pending <> [] in
  let session = Lsp.create () in
  let send message = sent := Json.parse message :: !sent in
  let status =
    if ahead then Lsp.run ?files ~ready session ~next ~send
    else Lsp.run ?files session ~next ~send
  in
  equal_int ~expected:0 status;
  List.rev !sent

let source =
  "module Main where\n\n\
   data N : Set where\n\
  \  z : N\n\
  \  s : N → N\n\n\
   add : N → N → N\n\
   add z n = n\n\
   add (s m) n = s (add m n)\n\n\
   two : N\n\
   two = add (s z) (s z)\n"

let opening =
  [
    body "initialize" ~id:0 (object_ [ ("capabilities", object_ []) ]);
    body "initialized" (object_ []);
    body "textDocument/didOpen"
      (object_
         [
           ( "textDocument",
             object_
               [
                 ("uri", string uri);
                 ("languageId", string "agda");
                 ("version", int 1);
                 ("text", string source);
               ] );
         ]);
  ]

let closing = [ body "shutdown" ~id:1 (object_ []); body "exit" (object_ []) ]

(* Random single-character insertions and deletions in ASCII lines, so that
   byte columns are UTF-16 columns, with hovers among them. *)
let script seed =
  let random = Random.State.make [| seed |] in
  let lines = ref (String.split_on_char '\n' source |> Array.of_list) in
  let version = ref 1 and id = ref 10 and messages = ref [] in
  for _ = 1 to 40 do
    let line = Random.State.int random (Array.length !lines) in
    let text = !lines.(line) in
    let ascii = String.for_all (fun c -> Char.code c < 0x80) text in
    if Random.State.int random 5 = 0 then (
      incr id;
      messages := hover !id (line, 0) :: !messages)
    else if ascii then (
      incr version;
      let column = Random.State.int random (String.length text + 1) in
      if column < String.length text && Random.State.bool random then (
        messages :=
          change !version ~start:(line, column) ~stop:(line, column + 1) ""
          :: !messages;
        !lines.(line) <-
          String.sub text 0 column
          ^ String.sub text (column + 1) (String.length text - column - 1))
      else
        let inserted = String.make 1 "xz() =:_".[Random.State.int random 8] in
        messages :=
          change !version ~start:(line, column) ~stop:(line, column) inserted
          :: !messages;
        !lines.(line) <-
          String.sub text 0 column ^ inserted
          ^ String.sub text column (String.length text - column))
  done;
  opening @ List.rev !messages @ closing

let replies messages =
  List.filter
    (fun message -> Option.is_some (Json.member message "id"))
    messages

let publishes messages =
  List.filter
    (fun message ->
      Json.member message "method"
      = Some (string "textDocument/publishDiagnostics"))
    messages

let () =
  describe "lsp scheduling" @@ fun it ->
  it "should defer a change only when another change is queued after it"
    (fun () ->
      let queue = Schedule.create () in
      List.iter (Schedule.push queue)
        [
          change 2 ~start:(0, 0) ~stop:(0, 0) "a";
          change 3 ~start:(0, 0) ~stop:(0, 0) "b";
          hover 4 (0, 0);
          change 4 ~start:(0, 0) ~stop:(0, 0) "c";
          "{";
          change 5 ~start:(0, 0) ~stop:(0, 0) "d";
        ];
      assert_eq
        ~expected:
          [
            "textDocument/didChange deferred";
            "textDocument/didChange";
            "textDocument/hover";
            "textDocument/didChange";
            "malformed";
            "textDocument/didChange";
          ]
        (kinds queue));
  it "should cancel only a queued request with the same id" (fun () ->
      let queue = Schedule.create () in
      List.iter (Schedule.push queue)
        [ hover 4 (0, 0); hover 5 (0, 0); cancel 5; cancel 9 ];
      assert_eq
        ~expected:
          [
            "textDocument/hover";
            "cancelled 5";
            "$/cancelRequest";
            "$/cancelRequest";
          ]
        (kinds queue));
  it "should bound the messages and bytes read ahead" (fun () ->
      let queue = Schedule.create ~max_messages:2 ~max_bytes:1000 () in
      Schedule.push queue (cancel 1);
      require (Schedule.has_room queue) "one message leaves room";
      Schedule.push queue (cancel 2);
      require (not (Schedule.has_room queue)) "the message bound holds";
      ignore (Schedule.pop queue);
      require (Schedule.has_room queue) "handling a message makes room";
      let bytes = Schedule.create ~max_bytes:10 () in
      Schedule.push bytes (cancel 1);
      require (not (Schedule.has_room bytes)) "the byte bound holds";
      Test.invalid_argument (fun () ->
          ignore (Schedule.create ~max_messages:0 ())));
  it "should answer a request cancelled while it waited without its work"
    (fun () ->
      let sent =
        run ~ahead:true (opening @ [ hover 20 (2, 5); cancel 20 ] @ closing)
      in
      let reply =
        List.find (fun message -> Json.member message "id" = Some (int 20)) sent
      in
      assert_eq
        ~expected:(Some (int Schedule.cancelled_code))
        (Option.bind (Json.member reply "error") (fun error ->
             Json.member error "code")));
  let differential name files =
    it ("should publish what a serial session publishes " ^ name) (fun () ->
        for seed = 1 to 12 do
          let script = script seed in
          let serial = run ~ahead:false ?files script in
          let ahead = run ~ahead:true ?files script in
          (* Every request sees the same document and checks. *)
          assert_eq
            ~show:(fun values ->
              String.concat "\n" (List.map Json.render values))
            ~expected:(replies serial) (replies ahead);
          let serial = publishes serial and ahead = publishes ahead in
          (* Each version published ahead is one the serial session
             published, with the same diagnostics, and both end alike. *)
          List.iter
            (fun message ->
              require (List.mem message serial)
                ("a coalesced check differs: " ^ Json.render message))
            ahead;
          assert_eq ~show:Json.render
            ~expected:(List.nth serial (List.length serial - 1))
            (List.nth ahead (List.length ahead - 1));
          require
            (List.length ahead < List.length serial)
            "a burst of queued changes was checked once per change"
        done)
  in
  differential "for a standalone document" None;
  differential "for a local file"
    (Some
       ({ includes = []; read = (fun _ ~limit:_ -> Ok None); libraries = None }
         : Lsp.files))
