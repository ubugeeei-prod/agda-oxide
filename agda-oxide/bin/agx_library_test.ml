module JsonRpc = Json_rpc

let equal_string, assert_eq, fail = Test.(equal_string, assert_eq, fail)

let run_with_exit, containing, write =
  Agx_process_test.(run_with_exit, containing, write)

(* A module whose path type needs the --cubical of its library file. *)
let paths =
  "module Paths where\n\
   open import Agda.Primitive.Cubical\n\
   open import Agda.Builtin.Cubical.Path\n\
   constant : {A : Set} (x : A) → x ≡ x\n\
   constant x i = x\n"

let goal =
  "module Goal where\n\
   open import Agda.Primitive.Cubical\n\
   open import Agda.Builtin.Cubical.Path\n\
   flip : {A : Set} {x y : A} → x ≡ y → y ≡ x\n\
   flip p i = {! !}\n"

let frame body = JsonRpc.frame_header (String.length body) ^ body
let uri path = Json.render (Json.string ("file://" ^ path))

let open_ path text =
  Printf.sprintf
    {|{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":%s,"languageId":"agda","version":1,"text":%s}}}|}
    (uri path)
    (Json.render (Json.string text))

(* The bodies of the framed messages a session wrote. *)
let messages output =
  let cursor = ref 0 in
  let next () =
    if !cursor = String.length output then raise End_of_file;
    let byte = output.[!cursor] in
    incr cursor;
    byte
  in
  let rec read found =
    match JsonRpc.read_length next with
    | None -> List.rev found
    | Some length ->
        let body = Json.parse (String.sub output !cursor length) in
        cursor := !cursor + length;
        read (body :: found)
  in
  read []

(* Open the documents over stdio, ask for the goals of each, and return
   what the session wrote. *)
let session ?(options = []) documents =
  let requests =
    List.mapi
      (fun index (path, _) ->
        Printf.sprintf
          {|{"jsonrpc":"2.0","id":%d,"method":"ag2o/goals","params":{"textDocument":{"uri":%s}}}|}
          (index + 10) (uri path))
      documents
  in
  let input =
    String.concat ""
      (List.map frame
         ([
            {|{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{"experimental":{"ag2o":{}}}}}|};
          ]
         @ List.map (fun (path, text) -> open_ path text) documents
         @ requests
         @ [
             {|{"jsonrpc":"2.0","id":2,"method":"shutdown"}|};
             {|{"jsonrpc":"2.0","method":"exit"}|};
           ]))
  in
  let result = run_with_exit ~input 0 ("lsp" :: options) in
  equal_string ~expected:"" result.stderr;
  messages result.stdout

let diagnostics output path =
  List.filter_map
    (fun message ->
      match (Json.member message "method", Json.member message "params") with
      | Some (Json.String "textDocument/publishDiagnostics"), Some params
        when Json.member params "uri" = Some (Json.string ("file://" ^ path)) ->
          Json.member params "diagnostics"
      | _ -> None)
    output

let reply output id =
  match
    List.find_map
      (fun message ->
        if Json.member message "id" = Some (Json.int id) then
          Json.member message "result"
        else None)
      output
  with
  | Some result -> Json.render result
  | None -> fail (Printf.sprintf "no reply to %d" id)

let register it =
  it "should check editor documents with the flags of their library file"
    (fun () ->
      Exec.with_directory (fun directory ->
          let library = Filename.concat directory "library" in
          let source = Filename.concat library "src" in
          let plain = Filename.concat directory "plain" in
          List.iter
            (fun path -> Unix.mkdir path 0o700)
            [ library; source; plain ];
          write
            (Filename.concat library "library.agda-lib")
            "name: library\ninclude: src\nflags: --cubical\n";
          let owned = Filename.concat source "Paths.agda" in
          let goal_path = Filename.concat source "Goal.agda" in
          let loose = Filename.concat plain "Paths.agda" in
          List.iter
            (fun (path, text) -> write path text)
            [ (owned, paths); (goal_path, goal); (loose, paths) ];
          let output = session [ (owned, paths); (goal_path, goal) ] in
          (* The library's --cubical admits the path type: no diagnostics. *)
          assert_eq ~expected:[ Json.array [] ] (diagnostics output owned);
          (* The goal sees the path and the interval variable. *)
          let goals = reply output 11 in
          containing goals {|"name":"p","type":{"text":"x ≡ y"|};
          containing goals {|"name":"i","type":{"text":"I"|};
          (* Without a library, the same module is rejected. *)
          (match diagnostics (session [ (loose, paths) ]) loose with
          | [ Json.Array (_ :: _) ] -> ()
          | other -> fail (Json.render (Json.array other)));
          (* --no-libraries leaves the library file out, as for ag2o check. *)
          match
            diagnostics
              (session ~options:[ "--no-libraries" ] [ (owned, paths) ])
              owned
          with
          | [ Json.Array (_ :: _) ] -> ()
          | other -> fail (Json.render (Json.array other))))
