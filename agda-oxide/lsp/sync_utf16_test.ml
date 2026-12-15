let describe, require, equal_string, assert_eq =
  Test.(describe, require, equal_string, assert_eq)

let failf = Test.failf

(* A randomized differential test of incremental synchronization. The
   reference below decodes the text independently: lines end at LF, CRLF, or
   a lone CR, a character counts one UTF-16 unit below U+10000 and two above,
   a column past a line's end clamps to that end, and a column between the
   two units of a pair is refused. Ranged edits apply in order, each to the
   text the previous one produced. *)
let () =
  describe "sync differential" @@ fun it ->
  let object_ = Json.object_ in
  let uri = "file:///edited.agda" and fresh_uri = "file:///fresh.agda" in
  let opening uri version text =
    object_
      [
        ( "textDocument",
          object_
            [
              ("uri", Json.string uri);
              ("languageId", Json.string "agda");
              ("version", Json.int version);
              ("text", Json.string text);
            ] );
      ]
  in
  let changing version changes =
    object_
      [
        ( "textDocument",
          object_ [ ("uri", Json.string uri); ("version", Json.int version) ] );
        ("contentChanges", Json.array changes);
      ]
  in
  let ranged (first_line, first) (last_line, last) text =
    let position line character =
      object_ [ ("line", Json.int line); ("character", Json.int character) ]
    in
    object_
      [
        ( "range",
          object_
            [
              ("start", position first_line first);
              ("end", position last_line last);
            ] );
        ("text", Json.string text);
      ]
  in
  (* The byte ranges of each line's content, without its terminator. *)
  let lines text =
    let length = String.length text in
    let rec go start index acc =
      if index >= length then List.rev ((start, length) :: acc)
      else
        match text.[index] with
        | '\n' -> go (index + 1) (index + 1) ((start, index) :: acc)
        | '\r' when index + 1 < length && text.[index + 1] = '\n' ->
            go (index + 2) (index + 2) ((start, index) :: acc)
        | '\r' -> go (index + 1) (index + 1) ((start, index) :: acc)
        | _ -> go start (index + 1) acc
    in
    Array.of_list (go 0 0 [])
  in
  let width code = if code >= 0x10000 then 2 else 1 in
  let units text (start, stop) =
    let rec go offset total =
      if offset >= stop then total
      else
        let decoded = String.get_utf_8_uchar text offset in
        go
          (offset + Uchar.utf_decode_length decoded)
          (total + width (Uchar.to_int (Uchar.utf_decode_uchar decoded)))
    in
    go start 0
  in
  (* The byte offset of a position, or [None] inside a surrogate pair. *)
  let offset text table (line, character) =
    let start, stop = table.(line) in
    let rec go offset seen =
      if seen = character || offset >= stop then Some offset
      else
        let decoded = String.get_utf_8_uchar text offset in
        let seen =
          seen + width (Uchar.to_int (Uchar.utf_decode_uchar decoded))
        in
        if seen > character then None
        else go (offset + Uchar.utf_decode_length decoded) seen
    in
    go start 0
  in
  let fragments =
    [|
      "a";
      "Z";
      " ";
      "x";
      "\n";
      "\r\n";
      "\r";
      "\xc3\xa9";
      "\xe2\x86\x92";
      "\xf0\x9f\x98\x80";
      "\xf0\x9d\x94\xb8";
      "{-";
      "-}";
      "--";
      "\"";
      "\t";
    |]
  in
  let generate random size =
    String.concat ""
      (List.init size (fun _ ->
           fragments.(Random.State.int random (Array.length fragments))))
  in
  (* A position on an existing line, sometimes past its end. *)
  let position random text table =
    let line = Random.State.int random (Array.length table) in
    let length = units text table.(line) in
    (line, Random.State.int random (length + 3))
  in
  let diagnostics message =
    Option.get
      (Json.member (Option.get (Json.member message "params")) "diagnostics")
  in
  let session workspace =
    let sync = Sync.create workspace in
    ( (fun value ->
        Sync.did_open sync None (Sync.parse_open (Wire.require_object value))),
      fun value -> Sync.did_change sync None (Wire.require_object value) )
  in
  let run ~seed ~cases ~prefix =
    let random = Random.State.make [| 0x5eed; seed |] in
    for case = 1 to cases do
      let workspace = Workspace.create () in
      let did_open, did_change = session workspace in
      let initial = prefix ^ generate random (Random.State.int random 24) in
      ignore (did_open (opening uri 1 initial));
      let text = ref initial and version = ref 1 in
      for _message = 1 to 1 + Random.State.int random 4 do
        incr version;
        (* Replay a batch against the reference, refusing a split pair. *)
        let rec batch remaining current changes =
          if remaining = 0 then (current, List.rev changes, true)
          else if Random.State.int random 12 = 0 then
            let replacement = prefix ^ generate random 8 in
            batch (remaining - 1) replacement
              (object_ [ ("text", Json.string replacement) ] :: changes)
          else
            let table = lines current in
            let a = position random current table
            and b = position random current table in
            let first, last = if compare a b <= 0 then (a, b) else (b, a) in
            let inserted = generate random (Random.State.int random 4) in
            let change = ranged first last inserted :: changes in
            match (offset current table first, offset current table last) with
            | Some start, Some stop ->
                let next =
                  String.sub current 0 start ^ inserted
                  ^ String.sub current stop (String.length current - stop)
                in
                batch (remaining - 1) next change
            | _ -> (current, List.rev change, false)
        in
        let expected, changes, accepted =
          batch (1 + Random.State.int random 5) !text []
        in
        let label =
          Printf.sprintf "case %d.%d from %S with %s" case !version !text
            (Json.render (Json.array changes))
        in
        match did_change (changing !version changes) with
        | messages ->
            if not accepted then failf "%s: a split pair was accepted" label;
            let document = Option.get (Workspace.find workspace ~uri) in
            equal_string ~expected (Source.bytes (Workspace.source document));
            (* The edited document reports what a fresh one with its final
               text reports. *)
            let fresh = Workspace.create () in
            let fresh_open, _ = session fresh in
            let fresh_message =
              List.hd (fresh_open (opening fresh_uri !version expected))
            in
            assert_eq ~show:Json.render
              ~expected:(diagnostics fresh_message)
              (diagnostics (List.hd messages));
            text := expected
        | exception
            Sync.Rejected_update { error = Wire.Request_error (-32602, _); _ }
          when not accepted ->
            require
              (Workspace.find workspace ~uri = None)
              "a refused batch kept the document";
            incr version;
            ignore (did_open (opening uri !version !text))
        | exception error -> failf "%s: %s" label (Printexc.to_string error)
      done
    done
  in
  it "should apply random UTF-16 range edits like the reference text" (fun () ->
      run ~seed:1 ~cases:400 ~prefix:"");
  it "should apply random edits after a line longer than the prefix scan"
    (fun () ->
      (* Past 4096 bytes the edit resolves through the full position index
         instead of the bounded prefix scan. *)
      run ~seed:2 ~cases:120 ~prefix:("-- " ^ String.make 4200 'x' ^ "\n"))
