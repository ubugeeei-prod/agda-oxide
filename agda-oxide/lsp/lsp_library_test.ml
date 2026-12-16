let describe, require, fail = Test.(describe, require, fail)
let object_ = Json.object_

module AgdaLib = Agda_lib

let () =
  describe "lsp library files" @@ fun it ->
  (* A library at /w whose modules live in /w/src and /w/other. *)
  let disk = Hashtbl.create 4 in
  let directories =
    [
      ("/w", (None, [ "w.agda-lib" ]));
      ("/w/src", (Some "/w", []));
      ("/w/other", (Some "/w", []));
    ]
  in
  let files =
    {
      Lsp.includes = [];
      read =
        (fun path ~limit:_ ->
          Ok (Option.map Source.of_string (Hashtbl.find_opt disk path)));
      libraries =
        Some
          {
            Owning_library.list_directory =
              (fun path ->
                Ok
                  (Option.map
                     (fun (parent, library_files) ->
                       { AgdaLib.path; parent; library_files })
                     (List.assoc_opt path directories)));
            read_library =
              (fun path ~limit:_ ->
                match Hashtbl.find_opt disk path with
                | Some text -> Ok (Source.of_string text)
                | None -> Error "no such file");
            list_subdirectories = (fun _ -> Ok []);
          };
    }
  in
  let session () =
    let session = Lsp.create () in
    let handle value = (Lsp.handle ~files session value).messages in
    ignore
      (handle
         (Json_rpc.call ~id:(Json.int 1) ~method_:"initialize"
            (object_ [ ("capabilities", object_ []) ])));
    handle
  in
  let notification method_ params = Json_rpc.notification ~method_ params in
  let open_file handle path text =
    handle
      (notification "textDocument/didOpen"
         (object_
            [
              ( "textDocument",
                object_
                  [
                    ("uri", Json.string ("file://" ^ path));
                    ("languageId", Json.string "agda");
                    ("version", Json.int 1);
                    ("text", Json.string text);
                  ] );
            ]))
  in
  let library_changed handle =
    handle
      (notification "workspace/didChangeWatchedFiles"
         (object_
            [
              ( "changes",
                Json.array
                  [
                    object_
                      [
                        ("uri", Json.string "file:///w/w.agda-lib");
                        ("type", Json.int 2);
                      ];
                  ] );
            ]))
  in
  (* The messages of the published diagnostics, in order. *)
  let published messages =
    List.filter_map
      (fun message ->
        match Json.member message "params" with
        | Some params -> (
            match Json.member params "diagnostics" with
            | Some (Json.Array diagnostics) ->
                Some
                  (List.filter_map
                     (fun diagnostic ->
                       match Json.member diagnostic "message" with
                       | Some (Json.String text) -> Some text
                       | _ -> None)
                     diagnostics)
            | _ -> None)
        | None -> None)
      messages
  in
  let clean = function
    | [ [] ] -> ()
    | other -> fail (String.concat "; " (List.concat other))
  in
  let postulate = "module Safe where\npostulate x : Set\n" in
  it "should apply the flags and includes of the owning library file" (fun () ->
      Hashtbl.reset disk;
      Hashtbl.replace disk "/w/w.agda-lib" "include: src other\nflags: --safe\n";
      Hashtbl.replace disk "/w/other/Dep.agda"
        "module Dep where\nd : Set₁\nd = Set\n";
      let handle = session () in
      (match published (open_file handle "/w/src/Safe.agda" postulate) with
      | [ [ message ] ] ->
          require
            (Test.contains message "postulates are not allowed with --safe")
            message
      | other -> fail (String.concat "; " (List.concat other)));
      (* Dep is found only through the library's include directory. *)
      clean
        (published
           (open_file handle "/w/src/Root.agda"
              "module Root where\nopen import Dep\ne : Set₁\ne = d\n")));
  it "should check open documents again when their library file changes"
    (fun () ->
      Hashtbl.reset disk;
      Hashtbl.replace disk "/w/w.agda-lib" "include: src\nflags: --safe\n";
      let handle = session () in
      (match published (open_file handle "/w/src/Safe.agda" postulate) with
      | [ [ _ ] ] -> ()
      | other -> fail (String.concat "; " (List.concat other)));
      Hashtbl.replace disk "/w/w.agda-lib" "include: src\n";
      clean (published (library_changed handle));
      Hashtbl.replace disk "/w/w.agda-lib" "include: src\nflags: --safe\n";
      match published (library_changed handle) with
      | [ [ _ ] ] -> ()
      | other -> fail (String.concat "; " (List.concat other)))
