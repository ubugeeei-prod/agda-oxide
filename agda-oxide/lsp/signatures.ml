(* Signature help: the type of the function applied at the cursor, with the
   argument the cursor is in. *)

(* The explicit argument types of a printed function type: its parts
   between top-level arrows, without the result and the hidden ones. *)
let parameters type_ =
  let arrow = " → " in
  let width = String.length arrow in
  let length = String.length type_ in
  let rec split depth start offset parts =
    if offset >= length then List.rev parts
    else
      match type_.[offset] with
      | '(' | '{' -> split (depth + 1) start (offset + 1) parts
      | ')' | '}' -> split (max 0 (depth - 1)) start (offset + 1) parts
      | _
        when depth = 0
             && offset + width <= length
             && String.sub type_ offset width = arrow ->
          split depth (offset + width) (offset + width)
            ((start, offset - start) :: parts)
      | _ -> split depth start (offset + 1) parts
  in
  split 0 0 0 []
  |> List.filter (fun (first, _) ->
         not
           (String.starts_with ~prefix:"{"
              (String.sub type_ first (length - first))
           || String.starts_with ~prefix:"⦃"
                (String.sub type_ first (length - first))))

(* Where the application around the cursor starts: after the last opening
   bracket or [=] that is not closed before the cursor, on its line. *)
let application_start bytes offset =
  let rec scan index depth =
    if index <= 0 then 0
    else
      match bytes.[index - 1] with
      | '\n' -> index
      | ')' | '}' -> scan (index - 1) (depth + 1)
      | ('(' | '{') when depth = 0 -> index
      | '(' | '{' -> scan (index - 1) (depth - 1)
      | '=' when depth = 0 -> index
      | _ -> scan (index - 1) depth
  in
  scan offset 0

(* The arguments written between the head and the cursor, counting a
   bracketed argument once. *)
let arguments bytes ~from ~until =
  let rec count index depth in_word words =
    if index >= until then words
    else
      match bytes.[index] with
      | '(' | '{' ->
          count (index + 1) (depth + 1) true
            (if depth = 0 && not in_word then words + 1 else words)
      | ')' | '}' -> count (index + 1) (max 0 (depth - 1)) (depth > 1) words
      | (' ' | '\t') when depth = 0 -> count (index + 1) depth false words
      | _ ->
          count (index + 1) depth true
            (if depth = 0 && not in_word then words + 1 else words)
  in
  count from 0 false 0

let signature_help index document params =
  let offset =
    Wire.position_offset document (Wire.required params "position")
  in
  let bytes = Source.bytes (Workspace.source document) in
  let start = application_start bytes offset in
  (* The first resolved name of the application is its head. *)
  let head =
    List.find_opt
      (fun ({ start = name; length; symbol } : Navigation.occurrence) ->
        name >= start && name + length <= offset && symbol.type_ <> None)
      (List.sort
         (fun (left : Navigation.occurrence) right ->
           compare left.start right.start)
         (Navigation.occurrences index))
  in
  match head with
  | Some { start = name; length; symbol = { type_ = Some type_; _ } as symbol }
    -> (
      match parameters type_ with
      | [] -> Json.null
      | parts ->
          let prefix = symbol.name ^ " : " in
          let shift = String.length prefix in
          let utf16 text =
            String.fold_left
              (fun count char ->
                let code = Char.code char in
                if code land 0xc0 = 0x80 then count
                else if code >= 0xf0 then count + 2
                else count + 1)
              0 text
          in
          let label = prefix ^ type_ in
          let written = arguments bytes ~from:(name + length) ~until:offset in
          let active =
            (* An argument the cursor follows with a space is complete. *)
            let typing =
              offset > 0 && bytes.[offset - 1] <> ' ' && written > 0
            in
            min
              (List.length parts - 1)
              (if typing then written - 1 else written)
          in
          Wire.object_
            [
              ( "signatures",
                Json.array
                  [
                    Wire.object_
                      [
                        ("label", Json.string label);
                        ( "parameters",
                          Json.array
                            (List.map
                               (fun (first, width) ->
                                 let from =
                                   utf16 (String.sub label 0 (shift + first))
                                 in
                                 let until =
                                   from
                                   + utf16
                                       (String.sub label (shift + first) width)
                                 in
                                 Wire.object_
                                   [
                                     ( "label",
                                       Json.array
                                         [ Json.int from; Json.int until ] );
                                   ])
                               parts) );
                      ];
                  ] );
              ("activeSignature", Json.int 0);
              ("activeParameter", Json.int (max 0 active));
            ])
  | Some _ | None -> Json.null
