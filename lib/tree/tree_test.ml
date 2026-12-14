let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, same, raises = Test.(equal_string, same, raises)
let invalid_argument, fail, assert_eq = Test.(invalid_argument, fail, assert_eq)

let unwrap = function
  | Some value -> value
  | None -> fail "expected a tree view"

type example = {
  store : Tree.store;
  source : Source.t;
  name : Tree.green;
  unicode : Tree.green;
  children : Tree.green array;
  tree : Tree.green;
}

let () =
  describe "tree" @@ fun it ->
  let example () =
    let store = Tree.create_store ~capacity:128 in
    let source = Source.of_string "a --x\r\nλ" in
    let token kind start length = Tree.token store kind source ~start ~length in
    let name = token Tree.Text 0 1 in
    let space = token Tree.Space 1 1 in
    let comment = token Tree.Comment 2 3 in
    let newline = token Tree.Space 5 2 in
    let unicode = token Tree.Text 7 2 in
    let group = Tree.node store Tree.Group [| comment; newline |] in
    let children = [| name; space; group; unicode |] in
    let tree = Tree.node store Tree.Root children in
    { store; source; name; unicode; children; tree }
  in
  it "should preserve bytes on reconstruction and own child arrays" (fun () ->
      let example = example () in
      example.children.(0) <- example.unicode;
      equal_string
        ~expected:(Source.bytes example.source)
        (Tree.to_string example.tree);
      let slices = ref [] in
      Tree.iter_tokens
        (fun source start length ->
          slices := String.sub (Source.bytes source) start length :: !slices)
        example.tree;
      equal_string ~expected:"a| |--x|\r\n|λ"
        (String.concat "|" (List.rev !slices));
      equal_int
        ~expected:(Source.length example.source)
        (Tree.width example.tree));
  it "should retain origins and query context in red views" (fun () ->
      let root = Tree.root (example ()).tree in
      let comment =
        Tree.Query.find_first (Tree.Query.kind_is Tree.Comment) root |> unwrap
      in
      equal_int ~expected:2 (Tree.offset comment);
      equal_int ~expected:5 (Tree.end_offset comment);
      assert_eq ~expected:(Some "--x") (Tree.token_text comment);
      equal_int ~expected:2
        (Tree.Query.ancestors (fun count _ -> count + 1) 0 comment);
      equal_int ~expected:7 (Tree.Query.fold (fun count _ -> count + 1) 0 root);
      let selected =
        Tree.Query.both
          (Tree.Query.kind_is Tree.Comment)
          (Tree.Query.within ~start:2 ~length:3)
      in
      require
        (Option.is_some (Tree.Query.find_first selected root))
        "composed query missed the comment";
      require
        (not (Tree.Query.within ~start:1 ~length:max_int comment))
        "overflowing query range matched");
  it "should assign every source byte to a half-open leaf range" (fun () ->
      let example = example () in
      let root = Tree.root example.tree in
      for position = 0 to Source.length example.source - 1 do
        let leaf = Tree.Query.at_byte position root |> unwrap in
        require
          (Tree.offset leaf <= position && position < Tree.end_offset leaf)
          "the selected leaf does not own the byte"
      done;
      assert_eq ~expected:None (Tree.Query.at_byte (-1) root);
      assert_eq ~expected:None
        (Tree.Query.at_byte (Source.length example.source) root));
  it "should reuse green nodes by bytes and kind" (fun () ->
      let example = example () in
      let moved = Source.of_string "xxa" in
      same example.name
        (Tree.token example.store Tree.Text moved ~start:2 ~length:1);
      require
        (not
           (Tree.same example.name
              (Tree.token example.store Tree.Comment moved ~start:2 ~length:1)))
        "different kinds shared a green token");
  it "should give repeated green nodes distinct red offsets" (fun () ->
      let example = example () in
      let root =
        Tree.node example.store Tree.Group [| example.name; example.name |]
        |> Tree.root
      in
      equal_int ~expected:0 (Tree.offset (Tree.child root 0 |> unwrap));
      equal_int ~expected:1 (Tree.offset (Tree.child root 1 |> unwrap)));
  it "should preserve byte lookup across zero-width recovery" (fun () ->
      let example = example () in
      let empty = Tree.node example.store Tree.Error [||] in
      let tree =
        Tree.node example.store Tree.Root
          [| empty; example.name; empty; example.unicode; empty |]
      in
      equal_string ~expected:"aλ" (Tree.to_string tree);
      for position = 0 to 2 do
        require
          (Option.is_some (Tree.Query.at_byte position (Tree.root tree)))
          "a recovery node obscured a source byte"
      done);
  it "should reject invalid ranges, capacities, and owners" (fun () ->
      let example = example () in
      List.iter
        (fun (start, length) ->
          invalid_argument (fun () ->
              ignore
                (Tree.token example.store Tree.Text example.source ~start
                   ~length)))
        [ (0, 0); (-1, 1); (0, -1); (1, max_int); (max_int, 1) ];
      (* The range check rejects ranges past the source, before reading it. *)
      List.iter
        (fun (start, length) ->
          raises ~expected:"Tree.token: invalid or empty byte range"
            ~matches:(function
              | Invalid_argument message ->
                  String.equal message "Tree.token: invalid or empty byte range"
              | _ -> false)
            (fun () ->
              ignore
                (Tree.token example.store Tree.Text example.source ~start
                   ~length)))
        [ (1, 9); (3, 7); (9, 1); (10, 1) ];
      invalid_argument (fun () -> ignore (Tree.create_store ~capacity:(-1)));
      let other = Tree.create_store ~capacity:0 in
      invalid_argument (fun () ->
          ignore (Tree.node other Tree.Root [| example.name |])));
  it "should preserve uncached spellings past the cache capacity" (fun () ->
      let store = Tree.create_store ~capacity:1 in
      for code = 0 to 255 do
        let spelling = String.make 1 (Char.chr code) in
        let token =
          Tree.token store Tree.Text
            (Source.of_string spelling)
            ~start:0 ~length:1
        in
        equal_string ~expected:spelling (Tree.to_string token)
      done;
      equal_int ~expected:1 (Tree.cached_nodes store));
  it "should share every node cached within the capacity, and only those"
    (fun () ->
      (* tree.agda proves Interning.bounded, persist, and shared: the cache
         never exceeds its capacity, never forgets, and returns the cached
         node for every later equal token; a node that found no room is not
         shared. *)
      let store = Tree.create_store ~capacity:3 in
      let source = Source.of_string "abcdef" in
      let token start = Tree.token store Tree.Text source ~start ~length:1 in
      let first = Array.init 6 token in
      equal_int ~expected:3 (Tree.cached_nodes store);
      let again = Array.init 6 token in
      for index = 0 to 5 do
        let shared = Tree.same first.(index) again.(index) in
        require (shared = (index < 3)) "sharing does not follow the cache"
      done;
      equal_int ~expected:3 (Tree.cached_nodes store));
  it "should traverse 20,000 nested groups without the native call stack"
    (fun () ->
      let example = example () in
      let deep = ref example.name in
      for _ = 1 to 20000 do
        deep := Tree.node example.store Tree.Group [| !deep |]
      done;
      let root = Tree.root !deep in
      equal_string ~expected:"a" (Tree.to_string !deep);
      equal_int ~expected:20001
        (Tree.Query.fold (fun count _ -> count + 1) 0 root);
      require
        (Option.is_some (Tree.Query.at_byte 0 root))
        "deep byte lookup failed";
      assert_eq ~expected:None
        (Tree.Query.find_first (Tree.Query.kind_is Tree.Comment) root));
  it "should give missing children no view" (fun () ->
      let root = Tree.root (example ()).tree in
      List.iter
        (fun index -> assert_eq ~expected:None (Tree.child root index))
        [ -1; 4; max_int ];
      (* A token has no children, and a node has no text of its own. *)
      let name = Tree.child root 0 |> unwrap in
      equal_int ~expected:0 (Tree.child_count name);
      assert_eq ~expected:None (Tree.child name 0);
      assert_eq ~expected:None (Tree.token_text root));
  it "should lead a child view back to its parent and green node" (fun () ->
      let { tree; children; _ } = example () in
      let root = Tree.root tree in
      assert_eq ~expected:None (Option.map Tree.offset (Tree.parent root));
      Array.iteri
        (fun index green ->
          let view = Tree.child root index |> unwrap in
          same green (Tree.green view);
          same tree (Tree.green (Tree.parent view |> unwrap)))
        children);
  it "should find the token holding each byte past zero-width children"
    (fun () ->
      (* Conformance with `at-byte` in tree.agda: the upper-bound search
         returns the child that starts at or before the byte and ends after
         it, skipping empty recovery nodes at the same offset. *)
      let rec shapes count =
        if count = 0 then [ [] ]
        else
          List.concat_map
            (fun rest -> List.map (fun width -> width :: rest) [ 0; 1; 2 ])
            (shapes (count - 1))
      in
      List.iter
        (fun widths ->
          let store = Tree.create_store ~capacity:64 in
          let total = List.fold_left ( + ) 0 widths in
          let source = Source.of_string (String.make total 'x') in
          let _, children =
            List.fold_left_map
              (fun start width ->
                ( start + width,
                  if width = 0 then Tree.node store Tree.Group [||]
                  else Tree.token store Tree.Text source ~start ~length:width ))
              0 widths
          in
          let root =
            Tree.root (Tree.node store Tree.Group (Array.of_list children))
          in
          for position = 0 to total - 1 do
            let leaf = Tree.Query.at_byte position root |> unwrap in
            require
              (Tree.offset leaf <= position && position < Tree.end_offset leaf)
              "the leaf does not hold the byte";
            require (Option.is_some (Tree.token_text leaf)) "not a token"
          done)
        (List.concat_map shapes (List.init 6 Fun.id)));
  (* Byte lookup ends at a leaf, searches stop at the first match in preorder,
   and range predicates include exactly the nodes inside their range. *)
  it "should reach leaves in queries and stop at the first match" (fun () ->
      let example = example () in
      let root = Tree.root example.tree in
      for position = 0 to Source.length example.source - 1 do
        let leaf = Tree.Query.at_byte position root |> unwrap in
        equal_int ~expected:0 (Tree.child_count leaf);
        require
          (Option.is_some (Tree.token_text leaf))
          "byte lookup stopped above a leaf"
      done;
      let first_text =
        Tree.Query.find_first (Tree.Query.kind_is Tree.Text) root |> unwrap
      in
      equal_int ~expected:0 (Tree.offset first_text);
      let comment =
        Tree.Query.find_first (Tree.Query.kind_is Tree.Comment) root |> unwrap
      in
      let within start length = Tree.Query.within ~start ~length comment in
      require (within 2 3) "the exact range";
      require (within 0 5) "a range from the first byte";
      require (within 2 (max_int - 2)) "the widest range that does not overflow";
      require (not (within 3 2)) "a range that starts inside the node";
      require (not (within 2 2)) "a range that ends inside the node";
      let empty = Tree.root (Tree.node example.store Tree.Error [||]) in
      require
        (Tree.Query.within ~start:0 ~length:0 empty)
        "an empty range holds an empty node";
      require
        (Tree.Query.find_first
           (Tree.Query.both
              (Tree.Query.kind_is Tree.Comment)
              (Tree.Query.within ~start:0 ~length:2))
           root
        = None)
        "both matched with only one of its predicates");
  (* Interior nodes are shared by kind and children; a token is never a node. *)
  it "should share interior nodes by kind and children" (fun () ->
      let example = example () in
      require
        (Tree.same example.tree
           (Tree.node example.store Tree.Root (Array.copy example.children)))
        "equal interior nodes were not shared";
      require
        (not
           (Tree.same
              (Tree.node example.store Tree.Group [| example.unicode |])
              (Tree.node example.store Tree.Group
                 [| example.name; example.name |])))
        "nodes of equal width but different children were shared";
      require
        (not
           (Tree.same example.name
              (Tree.node example.store Tree.Text [| example.name |])))
        "a token and a node of its kind and width were shared")
