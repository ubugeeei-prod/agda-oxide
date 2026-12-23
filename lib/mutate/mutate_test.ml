let describe, assert_eq = Test.(describe, assert_eq)
let require, equal_int = Test.(require, equal_int)
let equal_string, raises = Test.(equal_string, raises)
let failf = Test.failf

let () =
  describe "mutate" @@ fun it ->
  let descriptions source =
    List.map
      (fun (site : Mutate.site) -> site.description)
      (Mutate.sites ~first:0 source)
  in
  let equal_strings = assert_eq ~show:(String.concat " | ") in
  let parses text =
    match Parse.implementation (Lexing.from_string text) with
    | _ -> ()
    | exception error ->
        failf "instrumented text does not parse: %s\n%s"
          (Printexc.to_string error) text
  in
  it "should ensure that sites follow the source" (fun () ->
      equal_strings
        ~expected:
          [
            "condition negated";
            "< -> <=";
            "3 -> 4";
            "true flipped";
            "not removed";
            "= -> <>";
            "0 -> 1";
          ]
        (descriptions "let f x = if x < 3 then true else not (x = 0)\n");
      equal_strings
        ~expected:
          [ "right operand of && dropped"; "right operand of || dropped" ]
        (descriptions "let g a b c = a && (b || c)\n");
      equal_strings ~expected:[ "call skipped" ]
        (descriptions "let h r = incr r; !r\n"));
  it "should ensure that capacities and marked code are skipped" (fun () ->
      equal_strings ~expected:[]
        (descriptions "let t = Hashtbl.create 8\nlet a = Array.make 1024 None\n");
      equal_strings ~expected:[]
        (descriptions "let t = create 8\nlet a = make 1024 None\n");
      equal_strings ~expected:[]
        (descriptions "let[@no_mutation] hash x = x * 31 + 7\n");
      equal_strings ~expected:[ "1 -> 2" ]
        (descriptions "let k = (65599 [@no_mutation]) + 1\n"
        |> List.filter (fun description -> description <> "+ -> -")));
  (* [assert false] has any type only while its argument is the literal. *)
  it "should ensure that assert false is left alone" (fun () ->
      equal_strings ~expected:[ "true flipped" ]
        (descriptions
           "let f = function Some x -> x | None -> assert false\n\
            let g = assert true\n"));
  it "should ensure that identifiers are numbered from first" (fun () ->
      let ids =
        List.map
          (fun (site : Mutate.site) -> site.id)
          (Mutate.sites ~first:40 "let a = 1\nlet b = 2\n")
      in
      assert_eq ~expected:[ 40; 41 ] ids);
  it "should ensure that positions are lines and byte columns" (fun () ->
      match Mutate.sites ~first:0 "let a =\n  f   10\n" with
      | [ site ] ->
          equal_int ~expected:2 site.line;
          equal_int ~expected:6 site.column
      | sites -> failf "expected one site, found %d" (List.length sites));
  it "should ensure that malformed sources are reported" (fun () ->
      raises ~expected:"Mutate.Syntax_error"
        ~matches:(function Mutate.Syntax_error _ -> true | _ -> false)
        (fun () -> ignore (Mutate.sites ~first:0 "let = in")));
  it "should ensure that a source without sites is unchanged" (fun () ->
      let source = "type t = A | B\n" in
      let result = Mutate.instrument source (Mutate.sites ~first:0 source) in
      equal_string ~expected:source result.text;
      equal_int ~expected:0 (List.length result.regions));
  it "should ensure that a literal is switched by its identifier" (fun () ->
      let source = "(* head *)\nlet a = 1\n" in
      let result = Mutate.instrument source (Mutate.sites ~first:7 source) in
      equal_string
        ~expected:
          "(* head *)\n\
           let __agx_mutant =\n\
          \  match Stdlib.Sys.getenv_opt \"AGX_MUTANT\" with\n\
          \  | Some text -> Stdlib.Option.value (Stdlib.int_of_string_opt \
           text) ~default:(-1)\n\
          \  | None -> -1\n\n\
           let a = (if (Stdlib.Int.equal __agx_mutant 7) then (2) else (1))\n"
        result.text);
  it "should ensure that every kind instruments to valid syntax" (fun () ->
      let source =
        "let f x y r =\n\
        \  if x < y && (x = 0 || not (y > 2)) then (incr r; x + y - 1)\n\
        \  else if true then 0 else !r\n"
      in
      let sites = Mutate.sites ~first:0 source in
      let result = Mutate.instrument source sites in
      parses result.text;
      equal_int ~expected:(List.length sites) (List.length result.regions));
  it "should ensure that nested sites do not duplicate text" (fun () ->
      (* A chain of n additions has n operator sites and n + 1 literal sites;
     each operand appears once, so the text grows linearly. *)
      let chain n =
        "let s = "
        ^ String.concat " + " (List.init (n + 1) string_of_int)
        ^ "\n"
      in
      let size n =
        let source = chain n in
        String.length
          (Mutate.instrument source (Mutate.sites ~first:0 source)).text
      in
      let small = size 10 and large = size 40 in
      require
        (large < 5 * small)
        (Printf.sprintf "text grows faster than the chain: %d then %d" small
           large);
      parses
        (Mutate.instrument (chain 40) (Mutate.sites ~first:0 (chain 40))).text)
