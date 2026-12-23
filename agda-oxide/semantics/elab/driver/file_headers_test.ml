let parse source = Parse.parse (Lex.scan (Source.of_string source))

let register it =
  it "should name a root by its header before its path" (fun () ->
      let name = Elab.root_name ~path:"src/Leaf.agda" in
      Test.assert_eq ~expected:"Other" (name (parse "module Other where\n"));
      Test.assert_eq ~expected:"Leaf" (name (parse "module _ where\n"));
      Test.assert_eq ~expected:"Leaf" (name (parse "")));
  it "should leave out every suffix of a literate source" (fun () ->
      Test.assert_eq ~expected:"Leaf"
        (Elab.inferred_module_name "src/Leaf.lagda.md"));
  it "should tell a module of imports from one with other declarations"
    (fun () ->
      let imports_only source = Elab.imports_only (parse source) in
      Test.assert_eq ~expected:true
        (imports_only "module All where\nimport A\nimport B\n");
      Test.assert_eq ~expected:false
        (imports_only "module All where\nimport A\npostulate X : Set\n");
      Test.assert_eq ~expected:false
        (imports_only "module All (X : Set) where\nimport A\n"))
