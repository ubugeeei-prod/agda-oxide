let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should separate words by any blanks, including line breaks" (fun () ->
      let options = "{-# OPTIONS --warning=error #-}\n" in
      rejects ~options "{-#  NOT_PROJECTION_LIKE\n\t ℕ\n#-}\n"
        "NOT_PROJECTION_LIKE directive only applies to functions";
      rejects "{-# \n\t #-}\n" "empty pragma");
  it "should read a qualified name around comments" (fun () ->
      let source name =
        "module M where\n  f : ℕ → ℕ\n  f x = x\n{-# INJECTIVE_FOR_INFERENCE "
        ^ name ^ " #-}\n"
      in
      accepts (source "M.f");
      accepts (source "{- the function -} M . f");
      rejects (source "") "INJECTIVE_FOR_INFERENCE expects a name";
      rejects (source "M.") "INJECTIVE_FOR_INFERENCE expects a name";
      rejects (source "M.f f") "INJECTIVE_FOR_INFERENCE expects one name");
  it "should require one string literal as a message" (fun () ->
      let source message =
        "f : ℕ → ℕ\nf x = x\n{-# WARNING_ON_USAGE f " ^ message ^ " #-}\n"
      in
      accepts (source "\"old\"");
      let expected = "WARNING_ON_USAGE expects one string literal" in
      List.iter
        (fun message -> rejects (source message) expected)
        [ ""; "old"; "'o'"; "\"old\" \"new\"" ])
