let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  let options = "{-# OPTIONS --warning=error #-}\n" in
  let library =
    {|module Library where
data T : Set where
  legacy modern : T
stale fresh : T → T
stale x = x
fresh x = x
|}
  in
  let marked name =
    [ ("Library", library ^ "{-# WARNING_ON_USAGE " ^ name ^ " \"old\" #-}\n") ]
  in
  let modules = marked "stale" in
  it "should warn only where a marked name can occur" (fun () ->
      let client term = "open import Library\nx : T\nx = " ^ term ^ "\n" in
      accepts ~modules ~options (client "fresh modern");
      accepts ~modules (client "stale modern");
      rejects ~modules ~options (client "stale modern") "UserWarning");
  it "should look for a marked name through its qualified spelling" (fun () ->
      let client term = "import Library\nx : Library.T\nx = " ^ term ^ "\n" in
      accepts ~modules ~options (client "Library.fresh Library.modern");
      rejects ~modules ~options
        (client "Library.stale Library.modern")
        "UserWarning");
  it "should leave every client undecided when the mark is on a constructor"
    (fun () ->
      let modules = marked "legacy" in
      let client = "open import Library\nx : T\nx = modern\n" in
      accepts ~modules client;
      rejects ~modules ~options client "UserWarning");
  it "should warn about a name that is not in scope" (fun () ->
      let source name = "{-# WARNING_ON_USAGE " ^ name ^ " \"old\" #-}\n" in
      accepts (source "missing");
      accepts (source "Missing.name"))
