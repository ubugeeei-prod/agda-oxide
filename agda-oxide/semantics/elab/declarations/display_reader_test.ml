let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  let options = "{-# OPTIONS -Werror #-}\n" in
  let source form =
    {|
f : Set → Set → Set
f A B = A
module M where
  g out : Set → Set
  g A = A
  out A = A
|}
    ^ "{-# DISPLAY " ^ form ^ " #-}\n"
  in
  let accepts form = accepts ~bare:true ~options (source form) in
  let rejects form =
    rejects ~bare:true ~options (source form) "UselessPragma"
  in
  it "should read a form across comments and line breaks" (fun () ->
      accepts "f _ (M.g x) = M.out x";
      accepts "f _ {- first -}\n  (M.g x)\n  = M.out x");
  it "should not read a separated dot as a qualified name" (fun () ->
      rejects "f _ (M .g x) = M.out x";
      rejects "f _ (M. g x) = M.out x");
  it "should leave unfinished and overlong forms undecided" (fun () ->
      rejects "f _ (M.g x = M.out x";
      rejects "f _ (M.g x) = M.out x)";
      rejects "f _ (M.g x x x x x x x x x) = M.out x")
