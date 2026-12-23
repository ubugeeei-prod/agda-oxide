let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should track all nested display targets and reject return paths"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source forms =
        {|variable a : Set
f : Set → Set → Set
f A B = A
g : Set → Set → Set
g A B = B
module g where
  sys : Set → Set → Set
  sys A B = B
module h where
  sys : Set → Set
  sys A = A
  out : Set → Set
  out A = A
|}
        ^ String.concat ""
            (List.map (fun form -> "{-# DISPLAY " ^ form ^ " #-}\n") forms)
      in
      let first = "f _ (g.sys x) = g x" in
      let other = "f _ (h.sys x) = h.out x" in
      let back = "g _ x = f x" in
      accepts ~bare:true ~options (source [ first; other ]);
      accepts ~bare:true ~options
        (source [ "f {a} {_} (g.sys _ x) _ = g {a} x" ]);
      accepts ~bare:true ~options
        (source [ "f (g.sys x y) _ (h.sys x) = h.out x y" ]);
      List.iter
        (fun forms ->
          rejects ~bare:true ~options (source forms) "UselessPragma")
        [
          [ "f _ (g.sys x) = g y" ];
          [ "f _ (g.sys x y) = g x" ];
          [ "f _ (g.absent x) = g x" ];
          [ "f _ (g .sys x) = g x" ];
          [ "g _ (g.sys x) = g x" ];
          [ first; back ];
          [ back; first ];
          [ first; other; back ];
          [ other; "h.out _ (g.sys x) = g x"; back ];
        ]);
  it "should check nested display patterns and reject indirect cycles"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source =
        {|
postulate T : Set → Set → Set → Set
S : Set → Set → Set → Set
S = T
{-# DISPLAY S = T #-}
module M where
  f : Set → Set → Set → Set
  f A B C = C
data U : Set where
V : Set → Set → Set → Set → Set
V A B C D = T (M.f U B D) A C
|}
      in
      let display form = source ^ "{-# DISPLAY " ^ form ^ " #-}\n" in
      let valid = display "T (M.f U B D) A C = V A B C D" in
      accepts ~bare:true ~options valid;
      let reject code = rejects ~bare:true ~options code "UselessPragma" in
      reject (valid ^ "{-# DISPLAY V _ B = S B #-}\n");
      List.iter
        (fun form -> reject (display form))
        [
          "T (M.g U B D) A C = V A B C D";
          "T (M . f U B D) A C = V A B C D";
          "T (M.f U B D) A C = V A B C C";
          "T (M.f U B D) A C = T A B C D";
          "T (M.f U B D) A C = Q A B C D";
        ])
