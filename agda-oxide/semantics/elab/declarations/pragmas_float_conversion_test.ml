let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should distinguish signed zeros during conversion" (fun () ->
      let header = "open import Agda.Builtin.Float\n" in
      accepts (header ^ "p : primFloatEquality -0.0 0.0 ≡ true\np = refl\n");
      rejects (header ^ "p : -0.0 ≡ 0.0\np = refl\n") "!=";
      rejects (header ^ "p : primFloatDiv 0.0 0.0 ≡ 0.0\np = refl\n") "!=";
      rejects (header ^ "f : Float → ℕ\nf 0.0 = 0\nf _ = 1\n") "not a pattern";
      (* Two retained calls are equal by their arguments only if those
         are. Agda 2.8.0 rejects both zeros, also with the lossy option. *)
      let calls equation =
        header ^ "F : Float → Set\nF x = x ≡ x\nH : Set → Set\nH A = A\n"
        ^ "p : " ^ equation ^ "\np = refl\n"
      in
      let lossy = "{-# OPTIONS --lossy-unification #-}\n" in
      accepts (calls "F -0.0 ≡ F -0.0");
      accepts ~options:lossy (calls "H (F 0.0) ≡ H (F 0.0)");
      rejects (calls "F 0.0 ≡ F -0.0") "!=";
      rejects ~options:lossy (calls "F 0.0 ≡ F -0.0") "!=";
      rejects (calls "H (F 0.0) ≡ H (F -0.0)") "!=";
      rejects (calls "(λ (_ : Float) → F 0.0) ≡ (λ _ → F -0.0)") "!=");
  it "should compute the elementary Float functions as Agda does" (fun () ->
      let header = "open import Agda.Builtin.Float\n" in
      let equal (name, lhs, rhs) =
        name ^ " : " ^ lhs ^ " ≡ " ^ rhs ^ "\n" ^ name ^ " = refl\n"
      in
      (* Each value is what pinned Agda 2.8.0 accepts by refl. *)
      accepts
        (header
        ^ String.concat ""
            (List.map equal
               [
                 ("exp1", "primFloatExp 1.0", "2.718281828459045");
                 ("log1", "primFloatLog 1.0", "0.0");
                 ("cos0", "primFloatCos 0.0", "1.0");
                 ("asin1", "primFloatASin 1.0", "1.5707963267948966");
                 ("atan1", "primFloatATan 1.0", "0.7853981633974483");
                 ("cosh0", "primFloatCosh 0.0", "1.0");
                 ("acosh1", "primFloatACosh 1.0", "0.0");
                 ("atanh0", "primFloatATanh 0.0", "0.0");
                 ("pow", "primFloatPow 2.0 10.0", "1024.0");
                 ("root", "primFloatPow 2.0 0.5", "1.4142135623730951");
                 ("diagonal", "primFloatATan2 1.0 1.0", "0.7853981633974483");
                 ("left", "primFloatATan2 0.0 -1.0", "3.141592653589793");
                 ("below", "primFloatATan2 -0.0 -1.0", "-3.141592653589793");
               ]));
      rejects
        (header ^ equal ("exp1", "primFloatExp 1.0", "2.7182818284590455"))
        "!=";
      (* GHC's atan2 keeps the sign of a zero ordinate on the left. *)
      rejects
        (header
        ^ equal ("below", "primFloatATan2 -0.0 -1.0", "3.141592653589793"))
        "!=");
  it "should check primitive signatures and leave open applications stuck"
    (fun () ->
      let float = "open import Agda.Builtin.Float\n" in
      accepts
        (float
       ^ "open import Agda.Builtin.Reflection\n\
          plus : Float → Float → Float\n\
          plus = primFloatPlus\n\
          shown : Float → _\n\
          shown = primShowFloat\n");
      (* IEEE equality cannot identify an unknown argument with itself. *)
      rejects
        (float
       ^ "same : (x : Float) → primFloatEquality x x ≡ true\nsame x = refl\n")
        "!=";
      rejects "postulate F : Set\nprimitive primFloatSqrt : F → F\n"
        "primitive needs the FLOAT builtin";
      rejects
        "postulate F : Set\n\
         {-# BUILTIN FLOAT F #-}\n\
         primitive primFloatSqrt : F → ℕ\n"
        "primFloatSqrt does not have the type of the primitive";
      rejects
        "postulate F : Set\n\
         {-# BUILTIN FLOAT F #-}\n\
         primitive primFloatAnything : F → F\n"
        "unsupported: primitive primFloatAnything")
