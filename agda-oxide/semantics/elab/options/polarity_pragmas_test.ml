let assert_eq = Test.assert_eq

let register it ~check ~warnings =
  it "should check POLARITY pragmas as Agda's fixity pass does" (fun () ->
      (* Each warning and error is pinned Agda 2.8.0's. *)
      let postulate = "postulate F : Set → Set\n" in
      assert_eq ~expected:(Ok [])
        (warnings (postulate ^ "{-# POLARITY F ++ #-}\n"));
      assert_eq ~expected:(Ok [ "[EmptyPolarityPragma]" ])
        (warnings (postulate ^ "{-# POLARITY F #-}\n"));
      assert_eq ~expected:(Ok [ "[UnknownPolarity]" ])
        (warnings (postulate ^ "{-# POLARITY F x #-}\n"));
      assert_eq
        ~expected:
          (Ok
             [
               "[UnknownNamesInPolarityPragmas] The following names are not \
                declared in the same scope as their polarity pragmas (they \
                could for instance be out of scope, imported from another \
                module, or declared in a super module): G, H";
             ])
        (match check "{-# POLARITY H ++ #-}\n{-# POLARITY G - #-}\n" with
        | Ok checked ->
            Ok
              (List.map
                 (fun (diagnostic : Check.diagnostic) -> diagnostic.message)
                 (Check.warnings checked))
        | Error (diagnostic : Check.diagnostic) -> Error diagnostic.message);
      (* A postulate of an inner module is not declared by the outer block. *)
      assert_eq ~expected:(Ok [ "[UnknownNamesInPolarityPragmas]" ])
        (warnings
           "module N where\n  postulate F : Set → Set\n{-# POLARITY F ++ #-}\n");
      assert_eq ~expected:(Ok [ "[PolarityPragmasButNotPostulates]" ])
        (warnings "F : Set → Set\nF X = X\n{-# POLARITY F ++ #-}\n");
      (* The pass looks into keyword blocks, but not into a postulate. *)
      assert_eq ~expected:(Ok [])
        (warnings
           ("private\n  " ^ postulate ^ "mutual\n  {-# POLARITY F ++ #-}\n"));
      assert_eq
        ~expected:
          (Error
             "A `postulate` block can only contain type signatures, possibly \
              under keywords `instance` and `private`")
        (warnings "postulate\n  F : Set → Set\n  {-# POLARITY F ++ #-}\n");
      assert_eq ~expected:(Error "Multiple polarity pragmas for F")
        (warnings
           (postulate
          ^ "{-# POLARITY F ++ #-}\nprivate\n  {-# POLARITY F - #-}\n"));
      assert_eq ~expected:(Error "a POLARITY pragma needs a name")
        (warnings "{-# POLARITY #-}\n");
      assert_eq ~expected:(Ok [ "[TooManyPolarities]" ])
        (warnings (postulate ^ "{-# POLARITY F ++ - #-}\n"));
      (* A postulate of a parameterised module takes the parameters first. *)
      assert_eq ~expected:(Ok [])
        (warnings
           "module N (A : Set) where\n\
           \  postulate G : Set → Set\n\
           \  {-# POLARITY G ++ #-}\n"))
