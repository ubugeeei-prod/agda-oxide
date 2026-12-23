let () =
  Test.describe "builtin requests" @@ fun it ->
  it "should reject a second constructor for an occupied role" (fun () ->
      Source_cases.rejects ~bare:true
        {|module Demo where
data Bit : Set where off on : Bit
{-# BUILTIN BOOL Bit #-}
{-# BUILTIN TRUE on #-}
{-# BUILTIN TRUE off #-}
|}
        "duplicate binding for builtin TRUE");
  Signature_terms_test.register it;
  Coinduction_builtins_test.register it;
  Size_builtins_test.register it;
  Interval_builtins_test.register it;
  Equivalence_builtins_test.register it
