let register ~check it =
  it "should resolve the embedded data types and operations" (fun () ->
      check "Agda.Builtin.Bool" Library.bool;
      check "Agda.Builtin.Nat" Library.nat;
      check "Agda.Builtin.List" Library.list;
      check "Agda.Builtin.Maybe" Library.maybe;
      check "Agda.Builtin.Equality" Library.equality;
      check "Agda.Builtin.Equality.Erase" Library.equality_erase;
      check "Agda.Builtin.TrustMe" Library.trust_me;
      check "Agda.Builtin.Equality.Rewrite" Library.equality_rewrite;
      check "Agda.Builtin.Unit" Library.unit;
      check "Agda.Builtin.Sigma" Library.sigma;
      check "Agda.Builtin.Strict" Library.strict;
      check "Agda.Builtin.Coinduction" Library.coinduction;
      check "Agda.Builtin.IO" Library.io;
      check "Agda.Builtin.Size" Library.size)
