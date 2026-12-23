let register it =
  it "should require a size type before binding its maximum" (fun () ->
      Source_cases.rejects ~bare:true
        {|{-# OPTIONS --sized-types #-}
module Demo where
{-# BUILTIN SIZEMAX join #-}
|}
        "the builtin SIZE must be bound before SIZEMAX");
  it "should use the declared names for size operations and bounds" (fun () ->
      Source_cases.accepts ~bare:true
        {|{-# OPTIONS --sized-types #-}
module Demo where
{-# BUILTIN SIZEUNIV U #-}
{-# BUILTIN SIZE S #-}
{-# BUILTIN SIZELT Smaller #-}
{-# BUILTIN SIZESUC next #-}
{-# BUILTIN SIZEINF top #-}
{-# BUILTIN SIZEMAX join #-}
choose : S → S
choose i = join (next i) top
small : S → U
small i = Smaller i
|})
