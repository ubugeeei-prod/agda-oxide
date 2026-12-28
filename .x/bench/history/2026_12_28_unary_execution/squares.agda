module squares where
import Agda.Builtin.Nat as N
main : N.Nat → N.Nat
main N.zero = 0
main (N.suc k) = N._+_ (N._*_ k k) (main k)
