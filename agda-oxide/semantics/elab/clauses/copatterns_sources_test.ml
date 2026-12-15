let pair =
  {|
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
open _×_
|}

let safe = "{-# OPTIONS --safe #-}\n"
