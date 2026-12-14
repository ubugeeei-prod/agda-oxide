(* A batch has at most 512 positive machine integers. Keep the carry in
   a second word so even two max_int offers can compete exactly. The low
   word is in base max_int + 1, including for a negative initial charge. *)
let[@inline] add #(a, b) #(c, d) =
  let low = b + d in
  #(a + c + Bool.to_int (low < 0), low land max_int)

let[@inline] charge cost = #((if cost = 0 then 0 else -1), -cost land max_int)
let[@inline] beats (#(a, b) : #(int * int)) #(c, d) = a > c || (a = c && b > d)
