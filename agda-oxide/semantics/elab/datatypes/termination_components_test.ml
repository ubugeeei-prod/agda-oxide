let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should ensure that mutual recursion is checked as a group" (fun () ->
      accepts
        {|
even : ℕ → Bool
odd : ℕ → Bool
even zero = true
even (suc n) = odd n
odd zero = false
odd (suc n) = even n
|};
      rejects {|
ping : ℕ → ℕ
pong : ℕ → ℕ
ping n = pong n
pong n = ping n
|}
        "termination checking failed")
