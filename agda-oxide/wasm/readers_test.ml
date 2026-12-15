let check compare =
  Test.describe "Host readers" @@ fun it ->
  it "should distinguish booleans and naturals inside a record" (fun () ->
      compare ~expected:[ "result" ]
        {|record Answer : Set where
  constructor answer
  field
    success : Bool
    count : Nat

result : Answer
result = answer true 0
|})
