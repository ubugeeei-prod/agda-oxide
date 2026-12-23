# Check calls in the selected record after an oversized capture

In Categories.Diagram.End.Parameterized, termination checking at
199:26 reads two functor instances. Scanning the first exhausts the
clause allowance before the second five-field record is inspected.

Exercise that boundary directly with an oversized unused environment
and a discarded recursive argument. An independent record contributes
no group member. A call in the last field must be found, including when
it is an argument of a flexible head. Check that each run restores the
depth counter.

The termination executable passed with all four evaluators in the new
case. The fixture still needs a way to avoid repeated expansion without
losing any of those calls.
