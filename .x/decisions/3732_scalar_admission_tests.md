# Check constructor identity and natural argument order

After 37239bd19 exercise both private modules through Scalar.
Check the four builtin constructor identities and reject local
datatypes with matching shapes. For natural calls, record every
operand vector while reducing add 2 5. Check the decreasing
predecessor and the increasing accumulator as well as the result.
An open function cannot itself be the closed entry.

The scalar release suite passed all four cases. These tests make
no package claim.
