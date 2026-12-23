# Keep the checks for constructors and their targets together

After b4a5614a8 give each of the two new modules its existing
source cases. For constructors, check the universe once a mutual
alias becomes known. For targets, keep the tests for parameters,
universe and datatype identity after generalization alongside the
simple wrong-target and declaration errors.

Registration order is unchanged. The release datatypes suite
passed. No package count changes.
