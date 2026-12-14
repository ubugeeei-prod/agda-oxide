# 1355. Cast across transported equality between types

The indexed transport rule in [1071](1071_index_transport.md) recognizes
an equality proof over a carrier supplied by an earlier argument. The
manual's `transpEq` has a universe as its carrier instead. The same
constructor clause transports the argument in the starting fiber,
then transports the result along the corrected index. The evaluator
recognizes this identity clause from the checked case tree and keeps
the two transports when the function is used without its last argument.

Reuse the closed-endpoint, extent-zero, family-shape, sealing and rewriting
guards. The universe rule handles a cast of directly transported reflexivity.
The case tree and signature must specify the identity clause, with an
argument in the source type and a result in the destination type.
Matching the endpoint type constants alone cannot make the cast
the identity, as a path from Bool to Bool can exchange the constructors.

Once the imported cast checks, the erased-motive fixture reaches its own
clause. Match Agda's `conSplitModalityCheck` by checking the clause result
in the original and refined contexts. This check covers an erased variable
at the head of the result, including a relevant function domain in the
remaining result type. It follows the explicit patterns to tell which
arguments remain in the result type. Checking the full modality of generated
transport arguments is a separate part of Agda's rule.

The existing manual fixtures now exercise the cast, an importer, a
stuck vector projection and a rejected erased motive. The native tests
also check an explicit corrected index, a path that changes a Boolean
value and the false equation that would follow from skipping its transport.
