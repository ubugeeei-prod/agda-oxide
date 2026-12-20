# 2910. Settle projected endpoints before comparing their images

Reflexivity for the image of a pair path can require equality of its
second fields even when the first fields differ. Comparing the retained
calls first in lossy mode can identify the entire inputs too early.

When checking a constructor against an equality of two applications of
the same retained function, let pending projections constrain the
endpoints before inserting hidden arguments. Keep the ordinary order
during capture and rewriting. The equality still has to check.

Agda 2.8.0 and Ag2O accept a reflexive second component and reject an
arbitrary path used in its place. The combined lint and focused run
with the related inverse change passed 536 named cases.

Can earlier checking of the expected pair also determine an inverse
before either law specializes it? See the
[measurements](../bench/history/2026_12_21_projected_images/README.md).
