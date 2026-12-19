# 2827. Observe composed paths at higher inductive splits

In the circle calculation at PinSn 271 the split on a suspension
receives a path application. Its path argument can be a retained
call whose image is a homogeneous composition. The
[transport rule](1121_transported_loop_split.md) could only observe
a direct transport at the split.

Expose the image of a retained call when looking up the operation.
For a saturated homogeneous composition check that the carrier
forces to a path and that partial union is available. Apply the
[pointwise rule](1051_path_composition.md) only at a visible higher
inductive split on the newest variable with a path branch. Ordinary
path elimination stays lazy and stuck calls keep the original spine.

The focused circle test uses an open face and a variable point.
Both inference settings accept the identity action and reject
collapsing or reversing the generator, in agreement with Agda 2.8.0.
The original PinSn equation still fails at 271. Which further
transports obstruct its winding computation remains open. See the
[control](../bench/history/2026_12_20_cubical_composed_split/README.md).
