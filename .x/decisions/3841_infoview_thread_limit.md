# Refuse Infoview threads without exhausting the runtime

The [arm64 job](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/51405822858/job/158836842700)
ran out of memory even with [four MiB of headroom](3830_infoview_refusal_headroom.md).
The child died before it could answer a client.

On Linux [RLIMIT_NPROC](https://man7.org/linux/man-pages/man2/getrlimit.2.html)
counts threads. Set only the initialized child's soft limit to zero,
require all 33 HTTP 503 responses, then restore the saved soft value
and open a real event stream. This leaves the allocator free to grow.
Root is exempt. The stream and clean shutdown checks still run as root
and on systems without Linux process limits.

All four release cases passed on macOS. An OxCaml probe parsed finite
and unlimited soft limits. The live refusal loop needs both Linux CI
architectures. Does the failure recur with the allocator unconstrained?
