# Let a pending proof constrain its type synonym

Each release build checked the [same four inputs](inputs.txt) in one
process with reference evaluation, --jobs 1, compact diagnostics and
the agda-core, scope and agda2hs-base include directories. The ABBA
runs compared identical output between 17777a842 (lam) and the mutual
group change (synonym).

The [first group](controls.tsv) took 1.36 and 1.32 seconds before and
1.32 seconds twice after. The [repeat](repeat.tsv) took 1.32 seconds
throughout. User time in the repeat rose from 1.26 to 1.27 seconds.
Peak RSS across both groups was 87,801,856 and 87,785,472 bytes
respectively.
