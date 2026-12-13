# Queue descriptions and coalgebras

The [14 roots](targets.tsv) previously failed at Structures.Queue line
51 or Codata.M.Coalg.Base line 36. The [changes](../../../decisions/1026_queue_coalg.md)
admit six. Three reach Data.Queue.Untruncated2List line 81 and five
reach Codata.M.M.Base line 162. In sorted order the new roots checked
0, 4, 38, 38, 54 and 23 definitions with byte-identical output in
reference, cached, native and projection modes using two workers.

The [403 paths](checked.txt) include the [previous 397](../2026_12_13_abgroup_readback/README.md).
All passed together with three workers. Agda 2.8.0 checked the same
upstream f92da774 set using the [importer procedure](../2026_12_13_reflected_set/README.md)
with Checked137 and SHA-256
`a0f69626cf75075c3a6e8bad877722a31576d833b3e991e0646acd980ef734dd`.

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
on HITs.FiniteMultiset.Properties and HITs.AssocList.Base.
Both builds printed 52 and 10 definitions with identical stdout.
Against 842e94c2 across [eight pairs](pairs.csv), median wall time
changed from 830 to 820 ms, user time from 790 to 785 ms and peak
RSS from 122,650,624 to 122,576,896 bytes. Other checks ran concurrently.
