# Exercise all sibling sets against the largest field path

The [sibling witness](3822_ordinary_function_siblings.md) can have the
same magnitude as a valid single path. Exercise all 64 subsets of the
first six fields at the largest representable parent. Build the expected
set as a list. Query it with unsuccessful checks so a miss cannot change
later answers. Replacing the set with field 63 must evict every member.
Two visits to field 64 must both run and leave field 63 available.

The metas suite passed 213 cases plus its level differential. Each of
the four evaluators exercised all subsets. These executable checks cover
the signed encoding at the boundary. The [model](3821_checked_sibling_membership.md)
addresses membership separately. General machine refinement remains open.
