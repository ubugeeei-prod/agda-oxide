# Apply constructor modules with their enclosing section

Agda 2.8.0 and the checker agree on 44 small examples after this
change. Ten succeed and 34 fail. The tests cover a constructor
applied through aliases, partial application, hidden and instance
arguments and wrong result types. The adjacent Agda specification
checks two successive applications while leaving a datatype
parameter polymorphic. Agda double checking and ag2o both accept it.
Lint and 1,782 named cases passed on the first integrated build.
After the exported level fix, 1,112 named cases and all 30 accepted
module system HIR snapshots passed.

For the [reference control](controls.tsv), compare the release code
on `ed75c93a2` (cc200) with this change (cc3f) in ABBA order. Use
the pinned Cubical Categorical Logic source and its documented
`f92da774` dependency. Free.Category.Forded checks 49 definitions in
both builds. Mean user time rose from 4.50 to 4.565 s, mean elapsed
time from 4.80 to 4.955 s and peak RSS from 246,824,960 to
248,152,064 bytes. Three free category modules previously stopped
while applying the constructor module. The manifest dependency still
stops at the square endpoint in Cubical.Foundations.Equiv.Properties.
