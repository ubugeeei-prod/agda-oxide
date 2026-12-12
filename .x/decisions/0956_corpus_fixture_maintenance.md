# Keep Git maintenance out of temporary corpus fixtures

The [x64 corpus test](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49015185096/job/150763508441)
failed during cleanup. The directory listing included
`.git/objects/maintenance.lock` and the following `lstat` returned `ENOENT`.

With Git 2.55.0, tracing a temporary commit showed a detached
`git maintenance run --auto --quiet --detach`. Passing
`-c maintenance.auto=false` to that commit removed the child invocation.
Use this option for both fixture commits. This keeps cleanup strict and
leaves developer Git settings and package checkout commands unchanged.

All 14 corpus cases passed in three consecutive runs after the change.
