# Instance search on a blocked application

Compare 67975cc2 and [the instance change](../../../decisions/0879_instance_blocker.md)
on Darwin arm64, OxCaml 5.4.0+ox, Dune development profile. From the
Cubical f92da774 root run fresh processes with
`/usr/bin/time -lp agx check --include . Cubical/Data/Nat/Order.agda`.
Discard one warm-up pair and alternate the order. Both versions produced
identical output for all 189 definitions in [nine pairs](samples.csv).

Median wall time changed from 0.34 s to 0.33 s, user time stayed at 0.32 s
and peak RSS changed from 64,618,496 to 64,159,744 bytes. Median retired
instructions changed from 2,865,463,396 to 2,864,580,579. Other work ran
concurrently. The new search applies only where the old checker failed.
