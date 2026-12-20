# Recognize grouped operands without an extra walk

Both architectures in [CI run 50669607332](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/50669607332)
reported exhaustion in the existing rigid partial call regression.
With the same Relay source, reference mode checked ten definitions
at 2,262 steps before 4a3e6e47e and required 2,264 steps from that
commit through 4db84697b. Direct release CLI checks now pass at
2,262 and return a resource error at 2,261 in all four evaluation
modes. The original metas and operand tests passed 176 named cases,
including both step limits and the paired map errors.

The [alternating runs](controls.tsv) use the pinned OxCaml release
checker, one job and reference mode on Equality's
`src/Function-universe.agda`. A includes the changes through
4db84697b and B adds the grouped operand match. All eight checked
1,495 definitions. Mean user CPU was 3.023 and 3.000 s. Peak RSS
was 277,839,872 and 277,626,880 bytes.
