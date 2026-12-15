# Elaboration session modules

The baseline at `495a0fb24` and the two variants in Decision 1599 used
the pinned native OxCaml switch on the same Apple silicon host. Each process
checked three fixed inputs in the table order, using the original
`agda-oxide/semantics/elab/session.agda` and the two examples under
`web/playground/examples/01_foundations`. Alternate the process order in
successive pairs. Each row measures 25 checks after one warm-up.

[First split](after.csv) moved the existing definitions to separate modules.
[Final split](tuned.csv) also shares the unqualified spelling across local
and global lookup and inlines the token and scope accessors.

| Input | Median paired CPU change, first 12 pairs | Final 30 pairs | Final slower pairs | Final byte change per 25 checks |
| --- | ---: | ---: | ---: | ---: |
| session | +3.74% | −2.48% | 10 | −3,600 |
| recursive_instances | +3.75% | −6.62% | 9 | +8,800 |
| datatypes_and_functions | +5.83% | −3.14% | 14 | −7,200 |

Every pair retained the same declarations and remaining step budget.
The initial split increased allocation on all inputs. The final version
still adds 352 bytes per recursive instances check (0.025%). Other builds
were running on the host, so the CPU figures do not establish a general
speedup. The probe uses `agx-semantics.check` and `agx-text-source`.

```ocaml
let () =
  let run path =
    let text = In_channel.with_open_bin path In_channel.input_all in
    let source = Source.of_string text in
    let check () =
      match Check.run source with
      | Error d -> failwith (Printf.sprintf "%s:%d:%d %s" path d.line d.column d.message)
      | Ok result -> Check.declarations result, Check.remaining_steps result
    in
    let expected = check () in
    Gc.full_major ();
    let start = Sys.time () in
    let bytes = Gc.allocated_bytes () in
    for _ = 1 to 25 do if check () <> expected then failwith "unstable" done;
    let used = Gc.allocated_bytes () -. bytes in
    let cpu = Sys.time () -. start in
    Printf.printf "%s,%d,%d,%.0f,%.7f\n%!" (Filename.basename path) (fst expected) (snd expected) used cpu
  in
  Array.iteri (fun i p -> if i>0 then run p) Sys.argv

```
