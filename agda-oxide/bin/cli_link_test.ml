module CliLink = Agx_cli.Cli_link

let describe, require = Test.(describe, require)

let has source fragment =
  require
    (Test.contains source fragment)
    ("missing " ^ fragment ^ " in\n" ^ source)

let lacks source fragment =
  require (not (Test.contains source fragment)) ("unexpected " ^ fragment)

let () =
  describe "host link wrappers" @@ fun it ->
  it "should print a closed entry's value once" (fun () ->
      let source = CliLink.wrapper_source Lower.Bool_result ~arena:0 in
      has source "extern int64_t agx_entry(void);";
      has source {|puts(agx_entry() ? "true" : "false")|};
      lacks source "argv";
      let source = CliLink.wrapper_source Lower.Nat_result ~arena:0 in
      has source {|printf("%" PRId64 "\n", agx_entry())|});
  it "should call an entry over naturals once per bounded batch input"
    (fun () ->
      let source = CliLink.wrapper_source Lower.Nat_function ~arena:0 in
      has source "extern int64_t agx_entry_nat(int64_t);";
      has source "values[i] = agx_entry_nat(values[i]);";
      has source "if (count == 4096";
      has source {|printf("%" PRId64 "\n", values[i])|};
      lacks source "agx_entry_data");
  it "should give an allocating entry a static arena of the requested bytes"
    (fun () ->
      let source = CliLink.wrapper_source Lower.Bool_function ~arena:256 in
      has source "extern int64_t agx_entry_data(int64_t, uint8_t *);";
      has source "static uint64_t arena[32];";
      has source "agx_entry_data(values[i], (uint8_t *)arena)";
      has source {|puts(values[i] ? "true" : "false")|})
