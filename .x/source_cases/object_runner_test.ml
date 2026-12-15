(* Test-only host harness for independently executing an AOT object. *)
let run bytes =
  Exec.with_directory (fun directory ->
      let object_path = Filename.concat directory "entry.o" in
      let wrapper = Filename.concat directory "main.c" in
      let executable = Filename.concat directory "program" in
      Out_channel.with_open_bin object_path (fun ch ->
          Out_channel.output_string ch bytes);
      Out_channel.with_open_text wrapper (fun ch ->
          Out_channel.output_string ch
            {|#include <inttypes.h>
#include <stdio.h>
extern int64_t agx_entry(void);
int main(void) { printf("%" PRId64 "\n", agx_entry()); return 0; }
|});
      let linked = Exec.run [ "cc"; wrapper; object_path; "-o"; executable ] in
      Test.require (linked.status = Exec.Exited 0) linked.stderr;
      let ran = Exec.run [ executable ] in
      Test.require (ran.status = Exec.Exited 0) ran.stderr;
      Int64.of_string (String.trim ran.stdout))

let check_cases cases ~lower =
  let program = Cranelift.create () in
  let entry = Cranelift.declare program ~parameters:0 in
  let first, _ = Cranelift.block entry ~parameters:0 in
  let rec check block index = function
    | [] -> Cranelift.return block (Cranelift.iconst block 0)
    | (name, expected) :: rest ->
        let actual = Cranelift.call block (lower program name) [||] in
        let differs =
          Cranelift.compare block Cranelift.Not_equal actual
            (Cranelift.iconst block expected)
        in
        let failure, _ = Cranelift.block entry ~parameters:0 in
        let next, _ = Cranelift.block entry ~parameters:0 in
        Cranelift.branch block differs ~yes:failure ~no:next;
        Cranelift.return failure (Cranelift.iconst failure index);
        check next (index + 1) rest
  in
  check first 1 cases;
  match run (Cranelift.object_code program ~entry) with
  | 0L -> ()
  | index when index > 0L && index <= Int64.of_int (List.length cases) ->
      let name, _ = List.nth cases (Int64.to_int index - 1) in
      Test.failf "linked object disagreed with case %s" name
  | index -> Test.failf "linked object returned an invalid case index %Ld" index
