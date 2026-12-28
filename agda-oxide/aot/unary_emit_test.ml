module Programs = Unary_programs_test
module Lower = Lower_unary

let describe, require = Test.(describe, require)
let front_end = Nat_erased.front_end

let run () =
  describe "unary loop emission" @@ fun it ->
  it "should emit wide loop and branch schedules with the input guard"
    (fun () ->
      List.iter
        (fun source ->
          let checked = source () in
          let entry = Check.Hir.global_count checked - 1 in
          require
            (Result.is_ok
               (Lower.object_code ~front_end ~max_bytes:max_int checked ~entry))
            "wide object")
        [
          Programs.arena_loop;
          Programs.wide_loops;
          Programs.wide_branch;
          Programs.full_state;
        ])
