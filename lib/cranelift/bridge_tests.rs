use super::commands::{AND, Mode, Program, SUB};
use super::{agx_aot_build_v2, agx_aot_free_v2, compile_with};

fn compile(words: &[i64], mode: Mode) -> Result<Vec<u8>, String> {
    compile_with(words, mode, 0)
}

fn constant() -> Vec<i64> {
    vec![1, 1, 0, 15, 0, 1, 1, 0, 0, 2, 0, 0, 42, 11, 0]
}

#[test]
fn truncated_commands_never_reach_codegen() {
    let words = constant();
    for end in 0..words.len() {
        for mode in [Mode::Object, Mode::Dump] {
            assert!(compile(&words[..end], mode).is_err());
        }
    }
}

#[test]
fn foreign_abi_rejects_unknown_modes_and_null_inputs() {
    let words = constant();
    for mode in [-1, 0, 6, i32::MAX] {
        let output = unsafe { agx_aot_build_v2(words.as_ptr(), words.len(), mode) };
        assert_ne!(output.status, 0);
        unsafe {
            agx_aot_free_v2(output);
        }
    }
    let output = unsafe { agx_aot_build_v2(std::ptr::null(), 0, 0) };
    assert_ne!(output.status, 0);
    unsafe {
        agx_aot_free_v2(output);
    }
}

#[test]
fn duplicate_values_and_out_of_range_operands_are_rejected() {
    let mut words = constant();
    words[11] = 1;
    assert!(compile(&words, Mode::Object).is_err());
    let mut words = constant();
    words[14] = 1;
    assert!(compile(&words, Mode::Object).is_err());
}

#[test]
fn host_object_contains_code() {
    assert!(!compile(&constant(), Mode::Object).unwrap().is_empty());
}

// First state component is fuel, second is a countdown from the input.
// Values 11 and 12 are deliberately unused copies of the guard constants.
fn countdown(fuel: i64) -> Vec<i64> {
    let mut words = vec![1, 1, 0, 0, 1, 13, 4, 0];
    words.extend([1, 4, 0, 0, 1, fuel, 0, 11, 0, 0, 12, 1, 9, 1, 2, 1, 0]);
    words.extend([2, 5, 2, 3, 0, 4, 0]);
    words.extend([7, 5, 1, 3, 4, 7, 6, 1, 2, 4, 4, 7, 5, 6, 10, 7, 2, 3]);
    words.extend([0, 4, 0, 8, 1, 2, 9, 2, 8, 2, 10, 3, 8, 9, 1, 2, 9, 10]);
    words.extend([0, 1, 11, 3]);
    words[3] = words.len() as i64;
    words
}

const UNARY: [Mode; 3] = [Mode::Unary, Mode::UnaryObject, Mode::UnaryDump];

#[test]
fn unary_loop_bounds_are_inclusive_and_independent_of_state() {
    for mode in UNARY {
        for fuel in [1, 4096] {
            assert!(!compile(&countdown(fuel), mode).unwrap().is_empty());
        }
        for fuel in [i64::MIN, -1, 0, 4097, i64::MAX] {
            assert!(Program::read(&countdown(fuel), mode, 0).is_err());
        }
        let words = countdown(7);
        for end in 0..words.len() {
            let mut truncated = words[..end].to_vec();
            if end >= 4 {
                truncated[3] = end as i64;
            }
            assert!(Program::read(&truncated, mode, 0).is_err());
        }
    }
}

#[test]
fn single_loop_guard_requires_two_terminal_arms() {
    let guarded = |yes, no, first: &[i64], second: &[i64]| {
        let mut words = countdown(7);
        words.truncate(words.len() - 4);
        words[6] = 6;
        words.extend([0, 1, 10, 5, yes, no]);
        words.extend(first);
        words.extend(second);
        words[3] = words.len() as i64;
        words
    };
    let done = [0, 1, 11, 3];
    let jump = [0, 1, 9, 1, 2, 2, 3];
    for mode in UNARY {
        assert!(
            !compile(&guarded(4, 5, &done, &done), mode)
                .unwrap()
                .is_empty()
        );
        for words in [
            guarded(1, 5, &done, &done),
            guarded(4, 3, &done, &done),
            guarded(4, 5, &jump, &done),
            guarded(4, 5, &done, &jump),
        ] {
            assert!(Program::read(&words, mode, 0).is_err());
        }
    }
}

// Repeat the input countdown, carrying the prior header's fuel.
// Each new start also defines an unused constant to test fuel resets.
fn countdowns(count: usize, guarded: bool) -> Vec<i64> {
    let mut words = countdown(4096);
    let mut fuel = 2;
    for _ in 1..count {
        let h = words[6] + 2;
        let f = words[5];
        words.truncate(words.len() - 4);
        words.extend([0, 1, 10, fuel + 3, h - 2, h - 1]);
        words.extend([0, 1, 11, fuel + 1]);
        words.extend([0, 2, 0, f + 9, 4096, 9, h, 2, fuel, 0]);
        words.extend([2, 5, f, f + 1, 0, f + 2, 0]);
        words.extend([7, f + 3, 1, f + 1, f + 2]);
        words.extend([7, f + 4, 1, f, f + 2]);
        words.extend([AND, f + 5, f + 3, f + 4, 10, f + 5, h + 1, h + 2]);
        words.extend([0, 4, 0, f + 6, 1]);
        words.extend([SUB, f + 7, f, f + 6, SUB, f + 8, f + 1, f + 6]);
        words.extend([9, h, 2, f + 7, f + 8]);
        words.extend([0, 1, 11, f + 1]);
        words[5] += 10;
        words[6] += 5;
        fuel = f;
    }
    if guarded {
        let error = words[6];
        words.truncate(words.len() - 4);
        words.extend([0, 1, 10, fuel + 3, error, error + 1]);
        words.extend([0, 1, 11, fuel + 1, 0, 1, 11, fuel]);
        words[6] += 2;
    }
    words[3] = words.len() as i64;
    words
}

#[test]
fn sequential_loops_share_one_budget_in_all_unary_modes() {
    for mode in UNARY {
        for guarded in [false, true] {
            for count in [2, 8] {
                assert!(
                    !compile(&countdowns(count, guarded), mode)
                        .unwrap()
                        .is_empty()
                );
            }
            assert!(Program::read(&countdowns(9, guarded), mode, 0).is_err());
        }
    }
}

fn reject_edit(mut words: Vec<i64>, before: &[i64], after: &[i64]) {
    let start = words
        .windows(before.len())
        .position(|w| w == before)
        .unwrap();
    words.splice(start..start + before.len(), after.iter().copied());
    words[3] = words.len() as i64;
    for mode in UNARY {
        assert!(
            Program::read(&words, mode, 0).is_err(),
            "accepted {after:?}"
        );
    }
}

fn nested_countdown() -> Vec<i64> {
    let mut words = vec![1, 1, 0, 0, 1, 20, 9, 0];
    // The outer header passes its fuel v2 and countdown v3 to the child.
    words.extend([1, 2, 0, 0, 1, 4096, 9, 1, 2, 1, 0]);
    words.extend([2, 1, 2, 3, 9, 2, 2, 2, 3]);
    // The child spends one unit of v4 per step of v5.
    words.extend([2, 5, 4, 5, 0, 6, 0]);
    words.extend([7, 7, 1, 5, 6, 7, 8, 1, 4, 6]);
    words.extend([AND, 9, 7, 8, 10, 9, 3, 4]);
    words.extend([0, 4, 0, 10, 1, SUB, 11, 4, 10, SUB, 12, 5, 10]);
    words.extend([9, 2, 2, 11, 12]);
    // A nonzero child countdown at exit means the budget ran out.
    words.extend([0, 1, 10, 7, 5, 6]);
    words.extend([0, 1, 11, 5]);
    // Both the outer guard and its decrement must use the remaining v4.
    words.extend([0, 5, 0, 13, 0]);
    words.extend([7, 14, 1, 3, 13, 7, 15, 1, 4, 13]);
    words.extend([AND, 16, 14, 15, 10, 16, 7, 8]);
    words.extend([0, 4, 0, 17, 1, SUB, 18, 4, 17, SUB, 19, 3, 17]);
    words.extend([9, 1, 2, 18, 19]);
    words.extend([0, 1, 11, 4]);
    words[3] = words.len() as i64;
    words
}

#[test]
fn nested_loops_hand_remaining_fuel_back_to_the_parent() {
    let words = nested_countdown();
    for mode in UNARY {
        assert!(!compile(&words, mode).unwrap().is_empty());
    }
}

#[test]
fn nested_loops_reject_stale_fuel_and_misdirected_edges() {
    let reject = |before: &[i64], after: &[i64]| {
        reject_edit(nested_countdown(), before, after);
    };
    // Reject refills, using the countdown as fuel and reusing old fuel.
    reject(&[9, 2, 2, 2, 3], &[9, 2, 2, 1, 3]);
    reject(&[9, 2, 2, 2, 3], &[9, 2, 2, 3, 2]);
    reject(&[7, 8, 1, 4, 6], &[7, 8, 1, 2, 6]);
    reject(&[SUB, 11, 4, 10], &[SUB, 11, 2, 10]);
    reject(&[7, 15, 1, 4, 13], &[7, 15, 1, 2, 13]);
    reject(&[SUB, 18, 4, 17], &[SUB, 18, 2, 17]);
    reject(&[9, 1, 2, 18, 19], &[9, 1, 2, 4, 19]);
    // Neither backedge may jump to the other header or bypass a guard.
    reject(&[9, 2, 2, 2, 3], &[9, 1, 2, 2, 3]);
    reject(&[10, 9, 3, 4], &[10, 9, 7, 4]);
    reject(&[9, 2, 2, 11, 12], &[9, 1, 2, 11, 12]);
    reject(&[10, 7, 5, 6], &[10, 7, 5, 7]);
    reject(&[0, 1, 11, 5], &[0, 1, 9, 1, 2, 4, 3]);
    reject(&[10, 16, 7, 8], &[10, 16, 3, 8]);
    reject(&[9, 1, 2, 18, 19], &[9, 2, 2, 18, 19]);
}

#[test]
fn sequential_loops_refuse_fuel_resets_and_cross_loop_jumps() {
    let reject = |before: &[i64], after: &[i64]| {
        reject_edit(countdowns(3, true), before, after);
    };
    // No reset from the original constant, unrelated state or local constant.
    for replacement in [1, 3, 22] {
        reject(&[9, 6, 2, 2, 0], &[9, 6, 2, replacement, 0]);
    }
    // The third loop cannot reuse the first header's remaining fuel.
    reject(&[9, 11, 2, 13, 0], &[9, 11, 2, 2, 0]);
    reject(&[9, 6, 2, 2, 0], &[9, 1, 2, 2, 0]);
    reject(&[10, 18, 7, 8], &[10, 18, 2, 8]);
    reject(&[10, 16, 9, 10], &[10, 16, 9, 5]);
    reject(&[9, 6, 2, 20, 21], &[9, 1, 2, 20, 21]);
    reject(&[2, 20, 13, 19], &[2, 20, 2, 19]);
    reject(&[7, 17, 1, 13, 15], &[7, 17, 1, 2, 15]);
}

#[test]
fn unary_loop_checks_exact_operands_and_all_control_transfers() {
    let reject = |before: &[i64], after: &[i64]| reject_edit(countdown(7), before, after);
    // The first jump must supply a literal and exactly the header's arity.
    reject(&[9, 1, 2, 1, 0], &[9, 1, 2, 0, 1]);
    reject(&[9, 1, 2, 1, 0], &[9, 1, 0]);
    reject(&[9, 1, 2, 1, 0], &[9, 0, 1, 0]);
    // A call producing keep is forbidden even with an intact guard.
    reject(&[7, 5, 1, 3, 4], &[8, 5, 0, 1, 3]);
    for cmp in [[7, 6, 0, 2, 4], [7, 6, 1, 3, 4], [7, 6, 1, 2, 11]] {
        reject(&[7, 6, 1, 2, 4], &cmp);
    }
    reject(&[0, 4, 0, 7], &[0, 4, 1, 7]);
    reject(&[4, 7, 5, 6], &[5, 7, 5, 6]);
    reject(&[4, 7, 5, 6], &[4, 7, 6, 5]);
    reject(&[10, 7, 2, 3], &[10, 5, 2, 3]);
    reject(&[10, 7, 2, 3], &[10, 7, 3, 2]);
    // A decoy decrement must never justify an unrelated backedge value.
    reject(&[0, 8, 1], &[0, 8, 0]);
    for sub in [[1, 9, 2, 8], [2, 9, 3, 8], [2, 9, 2, 12]] {
        reject(&[2, 9, 2, 8], &sub);
    }
    reject(&[9, 1, 2, 9, 10], &[9, 1, 2, 2, 9]);
    reject(&[9, 1, 2, 9, 10], &[9, 1, 0]);
    reject(&[9, 1, 2, 9, 10], &[9, 2, 0]);
    reject(&[11, 3], &[9, 3, 0]);
}

#[test]
fn unary_requires_one_argument_and_refuses_single_block_control_transfer() {
    let mut words = vec![1, 1, 0, 13, 1, 1, 1, 0, 1, 1, 0, 11, 0];
    assert!(!compile(&words, Mode::Unary).unwrap().is_empty());
    assert!(!compile(&words, Mode::UnaryObject).unwrap().is_empty());
    assert!(compile(&constant(), Mode::UnaryObject).is_err());
    assert!(!compile(&words, Mode::UnaryDump).unwrap().is_empty());
    assert!(compile(&constant(), Mode::UnaryDump).is_err());
    assert!(compile(&words, Mode::Object).is_err());
    assert!(compile(&constant(), Mode::Unary).is_err());
    words.splice(11.., [9, 0, 1, 0]);
    words[3] = words.len() as i64;
    assert!(
        compile(&words, Mode::Unary)
            .unwrap_err()
            .contains("straight-line")
    );
    assert!(compile(&words, Mode::UnaryObject).is_err());
    words.splice(11.., [8, 1, 0, 1, 0, 11, 1]);
    words[3] = words.len() as i64;
    words[5] = 2;
    words[9] = 2;
    assert!(
        compile(&words, Mode::Unary)
            .unwrap_err()
            .contains("straight-line")
    );
}
