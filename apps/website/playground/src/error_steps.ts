// Stepping through a revision's errors from the diagnostics panel: the
// label says where the editor stands, and the buttons move to the previous
// or next error, wrapping around.

import type { Diagnostic } from "./checker";

/** The position after a step of [direction] from [current] among [count]
 * errors. Before the first step, Next goes to the first error and Previous
 * to the last. */
export function step(current: number | null, count: number, direction: 1 | -1) {
  if (count === 0) return null;
  if (current === null) return direction === 1 ? 0 : count - 1;
  return (((current + direction) % count) + count) % count;
}

/** The label of the stepper: the count before any step, then the place. */
export function stepLabel(current: number | null, count: number) {
  const errors = `${count} ${count === 1 ? "error" : "errors"}`;
  return current === null ? errors : `Error ${current + 1} of ${count}`;
}

export type ErrorStepper = {
  bar: HTMLElement;
  label: HTMLElement;
  previous: HTMLButtonElement;
  next: HTMLButtonElement;
};

export function connectErrorSteps(
  { bar, label, previous, next }: ErrorStepper,
  jump: (diagnostic: Diagnostic) => void,
) {
  let errors: readonly Diagnostic[] = [];
  let current: number | null = null;

  function show() {
    bar.hidden = errors.length === 0;
    label.textContent = stepLabel(current, errors.length);
  }

  function move(direction: 1 | -1) {
    current = step(current, errors.length, direction);
    show();
    if (current !== null) jump(errors[current]);
  }

  previous.addEventListener("click", () => move(-1));
  next.addEventListener("click", () => move(1));

  return function update(diagnostics: readonly Diagnostic[]) {
    errors = diagnostics.filter(({ severity }) => severity === 1);
    current = null;
    show();
  };
}
