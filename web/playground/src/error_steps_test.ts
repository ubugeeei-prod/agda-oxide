import { describe, expect, it } from "vite-plus/test";
import { step, stepLabel } from "./error_steps";

describe("error steps", () => {
  it("should start at the first or the last error", () => {
    expect(step(null, 3, 1)).toBe(0);
    expect(step(null, 3, -1)).toBe(2);
  });

  it("should wrap around in both directions", () => {
    expect(step(2, 3, 1)).toBe(0);
    expect(step(0, 3, -1)).toBe(2);
    expect(step(1, 3, 1)).toBe(2);
  });

  it("should have nowhere to go without errors", () => {
    expect(step(null, 0, 1)).toBeNull();
  });

  it("should count the errors, then say which one is shown", () => {
    expect(stepLabel(null, 1)).toBe("1 error");
    expect(stepLabel(null, 3)).toBe("3 errors");
    expect(stepLabel(1, 3)).toBe("Error 2 of 3");
  });
});
