import { describe, expect, it } from "vite-plus/test";
import { Timeline } from "./timeline";

describe("Timeline", () => {
  it("should record distinct states in order and skip repeats", () => {
    const timeline = new Timeline<string>(4);
    expect(timeline.push("a", "a", 1)).toBe(true);
    expect(timeline.push("a again", "a", 2)).toBe(false);
    expect(timeline.push("b", "b", 3)).toBe(true);
    expect(timeline.length).toBe(2);
    expect(timeline.latest?.state).toBe("b");
  });

  it("should drop the oldest unpinned state past its limit", () => {
    const timeline = new Timeline<number>(3);
    for (let k = 0; k < 3; k++) timeline.push(k, String(k), k);
    expect(timeline.toggle(0)).toBe(true);
    timeline.push(3, "3", 3);
    expect(Array.from({ length: timeline.length }, (_, k) => timeline.at(k)!.state)).toEqual([
      0, 2, 3,
    ]);
    expect(timeline.pinned()).toEqual([0]);
  });

  it("should keep the latest state when all others are pinned", () => {
    const timeline = new Timeline<number>(2);
    timeline.push(0, "0", 0);
    timeline.push(1, "1", 1);
    expect(timeline.toggle(0)).toBe(true);
    expect(timeline.toggle(1)).toBe(false);
    timeline.push(2, "2", 2);
    expect(Array.from({ length: timeline.length }, (_, k) => timeline.at(k)!.state)).toEqual([
      0, 2,
    ]);
  });

  it("should reject a limit below two", () => {
    expect(() => new Timeline(1)).toThrow(RangeError);
  });
});
