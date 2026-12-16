import { describe, expect, it } from "vite-plus/test";
import { goalAt, neighbourGoal, noFeatures, parseFeatures, type Goal } from "./protocol";

function goal(id: string, line: number, start: number, end: number): Goal {
  return {
    id,
    range: { start: { line, character: start }, end: { line, character: end } },
    type: { text: "A" },
    context: [],
  };
}

describe("ag2o protocol", () => {
  it("should parse the advertised features", () => {
    const features = parseFeatures({
      experimental: {
        ag2o: {
          version: 1,
          infoview: true,
          abbreviations: true,
          explore: false,
          commands: ["ag2o.give", 3],
        },
      },
    });
    expect(features.version).toBe(1);
    expect(features.infoview).toBe(true);
    expect([...features.commands]).toEqual(["ag2o.give"]);
    expect([...features.flags]).toEqual(["abbreviations"]);
  });

  it("should degrade without the extension or with an unknown version", () => {
    expect(parseFeatures(undefined)).toBe(noFeatures);
    expect(parseFeatures({ experimental: {} })).toBe(noFeatures);
    expect(parseFeatures({ experimental: { ag2o: [] } })).toBe(noFeatures);
    expect(parseFeatures({ experimental: { ag2o: { version: 2, infoview: true } } })).toBe(
      noFeatures,
    );
  });

  it("should find the goal at a position, both ends included", () => {
    const goals = [goal("0", 1, 4, 5), goal("1", 2, 0, 10), goal("2", 2, 3, 6)];
    expect(goalAt(goals, { line: 1, character: 4 })?.id).toBe("0");
    expect(goalAt(goals, { line: 1, character: 5 })?.id).toBe("0");
    expect(goalAt(goals, { line: 1, character: 6 })).toBeUndefined();
    expect(goalAt(goals, { line: 2, character: 4 })?.id).toBe("2");
    expect(goalAt(goals, { line: 2, character: 8 })?.id).toBe("1");
  });

  it("should move to the next and previous goals, wrapping around", () => {
    const goals = [goal("1", 5, 0, 1), goal("0", 1, 0, 1)];
    expect(neighbourGoal(goals, { line: 0, character: 0 }, 1)?.id).toBe("0");
    expect(neighbourGoal(goals, { line: 1, character: 0 }, 1)?.id).toBe("1");
    expect(neighbourGoal(goals, { line: 6, character: 0 }, 1)?.id).toBe("0");
    expect(neighbourGoal(goals, { line: 6, character: 0 }, -1)?.id).toBe("1");
    expect(neighbourGoal(goals, { line: 5, character: 0 }, -1)?.id).toBe("0");
    expect(neighbourGoal(goals, { line: 0, character: 0 }, -1)?.id).toBe("1");
    expect(neighbourGoal([], { line: 0, character: 0 }, 1)).toBeUndefined();
  });
});
