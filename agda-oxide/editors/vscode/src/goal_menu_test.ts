import { describe, expect, it } from "vite-plus/test";
import { lensActions, quickActions, quickFills } from "./goal_menu";
import type { Goal } from "./protocol";

const goal = (contents?: string): Goal => ({
  id: "3",
  range: { start: { line: 4, character: 9 }, end: { line: 4, character: 16 } },
  type: { text: "Nat" },
  context: [],
  contents,
});

const all = new Set([
  "ag2o.give",
  "ag2o.refine",
  "ag2o.caseSplit",
  "ag2o.auto",
  "ag2o.inferType",
  "ag2o.normalize",
  "ag2o.goalTypeAndContext",
]);

describe("Goal menus", () => {
  it("should put the goal's id and the frequent commands on its lens row", () => {
    expect(lensActions(goal(), all, true).map((action) => action.title)).toEqual([
      "$(target) ?3",
      "Auto",
      "Give",
      "Refine",
      "Split",
      "Type",
    ]);
  });

  it("should name a later goal of the same line only", () => {
    expect(lensActions(goal(), all, false).map((action) => action.command)).toEqual([
      "ag2o.goal.show",
    ]);
  });

  it("should offer only what the server implements", () => {
    const titles = lensActions(goal(), new Set(["ag2o.solveOne", "ag2o.give"]), true).map(
      (action) => action.title,
    );
    expect(titles).toEqual(["$(target) ?3", "Auto", "Give"]);
    expect(quickActions(goal("x"), new Set(), undefined)).toEqual([]);
  });

  it("should lead the quick fixes with the checked fills, the first preferred", () => {
    const fills = {
      version: 1,
      fills: ["refl", "sym refl", "trans refl refl", "cong id refl"].map((text) => ({ text })),
    };
    const actions = quickActions(goal(), all, fills);
    const filled = actions.filter((action) => action.title.startsWith("Fill"));
    expect(filled).toHaveLength(quickFills);
    expect(filled[0]).toMatchObject({
      title: "Fill ?3 with refl",
      command: "ag2o.goal.give",
      expression: "refl",
      preferred: true,
    });
    expect(filled[1].preferred).toBe(false);
  });

  it("should act on a goal's contents when it has some", () => {
    const titles = quickActions(goal("suc n"), all, undefined).map((action) => action.title);
    expect(titles).toEqual([
      "Give suc n",
      "Refine ?3 with suc n",
      "Auto: search for a term for ?3",
      "Case split on suc n",
      "Show the type and context of ?3",
      "Infer the type of suc n",
      "Normalise suc n",
    ]);
  });
});
