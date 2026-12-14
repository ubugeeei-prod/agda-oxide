import { describe, expect, it } from "vite-plus/test";
import rules from "../examples/dune?raw";
import workspace from "../../../agda-oxide/workspace/workspace.ml?raw";
import { blankPath, catalogOf } from "./example_catalog";
import { exampleLabels, fieldNames, initialExample, topicNames } from "./example_labels";
import { examples, initial, sources } from "./examples";

const byName = (a: string, b: string) => (a < b ? -1 : a > b ? 1 : 0);
const modules = Object.keys(sources).sort(byName);

describe("Playground examples", () => {
  it("should list every example module exactly once, in path order", () => {
    expect(examples.map(({ path }) => path)).toEqual([
      ...modules.filter((path) => path !== blankPath),
      blankPath,
    ]);
    const ids = examples.map(({ id }) => id);
    expect(new Set(ids).size).toBe(ids.length);
  });

  it("should number the examples by their directories", () => {
    for (const { path, number } of examples.slice(0, -1)) {
      const positions = path
        .split("/")
        .slice(0, 3)
        .map((name) => Number(name.slice(0, 2)));
      expect([path, number]).toEqual([path, positions.join(".")]);
    }
    expect(examples.at(-1)?.number).toBe("");
  });

  it("should reject a layout whose numbers skip, repeat, or lack labels", () => {
    const at = (path: string) => `${path}/Example.agda`;
    const valid = [at("01_foundations/01_agda_basics/01_vectors"), blankPath];
    expect(catalogOf(valid).map(({ number }) => number)).toEqual(["1.1.1", ""]);
    expect(() => catalogOf([at("01_foundations/01_agda_basics/02_vectors")])).toThrow(
      "should be numbered 01",
    );
    expect(() =>
      catalogOf([
        at("01_foundations/01_agda_basics/01_vectors"),
        at("01_foundations/01_agda_basics/01_words"),
      ]),
    ).toThrow("should be numbered 02");
    expect(() => catalogOf([at("02_algorithms/01_sorting/01_sorting")])).toThrow(
      "should be numbered 01",
    );
    expect(() => catalogOf([at("01_foundations/01_agda_basics/01_unknown")])).toThrow(
      "No label for unknown",
    );
    expect(() => catalogOf([at("01_Foundations/01_agda_basics/01_vectors")])).toThrow(
      "is not NN_snake_case",
    );
    expect(() => catalogOf(["01_foundations/01_vectors/Example.agda"])).toThrow(
      "is not NN_field/NN_topic/NN_id/Example.agda",
    );
  });

  it("should label exactly the directories in use", () => {
    const slugs = (level: number) =>
      [
        ...new Set(
          modules
            .filter((path) => path !== blankPath)
            .map((path) => path.split("/")[level].slice(3)),
        ),
      ].sort(byName);
    expect(Object.keys(fieldNames).sort(byName)).toEqual(slugs(0));
    expect(Object.keys(topicNames).sort(byName)).toEqual(slugs(1));
    expect(Object.keys(exampleLabels).sort(byName)).toEqual(
      examples.map(({ id }) => id).sort(byName),
    );
  });

  it("should open on the vectors module and close with the blank module", () => {
    expect([initialExample, initial.id]).toEqual(["vectors", "vectors"]);
    expect([examples.at(-1)?.id, examples.at(-1)?.group]).toEqual(["blank", undefined]);
    expect(examples.slice(0, -1).filter(({ group, section }) => !group || !section)).toEqual([]);
  });

  it("should check every example module natively", () => {
    const checked = [...rules.matchAll(/%\{dep:([\w/]+\/Example\.agda)\}/g)].map(
      ([, path]) => path,
    );
    expect(checked.sort(byName)).toEqual(modules);
  });

  it("should check them natively with the playground worker's step budget", () => {
    const budget = workspace.match(/^let default_max_steps = ([\d_]+)$/m)?.[1]?.replaceAll("_", "");
    const checks = [...rules.matchAll(/ check\n(?:\s+--max-steps\n\s+(\d+)\n)?/g)];
    expect(checks.map(([, steps]) => steps)).toEqual([budget, budget]);
  });

  it("should give each example a distinct title and a sentence of description", () => {
    const titles = examples.map(({ title }) => title);
    expect(new Set(titles).size).toBe(titles.length);
    for (const { description } of examples) expect(description).toMatch(/^[A-Z0-9].*\.$/);
  });

  it("should name every module after the playground document", () => {
    for (const { id, source } of examples) {
      expect([id, source.match(/^module (\S+) where$/m)?.[1]]).toEqual([id, "Example"]);
    }
  });

  it("should import only builtin modules with explicit names", () => {
    for (const { id, source } of examples) {
      for (const [line, opened, name] of source.matchAll(/^(open )?import (\S+).*$/gm)) {
        expect([id, name.startsWith("Agda.Builtin.") || name.startsWith("Agda.Primitive")]).toEqual(
          [id, true],
        );
        if (opened) expect([id, line]).toEqual([id, expect.stringContaining(" using (")]);
      }
    }
  });
});
