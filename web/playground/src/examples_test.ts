import { describe, expect, it } from "vite-plus/test";
import manifest from "../examples/dune?raw";
import workspace from "../../../agda-oxide/workspace/workspace.ml?raw";
import { blankPath, catalogOf } from "./example_catalog";
import { exampleLabels, fieldNames, initialExample } from "./example_labels";
import interactiveSuite from "../../../agda-oxide/editors/examples/examples.json?raw";
import { examples, initial, interactiveField, sources } from "./examples";

const byName = (a: string, b: string) => (a < b ? -1 : a > b ? 1 : 0);
const modules = Object.keys(sources).sort(byName);
// The interactive proving modules have holes, so no native rule checks them
// alone; the editors' examples suite checks each hole and its solution.
const inField = (path: string) => path.startsWith(`${interactiveField}/`);
const checkedModules = modules.filter((path) => !inField(path));
const checkedExamples = examples.filter(({ path }) => !inField(path));
const interactive = JSON.parse(interactiveSuite) as { examples: { module: string }[] };
const groups = import.meta.glob<string>("../examples/*/checks.dune", {
  query: "?raw",
  import: "default",
  eager: true,
});
const include = /^\(include (\w+\/checks\.dune)\)$/gm;
const rules = manifest.replace(include, (_, path: string) => groups[`../examples/${path}`]);

function checkedPaths(source: string) {
  return [...source.matchAll(/%\{dep:([\w/]+\.agda)\}/g)].map(([, path]) => path);
}

// Both lessons must work as standalone files. Compare the shared definitions
// up to the blank line after the last declaration, including all its clauses.
function definitions(id: string, first: string, last: string) {
  const source = examples.find((example) => example.id === id)?.source ?? "";
  const start = source.indexOf(first);
  const final = source.indexOf(last, start);
  const end = source.indexOf("\n\n", final);
  expect(start).toBeGreaterThanOrEqual(0);
  expect(final).toBeGreaterThan(start);
  expect(end).toBeGreaterThan(final);
  return source.slice(start, end);
}

describe("Playground examples", () => {
  it("should prove both JSON laws for exactly the same parser and printer", () => {
    const parser = (id: string) => definitions(id, "infixr 4 _,_", "parse : Input → Maybe JSON");
    expect(parser("json_soundness")).toEqual(parser("json_parser"));
  });

  it("should verify search on the same tree type used for insertion and deletion", () => {
    const tree = (id: string) => definitions(id, "infix 4 _<_", "data RB (");
    const search = (id: string) => definitions(id, "data _∈_", "member : ∀");
    expect(tree("red_black_search")).toEqual(tree("red_black_trees"));
    expect(search("red_black_search")).toEqual(search("red_black_trees"));
  });

  it("should list every example module exactly once, by field", () => {
    expect(examples.map(({ path }) => path).sort(byName)).toEqual(modules);
    const fields = examples.slice(0, -1).map(({ path }) => path.split("/")[0]);
    expect(fields).toEqual([...fields].sort(byName));
    expect(examples.at(-1)?.path).toBe(blankPath);
  });

  it("should number the examples from 01 within each field, in label order", () => {
    const order = Object.keys(exampleLabels);
    for (const field of new Set(examples.map(({ group }) => group?.number))) {
      const members = examples.filter(({ group }) => group?.number === field);
      if (field === undefined) continue;
      expect(members.map(({ number }) => number)).toEqual(
        members.map((_, index) => String(index + 1).padStart(2, "0")),
      );
      const positions = members.map(({ id }) => order.indexOf(id));
      expect(positions).toEqual([...positions].sort((a, b) => a - b));
    }
    expect(examples.at(-1)?.number).toBe("");
  });

  it("should reject misnumbered fields, malformed names, and missing labels", () => {
    const catalog = (paths: string[]) => catalogOf(paths, { exampleLabels, fieldNames });
    expect(catalog(["01_foundations/vectors.agda", blankPath]).map(({ number }) => number)).toEqual(
      ["01", ""],
    );
    expect(() => catalog(["02_foundations/vectors.agda"])).toThrow("should be numbered 01");
    expect(() => catalog(["01_foundations/vectors.agda", "03_algorithms/sorting.agda"])).toThrow(
      "should be numbered 02",
    );
    expect(() => catalog(["01_foundations/vectors.agda", "02_algorithms/vectors.agda"])).toThrow(
      "used twice",
    );
    expect(() => catalog(["01_foundations/unknown.agda"])).toThrow("No label for unknown");
    expect(() => catalog(["01_unknown/vectors.agda"])).toThrow("No label for unknown");
    expect(() => catalog(["01_foundations/Vectors.agda"])).toThrow("is not NN_field");
    expect(() => catalog(["01_foundations/x/vectors.agda"])).toThrow("is not NN_field");
    expect(() => catalog(["foundations/vectors.agda"])).toThrow("is not NN_snake_case");
  });

  it("should label exactly the fields and modules in use", () => {
    const fieldsInUse = new Set(
      modules.filter((path) => path !== blankPath).map((path) => path.split("/")[0].slice(3)),
    );
    expect(Object.keys(fieldNames).sort(byName)).toEqual([...fieldsInUse].sort(byName));
    expect(Object.keys(exampleLabels).sort(byName)).toEqual(
      examples.map(({ id }) => id).sort(byName),
    );
  });

  it("should open on the vectors module and close with the blank module", () => {
    expect([initialExample, initial.id]).toEqual(["vectors", "vectors"]);
    expect([examples.at(-1)?.id, examples.at(-1)?.group]).toEqual(["blank", undefined]);
    expect(examples.slice(0, -1).filter(({ group }) => !group)).toEqual([]);
  });

  it("should include each field's native checks in menu order", () => {
    const fields = new Set(checkedExamples.slice(0, -1).map(({ path }) => path.split("/")[0]));
    const included = [...manifest.matchAll(include)].map(([, path]) => path);
    expect(included).toEqual([...fields].map((field) => `${field}/checks.dune`));
    expect(Object.keys(groups).sort(byName)).toEqual(included.map((path) => `../examples/${path}`));
    for (const field of fields) {
      const paths = checkedPaths(groups[`../examples/${field}/checks.dune`]);
      const members = examples.filter(({ path }) => path.startsWith(`${field}/`));
      expect(paths).toEqual(members.map(({ path }) => path));
    }
  });

  it("should check every example module natively in menu order", () => {
    expect(checkedPaths(rules)).toEqual(checkedExamples.map(({ path }) => path));
  });

  it("should check them natively with the playground worker's step budget", () => {
    const budget = workspace.match(/^let default_max_steps = ([\d_]+)$/m)?.[1]?.replaceAll("_", "");
    const checks = [...rules.matchAll(/ check\n(?:\s+--max-steps\n\s+(\d+)\n)?/g)];
    expect(checks.map(([, steps]) => steps)).toEqual(checkedModules.map(() => budget));
  });

  it("should list the interactive proving modules in the order of their suite", () => {
    const listed = examples.filter(({ path }) => inField(path)).map(({ id }) => id);
    expect(listed).toEqual(interactive.examples.map(({ module }) => module));
  });

  it("should give each example a distinct title and a sentence of description", () => {
    const titles = examples.map(({ title }) => title);
    expect(new Set(titles).size).toBe(titles.length);
    for (const { description } of examples) expect(description).toMatch(/^[A-Z0-9].*\.$/);
  });

  it("should name every module after its file", () => {
    for (const { id, source } of examples) {
      expect([id, source.match(/^module (\S+) where$/m)?.[1]]).toEqual([id, id]);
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
