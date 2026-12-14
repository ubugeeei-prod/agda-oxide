import { describe, expect, it } from "vite-plus/test";
import { catalog } from "./example_catalog";
import rules from "../examples/dune?raw";
import { examples, sourcePath, sources } from "./examples";

describe("Playground examples", () => {
  it("should list every example module exactly once", () => {
    const listed = catalog.map(({ id }) => sourcePath(id));
    expect(new Set(listed).size).toBe(listed.length);
    expect([...listed].sort()).toEqual(Object.keys(sources).sort());
  });

  it("should check every example module natively", () => {
    const checked = [...rules.matchAll(/%\{dep:(\w+)\/Example\.agda\}/g)].map(([, id]) => id);
    expect(checked.sort()).toEqual(catalog.map(({ id }) => id).sort());
  });

  it("should open on the vectors module and close with the blank module", () => {
    expect(examples[0]?.id).toBe("vectors");
    expect([examples.at(-1)?.id, examples.at(-1)?.group]).toEqual(["blank", undefined]);
    expect(examples.slice(0, -1).filter(({ group, section }) => !group || !section)).toEqual([]);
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
