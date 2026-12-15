import { readFileSync } from "node:fs";
import type { CatalogueEntry } from "@ag2o/docs/markdown_pages";
import { describe, expect, it } from "vite-plus/test";
import { labelsModule, labelsOf, readLabels } from "./example_index";

const entry = (section: string, topic: string, destination: string): CatalogueEntry => ({
  section,
  topic,
  destination,
  title: "Title",
  description: "Text.",
});

describe("example index", () => {
  it("should match the committed labels to the index", async () => {
    const index = readFileSync(new URL("../examples/index.md", import.meta.url), "utf8");
    const committed = readFileSync(new URL("generated/example_labels.ts", import.meta.url), "utf8");
    expect(labelsModule(await readLabels(index))).toBe(committed);
  });

  it("should name fields by their sections and keep the index's order", () => {
    const labels = labelsOf([
      entry("Foundations", "Basics", "01_foundations/vectors.agda"),
      entry("Foundations", "", "01_foundations/words.agda"),
      entry("Elsewhere", "", "blank.agda"),
    ]);
    expect(labels.fieldNames).toEqual({ foundations: "Foundations" });
    expect(Object.keys(labels.exampleLabels)).toEqual(["vectors", "words", "blank"]);
    expect(labels.exampleLabels.vectors).toEqual({
      topic: "Basics",
      title: "Title",
      description: "Text.",
    });
    expect(labels.exampleLabels.words).toEqual({ title: "Title", description: "Text." });
  });

  it("should reject items, modules and sections the menu cannot show", () => {
    expect(() => labelsOf([entry("Foundations", "", "")])).toThrow("is not [title]");
    expect(() => labelsOf([entry("Foundations", "", "01_foundations/Vectors.agda")])).toThrow(
      "is not NN_field",
    );
    expect(() =>
      labelsOf([
        entry("Foundations", "", "01_foundations/vectors.agda"),
        entry("Foundations", "", "01_foundations/vectors.agda"),
      ]),
    ).toThrow("listed twice");
    expect(() =>
      labelsOf([
        entry("Foundations", "", "01_foundations/vectors.agda"),
        entry("Foundations", "", "02_algorithms/sorting.agda"),
      ]),
    ).toThrow("lists modules of foundations and algorithms");
    expect(() =>
      labelsOf([
        entry("Foundations", "", "01_foundations/vectors.agda"),
        entry("Basics", "", "01_foundations/words.agda"),
      ]),
    ).toThrow("listed under two sections");
  });

  it("should read an item that is not a link as one to reject", async () => {
    await expect(readLabels("## Foundations\n\n- Not a link\n")).rejects.toThrow(
      "under Foundations is not [title]",
    );
  });
});
