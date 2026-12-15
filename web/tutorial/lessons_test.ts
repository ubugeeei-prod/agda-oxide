import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { describe, expect, it } from "vite-plus/test";
import { fillLessons, renderLessons } from "./lessons";

describe("tutorial lessons", () => {
  it("should fill each lesson section with its article and a focusable heading", () => {
    const built = [
      [
        "intro.html",
        '<html><body><article>\n<h2 id="x">Intro</h2>\n<div><h3 id="">Try</h3></div>\n</article></body></html>',
      ],
    ] as const;
    expect(fillLessons('<section data-lesson="intro" hidden></section>', built)).toBe(
      '<section data-lesson="intro" hidden>\n<h2 tabindex="-1">Intro</h2>\n<div><h3>Try</h3></div>\n</section>',
    );
  });

  it("should reject a section without a lesson", () => {
    expect(() => fillLessons('<section data-lesson="missing"></section>', [])).toThrow(
      "lessons/missing.md",
    );
  });

  it("should give every lesson of the page its prose", async () => {
    const page = readFileSync(new URL("index.html", import.meta.url), "utf8");
    const html = await renderLessons(page, fileURLToPath(new URL("lessons", import.meta.url)));
    const sections = [
      ...html.matchAll(/<section data-lesson="([\w-]+)"[^>]*>([\s\S]*?)<\/section>/g),
    ];
    expect(sections.map(([, lesson]) => lesson)).toEqual([
      "patterns",
      "nonempty",
      "length",
      "equality",
    ]);
    for (const [, , body] of sections) {
      expect(body).toMatch(/^\s*<h2 tabindex="-1">[^<]+<\/h2>/);
      expect(body).toContain('<div class="exercise">');
    }
  });
});
