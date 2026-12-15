import { devices, expect, test } from "@playwright/test";
import { readdirSync, readFileSync } from "node:fs";
import { catalogOf } from "./src/example_catalog.ts";
import { readLabels } from "./src/example_index.ts";

// The menu as the page derives it from the files under examples/.
const catalog = catalogOf(
  readdirSync(new URL("examples/", import.meta.url), { recursive: true })
    .map((path) => path.split("\\").join("/"))
    .filter((path) => path.endsWith(".agda")),
  await readLabels(readFileSync(new URL("examples/index.md", import.meta.url), "utf8")),
);
const correct = catalog.filter(({ id }) => id !== "vectors");
const name = ({ number, title }) => (number ? `${number}. ${title}` : title);

// Open the Info hover and wait for its content. Monaco can drop a hover that
// is opening while the page moves; ask again, within a bounded time.
async function showInfo(page, ...expected) {
  const hover = page.locator("#editor-overlays .monaco-hover");
  const info = page.getByRole("button", { name: "Info", exact: true });
  await expect(async () => {
    await info.tap();
    for (const text of expected) await expect(hover).toContainText(text, { timeout: 2_000 });
  }).toPass({ timeout: 20_000 });
}

// Each key is checked by the cursor it leaves, so the next one cannot race
// an edit that the editor has not applied yet.
async function cursorAt(page, position) {
  await expect(page.locator("#cursor-position")).toHaveText(position);
}

// The running head, title and description start at the line numbers.
async function expectHeadingAlignedWithGutter(page) {
  // Monaco can replace a row or its tokens as the editor scrolls or colours
  // the code. Read both visible boxes in one frame before checking the gap.
  const measurement = await page.waitForFunction(
    () => {
      function visibleBox(selector, text) {
        const element = [...document.querySelectorAll(selector)].find((node) =>
          text.test(node.textContent),
        );
        if (!element || getComputedStyle(element).visibility !== "visible") return null;
        const box = element.getBoundingClientRect();
        return box.width && box.height ? box : null;
      }
      const gutter = visibleBox("#editor .margin-view-overlays .line-numbers", /^1$/);
      const code = visibleBox("#editor .view-lines .view-line span span", /^module\b/);
      if (!gutter || !code) return null;
      return { x: gutter.x, gap: code.x - gutter.right };
    },
    undefined,
    { timeout: 5_000 },
  );
  const { x, gap } = await measurement.jsonValue();
  await measurement.dispose();
  expect(gap).toBeGreaterThanOrEqual(12);
  for (const target of [
    page.locator(".app-title"),
    page.getByRole("heading", { level: 1 }),
    page.locator("#sample-description"),
  ]) {
    await expect.poll(async () => (await target.boundingBox())?.x).toBeCloseTo(x, 0);
  }
}

async function replaceSource(page, text) {
  const editor = page.getByRole("textbox", { name: "Agda source" });
  await editor.press("ControlOrMeta+A");
  await page.keyboard.insertText(text);
}

test.describe("phone editing", () => {
  const { viewport, deviceScaleFactor, isMobile, hasTouch, userAgent } = devices["Pixel 7"];
  test.use({ viewport, deviceScaleFactor, isMobile, hasTouch, userAgent });

  test("stacks the inspector under the editor without a separator", async ({ page }) => {
    await page.goto("playground/");
    await expect(page.getByRole("status")).toHaveText("1 error");
    await expect(page.getByRole("separator")).toHaveCount(0);
    const editor = await page.locator("#editor").boundingBox();
    const inspector = await page.locator("#inspector").boundingBox();
    expect(inspector.y).toBeGreaterThanOrEqual(editor.y + editor.height);
  });

  test("aligns the heading with the line numbers on a phone", async ({ page }) => {
    await page.goto("playground/");
    await expect(page.getByRole("status")).toHaveText("1 error");
    await expectHeadingAlignedWithGutter(page);
    // A third digit widens the line numbers to the right; the heading stays.
    // The phone's user agent gives Monaco Control bindings on every host.
    const editor = page.getByRole("textbox", { name: "Agda source" });
    await editor.press("Control+End");
    await page.keyboard.insertText("\n".repeat(120));
    await cursorAt(page, "Ln 187, Col 1");
    await editor.press("Control+Home");
    await cursorAt(page, "Ln 1, Col 1");
    await expectHeadingAlignedWithGutter(page);
  });

  test("checks edits from the symbol keys and opens diagnostics from the editor", async ({
    page,
  }) => {
    await page.goto("playground/");
    const status = page.getByRole("status");
    await expect(status).toHaveText("1 error");
    await expect(status).toBeInViewport();
    await page.getByRole("button", { name: "Diagnostics", exact: true }).tap();
    const diagnostics = page.getByRole("list", { name: "Diagnostics" });
    await expect(diagnostics).toBeInViewport();
    await diagnostics.getByRole("button").tap();

    const editor = page.getByRole("textbox", { name: "Agda source" });
    await expect(editor).toBeFocused();
    await chooseExample(page, "Blank module");
    await expect(status).toHaveText("Checked");
    await cursorAt(page, "Ln 1, Col 1");
    await editor.press("ArrowDown");
    await cursorAt(page, "Ln 2, Col 1");
    await page.keyboard.insertText("postulate\n  A : Set");
    await cursorAt(page, "Ln 3, Col 10");
    await editor.press("Escape");
    await editor.press("Enter");
    await cursorAt(page, "Ln 4, Col 3");
    await page.keyboard.insertText("arrow : A  A");
    await cursorAt(page, "Ln 4, Col 15");
    // A suggestion for the declared [A] would take the Enter.
    await editor.press("Escape");
    await editor.press("Enter");
    await cursorAt(page, "Ln 5, Col 3");
    await editor.press("ArrowUp");
    await cursorAt(page, "Ln 4, Col 3");
    await expect(status).toContainText("1 error");
    await editor.press("End");
    await cursorAt(page, "Ln 4, Col 15");
    await editor.press("ArrowLeft");
    await editor.press("ArrowLeft");
    await cursorAt(page, "Ln 4, Col 13");
    await page.getByRole("button", { name: "Insert →" }).tap();
    await expect(page.locator(".view-lines")).toContainText("arrow : A → A");
    await expect(status).toHaveText("Checked");
  });

  test("shows a declaration, jumps to it, and completes its name", async ({ page }) => {
    await page.goto("playground/");
    await expect(page.getByRole("status")).toHaveText("1 error");
    await chooseExample(page, "Blank module");
    await expect(page.getByRole("status")).toHaveText("Checked");
    const editor = page.getByRole("textbox", { name: "Agda source" });
    await cursorAt(page, "Ln 1, Col 1");
    await editor.press("ArrowDown");
    await cursorAt(page, "Ln 2, Col 1");
    await page.keyboard.insertText("postulate\n  Widget : Set");
    await cursorAt(page, "Ln 3, Col 15");
    await editor.press("Escape");
    await editor.press("Enter");
    await cursorAt(page, "Ln 4, Col 3");
    await page.keyboard.insertText("item : Widget");
    await cursorAt(page, "Ln 4, Col 16");
    // A suggestion for the declared [Widget] would take the Enter.
    await editor.press("Escape");
    await editor.press("Enter");
    await cursorAt(page, "Ln 5, Col 3");
    await editor.press("Shift+Home");
    await editor.press("Backspace");
    await cursorAt(page, "Ln 5, Col 1");
    await editor.press("ArrowUp");
    await cursorAt(page, "Ln 4, Col 1");
    await expect(page.locator(".view-lines")).toContainText("item : Widget");
    await expect(page.getByRole("status")).toHaveText("Checked");
    await editor.press("End");
    await cursorAt(page, "Ln 4, Col 16");
    await editor.press("ArrowLeft");
    await cursorAt(page, "Ln 4, Col 15");
    await showInfo(page, "Widget : Set");
    await editor.press("Escape");
    await page.getByRole("button", { name: "Jump", exact: true }).tap();
    await expect(page.locator("#cursor-position")).toContainText("Ln 3,");

    await editor.press("ArrowDown");
    await editor.press("End");
    await cursorAt(page, "Ln 4, Col 16");
    for (let i = 0; i < 3; i++) await editor.press("Backspace");
    await cursorAt(page, "Ln 4, Col 13");
    await page.getByRole("button", { name: "Suggest", exact: true }).tap();
    const suggestions = page.locator("#editor-overlays .suggest-widget");
    await expect(suggestions).toBeVisible();
    await expect(suggestions).toContainText("Widget");
    await editor.press("Enter");
    await expect(page.locator(".view-lines")).toContainText("item : Widget");
    await expect(page.getByRole("status")).toHaveText("Checked");
  });

  test("opens an operator declaration from the current outline", async ({ page }) => {
    await page.goto("playground/");
    await expect(page.getByRole("status")).toHaveText("1 error");
    const tab = page.getByRole("tab", { name: "Outline" });
    await tab.tap();
    const declarations = page.getByRole("list", { name: "Declarations" });
    await declarations.getByRole("button", { name: "_++_", exact: true }).tap();
    await expect(page.getByRole("textbox", { name: "Agda source" })).toBeInViewport();
    await expect(page.locator("#cursor-position")).toHaveText("Ln 14, Col 5");
    await chooseExample(page, "Blank module");
    await expect(page.getByRole("status")).toHaveText("Checked");
    await expect(declarations.getByRole("button", { name: "_++_", exact: true })).toHaveCount(0);
  });

  test("shows info and jumps from an infix use to its declaration", async ({ page }) => {
    await page.goto("playground/");
    await expect(page.getByRole("status")).toHaveText("1 error");
    await page.getByRole("button", { name: "Diagnostics", exact: true }).tap();
    await page.getByRole("list", { name: "Diagnostics" }).getByRole("button").tap();
    const editor = page.getByRole("textbox", { name: "Agda source" });
    await editor.press("Home");
    for (let i = 0; i < "[]       +".length; i++) await editor.press("ArrowRight");
    await expect(page.locator("#cursor-position")).toHaveText("Ln 15, Col 11");
    // The worker answers from the checker's index of the failing revision.
    const [worker] = page.workers();
    const reply = await worker.evaluate(
      () =>
        new Promise((resolve) => {
          const post = self.postMessage.bind(self);
          self.postMessage = (message) => {
            if (message?.id !== -1) return post(message);
            self.postMessage = post;
            resolve(message);
          };
          const position = { line: 14, character: 10 };
          const data = { kind: "navigate", id: -1, method: "textDocument/hover", position };
          self.dispatchEvent(new MessageEvent("message", { data }));
        }),
    );
    expect(reply.available).toBe(true);
    expect(reply.result.contents.value).toContain("_++_ : {A : Set}");
    await showInfo(page, "_++_ : {A : Set} → {m : Nat} → {n : Nat}", "Appending adds the lengths");
    await editor.press("Escape");
    await page.getByRole("button", { name: "Jump", exact: true }).tap();
    await expect(page.locator("#cursor-position")).toContainText("Ln 14,");
    const back = page.getByRole("button", { name: "Back to previous location" });
    await back.tap();
    await expect(page.locator("#cursor-position")).toHaveText("Ln 15, Col 11");
    await expect(back).toBeDisabled();
  });

  test("shows a builtin's binding and opens its embedded module", async ({ page }) => {
    await page.goto("playground/");
    await expect(page.getByRole("status")).toHaveText("1 error");
    await page.getByRole("button", { name: "Diagnostics", exact: true }).tap();
    await page.getByRole("list", { name: "Diagnostics" }).getByRole("button").tap();
    const editor = page.getByRole("textbox", { name: "Agda source" });
    // Narrow screens wrap lines, so move by lines from the start. The phone's
    // user agent gives Monaco its Linux key bindings.
    await editor.press("Control+Home");
    await editor.press("ArrowDown");
    await editor.press("ArrowDown");
    for (let i = 0; i < "open import Agda.Builtin.Nat using (".length; i++) {
      await editor.press("ArrowRight");
    }
    await expect(page.locator("#cursor-position")).toHaveText("Ln 3, Col 37");
    await showInfo(page, "Nat : Set", "BUILTIN NATURAL");
    await editor.press("Escape");
    await page.getByRole("button", { name: "Jump", exact: true }).tap();
    await expect(page.locator(".view-lines")).toContainText("module Agda.Builtin.Nat where");
    await expect(page.locator("#cursor-position")).toContainText("Ln 8,");
    const back = page.getByRole("button", { name: "Back to previous location" });
    await back.tap();
    await expect(page.locator(".view-lines")).toContainText("module vectors where");
    await expect(page.locator("#cursor-position")).toHaveText("Ln 3, Col 37");
  });
});

// Names take the color of what the checker resolved them to; keywords and
// comments keep their lexical colors.
const resolvedColors = {
  open: "rgb(154, 71, 0)",
  Agda: "rgb(90, 62, 158)",
  zero: "rgb(26, 107, 49)",
  _: "rgb(24, 89, 173)",
  Vec: "rgb(27, 63, 134)",
  "-- Vectors": "rgb(95, 90, 81)",
};

async function expectColor(page, text, color) {
  const colorOf = () =>
    page.evaluate((text) => {
      for (const span of document.querySelectorAll("#editor .view-line span span")) {
        if (span.textContent === text) return getComputedStyle(span).color;
      }
      return null;
    }, text);
  await expect.poll(colorOf, { message: text, timeout: 20_000 }).toBe(color);
}

async function expectResolvedColors(page) {
  const colorOf = (text) =>
    page.evaluate((text) => {
      for (const span of document.querySelectorAll("#editor .view-line span span")) {
        // Monaco renders spaces as no-break spaces.
        // A wrapped comment can be split, so it is found by its start.
        const shown = span.textContent.replaceAll("\u00a0", " ");
        if (shown === text || (text.startsWith("--") && shown.startsWith(text))) {
          return getComputedStyle(span).color;
        }
      }
      return null;
    }, text);
  for (const [text, color] of Object.entries(resolvedColors)) {
    if (text === "_") continue;
    await expect.poll(() => colorOf(text), { message: text, timeout: 20_000 }).toBe(color);
  }
  await expect.poll(() => colorOf("_+_"), { timeout: 20_000 }).toBe(resolvedColors._);
}

for (const width of [1280, 320]) {
  test(`colors resolved names on a ${width} pixel page`, async ({ page }) => {
    await page.setViewportSize({ width, height: 900 });
    await page.goto("playground/");
    await expect(page.getByRole("status")).toHaveText("1 error");
    await expectResolvedColors(page);
  });
}

test("shows the example's mistake on first load and checks its correction", async ({ page }) => {
  const wasm = page.waitForResponse(
    (response) =>
      new URL(response.url()).pathname.startsWith("/agda-oxide/playground/backend/") &&
      response.url().endsWith(".wasm"),
  );
  await page.goto("playground/");
  const status = page.getByRole("status");
  const diagnostics = page.getByRole("list", { name: "Diagnostics" });
  await expect(status).toHaveText("1 error");
  expect((await wasm).ok()).toBe(true);
  await expect(diagnostics.getByRole("listitem")).toHaveCount(1);
  await expect(diagnostics).toContainText("15:18");
  await expect(diagnostics).toContainText("Vec A n !=< Vec A (n + 0)");
  await expect(page.locator(".squiggly-error")).toHaveCount(1);

  // Selecting the diagnostic selects `ys` on line 15. The statement of the
  // length is at the end of the line above it.
  await diagnostics.getByRole("button").click();
  const editor = page.getByRole("textbox", { name: "Agda source" });
  await expect(editor).toBeFocused();
  await editor.press("ArrowUp");
  await editor.press("End");
  for (let i = 0; i < "n + m)".length; i++) await editor.press("Shift+ArrowLeft");
  await page.keyboard.type("m + n)");
  await expect(page.locator(".monaco-editor .view-lines")).toContainText(
    "Vec A m → Vec A n → Vec A (m + n)",
  );
  await expect(status).toHaveText("Checked");
  await expect(diagnostics).toBeHidden();
  await expect(page.getByText("No diagnostics for this revision.")).toBeVisible();
  await expect(page.locator(".squiggly-error")).toHaveCount(0);
});

async function chooseExample(page, title) {
  await page.getByRole("button", { name: "Examples" }).click();
  await page
    .getByRole("complementary", { name: "Examples" })
    .getByRole("button", { name: title, exact: true })
    .click();
}

test("checks every curated example from the menu", async ({ page }) => {
  // Each example is a full check in the Wasm worker.
  test.setTimeout(10 * 60_000);
  await page.goto("playground/");
  const status = page.getByRole("status");
  await expect(status).toHaveText("1 error");
  for (const example of correct) {
    const { title, description } = example;
    await chooseExample(page, name(example));
    await expect(page.getByRole("heading", { level: 1 })).toHaveText(title);
    await expect(page.locator("#sample-description")).toHaveText(description);
    await expect(status).toHaveText("Checked");
    await expect(page.getByRole("list", { name: "Diagnostics" })).toBeHidden();
  }
});

test("filters the examples and moves between matches with the keyboard", async ({ page }) => {
  await page.goto("playground/");
  await expect(page.getByRole("status")).toHaveText("1 error");
  await page.getByRole("button", { name: "Examples" }).click();
  const panel = page.getByRole("complementary", { name: "Examples" });
  const filter = panel.getByRole("searchbox", { name: "Filter examples" });
  const matching = (word) =>
    catalog.filter(({ id, number, title, description, group, topic }) =>
      [
        number && `${number}.`,
        title,
        description,
        group && `${group.number}. ${group.name}`,
        topic,
        id,
      ]
        .join(" ")
        .toLowerCase()
        .includes(word),
    );
  const text = (example) => `${name(example)}${example.description}`;
  await filter.fill("trees");
  const matches = matching("trees");
  expect(matches.length).toBeGreaterThan(1);
  const shown = panel.getByRole("button");
  await expect(shown).toHaveText(matches.map(text));

  await filter.press("ArrowDown");
  await expect(shown.first()).toBeFocused();
  await page.keyboard.press("ArrowDown");
  await expect(shown.nth(1)).toBeFocused();
  await page.keyboard.press("End");
  await expect(shown.last()).toBeFocused();
  await page.keyboard.press("Home");
  await page.keyboard.press("ArrowUp");
  await expect(filter).toBeFocused();
  await filter.press("Enter");
  await expect(page.getByRole("heading", { level: 1 })).toHaveText(matches[0].title);
  await expect(page.getByRole("status")).toHaveText("Checked");

  // Field and topic names match too, and their headings show above the matches.
  await page.getByRole("button", { name: "Examples" }).click();
  await filter.fill("dynamic programming");
  const topic = matching("dynamic programming");
  expect(topic.length).toBeGreaterThan(1);
  await expect(shown).toHaveText(topic.map(text));
  // A heading shows for each run of matches in one field or topic.
  const runs = (key) =>
    topic.map(key).filter((value, index, all) => value !== undefined && value !== all[index - 1]);
  await expect(panel.getByRole("heading", { level: 3 })).toHaveText(
    runs(({ group }) => `${group.number}. ${group.name}`),
  );
  await expect(panel.getByRole("heading", { level: 4 })).toHaveText(
    runs(({ group, topic }) => topic && `${group.number}. ${topic}`).map((run) => run.slice(4)),
  );
  expect(topic.map(({ topic }) => topic)).toContain("Dynamic programming");

  // So do the numbers that the menu shows, such as a field's "03.".
  await filter.fill("03.");
  const numbered = matching("03.");
  expect(numbered.some(({ number }) => number === "03")).toBe(true);
  expect(numbered.some(({ group }) => group.number === "03")).toBe(true);
  await expect(shown).toHaveText(numbered.map(text));

  await filter.fill("no such topic");
  await expect(shown).toHaveCount(0);
  await expect(panel.getByText("No example matches this filter.")).toBeVisible();
});

test("shares the edited module through a link that restores its source and diagnostics", async ({
  page,
  context,
}) => {
  await context.grantPermissions(["clipboard-read", "clipboard-write"]);
  await page.goto("playground/");
  const status = page.getByRole("status");
  await expect(status).toHaveText("1 error");
  const program = `module shared_proof where

open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)

-- λ ∀ 「型」 🙂
wrong : zero ≡ 1
wrong = refl
`;
  await replaceSource(page, program);
  await expect(status).toHaveText("1 error");
  const diagnostics = page.getByRole("list", { name: "Diagnostics" });
  const message = await diagnostics.getByRole("listitem").textContent();

  await page.getByRole("button", { name: "Share", exact: true }).click();
  await expect(page.getByText("Link copied to the clipboard.")).toBeVisible();
  const link = await page.evaluate(() => navigator.clipboard.readText());
  expect(link).toBe(page.url());
  expect(new URL(link).hash).toMatch(/^#code=1d\.[A-Za-z0-9_-]+$/);

  const opened = await context.newPage();
  await opened.goto(link);
  await expect(opened.getByRole("status")).toHaveText("1 error");
  await expect(opened.getByRole("heading", { level: 1 })).toHaveText("Shared module");
  await expect(opened.locator(".document-kind")).toHaveText("shared_proof.agda");
  await expect(opened.locator(".view-lines")).toContainText("「型」 🙂");
  await expect(opened.getByRole("list", { name: "Diagnostics" }).getByRole("listitem")).toHaveText(
    message ?? "",
  );
});

test("shares an unchanged example by its name", async ({ page, context }) => {
  await context.grantPermissions(["clipboard-read", "clipboard-write"]);
  await page.goto("playground/");
  await expect(page.getByRole("status")).toHaveText("1 error");
  const monads = catalog.find(({ id }) => id === "monads");
  await chooseExample(page, name(monads));
  await expect(page.getByRole("status")).toHaveText("Checked");
  await page.getByRole("button", { name: "Share", exact: true }).click();
  await expect(page.getByText("Link copied to the clipboard.")).toBeVisible();
  expect(new URL(page.url()).hash).toContain("&example=monads");

  const opened = await context.newPage();
  await opened.goto(page.url());
  await expect(opened.getByRole("heading", { level: 1 })).toHaveText(monads.title);
  await expect(opened.getByRole("status")).toHaveText("Checked");
});

test("falls back to the opening module for a broken share link", async ({ page }) => {
  await page.goto("playground/#code=1d.not-deflate");
  await expect(
    page.getByText(/could not be decoded\. The default example is shown instead\./),
  ).toBeVisible();
  const vectors = catalog.find(({ id }) => id === "vectors");
  await expect(page.getByRole("heading", { level: 1 })).toHaveText(vectors.title);
  await expect(page.getByRole("status")).toHaveText("1 error");
});

test("closes the examples menu with Escape", async ({ page }) => {
  await page.goto("playground/");
  const toggle = page.getByRole("button", { name: "Examples" });
  await toggle.click();
  await expect(toggle).toHaveAttribute("aria-expanded", "true");
  await page.keyboard.press("Escape");
  await expect(toggle).toHaveAttribute("aria-expanded", "false");
  await expect(toggle).toBeFocused();
  await expect(page.getByRole("complementary", { name: "Examples" })).toBeHidden();
});

test("reports a Word64 equality and clears it when corrected", async ({ page }) => {
  await page.goto("playground/");
  const status = page.getByRole("status");
  await expect(status).toHaveText("1 error");
  const program = `module Example where
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Word using (primWord64ToNat; primWord64FromNat)

same : primWord64ToNat (primWord64FromNat 4294967296) ≡ 4294967296
same = refl
`;
  await replaceSource(page, program.replace("≡ 4294967296", "≡ 0"));
  await expect(page.getByRole("list", { name: "Diagnostics" })).toContainText("!=<");
  await expect(page.locator(".squiggly-error").first()).toBeVisible();

  await replaceSource(page, program);
  await expect(status).toHaveText("Checked");
  await expect(page.locator(".squiggly-error")).toHaveCount(0);
});

test("translates Agda input abbreviations while typing", async ({ page }) => {
  await page.goto("playground/");
  await expect(page.getByRole("status")).toHaveText("1 error");
  const editor = page.getByRole("textbox", { name: "Agda source" });
  await editor.press("ControlOrMeta+A");
  await editor.press("Delete");
  await page.keyboard.type(
    "module Example where\n\nopen import Agda.Builtin.Nat using (Nat; _+_)\n\n",
  );
  await page.keyboard.type("\\bN : Set\n\\bN");
  await page.keyboard.press("Tab");
  await page.keyboard.type(" = Nat\n\n");
  await page.keyboard.type("twice : \\bN");
  await page.keyboard.press("Tab");
  await page.keyboard.type(" \\to \\bN");
  await page.keyboard.press("Tab");
  await page.keyboard.type("\ntwice n = n + n\n");
  const lines = page.locator(".monaco-editor .view-lines");
  await expect(lines).toContainText("ℕ : Setℕ = Nat");
  await expect(lines).toContainText("twice : ℕ → ℕ");
  await expect(page.getByRole("status")).toHaveText("Checked");

  await page.keyboard.type("\\Gl ");
  await expect(lines).toContainText("λ");
  await editor.press("ControlOrMeta+Z");
  await expect(lines).toContainText("\\Gl");
  await expect(lines).not.toContainText("λ");
});

test("resizes the inspector by dragging and with the keyboard, and remembers it", async ({
  page,
}) => {
  await page.setViewportSize({ width: 1363, height: 936 });
  await page.goto("playground/");
  await expect(page.getByRole("status")).toHaveText("1 error");
  const separator = page.getByRole("separator", { name: "Resize the inspector" });
  const inspector = page.locator("#inspector");
  const width = async () => Math.round((await inspector.boundingBox())?.width ?? 0);
  const initial = await width();
  await expect(separator).toHaveAttribute("aria-valuenow", String(initial));
  await expect(separator).toHaveAttribute("aria-orientation", "vertical");

  // Dragging left widens the inspector, and the editor lays out again.
  const box = await separator.boundingBox();
  const [x, y] = [box.x + box.width / 2, box.y + box.height / 2];
  await page.mouse.move(x, y);
  await page.mouse.down();
  await page.mouse.move(x - 120, y, { steps: 6 });
  await page.mouse.up();
  await expect.poll(width).toBe(initial + 120);
  await expect(separator).toHaveAttribute("aria-valuenow", String(initial + 120));
  await expect
    .poll(async () => {
      const [editor, monaco] = await Promise.all(
        ["#editor", "#editor .monaco-editor"].map((selector) =>
          page.locator(selector).first().boundingBox(),
        ),
      );
      return Math.round(editor.width - monaco.width);
    })
    .toBe(0);
  await expectHeadingAlignedWithGutter(page);

  // The keyboard moves it by steps, to either bound, and back to the default.
  await separator.focus();
  await page.keyboard.press("ArrowLeft");
  await expect.poll(width).toBe(initial + 136);
  await page.keyboard.press("Shift+ArrowRight");
  await expect.poll(width).toBe(initial + 72);
  await page.keyboard.press("Home");
  await expect.poll(width).toBe(Number(await separator.getAttribute("aria-valuemin")));
  await page.keyboard.press("End");
  await expect.poll(width).toBe(Number(await separator.getAttribute("aria-valuemax")));
  await page.keyboard.press("Enter");
  await expect.poll(width).toBe(initial);

  // A chosen width survives a reload; a reset one returns to the default.
  await page.keyboard.press("ArrowLeft");
  await page.keyboard.press("ArrowLeft");
  await page.reload();
  await expect(page.getByRole("status")).toHaveText("1 error");
  await expect.poll(width).toBe(initial + 32);
  await expectHeadingAlignedWithGutter(page);
  await separator.dblclick();
  await page.reload();
  await expect(page.getByRole("status")).toHaveText("1 error");
  await expect.poll(width).toBe(initial);
});

test("aligns the heading with the line numbers on the desktop", async ({ page }) => {
  for (const width of [1800, 1363, 1000]) {
    await page.setViewportSize({ width, height: 936 });
    await page.goto("playground/");
    await expect(page.getByRole("status")).toHaveText("1 error");
    await page.evaluate(() => document.fonts.ready);
    await expectHeadingAlignedWithGutter(page);
  }
});

test("keeps project links on one row in the desktop frontispiece", async ({ page }) => {
  await page.setViewportSize({ width: 1363, height: 936 });
  await page.goto("playground/");
  await page.evaluate(() => document.fonts.ready);
  const project = page.getByRole("navigation", { name: "Project" });
  const documentation = await project.getByRole("link", { name: "Documentation" }).boundingBox();
  const repository = await project.getByRole("link", { name: "GitHub" }).boundingBox();
  expect(documentation?.y).toBeDefined();
  expect(repository?.y).toBe(documentation?.y);
});

test("keeps the title and repository link in a narrow window", async ({ page }) => {
  await page.setViewportSize({ width: 320, height: 720 });
  await page.goto("playground/");
  const repository = page.getByRole("banner").getByRole("link", { name: "GitHub" });

  await expect(page.getByRole("heading", { level: 1 })).toBeInViewport();
  await expect(repository).toBeInViewport({ ratio: 1 });
  await expect(repository).toHaveAttribute("href", "https://github.com/ubugeeei-prod/agda-oxide");
  const { scrollWidth, clientWidth } = await page.evaluate(() => {
    const { scrollWidth, clientWidth } = document.documentElement;
    return { scrollWidth, clientWidth };
  });
  expect(scrollWidth).toBe(clientWidth);
});

test("lists every error after checking past the first", async ({ page }) => {
  await page.goto("playground/");
  const status = page.getByRole("status");
  await expect(status).toHaveText("1 error");
  await replaceSource(
    page,
    "module twice where\n\nopen import Agda.Builtin.Nat\nopen import Agda.Builtin.Bool\n\n" +
      "first : Nat\nfirst = true\n\nsecond : Bool\nsecond = zero\n\nthird : Nat\nthird = suc zero\n",
  );
  await expect(status).toHaveText("2 errors");
  const diagnostics = page.getByRole("list", { name: "Diagnostics" }).getByRole("listitem");
  await expect(diagnostics).toHaveCount(2);
  await expect(diagnostics.first()).toContainText("Bool !=< Nat");
  await expect(diagnostics.last()).toContainText("Nat !=< Bool");
  // Names after both errors are still resolved.
  await expectColor(page, "suc", "rgb(26, 107, 49)");
  // The panel steps through the errors, wrapping around.
  const position = page.locator("#error-position");
  await expect(position).toHaveText("2 errors");
  const next = page.getByRole("button", { name: "Next error" });
  await next.click();
  await expect(position).toHaveText("Error 1 of 2");
  await expect(page.locator("#cursor-position")).toContainText("Ln 7,");
  await next.click();
  await expect(position).toHaveText("Error 2 of 2");
  await expect(page.locator("#cursor-position")).toContainText("Ln 10,");
  await next.click();
  await expect(page.locator("#cursor-position")).toContainText("Ln 7,");
  await page.getByRole("button", { name: "Previous error" }).click();
  await expect(position).toHaveText("Error 2 of 2");
});

test("switches the inspector between diagnostics and the outline", async ({ page }) => {
  await page.goto("playground/");
  await expect(page.getByRole("status")).toHaveText("1 error");
  const tabs = page.getByRole("tablist", { name: "Inspector panels" }).getByRole("tab");
  await expect(tabs).toHaveText([/Diagnostics/, /Outline/]);
  const [diagnostics, outline] = [tabs.first(), tabs.last()];
  await expect(diagnostics).toHaveAttribute("aria-selected", "true");

  await diagnostics.press("ArrowRight");
  await expect(outline).toBeFocused();
  await expect(outline).toHaveAttribute("aria-selected", "true");
  await expect(page.getByRole("list", { name: "Declarations" })).toBeVisible();
  await expect(page.getByRole("list", { name: "Diagnostics" })).toBeHidden();

  await outline.press("ArrowLeft");
  await expect(diagnostics).toBeFocused();
  await expect(page.getByRole("list", { name: "Diagnostics" })).toBeVisible();
});

test("shows the input method and shortcuts in a help dialog", async ({ page }) => {
  await page.goto("playground/");
  await expect(page.getByRole("status")).toHaveText("1 error");
  const help = page.getByRole("button", { name: "Help", exact: true });
  await expect(help).toHaveAttribute("aria-haspopup", "dialog");
  await help.click();
  const dialog = page.getByRole("dialog", { name: "Help" });
  await expect(dialog).toBeVisible();
  await expect(help).toHaveAttribute("aria-expanded", "true");
  await expect(dialog).toContainText("\\lambda");
  await expect(dialog).toContainText("Keyboard shortcuts");
  await expect(dialog).toContainText("Share");

  // The search narrows the reference by abbreviation or symbol.
  const search = dialog.getByRole("searchbox", { name: "Search abbreviations" });
  await expect(search).toBeFocused();
  const pairs = dialog.locator("#abbreviations").getByRole("definition");
  const all = await pairs.count();
  await search.fill("\\lambda");
  await expect(pairs.filter({ visible: true })).toHaveText(["λ"]);
  await search.fill("→");
  expect(await pairs.filter({ visible: true }).count()).toBeLessThan(all);
  await search.fill("no such symbol");
  await expect(dialog.getByText("No abbreviation matches.")).toBeVisible();

  // Escape closes it and returns focus to the button.
  await page.keyboard.press("Escape");
  await expect(dialog).toBeHidden();
  await expect(help).toBeFocused();
  await expect(help).toHaveAttribute("aria-expanded", "false");

  // So does a click outside it.
  await help.click();
  await expect(dialog).toBeVisible();
  await page.mouse.click(5, 5);
  await expect(dialog).toBeHidden();
  await expect(help).toBeFocused();
});

test("fits the help dialog in a narrow window", async ({ page }) => {
  await page.setViewportSize({ width: 320, height: 720 });
  await page.goto("playground/");
  const help = page.getByRole("button", { name: "Help", exact: true });
  const button = await help.boundingBox();
  expect(Math.min(button.width, button.height)).toBeGreaterThanOrEqual(44);
  // Share, Help, and Examples all fit in the running head.
  const panel = await page.locator("#workbench").boundingBox();
  const examples = await page.getByRole("button", { name: "Examples" }).boundingBox();
  expect(examples.x + examples.width).toBeLessThanOrEqual(panel.x + panel.width);
  await expect(page.getByRole("button", { name: "Share", exact: true })).toBeInViewport({
    ratio: 1,
  });
  await help.click();
  const dialog = page.getByRole("dialog", { name: "Help" });
  const box = await dialog.boundingBox();
  expect(box.x).toBeGreaterThanOrEqual(0);
  expect(box.x + box.width).toBeLessThanOrEqual(320);
  expect(box.y + box.height).toBeLessThanOrEqual(720);
  await dialog.getByRole("button", { name: "Close help" }).click();
  await expect(dialog).toBeHidden();
  await expect(help).toBeFocused();
});

test("follows the editor's cursor in the status line", async ({ page }) => {
  await page.goto("playground/");
  await expect(page.getByRole("status")).toHaveText("1 error");
  await page.getByRole("list", { name: "Diagnostics" }).getByRole("button").click();
  await expect(page.getByText(/^Ln 15, Col \d+$/)).toBeVisible();
});
