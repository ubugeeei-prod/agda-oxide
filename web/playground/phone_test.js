import { devices, expect, test } from "@playwright/test";
import { chooseExample, expectHeadingAlignedWithGutter } from "./browser_actions.js";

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
