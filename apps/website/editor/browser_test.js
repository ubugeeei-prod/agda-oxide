import { expect, test } from "@playwright/test";

// The editor's text, selections and history are the Agda library
// ag2o-editor compiled to JavaScript; the page only renders and routes input.

const text = (page) => page.evaluate(() => globalThis.agdaEditor.view.doc.text());

test("types, deletes and undoes through the Agda core", async ({ page }) => {
  await page.goto("editor/");
  const editor = page.getByRole("textbox", { name: "Agda source" });
  await expect(editor).toBeVisible();
  await page.evaluate(() => {
    const { view, Doc } = globalThis.agdaEditor;
    view.open(Doc.open("module Main where\n"));
  });
  await editor.click();
  await page.keyboard.press("ControlOrMeta+a");
  await page.keyboard.press("ArrowRight");
  await page.keyboard.type("x = 1");
  expect(await text(page)).toBe("module Main where\nx = 1");
  await page.keyboard.press("Backspace");
  expect(await text(page)).toBe("module Main where\nx = ");
  await page.keyboard.press("ControlOrMeta+z");
  expect(await text(page)).toBe("module Main where\nx = 1");
  await page.keyboard.press("ControlOrMeta+z");
  expect(await text(page)).toBe("module Main where\n");
  await page.keyboard.press("ControlOrMeta+Shift+z");
  expect(await text(page)).toBe("module Main where\nx = 1");
});

test("renders only the visible lines of a million-line file", async ({ page }) => {
  await page.goto("editor/");
  await page.getByRole("button", { name: "1M lines" }).click();
  const lines = page.locator(".agx-line");
  await expect(lines.first()).toHaveText("x");
  expect(await lines.count()).toBeLessThan(200);
  await page.evaluate(() => globalThis.agdaEditor.view.scrollToLine(999_990));
  await expect(page.locator(".agx-gutter")).toContainText("1000001");
});

test("types at many cursors at once", async ({ page }) => {
  await page.goto("editor/");
  await page.evaluate(() => {
    const { view, Doc } = globalThis.agdaEditor;
    const doc = Doc.open("a\n".repeat(1000));
    view.open(doc.select(Array.from({ length: 1000 }, (_, k) => ({ anchor: 2 * k, head: 2 * k }))));
    view.focus();
  });
  await page.keyboard.type("-");
  expect(await text(page)).toBe("-a\n".repeat(1000));
  await expect(page.locator(".agx-editor")).toContainText("1000 cursors");
});

test("colours with highlights and shows the checker's diagnostics", async ({ page }) => {
  await page.goto("editor/");
  await expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 60_000 });
  // Colour comes from the Custom Highlight API, not from spans.
  expect(await page.locator(".agx-line span").count()).toBe(0);
  expect(await page.evaluate(() => CSS.highlights.has("agx-keyword"))).toBe(true);
  await page.evaluate(() => {
    const { view, Doc } = globalThis.agdaEditor;
    view.apply(Doc.open("module Main where\n\nx : Set\nx = undefined-name\n"));
  });
  await expect(page.locator("#diagnostics li.error")).toContainText("undefined-name", {
    timeout: 60_000,
  });
  expect(await page.evaluate(() => CSS.highlights.has("agx-error"))).toBe(true);
});
