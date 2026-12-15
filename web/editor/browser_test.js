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
  // Click the text, as a user does: in WebKit the focused element is a
  // 1-pixel textarea that a pointer never reaches.
  await page.locator(".agx-line").first().click();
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
  // Marks render on the next animation frame after the status and panel update.
  await expect.poll(() => page.evaluate(() => CSS.highlights.has("agx-keyword"))).toBe(true);
  await page.evaluate(() => {
    const { view, Doc } = globalThis.agdaEditor;
    view.apply(Doc.open("module Main where\n\nx : Set\nx = undefined-name\n"));
  });
  await expect(page.locator("#diagnostics li.error")).toContainText("undefined-name", {
    timeout: 60_000,
  });
  await expect.poll(() => page.evaluate(() => CSS.highlights.has("agx-error"))).toBe(true);
});

// The centre of a column of a rendered line, in page coordinates.
const point = (page, line, column) =>
  page.evaluate(
    ([line, column]) => {
      const element = document.querySelector(`.agx-line[data-line="${line}"]`);
      const range = document.createRange();
      range.setStart(element.firstChild, column);
      range.setEnd(element.firstChild, column + 1);
      const box = range.getBoundingClientRect();
      return { x: box.left + box.width / 2, y: box.top + box.height / 2 };
    },
    [line, column],
  );
const lineText = (page, line) =>
  page.evaluate((line) => globalThis.agdaEditor.view.doc.lines(line, line)[0], line);
const head = (page) => page.evaluate(() => globalThis.agdaEditor.view.selections[0].head);
const checked = (page) =>
  expect(page.locator("#check-status")).toHaveText("Checked", { timeout: 60_000 });

test("takes input through EditContext, or the textarea where there is none", async ({
  page,
  browserName,
}) => {
  await page.goto("editor/");
  await expect(page.locator("#input-kind")).toHaveText(
    browserName === "chromium" ? "Input: EditContext" : "Input: textarea fallback",
  );
});

test("shows the checker's hover for a name", async ({ page }) => {
  await page.goto("editor/");
  await checked(page);
  const line = 6;
  const { x, y } = await point(page, line, (await lineText(page, line)).indexOf("Vec") + 1);
  await page.mouse.move(x, y);
  await expect(page.getByRole("tooltip")).toBeVisible({ timeout: 10_000 });
  await expect(page.getByRole("tooltip")).not.toBeEmpty();
});

test("goes to a definition with a modifier click", async ({ page }) => {
  await page.goto("editor/");
  await checked(page);
  const line = 7;
  const { x, y } = await point(page, line, (await lineText(page, line)).indexOf("Vec") + 1);
  await page.keyboard.down("ControlOrMeta");
  await page.mouse.click(x, y);
  await page.keyboard.up("ControlOrMeta");
  await expect
    .poll(async () =>
      page.evaluate((h) => globalThis.agdaEditor.view.doc.lineOf(h), await head(page)),
    )
    .toBe(6);
});

test("completes names the checker found", async ({ page }) => {
  await page.goto("editor/");
  await checked(page);
  await page.evaluate(() => {
    const { view } = globalThis.agdaEditor;
    const end = view.doc.length;
    view.apply(view.doc.select([{ anchor: end, head: end }]));
    view.focus();
  });
  await page.keyboard.type("\nco");
  const list = page.getByRole("listbox", { name: "Completions" });
  await expect(list.getByRole("option", { name: "cong" })).toBeVisible();
  await page.keyboard.press("Tab");
  expect(await text(page)).toMatch(/\ncong$/);
});

test("translates Agda's input method abbreviations, and undo restores them", async ({ page }) => {
  await page.goto("editor/");
  await page.evaluate(() => {
    const { view, Doc } = globalThis.agdaEditor;
    view.open(Doc.open(""));
    view.focus();
  });
  await page.keyboard.type("f \\to");
  await page.keyboard.press(" ");
  expect(await text(page)).toBe("f → ");
  await page.keyboard.type("\\all");
  await page.keyboard.press("Tab");
  expect(await text(page)).toBe("f → ∀");
  await page.keyboard.press("ControlOrMeta+z");
  expect(await text(page)).toBe("f → \\all");
});

test("moves and deletes by words", async ({ page }) => {
  await page.goto("editor/");
  await page.evaluate(() => {
    const { view, Doc } = globalThis.agdaEditor;
    view.open(Doc.open("map f (x ∷ xs) = f x ∷ map f xs"));
    view.focus();
  });
  await page.keyboard.press("Alt+ArrowRight");
  expect(await head(page)).toBe(3);
  await page.keyboard.press("Alt+ArrowRight");
  expect(await head(page)).toBe(5);
  await page.keyboard.press("End");
  await page.keyboard.press("Alt+Backspace");
  expect(await text(page)).toBe("map f (x ∷ xs) = f x ∷ map f ");
});

test("wraps long lines and keeps the cursor on the wrapped row", async ({ page }) => {
  await page.goto("editor/");
  await page.evaluate(() => {
    const { view, Doc } = globalThis.agdaEditor;
    view.open(Doc.open(`${"word ".repeat(200)}\nnext`));
  });
  await page.getByRole("button", { name: "Wrap lines" }).click();
  await expect(page.getByRole("button", { name: "Wrap lines" })).toHaveAttribute(
    "aria-pressed",
    "true",
  );
  const first = page.locator('.agx-line[data-line="0"]');
  expect((await first.boundingBox()).height).toBeGreaterThan(44);
  const second = await page.locator('.agx-line[data-line="1"]').boundingBox();
  expect(second.y).toBeGreaterThanOrEqual(
    (await first.boundingBox()).y + (await first.boundingBox()).height - 1,
  );
  await page.evaluate(() => {
    const { view } = globalThis.agdaEditor;
    view.apply(view.doc.select([{ anchor: 999, head: 999 }]));
  });
  const top = (await first.boundingBox()).y;
  await expect
    .poll(async () => (await page.locator(".agx-cursor").boundingBox())?.y ?? 0)
    .toBeGreaterThan(top + 22);
});

test("opens a builtin module's definition read-only and comes back", async ({ page }) => {
  await page.goto("editor/");
  await checked(page);
  const original = await text(page);
  const line = 6;
  const { x, y } = await point(page, line, (await lineText(page, line)).indexOf("Nat") + 1);
  await page.keyboard.down("ControlOrMeta");
  await page.mouse.click(x, y);
  await page.keyboard.up("ControlOrMeta");
  const banner = page.locator("#builtin-banner");
  await expect(banner).toBeVisible({ timeout: 10_000 });
  await expect(banner).toContainText("Nat");
  await expect.poll(() => text(page)).toContain("data Nat");
  // The cursor sits on the definition, and typing changes nothing.
  const at = await page.evaluate(() => {
    const { view } = globalThis.agdaEditor;
    const head = view.selections[0].head;
    return view.doc.lines(view.doc.lineOf(head), view.doc.lineOf(head))[0];
  });
  expect(at).toContain("Nat");
  const builtin = await text(page);
  await page.keyboard.type("zz");
  expect(await text(page)).toBe(builtin);
  await page.getByRole("button", { name: "Back to the module" }).click();
  await expect(banner).toBeHidden();
  expect(await text(page)).toBe(original);
});
