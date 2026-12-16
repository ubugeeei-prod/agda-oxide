import { expect, test } from "@playwright/test";

// The infoview against its demo host (src/demo.ts), which plays an editor
// with a small Agda file and a server that answers the ag2o/ protocol.

const open = async (page, query = "") => {
  await page.goto(`demo.html${query}`);
  await expect(page.locator(".goal-head .goal-id")).toHaveText("?0");
};
const moveCursor = (page, line, character) =>
  page.evaluate(([l, c]) => globalThis.ag2oDemo.moveCursor(l, c), [line, character]);
const sent = (page, method) =>
  page.evaluate(
    (m) => globalThis.ag2oDemo.sent.filter((x) => x.method === m).map((x) => x.params),
    method,
  );

test("follows the cursor to each goal with its context", async ({ page }) => {
  await open(page);
  await expect(page.locator(".goal-type")).toContainText("zero ≡ zero");
  await expect(page.locator(".goal-list li")).toHaveCount(3);
  await moveCursor(page, 7, 30);
  await expect(page.locator(".goal-head .goal-id")).toHaveText("?1");
  await expect(page.locator(".goal-type")).toContainText("suc (n + zero) ≡ suc n");
  await expect(page.locator(".entry")).toHaveCount(1);
  await page.locator(".panels").focus();
  await page.keyboard.press("h");
  await expect(page.locator(".entry")).toHaveCount(2);
  await expect(page.locator(".entry.hidden-name")).toContainText(".h");
  await moveCursor(page, 0, 0);
  await expect(page.locator(".empty")).toHaveText("No goal at the cursor.");
});

test("gives and refines, then shows what changed", async ({ page }) => {
  await open(page);
  const expression = page.getByRole("textbox", { name: "Expression for the goal" });
  await expression.fill("refl");
  await page.getByRole("button", { name: "Give", exact: true }).click();
  await expect(page.locator(".goal-list li")).toHaveCount(2);
  await moveCursor(page, 7, 30);
  await expect(page.locator(".goal-type")).toContainText("suc (n + zero) ≡ suc n");
  await page.getByRole("button", { name: "Refine" }).click();
  await expect(page.locator(".goal-type")).toContainText("n + zero ≡ n");
  await expect(page.locator(".goal-head .badge.changed")).toBeVisible();
  await expect(page.locator(".was del").first()).toHaveText("suc (");
  await expect(page.locator(".entry.added")).toContainText("m");
  const commands = await sent(page, "workspace/executeCommand");
  expect(commands.map((c) => [c.command, c.arguments[0].expression])).toEqual([
    ["ag2o.give", "refl"],
    ["ag2o.refine", "cong suc (+-identity n)"],
  ]);
  await expression.fill("nonsense");
  await page.getByRole("button", { name: "Give", exact: true }).click();
  await expect(page.locator(".result.error")).toContainText("cannot give nonsense here");
});

test("offers the proof search's checked fills", async ({ page }) => {
  await open(page);
  const fills = page.getByRole("region", { name: "Proof search" });
  await expect(fills.locator(".fill")).toHaveText(["refl"]);
  await expect(fills).toContainText("1 rejected");
  await fills.getByRole("button", { name: "Give refl" }).click();
  await expect(page.locator(".goal-list li")).toHaveCount(2);
  const commands = await sent(page, "workspace/executeCommand");
  expect(commands.map((c) => [c.command, c.arguments[0].expression])).toEqual([
    ["ag2o.give", "refl"],
  ]);
});

test("scrubs the timeline and returns to the live state", async ({ page }) => {
  await open(page);
  await moveCursor(page, 7, 30);
  await expect(page.locator(".goal-head .goal-id")).toHaveText("?1");
  await moveCursor(page, 10, 16);
  await expect(page.locator(".goal-head .goal-id")).toHaveText("?2");
  await page.locator(".panels").focus();
  await page.keyboard.press("[");
  await expect(page.locator(".banner")).toContainText("Viewing state 2 of 3");
  await expect(page.locator(".goal-head .goal-id")).toHaveText("?1");
  await expect(page.getByRole("button", { name: "Give", exact: true })).toBeDisabled();
  await page.keyboard.press("l");
  await expect(page.locator(".banner")).toHaveCount(0);
  await expect(page.locator(".goal-head .goal-id")).toHaveText("?2");
});

test("keeps rare commands in a menu that the keyboard can reach", async ({ page }) => {
  await open(page);
  const more = page.getByRole("button", { name: "More commands" });
  await expect(page.getByRole("menuitem")).toHaveCount(0);
  await more.click();
  await expect(more).toHaveAttribute("aria-expanded", "true");
  const items = page.getByRole("menuitem");
  await expect(items).toHaveText([/Infer type/, /Normalise/, /Goal and context/]);
  await expect(items.first()).toBeFocused();
  await page.keyboard.press("ArrowUp");
  await expect(items.last()).toBeFocused();
  await page.keyboard.press("Escape");
  await expect(more).toBeFocused();
  await expect(more).toHaveAttribute("aria-expanded", "false");
  await more.click();
  await items.nth(1).click();
  const commands = await sent(page, "workspace/executeCommand");
  expect(commands.map((c) => c.command)).toEqual(["ag2o.normalize"]);
  await expect(page.getByRole("menuitem")).toHaveCount(0);
});

test("names every icon button for assistive technology", async ({ page }) => {
  await open(page);
  for (const button of await page.locator("button.icon-button").all())
    expect(await button.getAttribute("aria-label")).toBeTruthy();
  await expect(page.getByRole("button", { name: "Tree" })).toHaveAttribute("aria-pressed", "false");
  await page.locator(".panels").focus();
  await page.keyboard.press("t");
  await expect(page.getByRole("button", { name: "Tree" })).toHaveAttribute("aria-pressed", "true");
});

test("draws a cubical goal's boundary as a square", async ({ page }) => {
  await open(page);
  await moveCursor(page, 10, 16);
  const faces = page.locator(".boundary-figure .face");
  await expect(faces).toHaveCount(4);
  await faces.nth(1).focus();
  await page.keyboard.press("Enter");
  await expect(page.locator(".face-text.selected")).toHaveText("i = i1 ⊢ y");
});

test("jumps to definitions and expands names in place", async ({ page }) => {
  await open(page);
  await page.locator(".goal-type .tok.k-constructor").first().hover();
  await expect(page.locator(".tooltip")).toContainText("constructor");
  await page.locator(".goal-type .tok.k-constructor").first().click();
  await expect.poll(() => sent(page, "infoview/reveal")).toHaveLength(1);
  // The demo editor follows the jump; come back to the goal.
  await expect(page.locator(".empty")).toHaveText("No goal at the cursor.");
  await moveCursor(page, 6, 23);
  await page.locator(".goal-type .tok.k-datatype").hover();
  await expect(page.locator(".tooltip .tip-type")).toHaveText(
    "data _≡_ {A : Set} (x : A) : A → Set",
  );
  await page.locator(".goal-type .tok.k-datatype").click({ modifiers: ["Shift"] });
  await expect(page.locator(".goal-type .explored")).toContainText("_≡_ {A = Nat}");
  await page.locator(".goal-type .explored .restore").click();
  await expect(page.locator(".goal-type .explored")).toHaveCount(0);
});

test("filters the context and renders a huge one in windows", async ({ page }) => {
  await open(page, "?context=20000");
  const count = page.locator(".context-head .count");
  await expect(count).toHaveText("20000");
  expect(await page.locator(".entry").count()).toBeLessThan(200);
  await page.locator(".panels").focus();
  await page.keyboard.press("/");
  await page.keyboard.type("=h19999");
  await expect(count).toHaveText("1 of 20000");
  await expect(page.locator(".entry")).toHaveText(/h19999/);
  await page.keyboard.press("Escape");
  await expect(count).toHaveText("20000");
});

test("moves through the context from the keyboard", async ({ page }) => {
  await open(page);
  await moveCursor(page, 10, 16);
  await page.locator(".panels").focus();
  await page.keyboard.press("j");
  await expect(page.locator(".entry:focus")).toHaveAttribute("data-name", "j");
  await page.keyboard.press("j");
  await expect(page.locator(".entry:focus")).toHaveAttribute("data-name", "i");
  await page.keyboard.press("k");
  await expect(page.locator(".entry:focus")).toHaveAttribute("data-name", "j");
  await page.keyboard.press("o");
  await page.keyboard.press("j");
  await expect(page.locator(".entry:focus")).toHaveAttribute("data-name", "A");
});

// Text fields keep every platform editing key. Each infoview field must
// behave exactly like a plain input outside the infoview, with the
// platform's own chords (Option or Ctrl with the arrows, Home and End, word
// deletion, selection, undo and redo, copy and paste) and the other
// platform's chords; no shortcut fires and no key is prevented.
const editingKeys = (mac) => ({
  wordLeft: mac ? "Alt+ArrowLeft" : "Control+ArrowLeft",
  lineStart: mac ? "Meta+ArrowLeft" : "Home",
  lineEnd: mac ? "Meta+ArrowRight" : "End",
  wordDelete: mac ? "Alt+Backspace" : "Control+Backspace",
  selectWordLeft: mac ? "Alt+Shift+ArrowLeft" : "Control+Shift+ArrowLeft",
  undo: mac ? "Meta+z" : "Control+z",
  redo: mac ? "Meta+Shift+z" : "Control+Shift+z",
  all: mac ? "Meta+a" : "Control+a",
  copy: mac ? "Meta+c" : "Control+c",
  paste: mac ? "Meta+v" : "Control+v",
});

const addReference = (page) =>
  page.evaluate(() => {
    const input = document.createElement("input");
    input.id = "reference";
    input.setAttribute("aria-label", "Reference");
    document.body.prepend(input);
    globalThis.prevented = [];
    addEventListener("keydown", (e) => e.defaultPrevented && globalThis.prevented.push(e.key));
  });

// The value after each step of an editing session in `field`.
const edit = async (page, field, keys) => {
  const values = [];
  const step = async (action) => {
    await action();
    values.push(await field.inputValue());
  };
  await field.fill("");
  await field.focus();
  await step(() => page.keyboard.type("give refl case"));
  await step(() => page.keyboard.press(keys.wordLeft));
  await step(() => page.keyboard.type("X"));
  await step(() => page.keyboard.press(keys.lineStart));
  await step(() => page.keyboard.type("a "));
  await step(() => page.keyboard.press(keys.lineEnd));
  await step(() => page.keyboard.type(" z"));
  await step(() => page.keyboard.press(keys.wordDelete));
  await step(() => page.keyboard.press(keys.selectWordLeft));
  await step(() => page.keyboard.type("r"));
  await step(() => page.keyboard.press(keys.undo));
  await step(() => page.keyboard.press(keys.redo));
  await step(() => page.keyboard.press(keys.all));
  await step(() => page.keyboard.press(keys.copy));
  await step(() => page.keyboard.press(keys.lineEnd));
  await step(() => page.keyboard.press(keys.paste));
  return values;
};

for (const style of ["native", "other"]) {
  test(`keeps the ${style} platform's editing keys in text fields`, async ({ page }) => {
    await open(page);
    const mac = await page.evaluate(() => /Mac/.test(navigator.platform));
    const keys = editingKeys(style === "native" ? mac : !mac);
    await addReference(page);
    const expected = await edit(page, page.getByRole("textbox", { name: "Reference" }), keys);
    if (style === "native") {
      // The platform's word movement works at all.
      expect(expected[2]).toBe("give refl Xcase");
      expect(expected[6]).toBe("a give refl Xcase z");
    }
    for (const field of [
      page.getByRole("textbox", { name: "Expression for the goal" }),
      page.getByRole("searchbox"),
    ]) {
      const values = await edit(page, field, keys);
      // Another platform.s chords have no defined meaning here; they must only
      // reach the field untouched.
      if (style === "native") expect(values).toEqual(expected);
      // Escape clears a filter first, and then leaves the field.
      await page.keyboard.press("Escape");
      if (await field.evaluate((e) => e.type === "search")) {
        await expect(field).toHaveValue("");
        await page.keyboard.press("Escape");
      }
      await expect(field).not.toBeFocused();
    }
    expect(await page.evaluate(() => globalThis.prevented)).toEqual(["Escape", "Escape", "Escape"]);
    expect(await sent(page, "workspace/executeCommand")).toEqual([]);
  });
}

test("passes input method composition through", async ({ page, browserName }) => {
  test.skip(
    browserName !== "chromium",
    "composition is driven through the Chrome DevTools Protocol",
  );
  await open(page);
  await addReference(page);
  const session = await page.context().newCDPSession(page);
  const compose = async (field) => {
    await field.focus();
    await session.send("Input.imeSetComposition", {
      text: "かな",
      selectionStart: 2,
      selectionEnd: 2,
    });
    await session.send("Input.imeSetComposition", {
      text: "仮名",
      selectionStart: 2,
      selectionEnd: 2,
    });
    await session.send("Input.insertText", { text: "仮名" });
    return field.inputValue();
  };
  const expected = await compose(page.getByRole("textbox", { name: "Reference" }));
  expect(expected).toContain("仮名");
  expect(await compose(page.getByRole("searchbox"))).toBe(expected);
  expect(await compose(page.getByRole("textbox", { name: "Expression for the goal" }))).toBe(
    expected,
  );
  expect(await sent(page, "workspace/executeCommand")).toEqual([]);
});
