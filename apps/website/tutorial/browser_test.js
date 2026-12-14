import { expect, test } from "@playwright/test";

test("checks all four tutorial edits with the browser's Agda worker", async ({ page }) => {
  await page.goto("playground/");
  await page.getByRole("link", { name: "Agda 入門" }).click();
  await expect(page.getByRole("heading", { level: 1 })).toHaveText("はじめての Agda");

  const explanation = await page
    .getByRole("heading", { name: "残りが 0 件だったら？" })
    .boundingBox();
  const editor = await page.locator("#editor").boundingBox();
  expect(explanation.x + explanation.width).toBeLessThan(editor.x);

  const status = page.getByRole("status");
  const diagnostics = page.getByRole("list", { name: "診断" });
  const source = page.getByRole("textbox", { name: "Agda ソースコード" });
  const edits = [
    { message: /incomplete pattern/, keys: ["Home"], text: "decrement zero = zero\n" },
    {
      message: /Readings 0/,
      keys: ["End", "Shift+Home"],
      text: "sample = first (cons 12 nil)",
    },
    {
      message: /Readings n/,
      keys: ["End", "Shift+Home"],
      text: "fill (suc n) value = cons value (fill n value)",
    },
    {
      message: /value ≡ suc value/,
      keys: ["ArrowUp", "End", ...Array("suc value".length).fill("Shift+ArrowLeft")],
      text: "value",
    },
  ];
  for (const [index, { message, keys, text }] of edits.entries()) {
    await expect(status).toHaveText("型エラーがあります");
    await diagnostics.getByRole("button", { name: message }).click();
    for (const key of keys) await source.press(key);
    await page.keyboard.insertText(text);
    await expect(status).toHaveText("型チェック成功");
    await expect(diagnostics).toBeHidden();
    if (index < edits.length - 1) await page.getByRole("link", { name: /^次へ / }).click();
  }

  await page.getByRole("link", { name: "前へ 渡した件数が戻り値の型になる" }).click();
  await expect(status).toHaveText("型チェック成功");
  await page.getByRole("button", { name: "初期コードに戻す" }).click();
  await expect(status).toHaveText("型エラーがあります");
});

test("opens a bookmarked lesson and stacks the editor below it on a phone", async ({ page }) => {
  await page.setViewportSize({ width: 320, height: 700 });
  await page.goto("tutorial/#nonempty");
  const heading = page.getByRole("heading", { name: "先頭を取るには 1 件いる" });
  await expect(heading).toBeVisible();
  const explanation = await heading.boundingBox();
  const editor = await page.locator("#editor").boundingBox();
  expect(explanation.y + explanation.height).toBeLessThan(editor.y);
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(320);
  const diagnostic = page.getByRole("list", { name: "診断" }).getByRole("button").first();
  await diagnostic.click();
  await expect(page.getByRole("textbox", { name: "Agda ソースコード" })).toBeFocused();
});

test("keeps the editor and the page scroll steady while repairing an error on a phone", async ({
  page,
}) => {
  await page.setViewportSize({ width: 390, height: 740 });
  await page.goto("tutorial/#nonempty");
  const diagnostics = page.getByRole("list", { name: "診断" });
  await diagnostics.getByRole("button", { name: /Readings 0/ }).click();

  const layout = () =>
    page.locator("#editor").evaluate((node) => {
      const { y, height } = node.getBoundingClientRect();
      return { y, height, scrollY };
    });
  const before = await layout();
  const input = page.getByRole("textbox", { name: "Agda ソースコード" });
  await input.press("End");
  await page.keyboard.insertText("x");
  await expect(diagnostics).toContainText("nilx");
  expect(await layout()).toEqual(before);

  await input.press("End");
  await input.press("Shift+Home");
  await page.keyboard.insertText("sample = first (cons 12 nil)");
  await expect(page.getByRole("status")).toHaveText("型チェック成功");
  expect(await layout()).toEqual(before);
});

test("draws a themed diagnostic hover above the editor content", async ({ page }) => {
  await page.goto("tutorial/");
  await expect(page.getByRole("status")).toHaveText("型エラーがあります");
  const clause = page.locator(".view-line").filter({ hasText: "decrement (suc n) = n" });
  await clause.getByText("decrement", { exact: true }).hover();
  const hover = page.locator("#editor-overlays .monaco-hover").filter({
    hasText: "incomplete pattern matching",
  });
  await expect(hover).toBeVisible();
  await expect(hover).toHaveCSS("background-color", "rgb(244, 243, 238)");
});

test("names the neighbouring lessons and copies the worked answer", async ({ page, context }) => {
  await context.grantPermissions(["clipboard-read", "clipboard-write"]);
  await page.goto("tutorial/#length");
  await expect(page.locator(".folio")).toHaveText("3 / 4");
  const steps = page.getByRole("navigation", { name: "チュートリアルのステップ" });
  await expect(steps.locator('[aria-current="step"]')).toHaveText("戻り値の長さ");
  const pager = page.getByRole("navigation", { name: "前後のステップ" });
  await expect(pager.getByRole("link")).toHaveText([
    "前へ 先頭を取るには 1 件いる",
    "次へ 先頭に入る値まで確かめる",
  ]);
  await pager.getByRole("link", { name: /^次へ/ }).click();
  await expect(page).toHaveURL(/#equality$/);
  await expect(page.locator(".folio")).toHaveText("4 / 4");
  await expect(pager.getByRole("link")).toHaveCount(1);

  await page.getByText("もう一問：2 番目の値を取る").click();
  await page.getByText("解答例").click();
  const answer = page.locator("pre code.language-agda");
  // The answer alone does not check, so it keeps the lexical colours.
  await expect(answer.locator(".tok-operator").first()).toHaveText(":");
  await expect(answer.locator(".tok-operator").first()).toHaveCSS("color", "rgb(107, 94, 78)");
  await page.getByRole("button", { name: "Agda のコードをコピー" }).click();
  await expect(page.getByRole("button", { name: "コピーしました" })).toBeVisible();
  expect(await page.evaluate(() => navigator.clipboard.readText())).toBe(
    await answer.evaluate((code) => code.textContent),
  );
  expect(await page.evaluate(() => navigator.clipboard.readText())).toMatch(/^second : /);
});
