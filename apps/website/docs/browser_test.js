import { expect, test } from "@playwright/test";

// The documentation's pages in reading order, as docs/layout.ts lists them.
const pages = [
  ["docs/", "Getting started", "Getting started"],
  ["docs/cli/", "Run ag2o locally", "Run ag2o locally"],
  ["docs/compiler/", "Compiler and proofs", "Compiler and proofs"],
  ["docs/progress/", "Development progress", "Development progress"],
  ["docs/development/", "Agentic Trunk Based Development", "How we develop"],
  ["docs/community/", "Community", "Community"],
];

test("links every page to its neighbours by their titles", async ({ page }) => {
  for (const [index, [path, title, label]] of pages.entries()) {
    await page.goto(path);
    await expect(page.getByRole("heading", { level: 1 })).toHaveText(title);
    const contents = page.getByRole("navigation", { name: "Documentation" });
    await expect(contents.getByRole("link")).toHaveCount(pages.length);
    await expect(contents.locator('[aria-current="page"]')).toHaveText(label);
    const pager = page.getByRole("navigation", { name: "Previous and next pages" });
    const previous = pages[index - 1];
    const next = pages[index + 1];
    await expect(pager.locator('a[rel="prev"]')).toHaveCount(previous ? 1 : 0);
    await expect(pager.locator('a[rel="next"]')).toHaveCount(next ? 1 : 0);
    if (previous) await expect(pager.locator('a[rel="prev"]')).toContainText(previous[1]);
    if (next) await expect(pager.locator('a[rel="next"]')).toContainText(next[1]);
  }
  await page.goto(pages[0][0]);
  for (const [path, title] of pages.slice(1)) {
    await page.getByRole("link", { name: new RegExp(`^Next ${title}$`) }).click();
    await expect(page).toHaveURL(new RegExp(`${path}$`));
  }
});

test("lists the sections of a page and jumps to them", async ({ page }) => {
  await page.goto("docs/compiler/");
  const sections = page.getByRole("navigation", { name: "On this page" });
  await expect(sections.getByRole("link")).toHaveText([
    "Run a function",
    "Recursion",
    "Specifications and proofs",
  ]);
  await sections.getByRole("link", { name: "Recursion" }).click();
  await expect(page).toHaveURL(/#recursion$/);
  await expect(page.getByRole("heading", { level: 2, name: "Recursion" })).toBeInViewport();
});

test("sends the anchors of the single-page documentation to their pages", async ({ page }) => {
  for (const [anchor, path] of [
    ["cli", "docs/cli/"],
    ["tools", "docs/compiler/"],
    ["progress", "docs/progress/"],
    ["agentic-trunk-based-development", "docs/development/"],
    ["community", "docs/community/"],
  ]) {
    await page.goto(`docs/#${anchor}`);
    await expect(page).toHaveURL(new RegExp(`${path}$`));
  }
  await page.goto("docs/#start");
  await expect(page).toHaveURL(/docs\/#start$/);
  await expect(page.getByRole("heading", { name: "Check your first module" })).toBeInViewport();
});

test("colors shell commands with the Agda palette", async ({ page }) => {
  await page.goto("docs/compiler/");
  const session = page.locator("pre code.language-console");
  await expect(session.locator(".sh-prompt").first()).toHaveText("$ ");
  await expect(session.locator(".sh-command").first()).toHaveText("ag2o");
  await expect(session.locator(".sh-command").first()).toHaveCSS("color", "rgb(24, 89, 173)");
  await expect(session.locator(".sh-flag").first()).toHaveText("--nat");
  await expect(session.locator(".sh-flag").first()).toHaveCSS("color", "rgb(154, 71, 0)");
  await expect(session.locator(".sh-output").first()).toHaveText("7");
});

test("copies a block's commands without prompts or output", async ({ page, context }) => {
  await context.grantPermissions(["clipboard-read", "clipboard-write"]);
  await page.goto("docs/compiler/");
  const buttons = page.getByRole("button", { name: /^Copy the/ });
  await expect(buttons).toHaveCount(2);
  const session = page.getByRole("button", { name: "Copy the commands" });
  await session.click();
  await expect(page.getByRole("button", { name: "Copied" })).toHaveText("Copied");
  await expect(page.locator("[aria-live=polite]")).toHaveText("Copied to the clipboard");
  expect(await page.evaluate(() => navigator.clipboard.readText())).toBe(
    "ag2o run --nat 0,2,7 cases.agda\nag2o build --nat -o cases cases.agda\n./cases 0,2,7",
  );
  await expect(session).toHaveText("Copy", { timeout: 4000 });

  // By keyboard: the Agda block's button copies the module as written.
  await page.getByRole("button", { name: "Copy the Agda code" }).focus();
  await page.keyboard.press("Enter");
  await expect(page.getByRole("button", { name: "Copied" })).toBeFocused();
  expect(await page.evaluate(() => navigator.clipboard.readText())).toMatch(
    /^module cases where\nimport Agda\.Builtin\.Nat as N\n\n[\s\S]*N\._\*_ n n$/,
  );
});

test("keeps every page within a 320 pixel viewport", async ({ page }) => {
  await page.setViewportSize({ width: 320, height: 640 });
  for (const [path] of pages) {
    await page.goto(path);
    const { scrollWidth, clientWidth } = await page.evaluate(() => {
      const { scrollWidth, clientWidth } = document.documentElement;
      return { scrollWidth, clientWidth };
    });
    expect(scrollWidth, path).toBe(clientWidth);
    await expect(page.getByRole("heading", { level: 1 })).toBeInViewport();
  }
});
