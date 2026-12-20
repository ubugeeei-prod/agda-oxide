import { expect, test } from "@playwright/test";

const documentation = "docs/";
const repository = "https://github.com/ubugeeei-prod/agda-oxide";

test("names the project in a heading broken after its hyphen", async ({ page }) => {
  await page.setViewportSize({ width: 1564, height: 978 });
  await page.goto("./");
  const title = page.getByRole("heading", { level: 1 });
  await expect(title).toHaveText("agda-oxide");

  const lines = await title.evaluate((heading) => {
    const range = document.createRange();
    range.selectNodeContents(heading);
    return new Set([...range.getClientRects()].map(({ top }) => Math.round(top))).size;
  });
  expect(lines).toBe(2);
});

test("links to the documentation and the repository", async ({ page }) => {
  await page.goto("./");
  const links = page.getByRole("navigation", { name: "Project" });
  await expect(links.getByRole("link", { name: "Documentation" })).toHaveAttribute(
    "href",
    documentation,
  );
  await expect(links.getByRole("link", { name: "GitHub" })).toHaveAttribute("href", repository);
  await expect(links.getByRole("link", { name: "Playground" })).toHaveAttribute(
    "href",
    "playground/",
  );
  await expect(page.getByRole("link", { name: "Read the documentation" })).toHaveAttribute(
    "href",
    documentation,
  );
  await expect(page.getByText(/^An Agda toolchain,\s*implemented in OxCaml\.$/)).toBeVisible();
});

test("describes the illustration", async ({ page }) => {
  await page.goto("./");
  await expect(page.getByRole("img")).toHaveAccessibleName(/^Euclid .*1663 engraving$/);
});

test("loads every resource from the site itself", async ({ page }) => {
  const hosts = new Set();
  page.on("request", (request) => {
    const url = new URL(request.url());
    if (url.protocol !== "data:") hosts.add(url.host);
  });
  await page.goto("./");
  await page.evaluate(() => document.fonts.ready);
  expect([...hosts]).toEqual([new URL(page.url()).host]);
});

test("serves the same favicon on every page under the site base", async ({ page, request }) => {
  for (const path of ["./", "docs/", "playground/"]) {
    await page.goto(path);
    const icon = page.locator('link[rel="icon"]');
    const url = await icon.evaluate((link) => link.href);
    expect(new URL(url).pathname).toBe("/agda-oxide/favicon.svg");
    const response = await request.get(url);
    expect(response.ok()).toBe(true);
    expect(response.headers()["content-type"]).toContain("image/svg+xml");
  }
});

test("keeps the page within a 320 pixel viewport", async ({ page }) => {
  await page.setViewportSize({ width: 320, height: 568 });
  await page.goto("./");
  const { scrollWidth, clientWidth } = await page.evaluate(() => {
    const { scrollWidth, clientWidth } = document.documentElement;
    return { scrollWidth, clientWidth };
  });
  expect(scrollWidth).toBe(clientWidth);
  await expect(page.getByRole("heading", { level: 1 })).toBeInViewport({ ratio: 1 });
  await expect(page.getByRole("link", { name: "GitHub" })).toBeInViewport({ ratio: 1 });
  await expect(page.getByRole("link", { name: "Playground" })).toBeInViewport({ ratio: 1 });
});

test("shows a visible focus ring on its links", async ({ page }) => {
  await page.goto("./");
  await page.keyboard.press("Tab");
  const focused = page.getByRole("link", { name: "Ag2O" });
  await expect(focused).toBeFocused();
  await expect(focused).toHaveCSS("outline-style", "solid");
});

test("connects the Ag2O documentation and playground under the site base", async ({ page }) => {
  await page.goto("./");
  await page.getByRole("link", { name: "Read the documentation" }).click();
  await expect(page).toHaveTitle("Documentation — Ag2O");
  await expect(page.locator("html")).toHaveCSS("background-color", "rgb(124, 37, 43)");
  await expect(page.locator("main")).toHaveCSS("background-color", "rgb(232, 230, 222)");
  await expect(page.getByRole("heading", { name: "Getting started" })).toBeVisible();
  await expect(page.locator("article")).toContainText("Check your first module");
  await page.setViewportSize({ width: 320, height: 720 });
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(320);
  await page
    .getByRole("navigation", { name: "Project" })
    .getByRole("link", { name: "Playground" })
    .click();
  await expect(page).toHaveTitle("Playground — Ag2O");
  await page.getByRole("link", { name: "Documentation" }).click();
  await expect(page).toHaveTitle("Documentation — Ag2O");
});

test("connects the development model to the people and discussion forum", async ({ page }) => {
  await page.goto(documentation);
  const contents = page.getByRole("navigation", { name: "Documentation" });
  await contents.getByRole("link", { name: "How we develop" }).click();
  await expect(
    page.getByRole("heading", { name: "Agentic Trunk Based Development" }),
  ).toBeInViewport();
  await contents.getByRole("link", { name: "Community" }).click();
  await expect(page.getByRole("heading", { level: 1, name: "Community" })).toBeInViewport();
  const community = page.locator("article");
  for (const [name, login] of [
    ["mizchi", "mizchi"],
    ["t3tra", "t3tra-dev"],
    ["@ubugeeei", "ubugeeei"],
  ]) {
    await expect(community.getByRole("link", { name, exact: true })).toHaveAttribute(
      "href",
      `https://github.com/${login}`,
    );
  }
  await expect(community.getByRole("link", { name: "GitHub Discussions" })).toHaveAttribute(
    "href",
    `${repository}/discussions`,
  );
});

test("separates Cubical progress from the release comparison without JavaScript", async ({
  browser,
}) => {
  const page = await browser.newPage({
    javaScriptEnabled: false,
    viewport: { width: 320, height: 720 },
  });
  await page.goto("./");
  await page.getByRole("link", { name: "Development progress" }).click();
  const table = page.getByRole("table", { name: "Package coverage" });
  await expect(table).toBeInViewport();
  await expect(table.getByRole("row", { name: /Cubical upstream/ })).toContainText(
    /\d+(?:\.\d+)?%/,
  );
  await expect(table.getByRole("row", { name: /Cubical Mini/ })).toContainText(/\d+(?:\.\d+)?%/);
  await expect(table.getByRole("row", { name: /Cubical v0\.9/ })).toHaveCount(0);
  const reports = table.getByRole("link");
  await expect(reports).toHaveCount(await table.getByRole("rowheader").count());
  for (const report of await reports.all()) {
    await expect(report).toHaveAttribute(
      "href",
      /^https:\/\/github\.com\/ubugeeei-prod\/agda-oxide\/blob\/(?:[a-f0-9]{40}|main)\/\.x\/bench\/history\//,
    );
  }
  const comparison = page.locator("article details");
  const result = comparison.locator("strong");
  await expect(result).toBeHidden();
  await comparison.getByText("How does Cubical v0.9 compare?").click();
  await expect(result).toBeVisible();
  await expect(result).toHaveText(/[\d,]+ \/ [\d,]+ \([\d.]+%\)/);
  await page.close();
});

test("publishes a large image and canonical sharing links on every page", async ({
  page,
  request,
}) => {
  for (const path of ["", "docs/", "docs/progress/", "playground/"]) {
    await page.goto("./" + path);
    const canonical = "https://ag2o.dev/" + path;
    await expect(page.locator('link[rel="canonical"]')).toHaveAttribute("href", canonical);
    const image = "https://ag2o.dev/images/ag2o.jpg";
    await expect(page.locator('meta[property="og:url"]')).toHaveAttribute("content", canonical);
    await expect(page.locator('meta[property="og:title"]')).toHaveAttribute(
      "content",
      await page.title(),
    );
    await expect(page.locator('meta[property="og:image"]')).toHaveAttribute("content", image);
    await expect(page.locator('meta[name="twitter:image"]')).toHaveAttribute("content", image);
    await expect(page.locator('meta[name="twitter:card"]')).toHaveAttribute(
      "content",
      "summary_large_image",
    );
  }
  const preview = await request.get("images/ag2o.jpg");
  expect(preview.ok()).toBe(true);
  expect(preview.headers()["content-type"]).toContain("image/jpeg");
});

test("colors the documentation's Agda code like the playground", async ({ page }) => {
  await page.goto(documentation);
  const first = page.locator("pre code.language-agda").first();
  await expect(first.locator(".tok-keyword").first()).toHaveCSS("color", "rgb(154, 71, 0)");
  await expect(first.locator(".tok-function").first()).toHaveText("identity");
  await expect(first.locator(".tok-function").first()).toHaveCSS("color", "rgb(24, 89, 173)");
  await expect(first.locator(".tok-sort")).toHaveCSS("color", "rgb(27, 63, 134)");
  await page.goto(`${documentation}compiler/`);
  const cases = page.locator("pre code.language-agda").first();
  await expect(cases.locator(".tok-enumMember").first()).toHaveCSS("color", "rgb(26, 107, 49)");
  await expect(cases.locator(".tok-number")).toHaveText("7");
});
