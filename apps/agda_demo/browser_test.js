import { expect, test } from "@playwright/test";

// The demos run Agda compiled by ag2o build --target js. The markup ones
// get every handler from their views; the hosts attach none.

test("counts with handlers from the markup view", async ({ page }) => {
  await page.goto("agda_demo/");
  const app = page.locator("#html-app");
  await expect(app.getByText("Count: 0")).toBeVisible();
  for (let i = 0; i < 3; i++) await app.getByRole("button", { name: "Increment" }).click();
  await expect(app.getByText("Count: 3")).toBeVisible();
  await expect(app.getByText("Doubled: 6")).toBeVisible();
  await app.getByRole("button", { name: "Reset" }).click();
  await expect(app.getByText("Count: 0")).toBeVisible();
});

test("searches with debounce, Suspense and an error boundary", async ({ page }) => {
  await page.goto("agda_demo/");
  const app = page.locator("#search-app");
  const box = app.getByRole("textbox", { name: "Search" });
  await box.fill("re");
  await expect(app.getByText("Searching…")).toBeVisible();
  await expect(app.getByText("Results: record")).toBeVisible();
  await box.fill("re!");
  await expect(app.getByText("Search failed.")).toBeVisible();
  await box.fill("a");
  await expect(app.getByText("Results: agda, cubical, signal")).toBeVisible();
});

test("patches the signal counter without re-rendering", async ({ page }) => {
  await page.goto("agda_demo/");
  const app = page.locator("#signal-app");
  const button = app.getByRole("button", { name: "+" });
  await button.click();
  await button.click();
  await expect(app.getByText("Count: 2")).toBeVisible();
});
