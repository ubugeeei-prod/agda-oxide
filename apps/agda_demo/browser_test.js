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

// The UI runtime written in Agda, compiled once to Wasm and once to
// JavaScript from the same source: after every event both builds must show
// the same DOM, and a keyed list keeps the node of every key it keeps.
const html = (page, id) => page.locator(`#${id}`).evaluate((e) => e.innerHTML);

test("runs the counter in Wasm with the same DOM as JavaScript", async ({ page }) => {
  await page.goto("agda_demo/");
  const wasm = page.locator("#wasm-counter");
  await expect(wasm.getByText("Count: 0")).toBeVisible();
  for (const name of ["Increment", "Increment", "Reset", "Increment"]) {
    for (const id of ["wasm-counter", "js-counter"])
      await page.locator(`#${id}`).getByRole("button", { name }).click();
    expect(await html(page, "wasm-counter")).toBe(await html(page, "js-counter"));
  }
  await expect(wasm.getByText("Doubled: 2")).toBeVisible();
});

test("reconciles a keyed list in Wasm, keeping nodes", async ({ page }) => {
  await page.goto("agda_demo/");
  const wasm = page.locator("#wasm-todos");
  await expect(wasm.getByText("milk")).toBeVisible();
  const mark = (id) =>
    page.locator(`#${id}`).evaluate((root) => {
      for (const li of root.querySelectorAll("li")) li.dataset.seen = li.textContent;
    });
  const kept = (id) =>
    page
      .locator(`#${id}`)
      .evaluate((root) =>
        [...root.querySelectorAll("li")].map((li) => li.dataset.seen ?? "new").join(","),
      );
  await mark("wasm-todos");
  await mark("js-todos");
  // Insert, reorder, remove.
  for (const name of ["Add", "Reverse", "Remove first"]) {
    for (const id of ["wasm-todos", "js-todos"])
      await page.locator(`#${id}`).getByRole("button", { name }).click();
    expect(await html(page, "wasm-todos")).toBe(await html(page, "js-todos"));
  }
  await expect(wasm.locator("li")).toHaveText(["bread", "eggs", "milk"]);
  // Every remaining item is the node it was before the changes.
  expect(await kept("wasm-todos")).toBe("bread,eggs,milk");
  expect(await kept("js-todos")).toBe("bread,eggs,milk");
});
