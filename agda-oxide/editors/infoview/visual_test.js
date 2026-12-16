import { expect, test } from "@playwright/test";

// The infoview as VS Code hosts it, in Light Modern, Dark Modern and High
// Contrast (src/vscode_themes.ts), compared with the baselines in .snap/.
// The baselines are rendered by Chromium on Linux, as CI runs it; other
// platforms draw text differently and skip the comparison. Regenerate them
// with `pnpm exec playwright test --project infoview --update-snapshots`
// on Linux after an intended change, and review every image.

const open = async (page, theme) => {
  await page.setViewportSize({ width: 480, height: 640 });
  await page.emulateMedia({ reducedMotion: "reduce" });
  await page.goto(`demo.html?vscode=${theme}`);
  await expect(page.locator(".goal-head .goal-id")).toHaveText("?0");
};
const moveCursor = (page, line, character) =>
  page.evaluate(([l, c]) => globalThis.ag2oDemo.moveCursor(l, c), [line, character]);
// Baselines live at .snap/THEME/SCENE.png: Playwright keeps path segments
// as given, but would rewrite underscores in a single name.
const same = (page, theme, scene) =>
  expect(page).toHaveScreenshot([theme, `${scene}.png`], {
    maxDiffPixelRatio: 0.01,
    animations: "disabled",
  });

for (const theme of ["light", "dark", "hc"]) {
  test.describe(`in the ${theme} theme`, () => {
    test.skip(
      ({ browserName }) => browserName !== "chromium" || process.platform !== "linux",
      "baselines are Chromium on Linux",
    );

    test("draws a changed goal, its context and the goal list", async ({ page }) => {
      await open(page, theme);
      await moveCursor(page, 7, 30);
      await page.getByRole("button", { name: "Refine" }).click();
      await expect(page.locator(".was del").first()).toBeVisible();
      await page.locator(".panels").focus();
      await same(page, theme, "goal");
    });

    test("draws a hover card over a name", async ({ page }) => {
      await open(page, theme);
      await moveCursor(page, 6, 23);
      await page.locator(".goal-type .tok.k-datatype").hover();
      await expect(page.locator(".tooltip .tip-type")).toHaveText(
        "data _≡_ {A : Set} (x : A) : A → Set",
      );
      await same(page, theme, "hover");
    });

    test("draws the command menu and the timeline", async ({ page }) => {
      await open(page, theme);
      await moveCursor(page, 10, 16);
      await page.getByRole("button", { name: "More commands" }).click();
      await expect(page.getByRole("menuitem", { name: /Infer type/ })).toBeFocused();
      await same(page, theme, "menu");
    });

    test("draws an earlier state and the empty state", async ({ page }) => {
      await open(page, theme);
      await moveCursor(page, 0, 0);
      await expect(page.locator(".empty")).toHaveText("No goal at the cursor.");
      await page.locator(".panels").focus();
      await page.keyboard.press("[");
      await expect(page.locator(".banner")).toBeVisible();
      await same(page, theme, "history");
      await page.keyboard.press("l");
      await same(page, theme, "empty");
    });
  });
}
