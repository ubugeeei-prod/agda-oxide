import { expect } from "@playwright/test";

// The running head, title and description start at the line numbers.
export async function expectHeadingAlignedWithGutter(page) {
  // Monaco can replace a row or its tokens as the editor scrolls or colours
  // the code. Read both visible boxes in one frame before checking the gap.
  const measurement = await page.waitForFunction(
    () => {
      function visibleBox(selector, text) {
        const element = [...document.querySelectorAll(selector)].find((node) =>
          text.test(node.textContent),
        );
        if (!element || getComputedStyle(element).visibility !== "visible") return null;
        const box = element.getBoundingClientRect();
        return box.width && box.height ? box : null;
      }
      const gutter = visibleBox("#editor .margin-view-overlays .line-numbers", /^1$/);
      const code = visibleBox("#editor .view-lines .view-line span span", /^module\b/);
      if (!gutter || !code) return null;
      return { x: gutter.x, gap: code.x - gutter.right };
    },
    undefined,
    { timeout: 5_000 },
  );
  const { x, gap } = await measurement.jsonValue();
  await measurement.dispose();
  expect(gap).toBeGreaterThanOrEqual(12);
  for (const target of [
    page.locator(".app-title"),
    page.getByRole("heading", { level: 1 }),
    page.locator("#sample-description"),
  ]) {
    await expect.poll(async () => (await target.boundingBox())?.x).toBeCloseTo(x, 0);
  }
}

export async function chooseExample(page, title) {
  await page.getByRole("button", { name: "Examples" }).click();
  await page
    .getByRole("complementary", { name: "Examples" })
    .getByRole("button", { name: title, exact: true })
    .click();
}
