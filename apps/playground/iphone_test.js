import { expect, test } from "@playwright/test";

test("checks and navigates Agda code on an emulated iPhone", async ({ page }) => {
  await page.goto("playground/");
  await expect(page.getByRole("status")).toHaveText("1 error");

  await page.getByRole("button", { name: "Diagnostics", exact: true }).tap();
  await page.getByRole("list", { name: "Diagnostics" }).getByRole("button").tap();
  await expect(page.locator("#cursor-position")).toContainText("Ln 15,");

  await page.getByRole("tab", { name: "Outline" }).tap();
  const declarations = page.getByRole("list", { name: "Declarations" });
  await declarations.getByRole("button", { name: "_++_", exact: true }).tap();
  await expect(page.locator("#cursor-position")).toHaveText("Ln 14, Col 5");

  const back = page.getByRole("button", { name: "Back to previous location" });
  await back.tap();
  await expect(page.locator("#cursor-position")).toContainText("Ln 15,");
  await expect(back).toBeDisabled();

  await declarations.getByRole("button", { name: "_++_", exact: true }).tap();
  await page.getByRole("button", { name: "Insert λ", exact: true }).tap();
  await expect(page.locator(".view-lines")).toContainText(/λ\s*:\s*∀/);
  await expect(back).toBeDisabled();
});
