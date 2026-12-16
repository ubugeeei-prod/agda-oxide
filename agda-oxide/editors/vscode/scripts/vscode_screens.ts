// Screenshots of the packaged extension inside a real VS Code, for design
// reviews: the same scenes in light, dark and high-contrast themes.
//
//   AG2O=/path/to/ag2o SCREENS=/out/dir node scripts/vscode_screens.ts
//
// Playwright drives the downloaded VS Code (VSCODE_VERSION, by default the
// oldest that `engines.vscode` admits) through its Electron renderer, as
// VS Code's own smoke tests do. SCREENS_FILES lists further Agda files,
// separated by the platform's path delimiter, each shown in its own scene
// for information density (inlay hints, highlighting). On Linux without a
// display, run it under `xvfb-run -a`.

import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, delimiter, dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { _electron, type ElectronApplication, type Page } from "@playwright/test";
import { downloadAndUnzipVSCode } from "@vscode/test-electron";
import { screensDemo } from "./screens_demo.ts";

const root = join(dirname(fileURLToPath(import.meta.url)), "..");
const server = process.env.AG2O;
const out = process.env.SCREENS;
if (!server || !out) throw new Error("set AG2O to the ag2o executable and SCREENS to a directory");
const extraFiles = (process.env.SCREENS_FILES ?? "").split(delimiter).filter(Boolean);
const only = new Set((process.env.SCREENS_THEMES ?? "").split(",").filter(Boolean));

const manifest = JSON.parse(readFileSync(join(root, "package.json"), "utf8")) as {
  engines: { vscode: string };
};
const version = process.env.VSCODE_VERSION ?? manifest.engines.vscode.replace(/^\^/, "");
const cache = join(root, "dist", "vscode_test");
const executable = await downloadAndUnzipVSCode({ version, cachePath: cache });

const themes = [
  ["light", "Default Light Modern"],
  ["dark", "Default Dark Modern"],
  ["hc", "Default High Contrast"],
  ["hc_light", "Default High Contrast Light"],
] as const;

const workspace = mkdtempSync(join(tmpdir(), "ag2o-vscode-screens-"));
mkdirSync(join(workspace, ".vscode"));
writeFileSync(
  join(workspace, ".vscode", "settings.json"),
  JSON.stringify({ "ag2o.server.path": server }, null, 2),
);
writeFileSync(join(workspace, "Demo.agda"), screensDemo);
const extras = extraFiles.map((file) => {
  // Each file keeps its directory, so its .agda-lib still owns it.
  return { name: basename(file), path: file };
});

const user = join(cache, "screens_user");
const userSettings = join(user, "User", "settings.json");
mkdirSync(dirname(userSettings), { recursive: true });

const mod = process.platform === "darwin" ? "Meta" : "Control";
const sleep = (ms: number) => new Promise((resolve) => setTimeout(resolve, ms));

function settings(theme: string): void {
  writeFileSync(
    userSettings,
    JSON.stringify(
      {
        "workbench.colorTheme": theme,
        "workbench.startupEditor": "none",
        "workbench.tips.enabled": false,
        "workbench.enableExperiments": false,
        "workbench.layoutControl.enabled": false,
        "window.commandCenter": false,
        "window.titleBarStyle": "custom",
        "window.restoreWindows": "none",
        "editor.fontSize": 14,
        "editor.minimap.enabled": false,
        "editor.renderWhitespace": "none",
        "editor.cursorBlinking": "solid",
        "breadcrumbs.enabled": false,
        "telemetry.telemetryLevel": "off",
        "update.mode": "none",
        "extensions.ignoreRecommendations": true,
        "security.workspace.trust.enabled": false,
        "git.enabled": false,
        "chat.commandCenter.enabled": false,
      },
      null,
      2,
    ),
  );
}

async function command(page: Page, title: string): Promise<void> {
  await page.keyboard.press("F1");
  await page.waitForSelector(".quick-input-widget .quick-input-box input");
  await page.keyboard.type(title, { delay: 5 });
  await sleep(400);
  await page.keyboard.press("Enter");
  await sleep(300);
}

async function goTo(page: Page, line: number, column: number): Promise<void> {
  await page.keyboard.press("Control+G");
  await page.waitForSelector(".quick-input-widget .quick-input-box input");
  await page.keyboard.type(`${line}:${column}`);
  await page.keyboard.press("Enter");
  await sleep(300);
}

async function openFile(page: Page, name: string): Promise<void> {
  await page.keyboard.press(`${mod}+P`);
  await page.waitForSelector(".quick-input-widget .quick-input-box input");
  await page.keyboard.type(name, { delay: 5 });
  await sleep(600);
  await page.keyboard.press("Enter");
  await sleep(800);
}

/** Waits until the status bar's Agda item no longer spins. */
async function checked(page: Page, timeout = 60_000): Promise<void> {
  const deadline = Date.now() + timeout;
  while (Date.now() < deadline) {
    const spinning = await page
      .locator(".statusbar-item .codicon-loading, .statusbar-item .codicon-sync")
      .count();
    const agda = await page.locator(".statusbar-item[aria-label^='Agda']").count();
    if (agda > 0 && spinning === 0) return;
    await sleep(250);
  }
}

async function shot(page: Page, theme: string, scene: string): Promise<void> {
  // Let hovers, decorations and webviews settle.
  await sleep(900);
  const file = join(out!, `${scene}_${theme}.png`);
  await page.screenshot({ path: file });
  console.log(`  ${file}`);
}

async function statusBar(page: Page, theme: string): Promise<void> {
  const bar = page.locator(".part.statusbar");
  await bar.screenshot({ path: join(out!, `status_bar_${theme}.png`) });
}

async function closeAll(page: Page): Promise<void> {
  await page.keyboard.press("Escape");
  await command(page, "View: Close All Editor Groups");
  await sleep(300);
}

async function scenes(page: Page, theme: string): Promise<void> {
  // The editor with goals, and the infoview at a goal whose type changed.
  await openFile(page, "Demo.agda");
  await checked(page);
  await goTo(page, 23, 25);
  await command(page, "Agda: Refine");
  await checked(page);
  await goTo(page, 23, 31);
  await sleep(1500);
  await shot(page, theme, "editor_infoview");
  await statusBar(page, theme);

  // A hover over a goal and over a name.
  await goTo(page, 26, 14);
  await command(page, "Show or Focus Hover");
  await shot(page, theme, "hover_goal");
  await page.keyboard.press("Escape");
  await goTo(page, 21, 19);
  await command(page, "Show or Focus Hover");
  await shot(page, theme, "hover_name");
  await page.keyboard.press("Escape");

  // A query's result after its goal.
  await goTo(page, 26, 15);
  await command(page, "Agda: Infer type");
  await shot(page, theme, "inline_result");

  // The input method while an abbreviation is pending.
  await goTo(page, 32, 1);
  await page.keyboard.press("End");
  await page.keyboard.press("Enter");
  await page.keyboard.type("example : \\bN \\t", { delay: 30 });
  await shot(page, theme, "unicode_input");
  await page.keyboard.press("Escape");
  await page.keyboard.press(`${mod}+Z`);
  await page.keyboard.press(`${mod}+Z`);

  // The goal tree in the sidebar.
  await command(page, "View: Show Agda");
  await shot(page, theme, "goals_tree");
  await command(page, "View: Close Primary Side Bar");

  // A checker error.
  await goTo(page, 31, 1);
  await page.keyboard.press("End");
  await page.keyboard.type(" zero", { delay: 20 });
  await checked(page);
  await goTo(page, 31, 14);
  await sleep(1500);
  await shot(page, theme, "error");
  await command(page, "File: Revert File");

  // The walkthrough.
  await command(page, "Agda: Get started");
  await shot(page, theme, "walkthrough");
  await closeAll(page);

  for (const extra of extras) {
    // Quick Open takes an absolute path.
    await openFile(page, extra.path);
    await checked(page, 180_000);
    await sleep(2000);
    await shot(page, theme, `file_${extra.name.replace(/\W+/g, "_").toLowerCase()}`);
    await closeAll(page);
  }
}

mkdirSync(out, { recursive: true });
for (const [name, theme] of themes) {
  if (only.size > 0 && !only.has(name)) continue;
  console.log(`${name}: ${theme}`);
  settings(theme);
  writeFileSync(join(workspace, "Demo.agda"), screensDemo);
  const app: ElectronApplication = await _electron.launch({
    executablePath: executable,
    args: [
      workspace,
      `--extensionDevelopmentPath=${join(root, "dist", "extension")}`,
      `--user-data-dir=${user}`,
      `--extensions-dir=${join(cache, "screens_extensions")}`,
      "--disable-extensions",
      "--disable-workspace-trust",
      "--skip-welcome",
      "--skip-release-notes",
      "--disable-gpu",
      ...(process.platform === "linux" ? ["--no-sandbox"] : []),
    ],
  });
  try {
    const page = await app.firstWindow();
    await page.waitForSelector(".monaco-workbench", { timeout: 60_000 });
    await app.evaluate(({ BrowserWindow }) => {
      for (const window of BrowserWindow.getAllWindows())
        window.setBounds({ x: 0, y: 0, width: 1440, height: 900 });
    });
    await sleep(2000);
    await scenes(page, name);
  } catch (error) {
    console.log(`  ${name} failed: ${error instanceof Error ? error.stack : String(error)}`);
    const page = app.windows()[0];
    if (page) await page.screenshot({ path: join(out, `failure_${name}.png`) });
  } finally {
    await app.close();
  }
}
