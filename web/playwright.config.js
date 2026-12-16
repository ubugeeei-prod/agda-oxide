import { defineConfig, devices } from "@playwright/test";

// Every app's browser tests run against the assembled site, served under a
// repository path as GitHub Pages serves a project site.
const baseURL = "http://127.0.0.1:4173/agda-oxide/";
const infoviewURL = "http://127.0.0.1:4175/";

export default defineConfig({
  use: { baseURL },
  projects: [
    { name: "site", testMatch: "site/landing_test.js" },
    { name: "docs", testMatch: "docs/browser_test.js" },
    { name: "tutorial", testMatch: "tutorial/browser_test.js" },
    { name: "playground", testMatch: ["playground/browser_test.js", "playground/phone_test.js"] },
    { name: "editor", testMatch: "editor/browser_test.js" },
    // Without EditContext, WebKit runs the editor's textarea input path.
    {
      name: "editor-webkit",
      testMatch: "editor/browser_test.js",
      use: devices["Desktop Safari"],
    },
    { name: "agda_demo", testMatch: "agda_demo/browser_test.js" },
    { name: "iphone", testMatch: "playground/iphone_test.js", use: devices["iPhone 15"] },
    // The infoview is not part of the site: ag2o embeds it, and its demo page
    // plays the editor and the server.
    ...[
      ["infoview", devices["Desktop Chrome"]],
      ["infoview-webkit", devices["Desktop Safari"]],
    ].map(([name, device]) => ({
      name,
      testDir: "../agda-oxide/editors/infoview",
      testMatch: "browser_test.js",
      use: { ...device, baseURL: infoviewURL },
    })),
  ],
  webServer: [
    {
      command:
        "pnpm --dir site preview --host 127.0.0.1 --port 4173 --strictPort --base /agda-oxide/",
      url: baseURL,
    },
    {
      command:
        "pnpm --dir ../agda-oxide/editors/infoview preview --host 127.0.0.1 --port 4175 --strictPort",
      url: infoviewURL,
    },
  ],
});
