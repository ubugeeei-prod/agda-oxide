import { defineConfig, devices } from "@playwright/test";

// Every app's browser tests run against the assembled site, served under a
// repository path as GitHub Pages serves a project site.
const baseURL = "http://127.0.0.1:4173/agda-oxide/";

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
  ],
  webServer: {
    command:
      "pnpm --dir site preview --host 127.0.0.1 --port 4173 --strictPort --base /agda-oxide/",
    url: baseURL,
  },
});
