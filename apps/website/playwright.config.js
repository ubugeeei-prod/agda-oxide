import { defineConfig, devices } from "@playwright/test";

const baseURL = "http://127.0.0.1:4173/agda-oxide/";

export default defineConfig({
  use: { baseURL },
  projects: [
    {
      name: "chromium",
      testMatch: [
        "playground/browser_test.js",
        "landing_test.js",
        "docs/browser_test.js",
        "tutorial/browser_test.js",
        "agda_demo/browser_test.js",
        "editor/browser_test.js",
      ],
    },
    { name: "iphone", testMatch: "playground/iphone_test.js", use: devices["iPhone 15"] },
  ],
  webServer: {
    command: "pnpm preview --host 127.0.0.1 --port 4173 --strictPort --base /agda-oxide/",
    url: baseURL,
  },
});
