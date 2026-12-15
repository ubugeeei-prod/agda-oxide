import { describe, expect, it } from "vite-plus/test";
import { brandApp, pathDepth, toSiteRoot } from "./site.ts";

describe("brand paths of a mounted app", () => {
  it("should count the directories above a file", () => {
    expect(pathDepth("index.html")).toBe(0);
    expect(pathDepth("cli/index.html")).toBe(1);
    expect(toSiteRoot(2)).toBe("../../");
  });

  it("should reach the brand's public files from the root and from a mount", () => {
    const url = (mount: string, hostId: string, hostType = "html") =>
      brandApp(mount).experimental.renderBuiltUrl("design/x.css", {
        hostId,
        hostType,
        type: "public",
      });
    expect(url("", "index.html")).toBe("design/x.css");
    expect(url("docs/", "index.html")).toBe("../design/x.css");
    expect(url("docs/", "cli/index.html")).toBe("../../design/x.css");
    expect(url("docs/", "assets/docs.css", "css")).toBe("../../design/x.css");
    expect(url("docs/", "assets/docs.js", "js")).toBeUndefined();
  });

  it("should copy the public files only into the root app", () => {
    expect(brandApp("").build.copyPublicDir).toBe(true);
    expect(brandApp("tutorial/").build.copyPublicDir).toBe(false);
  });
});
