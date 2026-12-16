import { describe, expect, it } from "vite-plus/test";
import {
  contentTypes,
  installedName,
  runtimeManifest,
  vsixManifest,
  type Manifest,
} from "./vsix.ts";
import { unzip, zip } from "./zip.ts";

describe("zip", () => {
  it("should round-trip entries in name order", () => {
    const archive = zip([
      { name: "b/ünï.txt", data: Buffer.from("second") },
      { name: "a.json", data: Buffer.from("{}".repeat(1000)) },
      { name: "empty", data: new Uint8Array() },
    ]);
    expect(unzip(archive).map((entry) => [entry.name, Buffer.from(entry.data).toString()])).toEqual(
      [
        ["a.json", "{}".repeat(1000)],
        ["b/ünï.txt", "second"],
        ["empty", ""],
      ],
    );
  });

  it("should be reproducible", () => {
    const entries = [{ name: "x", data: Buffer.from("same") }];
    expect(zip(entries).equals(zip([...entries]))).toBe(true);
  });

  it("should reject duplicate names", () => {
    expect(() =>
      zip([
        { name: "x", data: new Uint8Array() },
        { name: "x", data: new Uint8Array() },
      ]),
    ).toThrow(/duplicate/);
  });
});

describe("vsix metadata", () => {
  const manifest: Manifest = {
    name: "agda-oxide",
    displayName: "Agda <Oxide>",
    description: "d & e",
    version: "0.1.0",
    publisher: "ag2o",
    engines: { vscode: "^1.91.0" },
    scripts: { build: "x" },
    devDependencies: {},
    dependencies: {},
    private: true,
  };

  it("should name the installed directory", () => {
    expect(installedName(manifest)).toBe("ag2o.agda-oxide-0.1.0");
  });

  it("should drop development fields from the shipped manifest", () => {
    expect(Object.keys(runtimeManifest(manifest))).toEqual([
      "name",
      "displayName",
      "description",
      "version",
      "publisher",
      "engines",
    ]);
  });

  it("should escape the manifest's text", () => {
    const xml = vsixManifest(manifest);
    expect(xml).toContain("<DisplayName>Agda &#60;Oxide&#62;</DisplayName>");
    expect(xml).toContain(
      `<Identity Language="en-US" Id="agda-oxide" Version="0.1.0" Publisher="ag2o"/>`,
    );
  });

  it("should declare a content type per file extension", () => {
    const types = contentTypes([
      "extension/out/extension.cjs",
      "extension/package.json",
      "extension/LICENSE.txt",
    ]);
    expect(types).toContain(`<Default Extension=".cjs" ContentType="application/javascript"/>`);
    expect(types).toContain(`<Default Extension=".txt" ContentType="text/plain"/>`);
    expect(types).toContain(`<Default Extension=".vsixmanifest" ContentType="text/xml"/>`);
  });
});
