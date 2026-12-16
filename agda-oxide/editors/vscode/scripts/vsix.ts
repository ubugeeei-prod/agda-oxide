// The metadata of the .vsix package: the manifest the installed extension
// reads, the Visual Studio extension manifest, and the content types.

export type Manifest = {
  name: string;
  displayName: string;
  description: string;
  version: string;
  publisher: string;
  license?: string;
  engines: { vscode: string };
  categories?: string[];
  keywords?: string[];
  [key: string]: unknown;
};

/** `<publisher>.<name>-<version>`, the directory VS Code installs into. */
export function installedName(manifest: Manifest): string {
  return `${manifest.publisher}.${manifest.name}-${manifest.version}`;
}

/** package.json without the development fields. */
export function runtimeManifest(manifest: Manifest): Manifest {
  const {
    scripts: _scripts,
    dependencies: _dependencies,
    devDependencies: _devDependencies,
    private: _private,
    ...rest
  } = manifest;
  return rest as Manifest;
}

function xml(text: string): string {
  return text.replace(/[&<>"']/g, (character) => `&#${character.charCodeAt(0)};`);
}

export function vsixManifest(manifest: Manifest): string {
  const properties: [string, string][] = [
    ["Microsoft.VisualStudio.Code.Engine", manifest.engines.vscode],
    ["Microsoft.VisualStudio.Code.ExtensionDependencies", ""],
    ["Microsoft.VisualStudio.Code.ExtensionPack", ""],
    ["Microsoft.VisualStudio.Code.ExtensionKind", "workspace"],
    ["Microsoft.VisualStudio.Code.LocalizedLanguages", ""],
    ["Microsoft.VisualStudio.Services.GitHubFlavoredMarkdown", "true"],
  ];
  return `<?xml version="1.0" encoding="utf-8"?>
<PackageManifest Version="2.0.0" xmlns="http://schemas.microsoft.com/developer/vsx-schema/2011" xmlns:d="http://schemas.microsoft.com/developer/vsx-schema-design/2011">
  <Metadata>
    <Identity Language="en-US" Id="${xml(manifest.name)}" Version="${xml(manifest.version)}" Publisher="${xml(manifest.publisher)}"/>
    <DisplayName>${xml(manifest.displayName)}</DisplayName>
    <Description xml:space="preserve">${xml(manifest.description)}</Description>
    <Tags>${xml((manifest.keywords ?? []).join(","))}</Tags>
    <Categories>${xml((manifest.categories ?? []).join(","))}</Categories>
    <GalleryFlags>Public</GalleryFlags>
    <Properties>
${properties.map(([id, value]) => `      <Property Id="${xml(id)}" Value="${xml(value)}"/>`).join("\n")}
    </Properties>
    <License>extension/LICENSE.txt</License>
  </Metadata>
  <Installation>
    <InstallationTarget Id="Microsoft.VisualStudio.Code"/>
  </Installation>
  <Dependencies/>
  <Assets>
    <Asset Type="Microsoft.VisualStudio.Code.Manifest" Path="extension/package.json" Addressable="true"/>
    <Asset Type="Microsoft.VisualStudio.Services.Content.Details" Path="extension/README.md" Addressable="true"/>
    <Asset Type="Microsoft.VisualStudio.Services.Content.License" Path="extension/LICENSE.txt" Addressable="true"/>
  </Assets>
</PackageManifest>
`;
}

const types: Record<string, string> = {
  ".json": "application/json",
  ".js": "application/javascript",
  ".cjs": "application/javascript",
  ".css": "text/css",
  ".svg": "image/svg+xml",
  ".md": "text/markdown",
  ".vsixmanifest": "text/xml",
  ".xml": "text/xml",
  ".txt": "text/plain",
};

/** `[Content_Types].xml` covering the extension of every entry. */
export function contentTypes(names: readonly string[]): string {
  const extensions = new Set([".vsixmanifest"]);
  for (const name of names) {
    const base = name.slice(name.lastIndexOf("/") + 1);
    const dot = base.lastIndexOf(".");
    extensions.add(dot <= 0 ? "" : base.slice(dot).toLowerCase());
  }
  const defaults = [...extensions]
    .filter((extension) => extension !== "")
    .sort()
    .map(
      (extension) =>
        `<Default Extension="${xml(extension)}" ContentType="${xml(types[extension] ?? "application/octet-stream")}"/>`,
    );
  return `<?xml version="1.0" encoding="utf-8"?>
<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">${defaults.join("")}</Types>
`;
}
