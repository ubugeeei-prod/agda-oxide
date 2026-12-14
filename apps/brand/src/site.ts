// How an app of the site builds against the brand. Every app is built on its
// own with a relative base and then mounted below the site root by
// apps/site: the landing page at the root, the documentation at docs/, and
// so on. The brand's public files (the design handoff, the images, the
// favicon) are served once, at the root, so an app's pages reach them
// through as many parent directories as the page lies below the root.

import { execFileSync } from "node:child_process";
import { fileURLToPath } from "node:url";

/** The brand's public directory: design/agda-oxide/, images/, favicon.svg. */
export const brandPublic = fileURLToPath(new URL("../public/", import.meta.url));

/** The checker's Wasm language server, which colours Agda code at build time. */
export const checkerWorker = fileURLToPath(
  new URL("../../../_build/default/apps/playground/agx_worker.bc.wasm.js", import.meta.url),
);

/** The design handoff's notices, and their names in the site's licenses/. */
export const designNotices = [
  ["design/agda-oxide/assets/fonts/Archivo-OFL.txt", "archivo.txt"],
  ["design/agda-oxide/assets/fonts/EBGaramond-OFL.txt", "eb_garamond.txt"],
  ["design/agda-oxide/assets/fonts/IBMPlexMono-OFL.txt", "ibm_plex_mono.txt"],
  ["design/agda-oxide/assets/fonts/JuliaMono-OFL.txt", "juliamono.txt"],
  ["design/agda-oxide/ASSET-SOURCES.md", "asset_sources.md"],
] as const;

/** The path from a file `depth` directories below the site root back to it. */
export function toSiteRoot(depth: number) {
  return "../".repeat(depth);
}

/** The directories of a path: `cli/index.html` lies one below its app. */
export function pathDepth(path: string) {
  return path.split("/").length - 1;
}

/** The Vite settings an app mounted at `mount` (such as `docs/`, or `` for
    the root) needs to use the brand's public files. Only the root app copies
    them into its output. */
export function brandApp(mount: string) {
  const mountDepth = mount ? pathDepth(mount) : 0;
  return {
    base: "./",
    publicDir: brandPublic,
    build: { copyPublicDir: mount === "" },
    experimental: {
      renderBuiltUrl(
        filename: string,
        { hostId, hostType, type }: { hostId: string; hostType: string; type: string },
      ) {
        if (type !== "public" || hostType === "js") return undefined;
        return toSiteRoot(pathDepth(hostId) + mountDepth) + filename;
      },
    },
  };
}

/** The commit the site is built from: GitHub Actions names it, and a local
    build asks Git. A build outside a checkout has none. */
export function buildCommit() {
  if (process.env.GITHUB_SHA) return process.env.GITHUB_SHA;
  try {
    return execFileSync("git", ["rev-parse", "HEAD"], { encoding: "utf8" }).trim();
  } catch {
    return "";
  }
}
