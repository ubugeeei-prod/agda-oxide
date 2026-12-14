// The documentation's pages and the frame the build puts around each one.
// A page's source holds its title, its description, and one `<article>` of
// plain HTML: an `<h1>` and sections headed by `<h2 id>`. The build adds the
// shared head, the frontispiece with the contents, a folio number, the
// "On this page" list, and the links to the previous and next pages.

/** A documentation page: its directory under `docs/`, its title, and its
    short name in the contents. `anchors` are the fragments of the old
    single-page documentation that now lead to it. */
export type DocsPage = {
  path: string;
  title: string;
  label: string;
  anchors: readonly string[];
};

/** The pages in reading order. */
export const docsPages: readonly DocsPage[] = [
  { path: "", title: "Getting started", label: "Getting started", anchors: ["start"] },
  { path: "cli/", title: "Run ag2o locally", label: "Run ag2o locally", anchors: ["cli"] },
  {
    path: "compiler/",
    title: "Compiler and proofs",
    label: "Compiler and proofs",
    anchors: ["tools"],
  },
  {
    path: "progress/",
    title: "Development progress",
    label: "Development progress",
    anchors: ["progress"],
  },
  {
    path: "development/",
    title: "Agentic Trunk Based Development",
    label: "How we develop",
    anchors: ["agentic-trunk-based-development"],
  },
  { path: "community/", title: "Community", label: "Community", anchors: ["community"] },
];

/** The page an old `docs/#anchor` link meant, relative to `docs/`, if it
    moved to another page. */
export function legacyTarget(hash: string) {
  const anchor = hash.replace(/^#/, "");
  const page = docsPages.find(({ anchors }) => anchors.includes(anchor));
  return page?.path || undefined;
}

/** The index of the page whose source is `docs/<path>index.html`, given the
    path relative to `docs/` with `/` separators. */
export function pageIndex(relative: string) {
  const path = relative.replace(/index\.html$/, "");
  return docsPages.findIndex((page) => page.path === path);
}

const site = "https://ag2o.dev/";
const repository = "https://github.com/ubugeeei-prod/agda-oxide";

function required(html: string, pattern: RegExp, what: string) {
  const found = pattern.exec(html);
  if (!found) throw new Error(`A documentation page needs ${what}`);
  return found;
}

/** The section headings of an article, for "On this page". */
export function sectionHeadings(article: string) {
  return [...article.matchAll(/<h2 id="([\w-]+)"[^>]*>([\s\S]*?)<\/h2>/g)].map(
    ([, id, heading]) => ({ id, text: heading.replace(/<[^>]+>/g, "").trim() }),
  );
}

/** The page at `index` in its frame. */
export function layoutDocsPage(html: string, index: number) {
  const page = docsPages[index];
  if (!page) throw new Error(`No documentation page ${index}`);
  const [, title] = required(html, /<title>([^<]*)<\/title>/, "a title");
  const [, description] = required(
    html,
    /<meta\s+name="description"\s+content="([^"]*)"\s*\/>/,
    "a description",
  );
  const [article, , body] = required(html, /(<article>([\s\S]*)<\/article>)/, "an article");
  if (!/^\s*<h1>/.test(body)) throw new Error(`${page.title} must start with its <h1>`);
  const up = page.path ? "../".repeat(page.path.split("/").length - 1) : "";
  const href = (target: DocsPage) => `${up}${target.path}` || "./";
  const url = `${site}docs/${page.path}`;
  const image = `${site}images/ag2o.jpg`;
  const imageAlt = "Ag2O, an Agda toolchain in OxCaml, beside an engraving of Euclid.";

  const head = [
    `<meta name="theme-color" content="#7c252b" />`,
    `<link rel="canonical" href="${url}" />`,
    `<meta property="og:type" content="website" />`,
    `<meta property="og:site_name" content="Ag2O" />`,
    `<meta property="og:title" content="${title}" />`,
    `<meta property="og:description" content="${description}" />`,
    `<meta property="og:url" content="${url}" />`,
    `<meta property="og:image" content="${image}" />`,
    `<meta property="og:image:type" content="image/jpeg" />`,
    `<meta property="og:image:width" content="1200" />`,
    `<meta property="og:image:height" content="630" />`,
    `<meta property="og:image:alt" content="${imageAlt}" />`,
    `<meta name="twitter:card" content="summary_large_image" />`,
    `<meta name="twitter:title" content="${title}" />`,
    `<meta name="twitter:description" content="${description}" />`,
    `<meta name="twitter:image" content="${image}" />`,
    `<meta name="twitter:image:alt" content="${imageAlt}" />`,
    `<link rel="icon" type="image/svg+xml" href="/favicon.svg" />`,
    `<link rel="preload" href="/design/agda-oxide/assets/fonts/eb-garamond-roman-variable.woff2" as="font" type="font/woff2" crossorigin />`,
    `<link rel="stylesheet" href="/design/agda-oxide/styles.css" />`,
    `<link rel="stylesheet" href="/design/agda-oxide/folio.css" />`,
    `<link rel="stylesheet" href="/docs/docs.css" />`,
    `<script type="module" src="/docs/docs.ts"></script>`,
  ];
  if (index === 0) {
    // The documentation was one page; its old fragments lead to the new pages.
    const moved = Object.fromEntries(
      docsPages.flatMap((target) =>
        target.path ? target.anchors.map((anchor) => [anchor, target.path]) : [],
      ),
    );
    head.push(
      `<script>(function(){var moved=${JSON.stringify(moved)};var target=moved[location.hash.slice(1)];if(target)location.replace(target);})();</script>`,
    );
  }

  const contents = docsPages
    .map((target, at) => {
      const current = at === index ? ` aria-current="page"` : "";
      return `<li><a href="${href(target)}"${current}>${target.label}</a></li>`;
    })
    .join("\n");

  const headings = sectionHeadings(body);
  const onThisPage = headings.length
    ? `<nav class="on-this-page" aria-label="On this page">
<p class="margin-label">On this page</p>
<ol>
${headings.map(({ id, text }) => `<li><a href="#${id}">${text}</a></li>`).join("\n")}
</ol>
</nav>`
    : "";

  const previous = docsPages[index - 1];
  const next = docsPages[index + 1];
  const pager = `<nav class="pager" aria-label="Previous and next pages">
${previous ? `<a class="pager-previous" href="${href(previous)}" rel="prev"><span class="pager-label">Previous</span> <span class="pager-title">${previous.title}</span></a>` : ""}
${next ? `<a class="pager-next" href="${href(next)}" rel="next"><span class="pager-label">Next</span> <span class="pager-title">${next.title}</span></a>` : ""}
</nav>`;

  const frame = `<body class="docs-page">
<a class="skip-link" href="#content">Skip to the text</a>
<header class="frontispiece">
<a class="folio-wordmark" href="${up}../" aria-label="Ag2O home">Ag<span class="formula-index">2</span>O</a>
<p class="frontispiece-tagline">An Agda toolchain, implemented in OxCaml.</p>
<nav class="contents" aria-label="Documentation">
<p class="margin-label">Documentation</p>
<ol>
${contents}
</ol>
</nav>
<figure class="frontispiece-figure">
<picture>
<source type="image/webp" srcset="/images/euclid_figure.webp" />
<img src="/images/euclid_figure.png" width="480" height="1040" alt="" />
</picture>
</figure>
<nav class="project" aria-label="Project">
<a href="${up}../playground/">Playground</a>
<a href="${up}../tutorial/" lang="ja">Agda 入門</a>
<a href="${repository}">GitHub</a>
</nav>
</header>
<main class="sheet" id="content">
<p class="folio">${index + 1} of ${docsPages.length}</p>
<div class="sheet-body">
${article.replace("</h1>", `</h1>\n${onThisPage}`)}
</div>
${pager}
</main>
</body>`;

  return html
    .replace("</head>", `${head.join("\n")}\n</head>`)
    .replace(/<body>[\s\S]*<\/body>/, frame);
}
