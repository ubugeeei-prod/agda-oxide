// The landing page's frame. Its content is Markdown in content/index.md,
// built by ag2o-docs_site into a page source like the documentation's: a
// title, a description and one `<article>` holding the heading, the
// tagline, and a paragraph of links. The frame adds the sharing metadata,
// the masthead, and the engraving, and turns the links into the calls to
// action under the tagline.

const site = "https://ag2o.dev/";
const repository = "https://github.com/ubugeeei-prod/agda-oxide";
const image = `${site}images/ag2o.jpg`;
const imageAlt = "Ag2O, an Agda toolchain in OxCaml, beside an engraving of Euclid.";

function required(html: string, pattern: RegExp, what: string) {
  const found = pattern.exec(html);
  if (!found) throw new Error(`The landing page needs ${what}`);
  return found;
}

/** The landing page for its source. */
export function layoutLandingPage(source: string) {
  const [, description] = required(
    source,
    /<meta\s+name="description"\s+content="([^"]*)"\s*\/>/,
    "a description",
  );
  const [, article] = required(source, /<article>([\s\S]*)<\/article>/, "an article");
  const [, heading, tagline, links] = required(
    article,
    /^\s*<h1>([^<]*)<\/h1>\s*<p>([\s\S]*?)<\/p>\s*<p>([\s\S]*?)<\/p>\s*$/,
    "a heading, a tagline and a paragraph of links",
  );
  const title = `Ag2O — ${heading}`;
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<meta name="description" content="${description}" />
<meta name="theme-color" content="#7c252b" />
<title>${title}</title>
<link rel="canonical" href="${site}" />
<meta property="og:type" content="website" />
<meta property="og:site_name" content="Ag2O" />
<meta property="og:title" content="${title}" />
<meta property="og:description" content="${description}" />
<meta property="og:url" content="${site}" />
<meta property="og:image" content="${image}" />
<meta property="og:image:type" content="image/jpeg" />
<meta property="og:image:width" content="1200" />
<meta property="og:image:height" content="630" />
<meta property="og:image:alt" content="${imageAlt}" />
<meta name="twitter:card" content="summary_large_image" />
<meta name="twitter:title" content="${title}" />
<meta name="twitter:description" content="${description}" />
<meta name="twitter:image" content="${image}" />
<meta name="twitter:image:alt" content="${imageAlt}" />
<link rel="icon" type="image/svg+xml" href="/favicon.svg" />
<link rel="preload" href="/design/agda-oxide/assets/fonts/Archivo-variable.woff2" as="font" type="font/woff2" crossorigin />
<link rel="stylesheet" href="/landing.css" />
</head>
<body>
<main class="brand-canvas">
<header class="masthead">
<a class="home" href="docs/" aria-label="Ag2O">Ag<span class="formula-index">2</span>O</a>
<nav aria-label="Project">
<a href="docs/">Documentation</a>
<a href="${repository}">GitHub</a>
<a href="playground/">Playground</a>
</nav>
</header>
<h1 class="title">${heading}</h1>
<figure class="archive">
<picture>
<source type="image/webp" srcset="/images/euclid_brand.webp" />
<img src="/images/euclid_brand.png" width="1200" height="2400" alt="Euclid holding a sheet and a pair of dividers, from a 1663 engraving" />
</picture>
</figure>
<div class="introduction">
<p>${tagline}</p>
${links}
</div>
</main>
</body>
</html>
`;
}
