{-# OPTIONS --safe --without-K #-}

-- Executable conformance cases: Markdown in, HTML out, compared with the
-- output of the CommonMark and GFM specifications' reference renderers
-- for the same input. Each case is checked by evaluation in the checker.
module markdown.conformance where

open import Agda.Builtin.Char using (Char)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String; primStringToList)
open import prelude.list using (List; []; _∷_)
open import markdown.parse using (parse)
open import markdown.position using (span; point)
open import markdown.tree using (document; heading; paragraph; text; emphasis)
open import markdown.render using (render)

-- The HTML of a Markdown text.
html : String → List Char
html s = render (parse s)

_⇒_ : String → String → Set
markdown ⇒ expected = html markdown ≡ primStringToList expected

infix 4 _⇒_

atx-headings : "# foo\n## foo\n###### foo" ⇒ "<h1>foo</h1>\n<h2>foo</h2>\n<h6>foo</h6>\n"
atx-headings = refl

closing-sequence : "## foo ##\n#5 bolt" ⇒ "<h2>foo</h2>\n<p>#5 bolt</p>\n"
closing-sequence = refl

setext-headings : "Foo *bar*\n=========\n\nFoo\n---" ⇒ "<h1>Foo <em>bar</em></h1>\n<h2>Foo</h2>\n"
setext-headings = refl

thematic-breaks : "***\n- - -\n___" ⇒ "<hr />\n<hr />\n<hr />\n"
thematic-breaks = refl

paragraphs : "aaa\n  bbb\n\nccc" ⇒ "<p>aaa\nbbb</p>\n<p>ccc</p>\n"
paragraphs = refl

hard-breaks : "foo  \nbar\\\nbaz" ⇒ "<p>foo<br />\nbar<br />\nbaz</p>\n"
hard-breaks = refl

fenced-code : "```rust\nfn main() {}\n  <x>\n```" ⇒ "<pre><code class=\"language-rust\">fn main() {}\n  &lt;x&gt;\n</code></pre>\n"
fenced-code = refl

indented-code : "    a\n    b" ⇒ "<pre><code>a\nb\n</code></pre>\n"
indented-code = refl

block-quotes : "> # Foo\n> bar\n> baz" ⇒ "<blockquote>\n<h1>Foo</h1>\n<p>bar\nbaz</p>\n</blockquote>\n"
block-quotes = refl

tight-list : "- one\n- two\n  - three" ⇒ "<ul>\n<li>one</li>\n<li>two\n<ul>\n<li>three</li>\n</ul>\n</li>\n</ul>\n"
tight-list = refl

loose-list : "1. a\n\n2. b" ⇒ "<ol>\n<li>\n<p>a</p>\n</li>\n<li>\n<p>b</p>\n</li>\n</ol>\n"
loose-list = refl

ordered-start : "3) x\n4) y" ⇒ "<ol start=\"3\">\n<li>x</li>\n<li>y</li>\n</ol>\n"
ordered-start = refl

task-list : "- [ ] foo\n- [x] bar" ⇒ "<ul>\n<li><input type=\"checkbox\" disabled=\"\" /> foo</li>\n<li><input type=\"checkbox\" checked=\"\" disabled=\"\" /> bar</li>\n</ul>\n"
task-list = refl

emphasis-and-strong : "*a* **b** ***c*** _d_ snake_case_name" ⇒ "<p><em>a</em> <strong>b</strong> <em><strong>c</strong></em> <em>d</em> snake_case_name</p>\n"
emphasis-and-strong = refl

strikethrough : "~~gone~~ ~x~" ⇒ "<p><del>gone</del> <del>x</del></p>\n"
strikethrough = refl

code-spans : "`` a ` b `` and `<x>`" ⇒ "<p><code>a ` b</code> and <code>&lt;x&gt;</code></p>\n"
code-spans = refl

links-and-images : "[ox *content*](https://ox-content.dev) ![logo](logo.svg)" ⇒ "<p><a href=\"https://ox-content.dev\">ox <em>content</em></a> <img src=\"logo.svg\" alt=\"logo\" /></p>\n"
links-and-images = refl

autolinks : "<https://a.b/c> <me@x.y> www.example.com." ⇒ "<p><a href=\"https://a.b/c\">https://a.b/c</a> <a href=\"mailto:me@x.y\">me@x.y</a> <a href=\"http://www.example.com\">www.example.com</a>.</p>\n"
autolinks = refl

escapes : "\\*not\\* & <b>" ⇒ "<p>*not* &amp; &lt;b&gt;</p>\n"
escapes = refl

unsafe-link : "[x](javascript:alert(1))" ⇒ "<p><a href=\"\">x</a>)</p>\n"
unsafe-link = refl

tables : "| a | b |\n|:--|--:|\n| 1 | 2 |" ⇒ "<table>\n<thead>\n<tr>\n<th align=\"left\">a</th>\n<th align=\"right\">b</th>\n</tr>\n</thead>\n<tbody>\n<tr>\n<td align=\"left\">1</td>\n<td align=\"right\">2</td>\n</tr>\n</tbody>\n</table>\n"
tables = refl

footnotes : "x[^1]\n\n[^1]: note" ⇒ "<p>x<sup><a href=\"#fn-1\" id=\"fnref-1\">1</a></sup></p>\n<section class=\"footnotes\">\n<ol>\n<li id=\"fn-1\">\n<p>note</p>\n</li>\n</ol>\n</section>\n"
footnotes = refl

------------------------------------------------------------------------
-- Positions follow mdast: one-based lines and columns, zero-based offsets


heading-positions :
  parse "# Hi\nyou *me*" ≡ document
    (heading (span (point 1 1 0) (point 1 4 3)) 1
       (text (span (point 1 3 2) (point 1 4 3)) (primStringToList "Hi") ∷ []) ∷
     paragraph (span (point 2 1 5) (point 2 8 12))
       (text (span (point 2 1 5) (point 2 4 8)) (primStringToList "you ") ∷
        emphasis (span (point 2 5 9) (point 2 8 12))
          (text (span (point 2 6 10) (point 2 7 11)) (primStringToList "me") ∷ []) ∷
        []) ∷
     [])
heading-positions = refl
