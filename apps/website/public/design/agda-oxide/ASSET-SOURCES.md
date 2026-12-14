# 素材の出典と権利表示

作成日: 2026-12-12（日本時間）
対象: agda-oxide デザイン試作 0.5
デザイン試作の source commit: `96527ff7a3023b2b715b721cc774c638edeff37f`

## 人物の原版画

- 同梱ファイル: `assets/euclid-1663.jpg`
- 作品名: Astronomy: Ptolemy and Euclid with an armillary sphere between them. Engraving.
- 制作年: 1663
- 所蔵・資料番号: Wellcome Collection, 46318i
- 出典: https://wellcomecollection.org/works/a2y8dwm6
- 原図ダウンロード: https://iiif.wellcomecollection.org/image/V0024827/full/full/0/default.jpg
- 掲載元の権利表示: **Public Domain Mark**
- 権利表示の参照先: https://creativecommons.org/publicdomain/mark/1.0/
- 2026-12-12 に一次ページの表示を確認。
- 同梱画像: 3095 × 2548 px / RGB / 3,060,491 bytes
- SHA-256: `4c8631f74f55e9c718eb219b07fc342847e36d65e724a151e5653c4896898ab6`

Wellcome は、この作品について著作権法上の制限なく任意の目的で利用できると表示している。Public Domain Mark は、既知の著作権上の制限がないと識別された作品を示す表示。CC0 や CC BY と言い換えない。

原図には左に Ptolemy、中央に天球儀、右に Euclid が描かれている。現在のデザインは右の Euclid を使用している。一次ページに版画作者の記載はないため、推定の作者名は付けていない。

### 人物ファイルの加工

- `assets/euclid-figure.svg`: Playground と同じ人物の切り抜き・色変換。viewBox は `2060 340 960 2080`。
- `assets/euclid-brand.svg`: ブランド見本と同じ短めの表示枠。viewBox は `2060 340 960 1920`。
- 両 SVG は元の JPG を内部に埋め込み、現行の clipPath と SVG filter を適用する。外部画像へのリクエストを必要とせず、`<img>` の src として使える。
- SVG は版画をベクタートレースしたファイルではない。原図のラスター画素を保持した表示用の包みである。
- 元の紙面を透過させ、版線を #DCDBD3 相当で表示する。明るい背景上では見えづらいため、赤の背景上で確認する。
- `snippets/euclid-inline.svg` は HTML に直接埋め込む場合の定義。画像パスは `/design/agda-oxide/assets/euclid-1663.jpg`。

クレジットの例:

> Euclid, detail from a 1663 engraving. Wellcome Collection, 46318i. Public Domain Mark 1.0. Cropped and recolored using SVG for agda-oxide.
> https://wellcomecollection.org/works/a2y8dwm6

## 石のテクスチャ

| ファイル | 用途 | 出自 |
| --- | --- | --- |
| `assets/red-stone.png` | 外側の赤い背景 | この会話のデザイン制作で生成した画像。1254 × 1254 px / RGB。 |
| `assets/stone-slab.png` | 淡い編集面と欠けた外周 | この会話のデザイン制作で生成した画像。1448 × 1086 px / RGBA。 |

この2つは歴史資料のスキャンでも原版画の一部でもない。Wellcome の Public Domain Mark をこれらのファイルへ適用しない。元のデザイン記録では、生成背景に別個の CC0 / MIT などのライセンス名を付与していない。生成した別案の人物画像はこの引継ぎには含めていない。

## フォント

4書体とも、使用中の WOFF2 と対応する SIL Open Font License 1.1 の全文・著作権表示を `assets/fonts/` に同梱した。リポジトリへ移すときも、各フォントに対応する OFL ファイルを一緒に保持する。

| 書体 | 使用ファイル | ライセンスファイル | 一次資料 |
| --- | --- | --- | --- |
| Archivo | `Archivo-variable.woff2` | `Archivo-OFL.txt` | https://github.com/google/fonts/tree/main/ofl/archivo |
| EB Garamond | `eb-garamond-roman-variable.woff2` | `EBGaramond-OFL.txt` | https://github.com/google/fonts/tree/main/ofl/ebgaramond |
| IBM Plex Mono | `IBMPlexMono-Regular.woff2` | `IBMPlexMono-OFL.txt` | https://github.com/google/fonts/tree/main/ofl/ibmplexmono |
| JuliaMono | `JuliaMono-Regular.woff2` | `JuliaMono-OFL.txt` | https://juliamono.netlify.app/ |

同梱フォントは実データの名前・可変軸・ウェイトを読み取り確認済み。詳しくは `FONT-MANIFEST.json`。Italic のフォントは使用していない。和文フォントは同梱せず、CSS にある OS フォールバックを使用する。

## CSS と参考資料

CSS・トークン・デザイン仕様は上記のデザイン試作から、同じバイト列で取り出している。`reference/*.html.txt` は HTML の構造を参照するための原文であり、完成アプリとしてそのまま開くファイルではない。試作の編集・診断・hover には用意した例題応答が含まれ、実コンパイラが接続された製品の実装を保証するものではない。

ZIP 全体へ版画の Public Domain Mark を一括適用していない。人物原図、生成背景、フォントの出自と権利表示は上記の通り個別に記録している。
