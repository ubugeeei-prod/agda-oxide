## 先頭に入る値まで確かめる

`fill` の型で分かるのは件数です。先頭に元の `value`
が入ることも確かめるため、今度は等式を型に書きます。

`x ≡ y` は「`x` と
`y` が等しい」という主張を表す型です。両辺が計算して同じ式になるとき、`refl`
を証拠として渡せます。

<div class="exercise">

### 手を動かす

今の等式は、先頭に `suc value` が入ると主張しています。
`refl` の行はそのままにして、等式の右辺を修正してください。

</div>

<details>
<summary>ヒント</summary>

`fill (suc n) value` を 1 回展開すると、`cons`
が作る列の先頭は `value` です。`n`
の具体的な値が分からなくても、 `first` はそこまで計算できます。

</details>

<details>
<summary>もう一問：2 番目の値を取る</summary>

`first` と同じ要領で `second` を定義してください。 2
番目の値が必要なら、呼び出す側は何件以上を用意することになりますか？

<details>
<summary>解答例</summary>

```agda
second : {n : Nat} → Readings (suc (suc n)) → Nat
second (cons _ (cons value _)) = value

second-example : second (cons 12 (cons 27 nil)) ≡ 27
second-example = refl
```

パターンの `_` は、取り出した値に名前を付けなくてよい場所です。

</details>
</details>

<details>
<summary>参考資料</summary>

- [A Taste of Agda](https://agda.readthedocs.io/en/v2.8.0/getting-started/a-taste-of-agda.html)
  は添字付きの列で範囲外のアクセスを防ぎます。
- [Programming Language Foundations in Agda](https://plfa.inf.ed.ac.uk/Naturals/)
  の Naturals 章は自然数から足し算や掛け算を組み立てます。
- [Programming and Proving in Agda](https://github.com/jespercockx/agda-lecture-notes)
  には帰納法で等式を証明する例があります。

</details>
