# 一般化 Gog–Magog 台形の二重精密等数性

[English](README_by_ChatGPT.md) · [ダイジェスト](docs/digest-ja.md) · [詳細証明](docs/gog-magog-proof-ja.pdf)

Krattenthaler の一般化 Gog–Magog 予想（二つの境界統計を含む）について、我々が得た定数項・反復留数と反射による証明、およびその Lean 4 形式証明を収録する。

本リポジトリの証明はこのプロジェクトで開発したものである。Tri Lai の [A proof of Krattenthaler's Gog-Magog conjecture](https://arxiv.org/abs/2612.20879) は移行行列を用いる別の証明であり、関連文献として挙げる。本資料では先取権についての主張を行わない。一般幅で得られたのは等数性の証明であり、直接的な重み保存全単射ではない。

## 主定理

$m\ge0$、$1\le k\le n$ とする。Gog 台形は正整数 $a_{ij}$ を $1\le i\le n$、$1\le j\le\min(k,n+1-i)$ の範囲に持ち、

```math
a_{ij}\lt a_{i,j+1},\qquad a_{ij}\le a_{i+1,j}\le a_{i,j+1},\qquad a_{ik}\le m+i+k-1
```

を満たすものとする。中間の二つの比較は、それぞれのセルが存在する場合に個別に課す。Magog 台形は正整数 $b_{ij}$ を $1\le i\le k$、$1\le j\le n+1-i$ の範囲に持ち、

```math
b_{ij}\le b_{i,j+1},\qquad b_{i+1,j}\le b_{ij},\qquad b_{1j}\le m+j
```

を満たすものとする。$h=n-k$ とおき、統計を

```math
\begin{aligned}
s_G(a)&=\lvert\{i:a_{i1}=1\}\rvert, & t_G(a)&=\lvert\{1\le i\le h+1:a_{ik}=m+i+k-1\}\rvert,\\
s_M(b)&=\lvert\{j:b_{1j}=m+j\}\rvert, & t_M(b)&=\lvert\{1\le j\le h+1:b_{kj}=1\}\rvert
\end{aligned}
```

と定義する。このとき

```math
\boxed{\sum_a P^{s_G(a)}Q^{t_G(a)}=\sum_b P^{s_M(b)}Q^{t_M(b)}.}
```

すなわち、二つの統計の値を同時に指定した部分集合の要素数が一致する。

## 資料の読み方

| 資料 | 日本語 | English |
|---|---|---|
| ダイジェスト | [Markdown](docs/digest-ja.md) · [PDF（4頁）](docs/gog-magog-digest-ja.pdf) | [Markdown](docs/digest-en.md) · [PDF](docs/digest-en.pdf) · [TeX](docs/digest-en.tex) |
| 自然言語による詳細証明 | [PDF（104頁）](docs/gog-magog-proof-ja.pdf) | [PDF](docs/proof-en.pdf) · [TeX](docs/proof-en.tex) |
| Lean 検証記録 | [原記録](docs/verification-ja.txt) | [英訳](docs/verification-en.md) |
| 定理の対応 | [対応表](docs/theorem-index.md) | [Index](docs/theorem-index.md) |
| 日本語原稿ソース | [原稿一式](docs/gog-magog-formula-source.zip) | [Archive](docs/gog-magog-formula-source.zip) |

日本語 PDF は既存の数式中心の原稿をそのまま収録した。英語版では定理・式の識別子と計算を保持し、定理の主張を改めて記述し説明文を翻訳した。英語版の自然言語訳自体に対する独立の形式検証を意味するものではない。

**証明構造。** 幅1は二分木の森の対合で統計を交換する。幅2以上では E1/E2 の印付き留数表示を用い、K1 で反射交代和の核の一致を示す。R1/R2 で短い境界の印の次数 $b\le n-k$ における中心変更を正当化し、W2 で反射平均によって低次モーメントの一致を得る。最後に W3 で壁を一段下げ、残る最高次の係数を復元する。

## Lean 検証

既存の compact 版の証明モジュール286個、公開入口、監査ファイル、設定3ファイルをバイト単位で変更せずに収録している。証明コードを言語別に複製せず、日英の説明が同じ Lean ソースを参照する。

- Lean: **4.19.0**
- mathlib: **v4.19.0**（リビジョンは `lake-manifest.json` に固定）
- 公開入口: [GogMagog.lean](GogMagog.lean)
- 最終定理: [GogMagog/Krattenthaler.lean](GogMagog/Krattenthaler.lean)
- 監査: [Audit.lean](Audit.lean)

Lean の正規化座標では `w = k - 1`、`h = n - k` を用いる。コードを読む際の主な入口は次の通り。

| モジュール | 内容 |
|---|---|
| [Coordinates.lean](GogMagog/Coordinates.lean), [PhysicalCard.lean](GogMagog/PhysicalCard.lean) | 台形の条件・正規化座標・統計を固定した集合 |
| [WidthOne.lean](GogMagog/WidthOne.lean) | 幅1の対合 |
| [CenterComparison.lean](GogMagog/CenterComparison.lean) | 留数表示・中心変更・反射核の一致の統合 |
| [Krattenthaler.lean](GogMagog/Krattenthaler.lean) | 二変数多項式の恒等式と部分集合の濃度の等式 |

[elan](https://github.com/leanprover/elan) を導入し、リポジトリのルートで次を実行する。

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 scripts/check_source_hash.py
```

マニフェストで依存関係を固定しているため、意図的に更新する場合を除いて `lake update` は不要。最後のコマンドは Lean に依存せず、既存の検証済みソースと一致することを確認する。

公開定理の使用例：

```lean
import GogMagog

example (m n k s t : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    Nat.card (GogMagog.PhysicalCard.Fibre .gog m (k-1) (n-k) s t) =
    Nat.card (GogMagog.PhysicalCard.Fibre .magog m (k-1) (n-k) s t) :=
  GogMagog.gog_magog_card m n k s t hk hn

example (m n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    GogMagog.series .gog m (k-1) (n-k) =
    GogMagog.series .magog m (k-1) (n-k) :=
  GogMagog.krattenthaler m n k hk hn
```

既存の検証記録では、二つの独立した空のビルド先からのビルド・検査の成功および以下の監査結果が報告されている。

```text
'GogMagog.krattenthaler' depends on axioms: [propext, Classical.choice, Quot.sound]
'GogMagog.gog_magog_card' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked 286 source modules. All 1793 explicitly declared theorems and lemmas occur in the project dependency closure of the two public results.
```

今回、ソースと設定のハッシュが検証記録と一致することを再確認した。パッケージ作成環境には Lean がないため、ビルド結果は今回の再実行ではなく過去の検証記録である。

## 関連文献

- Christian Krattenthaler, *Plane partitions in the work of Richard Stanley and his school*, in *The Mathematical Legacy of Richard P. Stanley* (2016), [arXiv:1503.05934](https://arxiv.org/abs/1503.05934).
- Ilse Fischer, *Constant term formulas for refined enumerations of Gog and Magog trapezoids*, [arXiv:1804.07054](https://arxiv.org/abs/1804.07054)（Gog–Magog の定数項表示）。
- Tri Lai, *A proof of Krattenthaler's Gog-Magog conjecture*, [arXiv:2612.20879](https://arxiv.org/abs/2612.20879) (2026).
