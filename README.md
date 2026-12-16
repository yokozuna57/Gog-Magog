# The doubly refined generalized Gog–Magog identity

[日本語](README.ja.md) · [English digest](docs/digest-en.md) · [Detailed proof](docs/proof-en.pdf)

This repository records our residue / reflection proof of Krattenthaler's generalized Gog–Magog conjecture, including the two boundary statistics, together with its Lean 4 formalization.

The proof here is our own project development. Tri Lai's [A proof of Krattenthaler's Gog-Magog conjecture](https://arxiv.org/abs/2612.20879) uses transfer matrices; it is cited as a related proof, not as the source of this formalization. This repository does not assert publication priority. The general-width argument is an enumerative identity, not a direct weight-preserving bijection.

## Theorem

Let $m\ge 0$ and $1\le k\le n$. A Gog trapezoid has positive integer entries $a_{ij}$, with $1\le i\le n$ and $1\le j\le\min(k,n+1-i)$, satisfying

```math
a_{ij}\lt a_{i,j+1},\qquad a_{ij}\le a_{i+1,j}\le a_{i,j+1},\qquad a_{ik}\le m+i+k-1 .
```

Here the two interlacing comparisons are imposed separately whenever their respective cells exist. A Magog trapezoid has positive integer entries $b_{ij}$, with $1\le i\le k$ and $1\le j\le n+1-i$, satisfying

```math
b_{ij}\le b_{i,j+1},\qquad b_{i+1,j}\le b_{ij},\qquad b_{1j}\le m+j .
```

Put $h=n-k$. Define four statistics

```math
\begin{aligned}
s_G(a)&=\lvert\{i:a_{i1}=1\}\rvert, & t_G(a)&=\lvert\{1\le i\le h+1:a_{ik}=m+i+k-1\}\rvert,\\
s_M(b)&=\lvert\{j:b_{1j}=m+j\}\rvert, & t_M(b)&=\lvert\{1\le j\le h+1:b_{kj}=1\}\rvert.
\end{aligned}
```

The theorem is the polynomial identity

```math
\boxed{\sum_a P^{s_G(a)}Q^{t_G(a)}=\sum_b P^{s_M(b)}Q^{t_M(b)}.}
```

Equivalently, every joint fiber of the two statistics has the same cardinality on the two sides.

## Read the proof

| Document | English | 日本語 |
|---|---|---|
| Digest | [Markdown](docs/digest-en.md) · [PDF](docs/digest-en.pdf) · [TeX](docs/digest-en.tex) | [Markdown](docs/digest-ja.md) · [PDF (4 pages)](docs/gog-magog-digest-ja.pdf) |
| Detailed natural-language proof | [PDF](docs/proof-en.pdf) · [TeX](docs/proof-en.tex) | [PDF (104 pages)](docs/gog-magog-proof-ja.pdf) |
| Lean verification | [English record](docs/verification-en.md) | [Original record](docs/verification-ja.txt) |
| Theorem correspondence | [Index](docs/theorem-index.md) | [対応表](docs/theorem-index.md) |
| Original Japanese document sources | [Archive](docs/gog-magog-formula-source.zip) | [原稿一式](docs/gog-magog-formula-source.zip) |

The Japanese PDF and digest retain the original mathematical presentation. The English edition retains the equation/theorem identifiers and derivations, with restated theorem statements and translated explanatory text. The translations are reading versions, not additional Lean-checked artifacts.

**Proof structure.** For width one, a binary-forest involution exchanges the two statistics. For larger width, E1/E2 give marked residue formulas; K1 proves equality of the reflection-alternated kernels; R1/R2 permit changes of the iterated residue centers for short-boundary moment order $b\le n-k$. W2 then gives equality of those moments by averaging over reflections. W3 recovers the highest missing coefficient by lowering the wall. See the digest for the formulas and the detailed proof for local calculations.

## Lean 4

The original compact formalization is preserved byte for byte: 286 proof modules, the entry point, audit file, and three configuration files. Japanese and English descriptions refer to this same source tree, rather than maintaining two translated copies of the proof code.

- Lean: **4.19.0**
- mathlib: **v4.19.0**, commit pinned by the included `lake-manifest.json`
- Public entry: [GogMagog.lean](GogMagog.lean)
- Final declarations: [GogMagog/Krattenthaler.lean](GogMagog/Krattenthaler.lean)
- Audit: [Audit.lean](Audit.lean)

The normalized coordinates in Lean use `w = k - 1` and `h = n - k`. The following modules are useful when navigating the proof:

| Module | Role |
|---|---|
| [Coordinates.lean](GogMagog/Coordinates.lean), [PhysicalCard.lean](GogMagog/PhysicalCard.lean) | Physical trapezoids, normalized coordinates and joint fibers |
| [WidthOne.lean](GogMagog/WidthOne.lean) | Width-one involution |
| [CenterComparison.lean](GogMagog/CenterComparison.lean) | Combining residue representations, center changes and reflection kernels |
| [Krattenthaler.lean](GogMagog/Krattenthaler.lean) | Final polynomial and fiber-cardinality theorems |

With [elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 scripts/check_source_hash.py
```

The existing manifest pins dependencies; do not run `lake update` unless intentionally changing them. The hash check is independent of Lean and checks that the verified sources are intact.

The following client code uses the two public theorems:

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

The archived verification record reports two successful clean builds/checks and the following audit:

```text
'GogMagog.krattenthaler' depends on axioms: [propext, Classical.choice, Quot.sound]
'GogMagog.gog_magog_card' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked 286 source modules. All 1793 explicitly declared theorems and lemmas occur in the project dependency closure of the two public results.
```

The exact source/configuration digest matches that record. The release packaging environment did not have Lean installed, so the archived build result is not a new build run.

## Related literature

- Christian Krattenthaler, *Plane partitions in the work of Richard Stanley and his school*, in *The Mathematical Legacy of Richard P. Stanley* (2016), [arXiv:1503.05934](https://arxiv.org/abs/1503.05934).
- Ilse Fischer, *Constant term formulas for refined enumerations of Gog and Magog trapezoids*, [arXiv:1804.07054](https://arxiv.org/abs/1804.07054), constant-term formulas in the Gog–Magog setting.
- Tri Lai, *A proof of Krattenthaler's Gog-Magog conjecture*, [arXiv:2612.20879](https://arxiv.org/abs/2612.20879) (2026).

