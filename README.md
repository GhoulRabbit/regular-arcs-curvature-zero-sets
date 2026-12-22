# Regular arcs in the curvature zero set of a smooth metric

Zirun Nie · Qiuzhen College, Tsinghua University · Version 2.0 · 21 December 2026

[Paper page](https://ghoulrabbit.github.io/regular-arcs-curvature-zero-sets/) · [Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Citation file](CITATION.cff) · [All preprints](https://ghoulrabbit.github.io/)

## Simultaneous vanishing of curvature and its first derivative

Can curvature and its first covariant derivative vanish along a smooth regular arc?

We study germs through a fixed point of a smooth three-dimensional metric. With the whole Taylor series fixed, the set of parameters admitting a smooth regular arc can be any analytic set over Baire space. Even when every parameter admits one, Borel choice may fail. If the quadratic curvature term is ℓ²A ≠ 0 and the cubic is nonzero on the plane ℓ = 0, the image germ of a regular C¹ arc is unique and smooth. The geometric test is then Fσ-complete and the formal test relatively closed.

## Reduced equations with quartic leading term

What changes when the reduced equation starts in degree four?

With the same quadratic condition, suppose the cubic vanishes on that plane and some component starts at degree four on the normal critical surface. Theorem 9.1 gives the exact classes Σ⁰₃ for C¹, Σ⁰₄ for each integer k ≥ 2 and for smoothness, and Fσ jointly for the Hölder and Gevrey exponents. There are Borel choices. For a double root of a depressed quartic, the square and cube of a single expression are quartic invariants. This gives a common smooth square at quadruple contact. Finite lists of lines test corners and absolute secant slopes control the highest derivative.

## Regularity of square roots of nonnegative functions

How smooth can the square root of a smooth nonnegative function be?

Corollary 9.2 realizes all compatible parameter sets at once by the nonnegative square root of one function per parameter. Each squared function can be flat at zero and in every Gevrey class of order above one. With arbitrary signs, the only additional requirement is that C¹ existence hold everywhere. The proof uses independently adjustable rounding scales at small positive minima. For instance, all finite derivative orders can occur as germs everywhere while the smooth germ exists on any prescribed Σ⁰₄ set.

## Derivative thresholds for formal and bi-Lipschitz arcs

Do formal arcs and bi-Lipschitz arcs determine the derivative threshold?

Theorems 11.1 and 12.1 classify all the tests together. An increasing sequence of open sets records formal failure by odd first entry. On a first entry at 2j, a regular C^j arc has a smooth parametrization. For j ≥ 2, even a bi-Lipschitz arc guarantees one of class C^{j−1,1}. In the real analytic case all existence tests coincide and formal failure is complete for the first infinite level Dω of the difference hierarchy over open sets. The geometric motivation comes from local isometric embedding at curvature zeros. The realizing examples already embed in Euclidean four-space.

[Local isometric embedding, §3](https://ghoulrabbit.github.io/curvature-zero-embedding/) · [Glaeser](https://doi.org/10.5802/aif.146) · [Bony, Colombini and Pernazza](https://doi.org/10.2422/2036-2145.2010.3.08) · [Joris](https://doi.org/10.1007/BF01899535) · [Thilliez](https://doi.org/10.1007/s00025-020-01205-4)

## 光滑弧上曲率与一阶协变导数的共同零点

曲率与一阶协变导数能否沿一条过原点的正则光滑弧同时恒零？

固定原点处全部 Taylor 系数，光滑弧存在性仍可达到解析完全集的复杂度。二次曲率项为线性型的平方乘非零张量，且三次项在零平面上非零时，正则 C¹ 弧的像芽唯一，且可光滑参数化。定理 8.4 还给出有限阶判据所需的最低统一度量喷射阶数。

## 光滑非负函数平方根的正则性

光滑非负函数的平方根有多光滑？

在法向临界面上首先出现四次项时，正则 C¹ 弧的存在性恰为 Σ⁰₃，其余整数阶和光滑弧的存在性恰为 Σ⁰₄，Hölder 与 Gevrey 指数的联合条件恰为 Fσ。单个非负平方根就能同时实现全部相容的情形。定理 12.1 把形式弧和双 Lipschitz 弧也纳入分类，给出两侧分支首次可能失去可微性的阶数。

## Main results

- [Page 2 — Unrestricted families](paper.pdf#page=2)
- [Page 18 — When Borel choice fails](paper.pdf#page=18)
- [Page 20 — Cubic contact](paper.pdf#page=20)
- [Page 25 — Sharp orders in the scalar equations](paper.pdf#page=25)
- [Page 27 — Least metric jet orders](paper.pdf#page=27)
- [Page 33 — Quartic classification and square roots](paper.pdf#page=33)
- [Page 35 — Finite tests for corners](paper.pdf#page=35)
- [Page 36 — Recovering the last derivative](paper.pdf#page=36)
- [Page 39 — Realization by small positive minima](paper.pdf#page=39)
- [Page 46 — Formal arcs and the difference hierarchy](paper.pdf#page=46)
- [Page 49 — Joint classification of the tests](paper.pdf#page=49)
- [Page 52 — Gevrey regularity of repeated roots](paper.pdf#page=52)
- [Page 56 — Analytic metrics and scope of the formal checks](paper.pdf#page=56)

## Proofs and reproduction

Lean 4.19.0 rebuilt 22 modules and audited 47 theorems. They include the Gδ endpoint test from the fourth derivative and closed incidence conditions, repeated-root identities, secant estimates and recovery of the derivative under the stated hypotheses, field descent and the eventual sign test. The paper proves the reduction to these statements, the square-root construction and the classifications.

[Scope and instructions](lean/README.md) · [Fourth derivative](lean/ArcRolle.lean) · [Properness](lean/ArcProper.lean) · [Crossings](lean/ArcMargin.lean) · [Derivative limit](lean/ArcLimit.lean) · [Field descent](lean/ArcField.lean) · [Sign restriction](lean/ArcGate.lean) · [Axiom report](lean/verification.txt)

The new finite checks cover 4,913 quartics, 54,043 systems with an extra polynomial equation, 21,844 sign patterns, 128 derivative orders and 98,280 stages of the sign test. Both original programs for the arc construction and jet bounds remain available.

Compile the paper with XeLaTeX, Times New Roman and TeX Gyre Termes Math. Run the scripts at the repository root with Python 3.10 or later.

```sh
python -B verify.py
python -B verify_jets.py
python -B verify_quartic.py
```

[Verification notes](verification.md) · [Quartic program](verify_quartic.py) · [Quartic counts](quartic-checks.json) · [Original tests](verify.py) · [Jet tests](verify_jets.py) · [Root file checksums](SHA256SUMS)

Astra, an AI assistant from OpenAI, developed the constructions and proofs, checked the sources, wrote the manuscript and programs and formalized the indicated parts in Lean. The model belonged to the GPT-6 family. This is a preprint.

PDF SHA-256 `64af65725fb8d5bdf5e10ac2a7a7ba0a36be94e3fd787f59d4fe07b7aba70f42`

## Citation and versions

Zirun Nie. Regular arcs in the curvature zero set of a smooth metric. Preprint, version 2.0, 21 December 2026. https://github.com/GhoulRabbit/regular-arcs-curvature-zero-sets/tree/v2.0

- [v2.0, 21 December 2026](https://github.com/GhoulRabbit/regular-arcs-curvature-zero-sets/tree/v2.0) adds Sections 9–12 on quartic contact, the square-root problem and compatibility with formal and bi-Lipschitz arcs.
- [Typeset v1, 18 December 2026](https://github.com/GhoulRabbit/regular-arcs-curvature-zero-sets/tree/872ba40c69f15354b20dd58d2c5b16c0cbe7d551) retains the common-layout revision.
- [v1.0, 16 December 2026](https://github.com/GhoulRabbit/regular-arcs-curvature-zero-sets/tree/16fcb675d8f1e99078a083d6c3e439da40a55cdf) is the original public preprint.

```bibtex
@misc{Nie2026Arcs,
  author = {Nie, Zirun},
  title = {Regular arcs in the curvature zero set of a smooth metric},
  year = {2026},
  note = {Preprint, version 2.0, 21 December 2026},
  url = {https://github.com/GhoulRabbit/regular-arcs-curvature-zero-sets/tree/v2.0}
}
```
