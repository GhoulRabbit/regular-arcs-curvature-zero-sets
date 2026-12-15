# Regular arcs in the curvature zero set of a smooth metric

Zirun Nie, Qiuzhen College, Tsinghua University. Version 1.0, 16 December 2026.

[Read the paper](paper.pdf) · [XeLaTeX source](paper.tex) · [Proof checks](verification.md) · [Finite tests](verify.py) · [Jet examples](verify_jets.py)

## Can curvature and its first derivative vanish along a smooth regular curve?

For a smooth metric in three dimensions, let Z be the common zero set of its curvature tensor and first covariant derivative. Consider curves through a fixed point of Z with nonzero tangent there. Which regularities can occur in a continuously parameterized family, and can one choose such a curve by a Borel rule?

Theorem 1.1 prescribes the full system of integer, smooth, Hölder and Gevrey existence predicates on Baire space. Descriptive complexity and inclusion are the only restrictions. The realizing metrics are induced by graphs in Euclidean four-space with one Taylor series, and their zero sets are carried onto one another by ambient bi-Lipschitz maps arbitrarily close to isometries. Theorem 7.2 separates existence of smooth curves from Borel choice.

Theorem 8.1 treats the quadratic curvature term ℓ²A with a cubic term nonzero on the plane ℓ = 0. There is at most one regular image germ and it is smooth. Formal existence is relatively closed, while actual existence is Fσ-complete. For n ≥ 3, Proposition 8.3 proves D(3n−4) ⇒ P(n) ⇒ D(n+1) for the scalar elimination test and the normalized order-n incidence predicate. Both thresholds are sharp. Separating the two groups of scalar equations lowers the required mixed precision to n+⌊2n/3⌋−1. Theorem 8.4 gives the least uniform metric jet orders, n+2 for P(n), m for the diagonal test (m ≥ 5), and m+1 for the mixed and joint tests (m ≥ 4). Proposition 8.6 realizes any finite Hölder endpoint at a fourth power.

These results concern the arcs themselves. Every metric used to establish hardness in the paper already embeds isometrically in four-dimensional Euclidean space.

## 曲率与一阶协变导数能否沿正则光滑曲线同时恒零？

固定三维度量在原点的全部 Taylor 系数后，曲率临界集中过原点的正则光滑弧存在性仍可达到解析完全集的复杂度。即使每个参数都有光滑弧，也可能没有统一的 Borel 选取方法。若二次曲率主项为一个线性型的平方乘非零张量，三次项在该线性型的零平面上非零，则曲线像的芽唯一，有正则 C¹ 弧就有光滑弧。沿曲线在原点无限阶消失与在整个曲线芽上逐点恒零是两个不同条件。

## Citation

Zirun Nie. *Regular arcs in the curvature zero set of a smooth metric*. Version 1.0, 16 December 2026. Preprint.

The acknowledgment describes Astra's role in formulating the problem, proving the results, checking the arguments and drafting the manuscript.
