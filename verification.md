# Verification of the regular arc criteria

The proofs for all orders are in [the manuscript](paper.pdf). These notes identify the claims checked, the sources of the general theorems and the scope of two finite computations. The computations do not constitute a formal proof of the paper.

## Reproduction

Use a standard Python 3 installation with assertions enabled. Both scripts use only the standard library. Run them from a clean copy of this directory.

```sh
python verify.py
python verify_jets.py
```

The first script also checks the files against SHA256SUMS. To build the manuscript, run XeLaTeX on paper.tex twice with Times New Roman and TeX Gyre Termes Math available. We tested a clean build with shell escape disabled. The extracted text matched the prepared PDF. PDF timestamps and font subset names can vary between builds.

## Logical dependencies

1. Theorem 1.1 and Corollary 7.1 concern existence of a two-sided arc with nonzero tangent through the origin. For integer differentiability the upper bound is analytic in the sense of descriptive set theory. At a fixed derivative bound, Hölder and Gevrey witnesses range over compact sets in the ambient function spaces. The lower bounds use a single construction for all regularities. In particular the sections at Hölder exponent one separate successive integer predicates. Dropping these separators would allow impossible input systems.
2. The realization first prescribes a closed planar set. The graph Hessian minors force its curvature zero set to be the prescribed set in the plane t = 0. The first curvature derivative also vanishes there. All metrics in this construction have one Taylor series. The ambient maps between the resulting sets can have both Lipschitz constants bounded by 1 + η for any positive η. These graph metrics already embed in Euclidean four-space.
3. In the smooth group of labels the tested rank can decrease. For each fixed rank the required finite blocks eventually appear or remain incomplete. Each completed closed certificate can fail permanently at most once. This gives the precise alternative of eventual finite rank or divergence to infinity. Theorem 7.2 recovers the label from one half of a parametrized arc, even with reversed orientation. The negative selection result has full parameter domain.
4. Proposition 2.1 uses strong Artin approximation over the complete local ring ℝ[[u]] for each fixed metric. Approximation modulo u² preserves the nonzero linear term. A formal solution supplies infinite-order contact at the origin via Borel's theorem. Exact vanishing along an interval requires more.
5. The cubic stratum in Theorem 8.1 imposes zero curvature and first derivative at the origin, a quadratic part ℓ²A ≠ 0, and a cubic part nonzero on ker ℓ. Multiplying the covariant curvature by det g and adjoining ordinary partial derivatives preserves each vanishing order, by a smooth invertible block triangular transformation. Normal elimination and a transverse coordinate reduce the critical point equations to a square and a cube. The formal test uses coefficient identities. For a smooth arc the identities hold throughout an interval and the square must be nonnegative there. Joris's theorem supplies smoothness, including at zeros of the square.
6. In this stratum the finite incidence predicate defined in §8.4 agrees with the normalized approximate solution test P(n) for n ≥ 3. Integration gives the extra order of curvature needed for incidence. The normal equation and the cubic exclude a tangent with zero x component. The comparison uses the definition reproduced in the paper and requires no embedding theorem.
7. Proposition 8.5 handles real tangent factors of multiplicity at most three by one blowup. In Proposition 8.6 the pure fourth power permits every prescribed finite Hölder endpoint. Rescaling at the local dips gives the nonpolynomial limit √(1+v²), including for the Lipschitz endpoint.

## Precision and finite checks

For n ≥ 3 put L = ⌊2n/3⌋ − 1. The sufficient diagonal and mixed precisions in Proposition 8.3 are 3n − 4 and n + L. The respective necessary precisions are n + 2 and n + 1. These are powers of the curve parameter in the specified scalar equations. The least uniform metric jet orders in Theorem 8.4 are a separate measurement. The comparison fixes the adapted coordinates and the admissible linear combination of curvature numerators.

- [verify.py](verify.py) checks 9,225 intervals in the finite label partitions, 8,192 delayed-certificate cases, 6,561 rational graph calculations and 209,475 valuation cases for 3 ≤ n ≤ 100. It includes the case where every odd coefficient is too small in magnitude to require mixed division.
- [verify_jets.py](verify_jets.py) computes sparse rational polynomials for the graph example, the example forcing opposite roots and the two diagonal metrics. The graph and opposite-root examples use 3 ≤ n ≤ 258. The diagonal pair uses 4 ≤ m ≤ 259. There are 1,024 instances, each with 81 ordered curvature components and three first derivatives per component, for 331,776 polynomial checks on t = 0. For the graph the Gauss formula gives the numerator exactly. For the other metrics the first jet on that plane is Euclidean, so the linear curvature formula and its first derivative give the exact restrictions.

The graph example makes all mixed equations exact. Its leading term in the proposed square is negative. The opposite-root example makes every diagonal equation exact while two entries require inconsistent signs. The diagonal pair detects the metric jet bounds and both necessary precisions. Independent mathematical review covered the proof by cases, the limiting regularity estimates, and the small indices n = 3 and m = 4, 5.

## Prior work checked

- [Debs and Saint Raymond](https://doi.org/10.4064/fm241114-10-4) study arc-connectedness of compact sets. Every planar set in the main realization is arc-connected. The new predicates concern regularity of arcs through a fixed point. [Kechris](https://doi.org/10.1007/978-1-4612-4190-4) gives the descriptive set theoretic background, including uniformization in §18.
- [Rainer, §11](https://doi.org/10.1016/j.exmath.2021.12.001) discusses the relevant intersection of ultradifferentiable classes. [Rainer and Schindl, Theorem 1](https://doi.org/10.1007/s13398-014-0216-0) supplies stability for the Roumieu weights used in reparametrizing a regular Gevrey arc. [Rond, Theorem 3.16](https://doi.org/10.5427/jsing.2018.17g) supplies the complete local approximation theorem.
- [Joris](https://doi.org/10.1007/BF01899535) proves the smooth powers criterion. [Glaeser, §3](https://doi.org/10.5802/aif.146) gives a classical obstruction to smoothness of a square root at a flat zero. [Bony, Broglia, Colombini and Pernazza, Theorem 2.1](https://doi.org/10.1016/j.jfa.2005.06.011) construct examples defeating any given modulus of continuity for the derivative of every admissible square root. Proposition 8.6 prescribes the attained derivative and Hölder endpoint inside a common Taylor class of graph metrics.
- [Smooth isometric embedding in six dimensions at curvature zeros of three-manifolds, version 2.0, §3](https://ghoulrabbit.github.io/curvature-zero-embedding/) motivates the cubic restriction. The present results classify arcs. They do not decide local isometric embeddability for arbitrary metrics.

Searches on 15–16 December 2026 Beijing time included journal and author pages, preprints and public GitHub repository metadata and README files. Terms included regular and smooth arcs, analytic completeness, arc-connected planar compacta, Gevrey classes, Borel uniformization, curvature zeros, Joris's theorem, cubic critical points and finite Artin approximation. No matching simultaneous realization or sharp split-precision theorem was located in those searches. This observation is limited to the material examined.
