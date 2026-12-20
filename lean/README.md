# Regular arcs at quartic contact · version 2.0

These 22 files give Lean proofs of specific steps in [Sections 9–12](../paper.pdf#page=32). The [report](verification.txt) records the compiler build, the hash of each source and axiom dependencies of 47 theorems. Rebuild with Lean 4.19.0 and the mathlib revision in [lakefile.toml](lakefile.toml). From this directory with the Lean toolchain and Python 3 installed, run

```sh
lake update
lake exe cache get
lake env python verify.py --report repeat.txt
```

An existing build of the pinned dependencies can also be used by supplying its LEAN_PATH and the matching compiler via --lean. The checker puts local object files in a fresh temporary directory, treats warnings as errors and accepts only propext, Classical.choice and Quot.sound. The platform in the first line of the report may differ.

## From the fourth derivative to the endpoint test

The main entry point is [Arc.margin_gdelta](ArcMargin.lean). Its input is a metric space of data, a compact locally connected domain, a compact vertical interval, a closed incidence relation and any further closed constraint on the graph. Each vertical function has continuous derivatives through order three and fourth derivative nonzero throughout the interval. Each allowed height solves the equation and the first derivative equation. The parameter space of tests is compact and metrizable. The conclusion is Gδ existence of a continuous selection satisfying the sign inequality for every valid test.
- [ArcRolle](ArcRolle.lean) obtains a zero of the fourth derivative from three double roots. [ArcThin](ArcThin.lean) and [ArcEq](ArcEq.lean) show that even the exclusion of three distinct equally spaced values in a fibre suffices for equicontinuity over compact data. The proof uses a closed projection of triples and connected neighborhoods.
- [ArcProper](ArcProper.lean) applies Arzelà–Ascoli to the actual graph family. [ArcFibre](ArcFibre.lean), [ArcOpen](ArcOpen.lean) and [ArcGdelta](ArcGdelta.lean) turn the universal requirement into finite lists of simultaneous tests and prove its descriptive upper bound.
- [ArcGraph](ArcGraph.lean), [ArcTest](ArcTest.lean) and [ArcMargin](ArcMargin.lean) combine those ingredients with the endpoint product inequality and a positive margin. The parameter δ in the last statement is the reciprocal of the constant in (23). The closed contact conditions and continuous functions representing the line test are given on page 56.
- [ArcRoot](ArcRoot.lean) proves the two quartic power identities and the common square. [ArcCorner](ArcCorner.lean) proves the algebraic factorization for distinct double slopes and separation by every intermediate slope.

The fourth derivative, closed incidence, compact test space, closed contact constraints and continuity assumptions are hypotheses. Smooth preparation and the equivalence between passing all tests and interior C¹ regularity are proved in Section 9.

## Higher derivatives and the construction

[ArcSlope](ArcSlope.lean) and [ArcControl](ArcControl.lean) compare absolute slopes of signed functions and derivative magnitudes of their approximants. [ArcLift](ArcLift.lean) transfers a modulus of continuity from the magnitudes to the signed functions. [ArcMean](ArcMean.lean) and [ArcLimit](ArcLimit.lean) recover a derivative under the supplied convergence and secant hypotheses on an interval. The common center, extraction of subsequences and existence of a smooth selection are established in the paper.

[ArcRows](ArcRows.lean) and [ArcTail](ArcTail.lean) verify the quantifiers that separate successful rows from failures and control the two levels of eventual vanishing. [ArcField](ArcField.lean) proves the descent calculation over a subfield in characteristic zero, including the vanishing of the linear remainder. [ArcFirst](ArcFirst.lean) proves that parity of first entry is preserved on combining open charts. [ArcGate](ArcGate.lean) proves eventual restriction to the correct index in the sign condition of Section 12.4.

Formal series preparation, the differential geometry, the pulse estimates, the specialization to power series, and the complete classification theorems rely on the proofs in the manuscript. See the [verification notes](../verification.md) for the separate finite computations.
