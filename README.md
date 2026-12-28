# Bend Minimization for Orthogonally Convex Drawings of Biconnected Planar Graphs

Lean 4 formalization accompanying the paper by **Giacomo Ortali**. The project studies how to minimize the number of bends in an orthogonal drawing of a biconnected planar graph of maximum degree four while keeping the faces orthogonally convex.

**[Find a result by its LaTeX label](LABELS.md)** · **[Read the main theorem](ConvexOrthogonal/External/DirectEmbedding.lean)** · **[Inspect the audit](Audit.log)**

## Main results

Each algorithm returns a minimum-bend representation or detects infeasibility. The bounds below use the cost models and external results described under [Scope](#scope).

| Paper | Setting | Time bound | Lean source |
|---|---|---|---|
| Theorem 1.1 | Fixed embedding | $n^{1+o(1)}$ deterministic or $\widetilde{O}(n)$ randomized expected | [SolverFinal.lean](ConvexOrthogonal/PlaneGraphs/SolverFinal.lean) |
| Theorem 1.2 | Series-parallel graphs, variable embedding | $O(n)$ | [FanMachine.lean](ConvexOrthogonal/External/FanMachine.lean) |
| Theorem 1.3 | Simple graphs, variable embedding | $n^{5+o(1)}$ deterministic | [DirectEmbedding.lean](ConvexOrthogonal/External/DirectEmbedding.lean) |

Section 5 evaluates each query network independently. For a fixed reference edge at an R-node with $m$ skeleton edges, the [dominance table](ConvexOrthogonal/GeneralBiconnected/DirectOracle.lean) takes $m^{4+o(1)}$ time. The [component solver](ConvexOrthogonal/GeneralBiconnected/DirectFlowSolver.lean) checks balances in each weakly connected component and combines the integral optima. The [global bound](ConvexOrthogonal/GeneralBiconnected/DirectCountCosts.lean) includes rejected choices.

## Reproduce the verification

Install [Elan](https://github.com/leanprover/elan) and Git. The repository pins Lean in [lean-toolchain](lean-toolchain) and the Mathlib revision in [lake-manifest.json](lake-manifest.json).

```sh
git clone --branch v1.0-arxiv https://github.com/GiacomOrtali/convexorthogonal.git
cd convexorthogonal
lake exe cache get
lake build
lake env lean Audit.lean
```

The build imports 781 project modules. [Audit.lean](Audit.lean) checks 1,751 declarations by name, inspects the axioms of 17,109 project declarations including generated ones, and verifies that all 41 paper labels resolve to checked declarations. The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The audit regenerates [LABELS.md](LABELS.md) and [DECLARATIONS.md](DECLARATIONS.md).

## Scope

The geometric characterizations, SPQR embedding results, and external algorithms for minimum-cost flow and rounding appear as explicit hypotheses. In particular, Theorem 1.3 uses the deterministic solver of van den Brand et al. and the rounding result of Kang and Payor.

The time bounds count solver calls, table operations, and linear scans. They allow a constant amount of work per scanned item and do not certify the wall-clock time of compiled Lean code. The formalization visits both mirror orientations explicitly. The paper uses reflection to avoid one visit. Both visits are included in the formal cost bound.

[Assumptions](ASSUMPTIONS.md), [section index](INDEX.md), [module dependencies](DEPENDENCIES.md), and [modeling notes](POSSIBLE_ISSUES.md) are in Italian. The [paper-to-Lean index](LABELS.md) uses line numbers from the arXiv manuscript identified in [PROGRESS.md](PROGRESS.md).
