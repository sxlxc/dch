# Dynamic Planar Convex Hull

A Lean 4 formalization of results from [*Dynamic Planar Convex Hull*](https://arxiv.org/abs/1902.11169v1) by Riko Jacob and Gerth Stølting Brodal.

The main theorem proves that a geometric pointer machine can maintain the convex hull of a changing set of planar points in **linear space**. Insertions and deletions take **amortized O(log n)** time. Extreme-point, tangent, and neighboring-point queries each take **worst-case O(log n)** time. The model charges one step for exact real addition, subtraction, or multiplication.

[Proof blueprint (PDF)](print/print.pdf) · [Hull specification](DCH/Hull.lean) · [Machine model](DCH/Machine.lean)

## Main results

| Paper | Lean declaration | Result |
| --- | --- | --- |
| Theorem 1 | [`DCH.fullyDynamicHull`](DCH/Hull/Main.lean) | Fully dynamic convex hull with the bounds above |
| Theorem 2 | [`DCH.semidynamicLowerBound`](DCH/Lower/Amortized.lean) | Lower bounds on extreme-point queries and the insertion–query trade-off in the algebraic real-RAM model |
| Theorem 4 | [`DCH.Merger.existsWithBounds`](DCH/Unified/Merger/Theorem.lean) | Linear-space merger with amortized linear construction and output-sensitive replacement on either chain |

In [`HullProgram.Spec`](DCH/Hull.lean), *n* is the number of points just before an operation. The update bound excludes queries from both the time charged and the budget, even when queries occur between updates. The space bound includes temporary allocations.

## Scope

- The transfer to a word RAM in §2.2 of the paper remains unproved. The [ticket allocator](DCH/Parametric/TicketTreeAllocate.lean) stores powers of three whose bit length grows linearly with the ticket index.
- The Join–Delete construction tracks historical weights. The stronger bound in Theorem 5 in terms of current set sizes remains open in this formalization.

The [blueprint](print/print.pdf) marks formalized statements and proofs with **[Lean]**. Section 5 assembles Theorem 1. Section 7 explains the assumptions, corrections to the paper, and alternative constructions.

## Build and verify

Install [Elan](https://github.com/leanprover/elan) and allow about **60 GiB of free disk space** in addition to the Lean toolchain. A clean build used about 48 GiB for dependencies and build output. The project pins Lean 4.35.0 and its package revisions.

Run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The first command fetches precompiled mathlib dependencies. The build checks all modules imported by [`DCH.lean`](DCH.lean). [`Verify.lean`](Verify.lean) prints the axiom dependencies of the three main theorems and fails if any imported DCH declaration depends on an axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

<details>
<summary>Rebuild the blueprint</summary>

The [LaTeX sources](src/) support PDF and HTML output. These commands are independent of the Lean build.

For the PDF, install [Tectonic](https://tectonic-typesetting.github.io/) and run from the repository root.

```sh
tectonic -o print src/print.tex
```

For the interactive dependency graph, install [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint) and Graphviz, then run the following command and open `web/index.html` locally.

```sh
(cd src && plastex -c plastex.cfg web.tex)
```

</details>

## License

The original code and documentation in this repository are dedicated to the public domain under [CC0 1.0 Universal](LICENSE). The paper and third-party dependencies retain their own terms.
