# Dynamic Planar Convex Hull

A Lean 4 formalization of results from [*Dynamic Planar Convex Hull*](https://arxiv.org/abs/1902.11169v1) by Riko Jacob and Gerth Stølting Brodal.

The main theorem proves that one fixed geometric pointer program maintains the convex hull of a changing set of planar points in **linear space**. It works for every legal operation sequence and every choice of fresh addresses, including immediate reuse after release. Insertions and deletions take **amortized O(log n)** time. Extreme-point, tangent, and neighboring-point queries each take **worst-case O(log n)** time. The model charges one step for exact real addition, subtraction, or multiplication.

[Proof blueprint (PDF)](print/print.pdf) · [Hull specification](DCH/Opaque/Transfer.lean) · [Machine semantics](DCH/Opaque/Model.lean) · [Geometry and interface](DCH/Hull.lean)

## Main results

| Paper | Lean declaration | Result |
| --- | --- | --- |
| Theorem 1 | [`DCH.fullyDynamicHull`](DCH/Hull/Main.lean) | Fully dynamic convex hull with the bounds above |
| Theorem 2 | [`DCH.semidynamicLowerBound`](DCH/Lower/Amortized.lean) | Lower bounds on extreme-point queries and the insertion–query trade-off in the algebraic real-RAM model |
| Theorem 4 | [`DCH.Merger.existsWithBounds`](DCH/Unified/Merger/Theorem.lean) | Linear-space merger with amortized linear construction and output-sensitive replacement on either chain |

In [`HullProgram.OpaqueSpec`](DCH/Opaque/Transfer.lean), *n* is the number of points just before an operation. The update bound excludes queries from both the time charged and the budget, even when queries occur between updates. The space bound includes temporary allocations.

The [virtual machine](DCH/Machine.lean) used in the construction assigns deterministic identifiers. The [compiler](DCH/Opaque/Compile.lean) represents each live or still referenced identifier by a distinct physical record. This preserves equality tests even when the virtual program retains a pointer after release. At each physical allocation, any address outside the current heap is admissible. [`PointerMachine.Must`](DCH/Opaque/Model.lean) requires termination for every such choice.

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

To check the Palomar target and the lower-bound witness, run `lake build Challenge Solution DCH.Lower.Extreme`. [Challenge.lean](Challenge.lean) contains the independent statement with a proof placeholder. [Solution.lean](Solution.lean) proves that statement from the strengthened hull theorem.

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
