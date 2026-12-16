# Crossing numbers and Kuratowski subdivision counts

[![DOI: 10.5281/zenodo.25308594](https://zenodo.org/badge/DOI/10.5281/zenodo.25308594.svg)](https://doi.org/10.5281/zenodo.25308594)

[Manuscript (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Paper-to-Lean map](paper/LEAN-CORRESPONDENCE.md) · [Crossing theorem](lean/CrossingTheorem.lean) · [Real weights](lean/CrossingReal.lean) · [Independent type checks](lean/VerifyGlobal.lean)

For a finite undirected multigraph $G$, let $k(G)$ count the **edge sets** that are subdivisions of $K_5$ or $K_{3,3}$. Isomorphic copies using different edge sets count separately. Two descriptions of the same edge set count once. The bound and its sharpness are

$$
\mathrm{cr}(G)\leq k(G),\qquad
\max_{k(G)=k}\mathrm{cr}(G)=k \quad (k=0,1,2,\ldots).
$$

This answers [Problem 1 of Czabarka, Helm and Tóth](https://arxiv.org/pdf/2611.19641v1#page=2) for loopless multigraphs and positive $k$. The statement here includes loops and $k=0$.

The formal proof gives a drawing by constructing a decorated planarization and recovering its edge arcs. For sharpness, $k$ disjoint copies of $K_5$ have exactly $k$ such edge sets, and each requires an internal crossing. The empty family handles $k=0$.

For edge weights $w_e\geq1$, a crossing costs the product of the two weights. The budget is the sum, over the subdivision edge sets, of the product of all weights in the set. The manuscript proves the weighted bound for each assignment. On simple 3-connected graphs **one drawing serves all assignments**. The general theorem allows the drawing to vary with the weights.

## Reading the formal proof

The Lean model uses finite types of vertices and of edge identities, so it accommodates loops and parallel edges. [Graph.lean](lean/Kuratowski/Graph.lean) defines the incidence data and subdivisions. [PLDrawing.lean](lean/Kuratowski/PLDrawing.lean) requires continuous piecewise-affine arcs in the real plane, injective except for the allowed endpoint coincidence of a loop. Vertices are distinct, edge interiors contain no vertices, interior meetings must be transverse double points, and the crossing record is exhaustive and duplicate-free. Crossings of adjacent edges count, as do repeated crossings at different points. Nothing here bounds a straight-line drawing.

[VerifyGlobal.lean](lean/VerifyGlobal.lean) restates the conclusions against these definitions, without auxiliary construction hypotheses:

- `global_upper` and `global_minimum`: a genuine drawing, attainment of the minimum, and the unit-weight inequality.
- `global_extremal`: the greatest attained minimum at each prescribed count, including zero, and $F(k)=k$.
- `global_integer`: positive integral weights on any active subset of edges.
- `global_real_core`: the simultaneous real-weight statement on simple graphs connected after removal of at most two vertices.
- `global_real`: arbitrary real weights at least one, allowing the drawing to depend on them.
- `global_real_optimum` and `global_real_menu`: for each fixed active edge set there is a finite family of drawings. For every admissible assignment, some drawing in that family attains the minimum and satisfies the bound. Weights outside that edge set are unrestricted. This neither asserts a universal optimum nor gives an efficient algorithm for finding the family.

[CopySelection.lean](lean/Kuratowski/CopySelection.lean) gives an independent averaging proof that the universal unit-weight assertion implies the positive-integer version. Select one copy of each original edge from its parallel bundle. A crossing of two different copies of the same edge never survives selection. For two distinct original edges, the probability of retaining a particular crossing exactly cancels its weight product.

In the proof for real weights, it matters what gets rounded. For a fixed core drawing the proof compares coefficients after shifting each weight by one. For the weight-dependent local surgeries it rounds scaled edge prices to integers, then uses an attained minimum of the quadratic crossing bill. The sum of subdivision products itself need not be homogeneous and is **not** scaled in that argument. See [RealDoubles](lean/Kuratowski/RealDoubles.lean), [RealInduction](lean/Kuratowski/RealInduction.lean) and [RealTransfer](lean/Kuratowski/RealTransfer.lean).

The formal crossing number is the minimum over these polygonal drawings in the plane. The manuscript discusses classical topological drawings on the sphere. Lean supplies actual polygonal drawings. It does not prove a separate equivalence between arbitrary topological and polygonal drawing models. The formal proof does not take a planar drawing, a decomposition, or a valid crossing ledger as an input hypothesis to the main theorem.

One feature of the formal construction is the way it draws chords inside a face. Rather than assuming a generic straight-line layout, it processes the earliest closing chord. Adjacent matching ends can be paired off. Adjacent openings can be exchanged through a four-port crossing when required. The number of live chords plus alternating pairs decreases, and each crossing gets a physical edge pair.

Useful entry points:

| Topic | Source |
|---|---|
| General theorem and sharp family | [CrossingTheorem](lean/CrossingTheorem.lean), [SharpExtremal](lean/Kuratowski/SharpExtremal.lean), [SharpDrawing](lean/Kuratowski/SharpDrawing.lean) |
| The forced crossing in a five-clique | [SweepFive](lean/Kuratowski/SweepFive.lean), [SweepDrawing](lean/Kuratowski/SweepDrawing.lean) |
| Simple cores, with and without a subdivision | [ResumeGeometryMarked](lean/ResumeGeometryMarked.lean), [ZeroBook](lean/Kuratowski/ZeroBook.lean) |
| Simultaneous lane choice and physical crossing costs | [LaneSplits](lean/Kuratowski/LaneSplits.lean), [RoomPricing](lean/Kuratowski/RoomPricing.lean), [MarkedChecked](lean/Kuratowski/MarkedChecked.lean) |
| Parallel edges, two-pole gluing, and loops | [TwinExpand](lean/Kuratowski/TwinExpand.lean), [SpliceFinish](lean/SpliceFinish.lean), [LoopRestore](lean/Kuratowski/LoopRestore.lean) |
| Block induction and its connection to drawings | [SupportInduction](lean/Kuratowski/SupportInduction.lean), [SupportReady](lean/Kuratowski/SupportReady.lean) |

## Scope of verification

A multi-agent AI system assisted with mathematical review, source inspection, editing and packaging under human direction. The formalization was reported checked on a separate machine. The packaging review checked the source manifests, statements and import structure. It did not repeat compilation, the axiom audit or the kernel replay. The distribution contains source and verification instructions. No independent peer review is claimed.

## Reproducing the checks

First verify the downloaded archive against a trusted digest if available. From the repository root, `sha256sum -c CHECKSUMS.sha256` checks the distribution including the verifier itself. Preserve line endings when extracting or copying files. The manifest checks consistency within a snapshot. It cannot authenticate its own origin.

Keep build logs private until inspected. The tools can print local paths and diagnostics from child processes. Use a clean workspace with complete dependencies and network access disabled for offline verification.

Use Python 3.9 or later and the official **Lean 4.37.0** toolchain (commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`), including `leanchecker`. Commands below use a POSIX shell and start at the repository root. Use the verifier below rather than a bare `lake build`. The verification command expects all inputs locally.

With the pinned dependency workspace already prepared, run:

```sh
python3 -I -B lean/verify.py --require-global \
  --lean-bin /path/to/lean-4.37.0/bin \
  --mathlib-port /path/to/offline-mathlib-port
```

The checker verifies source checksums, runs the finite route tests, builds **640 Lean source files** in an empty project build directory with warnings as errors, checks the exact **859 named declarations** against the allowed axioms, and invokes `leanchecker --fresh` on the combined proof. The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The global statements are mandatory even without the explicit flag. The default is one compiler at a time. Add `--jobs 2` or `--jobs 3` if memory allows. The build reuses only the separately prepared dependency workspace, never project proof objects. The final kernel replay includes imported declarations and may run silently for several minutes. Success requires a zero exit status and the final verification message.

### Preparing dependencies offline

[inputs.json](lean/dependency-port/inputs.json) pins the Mathlib revision and its dependencies, the widget asset digests and the local build configuration. This Mathlib revision originally targeted Lean 4.36.0; the five source compatibility edits for 4.37.0 are recorded in [compat.patch](lean/dependency-port/compat.patch). Use the exact pinned local Git checkouts, prebuilt widget assets, Git and GNU patch. The output path must not exist.

```sh
python3 -I -B lean/dependency-port/prepare_mathlib.py \
  --mathlib /path/to/local/mathlib \
  --packages /path/to/local/mathlib/.lake/packages \
  --widgets /path/to/local/mathlib/.lake/packages/proofwidgets/widget/js \
  --output /path/to/offline-mathlib-port \
  --project lean --lean-bin /path/to/lean-4.37.0/bin
```

See the [dependency table](paper/LEAN-CORRESPONDENCE.md#pinned-dependency-sources) for the nine repositories and revisions. Use the 23 tracked files under `widget/js/` in the pinned ProofWidgets checkout. Preserve their bytes. The preparation script verifies the digests.

The archive does not include third-party checkout trees, the Lean toolchain or precompiled dependency caches. Trust in a reused dependency workspace is a separate assumption. Prepare it from the pinned inputs to check the source provenance.

### Manuscript and independent finite tests

The [PDF](paper/main.pdf) is included. To reproduce it with Tectonic 0.17.0 and a populated default bundle v33 cache, run the following from the repository root.

```sh
(cd paper && SOURCE_DATE_EPOCH=1797465600 tectonic --untrusted --only-cached main.tex)
```

The cache must include Latin Modern and AMS fonts, TikZ, microtype, booktabs, geometry, mathtools and hyperref. On a machine without that cache, omitting `--only-cached` allows Tectonic to fetch missing resources. Different toolchains or bundles may change PDF bytes.

Run `python3 -I -B computations/finite_routes.py` for the standalone finite checks. These use only the standard library and concern route and chord templates. Their output is not an axiom or a substitute for the Lean proof of simultaneous realization. The file [CHECKSUMS.sha256](CHECKSUMS.sha256) covers all distribution files except itself.

## Citation

Please cite the [archived version](https://zenodo.org/records/25308594) by title and DOI.

> *Crossing numbers and Kuratowski subdivision counts* (2026). Version v1.0.0 [Preprint]. Zenodo. [https://doi.org/10.5281/zenodo.25308594](https://doi.org/10.5281/zenodo.25308594)

<details>
<summary>Copy BibTeX</summary>

```bibtex
@misc{KuratowskiCrossingBound2026,
  title        = {{Crossing numbers and Kuratowski subdivision counts}},
  year         = {2026},
  version      = {v1.0.0},
  howpublished = {Zenodo preprint},
  doi          = {10.5281/zenodo.25308594},
  url          = {https://doi.org/10.5281/zenodo.25308594}
}
```

</details>

## Licenses

The original text, illustrations and documentation use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Original code uses [Apache 2.0](LICENSES/Apache-2.0.txt). See the [license scope](LICENSE.md) and [third-party notices](NOTICE.md).
