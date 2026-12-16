# Paper-to-Lean correspondence

The [paper](main.pdf) works with drawings on the sphere. The [eight public statements](../lean/VerifyGlobal.lean) in `KuratowskiVerifierSpec` use polygonal drawings in the plane. The table refers to the conclusions of the two arguments. Intermediate constructions can differ.

| Paper or extension | Lean declarations | Scope |
| --- | --- | --- |
| Theorem 1, real weights | [global_real](../lean/VerifyGlobal.lean#L41-L45) | For each assignment with every weight at least one, there exists a drawing satisfying the product bound. |
| Theorem 1, unit weights | [global_upper and global_minimum](../lean/VerifyGlobal.lean#L20-L28) | Existence of a bounded drawing and attainment of the polygonal crossing number. |
| Theorem 1, sharpness | [global_extremal](../lean/VerifyGlobal.lean#L30-L32) | The greatest attained minimum at exactly $k$ subdivision edge sets is $k$, including zero. |
| Theorem 2 | [global_real_core](../lean/VerifyGlobal.lean#L34-L39) | A single drawing works for all assignments on a simple graph connected after deletion of at most two vertices. The condition also allows small graphs. |
| Integer weights | [global_integer](../lean/VerifyGlobal.lean#L14-L18) | Positive integer weights on a fixed active set of edge identities. |
| Additional attainment and finite choice results | [global_real_optimum and global_real_menu](../lean/VerifyGlobal.lean#L47-L61) | Fix an active edge set. A finite family can be chosen before the weights. The optimal member may depend on the weights. |

## Drawing and counting conventions

[Graph](../lean/Kuratowski/Graph.lean) distinguishes parallel edges. A subdivision contributes its exact edge set once regardless of how its paths are described. A loop cannot lie on a simple path between distinct branch vertices. [PLDrawing](../lean/Kuratowski/PLDrawing.lean) defines the arcs and the exhaustive list of transverse double points. The active set restricts both the drawing and the subdivision budget. Weights outside it play no role.

A polygonal drawing gives a topological drawing by embedding the plane into the sphere. This suffices for the topological upper bound. For the reverse inequality on the sharp family, each copy of the complete graph on five vertices is nonplanar by Euler's inequality, since $10>3\cdot5-6$. The paper uses this argument in the topological model. The [formal sharpness proof](../lean/Kuratowski/SharpExtremal.lean) works in the polygonal model. No general equivalence of the two classes of drawings is required here.

## Transfer and proof structure

Theorem 3 in the paper allows a separate core drawing for each assignment. [RealTransfer](../lean/Kuratowski/RealTransfer.lean) instead takes structured constructions for cores and explicit operations for expansion and gluing. [CrossingReal](../lean/CrossingReal.lean) supplies them, using the construction in [ResumeGeometryMarked](../lean/ResumeGeometryMarked.lean). The public conclusions have no outstanding construction assumptions. This is a distinction between the two transfer arguments. The paper's conditional Theorem 3 is not identified with a Lean declaration of identical type.

The integer corollary restricts one direction to simple three-connected graphs and uses transfer for the converse. [CopySelection](../lean/Kuratowski/CopySelection.lean) separately compares the universal unweighted and integer-weighted assertions over all graphs by averaging over parallel copies. [RealActive](../lean/Kuratowski/RealActive.lean) proves finite choice via minimal crossing-count vectors. The finite Python tests check particular route templates. They supply no hypotheses to the Lean declarations. The illustrative appendix is not claimed to have a separate line-by-line formalization.

## Pinned dependency sources

Use complete local Git checkouts at the revisions below. Place the last eight under the packages directory with the exact directory names shown. The [input lock](../lean/dependency-port/inputs.json) also pins widget assets and the [compatibility changes](../lean/dependency-port/compat.patch). See the [verification instructions](../README.md#reproducing-the-checks) for the toolchain and commands.

| Local directory | Source at pinned commit |
| --- | --- |
| `mathlib` | [leanprover-community/mathlib4 at `fc4f59e577fe`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) |
| `aesop` | [leanprover-community/aesop at `66ff77cf0c4c`](https://github.com/leanprover-community/aesop/tree/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a) |
| `batteries` | [leanprover-community/batteries at `b4b25a3886a1`](https://github.com/leanprover-community/batteries/tree/b4b25a3886a16daacaf6615c2eea7170a6e8f458) |
| `Cli` | [leanprover/lean4-cli at `50810f72af76`](https://github.com/leanprover/lean4-cli/tree/50810f72af7618bee62fe9800dc26e806c188703) |
| `importGraph` | [leanprover-community/import-graph at `8370c640afcd`](https://github.com/leanprover-community/import-graph/tree/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0) |
| `LeanSearchClient` | [leanprover-community/LeanSearchClient at `4fb58e749ef3`](https://github.com/leanprover-community/LeanSearchClient/tree/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9) |
| `plausible` | [leanprover-community/plausible at `054b228ce0ac`](https://github.com/leanprover-community/plausible/tree/054b228ce0ac61d767c6e71ba73a24728f191b72) |
| `proofwidgets` | [leanprover-community/ProofWidgets4 at `2f0f3520daea`](https://github.com/leanprover-community/ProofWidgets4/tree/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203) |
| `Qq` | [leanprover-community/quote4 at `ff055a2fcc83`](https://github.com/leanprover-community/quote4/tree/ff055a2fcc835935e0ae607339b455a5f5896b4b) |
