# Third-party notices

See the [license scope](LICENSE.md) for the terms of this project and the [citation](README.md#citation) for its title.

## Lean dependencies and compatibility changes

The [compatibility patch](lean/dependency-port/compat.patch) includes excerpts of five upstream files under the [Apache License, Version 2.0](LICENSES/Apache-2.0.txt). It adapts them locally for Lean 4.37.0. The [input lock](lean/dependency-port/inputs.json) records the original and modified hashes. The original source headers identify the following contributors.

| Original file | Upstream notice and authors | Change in this project |
| --- | --- | --- |
| [Batteries/Tactic/Lint/Frontend.lean](https://github.com/leanprover-community/batteries/blob/b4b25a3886a16daacaf6615c2eea7170a6e8f458/Batteries/Tactic/Lint/Frontend.lean) | Copyright (c) 2020 Floris van Doorn. All rights reserved. Floris van Doorn, Robert Y. Lewis, Gabriel Ebner. | Look up a declaration's module through the environment API. |
| [Batteries/Tactic/OpenPrivate.lean](https://github.com/leanprover-community/batteries/blob/b4b25a3886a16daacaf6615c2eea7170a6e8f458/Batteries/Tactic/OpenPrivate.lean) | Copyright (c) 2021 Microsoft Corporation. All rights reserved. Mario Carneiro. | Enumerate declarations by module using the updated API. |
| [Mathlib/Data/Ordering/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Ordering/Basic.lean) | Copyright (c) 2016 Microsoft Corporation. All rights reserved. Leonardo de Moura. | Remove the duplicate declaration of `Ordering.dthen`. |
| [Mathlib/Data/Sigma/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Sigma/Basic.lean) | Copyright (c) 2017 Johannes Hölzl. All rights reserved. Johannes Hölzl. | Adapt the proof of equality for dependent pairs. |
| [Mathlib/LinearAlgebra/DirectSum/TensorProduct.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/DirectSum/TensorProduct.lean) | Copyright (c) 2018 Kenny Lau. All rights reserved. Kenny Lau, Mario Carneiro, Eric Wieser. | Supply explicit arguments in two tensor-product proofs. |

[Lean](https://github.com/leanprover/lean4/tree/v4.37.0), Mathlib, Batteries, ProofWidgets and the other [build dependencies](lean/dependency-port/inputs.json) are obtained separately and retain their upstream licenses and notices.

## Fonts and references

The PDF embeds subsets of [Latin Modern](https://ctan.org/pkg/lm) and [Computer Modern and AMSFonts](https://ctan.org/pkg/amsfonts). The fonts retain their upstream terms, including the GUST Font License for Latin Modern and the SIL Open Font License for the AMSFonts distribution. The bibliography in [the manuscript](paper/main.tex) credits the underlying mathematical work.
