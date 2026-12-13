# Credit, reuse and licensing

QingCaiA, *When private cycles on a forest have the rainbow triangle threshold*, 13 December 2026. OpenAI Codex contributed to the mathematics, proof search, Lean implementation, testing, literature comparison, diagram and writing. This is a research release without independent peer review or an assertion of priority.

* Lean sources, scripts and configuration are © 2026 QingCaiA under the [MIT licence](LICENSE).
* The paper, diagram, reports and explanatory material are © 2026 QingCaiA under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Attribute QingCaiA, link the [source repository](https://github.com/QingCaiA/rainbow-forest-bouquets) and licence, and indicate changes. Third-party works retain their own terms.

## Public source versions

* The [file register](verification/upstream.tsv) identifies 63 Lean modules and eight other files identical to Git blobs from [rainbow-cycle-corridors ca5cbb7](https://github.com/QingCaiA/rainbow-cycle-corridors/tree/ca5cbb778cd7c2cc741b6fe204103fc8d966ec11), including the original MIT licence, verifier and strict replay driver. The [upstream notice](https://github.com/QingCaiA/rainbow-cycle-corridors/blob/ca5cbb778cd7c2cc741b6fe204103fc8d966ec11/NOTICE.md) credits [rainbow-cactus-chains c63e5d4](https://github.com/QingCaiA/rainbow-cactus-chains/tree/c63e5d4c37aa4b33aa83ae88769b9818a56e77d0) and [rainbow-cactus-order 6e25c99](https://github.com/QingCaiA/rainbow-cactus-order/tree/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233). The latter [notice](https://github.com/QingCaiA/rainbow-cactus-order/blob/6e25c994b5a5d3b9dc554a45c0556e3dd7b4a233/NOTICE.md) records the earlier windmill, friendship, cycle and book libraries. All this project code is © 2026 QingCaiA, MIT.
* Twenty additional modules are listed in the [proof map](CLAIMS.md). Alternative adapts the root choice in 6e25c99 to the newer cap estimate. Opposite and Balance adapt the list count and blocking argument in ListBound and Connect. Place, Ceiling, ForcingTree and Boundary use and adapt embedding, packet, mass, vector and least-element arguments. DegreeTwo reuses and specializes parts of Degree and Examples. Eight adapts the finite vertex and fresh pair helpers of Eleven and the compulsory-centre argument in Block. The umbrella and audit are regenerated. The article draws upon the CC BY 4.0 papers at those versions, restating the prior inputs and giving the new proofs in a different organization.
* [rainbow-union-transfer ee0198f](https://github.com/QingCaiA/rainbow-union-transfer/tree/ee0198f28d267d4bea0c6c1b47c874f969a0beb7) and the remaining works discussed in [PRIORITY](PRIORITY.md) are comparison sources. No files of those other projects are distributed here. No personal correspondence, private source, third-party paper, package checkout or binary is included.

## Dependencies

Lean and Lake packages are external dependencies. No vendored toolchain, dependency source, dependency build cache or third-party formal proof from the literature search is included. [The package manifest](lake-manifest.json) pins all nine package revisions. The package checkouts retain their own license files.

| Dependency | License at the version used |
|---|---|
| Lean 4.19.0 | [Apache 2.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES) |
| mathlib | [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [Apache 2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [Apache 2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [Apache 2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| ProofWidgets | [Apache 2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [Apache 2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [Apache 2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [Apache 2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
