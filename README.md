# When do private cycles on a forest have the rainbow triangle threshold?

[中文成果说明](README.zh-CN.md) · [Paper and proofs](PAPER.md) · [Theorem map](CLAIMS.md) · [Priority review](PRIORITY.md) · [Clean audit](verification/check.txt) · [Credits](NOTICE.md)

**A graph can have the triangle order while two disjoint copies have strictly smaller order.** The example has eight vertices, three triangles and a bridge. The underlying classification works for arbitrary fixed forests with private cycles and tree attachments.

![One and two copies of the eight-vertex graph, with compulsory internal edges in red](copies.svg)

## The classification

Start with a forest. Attach at least one cycle in total, allowing independently chosen lengths at least three and arbitrary multiplicities at any original vertex. Each such cycle shares only its attachment vertex with the graph already built. Then add new leaves anywhere and isolated vertices, in any order. Fix the resulting graph $H$ before sending $k$ to infinity.

Look for **one** vertex set $Q$ satisfying all three conditions.

1. Deleting $Q$ leaves a forest.
2. Every vertex has at most one neighbour in $Q$.
3. At most one edge in the entire graph has both ends in $Q$.

| Outcome | Eventual bounds for the least threshold |
|---|---|
| Pass, within the stated family | $F(k)/D_H < g(H,k) \le 801F(k)$ for a positive integer $D_H$, where $F(k)=\sqrt{k^3/\ln k}$ |
| Fail, for any target | $g(H,k)\le131 S(k)$ with $S(k)=(k^4/\ln k)^{1/3}$, hence $g(H,k)=o(F(k))$ |

[Theorem 1 in Lean](Rainbow/Boundary.lean#L66) gives both equivalences. The [unrestricted necessity](Rainbow/Ceiling.lean#L88) uses a previously constructed monochromatic part. The forcing direction combines [two neighbourhoods](Rainbow/Balance.lean#L56), [ordered choices](Rainbow/Tiers.lean#L45) and [conversion of a passing set](Rainbow/Criterion.lean#L40). The proof does not require a minimum distance between attachment points.

In [Wu and Yan's formulation](https://arxiv.org/pdf/2309.05606v1#page=2), $g(H,k)$ is the least start such that for every order from then on, every vector of $k$ labelled nonnegative counts summing to the number of edges is realized by a colouring of the complete graph avoiding a rainbow copy of $H$. Copies need not be induced. All target edges, including those in separate components, must have different colours. Use infinity if no start exists.

The [disjoint union rule](Rainbow/Separated.lean#L95) allows only one component to require an edge inside its chosen set. For the graph with triangles $012,034,567$ and edge $05$, both $0$ and $5$ are compulsory. For any fixed number of copies at least two, [the strict separation](Rainbow/Eight.lean#L101) compares the actual thresholds for every fixed multiplier.

The full classification for degeneracy two and the exact growth order on the negative branch remain open here. In particular, the structural hypothesis in the positive direction matters. A [three-page book](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1) passes the test and has order $k^{4/3}$.

## Reproduce

Use Lean 4.19.0, Git and Python 3.10 or later. The [manifest](lake-manifest.json) pins nine packages, including mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b. With Elan installed, in a fresh checkout run

~~~sh
lake exe cache get
python verify.py
python inspect_graph.py --check
~~~

If the pinned dependencies are already checked out and built, skip the cache command and run the verifier with the directory containing the nine package checkouts.

~~~sh
python verify.py --packages PATH_TO_PACKAGES
~~~

The driver checks the Lean release, package revisions and tracked modifications. It compiles the project into an empty temporary directory with a single Lean thread and warnings as errors. [Audit.lean](Audit.lean) prints definitions and all explicitly named public theorem and lemma statements with their transitive axioms, then checks all declarations. [Replay.lean](Replay.lean) creates a second environment containing only external imports and resubmits all project declarations to the kernel. It rejects project axioms, unsafe or partial declarations and inconsistent repetitions. The toolchain and the prebuilt external libraries are trusted inputs. Use the optional --record flag to replace the success log.

The [recorded verification](verification/check.txt) covers 84 modules, 319 named public theorem and lemma commands and 1,272 distinct declarations, including 974 theorem declarations. Two identical repeated equation theorems were compared and replayed once each. The only transitive axioms are propext, Classical.choice and Quot.sound. The transcript includes SHA-256 hashes of the inputs.

## Try the criterion

~~~sh
python inspect_graph.py
python inspect_graph.py graph.json
~~~

Example input is {"n": 3, "edges": [[0, 1], [1, 2], [2, 0]]}. Use zero-based labels and list every undirected edge once. The script returns a set or null for each internal edge budget, with quiet for zero, test for one and screen for unrestricted. It also tries to reconstruct the forest, petals and final attachments. Without a checked family presentation, a passing set alone is inconclusive. Search can take exponential time. The [five sample outputs](verification/examples.json) and [exhaustive diagnostics](verification/diagnostics.txt) do not enter any Lean proof.

QingCaiA · 13 December 2026. OpenAI Codex contributed to research, formalization, verification, comparison and writing. [MIT code](LICENSE) and [CC BY 4.0 text and diagram](NOTICE.md). No independent peer review or priority determination.
