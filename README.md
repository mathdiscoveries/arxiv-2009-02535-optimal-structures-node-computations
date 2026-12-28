# Counterexample to Construction 4 Optimality in Message Passing Node Computations (Lean 4)

Pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization refuting Conjecture 1 / eq. (4) of X. He, K. Cai, and L. Zhou, *A Class of Optimal Structures for Node Computations in Message Passing Algorithms* (`arXiv:2009.02535v3`, Definitions 1–3, Constructions 1–4, eqs. (2) and (4), Table I, and Conjecture 1; published *IEEE Trans. Inf. Theory* 68(1):93–104, 2022), at `(n, τ) = (13, 4)`.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/arxiv-2009-02535-optimal-structures-node-computations
- **License:** Apache-2.0

## Modules

- `NodeComputations/Defs.lean` & `Challenge.lean` — Single-source-of-truth definitions (`Reach`, `IsDBT`, `SameSubtree`, `ComputationStructure`, `complexity`, `latency`, `complexityOptimalLatency`, `phiStep`, `phi`) and the 3 compared theorem specifications.
- `NodeComputations/Structure3.lean` — Supporting recursion unfolding `phi_eq`, base case `sanity_phi_two` (`φ(2, τ) = 0`), and the 3-input Fig. 3(a) baseline structure `structure3` (`sanity_three_inputs`).
- `NodeComputations/Counterexample13.lean` — Explicit 56-node binary DAG `structure13 ∈ 𝒮_13` with 13 inputs, 43 computation nodes (`complexity = 43`), and latency at most `4` (`exists_structure_thirteen_latency_four`).
- `NodeComputations/PhiBound.lean` — Exhaustive lower bound `45 ≤ φ(13, 4)`, exact upper witness (`n₀ = 2, τ₀ = 0`, parts `7` and `6`) establishing `phi_thirteen_four_eq` (`φ(13, 4) = 45`), and refutation `not_construction_four_minimizes_complexity`.
- `NodeComputations/Sanity.lean` — Conclusion-instantiation checks for the 3 closed compared theorems (plus 2 supporting checks), concrete evaluations, and negative/boundary checks against specification identifiers.
- `NodeComputations/Verify.lean` — Explicit `#print axioms` audit for the **80 explicitly listed library theorems and lemmas** across the `NodeComputations` proof modules.
- `Solution.lean` & `comparator.json` — Palomar comparator entrypoint exporting all 3 compared theorems (`propext`, `Classical.choice`, `Quot.sound` only).

## Build and Check

```bash
lake build
lake env lean NodeComputations/Verify.lean
lake env lean NodeComputations/Sanity.lean
```

## Scope, Modeling Conventions & Caveats

- Eq. (4) minimizes over all structures `S ∈ 𝒮_n` with latency `l(S) ≤ τ`. These three theorems do not formalize or settle the auxiliary subclass with `π(S) = ⌈log₂ n⌉`.
- Only `(n, τ) = (13, 4)` (`43 < 45`) is proved in Lean 4; no infinite family is claimed.
- **Modeling conventions:** `ComputationStructure n V` encodes `𝒮_n` on a finite node type `V` (`S.finite`), so `S.complexity` (`Nat.card`) is exact cardinality and `S.latency` (`sSup`) is the attained maximum simple-path length. `complexityOptimalLatency n` matches Theorem 4's `d_n^min - 1` for all `n ≥ 3` (totalized for `n < 3`, where `phiStep` handles `n = 2` via `(E1)` and eq. (4) quantifies over `n ≥ 2`). `exists_structure_thirteen_latency_four` is scoped to existence of a structure in `𝒮_13` with latency `≤ 4` and complexity `43`, witnessed in the proof by `structure13`.

## Prior Work and Antecedents

- **Xuan He, Kui Cai, and Liang Zhou**, *"A Class of Optimal Structures for Node Computations in Message Passing Algorithms"* (`https://arxiv.org/abs/2009.02535`, `arXiv:2009.02535v3`, 2020–2021) — Preprint source posing Definitions 1–3, Constructions 1–4, eqs. (2) and (4), Table I, and Conjecture 1 (p. 8).
- **Xuan He, Kui Cai, and Liang Zhou**, *"A Class of Optimal Structures for Node Computations in Message Passing Algorithms"* (`doi:10.1109/tit.2021.3119952`, *IEEE Trans. Inf. Theory* 68(1):93–104, 2022) — Published journal version of record (12-page PDF checked directly; matches `arXiv:2009.02535v3` on Definitions 1–4, Construction 4 p. 99, Conjecture 1 / eq. (4) p. 100, and Table I p. 101 value `45`).
- **Matti Järvisalo, Petteri Kaski, Mikko Koivisto, and Janne H. Korhonen**, *"Finding Efficient Circuits for Ensemble Computation"* (`doi:10.1007/978-3-642-31612-8_28`, *SAT 2012*, LNCS 7317, pp. 369–382, 2012) — Neighbouring-field SAT-based circuit minimization for leave-one-out outputs on `8` to `11` inputs without a latency bound (unconstrained minimum `3n - 6`).
- **Petteri Kaski, Mikko Koivisto, and Janne H. Korhonen**, *"Fast Monotone Summation over Disjoint Sets"* (`https://arxiv.org/abs/1208.0554`, `arXiv:1208.0554v1`, 2012) — Neighbouring-field monotone semigroup circuit context (Sec. 1.2, App. A): reviews L. G. Valiant's (1986) linear-operation construction and counts `3n - 6` gates for powers of two `n = 2^b` before generalizing to higher-dimensional `(p, q)`-disjoint summation (the exact all-`n` minimum `3n - 6` over `𝒮_n` is Theorem 1 of He, Cai, and Zhou 2022).
- **Magnus Find, Mika Göös, Matti Järvisalo, Petteri Kaski, Mikko Koivisto, and Janne H. Korhonen**, *"Separating OR, SUM, and XOR Circuits"* (`https://arxiv.org/abs/1304.0513`, `arXiv:1304.0513v1`, 2013) — Neighbouring-field circuit-complexity study; its Section 4 uses the Boolean complement of the identity as a tensor factor to separate SUM from OR circuit complexity, and its XOR separation uses a different, probabilistic construction.
- **Teng Lu, Xuan He, and Xiaohu Tang**, *"Two Classes of Optimal Multi-Input Structures for Node Computations in Message Passing Algorithms"* (`https://arxiv.org/abs/2407.08941`, `arXiv:2407.08941v1`, 2024) — Forward citer read in full; extends multi-input tree constructions and leaves complexity-latency trade-offs to future work without settling Conjecture 1.
- **Ryan Kmet, Shuchan Zhou, and David Novo**, *"A Graph-Theoretic Approach to Minimizing Union Operations for Optimal FMO Construction"* (`doi:10.1002/cyto.a.70032`, *Cytometry Part A* 109(6):456–459, 2026) — Neighbouring forward citer (Crossref/Europe PMC metadata and abstract verified directly: unconstrained minimum `3n - 6` binary union DAGs with no latency bound; full journal article paywalled and unread, not invoked as an external axiom).
- Xuan He, Kui Cai, Zhen Mei, Peng Kang, Xiaohu Tang, "Mutual Information-Maximizing Quantized Belief Propagation Decoding of Regular LDPC Codes" ([arXiv:1904.06666](https://arxiv.org/abs/1904.06666)).
- Jan LEWANDOWSKY, Gerhard BAUCH, Matthias TSCHAUNER, Peter OPPERMANN, "Design and Evaluation of Information Bottleneck LDPC Decoders for Digital Signal Processors" ([doi:10.1587/transcom.2018tti0001](https://doi.org/10.1587/transcom.2018tti0001)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
