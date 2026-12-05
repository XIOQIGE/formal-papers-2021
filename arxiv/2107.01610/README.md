# Two Public-Key Cryptosystems Based on Expanded Gabidulin Codes (`arXiv:2107.01610v1`)

Lean 4 formalization of Wenshuo Guo and Fang-Wei Fu, *"Two Public-Key Cryptosystems Based on Expanded Gabidulin Codes"* (`arXiv:2107.01610v1`).

## Overview & Scope

All definitions, propositions, theorems, decryption correctness proofs, structural reductions, and parameter instantiations in this formalization are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2107_01610`:

- **Section 2 (Rank-Metric & Gabidulin Codes)**: rank weight $w_R$, rank distance $d_R$, the rank Singleton bound $d_R(\mathcal{C}) \le n - k + 1$ (Proposition 1), MRD $\implies$ MDS (Remark 1), Gabidulin codes $\mathrm{Gab}_{n, k}(\bm{g})$ via $q$-linearized polynomials (Definition 5), MRD property (Theorem 6), unique rank and syndrome decoding up to $\lfloor(n-k)/2\rfloor$, and the Gabidulin dual code characterization (Theorem 7).
- **Section 3 (Expanded Gabidulin Codes)**: coordinate isomorphism $\phi_{\mathcal{B}} : E \simeq_F F^m$, matrix algebra embedding $\Phi_{\mathcal{B}} : E \toₐ[F] \mathcal{M}_{m,m}(F)$, trace dual basis existence/uniqueness and coordinate formula (Theorem 8 & Remark 2), normal generator and parity-check matrices $\widehat{G} = \Phi_{\mathcal{B}}(G)$ and $\widehat{H} = \Phi_{\mathcal{B}}(H^T)^T$ (Proposition 2), minimum Hamming distance bounds $n - k + 1 \le d_H(\widehat{\mathcal{G}}) \le m(n - k) + 1$ with sharp existential attainment (Proposition 3), and syndrome decoding reduction under the rank condition $\mathrm{Rank}(E) \le \lfloor(n-k)/2\rfloor$.
- **Sections 4 & 5 (Hard Problems & Public-Key Proposals)**: Rank Syndrome Decoding (RSD), subspace containment probability $\mathrm{P}_{\mathbb{F}_q}(u, v, w)$ in terms of Gaussian binomial coefficients, MinRank and Table 1 support-minors complexity formulas, Proposal I (zero-padded expanded Gabidulin code), Proposition 4 (block matrix rank bound $\mathrm{Rank}(V) \le m \cdot \mathrm{Rank}(H)$), Proposal II (rectangular-basis expanded Gabidulin code), and complete decryption correctness proofs for both proposals.
- **Sections 6 & 7 (Security Analysis, Distinguisher & Parameters)**: Frobenius sum dimensions and generic upper bounds (Propositions 5 & 6), base-field Frobenius invariance, twisted Frobenius power $G^{(s)}$ and $\widehat{\mathcal{C}}^{(s)}$, block information sets, the structural distinguisher for expanded codes via Frobenius powers (Propositions 7 & 8), MinRank reductions for both proposals, public key sizes, information rates, and Tables 2 and 4 concrete parameter verifications.

## Formalization Notes

- **Proposition 6 & Proposition 8 (`HasGenericFrobeniusSumDim`)**: In Section 6.1, Proposition 6 states informally that for a random $[n, k]$ linear code $\mathcal{C} \subseteq \mathbb{F}_{q^m}^n$, the Frobenius sum dimension satisfies $\dim(\mathcal{C} + \mathcal{C}^{[1]} + \cdots + \mathcal{C}^{[i]}) = \min\{n, k(i + 1)\}$ "with high probability," without specifying an explicit probability distribution or failure threshold. To keep all statements fully formal and unconditional, we prove the exact deterministic upper bound $\dim(\mathcal{C} + \mathcal{C}^{[1]} + \cdots + \mathcal{C}^{[i]}) \le \min\{n, k(i + 1)\}$ (`finrank_sup_codeFrobeniusPow_le`) and isolate the generic equality event as an explicit hypothesis `HasGenericFrobeniusSumDim`. Proposition 8 (`finrank_sup_expandedCode_twistedFrobenius_eq`) then proves the deterministic implication from `HasGenericFrobeniusSumDim` to $\dim(\widehat{\mathcal{C}} + \widehat{\mathcal{C}}^{(1)} + \cdots + \widehat{\mathcal{C}}^{(i)}) = \min\{nm, k(i + 1)m\}$, following the paper's proof.
- **Twisted Frobenius Heuristic (Section 6.2)**: The unproved experimental heuristic for twisted Frobenius sums of random linear codes over $\mathbb{F}_q$ in Section 6.2 is explicitly modeled as a `Prop` hypothesis (`TwistedFrobeniusHeuristic`) rather than assumed as an axiom.

## Module Map

- `Papers/arxiv_2107_01610.lean`: Root umbrella module exporting all four submodules.
- [`Papers/arxiv_2107_01610/RankMetricGabidulin.lean`](Papers/arxiv_2107_01610/RankMetricGabidulin.lean): Section 2 — rank metric, Singleton bound, MRD $\implies$ MDS, Gabidulin codes, unique decoding, and duals.
- [`Papers/arxiv_2107_01610/ExpandedGabidulin.lean`](Papers/arxiv_2107_01610/ExpandedGabidulin.lean): Section 3 — $\phi_{\mathcal{B}}$, $\Phi_{\mathcal{B}}$, trace dual basis, expanded Gabidulin codes, normal generator/parity-check matrices, minimum Hamming distance bounds, and decoding reduction.
- [`Papers/arxiv_2107_01610/HardProblemsAndProposals.lean`](Papers/arxiv_2107_01610/HardProblemsAndProposals.lean): Sections 4–5 — RSD, Gaussian-binomial containment probability, MinRank, Proposals I & II, block rank bound, and decryption correctness.
- [`Papers/arxiv_2107_01610/SecurityAndDistinguisher.lean`](Papers/arxiv_2107_01610/SecurityAndDistinguisher.lean): Sections 6–7 — Frobenius sum bounds, twisted Frobenius distinguisher, MinRank security reductions, key sizes, rates, and Tables 2 & 4 parameter checks.

## Source & Attribution

- **Title**: Two Public-Key Cryptosystems Based on Expanded Gabidulin Codes
- **Authors / Creators**: Wenshuo Guo, Fang-Wei Fu
- **Source**: `arXiv:2107.01610v1` (<https://arxiv.org/abs/2107.01610>)
- **Copyright**: Copyright © 2021 Wenshuo Guo, Fang-Wei Fu
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind in accordance with CC BY 4.0 Section 5 (<https://creativecommons.org/licenses/by/4.0/legalcode#s5>).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation constitute an AI-generated adapted work translating the definitions, theorems, and proofs of `arXiv:2107.01610v1` into formal Lean 4 code.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or licensors is implied.
