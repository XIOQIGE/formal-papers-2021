# The $\mathfrak{gl}_2$-Skein Module of Lens Spaces via the Torus and Solid Torus

## Formalization Notes

The following two statement discrepancies were identified in the compiled LaTeX source of Hoang-An Nguyen, *The $\mathfrak{gl}_2$-Skein Module of Lens Spaces via the Torus and Solid Torus* (`arXiv:2110.14618`, `main.tex`). In both cases, a compiling counterexample on the canonical carriers and a sharp amended statement are formalized in `Papers/arxiv_2110_14618/`.

### 1. Missing Leading Scalar Factor in the Second Part of Lemma ``

- **Source location**: `main.tex`, lines 1785–1790 (Lemma ``, second displayed equation).
- **Statement in source**: For arbitrary $m, n \in \mathbb{Z}$, the second part of Lemma `` asserts
  $$(m) = x_{m,n} + \sum a'_{kl} (k) * \wedge^{(l)}$$
  with leading coefficient $1$ on $x_{m,n}$ and $k$ strictly bounded between $-m$ and $m$.
- **Note**: In $G_t(S^1 \times \mathbb{D})$ over $\mathbb{C}(t)$, the leading coefficient of $(m)$ in $x_{m,n}$ is $t^n$ for $m > 0$, $t^{-n}$ for $m < 0$, and $t^n + t^{-n}$ for $m = 0$. Isolating $(m)$ therefore requires rescaling $x_{m,n}$ by the inverse of this nonzero scalar ($t^{-n}$, $t^n$, or $(t^n + t^{-n})^{-1}$ respectively). Downstream Lemma `` (`main.tex:1493`) already includes this scalar factor $c \in \mathbb{C}(t)$.
- **Counterexample**: At $m = 1, n = 1$ over $\mathbb{C}(t)$, one has $x_{1,1} = t \cdot (1)$, so $(1) - x_{1,1} = (1 - t)(1)$ has nonzero $(1, 0)$-monomial coefficient $1 - t \neq 0$, whereas every linear combination of $(k) * \wedge^{(l)}$ with $-1 < k < 1$ is supported on core degree $0$. Formalized in `Papers.arxiv_2110_14618.highest_power_part2_unscaled_counterexample` and `Papers.arxiv_2110_14618.highest_power_part2_unscaled_finset_counterexample` (`Papers/arxiv_2110_14618/CoreExpansion.lean`).
- **Formalization**: Formalized with the exact scalar factor in `Papers.arxiv_2110_14618.core_eq_scaled_projX_add_lower` (over any commutative ring $R$ with $t \in R^\times$ for $m \neq 0$) and `Papers.arxiv_2110_14618.core_eq_scaled_projX_add_lower_ratFunc` / `core_eq_scaled_projX_add_finset_ratFunc` (for all $m, n \in \mathbb{Z}$ over $\mathbb{C}(t)$).

### 2. Sign Restriction on Solid-Torus Core Multiplication `(n) * (m) = (n + m)`

- **Source location**: `main.tex`, lines 810–816 (Equation ``, first displayed identity).
- **Statement in source**: In $G_t(S^1 \times \mathbb{D})$, the first relation of `` states $(n) * (m) = (n + m)$ without restricting the signs of $n, m \in \mathbb{Z}$, alongside Lemma `` (`main.tex:823`), which states $(n) * \wedge^{(-n)} = (-n)$ for all $n \in \mathbb{Z}$.
- **Note**: In $G_t(S^1 \times \mathbb{D}) \cong R[u, w, w^{-1}]$, parallel-cabled positively oriented cores satisfy $(n) = u^n$ for $n \ge 0$ and negatively oriented cores satisfy $(-n) = u^n w^{-n}$ for $n \ge 0$ by ``. Consequently, $(n) * (m) = (n + m)$ holds whenever $n$ and $m$ have the same sign ($0 \le nm$), but fails for opposite signs: in particular $(1) * (-1) = (1) * ((1) * \wedge^{(-1)}) = (2) * \wedge^{(-1)} \neq (0) = 1$.
- **Counterexample**: Formalized over $\mathbb{C}(t)$ in `Papers.arxiv_2110_14618.solid_torus_opposite_sign_mul_counterexample` (`Papers/arxiv_2110_14618/CoreExpansion.lean`) and over any nontrivial commutative ring in `KnotTheory.GL2SolidTorusSkein.core_one_mul_core_neg_one_ne_one` (`PaperLib/KnotTheory/TorusSkein/GL2SolidTorus.lean`).
- **Formalization**: Formalized with the sign-consistency hypothesis $0 \le mn$ in `Papers.arxiv_2110_14618.solid_torus_core_mul_of_mul_nonneg` (`Papers/arxiv_2110_14618/Action.lean`) and `KnotTheory.GL2SolidTorusSkein.core_mul_core_of_mul_nonneg`.

## Source & Attribution

- **Title**: *The $\mathfrak{gl}_2$-Skein Module of Lens Spaces via the Torus and Solid Torus*
- **Author(s)**: Hoang-An Nguyen
- **Copyright**: Copyright © 2021 Hoang-An Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.14618 (`arXiv:2110.14618`); arXiv math.GT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Hoang-An Nguyen's preprint `arXiv:2110.14618`, proving all main results and intermediate lemmas under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms.

### Mathematical Scope

- The torus skein algebra $G_t(\mathbb{T})$ is realized via the Queffelec–Wedrich presentation on its canonical $T$-basis (`KnotTheory.GL2TorusSkein`), and the solid torus skein algebra $G_t(S^1 \times \mathbb{D})$ is realized as the commutative $R$-algebra $R[u, w, w^{-1}]$ (`KnotTheory.GL2SolidTorusSkein`) with its canonical left $G_t(\mathbb{T})$-module action constructed via the two-variable $\mathfrak{gl}_2$ quantum-torus Laurent module and Weyl denominator embedding/retraction.
- Following the paper's tensor-product formulation, the lens-space skein module $G_t(L(p, q))$ is realized as the balanced tensor product $G_t(S^1 \times \mathbb{D}) \otimes_{G_t(\mathbb{T})} G_t(S^1 \times \mathbb{D})$ (`Papers.arxiv_2110_14618.GL2LensSkein`) built on `TauCeti.BalancedTensorProduct`, with the orientation-reversing gluing matrix $\begin{pmatrix} a & p \\ b & q \end{pmatrix}$ ($\det = -1$) linked explicitly to `TauCeti.LensSpace`, `TauCeti.LensSpace.heegaardSplitting`, and `TauCeti.unknotLensSpaceDehnFilling`.
- Background 3-manifold diagrammatic web-isotopy results cited from Przytycki and Queffelec–Wedrich (3-handle and 2-handle attachment presentations of $G_t(M)$) enter as the algebraic handle-slide quotient presentations consumed by McLendon's Heegaard tensor-product theorem (`mclendon_heegaard_tensor_presentation`); all algebraic proofs in Sections 2–5 are formalized in full generality over any commutative ring $R$ with a unit $t \in R^\times$ and explicitly specialized to $\mathbb{C}(t) = \mathrm{RatFunc}\,\mathbb{C}$.
- Two statement discrepancies in the source preprint are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2110_14618.lean`](Papers/arxiv_2110_14618/): Top-level entry module exporting the full formalization.
- [`Papers/arxiv_2110_14618/Defs.lean`](Papers/arxiv_2110_14618/Defs.lean): Projection elements `projX` ($x_{m,n}$) and `projY` ($y_{r,s}$), `gluingMatrix`, `GL2LensSkein`, pure tensors `lensTmul` with balancing law, target spanning submodules `spanTildeV` ($\tilde{V}$) and `spanV` ($V$), and the canonical parameter `ratFuncT` ($t \in \mathbb{C}(t)^\times$).
- [`Papers/arxiv_2110_14618/Action.lean`](Papers/arxiv_2110_14618/Action.lean): Sections 2.2–2.3 and Section 3 — projection action (`projection_action`), Queffelec–Wedrich $T$-basis and presentation relations, solid-torus relations, projection formulas (`projY_eq`, `projX_zero_left`, `projX_one_left`, `projX_neg_one_left`, `projX_rec`), longitudinal multiplication (`longitudinal_smul_eq_proj_mul`), and the main solid-torus action theorem (`torus_action_solid_torus`).
- [`Papers/arxiv_2110_14618/Heegaard.lean`](Papers/arxiv_2110_14618/Heegaard.lean): Section 4 and Section 5.2 — Bourbaki's quotient-tensor isomorphism (`bourbaki_quotient_tensor`), McLendon's Heegaard tensor-product theorem (`mclendon_heegaard_tensor_presentation`), topological bridge to `TauCeti.LensSpace` (`lensSpace_dehnFilling_of_gluingMatrix`), pulling formulas (`pull_x`, `pull_y`), balancing equations (`balance_curve`, `balance_wedge`, `balance_one_projX`, `balance_one_projY`, `balance_one_projX_mul_projY_left`, `balance_one_projX_mul_projY_right`), infinite spanning set (`span_core_wedge_tmul_one_eq_top`), and reduction lemmas (`reducing_ab_curve`, `reducing_ab_wedge`, `razvan_numbers`, `reduce_projY_in_lens`, `frohman_gelca_adj`).
- [`Papers/arxiv_2110_14618/CoreExpansion.lean`](Papers/arxiv_2110_14618/CoreExpansion.lean): Section 5.3 and formalization notes disproofs — gluing-matrix coprimality (`gluing_coprime_linear_comb`), bounded core-degree filtrations (`coreDegreeLe`, `coreDegreeLt`), highest-power expansion (`projX_mem_coreDegreeLe`, `projX_eq_finset_sum`), repaired leading-term isolation (`core_eq_scaled_projX_add_lower`, `core_eq_scaled_projX_add_lower_ratFunc`), and compiling counterexamples (`highest_power_part2_unscaled_counterexample`, `solid_torus_opposite_sign_mul_counterexample`).
- [`Papers/arxiv_2110_14618/Spanning.lean`](Papers/arxiv_2110_14618/Spanning.lean): Section 5 and main lens-space theorem — `main_lemma`, `lemma_lexpression` / `lemma_lexpression_ratFunc`, finite spanning theorems `lens_skein_span_eq_top` and `lens_skein_span_eq_top_ratFunc`, explicit spanning finset `lensSpanningFinset` of cardinality at most $(\lfloor p/2 \rfloor + 1)(2\lfloor p/2 \rfloor + 1)$ (`card_lensSpanningFinset_le`), finite-dimensionality and dimension bound over $\mathbb{C}(t)$ (`lens_skein_finite_ratFunc`, `lens_skein_finrank_le_ratFunc`), and a concrete instantiation on $L(5, 2)$ (`lens_5_2_finrank_le`, `lens_5_2_dehnFilling`).

## Reusable Library Extensions

The formalization also adds three general, paper-independent modules to `PaperLib/`:

- `PaperLib.LinearAlgebra.TensorProduct.BalancedQuotient`: quotient isomorphisms for `TauCeti.BalancedTensorProduct` (Bourbaki's quotient-tensor theorem and regular-bimodule presentations).
- `PaperLib.KnotTheory.TorusSkein.GL2Algebra`: the Queffelec–Wedrich $\mathfrak{gl}_2$-skein algebra $G_t(\mathbb{T})$ on its $T$-basis, universal property, $\mathrm{SL}_2(\mathbb{Z})$ automorphisms, and $\det = -1$ anti-automorphisms.
- `PaperLib.KnotTheory.TorusSkein.GL2SolidTorus`: the solid-torus $\mathfrak{gl}_2$-skein algebra $G_t(S^1 \times \mathbb{D})$, two-variable quantum-torus Laurent module, Weyl denominator embedding and retraction, canonical left $G_t(\mathbb{T})$-action, projection map, and orientation-reversing right-module twist.
