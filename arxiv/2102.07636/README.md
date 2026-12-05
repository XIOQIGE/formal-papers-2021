# Formalized Haar Measure (`arXiv:2102.07636v1`)

## Source & Attribution

- **Title**: *Formalized Haar Measure*
- **Author(s)**: Floris van Doorn
- **Copyright**: `\Copyright{Floris van Doorn}` (Copyright © 2021 Floris van Doorn)
- **Source**: https://arxiv.org/abs/2102.07636 (`arXiv:2102.07636v1`); arXiv cs.LO / math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Scope

This directory contains a formalization of `arXiv:2102.07636v1` in Lean 4, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live in
`namespace Papers.arxiv_2102_07636` and are exported through `Papers/arxiv_2102_07636.lean`.

The formalization covers all sections of the paper:

1. **Topological, Algebraic, and Measure-Theoretic Preliminaries (Sections 2–3)**:
   Hausdorff separation, filter compactness and its equivalence with finite open subcovers,
   locally compact spaces, second-countable topologies, Cauchy-filter completeness, topological
   groups, infinite series via directed finite partial sums, normed spaces over $\mathbb{R}$,
   $\sigma$-algebras, outer measures, trimmed measures, pushforward measures, simple functions,
   the lower Lebesgue integral and monotone convergence theorem, Borel $\sigma$-algebras,
   $\mu$-almost-everywhere equivalence classes $X \to_\mu E$, $L^1(X,\mu;E)$, the Bochner integral,
   and the dominated convergence theorem.
2. **Products of Measures, Tonelli's Theorem, and Fubini's Theorem (Section 4)**:
   $\sigma$-finite measures, measurability of pointwise suprema, infima, and limits of measurable
   sequences into $[0,\infty]$ and metric spaces (Lemma 1), measurability of slice measures
   $x \mapsto \nu(A_x)$, construction and coordinate-swap symmetry of the product measure
   $\mu \times \nu$, Tonelli's theorem for the lower Lebesgue integral on product spaces
   (Theorem 2), and Fubini's theorem for the Bochner integral into Banach spaces (Theorem 3),
   including measurability of slice integrals, the slice-integrability characterization, and
   iterated integral equalities.
3. **Existence and Properties of the Haar Measure (Section 5)**:
   Left-invariant and regular measures, the covering index $(K : V)$ (`index`) and weighted
   pre-Haar ratio $h_U(K) = (K : U)/(K_0 : U)$ (`prehaar`) with its algebraic and subadditivity
   properties (Lemma 4), compactness of the Tychonoff product space $\prod_K [0, (K : K_0)]$
   (`haarProduct`), nonemptiness of the intersection of neighborhood closures
   (`nonempty_Inter_cl_prehaar`), the compact content $h = \mathrm{chaar}\; K_0$ (Lemma 5),
   extension via inner content (`innerContent`) and outer measure (`haarOuterMeasure`) to the
   normalized left Haar measure `haarMeasure` (Theorem 6), positivity of nonzero left-invariant
   regular measures on nonempty open sets and nonzero nonnegative continuous functions (Theorem 7),
   and the involutive inversion map $\mu \mapsto \check{\mu}$ (`invMeasure`) yielding right Haar
   measures (Theorem 8).
4. **Uniqueness of the Haar Measure and Finitary Product Integrals (Sections 6–7)**:
   Coincidence of the product and Borel $\sigma$-algebras on $G \times G$ and $\sigma$-finiteness
   of regular measures on second-countable locally compact groups, measure preservation of
   $\mu \times \nu$ under $S(x,y) = (x,xy)$ (`shearS`) and $T(x,y) = (yx, x^{-1})$ (`shearT`)
   (Lemma 9), positivity and measurability of right translations $x \mapsto \mu(Ax)$ (Lemma 10),
   Halmos's integral reciprocity identity (Lemma 11), uniqueness of left-invariant regular and
   $\sigma$-finite measures up to a scalar multiple of the Haar measure (Theorem 12), finitary
   product measures (`measurePi`), marginal integration over a finite subset of coordinates
   (`lintegrateAway` and `integrateAway`) together with Fubini's theorem for disjoint coordinate
   unions (`lintegrateAway_union` and `integrateAway_union`, with the standard slice
   Bochner-integrability hypothesis made explicit beyond the abbreviated display snippet in
   Section 7), and concrete intended-domain witnesses on `Circle` (`circle_haarMeasure_witness`)
   and the non-abelian group `Equiv.Perm (Fin 3)` (`permFin3_nonabelian_haar_witness`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2 (`section:preliminaries`, `section:math-preliminaries`) | `Papers/arxiv_2102_07636/PreliminariesAndIntegration.lean` | `t2_separation`, `isCompact_iff_filter`, `isCompact_iff_finite_subcover`, `exists_compact_nhds`, `exists_countable_basis`, `complete_cauchy`, `continuous_mul_pair`, `continuous_inv_map`, `hasSum_iff_tendsto`, `dist_eq_norm_sub`, `norm_smul_eq` |
| Section 3 (`section:measure-theory`) | `Papers/arxiv_2102_07636/PreliminariesAndIntegration.lean` | `measurable_iff_preimage`, `measure_iUnion_disjoint`, `measure_ext_of_measurableSet`, `pushforwardMeasure`, `simpleFunc_lintegral_eq_sum`, `lintegral_supr`, `aeEq_iff_measure_ne_zero`, `integrable_iff_aemeasurable_and_lintegral_lt_top`, `L1_norm_eq_lintegral`, `simpleFunc_integral_eq_sum`, `lintegral_ofReal_eq_ofReal_integral`, `tendsto_integral_of_dominated_convergence` |
| Section 4, Lemma 1 (`lem:measurable-limit`) | `Papers/arxiv_2102_07636/ProductMeasures.lean` | `measurable_iSup_ennreal`, `measurable_iInf_ennreal`, `measurable_iSup_and_iInf_ennreal`, `measurable_of_tendsto_ennreal_nat`, `measurable_of_tendsto_metric_nat` |
| Section 4, Eq. (1) & product measure (`eq:prod-def`) | `Papers/arxiv_2102_07636/ProductMeasures.lean` | `prodSliceLeft`, `prodSliceRight`, `measurable_measure_prod_mk_left`, `prod_apply_prodMk`, `prod_apply_sliceLeft`, `prod_rect_eq_mul`, `prod_sigmaFinite`, `map_swap_prod`, `prod_apply_sliceRight` |
| Section 4, Theorem 2 (`thm:tonelli`) | `Papers/arxiv_2102_07636/ProductMeasures.lean` | `lintegralSlice`, `lintegralSliceSymm`, `measurable_lintegralSlice`, `tonelli_lintegral_prod`, `tonelli_lintegral_prod_symm`, `tonelli_lintegral_swap`, `tonelli_theorem`, `ennreal_measurable_induction` |
| Section 4, Theorem 3 & Eq. (2) (`thm:fubini`, `eq:fubini`) | `Papers/arxiv_2102_07636/ProductMeasures.lean` | `integralSlice`, `integralSliceSymm`, `measurable_integralSlice`, `aemeasurable_integralSlice`, `fubini_integrable_iff`, `fubini_integrable_iff_symm`, `fubini_integral_prod`, `fubini_integral_prod_symm`, `fubini_integral_swap`, `fubini_theorem`, `integrable_induction` |
| Section 5, Lemma 4 (`lem:prehaar-properties`) | `Papers/arxiv_2102_07636/HaarExistence.lean` | `index`, `prehaar`, `translateCompact`, `index_le_mul`, `prehaar_nonneg`, `prehaar_le_index`, `prehaar_self`, `prehaar_translate`, `prehaar_mono`, `prehaar_sup_le`, `prehaar_sup_eq` |
| Section 5, Lemma 5 (`lem:chaar-properties`) | `Papers/arxiv_2102_07636/HaarExistence.lean` | `haarProduct`, `clPrehaar`, `nonempty_Inter_cl_prehaar`, `chaar`, `chaar_nonneg`, `chaar_empty`, `chaar_self`, `chaar_translate`, `chaar_mono`, `chaar_sup_le`, `chaar_sup_eq` |
| Section 5, Theorems 6–8 (`thm:haar-measure`, `thm:regular-measure`, `thm:inv-measure`) | `Papers/arxiv_2102_07636/HaarExistence.lean` | `innerContent`, `haarOuterMeasure`, `haarMeasure`, `haarMeasure_isMulLeftInvariant`, `haarMeasure_regular`, `haarMeasure_self`, `haarMeasure_isLeftInvariant_regular_and_normalized`, `regular_leftInvariant_measure_pos_of_isOpen`, `regular_leftInvariant_lintegral_pos_of_continuous`, `invMeasure`, `invMeasure_involutive`, `isMulRightInvariant_invMeasure_iff`, `regular_invMeasure_iff`, `invMeasure_haarMeasure_isRightHaar` |
| Section 6, Lemmas 9–11 & Theorem 12 (`lem:measure-preserving`, `lem:right-translations`, `lem:left-invariant-lemma`, `thm:haar-unique`) | `Papers/arxiv_2102_07636/HaarUniqueness.lean` | `shearS`, `shearT`, `shearS_and_shearT_preserve_prod_regular`, `measure_inv_pos_of_pos`, `measure_mul_right_singleton_pos`, `measurable_measure_mul_right_singleton`, `left_invariant_lintegral_div_measure`, `haar_unique_of_regular`, `haar_unique_of_regular_eq_one`, `haar_measure_unique`, `circle_haarMeasure_witness`, `permFin3_nonabelian_haar_witness` |
| Section 7 (`section:conclusion`) | `Papers/arxiv_2102_07636/HaarUniqueness.lean` | `measurePi`, `lintegrateAway`, `lintegrateAway_union`, `integrateAway`, `integrateAway_union` |
