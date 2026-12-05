# Formalization of `arXiv:2112.00792`

Lean 4 (`v4.36.0`) formalization of **Robert Andrews and Michael A. Forbes**,
*Ideals, Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals*.

## Source & Attribution

- **Title**: *Ideals, Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals*
- **Author(s)**: Robert Andrews, Michael A. Forbes
- **Copyright**: Copyright © 2021 Robert Andrews, Michael A. Forbes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.00792 (`arXiv:2112.00792`); DOI: https://doi.org/10.1145/3519935.3520025; Published (cs.CC, DOI 10.1145/3519935.3520025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The root barrel [`Papers/arxiv_2112_00792.lean`](Papers/arxiv_2112_00792/Umbrella.lean) re-exports 42 modular
files under `Papers/arxiv_2112_00792/` in `namespace Papers.arxiv_2112_00792`, plus concrete
intended-domain non-vacuity witnesses:

| Paper Section | Modules | Highlights |
| --- | --- | --- |
| §2 Preliminaries (Border Complexity, Matrix Rank, Generators, Condensers, Straightening, Newton Degeneration, Partial Derivatives, IPS) | `Border`, `MatrixRank`, `Laplace`, `BidetDefs`, `TwoRowStraightening`, `Straightening`, `DeterminantalIdeal`, `Pfaffian`, `PfaffianMatching`, `PfaffianBlockProd`, `TwoRowPfaffianLHS`, `TwoRowPfaffianRHS`, `TwoRowPfaffian`, `PfaffianStraightening`, `NewtonDegeneration`, `PartialDerivatives`, `IPSGadgets` | Border semicontinuity, oracle approximation lifting, matrix generator, Vandermonde rank condensers, straightening laws for bideterminants and Pfaffians over `ℤ`, multiple Newton degeneration, Hasse derivative identities, FSTW lemma |
| §3 Hardness of Determinantal Ideals | `SubOperators`, `ElementaryTransforms`, `RowColTransform`, `BideterminantReduction`, `LayeredABP`, `DetIMMABP`, `DeterminantalHardness` | `S`-operators, row/column transforms, reduction to a single canonical bideterminant, border projections from any nonzero `f ∈ I^det_{n,m,r}` to ABPs, `det_t`, and `IMM_{w,d}` |
| §4 Hardness of Pfaffian Ideals | `PfaffianCongruence`, `PfaffianTransform`, `PfaffianIdeal`, `FastRectMatMul`, `PfaffianClowBasics`, `PfaffianClows`, `PfaffianSimpleMatchings`, `PfaffianSimpleClows`, `PfaffianABP`, `PfaffianHardness` | Congruence transforms, sparsification of Pfaffian ideals, Mahajan–Subramanya–Vinay clow ABP for the Pfaffian, border projections from any nonzero `f ∈ I^Pf_{n,2r}` to ABPs and `Pf_{2t}` |
| §5 Partial Derivatives in Determinantal Ideals | `BidetPartials`, `DeterminantalPartials` | Exponential lower bound `dim ⟨∂^{=k} f⟩ ≥ (r / (e k))^k` for every nonzero `f ∈ I^det_{n,m,r}` |
| §6 Hardness vs. Randomness I: Low-Depth Circuits | `BorderLST`, `CircuitCompose`, `LowDepthDetLB`, `LowDepthPIT` | Robust border version of Limaye–Srinivasan–Tavenas (LST), super-polynomial low-depth border circuit lower bounds for determinantal ideals, and sub-exponential-size hitting set generators for low-depth circuits |
| §7 Hardness vs. Randomness II: Formulas | `FormulaPIT` | Conditional super-polynomial formula lower bounds for determinantal ideals and bootstrapped hitting set generators for formulas |
| §8 Lower & Upper Bounds for IPS | `IPSGadgets`, `IPS` | General FSTW lemma, corrected two-sided rank-condenser determinant characterization, conditional & unconditional low-depth border circuit IPS lower bounds, conditional border formula IPS lower bounds, and depth-3 determinant-oracle IPS upper bound |

## Theorem Mapping

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2112_00792`) | Module |
| --- | --- | --- |
| Lemma 2.2 | `semicontinuity` | `Border.lean` |
| Lemma 2.3 | `exact_to_approx_oracle` | `Border.lean` |
| Lemma 2.6 | `seed_length_lower_bound` | `MatrixRank.lean` |
| Construction 2.8 / Lemma 2.9 | `matrixGenerator`, `matrixGenerator_surjective_rank_le`, `matrixGeneratorFormula` | `MatrixRank.lean` |
| Lemma 2.10 | `aeval_matrixGenerator_eq_zero_iff` | `DeterminantalIdeal.lean` |
| Definition 2.11 / Lemma 2.12 | `IsWeakLosslessRankCondenser`, `vandermondeCondenser`, `rank_condenser_construction` | `MatrixRank.lean` |
| Lemma 2.15 (§2.4, unnumbered) | `hasseDeriv_totalDegree_le`, `hasseDeriv_totalDegree_eq_of_isHomogeneous`, `hasseDeriv_totalDegree_nonhom_counterexample` | `PartialDerivatives.lean` |
| Lemma 2.16 | `hasseDeriv_bihomogeneous` | `PartialDerivatives.lean` |
| Lemma 2.17, Lemma 2.18, Lemma 2.20 | `hasseDeriv_comm`, `hasseDeriv_single_mul`, `hasseDeriv_linear_transform` | `PartialDerivatives.lean` |
| Theorem 2.25, Corollary 2.26 | `straightening_span_int`, `straightening_span`, `determinantalIdeal_width` | `Straightening.lean`, `DeterminantalIdeal.lean` |
| Lemma 2.27, Lemma 2.28 | `pfaffian_congruence`, `pfaffian_block_skew` | `Pfaffian.lean`, `PfaffianBlockProd.lean` |
| Theorem 2.30, Corollary 2.31 | `pfaffian_straightening_span_int`, `pfaffian_straightening_span`, `pfaffianIdeal_width` | `PfaffianStraightening.lean`, `PfaffianIdeal.lean` |
| Lemma 2.34, Theorem 2.35 | `leadingMonomial_mul`, `robbiano_weight_order` | `NewtonDegeneration.lean` |
| Lemma 2.37, Lemma 2.38, Lemma 2.39 | `single_newton_degeneration`, `multiple_newton_degeneration`, `approximate_leadingCoeff` | `NewtonDegeneration.lean` |
| Definition (§2.8), Lemma 2.41 | `IsIPSCertificate`, `IsIPSRefutation`, `fstw_lemma` | `IPSGadgets.lean` |
| Lemma 3.1, Claim 3.2, Lemma 3.3 | `tabSub_isConjSemistandard`, `tabSub_chain_prop`, `compositeSub_eq_revCanon` | `SubOperators.lean` |
| Lemma 3.4 | `row_transform_leadingCoeff`, `col_transform_leadingCoeff`, `row_col_transform` | `RowColTransform.lean` |
| Proposition 3.5 | `reduction_to_single_bideterminant` | `BideterminantReduction.lean` |
| Lemma 3.6, Lemma 3.7 | `LayeredABP.abp_to_det`, `LayeredABP.hom` | `LayeredABP.lean` |
| Theorem 3.8, Corollary 3.9, Corollary 3.10 | `proj_to_small_abp`, `proj_to_det`, `proj_to_imm` | `DeterminantalHardness.lean` |
| Lemma 4.1, Proposition 4.2 | `pfaffian_row_transform_top_coeff`, `sparsify_pfaffian` | `PfaffianTransform.lean`, `PfaffianIdeal.lean` |
| Lemma 4.3 | `subpfaff_to_subdet` | `PfaffianHardness.lean` |
| Theorem 4.4, Corollary 4.5 | `pfaff_to_small_abp`, `proj_to_pfaff` | `PfaffianHardness.lean` |
| Lemma 5.1, Lemma 5.2 | `bidet_single_partial`, `bidet_nonzero_partials` | `BidetPartials.lean` |
| Proposition 5.3, Theorem 5.4 | `bidet_partial_dim`, `determinantalIdeal_partial_dim_lb` | `DeterminantalPartials.lean` |
| Lemma 6.1, Lemma 6.2, Lemma 6.3, Lemma 6.4, Corollary 6.5 | `relrk_ub`, `proj_to_Pw_border`, `robust_sm_imm_lb`, `set_multilinearization_border`, `lst_border_lb_formula`, `lst_border_lb_circuit` | `BorderLST.lean` |
| Lemma 6.6 | `const_depth_det_ideal_lb_formula`, `const_depth_det_ideal_lb_circuit` | `LowDepthDetLB.lean` |
| Lemma 6.7 | `small_depth_matrix_generator` | `LowDepthDetLB.lean` |
| Theorem 6.8 | `small_depth_hsg` | `LowDepthPIT.lean` |
| Lemma 7.1 | `formula_matrix_generator`, `homFormula_matrix_generator` | `FormulaPIT.lean` |
| Proposition 7.2 | `formula_recursion_superpoly_lb`, `homFormula_recursion_superpoly_lb` | `FormulaPIT.lean` |
| Theorem 7.3 | `formula_hardness_randomness` | `FormulaPIT.lean` |
| §8 Lemma (general FSTW) | `general_fstw` | `IPSGadgets.lean` |
| Lemma 8.2 | `rankCondenser_determinant_twoSided` (corrected two-sided form) | `IPS.lean` |
| §8 Theorem (VAC⁰ IPS LB), Corollary 8.4 | `ips_vac0_lb`, `ips_vac0_lb_unconditional` | `IPS.lean` |
| Theorem 8.6 | `ips_vf_lb` | `IPS.lean` |
| §8 Proposition (IPS UB) | `ips_ub` | `IPS.lean` |

## Upstream Dependencies Reused

- **Mathlib**: `MvPolynomial`, `PowerSeries`, `HahnSeries` (`LaurentSeries`), `Matrix.det`,
  `Matrix.rank`, `Ideal`, `Equiv.Perm`, `Finset`, `Real.rpow`, `Real.exp`, `Nat.log`.
- **Cslib**: `Cslib.Circuits` (`Circuit`, `Formula`, `Program`, `Line`, `Wire`, `Signature`,
  `Interpretation`, `depthWith`, `toCircuit`, `comp`, `append`, `pi`) and
  `Cslib.Circuits.Arithmetic` (`SPCircuit`, `SPFormula`, `SigmaPiOp`, `sigmaPiSignature`).
- **CslibFrontier**: `CslibFrontier.Algebraic.BorderComplexity` (`Approximates`,
  `PowerSeriesApproximates`, `OrderGe`, `DepthThreeOracleCircuit`),
  `CslibFrontier.Algebraic.IteratedMatrixMultiplication` (`imm`),
  `CslibFrontier.Algebraic.Determinant` (`genericMatrix`),
  `CslibFrontier.Algebraic.LimayeSrinivasanTavenas` (LST set-multilinear lower-bound primitives),
  `CslibFrontier.Algebraic.HittingSet` (`IsHittingSetGenerator`).

## Formalization Notes

During formalization we noticed four small technical subtleties in the source preprint; each is
addressed cleanly with both a compiling witness (where applicable) and the exact repaired statement
used downstream:

1. **One-sided vs. two-sided rank condenser determinant characterization (§8, Lemma 8.2)**:
   The preprint states that for a weak `(r, L)`-lossless rank condenser `ℰ ⊆ F^{r × n}` of size
   `|ℰ| ≥ 2L + 1`, `rank(M) < r` if and only if `det_r(E M Eᵀ) = 0` for all `E ∈ ℰ`. The reverse
   implication does not hold in general when `M` is skew-symmetric (for instance,
   `M = ![![0, 1], ![-1, 0]]` over `ℚ` with `r = 1`, `L = 1`, and
   `ℰ = {![![1, 1]], ![![1, 2]], ![![1, 3]]}` has `rank(M) = 2 ≥ 1`, yet `E M Eᵀ = 0` for every
   `E ∈ ℰ`; formalized as `rankCondenser_determinant_oneSided_counterexample` in `IPS.lean`). The
   reason is that in the proof step `rank(EA) = r ∧ rank(EB) = r ⇒ rank(E A Bᵀ Eᵀ) = r`, the
   factors `EA, EB ∈ F^{r × t}` are rectangular when `t = rank(M) > r`. Replacing the diagonal
   family `{(E, E) | E ∈ ℰ}` with the two-sided product family `{(A, B) | A, B ∈ ℰ}` restores the
   exact equivalence `rank(M) < r ↔ ∀ A ∈ ℰ, ∀ B ∈ ℰ, det_r(A M Bᵀ) = 0` unconditionally over every
   field whenever `|ℰ| ≥ L + 1` (`rankCondenser_determinant_twoSided`), preserves polynomial system
   size (`(|ℰ|)^2 + 3n^2`), and yields a genuinely unsatisfiable IPS instance
   (`ipsTwoSidedSystem_unsatisfiable`). Our conditional IPS lower bounds (`ips_vac0_lb`, `ips_vf_lb`)
   are stated for arbitrary families of pairs `E : Fin m → F^{r × n} × F^{r × n}`, covering both the
   diagonal family and the provably unsatisfiable two-sided family.

2. **Sign in the Pfaffian congruence transform (§4, Lemma 4.1)**: In the congruence transformation
   of a canonical Pfaffian monomial by an elementary matrix, the top coefficient with respect to the
   transformation variable can be `-1` rather than `+1` depending on index parity
   (`pfaffian_row_transform_sign_counterexample` in `PfaffianTransform.lean`). Since `±1` is always
   a unit in every commutative ring, `pfaffian_row_transform_top_coeff` tracks the exact unit sign
   and all downstream theorems (`sparsify_pfaffian`, `pfaff_to_small_abp`, `proj_to_pfaff`) hold
   verbatim.

3. **Total degree of Hasse derivatives on non-homogeneous polynomials (§2.4, unnumbered Lemma 2.15)**:
   Applying a nonzero order-`k` Hasse derivative lowers total degree by *at least* `k`
   (`hasseDeriv_totalDegree_le`), with exact equality `deg(∂^e f) = deg(f) - |e|` holding for
   homogeneous polynomials (`hasseDeriv_totalDegree_eq_of_isHomogeneous`), whereas non-homogeneous
   polynomials can drop degree strictly (witnessed by `hasseDeriv_totalDegree_nonhom_counterexample`
   in `PartialDerivatives.lean`). All downstream uses in Section 5 apply the lemma to
   bihomogeneous bideterminants (and Lemma 2.16 corresponds to `hasseDeriv_bihomogeneous`), where
   exact equality holds.

4. **Sign in the bideterminant row/column transform (§3.1, Lemma 3.4)**: In Lemma 3.4, applying a
   sequence of elementary row or column transformations to a canonical bideterminant `(K_σ | K_τ)`
   can introduce a `±1` unit sign factor `compositeSign` in the leading coefficient with respect to
   the transformation variables, rather than always `+1`. Our formalization
   (`row_transform_leadingCoeff`, `col_transform_leadingCoeff`, and `row_col_transform` in
   `RowColTransform.lean`) explicitly tracks this `±1` `compositeSign` unit factor; since `±1` is
   a unit in every commutative ring, all downstream results (`reduction_to_single_bideterminant`,
   `proj_to_small_abp`, `proj_to_det`, `proj_to_imm`) hold verbatim.
