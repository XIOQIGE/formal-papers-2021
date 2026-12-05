# Formalization of `arXiv:2102.09661v1`

Formalization in Lean 4 of Oscar Mickelin and Sertac Karaman, *Recovering orthogonal tensors under
arbitrarily strong, but locally correlated, noise* (`arXiv:2102.09661v1`,
`draft.tex`).

All verified statements and proofs in `Papers.arxiv_2102_09661` are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical shared carriers from `Mathlib`,
`TauCeti`, and `PaperLib` (`Matrix.outerProd`, `Matrix.frobeniusInner`, `Matrix.frobeniusNorm`,
`Matrix.IsOrthonormalCols`, `Matrix.stiefelMatrixSet`, `TauCeti.stiefel`, `Matrix.orthogonalGroup`,
`Matrix.specialOrthogonalGroup`, `Matrix.jennrichDecomp`, `Matrix.pinv`, `Matrix.IsLeastSquaresSol`,
and `Matrix.IsPRegularSplitting`). Every sound theorem, assumption, lemma, algorithmic guarantee,
convergence rate, and polynomial operation count in `draft.tex` is formalized. Lemma 4.2 Part 2
(`draft.tex:426-434`) and the lower bound on `n` in Eq. (3.13) (`draft.tex:266`) are refuted under
standard Lean axioms (see [Formalization Notes](#formalization-notes)) and replaced by sharp
dimension-count and rank obstructions (`r ≤ 4b + 1`); accordingly, the downstream lower-bound
expression on `n` in Eq. (3.13) (`draft.tex:266`) is omitted as a positive theorem.

## Formalization Notes

Paper: Oscar Mickelin and Sertac Karaman, *Recovering orthogonal tensors under arbitrarily strong,
but locally correlated, noise*, `arXiv:2102.09661v1` (`draft.tex`).

Compiled mathematical claims in `arXiv:2102.09661v1` that fail under all standing assumptions or
require an implicit well-typedness clarification are recorded below. All disproofs and adjusted
formulations are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
in `Papers.arxiv_2102_09661.Step1CountBounds`, `Papers.arxiv_2102_09661.Step1Sylvester`, and
`Papers.arxiv_2102_09661.Main`.

---

### 1. Lemma 4.2 Part 2 (`draft.tex:426-434`) and Lower Bound on `n` in Eq. (3.13) (`draft.tex:266`)

#### Claim in `arXiv:2102.09661v1`
Lemma 4.2 Part 2 (`draft.tex:426-434`) states that if `m ≥ 5` and either
$$
n \le \max\!\left(12b + 7,\; \frac{93b - 69 + \sqrt{1419b^2 - 2704b + 921}}{10}\right)
\quad \text{or} \quad r \le 4b + 1,
$$
then the Step 1 coupled Sylvester system in Eq. (4.14) has a nontrivial kernel when restricted to
rows outside $\mathcal{I}_{k_i}(2b)$. Eq. (3.13) (`draft.tex:266`) repeats this lower bound on `n`
for the main threshold $\alpha_1 b + \beta_1$.

#### Counterexamples and Obstructions Formalized
1. **Negative radicand at `b = 1`**: At `b = 1`, the expression under the square root evaluates to
   `1419 * 1^2 - 2704 * 1 + 921 = -364 < 0`
   (`Papers.arxiv_2102_09661.lemma_count_part2_radicand_neg_at_one`), so the bound as written is
   undefined in `ℝ` at `b = 1` (`draft.tex:266`, `draft.tex:429`).
2. **Full column rank inside the claimed lower-bound regime (`b = 0, m = 5, n = 6, r = 6`)**:
   At `b = 0, m = 5, n = 6, r = 6`, all standing hypotheses hold (`m ≥ 5`, `sliceIndex 0 i < 6`,
   `r = 6 > 4*0 + 1`, and `n = 6 ≤ 7 = max(12*0 + 7, (93*0 - 69 + sqrt(921))/10)`), yet the Step 1
   coupled Sylvester matrix `sylvesterMatrix 0` has `60` equations and `50` unknowns
   (`eqCount 6 0 5 = 60`, `unkCount 6 0 5 = 50`) and admits a `50 × 50` square submatrix with
   nonzero determinant (`det ≠ 0` modulo `17` on explicit rational orthonormal columns `(A₀, B₀)`
   and integer `C₀`), hence has trivial kernel both at the witness
   (`Papers.arxiv_2102_09661.lemma_count_part2_counterexample_witness`) and generically on
   `StiefelFactorSet 6 6` (`Papers.arxiv_2102_09661.lemma_count_part2_counterexample_generic`).
   Non-vacuity is immediate from the explicit rational orthonormal witness `(A₀, B₀, C₀)` in
   `lemma_count_part2_counterexample_witness` (`A₀ᵀ A₀ = I`, `B₀ᵀ B₀ = I`).

#### Root Cause in Appendix A (`draft.tex:654`, `draft.tex:684`)
Two off-by-one counting errors in Appendix A produce the discrepancy:
1. **`n₁` count (`draft.tex:654`)**: Because $|\mathcal{I}_{k_1}(2b)| = 2b + 1$ rather than
   $2(b + 1) = 2b + 2$, the formula `(n - 2*(b + 1))*(3*b + 2) - b*(b + 1)/2` undercounts the number
   of outer rows by one and therefore omits one outer row (`3b + 2` entries) for all admissible
   `n, b` (not only for `b = 0` or small `n`). At `b = 0, n = 6, m = 5`, the formula gives `8`,
   whereas the exact cardinality of unknown outer-row entries on slice `0` is `10`
   (`Papers.arxiv_2102_09661.erratum_appendix_n1_off_by_one`).
2. **Pairwise equation count (`draft.tex:684`)**: The term $(\hat{n} - 2b)(\hat{n} - 2b + 1)/2$
   uses `+ 1` instead of `- 1` for strict upper-triangular entries `p < q` on the remaining
   $(\hat{n} - 2b)$ indices. At `b = 0, n = 6, m = 5` and pair `(0, 1)` ($\hat{n} = 4$),
   $n_{01} = 0$ and the formula gives `4 * 5 / 2 = 10`, whereas the actual count of independent
   equations is `4 * 3 / 2 = 6` (`Papers.arxiv_2102_09661.erratum_appendix_eq_count_off_by_one`).

#### Adjusted Formulations and Verified Bounds
- **Underdetermined equation-count obstruction**: Whenever `eqCount n b m < unkCount n b m`, every
  Step 1 operator `sylvesterMatrix b M` has a nontrivial kernel
  (`Papers.arxiv_2102_09661.sylvesterMatrix_not_injective_of_eqCount_lt_unkCount`).
- **Sharp rank lower bound (`r ≥ 4b + 2`)**: Whenever `m ≥ 5`, `sliceIndex b i < n`, and
  `r ≤ 4 * b + 1`, the Step 1 operator on any `M i = cpSliceMatrix A B C k_i + X i` (`X i ∈ U(k_i)`)
  has a nontrivial kernel for every `(A, B, C)` (`Papers.arxiv_2102_09661.sylvesterMatrix_not_injective_of_rank_le_corrupted`,
  summarized with the upper thresholds `32*b + 16 = 8*(4b + 2)` and `12*b + 6 = 3*(4b + 2)` in
  `Papers.arxiv_2102_09661.main_bounds_repaired`).
- **Table 1 (`draft.tex:280-292`)**: Using exact combinatorics `unkCountFast_eq` and
  `eqCountFast_eq`, the columns `(b, n) ∈ {(1, 19), (3, 43), (5, 68), (7, 94), (10, 134)}` at
  `m = 7` are verified to satisfy `unkCount ≤ eqCount` (`table1_admissible`) and to be exact minimal
  `n` values (`table1_minimal`).

#### Downstream Impact
Theorem 3.1 (`draft.tex:249-260`), Lemma 4.2 Part 1 (`draft.tex:409-425`), Lemma 4.3
(`draft.tex:490-498`), Lemma 4.4 (`draft.tex:523-525`), and the rank lower bound `r ≥ 4b + 2` do
not depend on the refuted `n`-lower-bound expression and are fully formalized. Only the refuted
`n`-lower-bound expression in Eq. (3.13) (`draft.tex:266`) and its asymptotic in Eq. (3.14)
(`draft.tex:273`) are omitted as positive claims.

---

### 2. Lemma A.1 (`draft.tex:591-608`): Well-Typedness Convention `p = m`

In Appendix A (`draft.tex:592`), Lemma A.1 writes $A_1, A_2, A_3 \in \mathbb{R}^{m \times n}$ and
$Y_1, Y_2, Y_3 \in \mathbb{R}^{n \times p}$, while the equation $A_2 Y_1 = -(A_1 Y_2)^T$ equates an
$m \times p$ matrix with a $p \times m$ matrix, which requires $p = m$ (the only case used in
Appendix A, where $p = m = 4b + 2$). The Lean formalization
(`Papers.arxiv_2102_09661.IsLemmaProofKernel`,
`Papers.arxiv_2102_09661.isGenericOnSpace_lemma_proof`) clarifies this implicit convention by
specializing `p = m` (`Matrix (Fin n) (Fin m) ℝ`).

## Source & Attribution

- **Title**: *Recovering orthogonal tensors under arbitrarily strong, but locally correlated, noise*
- **Author(s)**: Oscar Mickelin, Sertac Karaman
- **Copyright**: Copyright © 2021 Oscar Mickelin, Sertac Karaman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.09661 (`arXiv:2102.09661v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Lemma 4.2 Part 2 (`draft.tex:426-434`, `arXiv:2102.09661v1`) and Eq. (3.13) (`draft.tex:266`, `arXiv:2102.09661v1`)**:
  Refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
  `Papers/arxiv_2102_09661/Step1CountBounds.lean` (see [Formalization Notes](#formalization-notes)):
  `Papers.arxiv_2102_09661.lemma_count_part2_radicand_neg_at_one` (at `b = 1`, the radicand
  `1419 * b^2 - 2704 * b + 921` equals `-364 < 0`);
  `Papers.arxiv_2102_09661.lemma_count_part2_counterexample_witness` and
  `Papers.arxiv_2102_09661.lemma_count_part2_counterexample_generic` (at
  `(b = 0, m = 5, n = 6, r = 6)`, all standing hypotheses hold — `n = 6 ≤ 7 = max(...)` and
  `r = 6 > 4*0 + 1` — yet `sylvesterMatrix 0` has `60` equations, `50` unknowns, and a nonsingular
  `50 × 50` submatrix over `ℚ`/`ℝ`, hence trivial kernel both at an explicit rational orthonormal
  witness and generically on `StiefelFactorSet 6 6`);
  `Papers.arxiv_2102_09661.erratum_appendix_n1_off_by_one` (`draft.tex:654`) and
  `Papers.arxiv_2102_09661.erratum_appendix_eq_count_off_by_one` (`draft.tex:684`) (the Appendix A
  counting off-by-one discrepancies); and the adjusted formulations
  `Papers.arxiv_2102_09661.sylvesterMatrix_not_injective_of_eqCount_lt_unkCount`,
  `Papers.arxiv_2102_09661.sylvesterMatrix_not_injective_of_rank_le_corrupted` (`r ≤ 4b + 1`),
  and `Papers.arxiv_2102_09661.main_bounds_repaired`.

Downstream results not formalized (depend on refuted Lemma 4.2 Part 2): the lower-bound expression
on `n` in Eq. (3.13) (`draft.tex:266`) and its large-`b` asymptotic expansion in Eq. (3.14)
(`draft.tex:273`).

## Module Map

| File | Paper Content Formalized |
| --- | --- |
| `Papers/arxiv_2102_09661.lean` | Umbrella export for all 14 modules |
| `Papers/arxiv_2102_09661/Defs.lean` | Indices, supports (`intervalSet`, `bandDiagSet`, `quadSuppSet`), `unknownMatSubmodule`, `cpTensor`, `noiseModelCorrupted`, `AssumpON`, `exists_unit_reparam_of_pairwise_orthogonal`, Step 1/3/5 linear systems |
| `Papers/arxiv_2102_09661/CayleySurjectivity.lean` | Three-factor real Cayley transform surjectivity onto `SO(n)` (`cayley3_surjective`) |
| `Papers/arxiv_2102_09661/Genericity.lean` | Zariski open-dense nonvanishing `IsGenericOnSpace` / `IsGenericOnStiefel`, sign-flip genericity on `StiefelFactorSet n r` |
| `Papers/arxiv_2102_09661/Step1Sylvester.lean` | Lemma 4.1 (`draft.tex:383-404`) and Appendix Lemma A.1 (`draft.tex:591-608`) |
| `Papers/arxiv_2102_09661/Step1CountWitness.lean` | Generic orthonormal factor witness `B_star` for Step 1 |
| `Papers/arxiv_2102_09661/Step1Count.lean` | Lemma 4.2 Part 1 (`isGenericOnStiefel_sylvesterMatrix_injective`, `sylvesterEqsHold_unique_outerRows`, `draft.tex:409-425`) |
| `Papers/arxiv_2102_09661/Step1CountBounds.lean` | Table 1 verification (`table1_admissible`, `table1_minimal`), Lemma 4.2 Part 2 refutations, Appendix A counting notes, and adjusted formulations |
| `Papers/arxiv_2102_09661/AlternatingRowBlock.lean` | Step 2 row-block least-squares update Eq. (4.17) (`rowBlockUpdate`, `rowBlockUpdate_minimizes_paperObj`) |
| `Papers/arxiv_2102_09661/AlternatingSolver.lean` | Block Gauss–Seidel P-regular splitting and global geometric convergence (`alternatingRowSweep_converges`, `tendsto_alternatingRowSweep_of_consistent`) |
| `Papers/arxiv_2102_09661/AlternatingFlops.lean` | Step 2 sparsity and `O(n^2 b^2 N)` operation count (`rowBlockSolveFlops_bound`, `alternatingRowSweep_flop_bound`) |
| `Papers/arxiv_2102_09661/Step3to5.lean` | Appendix Lemma B.1 (`sym_switch_iff`) and Lemma B.2 Parts 1 & 2 (`lemma_full_rank_part1`, `lemma_full_rank_part2`) |
| `Papers/arxiv_2102_09661/Step3Unique.lean` | Step 3 Lemma 4.3 (`isGenericOnStiefel_secondSylvester_injective`, `secondSylvesterEqsHold_unique_innerRows`, `step1_step3_recover_slices`) |
| `Papers/arxiv_2102_09661/Step4to5.lean` | Step 4 Jennrich recovery (`isGenericOnStiefel_jennrich_ready`, `step4_jennrich_recovery`) and Step 5 Lemma 4.4 (`isGenericOnStiefel_step5Matrix_injective_all`, `recoverThirdFactor`, `step5_recoverThirdFactor_exact`) |
| `Papers/arxiv_2102_09661/Main.lean` | Constructive 5-step pipeline `recoverTensorFactors` / `recoverTensor`, flop bound `totalRecoveryFlops_bound`, Theorem 3.1 (`thm_main_explicit`, `thm_main`, `thm_main_noiseModelCorrupted`, `thm_main_of_pairwise_orthogonal`), non-vacuity `thm_main_nonvacuous`, and `main_bounds_repaired` |

## Scope Notes

- Section 5 (`draft.tex:562-582`, Figure 4) and Section 6 (Conclusion, `draft.tex:583-585`) report empirical numerical simulations and discussion without additional theorems or lemmas; Table 1 (`draft.tex:280-292`) is verified combinatorially in `Step1CountBounds.lean`.
- All declarations lie in `namespace Papers.arxiv_2102_09661` and have been checked with `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module` under standard Lean axioms.
