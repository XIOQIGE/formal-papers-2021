module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yandong Shi, Hayoung Choi, Yuanming Shi,
   Yong Zhou, "Algorithm Unrolling for Massive Access via Deep Neural Network with Theoretical
   Guarantee", arXiv:2106.10426 (v1), https://arxiv.org/abs/2106.10426. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10426.AlistaGsParams

/-!
# Convergence Rate of ALISTA-GS (Theorem 3, Appendix C, and Erratum 2)

Formalizes the Appendix C induction proof and Theorem 3 (`thm:convergence2`) for Analytic LISTA
with Group Sparsity (ALISTA-GS) from Shi, Choi, Shi, and Zhou (`arXiv:2106.10426v1`), together
with an intended-domain joint non-vacuity witness on `overcompleteNormalizedDict` and a concrete
normalized `Fin 3 × Fin 4` equiangular tetrahedron dictionary witness (`tetrahedronDict`,
`\tilde{\mu} = 1 / 3`, `s = 2`) for Erratum 2.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10426.alistaGs_no_false_positives`,
  `Papers.arxiv_2106_10426.supAlistaGsL21Err_succ_le`,
  `Papers.arxiv_2106_10426.thm_convergence2`,
  `Papers.arxiv_2106_10426.exists_alistaGs_convergence`.
- `Papers.arxiv_2106_10426.tetrahedronDict`,
  `Papers.arxiv_2106_10426.tetrahedronDict_mem_unitColNormSet`,
  `Papers.arxiv_2106_10426.tetrahedronDict_generalizedMutualCoherence`,
  `Papers.arxiv_2106_10426.tetrahedronDict_mem_goodWeightSet`,
  `Papers.arxiv_2106_10426.erratum2_tetrahedron_counterexample`,
  `Papers.arxiv_2106_10426.thm_convergence2_nonvacuous`.

## Source correspondence

Corresponds to `LISTA.tex` (`arXiv:2106.10426v1`):
- Section IV-D, Theorem 3 (`\label{thm:convergence2}`, lines 895–909) and Appendix C
  (`\label{pr:th3}`, lines 1418–1516): `alistaGs_no_false_positives`,
  `supAlistaGsL21Err_succ_le`, `thm_convergence2`.

## Formalization Notes

- **Erratum 2 (Boundary `s = (1 + 1 / \tilde{\mu}) / 2` in Theorem 3, line 898 vs. Appendix C
  line 1504)**: `erratum2_tetrahedron_counterexample` exhibits the column-normalized `3 × 4`
  tetrahedron dictionary `tetrahedronDict` (`\tilde{\mu} = 1 / 3`) at
  `s = 2 = (1 + 1/\tilde{\mu})/2` with good ALISTA-GS parameters and `γ^τ = 1 / 2`, where
  `alistaRate = 0` identically rather than a positive constant. `thm_convergence2` enforces the
  repaired strict bound from Appendix C.
-/

public section

namespace Papers.arxiv_2106_10426

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

section ConvergenceTheorem3

variable {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]

private lemma sum_erase_eq_card_sub_one_mul {q : Type*} [DecidableEq q]
    (I : Finset q) (f : q → ℝ) :
    ∑ i ∈ I, ∑ j ∈ I.erase i, f j = ((I.card : ℝ) - 1) * ∑ j ∈ I, f j := by
  calc
    ∑ i ∈ I, ∑ j ∈ I.erase i, f j = ∑ i ∈ I, ((∑ j ∈ I, f j) - f i) :=
      Finset.sum_congr rfl fun _ hi ↦ Finset.sum_erase_eq_sub hi
    _ = (∑ _i ∈ I, ∑ j ∈ I, f j) - ∑ i ∈ I, f i := by rw [Finset.sum_sub_distrib]
    _ = (I.card : ℝ) * (∑ j ∈ I, f j) - ∑ i ∈ I, f i := by simp [nsmul_eq_mul]
    _ = ((I.card : ℝ) - 1) * ∑ j ∈ I, f j := by ring

omit [Fintype p] [Fintype r] in
private lemma nonzeroRowFinset_sub_subset_right {A B : Matrix q r ℝ}
    (hsupp : A.nonzeroRowFinset ⊆ B.nonzeroRowFinset) :
    (A - B).nonzeroRowFinset ⊆ B.nonzeroRowFinset := by
  intro i hi
  rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero] at hi
  by_contra hi_not
  have hi_B : B i = 0 := by
    rwa [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero, not_not] at hi_not
  have hi_A : A i = 0 := by
    have : i ∉ A.nonzeroRowFinset := fun h ↦ hi_not (hsupp h)
    rwa [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero, not_not] at this
  exact hi (by ext col; simp [hi_A, hi_B])

omit [Fintype r] in
private lemma sum_colEuclidean_smul_rowVec_sub {W S : Matrix p q ℝ} {Xk Xnat : Matrix q r ℝ}
    (hsupp : Xk.nonzeroRowFinset ⊆ Xnat.nonzeroRowFinset) (i : q) :
    ∑ j : q, ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ • (Xk - Xnat).rowVec j =
      ∑ j ∈ Xnat.nonzeroRowFinset,
        ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ • (Xk - Xnat).rowVec j := by
  refine (Finset.sum_subset (Finset.subset_univ Xnat.nonzeroRowFinset)
    fun j _ hj_not ↦ ?_).symm
  have hsub := nonzeroRowFinset_sub_subset_right hsupp
  have hj_zero : (Xk - Xnat) j = 0 := by
    have : j ∉ (Xk - Xnat).nonzeroRowFinset := fun h ↦ hj_not (hsub h)
    rwa [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero, not_not] at this
  simp [(rowVec_eq_zero_iff (Xk - Xnat) j).mpr hj_zero]

/-- Appendix C (lines 1420–1445): under good parameters on `signalNoiseClass β s 0`, ALISTA-GS
produces no false-positive active rows at any layer `k : ℕ`. -/
theorem alistaGs_no_false_positives (S W : Matrix p q ℝ) (theta gamma : ℕ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {s : ℕ} (hW : W ∈ goodWeightSet S) (hgamma : ∀ k : ℕ, 0 ≤ gamma k)
    (htheta : ∀ k : ℕ, theta k =
      S.generalizedMutualCoherence * gamma k * supAlistaGsL21Err (r := r) S W theta gamma β s k)
    {Xnat : Matrix q r ℝ} {Z : Matrix p r ℝ}
    (hmem : (Xnat, Z) ∈ signalNoiseClass β s 0) (k : ℕ) :
    (alistaGSIter S W theta gamma (S * Xnat + Z) 0 k).nonzeroRowFinset ⊆ Xnat.nonzeroRowFinset := by
  have hZ0 : Z = 0 := norm_le_zero_iff.mp ((mem_signalNoiseClass_iff.mp hmem).2.2)
  have hY : S * Xnat + Z = S * Xnat := by simp [hZ0]
  rw [hY]
  have hμ_nonneg : 0 ≤ S.generalizedMutualCoherence := Matrix.generalizedMutualCoherence_nonneg S
  induction k with
  | zero =>
    rw [alistaGSIter_zero, Matrix.nonzeroRowFinset_zero]
    exact Finset.empty_subset _
  | succ k ih =>
    intro i hi
    by_contra hi_not
    set Xk := alistaGSIter S W theta gamma (S * Xnat) 0 k
    have hi_Xk : Xk i = 0 := by
      have hi_not_Xk : i ∉ Xk.nonzeroRowFinset := fun hmem_Xk ↦ hi_not (ih hmem_Xk)
      rwa [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero, not_not] at hi_not_Xk
    set Uk := Xk + (gamma k) • (Wᵀ * (S * Xnat - S * Xk))
    rw [alistaGSIter_succ S W theta gamma (S * Xnat) 0 k,
      Matrix.mem_nonzeroRowFinset_iff_row_ne_zero] at hi
    apply hi
    refine msto_row_eq_zero_of_le Uk ?_
    have hUk_i : Uk.rowVec i =
        -(gamma k) • ∑ j ∈ Xnat.nonzeroRowFinset,
          ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ • (Xk - Xnat).rowVec j := by
      rw [rowVec_alistaGSIter_noiseless_pre, (rowVec_eq_zero_iff Xk i).mpr hi_Xk, zero_sub,
        ← neg_smul, sum_colEuclidean_smul_rowVec_sub ih i]
    have hnorm_Uk : Uk.rowL2Norm i ≤
        S.generalizedMutualCoherence * gamma k * (Xk - Xnat).rowL2L1Norm := by
      rw [rowL2Norm_eq_norm_rowVec, hUk_i, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (hgamma k)]
      calc
        gamma k * ‖∑ j ∈ Xnat.nonzeroRowFinset,
            ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ • (Xk - Xnat).rowVec j‖
            ≤ gamma k * ∑ j ∈ Xnat.nonzeroRowFinset,
              |⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ| * (Xk - Xnat).rowL2Norm j :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, ← rowL2Norm_eq_norm_rowVec])) (hgamma k)
        _ ≤ gamma k * ∑ j ∈ Xnat.nonzeroRowFinset,
              S.generalizedMutualCoherence * (Xk - Xnat).rowL2Norm j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
            (abs_inner_colEuclidean_le_of_mem_goodWeightSet hW (fun heq ↦ hi_not (heq ▸ hj)))
            (Matrix.rowL2Norm_nonneg _ _)) (hgamma k)
        _ = S.generalizedMutualCoherence * gamma k *
              ∑ j ∈ Xnat.nonzeroRowFinset, (Xk - Xnat).rowL2Norm j := by
          rw [← Finset.mul_sum]; ring
        _ ≤ S.generalizedMutualCoherence * gamma k * (Xk - Xnat).rowL2L1Norm := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hμ_nonneg (hgamma k))
          rw [Matrix.rowL2L1Norm_def]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun j _ _ ↦ Matrix.rowL2Norm_nonneg _ j
    have herr_le : (Xk - Xnat).rowL2L1Norm ≤
        supAlistaGsL21Err (r := r) S W theta gamma β s k := by
      simpa [Xk, hY] using rowL2L1Norm_le_supAlistaGsL21Err (r := r) S W theta gamma hβ k hmem
    rw [htheta k]
    exact hnorm_Uk.trans (mul_le_mul_of_nonneg_left herr_le (mul_nonneg hμ_nonneg (hgamma k)))

private lemma active_row_l2_bound [DecidableEq q] (S W : Matrix p q ℝ) (theta gamma : ℕ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {s : ℕ} (hW : W ∈ goodWeightSet S) (hgamma : ∀ k : ℕ, 0 ≤ gamma k)
    (htheta : ∀ k : ℕ, theta k =
      S.generalizedMutualCoherence * gamma k * supAlistaGsL21Err (r := r) S W theta gamma β s k)
    {Xnat : Matrix q r ℝ} {Z : Matrix p r ℝ} (hmem : (Xnat, Z) ∈ signalNoiseClass β s 0) (k : ℕ)
    {i : q} (hi : i ∈ Xnat.nonzeroRowFinset) :
    let Xk := alistaGSIter S W theta gamma (S * Xnat + Z) 0 k
    let Xk1 := alistaGSIter S W theta gamma (S * Xnat + Z) 0 (k + 1)
    (Xk1 - Xnat).rowL2Norm i ≤
      S.generalizedMutualCoherence * gamma k *
        ∑ j ∈ Xnat.nonzeroRowFinset.erase i, (Xk - Xnat).rowL2Norm j +
      theta k + |1 - gamma k| * (Xk - Xnat).rowL2Norm i := by
  intro Xk Xk1
  have hZ0 : Z = 0 := norm_le_zero_iff.mp ((mem_signalNoiseClass_iff.mp hmem).2.2)
  have hY : S * Xnat + Z = S * Xnat := by simp [hZ0]
  have hμ_nonneg : 0 ≤ S.generalizedMutualCoherence := Matrix.generalizedMutualCoherence_nonneg S
  have htheta_nonneg : 0 ≤ theta k := by
    rw [htheta k]
    exact mul_nonneg (mul_nonneg hμ_nonneg (hgamma k))
      (supAlistaGsL21Err_nonneg (r := r) S W theta gamma β s k)
  set Uk := Xk + (gamma k) • (Wᵀ * (S * Xnat + Z - S * Xk))
  have hstep : Xk1 = msto (theta k) Uk := alistaGSIter_succ S W theta gamma (S * Xnat + Z) 0 k
  obtain ⟨g, hg_norm, _, hg_eq⟩ := msto_row_subdifferential_spec htheta_nonneg Uk i
  have hsupp_Xk : Xk.nonzeroRowFinset ⊆ Xnat.nonzeroRowFinset :=
    alistaGs_no_false_positives (r := r) S W theta gamma hβ hW hgamma htheta hmem k
  have hdiag : ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S i⟫_ℝ = 1 :=
    (isUnitDiagQuasiInverse_transpose_iff W S).mp (isUnitDiagQuasiInverse_of_mem_goodWeightSet hW) i
  set sOff := ∑ j ∈ Xnat.nonzeroRowFinset.erase i,
    ⟪Matrix.colEuclidean W i, Matrix.colEuclidean S j⟫_ℝ • (Xk - Xnat).rowVec j
  have hUk_decomp : Uk.rowVec i =
      Xk.rowVec i - (gamma k) • (Xk - Xnat).rowVec i - (gamma k) • sOff := by
    have hUk_eq : Uk = Xk + (gamma k) • (Wᵀ * (S * Xnat - S * Xk)) := by simp [Uk, hY]
    rw [hUk_eq, rowVec_alistaGSIter_noiseless_pre, sum_colEuclidean_smul_rowVec_sub hsupp_Xk i,
      ← Finset.add_sum_erase Xnat.nonzeroRowFinset _ hi, hdiag, one_smul, smul_add]
    abel
  have hdiff_vec : (Xk1 - Xnat).rowVec i =
      (1 - gamma k) • (Xk - Xnat).rowVec i - (gamma k) • sOff - (theta k) • g := by
    rw [rowVec_sub, hstep, hg_eq, hUk_decomp, rowVec_sub, sub_smul, one_smul]; abel
  have hsOff_norm : ‖sOff‖ ≤ S.generalizedMutualCoherence *
      ∑ j ∈ Xnat.nonzeroRowFinset.erase i, (Xk - Xnat).rowL2Norm j := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, ← rowL2Norm_eq_norm_rowVec]
    exact mul_le_mul_of_nonneg_right
      (abs_inner_colEuclidean_le_of_mem_goodWeightSet hW (Finset.ne_of_mem_erase hj).symm)
      (Matrix.rowL2Norm_nonneg _ _)
  rw [rowL2Norm_eq_norm_rowVec, hdiff_vec]
  have htri1 := norm_sub_le ((1 - gamma k) • (Xk - Xnat).rowVec i - (gamma k) • sOff)
    ((theta k) • g)
  have htri2 := norm_sub_le ((1 - gamma k) • (Xk - Xnat).rowVec i) ((gamma k) • sOff)
  rw [norm_smul, Real.norm_eq_abs, ← rowL2Norm_eq_norm_rowVec, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (hgamma k)] at htri2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htheta_nonneg] at htri1
  linarith [mul_le_mul_of_nonneg_left hsOff_norm (hgamma k),
    mul_le_mul_of_nonneg_left hg_norm htheta_nonneg]

/-- One-step supremum contraction `supErr (k + 1) ≤ alistaContraction μ̃ s (gamma k) * supErr k`
(Appendix C, lines 1474–1490). -/
theorem supAlistaGsL21Err_succ_le (S W : Matrix p q ℝ) (theta gamma : ℕ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {s : ℕ} (hs : 1 ≤ s) (hW : W ∈ goodWeightSet S)
    (hgamma : ∀ k : ℕ, 0 ≤ gamma k)
    (htheta : ∀ k : ℕ, theta k =
      S.generalizedMutualCoherence * gamma k * supAlistaGsL21Err (r := r) S W theta gamma β s k)
    (k : ℕ) :
    supAlistaGsL21Err (r := r) S W theta gamma β s (k + 1) ≤
      alistaContraction S.generalizedMutualCoherence s (gamma k) *
        supAlistaGsL21Err (r := r) S W theta gamma β s k := by
  classical
  have hμ_nonneg : 0 ≤ S.generalizedMutualCoherence := Matrix.generalizedMutualCoherence_nonneg S
  have htheta_nonneg : 0 ≤ theta k := by
    rw [htheta k]
    exact mul_nonneg (mul_nonneg hμ_nonneg (hgamma k))
      (supAlistaGsL21Err_nonneg (r := r) S W theta gamma β s k)
  rw [supAlistaGsL21Err_def]
  refine csSup_le ⟨_, Set.mem_image_of_mem _
    (zero_mem_signalNoiseClass (p := p) (q := q) (r := r) hβ le_rfl s)⟩ ?_
  rintro _ ⟨⟨Xnat, Z⟩, hmem, rfl⟩
  dsimp only
  set Xk := alistaGSIter S W theta gamma (S * Xnat + Z) 0 k
  set Xk1 := alistaGSIter S W theta gamma (S * Xnat + Z) 0 (k + 1)
  have hsupp_diff_k : (Xk - Xnat).nonzeroRowFinset ⊆ Xnat.nonzeroRowFinset :=
    nonzeroRowFinset_sub_subset_right
      (alistaGs_no_false_positives (r := r) S W theta gamma hβ hW hgamma htheta hmem k)
  have hsupp_diff_k1 : (Xk1 - Xnat).nonzeroRowFinset ⊆ Xnat.nonzeroRowFinset :=
    nonzeroRowFinset_sub_subset_right
      (alistaGs_no_false_positives (r := r) S W theta gamma hβ hW hgamma htheta hmem (k + 1))
  rw [rowL2L1Norm_eq_sum_support hsupp_diff_k1]
  have hcard_le : (Xnat.nonzeroRowFinset.card : ℝ) ≤ (s : ℝ) := by
    have hcard_nat : Xnat.nonzeroRowFinset.card ≤ s := (mem_signalNoiseClass_iff.mp hmem).2.1
    exact_mod_cast hcard_nat
  calc
    ∑ i ∈ Xnat.nonzeroRowFinset, (Xk1 - Xnat).rowL2Norm i
        ≤ ∑ i ∈ Xnat.nonzeroRowFinset,
            (S.generalizedMutualCoherence * gamma k *
              ∑ j ∈ Xnat.nonzeroRowFinset.erase i, (Xk - Xnat).rowL2Norm j +
            theta k + |1 - gamma k| * (Xk - Xnat).rowL2Norm i) :=
      Finset.sum_le_sum fun i hi ↦
        active_row_l2_bound (r := r) S W theta gamma hβ hW hgamma htheta hmem k hi
    _ = S.generalizedMutualCoherence * gamma k *
          ∑ i ∈ Xnat.nonzeroRowFinset,
            ∑ j ∈ Xnat.nonzeroRowFinset.erase i, (Xk - Xnat).rowL2Norm j +
        (Xnat.nonzeroRowFinset.card : ℝ) * theta k +
        |1 - gamma k| * ∑ i ∈ Xnat.nonzeroRowFinset, (Xk - Xnat).rowL2Norm i := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ = (S.generalizedMutualCoherence * gamma k * ((Xnat.nonzeroRowFinset.card : ℝ) - 1) +
          |1 - gamma k|) * (Xk - Xnat).rowL2L1Norm +
        (Xnat.nonzeroRowFinset.card : ℝ) * theta k := by
      rw [sum_erase_eq_card_sub_one_mul, ← rowL2L1Norm_eq_sum_support hsupp_diff_k]; ring
    _ ≤ (S.generalizedMutualCoherence * gamma k * ((s : ℝ) - 1) + |1 - gamma k|) *
          (Xk - Xnat).rowL2L1Norm + (s : ℝ) * theta k := by
      have hnonneg1 : 0 ≤ S.generalizedMutualCoherence * gamma k * (Xk - Xnat).rowL2L1Norm :=
        mul_nonneg (mul_nonneg hμ_nonneg (hgamma k)) (Matrix.rowL2L1Norm_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hcard_le 1) hnonneg1
      linarith [mul_le_mul_of_nonneg_right hcard_le htheta_nonneg]
    _ ≤ (S.generalizedMutualCoherence * gamma k * ((s : ℝ) - 1) + |1 - gamma k|) *
          supAlistaGsL21Err (r := r) S W theta gamma β s k + (s : ℝ) * theta k := by
      have hs_sub : 0 ≤ (s : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        linarith
      have hcoeff : 0 ≤ S.generalizedMutualCoherence * gamma k * ((s : ℝ) - 1) + |1 - gamma k| :=
        add_nonneg (mul_nonneg (mul_nonneg hμ_nonneg (hgamma k)) hs_sub) (abs_nonneg _)
      linarith [mul_le_mul_of_nonneg_left
        (rowL2L1Norm_le_supAlistaGsL21Err (r := r) S W theta gamma hβ k hmem) hcoeff]
    _ = alistaContraction S.generalizedMutualCoherence s (gamma k) *
          supAlistaGsL21Err (r := r) S W theta gamma β s k := by
      rw [htheta k, alistaContraction_def]; ring

/-- Theorem 3 (`thm:convergence2`, lines 895–909, with the strict sparsity bound
`s < (1 + 1 / \tilde{\mu}) / 2` from Appendix C line 1504): under good parameters on the
noiseless class `signalNoiseClass β s 0`, each rate `c^τ` is strictly positive and ALISTA-GS
converges linearly to `X♮` in Frobenius norm. -/
theorem thm_convergence2 (S W : Matrix p q ℝ) (theta gamma : ℕ → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {s : ℕ} (hs_pos : 1 ≤ s) (hμ_pos : 0 < S.generalizedMutualCoherence)
    (hs_upper : (s : ℝ) < (1 + 1 / S.generalizedMutualCoherence) / 2) (hW : W ∈ goodWeightSet S)
    (hgamma : ∀ k : ℕ, gamma k ∈ Set.Ioo 0
      (2 / (1 + 2 * S.generalizedMutualCoherence * (s : ℝ) - S.generalizedMutualCoherence)))
    (htheta : ∀ k : ℕ, theta k =
      S.generalizedMutualCoherence * gamma k * supAlistaGsL21Err (r := r) S W theta gamma β s k) :
    (∀ τ : ℕ, 0 < alistaRate S.generalizedMutualCoherence s (gamma τ)) ∧
      ∀ k : ℕ, ∀ pair ∈ signalNoiseClass (p := p) (q := q) (r := r) β s 0,
        ‖alistaGSIter S W theta gamma (S * pair.1 + pair.2) 0 (k + 1) - pair.1‖ ≤
          (s : ℝ) * β * Real.exp (-∑ τ ∈ Finset.range (k + 1),
            alistaRate S.generalizedMutualCoherence s (gamma τ)) := by
  set μ : ℝ := S.generalizedMutualCoherence
  have hrate_pos : ∀ τ : ℕ, 0 < alistaRate μ s (gamma τ) := fun τ ↦
    alistaRate_pos hμ_pos hs_pos hs_upper (hgamma τ)
  have hsup_prod (k : ℕ) : supAlistaGsL21Err (r := r) S W theta gamma β s k ≤
      (∏ τ ∈ Finset.range k, alistaContraction μ s (gamma τ)) * ((s : ℝ) * β) := by
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty, one_mul]
      exact supAlistaGsL21Err_zero_le (r := r) S W theta gamma hβ s
    | succ k ih =>
      have hstep := supAlistaGsL21Err_succ_le (r := r) S W theta gamma hβ hs_pos hW
        (fun τ ↦ (hgamma τ).1.le) htheta k
      have hcontr_nonneg : 0 ≤ alistaContraction μ s (gamma k) :=
        alistaContraction_nonneg hμ_pos.le hs_pos (hgamma k).1.le
      calc
        supAlistaGsL21Err (r := r) S W theta gamma β s (k + 1)
            ≤ alistaContraction μ s (gamma k) *
                supAlistaGsL21Err (r := r) S W theta gamma β s k := hstep
        _ ≤ alistaContraction μ s (gamma k) *
              ((∏ τ ∈ Finset.range k, alistaContraction μ s (gamma τ)) * ((s : ℝ) * β)) :=
          mul_le_mul_of_nonneg_left ih hcontr_nonneg
        _ = (∏ τ ∈ Finset.range (k + 1), alistaContraction μ s (gamma τ)) * ((s : ℝ) * β) := by
          rw [Finset.prod_range_succ]; ring
  refine ⟨hrate_pos, fun k pair hmem ↦ ?_⟩
  have hprod_exp : ∏ τ ∈ Finset.range (k + 1), alistaContraction μ s (gamma τ) =
      Real.exp (-∑ τ ∈ Finset.range (k + 1), alistaRate μ s (gamma τ)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun τ _ ↦ (exp_neg_alistaRate hμ_pos hs_pos (hgamma τ).1).symm
  calc
    ‖alistaGSIter S W theta gamma (S * pair.1 + pair.2) 0 (k + 1) - pair.1‖
        ≤ (alistaGSIter S W theta gamma (S * pair.1 + pair.2) 0 (k + 1) - pair.1).rowL2L1Norm :=
      frobenius_norm_le_rowL2L1Norm _
    _ ≤ supAlistaGsL21Err (r := r) S W theta gamma β s (k + 1) :=
      rowL2L1Norm_le_supAlistaGsL21Err (r := r) S W theta gamma hβ (k + 1) hmem
    _ ≤ (∏ τ ∈ Finset.range (k + 1), alistaContraction μ s (gamma τ)) * ((s : ℝ) * β) :=
      hsup_prod (k + 1)
    _ = (s : ℝ) * β * Real.exp (-∑ τ ∈ Finset.range (k + 1), alistaRate μ s (gamma τ)) := by
      rw [hprod_exp, mul_comm]

/-- End-to-end existence form of Theorem 3 (`thm:convergence2`) for any dictionary with nonzero
columns and strictly positive generalized mutual coherence. -/
theorem exists_alistaGs_convergence (S : Matrix p q ℝ) (gamma : ℕ → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    {s : ℕ} (hs_pos : 1 ≤ s) (hnz : ∀ j : q, Matrix.colEuclidean S j ≠ 0)
    (hμ_pos : 0 < S.generalizedMutualCoherence)
    (hs_upper : (s : ℝ) < (1 + 1 / S.generalizedMutualCoherence) / 2)
    (hgamma : ∀ k : ℕ, gamma k ∈ Set.Ioo 0
      (2 / (1 + 2 * S.generalizedMutualCoherence * (s : ℝ) - S.generalizedMutualCoherence))) :
    (∀ τ : ℕ, 0 < alistaRate S.generalizedMutualCoherence s (gamma τ)) ∧
      ∃ (W : Matrix p q ℝ) (theta : ℕ → ℝ),
        AlistaGsGoodParameters (r := r) S W β s theta gamma ∧
        ∀ k : ℕ, ∀ pair ∈ signalNoiseClass (p := p) (q := q) (r := r) β s 0,
          ‖alistaGSIter S W theta gamma (S * pair.1 + pair.2) 0 (k + 1) - pair.1‖ ≤
            (s : ℝ) * β * Real.exp (-∑ τ ∈ Finset.range (k + 1),
              alistaRate S.generalizedMutualCoherence s (gamma τ)) := by
  obtain ⟨W, theta, hgood⟩ := exists_alistaGsGoodParameters (r := r) hnz gamma β s
  obtain ⟨hrate, hconv⟩ := thm_convergence2 S W theta gamma hβ hs_pos hμ_pos hs_upper
    hgood.goodWeight hgamma hgood.theta_eq
  exact ⟨hrate, W, theta, hgood, hconv⟩

end ConvergenceTheorem3

section Erratum2AndNonVacuity

/-- Regular equiangular `3 × 4` tetrahedron dictionary with unit Euclidean columns
`(±1/√3, ±1/√3, ±1/√3)`, pairwise inner products `-1 / 3`, and `μ̃ = 1 / 3`. -/
noncomputable def tetrahedronDict : Matrix (Fin 3) (Fin 4) ℝ :=
  let c : ℝ := (Real.sqrt 3)⁻¹
  Matrix.of fun
    | 0, 0 => c  | 0, 1 => c  | 0, 2 => -c | 0, 3 => -c
    | 1, 0 => c  | 1, 1 => -c | 1, 2 => c  | 1, 3 => -c
    | 2, 0 => c  | 2, 1 => -c | 2, 2 => -c | 2, 3 => c

/-- `tetrahedronDict` belongs to `Matrix.unitColNormSet (Fin 3) (Fin 4)`. -/
theorem tetrahedronDict_mem_unitColNormSet :
    tetrahedronDict ∈ Matrix.unitColNormSet (Fin 3) (Fin 4) := by
  rw [Matrix.mem_unitColNormSet_iff]
  intro j
  fin_cases j <;> simp [tetrahedronDict, Fin.sum_univ_three] <;> norm_num

private lemma tetrahedronDict_gram_entry (i j : Fin 4) :
    (tetrahedronDictᵀ * tetrahedronDict) i j = if i = j then 1 else -(1 / 3) := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [tetrahedronDict, ← sq] <;> norm_num

private lemma tetrahedronDict_row_sum_zero (r : Fin 3) :
    ∑ j : Fin 4, tetrahedronDict r j = 0 := by
  fin_cases r <;> simp [tetrahedronDict, Fin.sum_univ_four]

private lemma sum_erase_eq_neg_one_of_quasiInverse {V : Matrix (Fin 4) (Fin 3) ℝ}
    (hV : tetrahedronDict.IsUnitDiagQuasiInverse V) (i : Fin 4) :
    ∑ j ∈ (Finset.univ : Finset (Fin 4)).erase i, (V * tetrahedronDict) i j = -1 := by
  have hsum_all : ∑ j : Fin 4, (V * tetrahedronDict) i j = 0 := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [← Finset.mul_sum, tetrahedronDict_row_sum_zero r, mul_zero]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hV i] at hsum_all
  linarith

/-- `tetrahedronDict` has generalized mutual coherence `1 / 3`. -/
theorem tetrahedronDict_generalizedMutualCoherence :
    tetrahedronDict.generalizedMutualCoherence = 1 / 3 := by
  have hAdm_S : tetrahedronDict.IsUnitDiagQuasiInverse tetrahedronDictᵀ := by
    intro i; simp [tetrahedronDict_gram_entry]
  have hOff_S : (tetrahedronDictᵀ * tetrahedronDict).offDiagMax ≤ 1 / 3 := by
    rw [Matrix.offDiagMax_le_iff _ (by norm_num)]
    intro i j hij
    simp [tetrahedronDict_gram_entry, hij]
  have hge : 1 / 3 ≤ tetrahedronDict.generalizedMutualCoherence := by
    rw [Matrix.generalizedMutualCoherence_def]
    refine le_csInf ⟨(tetrahedronDictᵀ * tetrahedronDict).offDiagMax,
      ⟨tetrahedronDictᵀ, hAdm_S, rfl⟩⟩ ?_
    rintro _ ⟨V, hV, rfl⟩
    have hsum := sum_erase_eq_neg_one_of_quasiInverse hV 0
    have hcard : ((Finset.univ : Finset (Fin 4)).erase 0).card = 3 := by decide
    have htri : (1 : ℝ) ≤
        ∑ j ∈ (Finset.univ : Finset (Fin 4)).erase 0, (V * tetrahedronDict).offDiagMax := by
      calc
        (1 : ℝ) = |-1| := by norm_num
        _ = |∑ j ∈ (Finset.univ : Finset (Fin 4)).erase 0, (V * tetrahedronDict) 0 j| := by
          rw [hsum]
        _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin 4)).erase 0, |(V * tetrahedronDict) 0 j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin 4)).erase 0, (V * tetrahedronDict).offDiagMax :=
          Finset.sum_le_sum fun j hj ↦
            Matrix.abs_apply_le_offDiagMax (V * tetrahedronDict) (Finset.ne_of_mem_erase hj).symm
    simp only [Finset.sum_const, hcard, nsmul_eq_mul] at htri
    norm_num at htri
    linarith
  exact le_antisymm
    ((Matrix.generalizedMutualCoherence_le_offDiagMax hAdm_S).trans hOff_S) hge

/-- `tetrahedronDict` is its own optimal weight matrix in `goodWeightSet tetrahedronDict`. -/
theorem tetrahedronDict_mem_goodWeightSet :
    tetrahedronDict ∈ goodWeightSet tetrahedronDict := by
  have hAdm_S : tetrahedronDict.IsUnitDiagQuasiInverse tetrahedronDictᵀ := by
    intro i; simp [tetrahedronDict_gram_entry]
  have hOff_S : (tetrahedronDictᵀ * tetrahedronDict).offDiagMax = 1 / 3 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.offDiagMax_le_iff _ (by norm_num)]
      intro i j hij
      simp [tetrahedronDict_gram_entry, hij]
    · have h01 : |(tetrahedronDictᵀ * tetrahedronDict) 0 1| = 1 / 3 := by
        simp [tetrahedronDict_gram_entry]
      exact h01.symm.trans_le (Matrix.abs_apply_le_offDiagMax _ (by decide : (0 : Fin 4) ≠ 1))
  have hOpt_S : tetrahedronDictᵀ ∈ tetrahedronDict.optimalCoherenceWeights := by
    rw [Matrix.mem_optimalCoherenceWeights_iff, tetrahedronDict_generalizedMutualCoherence]
    exact ⟨hAdm_S, hOff_S⟩
  rw [mem_goodWeightSet_iff]
  refine ⟨hOpt_S, fun W' hW' ↦ ?_⟩
  rw [Matrix.mem_optimalCoherenceWeights_iff, tetrahedronDict_generalizedMutualCoherence] at hW'
  have hmul : W'ᵀ * tetrahedronDict = tetrahedronDictᵀ * tetrahedronDict := by
    ext i j
    by_cases hij : i = j
    · subst hij; rw [hW'.1 i, hOpt_S.1 i]
    · have hsum := sum_erase_eq_neg_one_of_quasiInverse hW'.1 i
      have hcard : ((Finset.univ : Finset (Fin 4)).erase i).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i)]; decide
      have hsum_nonneg :
          ∑ j' ∈ (Finset.univ : Finset (Fin 4)).erase i,
            ((W'ᵀ * tetrahedronDict) i j' + 1 / 3) = 0 := by
        rw [Finset.sum_add_distrib, hsum, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
      have hmem : j ∈ (Finset.univ : Finset (Fin 4)).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j' hj' ↦ by
        have hle : |(W'ᵀ * tetrahedronDict) i j'| ≤ 1 / 3 := by
          rw [← hW'.2]
          exact Matrix.abs_apply_le_offDiagMax _ (Finset.ne_of_mem_erase hj').symm
        linarith [(abs_le.mp hle).1]).mp hsum_nonneg j hmem
      simp [tetrahedronDict_gram_entry, hij]
      linarith
  have hW_eq : W' = tetrahedronDict := by
    set D : Matrix (Fin 3) (Fin 4) ℝ := W' - tetrahedronDict
    have hD_mul : Dᵀ * tetrahedronDict = 0 := by
      dsimp only [D]; rw [Matrix.transpose_sub, Matrix.sub_mul, hmul, sub_self]
    have hc_ne : (2 * (Real.sqrt 3)⁻¹ : ℝ) ≠ 0 :=
      mul_ne_zero (by norm_num) (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
    ext r i
    have hsum_zero (j₁ j₂ : Fin 4) :
        (Dᵀ * tetrahedronDict) i j₁ + (Dᵀ * tetrahedronDict) i j₂ = 0 := by
      rw [hD_mul]; simp
    rw [← sub_eq_zero]
    change D r i = 0
    fin_cases r
    · have h := hsum_zero 0 1
      have heq : 2 * (Real.sqrt 3)⁻¹ * D 0 i = 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          tetrahedronDict, Matrix.of_apply] at h
        rw [← h]; ring
      exact (mul_eq_zero.mp heq).resolve_left hc_ne
    · have h := hsum_zero 0 2
      have heq : 2 * (Real.sqrt 3)⁻¹ * D 1 i = 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          tetrahedronDict, Matrix.of_apply] at h
        rw [← h]; ring
      exact (mul_eq_zero.mp heq).resolve_left hc_ne
    · have h := hsum_zero 0 3
      have heq : 2 * (Real.sqrt 3)⁻¹ * D 2 i = 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
          tetrahedronDict, Matrix.of_apply] at h
        rw [← h]; ring
      exact (mul_eq_zero.mp heq).resolve_left hc_ne
  subst hW_eq
  exact le_rfl

/-- Concrete dictionary counterexample for Erratum 2 (`LISTA.tex` line 898 vs. Appendix C
line 1504): on `tetrahedronDict` (`Matrix.unitColNormSet`, `μ̃ = 1 / 3`), at
`s = 2 = (1 + 1 / μ̃) / 2` with good ALISTA-GS parameters
`(W = tetrahedronDict, theta, gamma ≡ 1 / 2)` and
`gamma τ ∈ (0, 2 / (1 + 2 μ̃ s - μ̃)) = (0, 1)`, the claimed decay constant satisfies
`alistaRate μ̃ 2 (gamma τ) = 0` rather than `0 < c^τ`. -/
theorem erratum2_tetrahedron_counterexample :
    tetrahedronDict ∈ Matrix.unitColNormSet (Fin 3) (Fin 4) ∧
    0 < tetrahedronDict.generalizedMutualCoherence ∧
    ((2 : ℕ) : ℝ) = (1 + 1 / tetrahedronDict.generalizedMutualCoherence) / 2 ∧
    ∃ (W : Matrix (Fin 3) (Fin 4) ℝ) (theta gamma : ℕ → ℝ),
      AlistaGsGoodParameters (r := Fin 1) tetrahedronDict W 1 2 theta gamma ∧
      (∀ k : ℕ, gamma k ∈ Set.Ioo 0
        (2 / (1 + 2 * tetrahedronDict.generalizedMutualCoherence * (2 : ℝ) -
          tetrahedronDict.generalizedMutualCoherence))) ∧
      ∀ τ : ℕ, alistaRate tetrahedronDict.generalizedMutualCoherence 2 (gamma τ) = 0 := by
  have hμ_eq := tetrahedronDict_generalizedMutualCoherence
  have hμ_pos : 0 < tetrahedronDict.generalizedMutualCoherence := by rw [hμ_eq]; norm_num
  have hs_eq : ((2 : ℕ) : ℝ) = (1 + 1 / tetrahedronDict.generalizedMutualCoherence) / 2 := by
    rw [hμ_eq]; norm_num
  let gamma : ℕ → ℝ := fun _ ↦ 1 / 2
  let theta := goodAlistaGsTheta (r := Fin 1) tetrahedronDict tetrahedronDict gamma 1 2
  have hgood : AlistaGsGoodParameters (r := Fin 1) tetrahedronDict tetrahedronDict 1 2
      theta gamma :=
    alistaGsGoodParameters_goodAlistaGsTheta (r := Fin 1) tetrahedronDict_mem_goodWeightSet
      gamma 1 2
  have hgamma_mem : ∀ k : ℕ, gamma k ∈ Set.Ioo 0
      (2 / (1 + 2 * tetrahedronDict.generalizedMutualCoherence * (2 : ℝ) -
        tetrahedronDict.generalizedMutualCoherence)) := fun _ ↦ by
    rw [hμ_eq]; norm_num [gamma]
  exact ⟨tetrahedronDict_mem_unitColNormSet, hμ_pos, hs_eq, tetrahedronDict, theta, gamma, hgood,
    hgamma_mem, fun τ ↦ erratum2_alistaRate_zero_at_boundary hμ_pos hs_eq (hgamma_mem τ)⟩

/-- Intended-domain joint non-vacuity witness for Theorem 3 (`thm_convergence2`) on the
overcomplete `Fin 2 × Fin 3` column-normalized dictionary `overcompleteNormalizedDict`
(`μ̃ = 5 / 7`), with `s = 1 < 6 / 5`, `β = 2`, constant optimal step size `γ = 1`, and a nonzero
noiseless sample `(Xnat, 0) ∈ signalNoiseClass 2 1 0`. -/
theorem thm_convergence2_nonvacuous :
    overcompleteNormalizedDict ∈ Matrix.unitColNormSet (Fin 2) (Fin 3) ∧
    0 < overcompleteNormalizedDict.generalizedMutualCoherence ∧
    ((1 : ℕ) : ℝ) < (1 + 1 / overcompleteNormalizedDict.generalizedMutualCoherence) / 2 ∧
    (∃ pair ∈ signalNoiseClass (p := Fin 2) (q := Fin 3) (r := Fin 2) 2 1 0, pair.1 ≠ 0) ∧
    (∀ _τ : ℕ, 0 < alistaRate overcompleteNormalizedDict.generalizedMutualCoherence 1 1) ∧
    ∃ (W : Matrix (Fin 2) (Fin 3) ℝ) (theta : ℕ → ℝ),
      AlistaGsGoodParameters (r := Fin 2) overcompleteNormalizedDict W 2 1 theta (fun _ ↦ 1) ∧
      ∀ k : ℕ, ∀ pair ∈ signalNoiseClass (p := Fin 2) (q := Fin 3) (r := Fin 2) 2 1 0,
        ‖alistaGSIter overcompleteNormalizedDict W theta (fun _ ↦ 1)
            (overcompleteNormalizedDict * pair.1 + pair.2) 0 (k + 1) - pair.1‖ ≤
          (1 : ℝ) * 2 * Real.exp (-∑ _τ ∈ Finset.range (k + 1),
            alistaRate overcompleteNormalizedDict.generalizedMutualCoherence 1 1) := by
  have hS := overcompleteNormalizedDict_mem_unitColNormSet
  have hμ_eq := overcompleteNormalizedDict_generalizedMutualCoherence
  have hμ_pos : 0 < overcompleteNormalizedDict.generalizedMutualCoherence := by
    rw [hμ_eq]; norm_num
  have hs_upper :
      ((1 : ℕ) : ℝ) < (1 + 1 / overcompleteNormalizedDict.generalizedMutualCoherence) / 2 := by
    rw [hμ_eq]; norm_num
  have hgamma : ∀ k : ℕ, (1 : ℝ) ∈ Set.Ioo 0
      (2 / (1 + 2 * overcompleteNormalizedDict.generalizedMutualCoherence * ((1 : ℕ) : ℝ) -
        overcompleteNormalizedDict.generalizedMutualCoherence)) := fun _ ↦ by
    rw [hμ_eq]; norm_num
  let Xnat : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun
    | 0, 0 => 2 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 0
    | 2, 0 => 0 | 2, 1 => 0
  have hmem : (Xnat, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      signalNoiseClass (p := Fin 2) (q := Fin 3) (r := Fin 2) 2 1 0 := by
    rw [mem_signalNoiseClass_iff]
    refine ⟨fun i ↦ ?_, ?_, by simp⟩
    · fin_cases i <;>
        rw [← sq_le_sq₀ (Matrix.rowL2Norm_nonneg _ _) (by norm_num), Matrix.rowL2Norm_sq] <;>
        simp [Xnat, Fin.sum_univ_two]
    · have hsub : Xnat.nonzeroRowFinset ⊆ ({0} : Finset (Fin 3)) := by
        intro i hi
        rw [Matrix.mem_nonzeroRowFinset_iff_row_ne_zero] at hi
        fin_cases i
        · exact Finset.mem_singleton_self 0
        · exact absurd (by ext j; fin_cases j <;> simp [Xnat]) hi
        · exact absurd (by ext j; fin_cases j <;> simp [Xnat]) hi
      exact (Finset.card_le_card hsub).trans (by simp)
  have hXne : Xnat ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun h0 0) 0
    simp [Xnat] at h
  exact ⟨hS, hμ_pos, hs_upper, ⟨(Xnat, 0), hmem, hXne⟩, by
    simpa using exists_alistaGs_convergence overcompleteNormalizedDict (fun _ ↦ 1)
      (by norm_num : (0 : ℝ) ≤ 2) le_rfl (colEuclidean_ne_zero_of_mem_unitColNormSet hS)
      hμ_pos hs_upper hgamma⟩

end Erratum2AndNonVacuity

end Papers.arxiv_2106_10426
