module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Le, Alexei Novikov, "Thresholding
   Greedy Pursuit for Sparse Recovery Problems", arXiv:2103.11893 (v1),
   https://arxiv.org/abs/2103.11893. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11893.Algorithm
public import PaperLib.Analysis.Matrix.GershgorinOpNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Deterministic TGP Conditioning, No Phantom Signal, and No False Discoveries

This module formalizes the Gram matrix conditioning bounds (Section 2.2), the thresholding
parameter `\tau` (Eq. (8)), and the deterministic core arguments for Theorem 1.1
(No Phantom Signal, Section 3.1) and Theorem 1.2 (No False Discoveries, Section 3.2) from
Hai Le and Alexei Novikov, "Thresholding Greedy Pursuit for Sparse Recovery Problems"
(`arXiv:2103.11893v1`).

## Main Definitions and Results

* `Papers.arxiv_2103_11893.noiseEventBound`: the deterministic high-probability noise-column
  correlation bound `|⟪a_i, e⟫| ≤ c₀ (√(log N) / √N) ‖e‖` (`\mathcal{O}` in Section 3.2).
* `Papers.arxiv_2103_11893.tgpTau`, `tgpTau_nonneg`, and `tgpTau_sq`: the thresholding
  parameter `\tau = √((4/3)(μ/4 + c₀² log N / N))` (Eq. (8)).
* `Papers.arxiv_2103_11893.isUnit_submatrix_gram`, `opNorm_submatrix_gram_inv_le`, and
  `l2CondNumber_submatrix_gram_le`: invertibility, inverse `ℓ₂` operator norm bound `≤ 4/3`,
  and spectral condition number bound `κ(A_Sᴴ A_S) ≤ 5/3` when `|S| ≤ M` and `M μ ≤ 1/4`
  (Section 2.2).
* `Papers.arxiv_2103_11893.tgpOutput_eq_empty_of_noiseEventBound`: deterministic No Phantom
  Signal guarantee (Theorem 1.1, Section 3.1).
* `Papers.arxiv_2103_11893.tgpOutput_subset_support_of_noiseEventBound`: deterministic No
  False Discoveries guarantee (Theorem 1.2, Section 3.2).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2103_11893

open scoped InnerProductSpace NNReal Matrix Matrix.Norms.L2Operator

noncomputable section

/-! ### Noise Event Bound and Thresholding Parameter -/

/-- The deterministic correlation bound `|⟪a_i, e⟫| ≤ c₀ (√(log N) / √N) ‖e‖` defining the
favorable noise event `\mathcal{O}` in Section 3.2. -/
@[expose] def noiseEventBound {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (e : EuclideanSpace ℂ (Fin N)) (c₀ : ℝ) : Prop :=
  ∀ i : Fin K, ‖⟪col A i, e⟫_ℂ‖ ≤ c₀ * (Real.sqrt (Real.log N) / Real.sqrt N) * ‖e‖

theorem noiseEventBound_def {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (e : EuclideanSpace ℂ (Fin N))
    (c₀ : ℝ) :
    noiseEventBound A e c₀ ↔
      ∀ i : Fin K, ‖⟪col A i, e⟫_ℂ‖ ≤ c₀ * (Real.sqrt (Real.log N) / Real.sqrt N) * ‖e‖ :=
  Iff.rfl

/-- The thresholding parameter `\tau = √((4/3)(μ/4 + c₀² log N / N))` (Eq. (8)). -/
@[expose] def tgpTau {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (c₀ : ℝ) : ℝ :=
  Real.sqrt ((4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N))

theorem tgpTau_def {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (c₀ : ℝ) :
    tgpTau A c₀ = Real.sqrt ((4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N)) :=
  rfl

theorem tgpTau_nonneg {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (c₀ : ℝ) :
    0 ≤ tgpTau A c₀ :=
  Real.sqrt_nonneg _

private lemma tgpTau_radicand_nonneg {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (c₀ : ℝ)
    (hN : 1 ≤ N) (hc₀ : 0 ≤ c₀) :
    0 ≤ (4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hμ : 0 ≤ mutualCoherence A := mutualCoherence_nonneg A
  have hc0sq : 0 ≤ c₀ ^ 2 := pow_nonneg hc₀ 2
  positivity

theorem tgpTau_sq {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (c₀ : ℝ) (hN : 1 ≤ N) (hc₀ : 0 ≤ c₀) :
    (tgpTau A c₀) ^ 2 = (4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N) := by
  rw [tgpTau_def]
  exact Real.sq_sqrt (tgpTau_radicand_nonneg A c₀ hN hc₀)

/-! ### Gram Matrices and Orthogonal Projection Norms for Finite Vector Families -/

private def gramMatrix {N : ℕ} {ι : Type*} (v : ι → EuclideanSpace ℂ (Fin N)) : Matrix ι ι ℂ :=
  fun i j ↦ ⟪v i, v j⟫_ℂ

private def vecSpan {N : ℕ} {ι : Type*} (v : ι → EuclideanSpace ℂ (Fin N)) :
    Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  Submodule.span ℂ (Set.range v)

private lemma gramMatrix_isHermitian {N : ℕ} {ι : Type*} (v : ι → EuclideanSpace ℂ (Fin N)) :
    (gramMatrix v).IsHermitian := by
  ext i j
  simp [gramMatrix, inner_conj_symm]

private lemma gramMatrix_sub_one_diag_zero {N : ℕ} {ι : Type*} [DecidableEq ι]
    {v : ι → EuclideanSpace ℂ (Fin N)} (hv : ∀ i : ι, ‖v i‖ = 1) (i : ι) :
    (gramMatrix v - 1) i i = 0 := by
  simp [gramMatrix, inner_self_eq_norm_sq_to_K, hv i]

private lemma gramMatrix_sub_one_offDiagRowSum {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → EuclideanSpace ℂ (Fin N)) (i : ι) :
    (gramMatrix v - 1).offDiagRowSum i = ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ := by
  rw [Matrix.offDiagRowSum_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  simp [gramMatrix, hij]

private lemma gramMatrix_isUnit_and_inv_norm_le {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → EuclideanSpace ℂ (Fin N)} (hv : ∀ i : ι, ‖v i‖ = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hrow : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ ≤ r) :
    IsUnit (gramMatrix v) ∧ ‖(gramMatrix v)⁻¹‖ ≤ (1 - r)⁻¹ := by
  have hH : (gramMatrix v - 1).IsHermitian :=
    (gramMatrix_isHermitian v).sub Matrix.isHermitian_one
  refine hH.isUnit_and_l2_opNorm_inv_le_of_sub_one_opNorm_lt_one hr0 hr1 fun i ↦ ?_
  rw [gramMatrix_sub_one_diag_zero hv i, norm_zero, zero_add,
    gramMatrix_sub_one_offDiagRowSum v i]
  exact hrow i

private lemma gramMatrix_l2CondNumber_le {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → EuclideanSpace ℂ (Fin N)} (hv : ∀ i : ι, ‖v i‖ = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hrow : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, ‖⟪v i, v j⟫_ℂ‖ ≤ r) :
    (gramMatrix v).l2CondNumber ≤ (1 + r) / (1 - r) := by
  have hH : (gramMatrix v - 1).IsHermitian :=
    (gramMatrix_isHermitian v).sub Matrix.isHermitian_one
  refine hH.l2CondNumber_le_of_sub_one_opNorm_lt_one hr0 hr1 fun i ↦ ?_
  rw [gramMatrix_sub_one_diag_zero hv i, norm_zero, zero_add,
    gramMatrix_sub_one_offDiagRowSum v i]
  exact hrow i

private lemma starProjection_vecSpan_norm_sq_le {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ι → EuclideanSpace ℂ (Fin N)} (hunit : IsUnit (gramMatrix v)) {C : ℝ}
    (hinv : ‖(gramMatrix v)⁻¹‖ ≤ C) (y : EuclideanSpace ℂ (Fin N)) :
    ‖(vecSpan v).starProjection y‖ ^ 2 ≤ C * ∑ i : ι, ‖⟪v i, y⟫_ℂ‖ ^ 2 := by
  set p := (vecSpan v).starProjection y
  have hp_mem : p ∈ vecSpan v := Submodule.starProjection_apply_mem (vecSpan v) y
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hp_mem
  have horth_mem : y - p ∈ (vecSpan v)ᗮ := by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := vecSpan v) y
    have heq : y - p = (vecSpan v)ᗮ.starProjection y := sub_eq_of_eq_add' hsum.symm
    rw [heq]
    exact Submodule.starProjection_apply_mem (vecSpan v)ᗮ y
  have hinner_eq : ∀ i : ι, ⟪v i, p⟫_ℂ = ⟪v i, y⟫_ℂ := fun i ↦ by
    rw [Submodule.mem_orthogonal] at horth_mem
    have h0 := horth_mem (v i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [inner_sub_right, sub_eq_zero] at h0
    exact h0.symm
  set w : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i : ι ↦ ⟪v i, y⟫_ℂ
  have hGc : gramMatrix v *ᵥ c = w.ofLp := by
    ext i
    simp only [Matrix.mulVec, dotProduct, gramMatrix, w]
    calc
      ∑ j : ι, ⟪v i, v j⟫_ℂ * c j = ∑ j : ι, ⟪v i, c j • v j⟫_ℂ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, mul_comm]
      _ = ⟪v i, ∑ j : ι, c j • v j⟫_ℂ := (inner_sum Finset.univ (fun j ↦ c j • v j) (v i)).symm
      _ = ⟪v i, p⟫_ℂ := by rw [hc]
      _ = ⟪v i, y⟫_ℂ := hinner_eq i
  have hc_eq : c = (gramMatrix v)⁻¹ *ᵥ w.ofLp := by
    have hdet : IsUnit (gramMatrix v).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    calc
      c = ((gramMatrix v)⁻¹ * gramMatrix v) *ᵥ c := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (gramMatrix v)⁻¹ *ᵥ (gramMatrix v *ᵥ c) := by rw [Matrix.mulVec_mulVec]
      _ = (gramMatrix v)⁻¹ *ᵥ w.ofLp := by rw [hGc]
  have hp_sq : RCLike.ofReal (K := ℂ) (‖p‖ ^ 2) =
      ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (gramMatrix v)⁻¹ w, w⟫_ℂ := by
    rw [RCLike.ofReal_pow ‖p‖ 2, ← inner_self_eq_norm_sq_to_K]
    calc
      ⟪p, p⟫_ℂ = ⟪∑ i : ι, c i • v i, p⟫_ℂ := by rw [hc]
      _ = ∑ i : ι, starRingEnd ℂ (c i) * ⟪v i, p⟫_ℂ := by
        simp [sum_inner, inner_smul_left]
      _ = ∑ i : ι, starRingEnd ℂ (((gramMatrix v)⁻¹ *ᵥ w.ofLp) i) * w.ofLp i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hc_eq, hinner_eq i]
      _ = ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (gramMatrix v)⁻¹ w, w⟫_ℂ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  have hnorm_sq : ‖p‖ ^ 2 ≤ ‖(gramMatrix v)⁻¹‖ * ‖w‖ ^ 2 := by
    have hre : ‖p‖ ^ 2 =
        RCLike.re ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (gramMatrix v)⁻¹ w, w⟫_ℂ :=
      (RCLike.ofReal_re (K := ℂ) (‖p‖ ^ 2)).symm.trans (congrArg (RCLike.re (K := ℂ)) hp_sq)
    rw [hre]
    calc
      RCLike.re ⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (gramMatrix v)⁻¹ w, w⟫_ℂ
          ≤ ‖⟪Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (gramMatrix v)⁻¹ w, w⟫_ℂ‖ :=
        RCLike.re_le_norm _
      _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (gramMatrix v)⁻¹ w‖ * ‖w‖ :=
        norm_inner_le_norm _ _
      _ ≤ (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (gramMatrix v)⁻¹‖ * ‖w‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg w)
      _ = ‖(gramMatrix v)⁻¹‖ * ‖w‖ ^ 2 := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        ring
  rw [EuclideanSpace.norm_sq_eq w] at hnorm_sq
  exact hnorm_sq.trans (mul_le_mul_of_nonneg_right hinv (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-! ### Gram Matrix Conditioning for Submatrices `A_S` (Section 2.2) -/

private lemma gramMatrix_col_eq_submatrix_gram {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ)
    (S : Finset (Fin K)) :
    gramMatrix (fun j : S ↦ col A j.1) = (submatrix A S)ᴴ * submatrix A S := by
  ext i j
  simp only [gramMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, submatrix_apply,
    PiLp.inner_apply, RCLike.inner_apply, col_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma submatrix_col_offDiagRowSum_le {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {S : Finset (Fin K)} (hS : S.card ≤ M) (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4)
    (i : S) :
    ∑ j ∈ Finset.univ.erase i, ‖⟪col A i.1, col A j.1⟫_ℂ‖ ≤ 1 / 4 := by
  have hterm : ∀ j ∈ Finset.univ.erase i, ‖⟪col A i.1, col A j.1⟫_ℂ‖ ≤ mutualCoherence A := by
    intro j hj
    have hij : i.1 ≠ j.1 := fun h ↦ (Finset.ne_of_mem_erase hj) (Subtype.ext h.symm)
    exact norm_inner_col_le_mutualCoherence A hij
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ M := by
    have hle : (Finset.univ.erase i).card ≤ M := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_coe]
      exact (Nat.sub_le _ _).trans hS
    exact Nat.cast_le.mpr hle
  calc
    ∑ j ∈ Finset.univ.erase i, ‖⟪col A i.1, col A j.1⟫_ℂ‖
        ≤ ∑ _j ∈ Finset.univ.erase i, mutualCoherence A := Finset.sum_le_sum hterm
    _ = ((Finset.univ.erase i).card : ℝ) * mutualCoherence A := by simp
    _ ≤ (M : ℝ) * mutualCoherence A :=
      mul_le_mul_of_nonneg_right hcard (mutualCoherence_nonneg A)
    _ ≤ 1 / 4 := hM_coh

/-- When `A` has unit columns, `|S| ≤ M`, and `M μ(A) ≤ 1/4`, the Gram matrix `A_Sᴴ A_S` is
invertible. -/
theorem isUnit_submatrix_gram {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    (hA : HasUnitColumns A) {S : Finset (Fin K)} (hS : S.card ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4) :
    IsUnit ((submatrix A S)ᴴ * submatrix A S) := by
  rw [← gramMatrix_col_eq_submatrix_gram]
  exact (gramMatrix_isUnit_and_inv_norm_le (fun i : S ↦ hA i.1) (by norm_num) (by norm_num)
    (submatrix_col_offDiagRowSum_le hS hM_coh)).1

/-- When `A` has unit columns, `|S| ≤ M`, and `M μ(A) ≤ 1/4`, `‖(A_Sᴴ A_S)⁻¹‖ ≤ 4/3`. -/
theorem opNorm_submatrix_gram_inv_le {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    (hA : HasUnitColumns A) {S : Finset (Fin K)} (hS : S.card ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4) :
    ‖((submatrix A S)ᴴ * submatrix A S)⁻¹‖ ≤ 4 / 3 := by
  rw [← gramMatrix_col_eq_submatrix_gram]
  have hinv := (gramMatrix_isUnit_and_inv_norm_le (fun i : S ↦ hA i.1) (by norm_num)
    (by norm_num) (submatrix_col_offDiagRowSum_le hS hM_coh)).2
  exact hinv.trans_eq (by norm_num)

/-- When `A` has unit columns, `|S| ≤ M`, and `M μ(A) ≤ 1/4`, the spectral condition number of
`A_Sᴴ A_S` satisfies `κ(A_Sᴴ A_S) ≤ 5/3` (Section 2.2). -/
theorem l2CondNumber_submatrix_gram_le {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    (hA : HasUnitColumns A) {S : Finset (Fin K)} (hS : S.card ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4) :
    ((submatrix A S)ᴴ * submatrix A S).l2CondNumber ≤ 5 / 3 := by
  rw [← gramMatrix_col_eq_submatrix_gram]
  have hcond := gramMatrix_l2CondNumber_le (fun i : S ↦ hA i.1) (by norm_num) (by norm_num)
    (submatrix_col_offDiagRowSum_le hS hM_coh)
  exact hcond.trans_eq (by norm_num)

/-! ### Deterministic No Phantom Signal (Theorem 1.1, Section 3.1) -/

/-- **Deterministic No Phantom Signal** (Theorem 1.1, Section 3.1): when the
measurement `b = e` is pure noise satisfying `noiseEventBound A e c₀` and
`τ ≥ c₀ √(log N) / √N` with `τ > 0`, TGP outputs the empty support `∅`. -/
theorem tgpOutput_eq_empty_of_noiseEventBound {N K : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {e : EuclideanSpace ℂ (Fin N)} {c₀ τ : ℝ} (hτ : 0 < τ)
    (hτ_ge : c₀ * (Real.sqrt (Real.log N) / Real.sqrt N) ≤ τ)
    (hnoise : noiseEventBound A e c₀) :
    tgpOutput A e τ = ∅ := by
  have hsupp_empty : tgpSupp τ (tgpProxy A e) = ∅ := by
    ext i
    simp only [Finset.notMem_empty, iff_false, mem_tgpSupp_iff, tgpProxy_apply, not_lt]
    by_cases he : e = 0
    · simp [he, hτ.le]
    · have hnorm_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
      rw [div_le_iff₀ hnorm_pos]
      exact (hnoise i).trans (mul_le_mul_of_nonneg_right hτ_ge hnorm_pos.le)
  have hstep0 : tgpIter A e τ 1 = tgpIter A e τ 0 := by
    change (if tgpSupp τ (tgpProxy A e) = ∅ ∨ e = 0 then (∅, e) else _) = (∅, e)
    split_ifs with h
    · rfl
    · exact absurd (Or.inl hsupp_empty) h
  have hfixed := tgpIter_fixed_of_fst_eq_succ A e hτ (congrArg Prod.fst hstep0) K (Nat.zero_le K)
  simpa [tgpOutput_def, tgpIter_zero] using congrArg Prod.fst hfixed

/-! ### Deterministic No False Discoveries (Theorem 1.2, Section 3.2) -/

private lemma toLp_mulVec_eq_sum_support {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (x : Fin K → ℂ) :
    WithLp.toLp 2 (A *ᵥ x) = ∑ i ∈ support x, x i • col A i := by
  have hall : WithLp.toLp 2 (A *ᵥ x) = ∑ i : Fin K, x i • col A i := by
    ext r
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hall]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [mem_support_iff, not_not] at hi
  simp [hi]

private lemma inner_col_orthCompProj_eq_zero_of_zero_coh {N K : ℕ}
    {A : Matrix (Fin N) (Fin K) ℂ} {x : Fin K → ℂ} {b e : EuclideanSpace ℂ (Fin N)}
    (hμ : mutualCoherence A = 0) (he : ∀ i : Fin K, ⟪col A i, e⟫_ℂ = 0)
    (hb : b = WithLp.toLp 2 (A *ᵥ x) + e) {Ω : Finset (Fin K)} (hΩ : Ω ⊆ support x)
    {j : Fin K} (hj : j ∉ support x) :
    ⟪col A j, orthCompProj A Ω b⟫_ℂ = 0 := by
  have horth_col : ∀ i ∈ support x, ⟪col A j, col A i⟫_ℂ = 0 := fun i hi ↦ by
    have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
    have hle := norm_inner_col_le_mutualCoherence A hji
    rw [hμ] at hle
    exact norm_le_zero_iff.mp hle
  have hjb : ⟪col A j, b⟫_ℂ = 0 := by
    rw [hb, inner_add_right, toLp_mulVec_eq_sum_support, inner_sum, he j, add_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [inner_smul_right, horth_col i hi, mul_zero]
  have hjP : ⟪col A j, (colSpan A Ω).starProjection b⟫_ℂ = 0 := by
    have hmem : (colSpan A Ω).starProjection b ∈ colSpan A (support x) :=
      colSpan_mono A hΩ (Submodule.starProjection_apply_mem (colSpan A Ω) b)
    rw [colSpan_def] at hmem
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hmem
    rcases hy with ⟨i, hi, rfl⟩
    exact horth_col i hi
  rw [orthCompProj_apply, inner_sub_right, hjb, hjP, sub_zero]

private def augColFamily {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K))
    (e : EuclideanSpace ℂ (Fin N)) : S ⊕ Unit → EuclideanSpace ℂ (Fin N)
  | Sum.inl i => col A i.1
  | Sum.inr () => ‖e‖⁻¹ • e

private lemma augColFamily_unit {N K : ℕ} {A : Matrix (Fin N) (Fin K) ℂ} (hA : HasUnitColumns A)
    (S : Finset (Fin K)) {e : EuclideanSpace ℂ (Fin N)} (he : e ≠ 0) (a : S ⊕ Unit) :
    ‖augColFamily A S e a‖ = 1 := by
  cases a with
  | inl i => exact hA i.1
  | inr u =>
    simp only [augColFamily, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)

private lemma norm_inner_col_unit_noise_le {N K : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {e : EuclideanSpace ℂ (Fin N)} {c₀ : ℝ} (he : e ≠ 0) (hnoise : noiseEventBound A e c₀)
    (i : Fin K) :
    ‖⟪col A i, ‖e‖⁻¹ • e⟫_ℂ‖ ≤ c₀ * (Real.sqrt (Real.log N) / Real.sqrt N) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, norm_mul,
    RCLike.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg e))]
  calc
    ‖e‖⁻¹ * ‖⟪col A i, e⟫_ℂ‖
        ≤ ‖e‖⁻¹ * (c₀ * (Real.sqrt (Real.log N) / Real.sqrt N) * ‖e‖) :=
      mul_le_mul_of_nonneg_left (hnoise i) (inv_nonneg.mpr (norm_nonneg e))
    _ = c₀ * (Real.sqrt (Real.log N) / Real.sqrt N) := by field_simp [norm_ne_zero_iff.mpr he]

private lemma augColFamily_offDiagRowSum_le {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {S : Finset (Fin K)} {e : EuclideanSpace ℂ (Fin N)} {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hM : 1 ≤ M) (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4)
    (hM_noise : (M : ℝ) * (c₀ * (Real.sqrt (Real.log N) / Real.sqrt N)) ≤ 1 / 4)
    (hS : S.card ≤ M) (he : e ≠ 0) (hnoise : noiseEventBound A e c₀) (a : S ⊕ Unit) :
    ∑ b ∈ Finset.univ.erase a, ‖⟪augColFamily A S e a, augColFamily A S e b⟫_ℂ‖ ≤ 1 / 4 := by
  set α : ℝ := c₀ * (Real.sqrt (Real.log N) / Real.sqrt N)
  have hα_nonneg : 0 ≤ α := by
    dsimp only [α]
    positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hμ_le : mutualCoherence A ≤ (1 / 4 : ℝ) / M := (le_div_iff₀' hM_pos).mpr hM_coh
  have hα_le : α ≤ (1 / 4 : ℝ) / M := (le_div_iff₀' hM_pos).mpr hM_noise
  rw [← Finset.filter_ne', Finset.sum_filter, Fintype.sum_sum_type]
  cases a with
  | inl i =>
    have hleft : (∑ j : S, if (Sum.inl j : S ⊕ Unit) ≠ Sum.inl i then
        ‖⟪augColFamily A S e (Sum.inl i), augColFamily A S e (Sum.inl j)⟫_ℂ‖ else 0) ≤
        ((M : ℝ) - 1) * mutualCoherence A := by
      have heq : (∑ j : S, if (Sum.inl j : S ⊕ Unit) ≠ Sum.inl i then
          ‖⟪augColFamily A S e (Sum.inl i), augColFamily A S e (Sum.inl j)⟫_ℂ‖ else 0) =
          ∑ j ∈ Finset.univ.erase i, ‖⟪col A i.1, col A j.1⟫_ℂ‖ := by
        simp only [ne_eq, Sum.inl.injEq, augColFamily]
        rw [← Finset.sum_filter, Finset.filter_ne']
      rw [heq]
      have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (M : ℝ) - 1 := by
        have h1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i.1, i.2⟩
        have hsub : (Finset.univ.erase i).card ≤ M - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_coe]
          exact Nat.sub_le_sub_right hS 1
        have hcast : ((Finset.univ.erase i).card : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hsub
        rwa [Nat.cast_sub hM, Nat.cast_one] at hcast
      calc
        ∑ j ∈ Finset.univ.erase i, ‖⟪col A i.1, col A j.1⟫_ℂ‖
            ≤ ∑ _j ∈ Finset.univ.erase i, mutualCoherence A := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hij : i.1 ≠ j.1 := fun h ↦ (Finset.ne_of_mem_erase hj) (Subtype.ext h.symm)
              exact norm_inner_col_le_mutualCoherence A hij
        _ = ((Finset.univ.erase i).card : ℝ) * mutualCoherence A := by simp
        _ ≤ ((M : ℝ) - 1) * mutualCoherence A :=
          mul_le_mul_of_nonneg_right hcard (mutualCoherence_nonneg A)
    have hright : (∑ u : Unit, if (Sum.inr u : S ⊕ Unit) ≠ Sum.inl i then
        ‖⟪augColFamily A S e (Sum.inl i), augColFamily A S e (Sum.inr u)⟫_ℂ‖ else 0) ≤ α := by
      simpa [augColFamily] using norm_inner_col_unit_noise_le he hnoise i.1
    have hM1_nonneg : 0 ≤ (M : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hM)
    calc
      (∑ j : S, if (Sum.inl j : S ⊕ Unit) ≠ Sum.inl i then
          ‖⟪augColFamily A S e (Sum.inl i), augColFamily A S e (Sum.inl j)⟫_ℂ‖ else 0) +
        (∑ u : Unit, if (Sum.inr u : S ⊕ Unit) ≠ Sum.inl i then
          ‖⟪augColFamily A S e (Sum.inl i), augColFamily A S e (Sum.inr u)⟫_ℂ‖ else 0)
          ≤ ((M : ℝ) - 1) * mutualCoherence A + α := add_le_add hleft hright
      _ ≤ ((M : ℝ) - 1) * ((1 / 4 : ℝ) / M) + (1 / 4 : ℝ) / M :=
        add_le_add (mul_le_mul_of_nonneg_left hμ_le hM1_nonneg) hα_le
      _ = 1 / 4 := by field_simp [hM_pos.ne']; ring
  | inr u =>
    have hleft : (∑ j : S, if (Sum.inl j : S ⊕ Unit) ≠ Sum.inr u then
        ‖⟪augColFamily A S e (Sum.inr u), augColFamily A S e (Sum.inl j)⟫_ℂ‖ else 0) ≤ 1 / 4 := by
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, augColFamily, norm_inner_symm]
      calc
        ∑ j : S, ‖⟪col A j.1, ‖e‖⁻¹ • e⟫_ℂ‖
            ≤ ∑ _j : S, α := Finset.sum_le_sum fun j _ ↦ norm_inner_col_unit_noise_le he hnoise j.1
        _ = (S.card : ℝ) * α := by simp
        _ ≤ (M : ℝ) * α := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hα_nonneg
        _ ≤ 1 / 4 := hM_noise
    simpa using hleft

private lemma norm_inner_col_orthCompProj_le_of_vecSpan {N K : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix (Fin N) (Fin K) ℂ}
    {v : ι → EuclideanSpace ℂ (Fin N)} (hunit : IsUnit (gramMatrix v))
    (hinv : ‖(gramMatrix v)⁻¹‖ ≤ 4 / 3) {b : EuclideanSpace ℂ (Fin N)}
    (hb_mem : b ∈ vecSpan v) {Ω : Finset (Fin K)} (hΩ_le : colSpan A Ω ≤ vecSpan v)
    (j : Fin K) {τ : ℝ} (hτ_nonneg : 0 ≤ τ)
    (hsum_sq : (4 / 3 : ℝ) * ∑ a : ι, ‖⟪v a, col A j⟫_ℂ‖ ^ 2 ≤ τ ^ 2) :
    ‖⟪col A j, orthCompProj A Ω b⟫_ℂ‖ ≤ τ * ‖orthCompProj A Ω b‖ := by
  have hres_mem : orthCompProj A Ω b ∈ vecSpan v := by
    rw [orthCompProj_apply]
    exact Submodule.sub_mem _ hb_mem (hΩ_le (Submodule.starProjection_apply_mem _ b))
  set p := (vecSpan v).starProjection (col A j)
  have horth_diff : col A j - p ∈ (vecSpan v)ᗮ := by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := vecSpan v) (col A j)
    have heq : col A j - p = (vecSpan v)ᗮ.starProjection (col A j) := sub_eq_of_eq_add' hsum.symm
    rw [heq]
    exact Submodule.starProjection_apply_mem (vecSpan v)ᗮ (col A j)
  have hinner_eq : ⟪col A j, orthCompProj A Ω b⟫_ℂ = ⟪p, orthCompProj A Ω b⟫_ℂ := by
    rw [Submodule.mem_orthogonal] at horth_diff
    have h0 := horth_diff (orthCompProj A Ω b) hres_mem
    rw [inner_sub_right, sub_eq_zero] at h0
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h0
  have hp_sq : ‖p‖ ^ 2 ≤ τ ^ 2 :=
    (starProjection_vecSpan_norm_sq_le hunit hinv (col A j)).trans hsum_sq
  have hp_le : ‖p‖ ≤ τ := (abs_le_of_sq_le_sq' hp_sq hτ_nonneg).2
  rw [hinner_eq]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp_le (norm_nonneg _))

private lemma single_step_no_false_bound {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {x : Fin K → ℂ} {b e : EuclideanSpace ℂ (Fin N)} {c₀ τ : ℝ}
    (hN : 1 ≤ N) (hA : HasUnitColumns A) (hc₀ : 0 ≤ c₀) (hM : 1 ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4)
    (hM_noise : (M : ℝ) * (c₀ * (Real.sqrt (Real.log N) / Real.sqrt N)) ≤ 1 / 4)
    (hx : (support x).card ≤ M) (hb : b = WithLp.toLp 2 (A *ᵥ x) + e) (hτ : τ = tgpTau A c₀)
    (hnoise : noiseEventBound A e c₀) {Ω : Finset (Fin K)} (hΩ : Ω ⊆ support x)
    {j : Fin K} (hj : j ∉ support x) :
    ‖⟪col A j, orthCompProj A Ω b⟫_ℂ‖ ≤ τ * ‖orthCompProj A Ω b‖ := by
  have hτ_nonneg : 0 ≤ τ := hτ ▸ tgpTau_nonneg A c₀
  have hτ_sq : τ ^ 2 = (4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N) := by
    rw [hτ]
    exact tgpTau_sq A c₀ hN hc₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hlog_nonneg : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  set α : ℝ := c₀ * (Real.sqrt (Real.log N) / Real.sqrt N)
  have hα_nonneg : 0 ≤ α := by positivity
  have hα_sq : α ^ 2 = c₀ ^ 2 * Real.log N / N := by
    dsimp only [α]
    rw [mul_pow, div_pow, Real.sq_sqrt hlog_nonneg, Real.sq_sqrt hN_pos.le]
    ring
  by_cases hτ0 : τ = 0
  · have hrad0 : (4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N) = 0 := by
      rw [← hτ_sq, hτ0, zero_pow two_ne_zero]
    have hμ0 : mutualCoherence A = 0 := by
      have := mutualCoherence_nonneg A
      have : 0 ≤ c₀ ^ 2 * Real.log N / N := by positivity
      linarith
    have hα0 : α = 0 := by
      have hαsq0 : α ^ 2 = 0 := by
        rw [hα_sq]
        have := mutualCoherence_nonneg A
        have : 0 ≤ c₀ ^ 2 * Real.log N / N := by positivity
        linarith
      exact sq_eq_zero_iff.mp hαsq0
    have he0 : ∀ i : Fin K, ⟪col A i, e⟫_ℂ = 0 := fun i ↦ by
      have hi := hnoise i
      change ‖⟪col A i, e⟫_ℂ‖ ≤ α * ‖e‖ at hi
      rw [hα0, zero_mul] at hi
      exact norm_le_zero_iff.mp hi
    rw [inner_col_orthCompProj_eq_zero_of_zero_coh hμ0 he0 hb hΩ hj, norm_zero, hτ0, zero_mul]
  · set S := support x
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
    have hM_coh_sq : (S.card : ℝ) * mutualCoherence A ^ 2 ≤ mutualCoherence A / 4 := by
      have hμ_nonneg := mutualCoherence_nonneg A
      calc
        (S.card : ℝ) * mutualCoherence A ^ 2
            = ((S.card : ℝ) * mutualCoherence A) * mutualCoherence A := by ring
        _ ≤ ((M : ℝ) * mutualCoherence A) * mutualCoherence A :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) hμ_nonneg) hμ_nonneg
        _ ≤ (1 / 4 : ℝ) * mutualCoherence A :=
          mul_le_mul_of_nonneg_right hM_coh hμ_nonneg
        _ = mutualCoherence A / 4 := by ring
    have hsum_col : (∑ i : S, ‖⟪col A i.1, col A j⟫_ℂ‖ ^ 2) ≤
        (S.card : ℝ) * mutualCoherence A ^ 2 := by
      have hle : ∀ i ∈ (Finset.univ : Finset S), ‖⟪col A i.1, col A j⟫_ℂ‖ ^ 2 ≤
          mutualCoherence A ^ 2 := fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (norm_inner_col_le_mutualCoherence A fun h : i.1 = j ↦ hj (h ▸ i.2)) 2
      simpa using Finset.sum_le_sum hle
    by_cases he : e = 0
    · set v : S → EuclideanSpace ℂ (Fin N) := fun i ↦ col A i.1
      have hgram := gramMatrix_isUnit_and_inv_norm_le (fun i : S ↦ hA i.1) (by norm_num)
        (by norm_num) (submatrix_col_offDiagRowSum_le hx hM_coh)
      have hb_mem : b ∈ vecSpan v := by
        rw [hb, he, add_zero, toLp_mulVec_eq_sum_support]
        exact Submodule.sum_mem _ fun i hi ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      have hΩ_le : colSpan A Ω ≤ vecSpan v := by
        rw [colSpan_def, Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact Submodule.subset_span ⟨⟨i, hΩ hi⟩, rfl⟩
      refine norm_inner_col_orthCompProj_le_of_vecSpan hgram.1
        (hgram.2.trans_eq (by norm_num)) hb_mem hΩ_le j hτ_nonneg ?_
      have : 0 ≤ c₀ ^ 2 * Real.log N / N := by positivity
      linarith
    · set v := augColFamily A S e
      have hgram := gramMatrix_isUnit_and_inv_norm_le (augColFamily_unit hA S he) (by norm_num)
        (by norm_num) (augColFamily_offDiagRowSum_le hc₀ hM hM_coh hM_noise hx he hnoise)
      have hb_mem : b ∈ vecSpan v := by
        rw [hb, toLp_mulVec_eq_sum_support]
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun i hi ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl ⟨i, hi⟩, rfl⟩)) ?_
        have he_eq : e = (RCLike.ofReal (K := ℂ) ‖e‖) • v (Sum.inr ()) := by
          simp only [v, augColFamily]
          rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← RCLike.ofReal_mul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr he), RCLike.ofReal_one, one_smul]
        rw [he_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr (), rfl⟩)
      have hΩ_le : colSpan A Ω ≤ vecSpan v := by
        rw [colSpan_def, Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact Submodule.subset_span ⟨Sum.inl ⟨i, hΩ hi⟩, rfl⟩
      refine norm_inner_col_orthCompProj_le_of_vecSpan hgram.1
        (hgram.2.trans_eq (by norm_num)) hb_mem hΩ_le j hτ_nonneg ?_
      have hsum_split : (∑ a : S ⊕ Unit, ‖⟪v a, col A j⟫_ℂ‖ ^ 2) =
          (∑ i : S, ‖⟪col A i.1, col A j⟫_ℂ‖ ^ 2) + ‖⟪‖e‖⁻¹ • e, col A j⟫_ℂ‖ ^ 2 := by
        rw [Fintype.sum_sum_type]
        simp [v, augColFamily]
      have hje_sq : ‖⟪‖e‖⁻¹ • e, col A j⟫_ℂ‖ ^ 2 ≤ α ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          ((norm_inner_symm _ _).trans_le (norm_inner_col_unit_noise_le he hnoise j)) 2
      linarith

/-- **Deterministic No False Discoveries** (Theorem 1.2, Section 3.2): for an
`M`-sparse signal `x` under the mutual incoherence and sample-complexity conditions
`M μ(A) ≤ 1/4` and `M c₀ √(log N) / √N ≤ 1/4` (Eq. (7) and Section 3.2), with
`b = A x + e`, `τ = tgpTau A c₀` (Eq. (8)), and `noiseEventBound A e c₀`, TGP makes no false
discoveries: `tgpOutput A b τ ⊆ support x`. -/
theorem tgpOutput_subset_support_of_noiseEventBound {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {x : Fin K → ℂ} {b e : EuclideanSpace ℂ (Fin N)} {c₀ τ : ℝ}
    (hN : 1 ≤ N) (hA : HasUnitColumns A) (hc₀ : 0 ≤ c₀) (hM : 1 ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4)
    (hM_noise : (M : ℝ) * (c₀ * (Real.sqrt (Real.log N) / Real.sqrt N)) ≤ 1 / 4)
    (hx : (support x).card ≤ M) (hb : b = WithLp.toLp 2 (A *ᵥ x) + e) (hτ : τ = tgpTau A c₀)
    (hnoise : noiseEventBound A e c₀) :
    tgpOutput A b τ ⊆ support x := by
  have hinv : ∀ n : ℕ, (tgpIter A b τ n).1 ⊆ support x := by
    intro n
    induction n with
    | zero => simp [tgpIter_zero]
    | succ n ih =>
      by_cases hstop : tgpSupp τ (tgpProxy A (tgpIter A b τ n).2) = ∅ ∨ (tgpIter A b τ n).2 = 0
      · have hstep : tgpIter A b τ (n + 1) = tgpIter A b τ n := by
          change (if _ then _ else _) = _; split_ifs; rfl
        rwa [hstep]
      · have hstep : (tgpIter A b τ (n + 1)).1 =
            (tgpIter A b τ n).1 ∪ tgpSupp τ (tgpProxy A (tgpIter A b τ n).2) := by
          change (if _ then _ else _ : Finset (Fin K) × EuclideanSpace ℂ (Fin N)).1 = _
          split_ifs; rfl
        rw [hstep]
        refine Finset.union_subset ih fun j hj ↦ ?_
        by_contra hnot
        rw [mem_tgpSupp_iff, tgpProxy_apply, tgpIter_snd_eq_orthCompProj] at hj
        have hres_ne : orthCompProj A (tgpIter A b τ n).1 b ≠ 0 :=
          fun h0 ↦ hstop (Or.inr ((tgpIter_snd_eq_orthCompProj A b τ n).trans h0))
        have hgt := (lt_div_iff₀ (norm_pos_iff.mpr hres_ne)).mp hj
        have hle := single_step_no_false_bound hN hA hc₀ hM hM_coh hM_noise hx hb hτ hnoise ih hnot
        linarith
  exact hinv K

end

end Papers.arxiv_2103_11893
