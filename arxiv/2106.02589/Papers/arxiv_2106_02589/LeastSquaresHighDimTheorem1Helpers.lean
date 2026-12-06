module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Ramchandran, Rajarshi Mukherjee, "On
   Ensembling vs Merging: Least Squares and Random Forests under Covariate Shift",
   arXiv:2106.02589, https://arxiv.org/abs/2106.02589. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Papers.arxiv_2106_02589.LeastSquaresHighDimLemmas
public import Papers.arxiv_2106_02589.Defs
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import PaperLib.Probability.SpikedSampleCovariance.QuadraticMoment
public import PaperLib.Statistics.LinearModel.MultipleOLS

import Papers.arxiv_2106_02589.LeastSquaresHighDimLemma2
import PaperLib.Probability.SpikedSampleCovariance.IsotropicResolventEquivalent
import PaperLib.Probability.SpikedSampleCovariance.ResolventTraceLimits
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# High-Dimensional OLS Helpers for Theorem 1 (`arXiv:2106.02589`)

Deterministic spectral/rank bounds and probabilistic resolvent/quadratic-form convergence helpers
supporting Theorem 1 (`main.tex:228--234`) of Section 2.2 / Appendix A.2 of
`arXiv:2106.02589` across the entire regime `γ ∈ [0, 1 / 2)`:

* Deterministic matrix bounds: `posDef_of_le_rayleigh`, `l2_opNorm_inv_le_of_rayleigh`,
  `abs_trace_inv_sub_trace_inv_le_of_rank_sub_le`,
  `abs_normTrace_inv_sub_normTrace_inv_smul_add_le`,
  `normTrace_inv_sub_one_le_sqrt_frobeniusSq`, `rank_constCols_le_one`,
  `rank_gramMatrix_sub_le_two`, `rank_gramMatrix_merged_sub_le_four`.
* Gaussian matrix splitting and moments: `unsplitRows`, `hasLaw_sub_mean_stdGaussianMatrix`,
  `hasLaw_unsplitRows_stdGaussianMatrix`, `integral_frobeniusSq_stdGaussian_sample_sub_one`.
* Resolvent, rank-lift, and Bai--Silverstein concentration in probability:
  `tendsto_prob_normTrace_inv_stdGaussian_pos`, `tendsto_prob_normTrace_inv_stdGaussian_zero`,
  `tendsto_prob_normTrace_inv_shifted_sub`, `tendsto_prob_quadForm_inv_sub_normTrace`, and
  convergence-in-probability Slutsky arithmetic combinators.

## Source correspondence

* `main.tex` (lines 228--234, 510--577): Theorem 1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set TauCeti.Probability Topology
open scoped BigOperators ENNReal Matrix.Norms.L2Operator Nat NNReal

namespace Papers.arxiv_2106_02589

/-! ### Section 1: Deterministic Rayleigh, Rank-Interlacing, and Frobenius Bounds -/

section DeterministicMatrixBounds

/-- A real symmetric matrix satisfying `c ‖w‖² ≤ wᵀ S w` (`c > 0`) is positive definite. -/
theorem posDef_of_le_rayleigh {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsHermitian)
    {c : ℝ} (hc : 0 < c) (hray : ∀ w : Fin p → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w)) :
    S.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hS fun w hw ↦ ?_
  have hw_ne : ∃ i : Fin p, w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (funext h)
  obtain ⟨i₀, hi₀⟩ := hw_ne
  have hww : 0 < w ⬝ᵥ w := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (w i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  simpa only [star_trivial] using (mul_pos hc hww).trans_le (hray w)

/-- Under `c ‖w‖² ≤ wᵀ S w` (`c > 0`), the inverse satisfies `‖S⁻¹‖ ≤ c⁻¹`. -/
theorem l2_opNorm_inv_le_of_rayleigh {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsHermitian)
    {c : ℝ} (hc : 0 < c) (hray : ∀ w : Fin p → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w)) :
    ‖S⁻¹‖ ≤ c⁻¹ := by
  have hS_pd := posDef_of_le_rayleigh hS hc hray
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun x ↦ ?_
  set y : EuclideanSpace ℝ (Fin p) := Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ x
  have hy_vec : y.ofLp = S⁻¹ *ᵥ x.ofLp := rfl
  have hSy : S *ᵥ y.ofLp = x.ofLp := by
    rw [hy_vec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_unit, Matrix.one_mulVec]
  have hy_norm : y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  have hx_norm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  have hcs_sq : (y.ofLp ⬝ᵥ x.ofLp) ^ 2 ≤ (y.ofLp ⬝ᵥ y.ofLp) * (x.ofLp ⬝ᵥ x.ofLp) := by
    simpa only [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y.ofLp x.ofLp
  have hcs : y.ofLp ⬝ᵥ x.ofLp ≤ ‖y‖ * ‖x‖ := by
    rw [hy_norm, hx_norm, ← mul_pow] at hcs_sq
    exact (abs_le_of_sq_le_sq' hcs_sq (mul_nonneg (norm_nonneg y) (norm_nonneg x))).2
  have hray_y : c * ‖y‖ ^ 2 ≤ y.ofLp ⬝ᵥ x.ofLp := by
    simpa only [hy_norm, hSy] using hray y.ofLp
  have h_le : c * ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := hray_y.trans hcs
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]; positivity
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
    have hc_le : c * ‖y‖ ≤ ‖x‖ := by
      nlinarith
    calc ‖y‖ = c⁻¹ * (c * ‖y‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left hc_le (inv_nonneg.mpr hc.le)

/-- For a positive-semidefinite matrix `B` with `‖B‖ ≤ M`, every sorted eigenvalue lies in
`[0, M]`. -/
private lemma eigenvalues₀_le_of_posSemidef_norm_le {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.PosSemidef) {M : ℝ} (hBM : ‖B‖ ≤ M) (i : Fin (Fintype.card (Fin p))) :
    0 ≤ hB.isHermitian.eigenvalues₀ i ∧ hB.isHermitian.eigenvalues₀ i ≤ M := by
  have hnonneg : 0 ≤ hB.isHermitian.eigenvalues₀ i := hB.eigenvalues₀_nonneg i
  have : Nonempty (Fin p) :=
    Fin.pos_iff_nonempty.mp (by simpa only [Fintype.card_fin] using Fin.pos i)
  have hle0 : hB.isHermitian.eigenvalues₀ i ≤ hB.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hB.isHermitian.eigenvalues₀_antitone (Fin.zero_le i)
  rw [← hB.l2_opNorm_eq_eigenvalues₀_zero] at hle0
  exact ⟨hnonneg, hle0.trans hBM⟩

private lemma trace_eq_sum_eigenvalues₀_fin {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsHermitian) :
    B.trace = ∑ i : Fin (Fintype.card (Fin p)), hB.eigenvalues₀ i := by
  rw [hB.trace_eq_sum_eigenvalues]
  let e : Fin (Fintype.card (Fin p)) ≃ Fin p :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  refine (Equiv.sum_comp e fun j ↦ (hB.eigenvalues j : ℝ)).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.eigenvalues_apply_equivOfCardEq i

/-- **Rank-interlacing inverse trace perturbation bound**: if `A, B` are `p × p` real symmetric
matrices with `c I ≤ A`, `c I ≤ B` (`c > 0`), and `rank(A - B) ≤ r`, then
`|tr(A⁻¹) - tr(B⁻¹)| ≤ r * c⁻¹`. -/
theorem abs_trace_inv_sub_trace_inv_le_of_rank_sub_le {p r : ℕ} {c : ℝ} (hc : 0 < c)
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA_ray : ∀ w : Fin p → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w))
    (hB_ray : ∀ w : Fin p → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (B *ᵥ w))
    (hrank : (A - B).rank ≤ r) :
    |A⁻¹.trace - B⁻¹.trace| ≤ (r : ℝ) * c⁻¹ := by
  have one_sided : ∀ {P Q : Matrix (Fin p) (Fin p) ℝ}, P.IsHermitian → Q.IsHermitian →
      (∀ w, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (P *ᵥ w)) → (∀ w, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w)) →
      (P - Q).rank ≤ r → P⁻¹.trace - Q⁻¹.trace ≤ (r : ℝ) * c⁻¹ := by
    intro P Q hP hQ hP_ray hQ_ray hPQ_rank
    have hP_pd := posDef_of_le_rayleigh hP hc hP_ray
    have hQ_pd := posDef_of_le_rayleigh hQ hc hQ_ray
    have hP_inv_norm := l2_opNorm_inv_le_of_rayleigh hP hc hP_ray
    have hQ_inv_norm := l2_opNorm_inv_le_of_rayleigh hQ hc hQ_ray
    by_cases hpr : p ≤ r
    · have hP_tr_nn : 0 ≤ P⁻¹.trace := hP_pd.inv.posSemidef.trace_nonneg
      have hQ_tr_nn : 0 ≤ Q⁻¹.trace := hQ_pd.inv.posSemidef.trace_nonneg
      have hP_tr_le : P⁻¹.trace ≤ (p : ℝ) * c⁻¹ := by
        have hnt := Matrix.norm_trace_le_card_mul_l2_opNorm P⁻¹
        rw [Fintype.card_fin, Real.norm_of_nonneg hP_tr_nn] at hnt
        exact hnt.trans (mul_le_mul_of_nonneg_left hP_inv_norm (Nat.cast_nonneg p))
      have hp_le_r : (p : ℝ) * c⁻¹ ≤ (r : ℝ) * c⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hpr) (inv_nonneg.mpr hc.le)
      linarith
    · push Not at hpr
      have hrank_inv : (P⁻¹ - Q⁻¹).rank ≤ r := by
        rw [Matrix.rank_inv_sub_inv hP_pd.isUnit hQ_pd.isUnit]
        exact hPQ_rank
      have hPi := hP_pd.inv.isHermitian
      have hQi := hQ_pd.inv.isHermitian
      rw [trace_eq_sum_eigenvalues₀_fin hPi, trace_eq_sum_eigenvalues₀_fin hQi]
      set k : ℕ := p - r
      have hrk : r + k = Fintype.card (Fin p) := by
        rw [Fintype.card_fin]; exact Nat.add_sub_cancel' hpr.le
      have hkr : k + r = Fintype.card (Fin p) := by rw [add_comm, hrk]
      have hsumP : ∑ i : Fin (Fintype.card (Fin p)), hPi.eigenvalues₀ i =
          (∑ i : Fin r, hPi.eigenvalues₀ (finCongr hrk (Fin.castAdd k i))) +
            (∑ j : Fin k, hPi.eigenvalues₀ (finCongr hrk (Fin.natAdd r j))) := by
        rw [← Equiv.sum_comp (finCongr hrk) (fun i ↦ hPi.eigenvalues₀ i)]
        exact Fin.sum_univ_add _
      have hsumQ : ∑ i : Fin (Fintype.card (Fin p)), hQi.eigenvalues₀ i =
          (∑ j : Fin k, hQi.eigenvalues₀ (finCongr hkr (Fin.castAdd r j))) +
            (∑ i : Fin r, hQi.eigenvalues₀ (finCongr hkr (Fin.natAdd k i))) := by
        rw [← Equiv.sum_comp (finCongr hkr) (fun i ↦ hQi.eigenvalues₀ i)]
        exact Fin.sum_univ_add _
      have hhead : ∑ i : Fin r, hPi.eigenvalues₀ (finCongr hrk (Fin.castAdd k i)) ≤
          (r : ℝ) * c⁻¹ := by
        calc ∑ i : Fin r, hPi.eigenvalues₀ (finCongr hrk (Fin.castAdd k i))
            ≤ ∑ _i : Fin r, c⁻¹ := Finset.sum_le_sum fun i _ ↦
                (eigenvalues₀_le_of_posSemidef_norm_le hP_pd.inv.posSemidef hP_inv_norm _).2
          _ = (r : ℝ) * c⁻¹ := by simp
      have hinter : ∑ j : Fin k, hPi.eigenvalues₀ (finCongr hrk (Fin.natAdd r j)) ≤
          ∑ j : Fin k, hQi.eigenvalues₀ (finCongr hkr (Fin.castAdd r j)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine hPi.eigenvalues₀_le_of_rank_sub_le hQi hrank_inv ?_
        simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
        omega
      have htail : 0 ≤ ∑ i : Fin r, hQi.eigenvalues₀ (finCongr hkr (Fin.natAdd k i)) :=
        Finset.sum_nonneg fun i _ ↦
          (eigenvalues₀_le_of_posSemidef_norm_le hQ_pd.inv.posSemidef hQ_inv_norm _).1
      linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hrank_ba : (B - A).rank ≤ r := by rw [← neg_sub A B, Matrix.rank_neg]; exact hrank
    linarith [one_sided hB hA hB_ray hA_ray hrank_ba]
  · exact one_sided hA hB hA_ray hB_ray hrank

/-- Regularization perturbation bound on normalized inverse traces:
`|p⁻¹ tr(S⁻¹) - p⁻¹ tr((S + η I)⁻¹)| ≤ η c⁻²` whenever `c I ≤ S` (`c > 0`, `η > 0`). -/
theorem abs_normTrace_inv_sub_normTrace_inv_smul_add_le {p : ℕ} {c η : ℝ} (hc : 0 < c)
    (hη : 0 < η) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsHermitian)
    (hray : ∀ w : Fin p → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w)) :
    |(p : ℝ)⁻¹ * S⁻¹.trace - (p : ℝ)⁻¹ * (S + η • 1)⁻¹.trace| ≤ η * c⁻¹ ^ 2 := by
  have hS_pd := posDef_of_le_rayleigh hS hc hray
  have hSη_ray : ∀ w : Fin p → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ ((S + η • 1) *ᵥ w) := fun w ↦ by
    have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    linarith [hray w, mul_nonneg hη.le hww]
  have hSη_symm : (S + η • 1).IsHermitian := hS.add (Matrix.isHermitian_one.smul (star_trivial η))
  have hSη_pd := posDef_of_le_rayleigh hSη_symm hc hSη_ray
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
  have hSη_unit : IsUnit (S + η • 1).det := isUnit_iff_ne_zero.mpr hSη_pd.det_pos.ne'
  have hdiff : S⁻¹ - (S + η • 1)⁻¹ = η • (S⁻¹ * (S + η • 1)⁻¹) := by
    calc S⁻¹ - (S + η • 1)⁻¹
        = S⁻¹ * ((S + η • 1) - S) * (S + η • 1)⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc S⁻¹ (S + η • 1),
            Matrix.nonsing_inv_mul _ hS_unit, Matrix.one_mul,
            Matrix.mul_nonsing_inv _ hSη_unit, Matrix.mul_one]
      _ = η • (S⁻¹ * (S + η • 1)⁻¹) := by
          rw [add_sub_cancel_left, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have htr : |(p : ℝ)⁻¹ * S⁻¹.trace - (p : ℝ)⁻¹ * (S + η • 1)⁻¹.trace| =
      ‖((Fintype.card (Fin p) : ℕ) : ℝ)⁻¹ * (S⁻¹ - (S + η • 1)⁻¹).trace‖ := by
    rw [Fintype.card_fin, Real.norm_eq_abs, Matrix.trace_sub, mul_sub]
  rw [htr]
  refine (Matrix.norm_normalized_trace_le_l2_opNorm (S⁻¹ - (S + η • 1)⁻¹)).trans ?_
  rw [hdiff]
  calc ‖η • (S⁻¹ * (S + η • 1)⁻¹)‖
      ≤ ‖η‖ * ‖S⁻¹ * (S + η • 1)⁻¹‖ := Matrix.l2OpNormedAlgebraReal.norm_smul_le _ _
    _ ≤ η * (‖S⁻¹‖ * ‖(S + η • 1)⁻¹‖) := by
        rw [Real.norm_of_nonneg hη.le]
        exact mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) hη.le
    _ ≤ η * (c⁻¹ * c⁻¹) := by
        have h1 := l2_opNorm_inv_le_of_rayleigh hS hc hray
        have h2 := l2_opNorm_inv_le_of_rayleigh hSη_symm hc hSη_ray
        gcongr
    _ = η * c⁻¹ ^ 2 := by ring

/-- Cauchy--Schwarz trace bound for `γ = 0`: under `c I ≤ S` (`c > 0`, `p > 0`),
`|p⁻¹ tr(S⁻¹) - 1| ≤ c⁻¹ * √(p⁻¹ ‖S - 1‖_F²)`. -/
theorem normTrace_inv_sub_one_le_sqrt_frobeniusSq {p : ℕ} (hp : 0 < p) {c : ℝ} (hc : 0 < c)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsHermitian)
    (hray : ∀ w : Fin p → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S *ᵥ w)) :
    |(p : ℝ)⁻¹ * S⁻¹.trace - 1| ≤ c⁻¹ * Real.sqrt ((p : ℝ)⁻¹ * Matrix.frobeniusSq (S - 1)) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hS_pd := posDef_of_le_rayleigh hS hc hray
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
  have htr1 : (p : ℝ)⁻¹ * (1 : Matrix (Fin p) (Fin p) ℝ).trace = 1 := by
    rw [Matrix.trace_one, Fintype.card_fin]; exact inv_mul_cancel₀ hpR.ne'
  have hmat : S⁻¹ - 1 = S⁻¹ * (1 - S) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul _ hS_unit]
  have hsq : |(p : ℝ)⁻¹ * S⁻¹.trace - 1| ^ 2 ≤
      (c⁻¹ * Real.sqrt ((p : ℝ)⁻¹ * Matrix.frobeniusSq (S - 1))) ^ 2 := by
    have heq_tr : (p : ℝ)⁻¹ * S⁻¹.trace - 1 =
        (p : ℝ)⁻¹ * ∑ q : Fin p × Fin p, S⁻¹ q.1 q.2 * (1 - S) q.2 q.1 := by
      calc (p : ℝ)⁻¹ * S⁻¹.trace - 1
          = (p : ℝ)⁻¹ * (S⁻¹ - 1).trace := by rw [Matrix.trace_sub, mul_sub, htr1]
        _ = (p : ℝ)⁻¹ * (S⁻¹ * (1 - S)).trace := by rw [hmat]
        _ = (p : ℝ)⁻¹ * ∑ q : Fin p × Fin p, S⁻¹ q.1 q.2 * (1 - S) q.2 q.1 := by
            congr 1
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun q : Fin p × Fin p ↦ S⁻¹ q.1 q.2) (fun q : Fin p × Fin p ↦ (1 - S) q.2 q.1)
    have hsum1 : ∑ q : Fin p × Fin p, (S⁻¹ q.1 q.2) ^ 2 ≤ (p : ℝ) * c⁻¹ ^ 2 := by
      have hinv_norm := l2_opNorm_inv_le_of_rayleigh hS hc hray
      rw [Fintype.sum_prod_type]
      calc ∑ i : Fin p, ∑ j : Fin p, (S⁻¹ i j) ^ 2
          ≤ ∑ _i : Fin p, ‖S⁻¹‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Matrix.sum_row_sq_le_l2_opNorm_sq S⁻¹ i
        _ = (p : ℝ) * ‖S⁻¹‖ ^ 2 := by simp
        _ ≤ (p : ℝ) * c⁻¹ ^ 2 := by gcongr
    have hsum2 : ∑ q : Fin p × Fin p, ((1 - S) q.2 q.1) ^ 2 = Matrix.frobeniusSq (S - 1) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Matrix.frobeniusSq_def]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.sub_apply]
      ring
    rw [heq_tr, sq_abs, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hpR.le)
      (Matrix.frobeniusSq_nonneg _))]
    calc (p : ℝ)⁻¹ ^ 2 * (∑ q : Fin p × Fin p, S⁻¹ q.1 q.2 * (1 - S) q.2 q.1) ^ 2
        ≤ (p : ℝ)⁻¹ ^ 2 * ((∑ q : Fin p × Fin p, (S⁻¹ q.1 q.2) ^ 2) *
            (∑ q : Fin p × Fin p, ((1 - S) q.2 q.1) ^ 2)) := by gcongr
      _ ≤ (p : ℝ)⁻¹ ^ 2 * (((p : ℝ) * c⁻¹ ^ 2) * Matrix.frobeniusSq (S - 1)) := by
          rw [hsum2]; gcongr; exact Matrix.frobeniusSq_nonneg _
      _ = c⁻¹ ^ 2 * ((p : ℝ)⁻¹ * Matrix.frobeniusSq (S - 1)) := by
          field_simp [hpR.ne']
  have hrhs_nn : 0 ≤ c⁻¹ * Real.sqrt ((p : ℝ)⁻¹ * Matrix.frobeniusSq (S - 1)) :=
    mul_nonneg (inv_nonneg.mpr hc.le) (Real.sqrt_nonneg _)
  nlinarith [abs_nonneg ((p : ℝ)⁻¹ * S⁻¹.trace - 1), hrhs_nn]

/-- Any constant-row `m × p` matrix `1 μᵀ` has rank at most `1`. -/
theorem rank_constCols_le_one (m p : ℕ) (μ : Fin p → ℝ) :
    (Matrix.of fun (_ : Fin m) j ↦ μ j).rank ≤ 1 := by
  rw [Matrix.rank_le_iff_exists_eq_mul]
  refine ⟨Matrix.of fun _ _ ↦ (1 : ℝ), Matrix.of fun _ j ↦ μ j, ?_⟩
  ext i j
  simp [Matrix.mul_apply]

/-- Shifting a `m × p` matrix `Z` by `1 μᵀ` changes its scaled Gram matrix by rank at most `2`. -/
theorem rank_gramMatrix_sub_le_two {m p : ℕ} (s : ℝ) (Z : Matrix (Fin m) (Fin p) ℝ)
    (μ : Fin p → ℝ) :
    (s • ProbabilityTheory.gramMatrix (Z + Matrix.of fun _ j ↦ μ j) -
      s • ProbabilityTheory.gramMatrix Z).rank ≤ 2 := by
  set M : Matrix (Fin m) (Fin p) ℝ := Matrix.of fun _ j ↦ μ j
  set X : Matrix (Fin m) (Fin p) ℝ := Z + M
  have hsmul : ∀ A : Matrix (Fin p) (Fin p) ℝ, (s • A).rank ≤ A.rank := fun A ↦ by
    by_cases hs : s = 0
    · simp [hs]
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (isUnit_iff_ne_zero.mpr hs).mem_nonZeroDivisors]
  rw [← smul_sub]
  refine (hsmul _).trans ?_
  have hgram : ProbabilityTheory.gramMatrix X - ProbabilityTheory.gramMatrix Z =
      Xᵀ * (Xᵀ)ᴴ - Zᵀ * (Zᵀ)ᴴ := by
    simp only [ProbabilityTheory.gramMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose]
  rw [hgram]
  calc (Xᵀ * (Xᵀ)ᴴ - Zᵀ * (Zᵀ)ᴴ).rank
      ≤ 2 * (Xᵀ - Zᵀ).rank := Matrix.rank_mul_conjTranspose_self_sub_mul_conjTranspose_self_le Xᵀ Zᵀ
    _ = 2 * M.rank := by
        rw [← Matrix.transpose_sub, Matrix.rank_transpose,
          show X - Z = M from add_sub_cancel_left Z M]
    _ ≤ 2 * 1 := Nat.mul_le_mul_left 2 (rank_constCols_le_one m p μ)
    _ = 2 := by norm_num

/-- Shifting both clusters of a `2`-cluster design changes the scaled merged Gram matrix by rank at
most `4`. -/
theorem rank_gramMatrix_merged_sub_le_four {p : ℕ} {m : Fin 2 → ℕ} (s : ℝ)
    (Z : ∀ t : Fin 2, Matrix (Fin (m t)) (Fin p) ℝ) (μ : Fin 2 → Fin p → ℝ) :
    (s • ProbabilityTheory.gramMatrix (mergedDesign fun t ↦ Z t + Matrix.of fun _ j ↦ μ t j) -
      s • ProbabilityTheory.gramMatrix (mergedDesign Z)).rank ≤ 4 := by
  rw [gramMatrix_mergedDesign_eq_sum, gramMatrix_mergedDesign_eq_sum, Fin.sum_univ_two,
    Fin.sum_univ_two, smul_add, smul_add]
  have hsplit : (s • gramMatrix (Z 0 + Matrix.of fun _ j ↦ μ 0 j) +
        s • gramMatrix (Z 1 + Matrix.of fun _ j ↦ μ 1 j)) -
      (s • gramMatrix (Z 0) + s • gramMatrix (Z 1)) =
      (s • gramMatrix (Z 0 + Matrix.of fun _ j ↦ μ 0 j) - s • gramMatrix (Z 0)) +
      (s • gramMatrix (Z 1 + Matrix.of fun _ j ↦ μ 1 j) - s • gramMatrix (Z 1)) := by abel
  rw [hsplit]
  exact (Matrix.rank_add_le _ _).trans
    (Nat.add_le_add (rank_gramMatrix_sub_le_two s (Z 0) (μ 0))
      (rank_gramMatrix_sub_le_two s (Z 1) (μ 1)))

/-- Scalar scaling inverse identity for matrices over `ℝ`: `(r • A)⁻¹ = r⁻¹ • A⁻¹` for `r ≠ 0`. -/
theorem inv_smul_eq_inv_smul_inv {p : ℕ} {r : ℝ} (hr : r ≠ 0) (A : Matrix (Fin p) (Fin p) ℝ) :
    (r • A)⁻¹ = r⁻¹ • A⁻¹ := by
  by_cases hdet : IsUnit A.det
  · let : Invertible r := invertibleOfNonzero hr
    rw [Matrix.inv_smul A r hdet, invOf_eq_inv]
  · have hrdet : ¬ IsUnit (r • A).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff]
      exact fun h ↦ hdet h.2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      Matrix.nonsing_inv_apply_not_isUnit _ hrdet, smul_zero]

end DeterministicMatrixBounds

/-! ### Section 2: Gaussian Matrix Decomposition, Unsplitting, and Frobenius Second Moment -/

section GaussianMatrixHelpers

/-- Vertically stack an `m₀ × p` matrix on top of an `m₁ × p` matrix into `(m₀ + m₁) × p`. -/
@[nolint defsWithUnderscore]
def unsplitRows {m₀ m₁ p : ℕ} (A : Matrix (Fin m₀) (Fin p) ℝ) (B : Matrix (Fin m₁) (Fin p) ℝ) :
    Matrix (Fin (m₀ + m₁)) (Fin p) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun i₀ ↦ A i₀ j) (fun i₁ ↦ B i₁ j) (finSumFinEquiv.symm i)

@[simp, grind =]
lemma unsplitRows_apply {m₀ m₁ p : ℕ} (A : Matrix (Fin m₀) (Fin p) ℝ)
    (B : Matrix (Fin m₁) (Fin p) ℝ) (i : Fin (m₀ + m₁)) (j : Fin p) :
    unsplitRows A B i j =
      Sum.elim (fun i₀ ↦ A i₀ j) (fun i₁ ↦ B i₁ j) (finSumFinEquiv.symm i) := by rfl

lemma gramMatrix_unsplitRows {m₀ m₁ p : ℕ} (A : Matrix (Fin m₀) (Fin p) ℝ)
    (B : Matrix (Fin m₁) (Fin p) ℝ) :
    ProbabilityTheory.gramMatrix (unsplitRows A B) =
      ProbabilityTheory.gramMatrix A + ProbabilityTheory.gramMatrix B := by
  ext j l
  simp only [ProbabilityTheory.gramMatrix_apply, Matrix.add_apply]
  let g : Fin (m₀ + m₁) → ℝ := fun i ↦ unsplitRows A B i j * unsplitRows A B i l
  calc ∑ i : Fin (m₀ + m₁), g i
      = ∑ q : Fin m₀ ⊕ Fin m₁, g (finSumFinEquiv q) :=
        (Equiv.sum_comp finSumFinEquiv g).symm
    _ = (∑ i₀ : Fin m₀, g (finSumFinEquiv (.inl i₀))) +
          (∑ i₁ : Fin m₁, g (finSumFinEquiv (.inr i₁))) := Fintype.sum_sum_type _
    _ = ∑ i : Fin m₀, A i j * A i l + ∑ i : Fin m₁, B i j * B i l := by
        simp [g, unsplitRows_apply]

lemma gramMatrix_unsplitRows_eq_merged {p : ℕ} {m : Fin 2 → ℕ}
    (Z : ∀ t : Fin 2, Matrix (Fin (m t)) (Fin p) ℝ) :
    ProbabilityTheory.gramMatrix (unsplitRows (Z 0) (Z 1)) =
      ProbabilityTheory.gramMatrix (mergedDesign Z) := by
  rw [gramMatrix_unsplitRows, gramMatrix_mergedDesign_eq_sum, Fin.sum_univ_two]

/-- Subtracting the constant mean matrix `1 μᵀ` from a `matrixNormalMeasure (1 μᵀ) 1 1` matrix
yields `stdGaussianMatrix m p`. -/
theorem hasLaw_sub_mean_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {μ : Fin p → ℝ} {X : Ω → Matrix (Fin m) (Fin p) ℝ}
    (hX : HasLaw X (matrixNormalMeasure (Matrix.of fun _ j ↦ μ j) 1 1) P) :
    HasLaw (fun ω ↦ X ω - Matrix.of fun _ j ↦ μ j) (stdGaussianMatrix m p) P := by
  set M : Matrix (Fin m) (Fin p) ℝ := Matrix.of fun _ j ↦ μ j
  have hshift : matrixNormalMeasure M 1 1 = (stdGaussianMatrix m p).map (fun Z ↦ Z + M) := by
    have h1 := map_mul_mul_add_matrixNormalMeasure (0 : Matrix (Fin m) (Fin p) ℝ)
      Matrix.PosSemidef.one Matrix.PosSemidef.one 1 1 M
    simpa [stdGaussianMatrix_def] using h1.symm
  have hsub_m : Measurable (fun Y : Matrix (Fin m) (Fin p) ℝ ↦ Y - M) := measurable_id.sub_const M
  have hadd_m : Measurable (fun Z : Matrix (Fin m) (Fin p) ℝ ↦ Z + M) := measurable_id.add_const M
  refine ⟨hsub_m.comp_aemeasurable hX.aemeasurable, ?_⟩
  change P.map ((fun Y ↦ Y - M) ∘ X) = stdGaussianMatrix m p
  rw [← AEMeasurable.map_map_of_aemeasurable hsub_m.aemeasurable hX.aemeasurable, hX.map_eq,
    hshift, Measure.map_map hsub_m hadd_m]
  simp [Function.comp_def]

/-- Combining two independent standard Gaussian row-blocks `Z₀` (`m₀ × p`) and `Z₁` (`m₁ × p`) via
`unsplitRows` yields `stdGaussianMatrix (m₀ + m₁) p`. -/
theorem hasLaw_unsplitRows_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m₀ m₁ p : ℕ}
    {Z₀ : Ω → Matrix (Fin m₀) (Fin p) ℝ} {Z₁ : Ω → Matrix (Fin m₁) (Fin p) ℝ}
    (h0 : HasLaw Z₀ (stdGaussianMatrix m₀ p) P) (h1 : HasLaw Z₁ (stdGaussianMatrix m₁ p) P)
    (hind : IndepFun Z₀ Z₁ P) :
    HasLaw (fun ω ↦ unsplitRows (Z₀ ω) (Z₁ ω)) (stdGaussianMatrix (m₀ + m₁) p) P := by
  let toF : Matrix (Fin (m₀ + m₁)) (Fin p) ℝ →
      Matrix (Fin m₀) (Fin p) ℝ × Matrix (Fin m₁) (Fin p) ℝ :=
    fun G ↦ (G.submatrix (Fin.castAdd m₁) id, G.submatrix (Fin.natAdd m₀) id)
  let invF : Matrix (Fin m₀) (Fin p) ℝ × Matrix (Fin m₁) (Fin p) ℝ →
      Matrix (Fin (m₀ + m₁)) (Fin p) ℝ :=
    fun q ↦ unsplitRows q.1 q.2
  have hto : Measurable toF :=
    (Matrix.measurable_iff.mpr fun i j ↦
      Matrix.measurable_apply (i := Fin.castAdd m₁ i) (j := j)).prodMk
    (Matrix.measurable_iff.mpr fun i j ↦
      Matrix.measurable_apply (i := Fin.natAdd m₀ i) (j := j))
  have hinv : Measurable invF := Matrix.measurable_iff.mpr fun i j ↦ by
    obtain ⟨k | k, hik⟩ := finSumFinEquiv.surjective i
    · have hsym : finSumFinEquiv.symm i = Sum.inl k := by
        rw [← hik, Equiv.symm_apply_apply]
      have hfn : (fun q ↦ invF q i j) = fun q ↦ q.1 k j := by
        ext q; simp [invF, unsplitRows_apply, hsym]
      rw [hfn]
      exact (Matrix.measurable_apply (i := k) (j := j)).comp measurable_fst
    · have hsym : finSumFinEquiv.symm i = Sum.inr k := by
        rw [← hik, Equiv.symm_apply_apply]
      have hfn : (fun q ↦ invF q i j) = fun q ↦ q.2 k j := by
        ext q; simp [invF, unsplitRows_apply, hsym]
      rw [hfn]
      exact (Matrix.measurable_apply (i := k) (j := j)).comp measurable_snd
  let splitEquiv : Matrix (Fin (m₀ + m₁)) (Fin p) ℝ ≃ᵐ
      Matrix (Fin m₀) (Fin p) ℝ × Matrix (Fin m₁) (Fin p) ℝ :=
    { toFun := toF
      invFun := invF
      left_inv := fun G ↦ by
        ext i j
        obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective i <;> simp [toF, invF, unsplitRows_apply]
      right_inv := fun q ↦ by
        refine Prod.ext ?_ ?_ <;> ext i j <;> simp [toF, invF, unsplitRows_apply]
      measurable_toFun := hto
      measurable_invFun := hinv }
  have hmp_unsplit : MeasurePreserving (fun q ↦ unsplitRows q.1 q.2)
      ((stdGaussianMatrix m₀ p).prod (stdGaussianMatrix m₁ p)) (stdGaussianMatrix (m₀ + m₁) p) :=
    (measurePreserving_splitRows_stdGaussianMatrix m₀ m₁ p).symm splitEquiv
  have hpair : HasLaw (fun ω ↦ (Z₀ ω, Z₁ ω))
      ((stdGaussianMatrix m₀ p).prod (stdGaussianMatrix m₁ p)) P := by
    refine ⟨h0.aemeasurable.prodMk h1.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map h0.aemeasurable h1.aemeasurable).mp hind,
      h0.map_eq, h1.map_eq]
  exact hmp_unsplit.fun_comp_hasLaw hpair

/-- Entries of a `stdGaussianMatrix m p` random matrix are jointly independent with standard real
Gaussian marginal laws. -/
theorem iIndepFun_and_hasLaw_entries_of_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ}
    {Z : Ω → Matrix (Fin m) (Fin p) ℝ} (hZ : HasLaw Z (stdGaussianMatrix m p) P) :
    iIndepFun (fun ij : Fin m × Fin p ↦ fun ω ↦ Z ω ij.1 ij.2) P ∧
      ∀ i j, HasLaw (fun ω ↦ Z ω i j) (gaussianReal 0 1) P := by
  let e : Matrix (Fin m) (Fin p) ℝ → Fin m × Fin p → ℝ := fun M q ↦ M q.1 q.2
  have he : Measurable e := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  have hmap_all : P.map (e ∘ Z) =
      Measure.pi fun _ : Fin m × Fin p ↦ gaussianReal 0 1 := by
    rw [← AEMeasurable.map_map_of_aemeasurable he.aemeasurable hZ.aemeasurable, hZ.map_eq,
      (measurePreserving_entry_stdGaussianMatrix m p).map_eq]
  have hZ_entry : ∀ i j, HasLaw (fun ω ↦ Z ω i j) (gaussianReal 0 1) P := fun i j ↦ by
    refine ⟨Matrix.measurable_apply.comp_aemeasurable hZ.aemeasurable, ?_⟩
    change P.map ((Function.eval (i, j)) ∘ (e ∘ Z)) = gaussianReal 0 1
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply _).aemeasurable
        (he.comp_aemeasurable hZ.aemeasurable), hmap_all,
      (measurePreserving_eval (fun _ : Fin m × Fin p ↦ gaussianReal 0 1) (i, j)).map_eq]
  have hind : iIndepFun (fun ij : Fin m × Fin p ↦ fun ω ↦ Z ω ij.1 ij.2) P :=
    (iIndepFun_iff_map_fun_eq_pi_map (f := fun ij : Fin m × Fin p ↦ fun ω ↦ Z ω ij.1 ij.2)
      fun ij ↦ (hZ_entry ij.1 ij.2).aemeasurable).mpr <| by
      change P.map (e ∘ Z) = _
      rw [hmap_all]
      congr 1; funext ij; exact (hZ_entry ij.1 ij.2).map_eq.symm
  exact ⟨hind, hZ_entry⟩

private lemma hasLaw_gaussianReal_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) :
    Integrable X P ∧ ∫ ω, X ω ∂P = 0 ∧
      Integrable (fun ω ↦ X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P = 1 ∧
      Integrable (fun ω ↦ X ω ^ 4) P ∧ ∫ ω, X ω ^ 4 ∂P = 3 ∧
      Integrable (fun ω ↦ X ω ^ 8) P ∧ ∫ ω, X ω ^ 8 ∂P = 105 := by
  have hint_pow : ∀ n : ℕ, Integrable (fun ω ↦ X ω ^ n) P := fun n ↦ by
    have hm : MemLp (id : ℝ → ℝ) n (gaussianReal 0 1) := memLp_id_gaussianReal n
    have hgn : Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1) := by
      have h1 := hm.integrable_norm_pow'
      refine h1.mono' (continuous_pow n).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
      simp [Real.norm_eq_abs]
    have hint_map : Integrable (fun x : ℝ ↦ x ^ n) (P.map X) := by rwa [hX.map_eq]
    exact (integrable_map_measure (continuous_pow n).aestronglyMeasurable hX.aemeasurable).mp
      hint_map
  have heval_pow : ∀ n : ℕ, ∫ ω, X ω ^ n ∂P = ∫ x : ℝ, x ^ n ∂gaussianReal 0 1 := fun n ↦ by
    rw [← integral_map hX.aemeasurable (continuous_pow n).aestronglyMeasurable, hX.map_eq]
  have h1 := hint_pow 1
  have h2 := hint_pow 2
  have h4 := hint_pow 4
  have h8 := hint_pow 8
  refine ⟨by simpa using h1, ?_, h2, ?_, h4, ?_, h8, ?_⟩
  · simpa using (heval_pow 1).trans (by simp [integral_id_gaussianReal])
  · exact (heval_pow 2).trans (by simp [integral_sq_gaussianReal])
  · exact (heval_pow 4).trans (by
      simpa using integral_sub_pow_two_mul_gaussianReal 0 1 2)
  · exact (heval_pow 8).trans (by
      have h := integral_sub_pow_two_mul_gaussianReal 0 1 4
      have h7 : (2 * 4 - 1 : ℕ)‼ = 105 := by norm_num [Nat.doubleFactorial]
      simpa [h7] using h)

/-- Exact expected squared Frobenius error of the centered standard Gaussian sample covariance:
`E[‖m⁻¹ Zᵀ Z - I‖_F²] = p (p + 1) / m`. -/
theorem integral_frobeniusSq_stdGaussian_sample_sub_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m p : ℕ} (hm : 0 < m)
    {Z : Ω → Matrix (Fin m) (Fin p) ℝ} (hZ : HasLaw Z (stdGaussianMatrix m p) P) :
    Integrable (fun ω ↦ Matrix.frobeniusSq ((m : ℝ)⁻¹ • gramMatrix (Z ω) - 1)) P ∧
      ∫ ω, Matrix.frobeniusSq ((m : ℝ)⁻¹ • gramMatrix (Z ω) - 1) ∂P =
        (p : ℝ) * ((p : ℝ) + 1) / (m : ℝ) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hZ_indep, hZ_entry⟩ := iIndepFun_and_hasLaw_entries_of_stdGaussianMatrix hZ
  have hm_all : ∀ r i, Integrable (fun ω ↦ Z ω r i) P ∧ ∫ ω, Z ω r i ∂P = 0 ∧
      Integrable (fun ω ↦ Z ω r i ^ 2) P ∧ ∫ ω, Z ω r i ^ 2 ∂P = 1 ∧
      Integrable (fun ω ↦ Z ω r i ^ 4) P ∧ ∫ ω, Z ω r i ^ 4 ∂P = 3 := fun r i ↦ by
    obtain ⟨a, b, c, d, e, f, _, _⟩ := hasLaw_gaussianReal_moments (hZ_entry r i)
    exact ⟨a, b, c, d, e, f⟩
  have hmem4 : ∀ r i, MemLp (fun ω ↦ Z ω r i) 4 P := fun r i ↦
    (hZ_entry r i).memLp (memLp_id_gaussianReal' 4 (by norm_num))
  have hentry_int_sq : ∀ i j : Fin p,
      Integrable (fun ω ↦ (((m : ℝ)⁻¹ • gramMatrix (Z ω) - 1) i j) ^ 2) P ∧
      ∫ ω, (((m : ℝ)⁻¹ • gramMatrix (Z ω) - 1) i j) ^ 2 ∂P =
        (m : ℝ)⁻¹ * (if i = j then (2 : ℝ) else 1) := by
    have : ENNReal.HolderTriple 4 4 2 :=
      ⟨by rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
        ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
    intro i j
    let Y : Fin m → Ω → ℝ := fun r ω ↦ Z ω r i * Z ω r j - if i = j then 1 else 0
    have hY_mem : ∀ r, MemLp (Y r) 2 P := fun r ↦ by
      have hmul : MemLp (fun ω ↦ Z ω r i * Z ω r j) 2 P :=
        (hmem4 r i).fun_mul (hmem4 r j)
      exact hmul.sub (memLp_const _)
    have hY_mean : ∀ r, ∫ ω, Y r ω ∂P = 0 := fun r ↦ by
      have hprod_int : Integrable (fun ω ↦ Z ω r i * Z ω r j) P :=
        ((hmem4 r i).fun_mul (hmem4 r j)).integrable one_le_two
      rw [show Y r = fun ω ↦ Z ω r i * Z ω r j - if i = j then 1 else 0 from rfl,
        integral_sub hprod_int (integrable_const _), integral_const, probReal_univ, one_smul]
      by_cases hij : i = j
      · subst hij
        simp_rw [← sq]
        rw [(hm_all r i).2.2.2.1]
        simp
      · have hind_ij : IndepFun (fun ω ↦ Z ω r i) (fun ω ↦ Z ω r j) P :=
          hZ_indep.indepFun (i := (r, i)) (j := (r, j)) (fun h ↦ hij (congrArg Prod.snd h))
        rw [hind_ij.integral_fun_mul_eq_mul_integral
            (hZ_entry r i).aemeasurable.aestronglyMeasurable
            (hZ_entry r j).aemeasurable.aestronglyMeasurable,
          (hm_all r i).2.1, (hm_all r j).2.1, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij, sub_zero]
    have hY_indep : Pairwise fun r₁ r₂ : Fin m ↦ IndepFun (Y r₁) (Y r₂) P := by
      intro r₁ r₂ hr
      let S₁ : Finset (Fin m × Fin p) := {(r₁, i), (r₁, j)}
      let S₂ : Finset (Fin m × Fin p) := {(r₂, i), (r₂, j)}
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
        rcases hq1 with rfl | rfl <;> rcases hq2 with h | h <;> exact hr (congrArg Prod.fst h)
      let f₁ : (S₁ → ℝ) → ℝ := fun f ↦
        f ⟨(r₁, i), by simp [S₁]⟩ * f ⟨(r₁, j), by simp [S₁]⟩ - if i = j then 1 else 0
      let f₂ : (S₂ → ℝ) → ℝ := fun f ↦
        f ⟨(r₂, i), by simp [S₂]⟩ * f ⟨(r₂, j), by simp [S₂]⟩ - if i = j then 1 else 0
      have hf₁ : Measurable f₁ := by
        dsimp only [f₁]
        exact ((measurable_pi_apply (⟨(r₁, i), by simp [S₁]⟩ : S₁)).mul
          (measurable_pi_apply (⟨(r₁, j), by simp [S₁]⟩ : S₁))).sub measurable_const
      have hf₂ : Measurable f₂ := by
        dsimp only [f₂]
        exact ((measurable_pi_apply (⟨(r₂, i), by simp [S₂]⟩ : S₂)).mul
          (measurable_pi_apply (⟨(r₂, j), by simp [S₂]⟩ : S₂))).sub measurable_const
      exact (hZ_indep.indepFun_finset₀ S₁ S₂ hdisj
        (fun q ↦ (hZ_entry q.1 q.2).aemeasurable)).comp hf₁ hf₂
    have hY_var : ∀ r, ∫ ω, Y r ω ^ 2 ∂P = if i = j then (2 : ℝ) else 1 := fun r ↦ by
      by_cases hij : i = j
      · subst hij
        let Xri : Ω → ℝ := fun ω ↦ Z ω r i
        have heq : (fun ω ↦ Y r ω ^ 2) = fun ω ↦ (Xri ω ^ 4 - 2 * Xri ω ^ 2) + 1 := by
          ext ω; simp only [Y, Xri, ↓reduceIte]; ring
        rw [heq, integral_add (f := fun ω ↦ Xri ω ^ 4 - 2 * Xri ω ^ 2) (g := fun _ ↦ (1 : ℝ))
            ((hm_all r i).2.2.2.2.1.sub ((hm_all r i).2.2.1.const_mul 2)) (integrable_const 1),
          integral_sub (f := fun ω ↦ Xri ω ^ 4) (g := fun ω ↦ 2 * Xri ω ^ 2)
            (hm_all r i).2.2.2.2.1 ((hm_all r i).2.2.1.const_mul 2),
          integral_const_mul, integral_const, probReal_univ, one_smul,
          (hm_all r i).2.2.2.2.2, (hm_all r i).2.2.2.1]
        norm_num
      · have hind_sq : IndepFun (fun ω ↦ Z ω r i ^ 2) (fun ω ↦ Z ω r j ^ 2) P :=
          (hZ_indep.indepFun (i := (r, i)) (j := (r, j))
            (fun h ↦ hij (congrArg Prod.snd h))).comp (measurable_id.pow_const 2)
            (measurable_id.pow_const 2)
        have hite : (if i = j then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hij
        have heq : (fun ω ↦ Y r ω ^ 2) = fun ω ↦ Z ω r i ^ 2 * Z ω r j ^ 2 := by
          ext ω; simp only [Y, hite, sub_zero]; ring
        rw [heq, hind_sq.integral_fun_mul_eq_mul_integral
            ((hZ_entry r i).aemeasurable.pow_const 2).aestronglyMeasurable
            ((hZ_entry r j).aemeasurable.pow_const 2).aestronglyMeasurable,
          (hm_all r i).2.2.2.1, (hm_all r j).2.2.2.1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        ring
    have hdiff : ∀ ω, ((m : ℝ)⁻¹ • gramMatrix (Z ω) - 1) i j =
        (m : ℝ)⁻¹ * ∑ r : Fin m, Y r ω := fun ω ↦ by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gramMatrix_apply,
        Matrix.one_apply, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hmR.ne', one_mul]
    have heq_entry : (fun ω ↦ (((m : ℝ)⁻¹ • gramMatrix (Z ω) - 1) i j) ^ 2) =
        fun ω ↦ (m : ℝ)⁻¹ ^ 2 * (∑ r : Fin m, Y r ω) ^ 2 := by
      ext ω; rw [hdiff ω, mul_pow]
    have hsum_mem : MemLp (fun ω ↦ ∑ r : Fin m, Y r ω) 2 P :=
      (memLp_finsetSum' Finset.univ fun r _ ↦ hY_mem r).ae_eq
        (.of_forall fun ω ↦ by simp [Finset.sum_apply])
    have hint_sq : Integrable (fun ω ↦ (((m : ℝ)⁻¹ • gramMatrix (Z ω) - 1) i j) ^ 2) P := by
      rw [heq_entry]
      exact (hsum_mem.integrable_sq).const_mul _
    refine ⟨hint_sq, ?_⟩
    rw [heq_entry, integral_const_mul]
    have hvar_sum : Var[fun ω ↦ ∑ r : Fin m, Y r ω; P] =
        ∫ ω, (∑ r : Fin m, Y r ω) ^ 2 ∂P := by
      rw [ProbabilityTheory.variance_eq_sub hsum_mem,
        integral_finsetSum Finset.univ fun r _ ↦ (hY_mem r).integrable one_le_two]
      simp_rw [hY_mean, Finset.sum_const_zero, zero_pow two_ne_zero, sub_zero]
      rfl
    rw [← hvar_sum, ProbabilityTheory.variance_fun_sum hY_mem]
    have hcov_diag : ∀ r : Fin m, cov[Y r, Y r; P] = if i = j then (2 : ℝ) else 1 := fun r ↦ by
      rw [ProbabilityTheory.covariance_self (hY_mem r).aemeasurable,
        ProbabilityTheory.variance_eq_sub (hY_mem r), hY_mean r, zero_pow two_ne_zero, sub_zero]
      exact hY_var r
    have hcov_off : ∀ {r₁ r₂ : Fin m}, r₁ ≠ r₂ → cov[Y r₁, Y r₂; P] = 0 := fun {r₁ r₂} hr ↦
      (hY_indep hr).covariance_eq_zero (hY_mem r₁) (hY_mem r₂)
    have hsum_cov : (∑ r₁ : Fin m, ∑ r₂ : Fin m, cov[Y r₁, Y r₂; P]) =
        (m : ℝ) * (if i = j then (2 : ℝ) else 1) := by
      calc ∑ r₁ : Fin m, ∑ r₂ : Fin m, cov[Y r₁, Y r₂; P]
          = ∑ r₁ : Fin m, cov[Y r₁, Y r₁; P] := by
            refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
            exact Finset.sum_eq_single r₁ (fun r₂ _ hne ↦ hcov_off hne.symm)
              (fun h ↦ absurd (Finset.mem_univ r₁) h)
        _ = (m : ℝ) * (if i = j then (2 : ℝ) else 1) := by
            simp [hcov_diag]
    rw [hsum_cov]
    field_simp [hmR.ne']
  have hint_frob :
      Integrable (fun ω ↦ Matrix.frobeniusSq ((m : ℝ)⁻¹ • gramMatrix (Z ω) - 1)) P := by
    simp_rw [Matrix.frobeniusSq_def]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hentry_int_sq i j).1
  refine ⟨hint_frob, ?_⟩
  simp_rw [Matrix.frobeniusSq_def]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hentry_int_sq i j).1]
  have hrow : ∀ i : Fin p,
      ∫ ω, ∑ j : Fin p, (((m : ℝ)⁻¹ • gramMatrix (Z ω) - 1) i j) ^ 2 ∂P =
        (m : ℝ)⁻¹ * ((p : ℝ) + 1) := fun i ↦ by
    calc ∫ ω, ∑ j : Fin p, (((m : ℝ)⁻¹ • gramMatrix (Z ω) - 1) i j) ^ 2 ∂P
        = ∑ j : Fin p, ∫ ω, (((m : ℝ)⁻¹ • gramMatrix (Z ω) - 1) i j) ^ 2 ∂P :=
          integral_finsetSum Finset.univ fun j _ ↦ (hentry_int_sq i j).1
      _ = ∑ j : Fin p, (m : ℝ)⁻¹ * (if i = j then (2 : ℝ) else 1) :=
          Finset.sum_congr rfl fun j _ ↦ (hentry_int_sq i j).2
      _ = (m : ℝ)⁻¹ * ∑ j : Fin p, (if i = j then (2 : ℝ) else 1) := (Finset.mul_sum _ _ _).symm
      _ = (m : ℝ)⁻¹ * ((p : ℝ) + 1) := by
          congr 1
          have hsplit : (∑ j : Fin p, if i = j then (2 : ℝ) else 1) =
              ∑ j : Fin p, ((1 : ℝ) + if i = j then 1 else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> norm_num
          rw [hsplit, Finset.sum_add_distrib]
          simp
  trans ∑ _i : Fin p, (m : ℝ)⁻¹ * ((p : ℝ) + 1)
  · exact Finset.sum_congr rfl fun i _ ↦ hrow i
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end GaussianMatrixHelpers

/-! ### Section 3: Trace Resolvent Limits, Rank Lift, and Bai--Silverstein Lift -/

section ResolventAndQuadraticConcentration

private lemma matrixTraceNorm_inv_card_smul_one_le (p : ℕ) :
    matrixTraceNorm (((p : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) ≤ 1 := by
  by_cases hp : p = 0
  · subst hp
    have h0 : (((0 : ℕ) : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := by simp
    rw [h0, matrixTraceNorm_zero]; exact zero_le_one
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  let e : Fin p → Fin p → ℂ := fun i j ↦ if j = i then 1 else 0
  have h1 : (1 : Matrix (Fin p) (Fin p) ℂ) = ∑ i : Fin p, Matrix.vecMulVec (e i) (star (e i)) := by
    ext a b
    simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, e, Pi.star_apply]
    have hstar : ∀ i : Fin p, star (if b = i then (1 : ℂ) else 0) =
        if b = i then (1 : ℂ) else 0 := fun i ↦ by split_ifs <;> simp
    simp_rw [hstar]
    rw [Finset.sum_eq_single a (fun i _ hi ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi, zero_mul]) (by simp)]
    simp [eq_comm]
  have hsmul : (((p : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)) =
      ∑ i : Fin p, ((p : ℝ)⁻¹ : ℂ) • Matrix.vecMulVec (e i) (star (e i)) := by
    rw [h1, Finset.smul_sum]
  let ν : Seminorm ℂ (EuclideanSpace ℂ (Fin p) →ₗ[ℂ] EuclideanSpace ℂ (Fin p)) :=
    (TauCeti.UnitarilyInvariantSeminorm.nuclear ℂ
      (EuclideanSpace ℂ (Fin p)) (EuclideanSpace ℂ (Fin p))).toSeminorm
  have hν_sum : ∀ (s : Finset (Fin p))
      (f : Fin p → EuclideanSpace ℂ (Fin p) →ₗ[ℂ] EuclideanSpace ℂ (Fin p)),
      ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [map_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add ν _ _).trans (by gcongr)
  have hlin : ((((p : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin) =
      ∑ i : Fin p, ((p : ℝ)⁻¹ : ℂ) •
        (Matrix.vecMulVec (e i) (star (e i))).toEuclideanLin := by
    rw [hsmul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearEquiv.map_smul]
  calc matrixTraceNorm (((p : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ))
      = ν ((((p : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ)).toEuclideanLin) :=
        matrixTraceNorm_def _
    _ = ν (∑ i : Fin p, ((p : ℝ)⁻¹ : ℂ) •
          (Matrix.vecMulVec (e i) (star (e i))).toEuclideanLin) := by rw [hlin]
    _ ≤ ∑ i : Fin p, ν (((p : ℝ)⁻¹ : ℂ) •
          (Matrix.vecMulVec (e i) (star (e i))).toEuclideanLin) := hν_sum _ _
    _ = ∑ i : Fin p, (p : ℝ)⁻¹ * matrixTraceNorm (Matrix.vecMulVec (e i) (star (e i))) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpR.le,
          matrixTraceNorm_def]
        rfl
    _ = ∑ _i : Fin p, (p : ℝ)⁻¹ * 1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [matrixTraceNorm_vecMulVec]
        have hsum_e : ∑ a : Fin p, ‖e i a‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [e, ha]) (by simp)]
          simp [e]
        rw [hsum_e, Real.sqrt_one, mul_one]
    _ = 1 := by
        simp [mul_inv_cancel₀ hpR.ne']

private lemma tendsto_isotropicDetScalar_neg_zero {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    Tendsto (fun η : ℝ ↦ (isotropicDetScalar κ (-(η : ℂ))).re) (𝓝[>] 0) (𝓝 (1 - κ)⁻¹) := by
  let g : ℝ → ℝ := fun η ↦ ((1 - κ + η + Real.sqrt ((1 - κ - η) ^ 2 + 4 * η)) / 2)⁻¹
  have hg_cont : ContinuousAt g 0 := by
    have hden_ne : (1 - κ + 0 + Real.sqrt ((1 - κ - 0) ^ 2 + 4 * 0)) / 2 ≠ 0 := by
      have hsq : Real.sqrt ((1 - κ) ^ 2) = 1 - κ := Real.sqrt_sq (sub_nonneg.mpr hκ1.le)
      simp only [sub_zero, mul_zero, add_zero, hsq]
      linarith
    exact ((ContinuousAt.div (by fun_prop) continuousAt_const (by norm_num)).inv₀ hden_ne)
  have hg_val : g 0 = (1 - κ)⁻¹ := by
    have hsq : Real.sqrt ((1 - κ) ^ 2) = 1 - κ := Real.sqrt_sq (sub_nonneg.mpr hκ1.le)
    simp only [g, sub_zero, mul_zero, add_zero, hsq]
    ring_nf
  have hlim_g : Tendsto g (𝓝[>] 0) (𝓝 (1 - κ)⁻¹) := by
    rw [← hg_val]
    exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim_g.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη_pos : 0 < η := hη
  have hneg : -η < 0 := neg_lt_zero.mpr hη_pos
  have hof : companionMPStieltjes κ (-(η : ℂ)) = (companionMPStieltjesReal κ (-η) : ℂ) := by
    simpa using companionMPStieltjes_ofReal κ (-η)
  rw [isotropicDetScalar_def, hof]
  have hre_eq : (-(-(η : ℂ)) * (companionMPStieltjesReal κ (-η) : ℂ) - -(η : ℂ))⁻¹ =
      (((η * companionMPStieltjesReal κ (-η) + η)⁻¹ : ℝ) : ℂ) := by
    push_cast; ring
  rw [hre_eq, Complex.ofReal_re]
  have hcomp := companionMPStieltjesReal_eq hκ0 hneg
  have heq : η * companionMPStieltjesReal κ (-η) + η =
      (1 - κ + η + Real.sqrt ((1 - κ - η) ^ 2 + 4 * η)) / 2 := by
    rw [hcomp]
    rw [show (1 - κ + -η) ^ 2 - 4 * -η = (1 - κ - η) ^ 2 + 4 * η by ring]
    field_simp [hη_pos.ne']
    ring
  rw [heq]

/-- **Centered positive-`κ` trace limit**: for `0 < κ < 1`, `m k → ∞`, `p k / m k → κ`, and
`Z k ~ stdGaussianMatrix (m k) (p k)`,
`p k⁻¹ tr(((m k)⁻¹ Z kᵀ Z k)⁻¹) →_P (1 - κ)⁻¹`. -/
theorem tendsto_prob_normTrace_inv_stdGaussian_pos {p m : ℕ → ℕ} {κ : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hp : Tendsto p atTop atTop) (hm : Tendsto m atTop atTop)
    (hpm : Tendsto (fun k ↦ (p k : ℝ) / m k) atTop (𝓝 κ))
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {Z : ∀ k, Ω k → Matrix (Fin (m k)) (Fin (p k)) ℝ}
    (hZ : ∀ k, HasLaw (Z k) (stdGaussianMatrix (m k) (p k)) (P k)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P k).real {ω | ε ≤
      |(p k : ℝ)⁻¹ * (((m k : ℝ)⁻¹ • gramMatrix (Z k ω))⁻¹).trace - (1 - κ)⁻¹|}) atTop (𝓝 0) := by
  intro ε hε
  set c : ℝ := ((1 - κ) / (4 * Real.exp 1)) ^ 2
  have hZ_mn : ∀ k, HasLaw (Z k)
      (matrixNormalMeasure (Matrix.of fun (_ : Fin (m k)) (_ : Fin (p k)) ↦ (0 : ℝ)) 1 1)
      (P k) := fun k ↦ by
    have h0 : (Matrix.of fun (_ : Fin (m k)) (_ : Fin (p k)) ↦ (0 : ℝ)) = 0 := by ext; rfl
    rw [h0, ← stdGaussianMatrix_def]
    exact hZ k
  obtain ⟨hc_pos, hc_tend⟩ := tendsto_prob_minEigenvalue_cluster_ge hκ1 hp hm hpm
    (μ := fun _ _ ↦ 0) hZ_mn
  have heta_ex : ∃ η > 0, η * c⁻¹ ^ 2 < ε / 3 ∧
      |(isotropicDetScalar κ (-(η : ℂ))).re - (1 - κ)⁻¹| < ε / 3 := by
    have hcont := (tendsto_isotropicDetScalar_neg_zero hκ0 hκ1).eventually
      (Metric.ball_mem_nhds (1 - κ)⁻¹ (by positivity : 0 < ε / 3))
    rw [eventually_nhdsWithin_iff] at hcont
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.mem_nhds_iff.mp hcont
    set η : ℝ := min (δ / 2) (ε * c ^ 2 / 4)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (by positivity)
    refine ⟨η, hη_pos, ?_, ?_⟩
    · have hle : η ≤ ε * c ^ 2 / 4 := min_le_right _ _
      have hc_ne : c ≠ 0 := hc_pos.ne'
      calc η * c⁻¹ ^ 2 ≤ (ε * c ^ 2 / 4) * c⁻¹ ^ 2 := by gcongr
        _ = ε / 4 := by field_simp [hc_ne]
        _ < ε / 3 := by linarith
    · have hmem : η ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      simpa [Real.dist_eq] using hδ_prop hmem hη_pos
  obtain ⟨η, hη_pos, hη_gap, hη_det⟩ := heta_ex
  let W : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (m k)) ℝ := fun k ω ↦ (Z k ω)ᵀ
  have hW_law : ∀ k, HasLaw (W k) (stdGaussianMatrix (p k) (m k)) (P k) := fun k ↦ by
    let tr : Matrix (Fin (m k)) (Fin (p k)) ℝ → Matrix (Fin (p k)) (Fin (m k)) ℝ :=
      Matrix.transpose
    have htr : Measurable tr := by
      change Measurable (fun M : Matrix (Fin (m k)) (Fin (p k)) ℝ ↦ (id M)ᵀ)
      exact continuous_id.matrix_transpose.measurable
    refine ⟨htr.comp_aemeasurable (hZ k).aemeasurable, ?_⟩
    change (P k).map (tr ∘ Z k) = stdGaussianMatrix (p k) (m k)
    rw [← AEMeasurable.map_map_of_aemeasurable htr.aemeasurable (hZ k).aemeasurable,
      (hZ k).map_eq, map_transpose_stdGaussianMatrix]
  have hW_mom : ∀ k, iIndepFun (fun ij : Fin (p k) × Fin (m k) ↦ fun ω ↦ W k ω ij.1 ij.2) (P k) ∧
      ∀ i j, HasLaw (fun ω ↦ W k ω i j) (gaussianReal 0 1) (P k) :=
    fun k ↦ iIndepFun_and_hasLaw_entries_of_stdGaussianMatrix (hW_law k)
  let Θ : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℂ := fun k ↦ ((p k : ℝ)⁻¹ : ℂ) • 1
  have hK_sub : ({(-(η : ℂ))} : Set ℂ) ⊆ slitRight := fun z hz ↦ by
    rw [Set.mem_singleton_iff.mp hz]
    simpa using ofReal_mem_slitRight_of_neg (neg_lt_zero.mpr hη_pos)
  have hres := tendsto_prob_exists_norm_trace_isotropicSampleResolvent_sub_gt
    (Ω := Ω) (P := P) (p := p) (m := m) (κ := κ) (M₈ := 105) (ε := ε / 3)
    hκ0 (by norm_num) (by positivity) hm hpm
    (fun k ↦ (hW_mom k).1)
    (fun k i j ↦ ((hW_mom k).2 i j).aemeasurable)
    (fun k i j ↦ (hasLaw_gaussianReal_moments ((hW_mom k).2 i j)).2.1)
    (fun k i j ↦ (hasLaw_gaussianReal_moments ((hW_mom k).2 i j)).2.2.2.1)
    (fun k i j ↦ (hasLaw_gaussianReal_moments ((hW_mom k).2 i j)).2.2.2.2.2.2.1)
    (fun k i j ↦ (hasLaw_gaussianReal_moments ((hW_mom k).2 i j)).2.2.2.2.2.2.2.le)
    Θ (fun k ↦ matrixTraceNorm_inv_card_smul_one_le (p k)) isCompact_singleton hK_sub
  have hres_real : Tendsto (fun k ↦ (P k).real {ω | ε / 3 <
      ‖(Θ k * (isotropicSampleResolvent (W k ω) (-(η : ℂ)) -
        isotropicDetScalar κ (-(η : ℂ)) • 1)).trace‖}) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ ((P k) {ω | ∃ ζ ∈ ({(-(η : ℂ))} : Set ℂ), ε / 3 <
        ‖(Θ k * (isotropicSampleResolvent (W k ω) ζ -
          isotropicDetScalar κ ζ • 1)).trace‖}).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hres
    simpa [Measure.real, Set.mem_singleton_iff] using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hc_tend.add hres_real)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_gt_atTop 0)] with k hpk hmk
  have hsub : {ω | ε ≤ |(p k : ℝ)⁻¹ * (((m k : ℝ)⁻¹ • gramMatrix (Z k ω))⁻¹).trace -
        (1 - κ)⁻¹|} ⊆
      {ω | ¬ (∀ w : Fin (p k) → ℝ, c * (w ⬝ᵥ w) ≤
          w ⬝ᵥ (((m k : ℝ)⁻¹ • gramMatrix (Z k ω)) *ᵥ w))} ∪
      {ω | ε / 3 < ‖(Θ k * (isotropicSampleResolvent (W k ω) (-(η : ℂ)) -
        isotropicDetScalar κ (-(η : ℂ)) • 1)).trace‖} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hnot
    obtain ⟨hray, htr_bd⟩ := hnot
    set S : Matrix (Fin (p k)) (Fin (p k)) ℝ := (m k : ℝ)⁻¹ • gramMatrix (Z k ω)
    have hS_symm : S.IsHermitian := (gramMatrix_isSymm (Z k ω)).smul (m k : ℝ)⁻¹
    have hS_psd : S.PosSemidef := (posDef_of_le_rayleigh hS_symm hc_pos hray).posSemidef
    have hcov_eq : Matrix.sampleCovariance (W k ω) = S := by
      ext i j
      simp only [Matrix.sampleCovariance_apply, Fintype.card_fin, one_div, star_trivial, W,
        Matrix.transpose_apply, S, Matrix.smul_apply, smul_eq_mul, gramMatrix_apply]
    have hres_eq : isotropicSampleResolvent (W k ω) (-(η : ℂ)) = ofRealMat ((S + η • 1)⁻¹) := by
      rw [isotropicSampleResolvent_def, hcov_eq]
      exact ProbabilityTheory.ofRealMat_inv_add_smul_one hS_psd hη_pos
    have hdet_eq : isotropicDetScalar κ (-(η : ℂ)) =
        (((isotropicDetScalar κ (-(η : ℂ))).re : ℝ) : ℂ) := by
      have him : (isotropicDetScalar κ (-(η : ℂ))).im = 0 := by
        rw [isotropicDetScalar_def]
        have hof : companionMPStieltjes κ (-(η : ℂ)) = (companionMPStieltjesReal κ (-η) : ℂ) := by
          simpa using companionMPStieltjes_ofReal κ (-η)
        rw [hof]
        have : (-(-(η : ℂ)) * (companionMPStieltjesReal κ (-η) : ℂ) - -(η : ℂ))⁻¹ =
            (((η * companionMPStieltjesReal κ (-η) + η)⁻¹ : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_im]
      exact Complex.ext rfl him
    have htrace_eq : (Θ k * (isotropicSampleResolvent (W k ω) (-(η : ℂ)) -
          isotropicDetScalar κ (-(η : ℂ)) • 1)).trace =
        (((p k : ℝ)⁻¹ * (S + η • 1)⁻¹.trace - (isotropicDetScalar κ (-(η : ℂ))).re : ℝ) : ℂ) := by
      rw [hres_eq]
      conv_lhs => rw [hdet_eq]
      have h1 : ofRealMat ((S + η • 1)⁻¹) -
            ((isotropicDetScalar κ (-(η : ℂ))).re : ℂ) • (1 : Matrix (Fin (p k)) (Fin (p k)) ℂ) =
          ofRealMat ((S + η • 1)⁻¹ - (isotropicDetScalar κ (-(η : ℂ))).re • 1) := by
        rw [ofRealMat_sub, ofRealMat_smul, ofRealMat_one]
      have hΘ : Θ k = ofRealMat ((p k : ℝ)⁻¹ • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)) := by
        dsimp only [Θ]
        rw [ofRealMat_smul, ofRealMat_one]
        push_cast
        rfl
      rw [h1, hΘ, ← ofRealMat_mul, ofRealMat_trace]
      have hpR : (0 : ℝ) < p k := Nat.cast_pos.mpr hpk
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_sub]
      congr 1
      field_simp [hpR.ne']
    rw [htrace_eq, Complex.norm_real, Real.norm_eq_abs] at htr_bd
    have hreg := abs_normTrace_inv_sub_normTrace_inv_smul_add_le hc_pos hη_pos hS_symm hray
    have htri : |(p k : ℝ)⁻¹ * S⁻¹.trace - (1 - κ)⁻¹| ≤
        |(p k : ℝ)⁻¹ * S⁻¹.trace - (p k : ℝ)⁻¹ * (S + η • 1)⁻¹.trace| +
        |(p k : ℝ)⁻¹ * (S + η • 1)⁻¹.trace - (isotropicDetScalar κ (-(η : ℂ))).re| +
        |(isotropicDetScalar κ (-(η : ℂ))).re - (1 - κ)⁻¹| := by
      have h1 := abs_sub_le ((p k : ℝ)⁻¹ * S⁻¹.trace) ((p k : ℝ)⁻¹ * (S + η • 1)⁻¹.trace)
        (1 - κ)⁻¹
      have h2 := abs_sub_le ((p k : ℝ)⁻¹ * (S + η • 1)⁻¹.trace)
        (isotropicDetScalar κ (-(η : ℂ))).re (1 - κ)⁻¹
      linarith
    have hlt_eps : |(p k : ℝ)⁻¹ * S⁻¹.trace - (1 - κ)⁻¹| < ε := by linarith
    exact hlt_eps.not_ge hω
  simpa only [zero_add] using
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- **Centered `κ = 0` trace limit**: for `p k → ∞`, `m k → ∞`, `p k / m k → 0`, and
`Z k ~ stdGaussianMatrix (m k) (p k)`, `p k⁻¹ tr(((m k)⁻¹ Z kᵀ Z k)⁻¹) →_P 1`. -/
theorem tendsto_prob_normTrace_inv_stdGaussian_zero {p m : ℕ → ℕ}
    (hp : Tendsto p atTop atTop) (hm : Tendsto m atTop atTop)
    (hpm : Tendsto (fun k ↦ (p k : ℝ) / m k) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {Z : ∀ k, Ω k → Matrix (Fin (m k)) (Fin (p k)) ℝ}
    (hZ : ∀ k, HasLaw (Z k) (stdGaussianMatrix (m k) (p k)) (P k)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P k).real {ω | ε ≤
      |(p k : ℝ)⁻¹ * (((m k : ℝ)⁻¹ • gramMatrix (Z k ω))⁻¹).trace - 1|}) atTop (𝓝 0) := by
  intro ε hε
  set c : ℝ := ((1 - 0) / (4 * Real.exp 1)) ^ 2
  have hZ_mn : ∀ k, HasLaw (Z k)
      (matrixNormalMeasure (Matrix.of fun (_ : Fin (m k)) (_ : Fin (p k)) ↦ (0 : ℝ)) 1 1)
      (P k) := fun k ↦ by
    have h0 : (Matrix.of fun (_ : Fin (m k)) (_ : Fin (p k)) ↦ (0 : ℝ)) = 0 := by ext; rfl
    rw [h0, ← stdGaussianMatrix_def]
    exact hZ k
  obtain ⟨hc_pos, hc_tend⟩ := tendsto_prob_minEigenvalue_cluster_ge (κ := 0) (by norm_num)
    hp hm hpm (μ := fun _ _ ↦ 0) hZ_mn
  change Tendsto (fun k ↦ (P k).real {ω | ¬ (∀ w : Fin (p k) → ℝ, c * (w ⬝ᵥ w) ≤
      w ⬝ᵥ (((m k : ℝ)⁻¹ • gramMatrix (Z k ω)) *ᵥ w))}) atTop (𝓝 0) at hc_tend
  have hm_real : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hmarkov_tend : Tendsto (fun k ↦ ((c * ε) ^ 2)⁻¹ * (((p k : ℝ) + 1) / m k))
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun k ↦ (p k : ℝ) / m k + (m k : ℝ)⁻¹) atTop (𝓝 (0 + 0)) :=
      hpm.add (tendsto_inv_atTop_zero.comp hm_real)
    have hcongr : Tendsto (fun k ↦ ((p k : ℝ) + 1) / m k) atTop (𝓝 0) := by
      rw [zero_add] at hsum
      refine hsum.congr fun k ↦ ?_
      ring
    simpa only [mul_zero] using hcongr.const_mul (((c * ε) ^ 2)⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hc_tend.add hmarkov_tend)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0),
    hm.eventually (eventually_gt_atTop 0)] with k hpk hmk
  have hpR : (0 : ℝ) < p k := Nat.cast_pos.mpr hpk
  have hmR : (0 : ℝ) < m k := Nat.cast_pos.mpr hmk
  have hsub : {ω | ε ≤ |(p k : ℝ)⁻¹ * (((m k : ℝ)⁻¹ • gramMatrix (Z k ω))⁻¹).trace - 1|} ⊆
      {ω | ¬ (∀ w : Fin (p k) → ℝ, c * (w ⬝ᵥ w) ≤
          w ⬝ᵥ (((m k : ℝ)⁻¹ • gramMatrix (Z k ω)) *ᵥ w))} ∪
      {ω | (c * ε) ^ 2 ≤
        (p k : ℝ)⁻¹ * Matrix.frobeniusSq ((m k : ℝ)⁻¹ • gramMatrix (Z k ω) - 1)} := by
    intro ω hω
    by_cases hray : ∀ w : Fin (p k) → ℝ, c * (w ⬝ᵥ w) ≤
        w ⬝ᵥ (((m k : ℝ)⁻¹ • gramMatrix (Z k ω)) *ᵥ w)
    · refine Or.inr ?_
      set S : Matrix (Fin (p k)) (Fin (p k)) ℝ := (m k : ℝ)⁻¹ • gramMatrix (Z k ω)
      have hS_symm : S.IsHermitian := (gramMatrix_isSymm (Z k ω)).smul (m k : ℝ)⁻¹
      have hbd := normTrace_inv_sub_one_le_sqrt_frobeniusSq hpk hc_pos hS_symm hray
      have hce : c * ε ≤ Real.sqrt ((p k : ℝ)⁻¹ * Matrix.frobeniusSq (S - 1)) := by
        have h1 : c * ε ≤ c * |(p k : ℝ)⁻¹ * S⁻¹.trace - 1| :=
          mul_le_mul_of_nonneg_left hω hc_pos.le
        have h2 : c * |(p k : ℝ)⁻¹ * S⁻¹.trace - 1| ≤
            c * (c⁻¹ * Real.sqrt ((p k : ℝ)⁻¹ * Matrix.frobeniusSq (S - 1))) :=
          mul_le_mul_of_nonneg_left hbd hc_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at h2
        exact h1.trans h2
      have hsq := pow_le_pow_left₀ (mul_nonneg hc_pos.le hε.le) hce 2
      rwa [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hpR.le) (Matrix.frobeniusSq_nonneg _))] at hsq
    · exact Or.inl hray
  obtain ⟨hint_frob, heval_frob⟩ := integral_frobeniusSq_stdGaussian_sample_sub_one hmk (hZ k)
  have hmk_le : (P k).real {ω | (c * ε) ^ 2 ≤
      (p k : ℝ)⁻¹ * Matrix.frobeniusSq ((m k : ℝ)⁻¹ • gramMatrix (Z k ω) - 1)} ≤
      ((c * ε) ^ 2)⁻¹ * (((p k : ℝ) + 1) / m k) := by
    have hce_pos : 0 < (c * ε) ^ 2 := sq_pos_of_pos (mul_pos hc_pos hε)
    have hnn : 0 ≤ᵐ[P k] fun ω ↦
        (p k : ℝ)⁻¹ * Matrix.frobeniusSq ((m k : ℝ)⁻¹ • gramMatrix (Z k ω) - 1) :=
      ae_of_all _ fun ω ↦ mul_nonneg (inv_nonneg.mpr hpR.le) (Matrix.frobeniusSq_nonneg _)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hnn (hint_frob.const_mul (p k : ℝ)⁻¹)
      ((c * ε) ^ 2)
    rw [integral_const_mul, heval_frob] at hmarkov
    have hcalc : (p k : ℝ)⁻¹ * ((p k : ℝ) * ((p k : ℝ) + 1) / m k) = ((p k : ℝ) + 1) / m k := by
      field_simp [hpR.ne', hmR.ne']
    rw [hcalc] at hmarkov
    rw [← div_eq_inv_mul, le_div_iff₀ hce_pos, mul_comm]
    exact hmarkov
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl hmk_le)

/-- **Rank-interlacing lift**: if `rank(S_X - S_Z) ≤ r`, both `S_X` and `S_Z` have Rayleigh lower
bound `c > 0` with probability `→ 1`, and `p k⁻¹ tr(S_Z⁻¹) →_P L`, then
`p k⁻¹ tr(S_X⁻¹) →_P L`. -/
theorem tendsto_prob_normTrace_inv_shifted_sub {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {S_X S_Z : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    (hSX_symm : ∀ k ω, (S_X k ω).IsHermitian) (hSZ_symm : ∀ k ω, (S_Z k ω).IsHermitian)
    {r : ℕ} (hrank : ∀ k ω, (S_X k ω - S_Z k ω).rank ≤ r)
    {c L : ℝ} (hc : 0 < c)
    (hcX : Tendsto (fun k ↦ (P k).real {ω | ¬ (∀ w : Fin (p k) → ℝ,
      c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S_X k ω *ᵥ w))}) atTop (𝓝 0))
    (hcZ : Tendsto (fun k ↦ (P k).real {ω | ¬ (∀ w : Fin (p k) → ℝ,
      c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S_Z k ω *ᵥ w))}) atTop (𝓝 0))
    (hlimZ : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P k).real {ω | ε ≤
      |(p k : ℝ)⁻¹ * (S_Z k ω)⁻¹.trace - L|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P k).real {ω | ε ≤
      |(p k : ℝ)⁻¹ * (S_X k ω)⁻¹.trace - L|}) atTop (𝓝 0) := by
  intro ε hε
  have hp_real : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
  have hrc_tend : Tendsto (fun k ↦ (p k : ℝ)⁻¹ * ((r : ℝ) * c⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_mul] using
      (tendsto_inv_atTop_zero.comp hp_real).mul_const ((r : ℝ) * c⁻¹)
  have hev_p : ∀ᶠ k in atTop, 0 < p k := hp.eventually (eventually_gt_atTop 0)
  have hev_rc : ∀ᶠ k in atTop, (p k : ℝ)⁻¹ * ((r : ℝ) * c⁻¹) < ε / 2 :=
    hrc_tend.eventually (gt_mem_nhds (half_pos hε))
  have hsum : Tendsto (fun k ↦
      (P k).real {ω | ¬ (∀ w, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S_X k ω *ᵥ w))} +
      ((P k).real {ω | ¬ (∀ w, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S_Z k ω *ᵥ w))} +
        (P k).real {ω | ε / 2 ≤ |(p k : ℝ)⁻¹ * (S_Z k ω)⁻¹.trace - L|}))
      atTop (𝓝 0) := by
    simpa only [add_zero] using hcX.add (hcZ.add (hlimZ (ε / 2) (half_pos hε)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hev_p, hev_rc] with k hpk hrc
  have hpR : (0 : ℝ) < p k := Nat.cast_pos.mpr hpk
  have hsub : {ω | ε ≤ |(p k : ℝ)⁻¹ * (S_X k ω)⁻¹.trace - L|} ⊆
      {ω | ¬ (∀ w, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S_X k ω *ᵥ w))} ∪
      ({ω | ¬ (∀ w, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S_Z k ω *ᵥ w))} ∪
        {ω | ε / 2 ≤ |(p k : ℝ)⁻¹ * (S_Z k ω)⁻¹.trace - L|}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_cases h1 : ∀ w, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S_X k ω *ᵥ w); swap
    · exact Or.inl h1
    by_cases h2 : ∀ w, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S_Z k ω *ᵥ w); swap
    · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ?_)
    have hdiff := abs_trace_inv_sub_trace_inv_le_of_rank_sub_le hc (hSX_symm k ω) (hSZ_symm k ω)
      h1 h2 (hrank k ω)
    have hdiff_p : |(p k : ℝ)⁻¹ * (S_X k ω)⁻¹.trace - (p k : ℝ)⁻¹ * (S_Z k ω)⁻¹.trace| ≤
        (p k : ℝ)⁻¹ * ((r : ℝ) * c⁻¹) := by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpR)]
      exact mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hpR.le)
    have htri := abs_sub_le ((p k : ℝ)⁻¹ * (S_X k ω)⁻¹.trace)
      ((p k : ℝ)⁻¹ * (S_Z k ω)⁻¹.trace) L
    simp only [Set.mem_ofPred_eq]
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  gcongr
  exact measureReal_union_le _ _

/-- **Bai--Silverstein lift from normalized trace to random quadratic form**: under independence
between `xStar` (`N(0, I_p)`) and `S` (symmetric with `c I ≤ S` w.h.p.),
`p⁻¹ x_*^T S⁻¹ x_* - p⁻¹ tr(S⁻¹) →_P 0`. -/
theorem tendsto_prob_quadForm_inv_sub_normTrace {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)]
    {xStar : ∀ k, Ω k → Fin (p k) → ℝ}
    (hxStar_law : ∀ k, HasLaw (xStar k) (Measure.pi fun _ : Fin (p k) ↦ gaussianReal 0 1) (P k))
    {S : ∀ k, Ω k → Matrix (Fin (p k)) (Fin (p k)) ℝ}
    (hS_meas : ∀ k, AEMeasurable (S k) (P k))
    (hS_symm : ∀ k ω, (S k ω).IsSymm)
    (hS_indep : ∀ k, IndepFun (xStar k) (S k) (P k))
    {c : ℝ} (hc : 0 < c)
    (hc_tend : Tendsto (fun k ↦ (P k).real {ω | ¬ (∀ w : Fin (p k) → ℝ,
      c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S k ω *ᵥ w))}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P k).real {ω | ε ≤
      |(p k : ℝ)⁻¹ * (xStar k ω ⬝ᵥ ((S k ω)⁻¹ *ᵥ xStar k ω)) -
        (p k : ℝ)⁻¹ * (S k ω)⁻¹.trace|}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨C_const, hC_pos, hBS⟩ :=
    baiSilverstein_quadraticForm_tail_le (η := 2) (ε := ε / 2) (C := 15) (M_A := c⁻¹) (σ := 1)
      (by norm_num) (half_pos hε) (by norm_num) (inv_nonneg.mpr hc.le)
  have hp_real : Tendsto (fun k ↦ (p k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hp
  have hpow_tend : Tendsto (fun k ↦ C_const * (p k : ℝ) ^ (-1 - (2 : ℝ) / 4)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun k ↦ (p k : ℝ) ^ (-1 - (2 : ℝ) / 4)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, show (-1 - (2 : ℝ) / 4 : ℝ) = -(1 + 2 / 4) by norm_num]
        using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 + 2 / 4)).comp hp_real
    simpa only [mul_zero] using hneg.const_mul C_const
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hc_tend.add hpow_tend)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hp.eventually (eventually_gt_atTop 0)] with k hpk
  have hpR : (0 : ℝ) < p k := Nat.cast_pos.mpr hpk
  let zStar : Fin (p k) → Ω k → ℝ := fun i ω ↦ (Real.sqrt (p k))⁻¹ * xStar k ω i
  let truncFn : Matrix (Fin (p k)) (Fin (p k)) ℝ → Matrix (Fin (p k)) (Fin (p k)) ℝ :=
    fun M ↦ if M.IsSymm ∧ ‖M⁻¹‖ ≤ c⁻¹ then M⁻¹ else 0
  have htrunc_meas : Measurable truncFn := by
    have hsymm_set : MeasurableSet {M : Matrix (Fin (p k)) (Fin (p k)) ℝ | M.IsSymm} :=
      (isClosed_eq continuous_id.matrix_transpose continuous_id).measurableSet
    have hnorm_set : MeasurableSet {M : Matrix (Fin (p k)) (Fin (p k)) ℝ | ‖M⁻¹‖ ≤ c⁻¹} :=
      measurableSet_le (continuous_norm.measurable.comp TauCeti.measurable_matrix_inv)
        measurable_const
    exact Measurable.ite (hsymm_set.inter hnorm_set) TauCeti.measurable_matrix_inv measurable_const
  let A_tr : Ω k → Matrix (Fin (p k)) (Fin (p k)) ℝ := fun ω ↦ truncFn (S k ω)
  have hx_entry : ∀ i : Fin (p k), HasLaw (fun ω ↦ xStar k ω i) (gaussianReal 0 1) (P k) :=
    fun i ↦ by
      refine ⟨(measurable_pi_apply i).comp_aemeasurable (hxStar_law k).aemeasurable, ?_⟩
      change (P k).map ((Function.eval i) ∘ xStar k) = gaussianReal 0 1
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
          (hxStar_law k).aemeasurable, (hxStar_law k).map_eq,
        (measurePreserving_eval (fun _ : Fin (p k) ↦ gaussianReal 0 1) i).map_eq]
  have hz_meas : ∀ i, AEMeasurable (zStar i) (P k) := fun i ↦
    (measurable_const_mul _).comp_aemeasurable (hx_entry i).aemeasurable
  have hx_indep : iIndepFun (fun i ω ↦ xStar k ω i) (P k) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hx_entry i).aemeasurable]
    change (P k).map (xStar k) = _
    rw [(hxStar_law k).map_eq]
    congr 1; funext i; exact (hx_entry i).map_eq.symm
  have hz_indep : iIndepFun zStar (P k) :=
    hx_indep.comp (fun _ x ↦ (Real.sqrt (p k))⁻¹ * x) fun _ ↦ measurable_const_mul _
  have hscale : ∀ i ω, Real.sqrt (p k) * zStar i ω = xStar k ω i := fun i ω ↦ by
    dsimp only [zStar]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpR).ne', one_mul]
  have hz_int : ∀ i, Integrable (fun ω ↦ |Real.sqrt (p k) * zStar i ω| ^ (4 + (2 : ℝ))) (P k) :=
    fun i ↦ by
      simp_rw [hscale]
      have h8 := (hasLaw_gaussianReal_moments (hx_entry i)).2.2.2.2.2.2.1
      have hpow6 : ∀ x : ℝ, |x| ^ (4 + (2 : ℝ)) = (x ^ 2) ^ 3 := fun x ↦ by
        rw [show (4 + (2 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs]
      simp_rw [hpow6]
      refine (h8.add (integrable_const 1)).mono'
        (((hx_entry i).aemeasurable.pow_const 2 |>.pow_const 3).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      dsimp only [Pi.add_apply]
      rcases le_or_gt (xStar k ω i ^ 2) 1 with hy1 | hy1
      · have hle1 : (xStar k ω i ^ 2) ^ 3 ≤ 1 := pow_le_one₀ (sq_nonneg _) hy1
        have hnn8 : 0 ≤ xStar k ω i ^ 8 := by positivity
        linarith
      · have hle8 : (xStar k ω i ^ 2) ^ 3 ≤ (xStar k ω i ^ 2) ^ 4 :=
          pow_le_pow_right₀ hy1.le (by norm_num)
        have hpow8 : xStar k ω i ^ 8 = (xStar k ω i ^ 2) ^ 4 := by ring
        linarith
  have hz_mean : ∀ i, ∫ ω, zStar i ω ∂(P k) = 0 := fun i ↦ by
    dsimp only [zStar]
    rw [integral_const_mul, (hasLaw_gaussianReal_moments (hx_entry i)).2.1, mul_zero]
  have hz_var : ∀ i, ∫ ω, (Real.sqrt (p k) * zStar i ω) ^ 2 ∂(P k) = (1 : ℝ) ^ 2 := fun i ↦ by
    simp_rw [hscale]
    simpa only [one_pow] using (hasLaw_gaussianReal_moments (hx_entry i)).2.2.2.1
  have hz_mom : ∀ i, ∫ ω, |Real.sqrt (p k) * zStar i ω| ^ (4 + (2 : ℝ)) ∂(P k) ≤ 15 := fun i ↦ by
    simp_rw [hscale]
    have hpow6 : ∀ x : ℝ, |x| ^ (4 + (2 : ℝ)) = x ^ 6 := fun x ↦ by
      rw [show (4 + (2 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
    simp_rw [hpow6]
    rw [← integral_map (hx_entry i).aemeasurable (f := fun x : ℝ ↦ x ^ 6) (by fun_prop),
      (hx_entry i).map_eq]
    have h6_eq : ∫ x : ℝ, x ^ 6 ∂gaussianReal 0 1 = 15 := by
      have h := integral_sub_pow_two_mul_gaussianReal 0 1 3
      have h5 : (2 * 3 - 1)‼ = 15 := by norm_num [Nat.doubleFactorial]
      simpa [h5] using h
    rw [h6_eq]
  have hA_meas : AEMeasurable A_tr (P k) := htrunc_meas.comp_aemeasurable (hS_meas k)
  have hzA_indep : IndepFun (fun ω i ↦ zStar i ω) A_tr (P k) := by
    have hf : Measurable (fun v : Fin (p k) → ℝ ↦ fun i ↦ (Real.sqrt (p k))⁻¹ * v i) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_const_mul _).comp (measurable_pi_apply i)
    exact ((hS_indep k).comp hf htrunc_meas).congr (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  have hA_symm : ∀ᵐ ω ∂(P k), (A_tr ω).IsSymm := ae_of_all _ fun ω ↦ by
    dsimp only [A_tr, truncFn]
    split_ifs with h
    · exact (Matrix.IsHermitian.inv h.1).eq
    · exact Matrix.isSymm_zero
  have hA_norm : ∀ᵐ ω ∂(P k), ‖A_tr ω‖ ≤ c⁻¹ := ae_of_all _ fun ω ↦ by
    dsimp only [A_tr, truncFn]
    split_ifs with h
    · exact h.2
    · rw [norm_zero]; exact inv_nonneg.mpr hc.le
  have htail := hBS hpk hz_meas hz_indep hz_int hz_mean hz_var hz_mom hA_meas hzA_indep
    hA_symm hA_norm
  have hsub : {ω | ε ≤ |(p k : ℝ)⁻¹ * (xStar k ω ⬝ᵥ ((S k ω)⁻¹ *ᵥ xStar k ω)) -
        (p k : ℝ)⁻¹ * (S k ω)⁻¹.trace|} ⊆
      {ω | ¬ (∀ w : Fin (p k) → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S k ω *ᵥ w))} ∪
      {ω | ε / 2 < |(fun i ↦ zStar i ω) ⬝ᵥ (A_tr ω *ᵥ fun i ↦ zStar i ω) -
        ((1 : ℝ) ^ 2 / p k) * (A_tr ω).trace|} := by
    intro ω hω
    by_cases hray : ∀ w : Fin (p k) → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S k ω *ᵥ w); swap
    · exact Or.inl hray
    refine Or.inr ?_
    have hnorm_inv := l2_opNorm_inv_le_of_rayleigh (hS_symm k ω) hc hray
    have hA_eq : A_tr ω = (S k ω)⁻¹ := by
      dsimp only [A_tr, truncFn]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hS_symm k ω, hnorm_inv⟩ h
    have hquad_eq : (fun i ↦ zStar i ω) ⬝ᵥ (A_tr ω *ᵥ fun i ↦ zStar i ω) =
        (p k : ℝ)⁻¹ * (xStar k ω ⬝ᵥ ((S k ω)⁻¹ *ᵥ xStar k ω)) := by
      rw [hA_eq]
      have hz_vec : (fun i ↦ zStar i ω) = (Real.sqrt (p k))⁻¹ • xStar k ω := rfl
      rw [hz_vec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpR.le]
    have htr_eq : ((1 : ℝ) ^ 2 / p k) * (A_tr ω).trace = (p k : ℝ)⁻¹ * (S k ω)⁻¹.trace := by
      rw [hA_eq, one_pow, one_div]
    rw [Set.mem_ofPred_eq] at hω
    rw [Set.mem_ofPred_eq, hquad_eq, htr_eq]
    linarith
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl htail)

end ResolventAndQuadraticConcentration

/-! ### Section 4: Convergence-in-Probability Arithmetic Combinators -/

section ConvergenceInProbCombinators

/-- Convergence in probability on varying spaces `(Ω k, P k)`:
`∀ ε > 0, (P k).real {ω | ε ≤ |Y k ω - L|} → 0`. -/
@[nolint defsWithUnderscore]
def TendstoInProbSeq {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (Y : ∀ k, Ω k → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P k).real {ω | ε ≤ |Y k ω - L|}) atTop (𝓝 0)

lemma tendstoInProbSeq_def {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (P : ∀ k, Measure (Ω k)) (Y : ∀ k, Ω k → ℝ) (L : ℝ) :
    TendstoInProbSeq P Y L ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P k).real {ω | ε ≤ |Y k ω - L|}) atTop (𝓝 0) :=
  Iff.rfl

theorem tendstoInProbSeq_congr_eventually {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {Y₁ Y₂ : ∀ k, Ω k → ℝ} {L : ℝ}
    (heq : ∀ᶠ k in atTop, ∀ ω, Y₁ k ω = Y₂ k ω) (h1 : TendstoInProbSeq P Y₁ L) :
    TendstoInProbSeq P Y₂ L := by
  intro ε hε
  refine (h1 ε hε).congr' ?_
  filter_upwards [heq] with k hk
  congr 1
  ext ω
  simp [hk ω]

theorem tendstoInProbSeq_add {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Y₁ Y₂ : ∀ k, Ω k → ℝ} {L₁ L₂ : ℝ}
    (h1 : TendstoInProbSeq P Y₁ L₁) (h2 : TendstoInProbSeq P Y₂ L₂) :
    TendstoInProbSeq P (fun k ω ↦ Y₁ k ω + Y₂ k ω) (L₁ + L₂) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (h1 (ε / 2) (half_pos hε)).add (h2 (ε / 2) (half_pos hε)))
    (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
  have hsub : {ω | ε ≤ |Y₁ k ω + Y₂ k ω - (L₁ + L₂)|} ⊆
      {ω | ε / 2 ≤ |Y₁ k ω - L₁|} ∪ {ω | ε / 2 ≤ |Y₂ k ω - L₂|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htri : |Y₁ k ω + Y₂ k ω - (L₁ + L₂)| ≤ |Y₁ k ω - L₁| + |Y₂ k ω - L₂| := by
      rw [show Y₁ k ω + Y₂ k ω - (L₁ + L₂) = (Y₁ k ω - L₁) + (Y₂ k ω - L₂) by ring]
      exact abs_add_le _ _
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

theorem tendstoInProbSeq_sub {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Y₁ Y₂ : ∀ k, Ω k → ℝ} {L₁ L₂ : ℝ}
    (h1 : TendstoInProbSeq P Y₁ L₁) (h2 : TendstoInProbSeq P Y₂ L₂) :
    TendstoInProbSeq P (fun k ω ↦ Y₁ k ω - Y₂ k ω) (L₁ - L₂) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (h1 (ε / 2) (half_pos hε)).add (h2 (ε / 2) (half_pos hε)))
    (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
  have hsub : {ω | ε ≤ |Y₁ k ω - Y₂ k ω - (L₁ - L₂)|} ⊆
      {ω | ε / 2 ≤ |Y₁ k ω - L₁|} ∪ {ω | ε / 2 ≤ |Y₂ k ω - L₂|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htri : |Y₁ k ω - Y₂ k ω - (L₁ - L₂)| ≤ |Y₁ k ω - L₁| + |Y₂ k ω - L₂| := by
      rw [show Y₁ k ω - Y₂ k ω - (L₁ - L₂) = (Y₁ k ω - L₁) - (Y₂ k ω - L₂) by ring]
      exact abs_sub _ _
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

theorem tendstoInProbSeq_const_seq_mul {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    {Y : ∀ k, Ω k → ℝ} {L : ℝ} (hY : TendstoInProbSeq P Y L) :
    TendstoInProbSeq P (fun k ω ↦ a k * Y k ω) (a₀ * L) := by
  intro ε hε
  set δ : ℝ := ε / (2 * (|a₀| + 1))
  have hδ : 0 < δ := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY δ hδ)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  have ha1 : ∀ᶠ k in atTop, |a k| ≤ |a₀| + 1 :=
    (ha.eventually (Metric.ball_mem_nhds a₀ zero_lt_one)).mono fun k hk ↦ by
      rw [Real.dist_eq] at hk
      have := abs_sub_abs_le_abs_sub (a k) a₀
      linarith
  have ha2 : ∀ᶠ k in atTop, |a k - a₀| * |L| ≤ ε / 2 := by
    have ht : Tendsto (fun k ↦ |a k - a₀| * |L|) atTop (𝓝 (|a₀ - a₀| * |L|)) :=
      ((ha.sub_const a₀).abs).mul_const |L|
    rw [sub_self, abs_zero, zero_mul] at ht
    exact (ht.eventually (gt_mem_nhds (half_pos hε))).mono fun _ h ↦ h.le
  filter_upwards [ha1, ha2] with k h1 h2
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  rw [not_le] at hlt
  have htri : |a k * Y k ω - a₀ * L| ≤ |a k| * |Y k ω - L| + |a k - a₀| * |L| := by
    rw [show a k * Y k ω - a₀ * L = a k * (Y k ω - L) + (a k - a₀) * L by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  have hmul_lt : |a k| * |Y k ω - L| < ε / 2 := by
    calc |a k| * |Y k ω - L| ≤ (|a₀| + 1) * |Y k ω - L| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ < (|a₀| + 1) * δ := mul_lt_mul_of_pos_left hlt (by positivity)
      _ = ε / 2 := by dsimp only [δ]; field_simp [show |a₀| + 1 ≠ 0 by positivity]
  linarith

theorem tendstoInProbSeq_inv {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Y : ∀ k, Ω k → ℝ} {L : ℝ} (hL : L ≠ 0) (hY : TendstoInProbSeq P Y L) :
    TendstoInProbSeq P (fun k ω ↦ (Y k ω)⁻¹) L⁻¹ := by
  intro ε hε
  set δ : ℝ := min (|L| / 2) (ε * (L ^ 2 / 4))
  have hL_pos : 0 < |L| := abs_pos.mpr hL
  have hδ : 0 < δ := lt_min (half_pos hL_pos) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY δ hδ)
    (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  rw [not_le] at hlt
  have h1 : |Y k ω - L| < |L| / 2 := hlt.trans_le (min_le_left _ _)
  have h2 : |Y k ω - L| < ε * (L ^ 2 / 4) := hlt.trans_le (min_le_right _ _)
  have hY_lb : |L| / 2 < |Y k ω| := by
    have := abs_sub_abs_le_abs_sub L (Y k ω)
    rw [abs_sub_comm] at this
    linarith
  have hY_ne : Y k ω ≠ 0 := abs_pos.mp (lt_trans (half_pos hL_pos) hY_lb)
  have hdiff_eq : |(Y k ω)⁻¹ - L⁻¹| = |Y k ω - L| / (|Y k ω| * |L|) := by
    rw [inv_sub_inv hY_ne hL, abs_div, abs_mul, abs_sub_comm]
  have hden_lb : L ^ 2 / 2 < |Y k ω| * |L| := by
    have := mul_lt_mul_of_pos_right hY_lb hL_pos
    rwa [div_mul_eq_mul_div, ← sq, sq_abs] at this
  have hden_pos : 0 < L ^ 2 / 2 := by positivity
  have hfrac_lt : |(Y k ω)⁻¹ - L⁻¹| < ε := by
    rw [hdiff_eq]
    calc |Y k ω - L| / (|Y k ω| * |L|)
        ≤ |Y k ω - L| / (L ^ 2 / 2) := div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_lb.le
      _ < (ε * (L ^ 2 / 4)) / (L ^ 2 / 2) := div_lt_div_of_pos_right h2 hden_pos
      _ = ε / 2 := by field_simp [hL]; norm_num
      _ < ε := half_lt_self hε
  linarith

theorem tendstoInProbSeq_mul {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Y₁ Y₂ : ∀ k, Ω k → ℝ} {L₁ L₂ : ℝ}
    (h1 : TendstoInProbSeq P Y₁ L₁) (h2 : TendstoInProbSeq P Y₂ L₂) :
    TendstoInProbSeq P (fun k ω ↦ Y₁ k ω * Y₂ k ω) (L₁ * L₂) := by
  intro ε hε
  set δ : ℝ := min 1 (ε / (2 * (1 + |L₁| + |L₂|)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (h1 δ hδ).add (h2 δ hδ))
    (fun _ ↦ measureReal_nonneg) fun k ↦ ?_
  have hsub : {ω | ε ≤ |Y₁ k ω * Y₂ k ω - L₁ * L₂|} ⊆
      {ω | δ ≤ |Y₁ k ω - L₁|} ∪ {ω | δ ≤ |Y₂ k ω - L₂|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    obtain ⟨hlt1, hlt2⟩ := hnot
    have htri : |Y₁ k ω * Y₂ k ω - L₁ * L₂| ≤
        |Y₁ k ω - L₁| * |Y₂ k ω - L₂| + |L₂| * |Y₁ k ω - L₁| + |L₁| * |Y₂ k ω - L₂| := by
      rw [show Y₁ k ω * Y₂ k ω - L₁ * L₂ =
          (Y₁ k ω - L₁) * (Y₂ k ω - L₂) + L₂ * (Y₁ k ω - L₁) + L₁ * (Y₂ k ω - L₂) by ring]
      exact (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])) (by rw [abs_mul]))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ * (1 + |L₁| + |L₂|) ≤ ε / 2 := by
      have hle := min_le_right 1 (ε / (2 * (1 + |L₁| + |L₂|)))
      calc δ * (1 + |L₁| + |L₂|) ≤ (ε / (2 * (1 + |L₁| + |L₂|))) * (1 + |L₁| + |L₂|) := by gcongr
        _ = ε / 2 := by field_simp [show 1 + |L₁| + |L₂| ≠ 0 by positivity]
    have hprod_lt : |Y₁ k ω - L₁| * |Y₂ k ω - L₂| ≤ δ * 1 := by
      have h2le1 : |Y₂ k ω - L₂| ≤ 1 := hlt2.le.trans hδ1
      exact mul_le_mul hlt1.le h2le1 (abs_nonneg _) hδ.le
    have hlt_eps : |Y₁ k ω * Y₂ k ω - L₁ * L₂| < ε := by
      have hL2 : |L₂| * |Y₁ k ω - L₁| ≤ |L₂| * δ := mul_le_mul_of_nonneg_left hlt1.le (abs_nonneg _)
      have hL1 : |L₁| * |Y₂ k ω - L₂| ≤ |L₁| * δ := mul_le_mul_of_nonneg_left hlt2.le (abs_nonneg _)
      nlinarith
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

theorem tendstoInProbSeq_div {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Y₁ Y₂ : ∀ k, Ω k → ℝ} {L₁ L₂ : ℝ} (hL₂ : L₂ ≠ 0)
    (h1 : TendstoInProbSeq P Y₁ L₁) (h2 : TendstoInProbSeq P Y₂ L₂) :
    TendstoInProbSeq P (fun k ω ↦ Y₁ k ω / Y₂ k ω) (L₁ / L₂) := by
  simpa only [div_eq_mul_inv] using tendstoInProbSeq_mul h1 (tendstoInProbSeq_inv hL₂ h2)

end ConvergenceInProbCombinators

end Papers.arxiv_2106_02589
