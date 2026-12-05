module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael B. Marcus, Jay Rosen, "Local and
   uniform moduli of continuity of chi--square processes", arXiv:2106.00542,
   https://arxiv.org/abs/2106.00542, DOI: https://doi.org/10.1214/22-ecp471. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00542.CounterexampleBase

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Multi-Scale Counterexample Process Properties: Gaussianity, Variance, and `(ovabs.3)`

This module establishes the `L²` convergence and stochastic-process properties of `ceProcess` on
`(Ω_ce, P_ce)`:
- `ceProcess_mean_zero`: centeredness on `[0, 1]`,
- `ceProcess_isGaussianProcess`: finite-dimensional Gaussianity via characteristic functions,
- `ceProcess_covKernel_ge_one` and `ceProcess_sInf_covKernel_pos`: non-degeneracy `inf U ≥ 1 > 0`,
- `supGaussianIncrementVar_ceProcess_le`, `supGaussianIncrementVar_ceProcess_blockLen_pos`, and
  `ceProcess_ovabs3`: uniform increment-variance bounds and verification of `(ovabs.3)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2106_00542

/-! ### 1. L² Convergence, Zero Mean, Covariance Lower Bound, and `IsGaussianProcess` -/

private noncomputable def cePartialSum (N : ℕ) (t : ℝ) (ω : Ω_ce) : ℝ :=
  ω (Sum.inl ()) + ∑ k ∈ Finset.range N, ceBeta k * ceLevelSum k t ω

private lemma memLp_coord_P_ce (e : CEIdx) : MemLp (fun ω : Ω_ce ↦ ω e) 2 P_ce :=
  (hasLaw_coord_P_ce e).hasGaussianLaw.memLp_two

private lemma integral_coord_P_ce (e : CEIdx) : ∫ ω : Ω_ce, ω e ∂P_ce = 0 := by
  have hlaw := hasLaw_coord_P_ce e
  calc ∫ ω : Ω_ce, ω e ∂P_ce
      = ∫ x : ℝ, x ∂(P_ce.map fun ω ↦ ω e) :=
        (integral_map hlaw.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ x : ℝ, x ∂gaussianReal 0 1 := by rw [hlaw.map_eq]
    _ = 0 := integral_id_gaussianReal

private lemma integral_coord_sq_P_ce (e : CEIdx) : ∫ ω : Ω_ce, (ω e) ^ 2 ∂P_ce = 1 := by
  have hlaw := hasLaw_coord_P_ce e
  have h1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  rw [← h1, ← hlaw.map_eq,
    integral_map hlaw.aemeasurable (continuous_pow 2).measurable.aestronglyMeasurable]

private lemma integral_coord_mul_eq_zero {e₁ e₂ : CEIdx} (hne : e₁ ≠ e₂) :
    ∫ ω : Ω_ce, ω e₁ * ω e₂ ∂P_ce = 0 := by
  have hind : IndepFun (fun ω : Ω_ce ↦ ω e₁) (fun ω : Ω_ce ↦ ω e₂) P_ce :=
    iIndepFun_coord_P_ce.indepFun hne
  rw [hind.integral_fun_mul_eq_mul_integral (measurable_pi_apply e₁).aestronglyMeasurable
    (measurable_pi_apply e₂).aestronglyMeasurable, integral_coord_P_ce e₁, zero_mul]

private lemma integral_sq_linearComb_coord (J : Finset CEIdx) (c : CEIdx → ℝ) :
    ∫ ω : Ω_ce, (∑ e ∈ J, c e * ω e) ^ 2 ∂P_ce = ∑ e ∈ J, c e ^ 2 := by
  have hexp : ∀ ω : Ω_ce, (∑ e ∈ J, c e * ω e) ^ 2 =
      ∑ e₁ ∈ J, ∑ e₂ ∈ J, (c e₁ * c e₂) * (ω e₁ * ω e₂) := fun ω ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]
  have hint : ∀ e₁ e₂ : CEIdx, Integrable (fun ω : Ω_ce ↦ (c e₁ * c e₂) * (ω e₁ * ω e₂)) P_ce :=
    fun e₁ e₂ ↦ ((memLp_coord_P_ce e₁).integrable_mul (memLp_coord_P_ce e₂)).const_mul _
  rw [integral_finsetSum _ fun e₁ _ ↦ integrable_finsetSum _ fun e₂ _ ↦ hint e₁ e₂]
  refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
  rw [integral_finsetSum _ fun e₂ _ ↦ hint e₁ e₂, Finset.sum_eq_single e₁]
  · rw [integral_const_mul]
    have heq : (fun ω : Ω_ce ↦ ω e₁ * ω e₁) = fun ω ↦ (ω e₁) ^ 2 := by ext ω; ring
    rw [heq, integral_coord_sq_P_ce e₁]; ring
  · intro e₂ _ hne
    rw [integral_const_mul, integral_coord_mul_eq_zero hne.symm, mul_zero]
  · exact fun hnot ↦ absurd he₁ hnot

private lemma integral_sq_sigma_coord (c₀ : ℝ) (S : Finset ℕ)
    (c : (k : ℕ) → Fin (ceCount k) → ℝ) :
    ∫ ω : Ω_ce, (c₀ * ω (Sum.inl ()) +
        ∑ k ∈ S, ∑ i : Fin (ceCount k), c k i * ω (Sum.inr ⟨k, i⟩)) ^ 2 ∂P_ce =
      c₀ ^ 2 + ∑ k ∈ S, ∑ i : Fin (ceCount k), c k i ^ 2 := by
  let J₀ : Finset (Σ k : ℕ, Fin (ceCount k)) := S.sigma fun _ ↦ Finset.univ
  let J : Finset CEIdx := insert (Sum.inl ()) (J₀.image Sum.inr)
  let coef : CEIdx → ℝ := fun e ↦ match e with
    | Sum.inl () => c₀
    | Sum.inr ⟨k, i⟩ => if k ∈ S then c k i else 0
  have hnot : (Sum.inl () : CEIdx) ∉ J₀.image Sum.inr := by simp [Finset.mem_image]
  have hsum_J : ∀ (f : CEIdx → ℝ),
      ∑ e ∈ J, f e = f (Sum.inl ()) + ∑ k ∈ S, ∑ i : Fin (ceCount k), f (Sum.inr ⟨k, i⟩) := by
    intro f
    rw [Finset.sum_insert hnot, Finset.sum_image (fun a _ b _ h ↦ Sum.inr.inj h),
      Finset.sum_sigma]
  have hsum_eq : ∀ ω : Ω_ce,
      c₀ * ω (Sum.inl ()) + ∑ k ∈ S, ∑ i : Fin (ceCount k), c k i * ω (Sum.inr ⟨k, i⟩) =
        ∑ e ∈ J, coef e * ω e := by
    intro ω
    rw [hsum_J]
    refine congrArg (c₀ * ω (Sum.inl ()) + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [coef]; simp [hk]
  simp_rw [hsum_eq]
  rw [integral_sq_linearComb_coord J coef, hsum_J]
  refine congrArg (c₀ ^ 2 + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp [coef]; simp [hk]

private lemma ceLevel_sq_sum_le (k : ℕ) (t : ℝ) :
    ∑ i : Fin (ceCount k), (bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k)) ^ 2 ≤ 1 := by
  by_cases hex : ∃ i : Fin (ceCount k),
      bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k) ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · have h1 := abs_le.mp (bipolarWavelet_abs_le_one
        ((t - (i₀ : ℝ) * ceSpacing k) / ceWidth k))
      nlinarith
    · intro j _ hji
      have hj0 : bipolarWavelet ((t - (j : ℝ) * ceSpacing k) / ceWidth k) = 0 := by
        by_contra hne; exact hji (bipolarWavelet_disjoint_support hne hi₀)
      rw [hj0, sq, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_univ i₀) hnot
  · push Not at hex
    rw [Finset.sum_eq_zero fun i _ ↦ by rw [hex i, sq, mul_zero]]
    exact zero_le_one

private lemma ceLevelSum_memLp_two (k : ℕ) (t : ℝ) : MemLp (ceLevelSum k t) 2 P_ce := by
  have h : ceLevelSum k t = fun ω ↦ ∑ i : Fin (ceCount k),
      bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k) * ω (Sum.inr ⟨k, i⟩) := by
    ext ω; exact ceLevelSum_apply k t ω
  rw [h]
  exact memLp_finsetSum Finset.univ fun i _ ↦ (memLp_coord_P_ce (Sum.inr ⟨k, i⟩)).const_mul _

private lemma cePartialSum_measurable (N : ℕ) (t : ℝ) : Measurable (cePartialSum N t) :=
  (measurable_pi_apply (Sum.inl ())).add
    (Finset.measurable_sum (Finset.range N) fun k _ ↦ (measurable_ceLevelSum k t).const_mul _)

private lemma cePartialSum_memLp_two (N : ℕ) (t : ℝ) : MemLp (cePartialSum N t) 2 P_ce := by
  have h : cePartialSum N t = (fun ω ↦ ω (Sum.inl ())) +
      fun ω ↦ ∑ k ∈ Finset.range N, ceBeta k * ceLevelSum k t ω := by
    ext ω; rfl
  rw [h]
  exact (memLp_coord_P_ce (Sum.inl ())).add
    (memLp_finsetSum (Finset.range N) fun k _ ↦ (ceLevelSum_memLp_two k t).const_mul _)

private lemma integral_ceLevelSum (k : ℕ) (t : ℝ) : ∫ ω, ceLevelSum k t ω ∂P_ce = 0 := by
  simp_rw [ceLevelSum_apply]
  rw [integral_finsetSum _ fun i _ ↦ ((memLp_coord_P_ce _).integrable (by norm_num)).const_mul _]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, integral_coord_P_ce, mul_zero]

private lemma integral_cePartialSum (N : ℕ) (t : ℝ) : ∫ ω, cePartialSum N t ω ∂P_ce = 0 := by
  simp_rw [cePartialSum]
  have hint_sum : Integrable (fun ω ↦ ∑ k ∈ Finset.range N, ceBeta k * ceLevelSum k t ω) P_ce :=
    (memLp_finsetSum (Finset.range N) fun k _ ↦
      (ceLevelSum_memLp_two k t).const_mul _).integrable (by norm_num)
  rw [integral_add ((memLp_coord_P_ce _).integrable (by norm_num)) hint_sum,
    integral_coord_P_ce, zero_add, integral_finsetSum _ fun k _ ↦
      ((ceLevelSum_memLp_two k t).integrable (by norm_num)).const_mul _]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, integral_ceLevelSum, mul_zero]

private lemma integral_sq_cePartialSum (N : ℕ) (t : ℝ) :
    ∫ ω, (cePartialSum N t ω) ^ 2 ∂P_ce =
      1 + ∑ k ∈ Finset.range N, ∑ i : Fin (ceCount k),
        (ceBeta k * bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k)) ^ 2 := by
  have heq : ∀ ω : Ω_ce, cePartialSum N t ω = 1 * ω (Sum.inl ()) +
      ∑ k ∈ Finset.range N, ∑ i : Fin (ceCount k),
        (ceBeta k * bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k)) *
          ω (Sum.inr ⟨k, i⟩) := by
    intro ω
    simp only [cePartialSum, one_mul, ceLevelSum_apply, Finset.mul_sum]
    refine congrArg (ω (Sum.inl ()) + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [heq]
  rw [integral_sq_sigma_coord 1 (Finset.range N)]
  norm_num

private lemma integral_sq_cePartialSum_diff {N M : ℕ} (hNM : N ≤ M) (t : ℝ) :
    ∫ ω, (cePartialSum M t ω - cePartialSum N t ω) ^ 2 ∂P_ce =
      ∑ k ∈ Finset.Ico N M, ceBeta k ^ 2 * ∑ i : Fin (ceCount k),
        (bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k)) ^ 2 := by
  have heq : ∀ ω : Ω_ce, cePartialSum M t ω - cePartialSum N t ω = 0 * ω (Sum.inl ()) +
      ∑ k ∈ Finset.Ico N M, ∑ i : Fin (ceCount k),
        (ceBeta k * bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k)) *
          ω (Sum.inr ⟨k, i⟩) := by
    intro ω
    simp only [cePartialSum, zero_mul, zero_add]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ceLevelSum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [heq]
  rw [integral_sq_sigma_coord 0 (Finset.Ico N M), sq, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma cePartialSum_sub_memLp_two_and_bound (N : ℕ) (t : ℝ) :
    MemLp (fun ω ↦ ceProcess t ω - cePartialSum N t ω) 2 P_ce ∧
      ∫ ω, (ceProcess t ω - cePartialSum N t ω) ^ 2 ∂P_ce ≤
        ∑' k : ℕ, ceBeta (N + k) ^ 2 := by
  let f : ℕ → Ω_ce → ℝ≥0∞ := fun M ω ↦
    ENNReal.ofReal ((cePartialSum (N + M) t ω - cePartialSum N t ω) ^ 2)
  have hf_meas : ∀ M, Measurable (f M) := fun M ↦
    (((cePartialSum_measurable (N + M) t).sub
      (cePartialSum_measurable N t)).pow_const 2).ennreal_ofReal
  have hlim_ae : (fun ω ↦ ENNReal.ofReal ((ceProcess t ω - cePartialSum N t ω) ^ 2)) =ᵐ[P_ce]
      fun ω ↦ liminf (fun M ↦ f M ω) atTop := by
    filter_upwards [ae_mem_ceGoodSet] with ω hω
    have hsum : Summable fun k ↦ ceBeta k * ceLevelSum k t ω := by
      refine Summable.of_norm_bounded ((mem_ceGoodSet_iff ω).mp hω) fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ceBeta_pos k)]
      exact mul_le_mul_of_nonneg_left (ceLevelSum_abs_le_ceMaxCoord k t ω) (ceBeta_pos k).le
    have htend : Tendsto (fun M ↦ cePartialSum (N + M) t ω - cePartialSum N t ω) atTop
        (𝓝 (ceProcess t ω - cePartialSum N t ω)) := by
      have htend_full : Tendsto (fun M ↦ cePartialSum M t ω) atTop (𝓝 (ceProcess t ω)) := by
        simp_rw [cePartialSum, ceProcess_of_mem hω]
        exact tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat
      exact (htend_full.comp ((tendsto_add_atTop_nat N).congr fun M ↦ add_comm M N)).sub_const _
    exact ((ENNReal.continuous_ofReal.comp
      (continuous_pow 2)).tendsto _ |>.comp htend).liminf_eq.symm
  have hsum_tail : Summable fun k : ℕ ↦ ceBeta (N + k) ^ 2 :=
    summable_ceBeta_sq.comp_injective (fun _ _ h ↦ by omega)
  have hfatou : ∫⁻ ω, ENNReal.ofReal ((ceProcess t ω - cePartialSum N t ω) ^ 2) ∂P_ce ≤
      ENNReal.ofReal (∑' k : ℕ, ceBeta (N + k) ^ 2) := by
    calc ∫⁻ ω, ENNReal.ofReal ((ceProcess t ω - cePartialSum N t ω) ^ 2) ∂P_ce
        = ∫⁻ ω, liminf (fun M ↦ f M ω) atTop ∂P_ce := lintegral_congr_ae hlim_ae
      _ ≤ liminf (fun M ↦ ∫⁻ ω, f M ω ∂P_ce) atTop := lintegral_liminf_le hf_meas
      _ ≤ ENNReal.ofReal (∑' k : ℕ, ceBeta (N + k) ^ 2) := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun M ↦ ?_)
        have hint : Integrable (fun ω ↦ (cePartialSum (N + M) t ω - cePartialSum N t ω) ^ 2) P_ce :=
          ((cePartialSum_memLp_two (N + M) t).sub (cePartialSum_memLp_two N t)).integrable_sq
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_sq_cePartialSum_diff (Nat.le_add_right N M) t]
        have hle1 : ∑ k ∈ Finset.Ico N (N + M), ceBeta k ^ 2 *
              ∑ i : Fin (ceCount k),
                (bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k)) ^ 2 ≤
            ∑ k ∈ Finset.Ico N (N + M), ceBeta k ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (sq_nonneg _) (ceLevel_sq_sum_le k t)
        have hshift : ∑ k ∈ Finset.Ico N (N + M), ceBeta k ^ 2 =
            ∑ k ∈ Finset.range M, ceBeta (N + k) ^ 2 := by
          clear hint hle1
          induction M with
          | zero => simp
          | succ M ih =>
            rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right N M),
              Finset.sum_range_succ, ih]
        exact hle1.trans (hshift.symm ▸
          hsum_tail.sum_le_tsum (Finset.range M) fun _ _ ↦ sq_nonneg _)
  have hint_sq : Integrable (fun ω ↦ (ceProcess t ω - cePartialSum N t ω) ^ 2) P_ce := by
    refine ⟨(((ceProcess_measurable t).sub
      (cePartialSum_measurable N t)).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω ↦ ‖(ceProcess t ω - cePartialSum N t ω) ^ 2‖ₑ) =
        fun ω ↦ ENNReal.ofReal ((ceProcess t ω - cePartialSum N t ω) ^ 2) := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hmem : MemLp (fun ω ↦ ceProcess t ω - cePartialSum N t ω) 2 P_ce :=
    (memLp_two_iff_integrable_sq
      ((ceProcess_measurable t).sub (cePartialSum_measurable N t)).aestronglyMeasurable).mpr hint_sq
  refine ⟨hmem, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hint_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact hfatou

private lemma ceProcess_memLp_two (t : ℝ) : MemLp (ceProcess t) 2 P_ce := by
  convert (cePartialSum_sub_memLp_two_and_bound 0 t).1.add (cePartialSum_memLp_two 0 t) using 1
  ext ω; simp

private lemma tendsto_cePartialSum_l2 (t : ℝ) :
    Tendsto (fun N ↦ ∫ ω, (ceProcess t ω - cePartialSum N t ω) ^ 2 ∂P_ce) atTop (𝓝 0) := by
  have htend_tail : Tendsto (fun N ↦ ∑' k : ℕ, ceBeta (N + k) ^ 2) atTop (𝓝 0) := by
    have heq : (fun N ↦ ∑' k : ℕ, ceBeta (N + k) ^ 2) =
        fun N ↦ (∑' k : ℕ, ceBeta k ^ 2) - ∑ k ∈ Finset.range N, ceBeta k ^ 2 := by
      ext N
      have h := summable_ceBeta_sq.sum_add_tsum_nat_add N
      simp_rw [add_comm N]
      linarith
    rw [heq]
    have ht := (tendsto_const_nhds (x := ∑' k : ℕ, ceBeta k ^ 2)).sub
      summable_ceBeta_sq.hasSum.tendsto_sum_nat
    rwa [sub_self] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_tail
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall fun N ↦ (cePartialSum_sub_memLp_two_and_bound N t).2)

private lemma integral_mul_le_sqrt_integral_sq' {f g : Ω_ce → ℝ}
    (hf : MemLp f 2 P_ce) (hg : MemLp g 2 P_ce) :
    |∫ ω, f ω * g ω ∂P_ce| ≤ √(∫ ω, f ω ^ 2 ∂P_ce) * √(∫ ω, g ω ^ 2 ∂P_ce) := by
  have hf2 : MemLp f (ENNReal.ofReal 2) P_ce := by simpa using hf
  have hg2 : MemLp g (ENNReal.ofReal 2) P_ce := by simpa using hg
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf2 hg2
  have habs : |∫ ω, f ω * g ω ∂P_ce| ≤ ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P_ce := by
    simpa [Real.norm_eq_abs, abs_mul] using norm_integral_le_integral_norm (fun ω ↦ f ω * g ω)
  have hrf : (∫ ω, ‖f ω‖ ^ (2 : ℝ) ∂P_ce) ^ (1 / 2 : ℝ) = √(∫ ω, f ω ^ 2 ∂P_ce) := by
    rw [Real.sqrt_eq_rpow]
    congr 2; ext ω; simp [Real.norm_eq_abs]
  have hrg : (∫ ω, ‖g ω‖ ^ (2 : ℝ) ∂P_ce) ^ (1 / 2 : ℝ) = √(∫ ω, g ω ^ 2 ∂P_ce) := by
    rw [Real.sqrt_eq_rpow]
    congr 2; ext ω; simp [Real.norm_eq_abs]
  rw [hrf, hrg] at hcs
  exact habs.trans hcs

private lemma tendsto_integral_sq_of_l2_tendsto {f : ℕ → Ω_ce → ℝ} {g : Ω_ce → ℝ}
    (hf : ∀ N, MemLp (f N) 2 P_ce) (hg : MemLp g 2 P_ce)
    (hl2 : Tendsto (fun N ↦ ∫ ω, (g ω - f N ω) ^ 2 ∂P_ce) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ ω, f N ω ^ 2 ∂P_ce) atTop (𝓝 (∫ ω, g ω ^ 2 ∂P_ce)) ∧
      Tendsto (fun N ↦ ∫ ω, f N ω ∂P_ce) atTop (𝓝 (∫ ω, g ω ∂P_ce)) := by
  have h1 : Tendsto (fun N ↦ ∫ ω, f N ω ^ 2 ∂P_ce) atTop (𝓝 (∫ ω, g ω ^ 2 ∂P_ce)) := by
    have hgap : ∀ N, |∫ ω, f N ω ^ 2 ∂P_ce - ∫ ω, g ω ^ 2 ∂P_ce| ≤
        (∫ ω, (g ω - f N ω) ^ 2 ∂P_ce) +
          2 * √(∫ ω, g ω ^ 2 ∂P_ce) * √(∫ ω, (g ω - f N ω) ^ 2 ∂P_ce) := by
      intro N
      let D : Ω_ce → ℝ := fun ω ↦ f N ω - g ω
      have hD : MemLp D 2 P_ce := (hf N).sub hg
      have hD_sq : ∫ ω, D ω ^ 2 ∂P_ce = ∫ ω, (g ω - f N ω) ^ 2 ∂P_ce :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp [D]; ring)
      have hid : ∀ ω, f N ω ^ 2 = D ω ^ 2 + 2 * (D ω * g ω) + g ω ^ 2 :=
        fun ω ↦ by dsimp [D]; ring
      have hmul2 : Integrable (fun ω ↦ 2 * (D ω * g ω)) P_ce := by
        simpa [Pi.mul_apply] using (hD.integrable_mul hg).const_mul 2
      have hD2 : Integrable (fun ω ↦ D ω ^ 2 + 2 * (D ω * g ω)) P_ce :=
        hD.integrable_sq.add hmul2
      have hint_eq : ∫ ω, f N ω ^ 2 ∂P_ce - ∫ ω, g ω ^ 2 ∂P_ce =
          (∫ ω, D ω ^ 2 ∂P_ce) + 2 * ∫ ω, D ω * g ω ∂P_ce := by
        simp_rw [hid]
        rw [integral_add hD2 hg.integrable_sq, integral_add hD.integrable_sq hmul2,
          integral_const_mul, add_sub_cancel_right]
      rw [hint_eq]
      have hcs := integral_mul_le_sqrt_integral_sq' hD hg
      rw [hD_sq] at hcs ⊢
      calc |∫ ω, (g ω - f N ω) ^ 2 ∂P_ce + 2 * ∫ ω, D ω * g ω ∂P_ce|
          ≤ |∫ ω, (g ω - f N ω) ^ 2 ∂P_ce| + |2 * ∫ ω, D ω * g ω ∂P_ce| := abs_add_le _ _
        _ = (∫ ω, (g ω - f N ω) ^ 2 ∂P_ce) + 2 * |∫ ω, D ω * g ω ∂P_ce| := by
            rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ _ := by linarith
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero, mul_zero, Real.sqrt_zero] using
        (hl2.add (((Real.continuous_sqrt.tendsto 0).comp hl2).const_mul
          (2 * √(∫ ω, g ω ^ 2 ∂P_ce)))))
      (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
      (Filter.Eventually.of_forall fun N ↦ by simpa [Real.dist_eq] using hgap N)
  have h2 : Tendsto (fun N ↦ ∫ ω, f N ω ∂P_ce) atTop (𝓝 (∫ ω, g ω ∂P_ce)) := by
    have hgap : ∀ N, |∫ ω, f N ω ∂P_ce - ∫ ω, g ω ∂P_ce| ≤
        √(∫ ω, (g ω - f N ω) ^ 2 ∂P_ce) := by
      intro N
      rw [← integral_sub ((hf N).integrable (by norm_num)) (hg.integrable (by norm_num))]
      have hcs := integral_mul_le_sqrt_integral_sq' ((hf N).sub hg) (memLp_const (1 : ℝ))
      have h1_int : ∫ _ : Ω_ce, (1 : ℝ) ^ 2 ∂P_ce = 1 := by simp
      have h_sq : ∫ ω, (f N ω - g ω) ^ 2 ∂P_ce = ∫ ω, (g ω - f N ω) ^ 2 ∂P_ce :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
      simpa [h1_int, h_sq] using hcs
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hl2))
      (Filter.Eventually.of_forall fun _ ↦ dist_nonneg)
      (Filter.Eventually.of_forall fun N ↦ by simpa [Real.dist_eq] using hgap N)
  exact ⟨h1, h2⟩

/-- Centeredness `∫ ω, ceProcess t ω ∂P_ce = 0` on `[0, 1]`. -/
theorem ceProcess_mean_zero (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, ceProcess t ω ∂P_ce = 0 := by
  have htend := (tendsto_integral_sq_of_l2_tendsto
    (fun N ↦ cePartialSum_memLp_two N t) (ceProcess_memLp_two t)
    (tendsto_cePartialSum_l2 t)).2
  have h0 : (fun N ↦ ∫ ω, cePartialSum N t ω ∂P_ce) = fun _ ↦ 0 :=
    funext fun N ↦ integral_cePartialSum N t
  rw [h0] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

/-- Gaussianity of `ceProcess` on `[0, 1]` under `P_ce`. -/
theorem ceProcess_isGaussianProcess :
    IsGaussianProcess (fun t : Set.Icc (0 : ℝ) 1 ↦ ceProcess t) P_ce := by
  refine ⟨fun I ↦ ?_⟩
  let X : Ω_ce → I → ℝ := fun ω t ↦ ceProcess t.1 ω
  change HasGaussianLaw X P_ce
  have hX_meas : Measurable X := measurable_pi_iff.mpr fun t ↦ ceProcess_measurable t.1
  rw [hasGaussianLaw_iff_charFunDual_map_eq hX_meas.aemeasurable]
  intro L
  let XN : ℕ → Ω_ce → I → ℝ := fun N ω t ↦ cePartialSum N t.1 ω
  have hXN_meas : ∀ N, Measurable (XN N) :=
    fun N ↦ measurable_pi_iff.mpr fun t ↦ cePartialSum_measurable N t.1
  have hXN_gauss : ∀ N, HasGaussianLaw (XN N) P_ce := by
    intro N
    let J₀ : Finset (Σ k : ℕ, Fin (ceCount k)) := (Finset.range N).sigma fun _ ↦ Finset.univ
    let J : Finset CEIdx := insert (Sum.inl ()) (J₀.image Sum.inr)
    have hind_J : HasGaussianLaw (fun ω : Ω_ce ↦ J.restrict ω) P_ce :=
      iIndepFun.hasGaussianLaw (fun e ↦ (hasLaw_coord_P_ce e.1).hasGaussianLaw)
        (iIndepFun_coord_P_ce.precomp Subtype.val_injective)
    let mem0 : (Sum.inl () : CEIdx) ∈ J := Finset.mem_insert_self _ _
    let memInr : ∀ k ∈ Finset.range N, ∀ i : Fin (ceCount k), (Sum.inr ⟨k, i⟩ : CEIdx) ∈ J :=
      fun k hk i ↦ Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem Sum.inr (Finset.mem_sigma.mpr ⟨hk, Finset.mem_univ i⟩))
    let K : (J → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun t : I ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) ⟨Sum.inl (), mem0⟩ +
        ∑ k ∈ (Finset.range N).attach, ∑ i : Fin (ceCount k.1),
          (ceBeta k.1 * bipolarWavelet ((t.1 - (i : ℝ) * ceSpacing k.1) / ceWidth k.1)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ)
              ⟨Sum.inr ⟨k.1, i⟩, memInr k.1 k.2 i⟩
    have hcomp : XN N = K ∘ (fun ω : Ω_ce ↦ J.restrict ω) := by
      ext ω t
      simp only [Function.comp_apply, XN, cePartialSum, ceLevelSum_apply, K,
        ContinuousLinearMap.pi_apply, add_apply, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, Finset.restrict, smul_eq_mul]
      refine congrArg (ω (Sum.inl ()) + ·) ?_
      rw [← Finset.sum_attach (Finset.range N) fun k ↦
        ceBeta k * ∑ i : Fin (ceCount k),
          bipolarWavelet ((t.1 - (i : ℝ) * ceSpacing k) / ceWidth k) * ω (Sum.inr ⟨k, i⟩)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcomp]; exact hind_J.map K
  let c : I → ℝ := fun t ↦ L (Pi.single t 1)
  have hL_rep : ∀ v : I → ℝ, L v = ∑ t : I, c t * v t := fun v ↦ by
    have hv : v = ∑ t : I, v t • Pi.single t (1 : ℝ) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hLXN_mem : ∀ N, MemLp (fun ω ↦ L (XN N ω)) 2 P_ce := fun N ↦ by
    have heq : (fun ω ↦ L (XN N ω)) = fun ω ↦ ∑ t : I, c t * cePartialSum N t.1 ω := by
      ext ω; simp [hL_rep, XN]
    rw [heq]; exact memLp_finsetSum _ fun t _ ↦ (cePartialSum_memLp_two N t.1).const_mul _
  have hLX_mem : MemLp (fun ω ↦ L (X ω)) 2 P_ce := by
    have heq : (fun ω ↦ L (X ω)) = fun ω ↦ ∑ t : I, c t * ceProcess t.1 ω := by
      ext ω; simp [hL_rep, X]
    rw [heq]; exact memLp_finsetSum _ fun t _ ↦ (ceProcess_memLp_two t.1).const_mul _
  have hl2_L : Tendsto (fun N ↦ ∫ ω, (L (X ω) - L (XN N ω)) ^ 2 ∂P_ce) atTop (𝓝 0) := by
    let nI : ℝ := ((Finset.univ : Finset I).card : ℝ)
    have hbound : ∀ N, ∫ ω, (L (X ω) - L (XN N ω)) ^ 2 ∂P_ce ≤
        nI * ∑ t : I, c t ^ 2 * ∫ ω, (ceProcess t.1 ω - cePartialSum N t.1 ω) ^ 2 ∂P_ce := by
      intro N
      have hpt : ∀ ω, (L (X ω) - L (XN N ω)) ^ 2 ≤
          nI * ∑ t : I, c t ^ 2 * (ceProcess t.1 ω - cePartialSum N t.1 ω) ^ 2 := fun ω ↦ by
        have hdiff : L (X ω) - L (XN N ω) =
            ∑ t : I, c t * (ceProcess t.1 ω - cePartialSum N t.1 ω) := by
          rw [hL_rep (X ω), hL_rep (XN N ω), ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ ↦ by dsimp [X, XN]; ring
        rw [hdiff]
        simpa only [mul_pow] using sq_sum_le_card_mul_sum_sq
          (s := (Finset.univ : Finset I))
          (f := fun t ↦ c t * (ceProcess t.1 ω - cePartialSum N t.1 ω))
      have hint_rhs : Integrable (fun ω ↦ nI * ∑ t : I, c t ^ 2 *
            (ceProcess t.1 ω - cePartialSum N t.1 ω) ^ 2) P_ce :=
        (integrable_finsetSum _ fun t _ ↦
          ((cePartialSum_sub_memLp_two_and_bound N t.1).1.integrable_sq).const_mul _).const_mul _
      calc ∫ ω, (L (X ω) - L (XN N ω)) ^ 2 ∂P_ce
          ≤ ∫ ω, (nI * ∑ t : I, c t ^ 2 *
              (ceProcess t.1 ω - cePartialSum N t.1 ω) ^ 2) ∂P_ce :=
            integral_mono (hLX_mem.sub (hLXN_mem N)).integrable_sq hint_rhs hpt
        _ = nI * ∑ t : I, c t ^ 2 * ∫ ω, (ceProcess t.1 ω - cePartialSum N t.1 ω) ^ 2 ∂P_ce := by
            rw [integral_const_mul, integral_finsetSum _ fun t _ ↦
              ((cePartialSum_sub_memLp_two_and_bound N t.1).1.integrable_sq).const_mul _]
            exact congrArg (nI * ·) (Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _)
    have hrhs_tend : Tendsto (fun N ↦ nI * ∑ t : I, c t ^ 2 *
        ∫ ω, (ceProcess t.1 ω - cePartialSum N t.1 ω) ^ 2 ∂P_ce) atTop (𝓝 0) := by
      have h0 : nI * ∑ t : I, c t ^ 2 * (0 : ℝ) = 0 := by simp
      conv_rhs => rw [← h0]
      exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun t _ ↦
        tendsto_const_nhds.mul (tendsto_cePartialSum_l2 t.1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall hbound)
  obtain ⟨hsq_tend, hmean_tend⟩ := tendsto_integral_sq_of_l2_tendsto hLXN_mem hLX_mem hl2_L
  have hvar_tend : Tendsto (fun N ↦ Var[fun ω ↦ L (XN N ω); P_ce]) atTop
      (𝓝 Var[fun ω ↦ L (X ω); P_ce]) := by
    simp_rw [fun N ↦ variance_eq_sub (hLXN_mem N), variance_eq_sub hLX_mem]
    exact hsq_tend.sub (hmean_tend.pow 2)
  have hchar_tend : Tendsto (fun N ↦ charFunDual (P_ce.map (XN N)) L) atTop
      (𝓝 (charFunDual (P_ce.map X) L)) := by
    have hcf_N : ∀ N, charFunDual (P_ce.map (XN N)) L =
        ∫ ω, Complex.exp ((L (XN N ω) : ℂ) * Complex.I) ∂P_ce := fun N ↦ by
      rw [charFunDual_apply]; exact integral_map (hXN_meas N).aemeasurable (by fun_prop)
    have hcf_X : charFunDual (P_ce.map X) L =
        ∫ ω, Complex.exp ((L (X ω) : ℂ) * Complex.I) ∂P_ce := by
      rw [charFunDual_apply]; exact integral_map hX_meas.aemeasurable (by fun_prop)
    simp_rw [hcf_N, hcf_X]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (Complex.measurable_exp.comp (((Complex.continuous_ofReal.comp
        L.continuous).measurable.comp (hXN_meas N)).mul_const Complex.I)).aestronglyMeasurable)
      (integrable_const 1)
      (fun N ↦ Filter.Eventually.of_forall fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [ae_mem_ceGoodSet] with ω hω
    have hpt : Tendsto (fun N ↦ XN N ω) atTop (𝓝 (X ω)) := by
      rw [tendsto_pi_nhds]; intro t
      have hsum : Summable fun k ↦ ceBeta k * ceLevelSum k t.1 ω := by
        refine Summable.of_norm_bounded ((mem_ceGoodSet_iff ω).mp hω) fun k ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ceBeta_pos k)]
        exact mul_le_mul_of_nonneg_left (ceLevelSum_abs_le_ceMaxCoord k t.1 ω) (ceBeta_pos k).le
      simp only [XN, X, cePartialSum, ceProcess_of_mem hω]
      exact tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).tendsto _ |>.comp hpt
  have hrhs_tend : Tendsto (fun N ↦ Complex.exp ((∫ ω, L (XN N ω) ∂P_ce) * Complex.I -
        (Var[fun ω ↦ L (XN N ω); P_ce] : ℂ) / 2)) atTop
      (𝓝 (Complex.exp ((∫ ω, L (X ω) ∂P_ce) * Complex.I -
        (Var[fun ω ↦ L (X ω); P_ce] : ℂ) / 2))) :=
    Complex.continuous_exp.tendsto _ |>.comp
      (((Complex.continuous_ofReal.tendsto _ |>.comp hmean_tend).mul tendsto_const_nhds).sub
        ((Complex.continuous_ofReal.tendsto _ |>.comp hvar_tend).div_const 2))
  have heqN : ∀ N, charFunDual (P_ce.map (XN N)) L =
      Complex.exp ((∫ ω, L (XN N ω) ∂P_ce) * Complex.I -
        (Var[fun ω ↦ L (XN N ω); P_ce] : ℂ) / 2) := fun N ↦ by
    simpa [Function.comp_def] using (hXN_gauss N).charFunDual_map_eq L
  simp_rw [heqN] at hchar_tend
  simpa [Function.comp_def] using tendsto_nhds_unique hchar_tend hrhs_tend

/-- Pointwise variance lower bound `1 ≤ covKernel ceProcess P_ce t t` on `[0, 1]`. -/
theorem ceProcess_covKernel_ge_one (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ covKernel ceProcess P_ce t t := by
  rw [covKernel_self_eq_integral_sq (ceProcess_memLp_two t) (ceProcess_mean_zero t ht)]
  have htend := (tendsto_integral_sq_of_l2_tendsto
    (fun N ↦ cePartialSum_memLp_two N t) (ceProcess_memLp_two t)
    (tendsto_cePartialSum_l2 t)).1
  refine ge_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ?_)
  rw [integral_sq_cePartialSum N t]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Non-degeneracy `0 < sInf {covKernel ceProcess P_ce t t | t ∈ [0, 1]}`. -/
theorem ceProcess_sInf_covKernel_pos :
    0 < sInf ((fun t ↦ covKernel ceProcess P_ce t t) '' Set.Icc (0 : ℝ) 1) := by
  have hge1 : 1 ≤ sInf ((fun t ↦ covKernel ceProcess P_ce t t) '' Set.Icc (0 : ℝ) 1) := by
    refine le_csInf ⟨covKernel ceProcess P_ce 0 0, 0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩; exact ceProcess_covKernel_ge_one t ht
  linarith

private lemma ceLevel_diff_sq_sum_le (k : ℕ) (u v : ℝ) :
    ∑ i : Fin (ceCount k),
      (bipolarWavelet ((u - (i : ℝ) * ceSpacing k) / ceWidth k) -
        bipolarWavelet ((v - (i : ℝ) * ceSpacing k) / ceWidth k)) ^ 2 ≤
      min 4 (32 * (|u - v| / ceWidth k) ^ 2) := by
  let ψ : Fin (ceCount k) → ℝ → ℝ := fun i t ↦
    bipolarWavelet ((t - (i : ℝ) * ceSpacing k) / ceWidth k)
  change ∑ i : Fin (ceCount k), (ψ i u - ψ i v) ^ 2 ≤ _
  have h4 : ∑ i : Fin (ceCount k), (ψ i u - ψ i v) ^ 2 ≤ 4 := by
    have hsq : ∀ i, (ψ i u - ψ i v) ^ 2 ≤ 2 * ψ i u ^ 2 + 2 * ψ i v ^ 2 :=
      fun i ↦ by nlinarith [sq_nonneg (ψ i u + ψ i v)]
    calc ∑ i : Fin (ceCount k), (ψ i u - ψ i v) ^ 2
        ≤ ∑ i : Fin (ceCount k), (2 * ψ i u ^ 2 + 2 * ψ i v ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hsq i
      _ = 2 * ∑ i, ψ i u ^ 2 + 2 * ∑ i, ψ i v ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * 1 + 2 * 1 := add_le_add
          (mul_le_mul_of_nonneg_left (ceLevel_sq_sum_le k u) (by norm_num))
          (mul_le_mul_of_nonneg_left (ceLevel_sq_sum_le k v) (by norm_num))
      _ = 4 := by norm_num
  have h32 : ∑ i : Fin (ceCount k), (ψ i u - ψ i v) ^ 2 ≤ 32 * (|u - v| / ceWidth k) ^ 2 := by
    have hψ_lip : ∀ i, (ψ i u - ψ i v) ^ 2 ≤ 16 * (|u - v| / ceWidth k) ^ 2 := by
      intro i
      have h := bipolarWavelet_lipschitz ((u - (i : ℝ) * ceSpacing k) / ceWidth k)
        ((v - (i : ℝ) * ceSpacing k) / ceWidth k)
      have hdiff : (u - (i : ℝ) * ceSpacing k) / ceWidth k -
          (v - (i : ℝ) * ceSpacing k) / ceWidth k = (u - v) / ceWidth k := by ring
      rw [hdiff, abs_div, abs_of_pos (ceWidth_pos k)] at h
      have hsq : (ψ i u - ψ i v) ^ 2 ≤ (4 * (|u - v| / ceWidth k)) ^ 2 := by
        rw [← sq_abs (ψ i u - ψ i v)]
        exact sq_le_sq' (by linarith [abs_nonneg (ψ i u - ψ i v)]) h
      linarith [show (4 * (|u - v| / ceWidth k)) ^ 2 = 16 * (|u - v| / ceWidth k) ^ 2 by ring]
    let su := (Finset.univ : Finset (Fin (ceCount k))).filter fun i ↦ ψ i u ≠ 0
    let sv := (Finset.univ : Finset (Fin (ceCount k))).filter fun i ↦ ψ i v ≠ 0
    have hsu_card : su.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, su] at ha hb
      exact bipolarWavelet_disjoint_support ha hb
    have hsv_card : sv.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sv] at ha hb
      exact bipolarWavelet_disjoint_support ha hb
    have hcard : (su ∪ sv).card ≤ 2 := (Finset.card_union_le su sv).trans (by omega)
    have hsub : ∀ i : Fin (ceCount k), i ∉ su ∪ sv → (ψ i u - ψ i v) ^ 2 = 0 := by
      intro i hi
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not,
        su, sv] at hi
      rw [hi.1, hi.2, sub_zero, sq, zero_mul]
    calc ∑ i : Fin (ceCount k), (ψ i u - ψ i v) ^ 2
        = ∑ i ∈ su ∪ sv, (ψ i u - ψ i v) ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hsub i hi]
      _ ≤ ∑ _i ∈ su ∪ sv, (16 * (|u - v| / ceWidth k) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hψ_lip i
      _ = ((su ∪ sv).card : ℝ) * (16 * (|u - v| / ceWidth k) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (16 * (|u - v| / ceWidth k) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 32 * (|u - v| / ceWidth k) ^ 2 := by ring
  exact le_min h4 h32

/-- Series formula for the increment variance of `ceProcess`. -/
theorem gaussianIncrementVar_ceProcess_eq (u v : ℝ) :
    gaussianIncrementVar ceProcess P_ce u v =
      ∑' k : ℕ, ceBeta k ^ 2 * ∑ i : Fin (ceCount k),
        (bipolarWavelet ((u - (i : ℝ) * ceSpacing k) / ceWidth k) -
          bipolarWavelet ((v - (i : ℝ) * ceSpacing k) / ceWidth k)) ^ 2 := by
  rw [gaussianIncrementVar_apply]
  let D : ℕ → Ω_ce → ℝ := fun N ω ↦ cePartialSum N u ω - cePartialSum N v ω
  have hD_mem : ∀ N, MemLp (D N) 2 P_ce := fun N ↦
    (cePartialSum_memLp_two N u).sub (cePartialSum_memLp_two N v)
  have hG_mem : MemLp (fun ω ↦ ceProcess u ω - ceProcess v ω) 2 P_ce :=
    (ceProcess_memLp_two u).sub (ceProcess_memLp_two v)
  have hl2 : Tendsto (fun N ↦ ∫ ω, ((ceProcess u ω - ceProcess v ω) - D N ω) ^ 2 ∂P_ce)
      atTop (𝓝 0) := by
    have hbd : ∀ N, ∫ ω, ((ceProcess u ω - ceProcess v ω) - D N ω) ^ 2 ∂P_ce ≤
        2 * ∫ ω, (ceProcess u ω - cePartialSum N u ω) ^ 2 ∂P_ce +
          2 * ∫ ω, (ceProcess v ω - cePartialSum N v ω) ^ 2 ∂P_ce := by
      intro N
      have hpt : ∀ ω, ((ceProcess u ω - ceProcess v ω) - D N ω) ^ 2 ≤
          2 * (ceProcess u ω - cePartialSum N u ω) ^ 2 +
            2 * (ceProcess v ω - cePartialSum N v ω) ^ 2 := fun ω ↦ by
        dsimp [D]
        nlinarith [sq_nonneg ((ceProcess u ω - cePartialSum N u ω) +
          (ceProcess v ω - cePartialSum N v ω))]
      have h1 := (cePartialSum_sub_memLp_two_and_bound N u).1.integrable_sq
      have h2 := (cePartialSum_sub_memLp_two_and_bound N v).1.integrable_sq
      calc ∫ ω, ((ceProcess u ω - ceProcess v ω) - D N ω) ^ 2 ∂P_ce
          ≤ ∫ ω, (2 * (ceProcess u ω - cePartialSum N u ω) ^ 2 +
              2 * (ceProcess v ω - cePartialSum N v ω) ^ 2) ∂P_ce :=
            integral_mono (hG_mem.sub (hD_mem N)).integrable_sq
              ((h1.const_mul 2).add (h2.const_mul 2)) hpt
        _ = 2 * ∫ ω, (ceProcess u ω - cePartialSum N u ω) ^ 2 ∂P_ce +
              2 * ∫ ω, (ceProcess v ω - cePartialSum N v ω) ^ 2 ∂P_ce := by
            rw [integral_add (h1.const_mul 2) (h2.const_mul 2),
              integral_const_mul, integral_const_mul]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero, add_zero] using
        (((tendsto_cePartialSum_l2 u).const_mul 2).add
          ((tendsto_cePartialSum_l2 v).const_mul 2)))
      (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall hbd)
  have htend := (tendsto_integral_sq_of_l2_tendsto hD_mem hG_mem hl2).1
  have hD_sq : ∀ N, ∫ ω, D N ω ^ 2 ∂P_ce =
      ∑ k ∈ Finset.range N, ceBeta k ^ 2 * ∑ i : Fin (ceCount k),
        (bipolarWavelet ((u - (i : ℝ) * ceSpacing k) / ceWidth k) -
          bipolarWavelet ((v - (i : ℝ) * ceSpacing k) / ceWidth k)) ^ 2 := by
    intro N
    have heq : ∀ ω : Ω_ce, D N ω = 0 * ω (Sum.inl ()) +
        ∑ k ∈ Finset.range N, ∑ i : Fin (ceCount k),
          (ceBeta k * (bipolarWavelet ((u - (i : ℝ) * ceSpacing k) / ceWidth k) -
            bipolarWavelet ((v - (i : ℝ) * ceSpacing k) / ceWidth k))) *
            ω (Sum.inr ⟨k, i⟩) := by
      intro ω
      simp only [D, cePartialSum, zero_mul, zero_add, add_sub_add_left_eq_sub,
        ← Finset.sum_sub_distrib, ceLevelSum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [heq]
    rw [integral_sq_sigma_coord 0 (Finset.range N), sq, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum : Summable fun k : ℕ ↦ ceBeta k ^ 2 * ∑ i : Fin (ceCount k),
      (bipolarWavelet ((u - (i : ℝ) * ceSpacing k) / ceWidth k) -
        bipolarWavelet ((v - (i : ℝ) * ceSpacing k) / ceWidth k)) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left
        ((ceLevel_diff_sq_sum_le k u v).trans (min_le_left _ _)) (sq_nonneg _))
      (summable_ceBeta_sq.mul_right 4)
  simp_rw [hD_sq] at htend
  exact tendsto_nhds_unique htend hsum.hasSum.tendsto_sum_nat

/-- Upper series bound on `supGaussianIncrementVar ceProcess P_ce x`. -/
theorem supGaussianIncrementVar_ceProcess_le {x : ℝ} (hx : 0 ≤ x) :
    supGaussianIncrementVar ceProcess P_ce x ≤
      ∑' k : ℕ, ceBeta k ^ 2 * min 4 (32 * (x / ceWidth k) ^ 2) := by
  have hsum : Summable fun k : ℕ ↦ ceBeta k ^ 2 * min 4 (32 * (x / ceWidth k) ^ 2) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (le_min (by norm_num) (by positivity)))
      (fun k ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _))
      (summable_ceBeta_sq.mul_right 4)
  rw [supGaussianIncrementVar_def]
  refine csSup_le ⟨0, 0, Set.left_mem_Icc.mpr zero_le_one, 0, Set.left_mem_Icc.mpr zero_le_one,
      by simpa using hx, (gaussianIncrementVar_self ceProcess P_ce 0).symm⟩ ?_
  rintro r ⟨u, _, v, _, huv, rfl⟩
  rw [gaussianIncrementVar_ceProcess_eq]
  have hsum_uv : Summable fun k : ℕ ↦ ceBeta k ^ 2 * ∑ i : Fin (ceCount k),
      (bipolarWavelet ((u - (i : ℝ) * ceSpacing k) / ceWidth k) -
        bipolarWavelet ((v - (i : ℝ) * ceSpacing k) / ceWidth k)) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left
        ((ceLevel_diff_sq_sum_le k u v).trans (min_le_left _ _)) (sq_nonneg _))
      (summable_ceBeta_sq.mul_right 4)
  refine hsum_uv.tsum_le_tsum (fun k ↦ ?_) hsum
  refine mul_le_mul_of_nonneg_left ((ceLevel_diff_sq_sum_le k u v).trans ?_) (sq_nonneg _)
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (ceWidth_pos k).le)
      (div_le_div_of_nonneg_right huv (ceWidth_pos k).le) 2) (by norm_num))

private lemma gaussianIncrementVar_ceProcess_width_quarter_ge (m : ℕ) :
    ceBeta m ^ 2 ≤ gaussianIncrementVar ceProcess P_ce (ceWidth m / 4) 0 := by
  rw [gaussianIncrementVar_ceProcess_eq]
  have hsum : Summable fun k : ℕ ↦ ceBeta k ^ 2 * ∑ i : Fin (ceCount k),
      (bipolarWavelet (((ceWidth m / 4) - (i : ℝ) * ceSpacing k) / ceWidth k) -
        bipolarWavelet ((0 - (i : ℝ) * ceSpacing k) / ceWidth k)) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left
        ((ceLevel_diff_sq_sum_le k (ceWidth m / 4) 0).trans (min_le_left _ _)) (sq_nonneg _))
      (summable_ceBeta_sq.mul_right 4)
  have hle := hsum.le_tsum m fun k _ ↦ mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine le_trans ?_ hle
  let i₀ : Fin (ceCount m) := ⟨0, ceCount_pos m⟩
  have hsingle := Finset.single_le_sum (f := fun i : Fin (ceCount m) ↦
      (bipolarWavelet (((ceWidth m / 4) - (i : ℝ) * ceSpacing m) / ceWidth m) -
        bipolarWavelet ((0 - (i : ℝ) * ceSpacing m) / ceWidth m)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  have hi0 : (i₀ : ℝ) = 0 := by simp [i₀]
  have harg1 : (((ceWidth m / 4) - (i₀ : ℝ) * ceSpacing m) / ceWidth m) = 1 / 4 := by
    rw [hi0, zero_mul, sub_zero, div_div, mul_comm 4, ← div_div, div_self (ceWidth_pos m).ne']
  have harg2 : ((0 - (i₀ : ℝ) * ceSpacing m) / ceWidth m) = 0 := by
    rw [hi0, zero_mul, sub_zero, zero_div]
  have hval : (bipolarWavelet (((ceWidth m / 4) - (i₀ : ℝ) * ceSpacing m) / ceWidth m) -
      bipolarWavelet ((0 - (i₀ : ℝ) * ceSpacing m) / ceWidth m)) ^ 2 = 1 := by
    rw [harg1, harg2, bipolarWavelet_one_fourth, bipolarWavelet_of_nonpos le_rfl]; norm_num
  exact le_mul_of_one_le_right (sq_nonneg _) (hval.symm.trans_le hsingle)

/-- Strict positivity of `supGaussianIncrementVar ceProcess P_ce (ceBlockLen m)`. -/
theorem supGaussianIncrementVar_ceProcess_blockLen_pos (m : ℕ) :
    0 < supGaussianIncrementVar ceProcess P_ce (ceBlockLen m) := by
  have hu : ceWidth m / 4 ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (ceWidth_pos m).le (by norm_num), ?_⟩
    have hle : ceWidth m ≤ 1 := by
      rw [ceWidth_apply]
      have : (1 : ℝ) ≤ 4 * (ceCount m : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (mul_pos (by norm_num) (ceCount_pos m))
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hdist : |ceWidth m / 4 - 0| ≤ ceBlockLen m := by
    rw [sub_zero, abs_of_pos (div_pos (ceWidth_pos m) (by norm_num)),
      ceWidth_eq_spacing_div_four, ceBlockLen_eq_mul_spacing]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ceExpM (m + 1) := by
      exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
    nlinarith [ceSpacing_pos m]
  have hbdd := ceProcess_isGaussianProcess.supGaussianIncrementVar_bddAbove_of_continuousOn
    ceProcess_mean_zero ceProcess_continuousOn
  have hge := gaussianIncrementVar_le_supGaussianIncrementVar ceProcess P_ce
    hu (Set.left_mem_Icc.mpr zero_le_one) hdist hbdd
  exact (sq_pos_of_pos (ceBeta_pos m)).trans_le
    ((gaussianIncrementVar_ceProcess_width_quarter_ge m).trans hge)

/-! ### 2. Entropy Condition `(ovabs.3)` for `ceProcess` -/

private lemma log_inv_ceWidth_le_two_mul_log_ceCount (k : ℕ) :
    Real.log (1 / ceWidth k) ≤ 2 * Real.log (ceCount k : ℝ) := by
  have hinv : 1 / ceWidth k = (2 : ℝ) ^ ceExpB (k + 1) := by
    rw [ceWidth_eq_two_zpow, zpow_neg, zpow_natCast, one_div, inv_inv]
  have hcnt : (ceCount k : ℝ) = (2 : ℝ) ^ (ceExpA (k + 1) + ceExpM (k + 1)) := by
    rw [ceCount_apply]; push_cast; rfl
  rw [hinv, hcnt, Real.log_pow, Real.log_pow]
  have hB_le : ceExpB (k + 1) ≤ 2 * (ceExpA (k + 1) + ceExpM (k + 1)) := by
    rw [ceExpB_succ]; linarith [ceExpA_add_ceExpM_ge k]
  have hB_real : (ceExpB (k + 1) : ℝ) ≤ 2 * (ceExpA (k + 1) + ceExpM (k + 1) : ℕ) := by
    exact_mod_cast hB_le
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  nlinarith

/-- Entropy condition `(ovabs.3)` holds for `ceProcess`. -/
theorem ceProcess_ovabs3 :
    Tendsto (fun x ↦ supGaussianIncrementVar ceProcess P_ce x * Real.log (1 / x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  let g : ℝ → ℕ → ℝ := fun x k ↦
    ceBeta k ^ 2 * min 4 (32 * (x / ceWidth k) ^ 2) * Real.log (1 / x)
  have hg_sum : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      supGaussianIncrementVar ceProcess P_ce x * Real.log (1 / x) ≤ ∑' k : ℕ, g x k := by
    intro x hx
    have hlog_nn : 0 ≤ Real.log (1 / x) :=
      (Real.log_pos (one_lt_one_div hx.1 hx.2)).le
    have hle := mul_le_mul_of_nonneg_right (supGaussianIncrementVar_ceProcess_le hx.1.le) hlog_nn
    exact hle.trans_eq (tsum_mul_right.symm)
  have hg_bound : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ k : ℕ, ‖g x k‖ ≤ 64 * ceGamma k ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx k
    have hlog_nn : 0 ≤ Real.log (1 / x) :=
      (Real.log_pos (one_lt_one_div hx.1 hx.2)).le
    have hg_nn : 0 ≤ g x k := mul_nonneg
      (mul_nonneg (sq_nonneg _) (le_min (by norm_num) (by positivity))) hlog_nn
    rw [Real.norm_of_nonneg hg_nn]
    have hlog_N : 0 < 2 * Real.log (ceCount k : ℝ) := by linarith [two_log_ceCount_gt_36 k]
    have hbeta_sq : ceBeta k ^ 2 = ceGamma k ^ 2 / (2 * Real.log (ceCount k : ℝ)) := by
      rw [ceBeta_apply, div_pow, Real.sq_sqrt hlog_N.le]
    rcases le_total (ceWidth k) x with hwx | hxw
    · have hlog_x : Real.log (1 / x) ≤ 2 * Real.log (ceCount k : ℝ) :=
        (Real.log_le_log (one_div_pos.mpr hx.1)
          (one_div_le_one_div_of_le (ceWidth_pos k) hwx)).trans
          (log_inv_ceWidth_le_two_mul_log_ceCount k)
      calc g x k
          ≤ ceBeta k ^ 2 * 4 * (2 * Real.log (ceCount k : ℝ)) := by
            refine mul_le_mul ?_ hlog_x hlog_nn (mul_nonneg (sq_nonneg _) (by norm_num))
            exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
        _ = 4 * ceGamma k ^ 2 := by
            have hne : Real.log (ceCount k : ℝ) ≠ 0 := (log_ceCount_pos k).ne'
            rw [hbeta_sq]; field_simp
        _ ≤ 64 * ceGamma k ^ 2 := by linarith [sq_nonneg (ceGamma k)]
    · have hw_pos : 0 < ceWidth k := ceWidth_pos k
      have hu_ge1 : 1 ≤ ceWidth k / x := (one_le_div hx.1).mpr hxw
      have hlog_split : Real.log (1 / x) =
          Real.log (1 / ceWidth k) + Real.log (ceWidth k / x) := by
        rw [← Real.log_mul (one_div_pos.mpr hw_pos).ne' (div_pos hw_pos hx.1).ne']
        congr 1; field_simp
      have hratio_le1 : x / ceWidth k ≤ 1 := (div_le_one hw_pos).mpr hxw
      have hquad_log : (x / ceWidth k) ^ 2 * Real.log (ceWidth k / x) ≤ 1 := by
        have h1 : Real.log (ceWidth k / x) ≤ ceWidth k / x :=
          (Real.log_le_sub_one_of_pos (div_pos hw_pos hx.1)).trans (by linarith)
        calc (x / ceWidth k) ^ 2 * Real.log (ceWidth k / x)
            ≤ (x / ceWidth k) ^ 2 * (ceWidth k / x) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = x / ceWidth k := by field_simp
          _ ≤ 1 := hratio_le1
      have hterm_log : (x / ceWidth k) ^ 2 * Real.log (1 / x) ≤
          4 * Real.log (ceCount k : ℝ) := by
        have h1 : (x / ceWidth k) ^ 2 * Real.log (1 / ceWidth k) ≤
            2 * Real.log (ceCount k : ℝ) := by
          calc (x / ceWidth k) ^ 2 * Real.log (1 / ceWidth k)
              ≤ 1 * Real.log (1 / ceWidth k) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg ?_)
                · exact pow_le_one₀ (div_nonneg hx.1.le hw_pos.le) hratio_le1
                · rw [one_le_div hw_pos]
                  have hlt := ceWidth_pos k
                  rw [ceWidth_eq_two_zpow, zpow_neg, zpow_natCast]
                  exact inv_le_one_of_one_le₀
                    (by exact_mod_cast Nat.one_le_pow _ 2 (by norm_num))
            _ ≤ 2 * Real.log (ceCount k : ℝ) :=
              by simpa only [one_mul] using log_inv_ceWidth_le_two_mul_log_ceCount k
        have h2 : (1 : ℝ) ≤ 2 * Real.log (ceCount k : ℝ) := by linarith [two_log_ceCount_gt_36 k]
        rw [hlog_split, mul_add]
        linarith
      calc g x k
          ≤ ceBeta k ^ 2 * (32 * (x / ceWidth k) ^ 2) * Real.log (1 / x) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog_nn
            exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
        _ = 32 * ceBeta k ^ 2 * ((x / ceWidth k) ^ 2 * Real.log (1 / x)) := by ring
        _ ≤ 32 * ceBeta k ^ 2 * (4 * Real.log (ceCount k : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hterm_log (mul_nonneg (by norm_num) (sq_nonneg _))
        _ = 64 * ceGamma k ^ 2 := by
            have hne : Real.log (ceCount k : ℝ) ≠ 0 := (log_ceCount_pos k).ne'
            rw [hbeta_sq]; field_simp; ring
  have hg_lim : ∀ k : ℕ, Tendsto (fun x ↦ g x k) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    intro k
    have hmul_log : Tendsto (fun x : ℝ ↦ x * Real.log x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa only [zero_mul] using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsq_log : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.log (1 / x))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have heq : (fun x : ℝ ↦ x ^ 2 * Real.log (1 / x)) = fun x ↦ -(x * (x * Real.log x)) := by
        ext x; rw [one_div, Real.log_inv]; ring
      rw [heq]
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds |>.mul hmul_log).neg
    let U : ℝ → ℝ := fun x ↦ (ceBeta k ^ 2 * 32 / ceWidth k ^ 2) * (x ^ 2 * Real.log (1 / x))
    have hU : Tendsto U (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa [U] using hsq_log.const_mul (ceBeta k ^ 2 * 32 / ceWidth k ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hlog_nn : 0 ≤ Real.log (1 / x) := (Real.log_pos (one_lt_one_div hx.1 hx.2)).le
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (le_min (by norm_num) (by positivity))) hlog_nn
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
      have hlog_nn : 0 ≤ Real.log (1 / x) := (Real.log_pos (one_lt_one_div hx.1 hx.2)).le
      dsimp only [g, U]
      calc ceBeta k ^ 2 * min 4 (32 * (x / ceWidth k) ^ 2) * Real.log (1 / x)
          ≤ ceBeta k ^ 2 * (32 * (x / ceWidth k) ^ 2) * Real.log (1 / x) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog_nn
            exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
        _ = (ceBeta k ^ 2 * 32 / ceWidth k ^ 2) * (x ^ 2 * Real.log (1 / x)) := by
            rw [div_pow]; ring
  have htsum_tend : Tendsto (fun x ↦ ∑' k : ℕ, g x k) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence
      (summable_ceGamma_sq.mul_left 64) hg_lim hg_bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htsum_tend ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact mul_nonneg (supGaussianIncrementVar_nonneg ceProcess P_ce hx.1.le)
      (Real.log_pos (one_lt_one_div hx.1 hx.2)).le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    exact hg_sum x hx

end Papers.arxiv_2106_00542
