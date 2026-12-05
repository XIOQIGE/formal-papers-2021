module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siegfried Hörmann, Thomas Kuenzer, Gregory
   Rice, "Estimating the conditional distribution in functional regression problems",
   arXiv:2105.01412 (v1), https://arxiv.org/abs/2105.01412. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01412.Model
public import Papers.arxiv_2105_01412.OperatorEstimator
public import Papers.arxiv_2105_01412.ContinuousOperatorEstimator

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Continuous-Path Gaussian Consistency (`p:mainc2`)

Formalizes Proposition `p:mainc2` of Hörmann, Kuenzer, and Rice (`arXiv:2105.01412v1`,
`L499–506`, `L1508–1567`): when `H₂ = C(unitInterval, ℝ)`, Assumption `a:continuoussetting`
(`ContinuousSetting`) holds with exponent `0 < α ≤ 1`, and `m_n → ∞` satisfies
`m_n = o(n^{\alpha/2})`, the single-truncated FPCA estimator `hatRho` satisfies Assumption
`a:consist2C` (`ContinuousGaussConsistency`):
* `empiricalPredErrKernelC_hatRho_norm_le` and `tendstoInMeasure_empiricalPredErrKernelC_hatRho`:
  uniform convergence in probability of `empiricalPredErrKernelC` to `0` (`a:consist2C`(a)).
* `varDiffHatGammaC_hatRho_le`: uniform Hölder envelope on `varDiffHatGammaC` via exact centering
  and the empirical Bessel projection bound (`a:consist2C`(b)).
* `continuousGaussConsistency_hatRho`: full proof of Proposition `p:mainc2`.
-/

namespace Papers.arxiv_2105_01412

open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

public section

section MainPropositionC2

variable {H₁ Ω E : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {M : RegressionModel P (H₁ := H₁) (H₂ := C(unitInterval, ℝ))}

private lemma norm_evalCLM_le_one (u : unitInterval) :
    ‖(ContinuousMap.evalCLM ℝ u : C(unitInterval, ℝ) →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa [Real.norm_eq_abs, one_mul] using f.norm_coe_le_norm u

/-- Deterministic uniform bound on `‖empiricalPredErrKernelC ...‖` via orthogonal cancellation
of the bias and variance terms (`L1511–1531`). -/
theorem empiricalPredErrKernelC_hatRho_norm_le (hs : HilbertSetting P μ M) {m : ℕ → ℝ}
    {n : ℕ} (hm : 0 < m n) (ω : Ω) :
    ‖empiricalPredErrKernelC M.ρ (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x) M.X n ω‖ ≤
      ‖hs.ρOp‖ ^ 2 * (m n)⁻¹ + m n * (⨆ u : unitInterval, ‖empEpsX M n ω u‖) ^ 2 := by
  let T := truncationParam M.X m n ω
  let PiPerp := 1 - hatProj M.X n T ω
  let C := hatCovX M.X n ω
  let Ci := hatCovXInvTrunc M.X m n ω
  let Ehat := hatCovEpsX M.ε M.X n ω
  let r : unitInterval → H₁ := fun u ↦
    (InnerProductSpace.toDual ℝ H₁).symm
      ((ContinuousMap.evalCLM ℝ u : C(unitInterval, ℝ) →L[ℝ] ℝ).comp hs.ρOp)
  have hr_apply : ∀ (u : unitInterval) (x : H₁), ⟪r u, x⟫_ℝ = hs.ρOp x u := fun u x ↦ by
    dsimp only [r]
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousMap.evalCLM_apply]
  have hr_norm : ∀ u : unitInterval, ‖r u‖ ≤ ‖hs.ρOp‖ := fun u ↦ by
    dsimp only [r]
    rw [LinearIsometryEquiv.norm_map]
    exact ((ContinuousMap.evalCLM ℝ u : C(unitInterval, ℝ) →L[ℝ] ℝ).opNorm_comp_le
      hs.ρOp).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_evalCLM_le_one u))
  let v : unitInterval → H₁ := fun u ↦ Ci (empEpsX M n ω u) - PiPerp (r u)
  have hCi_sym : ∀ x y : H₁, ⟪x, Ci y⟫_ℝ = ⟪Ci x, y⟫_ℝ := fun x y ↦
    (isSymmetric_hatCovXInvTrunc M.X m n ω x y).symm
  have hPi_sym : ∀ x y : H₁, ⟪x, PiPerp y⟫_ℝ = ⟪PiPerp x, y⟫_ℝ := fun x y ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left,
      (isSelfAdjoint_one_sub_hatProj M.X n T ω).adjoint_eq]
  have hdiff_eq : ∀ (k : ℕ) (u : unitInterval),
      hatRho M.X M.Y m n ω (M.X (k : ℤ) ω) u - M.ρ (M.X (k : ℤ) ω) u =
        ⟪v u, M.X (k : ℤ) ω⟫_ℝ := fun k u ↦ by
    have h1 : Ehat (Ci (M.X (k : ℤ) ω)) u = ⟪Ci (empEpsX M n ω u), M.X (k : ℤ) ω⟫_ℝ := by
      rw [hatCovEpsX_apply_eval, hCi_sym]
    have h2 : hs.ρOp (PiPerp (M.X (k : ℤ) ω)) u = ⟪PiPerp (r u), M.X (k : ℤ) ω⟫_ℝ := by
      rw [← hr_apply, hPi_sym]
    rw [← neg_sub (M.ρ (M.X (k : ℤ) ω) u),
      show M.ρ (M.X (k : ℤ) ω) u - hatRho M.X M.Y m n ω (M.X (k : ℤ) ω) u =
        (hs.ρOp - hatRho M.X M.Y m n ω) (M.X (k : ℤ) ω) u by simp [hs.hρ],
      sub_hatRho_eq M hs.hρ m n ω, sub_apply (hs.ρOp ∘L PiPerp), ContinuousMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, neg_sub]
    change Ehat (Ci (M.X (k : ℤ) ω)) u - hs.ρOp (PiPerp (M.X (k : ℤ) ω)) u = _
    rw [h1, h2, ← inner_sub_left]
  have hker_eq : ∀ t s : unitInterval,
      empiricalPredErrKernelC M.ρ (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x) M.X n ω (t, s) =
        ⟪Ci (empEpsX M n ω t), empEpsX M n ω s⟫_ℝ +
          ⟪(PiPerp ∘L C) (PiPerp (r t)), r s⟫_ℝ := fun t s ↦ by
    rw [empiricalPredErrKernelC_apply]
    have hcov_vs : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          ⟪v t, M.X (k : ℤ) ω⟫_ℝ * ⟪v s, M.X (k : ℤ) ω⟫_ℝ = ⟪C (v t), v s⟫_ℝ := by
      simp only [C, hatCovX_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm (v t), real_inner_comm (v s)]
    simp_rw [hdiff_eq]
    rw [hcov_vs]
    have hC_vt : C (v t) = (C ∘L Ci) (empEpsX M n ω t) - (C ∘L PiPerp) (r t) := by
      simp [v, map_sub]
    rw [hC_vt, inner_sub_left, inner_sub_right, inner_sub_right]
    have h11 : ⟪(C ∘L Ci) (empEpsX M n ω t), Ci (empEpsX M n ω s)⟫_ℝ =
        ⟪Ci (empEpsX M n ω t), empEpsX M n ω s⟫_ℝ := by
      rw [hCi_sym, ← ContinuousLinearMap.comp_apply Ci (C ∘L Ci),
        hatCovXInvTrunc_comp_hatCovX_comp_hatCovXInvTrunc]
    have h12 : ⟪(C ∘L Ci) (empEpsX M n ω t), PiPerp (r s)⟫_ℝ = 0 := by
      rw [hatCovX_comp_hatCovXInvTrunc, hPi_sym,
        ← ContinuousLinearMap.comp_apply PiPerp (hatProj M.X n T ω),
        one_sub_hatProj_comp_hatProj, zero_apply, inner_zero_left]
    have h21 : ⟪(C ∘L PiPerp) (r t), Ci (empEpsX M n ω s)⟫_ℝ = 0 := by
      rw [hCi_sym, ← ContinuousLinearMap.comp_apply Ci (C ∘L PiPerp),
        ← ContinuousLinearMap.comp_assoc, hatCovXInvTrunc_comp_hatCovX,
        hatProj_comp_one_sub_hatProj, zero_apply, inner_zero_left]
    have h22 : ⟪(C ∘L PiPerp) (r t), PiPerp (r s)⟫_ℝ =
        ⟪(PiPerp ∘L C) (PiPerp (r t)), r s⟫_ℝ := by
      rw [hPi_sym]; rfl
    rw [h11, h12, h21, h22]; ring
  have hbdd : BddAbove (Set.range fun u : unitInterval ↦ ‖empEpsX M n ω u‖) :=
    (isCompact_range (continuous_empEpsX M n ω).norm).bddAbove
  have hsup_nn : 0 ≤ ⨆ u : unitInterval, ‖empEpsX M n ω u‖ :=
    (norm_nonneg _).trans (le_ciSup hbdd 0)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun p ↦ ?_
  rw [Real.norm_eq_abs, hker_eq p.1 p.2]
  have hterm1 : |⟪Ci (empEpsX M n ω p.1), empEpsX M n ω p.2⟫_ℝ| ≤
      m n * (⨆ u : unitInterval, ‖empEpsX M n ω u‖) ^ 2 := by
    have h1 := abs_real_inner_le_norm (Ci (empEpsX M n ω p.1)) (empEpsX M n ω p.2)
    have h2 := mul_le_mul (mul_le_mul (norm_hatCovXInvTrunc_le M.X m n ω hm)
      (le_ciSup hbdd p.1) (norm_nonneg _) hm.le) (le_ciSup hbdd p.2)
      (norm_nonneg _) (mul_nonneg hm.le hsup_nn)
    exact (h1.trans (mul_le_mul_of_nonneg_right (Ci.le_opNorm _) (norm_nonneg _))).trans
      (h2.trans_eq (by ring))
  have hterm2 : |⟪(PiPerp ∘L C) (PiPerp (r p.1)), r p.2⟫_ℝ| ≤ ‖hs.ρOp‖ ^ 2 * (m n)⁻¹ := by
    have h1 := abs_real_inner_le_norm ((PiPerp ∘L C) (PiPerp (r p.1))) (r p.2)
    have hpi : ‖PiPerp (r p.1)‖ ≤ ‖hs.ρOp‖ :=
      (PiPerp.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_sub_hatProj_le_one M.X n T ω)) |>.trans
        (hr_norm p.1)
    have h2 := mul_le_mul (mul_le_mul (one_sub_hatProj_comp_hatCovX_norm_le M.X m n ω hm)
      hpi (norm_nonneg _) (inv_pos.mpr hm).le) (hr_norm p.2)
      (norm_nonneg _) (mul_nonneg (inv_pos.mpr hm).le (norm_nonneg _))
    exact (h1.trans (mul_le_mul_of_nonneg_right ((PiPerp ∘L C).le_opNorm _)
      (norm_nonneg _))).trans (h2.trans_eq (by ring))
  exact (abs_add_le _ _).trans (by linarith)

/-- **Assumption `a:consist2C` (a)** for `hatRho` under `ContinuousSetting` and
`m_n = o(n^{\alpha/2})`: `‖empiricalPredErrKernelC ...‖ →^P 0`. -/
theorem tendstoInMeasure_empiricalPredErrKernelC_hatRho (cs : ContinuousSetting P μ M)
    {m : ℕ → ℝ} (hm_inf : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n : ℕ ↦ m n / (n : ℝ) ^ (cs.α / 2)) atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ ‖empiricalPredErrKernelC M.ρ (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x) M.X n ω‖)
      atTop 0 := by
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  obtain ⟨C_sup, hC_sup⟩ :=
    integral_sup_norm_empEpsX_le cs.hs cs.hα_pos cs.hα_le cs.errHolder
  let C_sup' : ℝ := max C_sup 0
  let upper : ℕ → ℝ := fun n ↦
    (C_sup' / Real.sqrt (ε / 2)) * Real.sqrt (m n / (n : ℝ) ^ (cs.α / 2))
  have hupper_tend : Tendsto upper atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (m n / (n : ℝ) ^ (cs.α / 2))) atTop (𝓝 0) := by
      rw [← Real.sqrt_zero]
      exact Real.continuous_sqrt.continuousAt.tendsto.comp hm_rate
    simpa [upper] using tendsto_const_nhds.mul hsq
  have hbias_tend : Tendsto (fun n : ℕ ↦ ‖cs.hs.ρOp‖ ^ 2 * (m n)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hm_inf)
  have hreal_tend : Tendsto (fun n : ℕ ↦ P.real
      {ω | ε ≤ ‖empiricalPredErrKernelC M.ρ
        (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x) M.X n ω‖}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 1, hm_inf.eventually_gt_atTop 0,
      hbias_tend.eventually (gt_mem_nhds (half_pos hε))] with n hn hmpos hbias
    have hsub : {ω | ε ≤ ‖empiricalPredErrKernelC M.ρ
          (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x) M.X n ω‖} ⊆
        {ω | Real.sqrt (ε / (2 * m n)) ≤ ⨆ u : unitInterval, ‖empEpsX M n ω u‖} := by
      intro ω hω; by_contra hlt
      have hsup_nn : 0 ≤ ⨆ u : unitInterval, ‖empEpsX M n ω u‖ :=
        (norm_nonneg _).trans (norm_hatCovEpsX_le_sup_empEpsX M n ω)
      have hsq_lt : (⨆ u : unitInterval, ‖empEpsX M n ω u‖) ^ 2 < ε / (2 * m n) := by
        calc (⨆ u : unitInterval, ‖empEpsX M n ω u‖) ^ 2
            < Real.sqrt (ε / (2 * m n)) ^ 2 :=
              pow_lt_pow_left₀ (not_le.mp hlt) hsup_nn two_ne_zero
          _ = ε / (2 * m n) := Real.sq_sqrt (by positivity)
      have hm_lt : m n * (⨆ u : unitInterval, ‖empEpsX M n ω u‖) ^ 2 < ε / 2 := by
        have h1 := mul_lt_mul_of_pos_left hsq_lt hmpos
        have h2 : m n * (ε / (2 * m n)) = ε / 2 := by field_simp
        linarith
      linarith [empiricalPredErrKernelC_hatRho_norm_le cs.hs hmpos ω, Set.mem_ofPred_eq.mp hω]
    have hsup_nn : ∀ ω, 0 ≤ ⨆ u : unitInterval, ‖empEpsX M n ω u‖ := fun ω ↦
      (norm_nonneg _).trans (norm_hatCovEpsX_le_sup_empEpsX M n ω)
    have hmk := (le_div_iff₀' (Real.sqrt_pos.mpr (by positivity : 0 < ε / (2 * m n)))).mpr
      (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hsup_nn)
        (integrable_sup_norm_empEpsX cs.hs n) (Real.sqrt (ε / (2 * m n))))
    have hint_bd : ∫ ω, (⨆ u : unitInterval, ‖empEpsX M n ω u‖) ∂P ≤
        C_sup' * (n : ℝ) ^ (-(cs.α / 2)) :=
      (hC_sup n hn).trans (mul_le_mul_of_nonneg_right (le_max_left C_sup 0) (by positivity))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heq_rhs : (C_sup' * (n : ℝ) ^ (-(cs.α / 2))) / Real.sqrt (ε / (2 * m n)) =
        (C_sup' / Real.sqrt (ε / 2)) * Real.sqrt (m n / (n : ℝ) ^ cs.α) := by
      have hsqrt_n : (n : ℝ) ^ (-(cs.α / 2)) = Real.sqrt ((n : ℝ) ^ (-cs.α)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      have hsqrt_den : Real.sqrt (ε / (2 * m n)) = Real.sqrt (ε / 2) / Real.sqrt (m n) := by
        rw [show ε / (2 * m n) = (ε / 2) / m n by ring, Real.sqrt_div (by positivity)]
      rw [hsqrt_n, hsqrt_den, div_div_eq_mul_div, mul_assoc,
        ← Real.sqrt_mul (Real.rpow_nonneg hn_pos.le _), Real.rpow_neg hn_pos.le, inv_mul_eq_div]
      ring
    have hrpow_le : (n : ℝ) ^ (cs.α / 2) ≤ (n : ℝ) ^ cs.α :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith [cs.hα_pos])
    have hsqrt_mono : Real.sqrt (m n / (n : ℝ) ^ cs.α) ≤
        Real.sqrt (m n / (n : ℝ) ^ (cs.α / 2)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hmpos.le (by positivity) hrpow_le)
    refine (measureReal_mono hsub).trans (hmk.trans ?_)
    refine (div_le_div_of_nonneg_right hint_bd (Real.sqrt_nonneg _)).trans ?_
    rw [heq_rhs]
    exact mul_le_mul_of_nonneg_left hsqrt_mono (by positivity)
  refine (ENNReal.tendsto_ofReal hreal_tend).congr' (Eventually.of_forall fun n ↦ ?_) |> fun h ↦ by
    simpa only [ENNReal.ofReal_zero] using h
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]

private lemma integrable_norm_sq_of_memLp_four_gauss {α G : Type*} [MeasurableSpace α]
    {Q : Measure α} [IsFiniteMeasure Q] [NormedAddCommGroup G] {Z : α → G} (hZ : MemLp Z 4 Q) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 2) Q :=
  ((hZ.mono_exponent (p := 2) (by norm_num)).integrable_norm_rpow (by norm_num)
    (by norm_num)).congr (Eventually.of_forall fun _ ↦ by simp)

private lemma varDiffHatGammaC_le_avg_sq (r : ℕ → C(unitInterval, ℝ)) (n : ℕ)
    (t s : unitInterval) :
    varDiffHatGammaC r n t s ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (r k t - r k s) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [varDiffHatGammaC_def, hatGammaC_def]
  rw [varDiffHatGammaC_eq]
  let d : ℕ → ℝ := fun k ↦ r k t - r k s
  let dBar : ℝ := (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, d k
  have hdBar : hatMeanEpsC r n t - hatMeanEpsC r n s = dBar := by
    rw [hatMeanEpsC_apply, hatMeanEpsC_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  have hrew : ∑ k ∈ Finset.range n,
        ((r k t - hatMeanEpsC r n t) - (r k s - hatMeanEpsC r n s)) ^ 2 =
      ∑ k ∈ Finset.range n, (d k - dBar) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hdBar]; dsimp only [d]; ring
  have hsum_eq : ∑ k ∈ Finset.range n, (d k - dBar) ^ 2 =
      ∑ k ∈ Finset.range n, d k ^ 2 - (n : ℝ) * dBar ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_d : ∑ k ∈ Finset.range n, d k = (n : ℝ) * dBar := by
      dsimp only [dBar]; rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]
    rw [hsum_d]; ring
  rw [hrew, hsum_eq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

omit [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁] [MeasurableSpace Ω] in
private lemma bessel_hatCovXInvTrunc (X : ℤ → Ω → H₁) (m : ℕ → ℝ) (n : ℕ) (ω : Ω)
    (δ : ℕ → ℝ) :
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        ⟪hatCovXInvTrunc X m n ω ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, δ i • X (i : ℤ) ω),
          X (k : ℤ) ω⟫_ℝ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, δ k ^ 2 := by
  let Ci := hatCovXInvTrunc X m n ω
  let C := hatCovX X n ω
  let T := truncationParam X m n ω
  let v : H₁ := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, δ i • X (i : ℤ) ω
  let c : ℕ → ℝ := fun k ↦ ⟪Ci v, X (k : ℤ) ω⟫_ℝ
  have hcc : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, c k ^ 2 = ⟪Ci v, v⟫_ℝ := by
    have h1 : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, c k ^ 2 = ⟪C (Ci v), Ci v⟫_ℝ := by
      simp only [C, hatCovX_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c]; rw [real_inner_comm (Ci v) (X (k : ℤ) ω), sq]
    have h2 : C (Ci v) = hatProj X n T ω v := by
      change (C ∘L Ci) v = hatProj X n T ω v
      rw [hatCovX_comp_hatCovXInvTrunc]
    have h3 : hatProj X n T ω (Ci v) = Ci v := by
      change (hatProj X n T ω ∘L Ci) v = Ci v
      rw [← hatCovXInvTrunc_comp_hatCovX, ContinuousLinearMap.comp_assoc,
        hatCovXInvTrunc_comp_hatCovX_comp_hatCovXInvTrunc]
    have hsym : ⟪hatProj X n T ω v, Ci v⟫_ℝ = ⟪v, hatProj X n T ω (Ci v)⟫_ℝ :=
      isSymmetric_hatProj X n T ω v (Ci v)
    rw [h1, h2, hsym, h3, real_inner_comm v (Ci v)]
  have hdc : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, δ k * c k = ⟪Ci v, v⟫_ℝ := by
    simp only [v, inner_smul_right, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c]
  have hres : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (δ k - c k) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hexp : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (δ k - c k) ^ 2 =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, δ k ^ 2 -
        2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, δ k * c k) +
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, c k ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  linarith

/-- Pointwise Hölder increment bound on `varDiffHatGammaC` for `hatRho` residuals using centering
and the empirical Bessel projection inequality (`L1533–1560`). -/
theorem varDiffHatGammaC_hatRho_le (hs : HilbertSetting P μ M) {m : ℕ → ℝ} {α : ℝ}
    {M_k : ℤ → Ω → ℝ} {M_ρ : ℝ} (hMρ_nn : 0 ≤ M_ρ)
    (hMρ_hold : ∀ x : H₁, ∀ t s : unitInterval,
      |hs.ρOp x t - hs.ρOp x s| ≤ M_ρ * ‖x‖ * |(t : ℝ) - (s : ℝ)| ^ α)
    (n : ℕ) (ω : Ω)
    (hω : ∀ k ∈ Finset.range n, ∀ t s : unitInterval,
      |M.ε (k : ℤ) ω t - M.ε (k : ℤ) ω s| ≤ M_k (k : ℤ) ω * |(t : ℝ) - (s : ℝ)| ^ α)
    (t s : unitInterval) :
    varDiffHatGammaC
        (fun k ↦ hatEps (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x) M.X M.Y n k ω) n t s ≤
      (6 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M_k (k : ℤ) ω ^ 2) +
          3 * M_ρ ^ 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖M.X (k : ℤ) ω‖ ^ 2)) *
        |(t : ℝ) - (s : ℝ)| ^ (2 * α) := by
  let T := truncationParam M.X m n ω
  let PiPerp := 1 - hatProj M.X n T ω
  let Ci := hatCovXInvTrunc M.X m n ω
  let Ehat := hatCovEpsX M.ε M.X n ω
  let δ : ℕ → ℝ := fun k ↦ M.ε (k : ℤ) ω t - M.ε (k : ℤ) ω s
  let v : H₁ := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, δ i • M.X (i : ℤ) ω
  let A : ℕ → ℝ := fun k ↦ M.ε (k : ℤ) ω t - M.ε (k : ℤ) ω s
  let B : ℕ → ℝ := fun k ↦
    hs.ρOp (PiPerp (M.X (k : ℤ) ω)) t - hs.ρOp (PiPerp (M.X (k : ℤ) ω)) s
  let Cterm : ℕ → ℝ := fun k ↦ ⟪Ci v, M.X (k : ℤ) ω⟫_ℝ
  have hv_eq : empEpsX M n ω t - empEpsX M n ω s = v := by
    simp only [empEpsX_def, v, δ, sub_smul, Finset.sum_sub_distrib, smul_sub]
  have hres_diff : ∀ k : ℕ,
      hatEps (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x) M.X M.Y n k ω t -
        hatEps (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x) M.X M.Y n k ω s =
      A k + B k - Cterm k := fun k ↦ by
    have hCi_sym : ⟪v, Ci (M.X (k : ℤ) ω)⟫_ℝ = Cterm k :=
      (isSymmetric_hatCovXInvTrunc M.X m n ω v (M.X (k : ℤ) ω)).symm
    have hE_diff : Ehat (Ci (M.X (k : ℤ) ω)) t - Ehat (Ci (M.X (k : ℤ) ω)) s = Cterm k := by
      rw [hatCovEpsX_apply_eval, hatCovEpsX_apply_eval, ← inner_sub_left, hv_eq, hCi_sym]
    have heq_u : ∀ u : unitInterval,
        hatEps (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x) M.X M.Y n k ω u =
          M.ε (k : ℤ) ω u + hs.ρOp (PiPerp (M.X (k : ℤ) ω)) u -
            Ehat (Ci (M.X (k : ℤ) ω)) u := fun u ↦ by
      rw [hatEps_apply, RegressionModel.Y_apply, hs.hρ, ContinuousMap.sub_apply,
        ContinuousMap.add_apply]
      have hsub := congrArg (fun (L : H₁ →L[ℝ] C(unitInterval, ℝ)) ↦ L (M.X (k : ℤ) ω) u)
        (sub_hatRho_eq M hs.hρ m n ω)
      rw [sub_apply, ContinuousMap.sub_apply, sub_apply (hs.ρOp ∘L PiPerp),
        ContinuousMap.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply] at hsub
      change hs.ρOp (M.X (k : ℤ) ω) u - hatRho M.X M.Y m n ω (M.X (k : ℤ) ω) u =
        hs.ρOp (PiPerp (M.X (k : ℤ) ω)) u - Ehat (Ci (M.X (k : ℤ) ω)) u at hsub
      linarith
    rw [heq_u t, heq_u s, ← hE_diff]; dsimp only [A, B]; ring
  have htri : varDiffHatGammaC
      (fun k ↦ hatEps (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x) M.X M.Y n k ω) n t s ≤
      3 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, A k ^ 2) +
      3 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B k ^ 2) +
      3 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Cterm k ^ 2) := by
    have h1 := varDiffHatGammaC_le_avg_sq
      (fun k ↦ hatEps (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x) M.X M.Y n k ω) n t s
    have h2 : ∑ k ∈ Finset.range n, (hatEps (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x)
          M.X M.Y n k ω t -
        hatEps (fun n' ω' x ↦ hatRho M.X M.Y m n' ω' x) M.X M.Y n k ω s) ^ 2 ≤
        3 * ∑ k ∈ Finset.range n, A k ^ 2 + 3 * ∑ k ∈ Finset.range n, B k ^ 2 +
        3 * ∑ k ∈ Finset.range n, Cterm k ^ 2 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hres_diff k]
      nlinarith [sq_nonneg (A k - B k), sq_nonneg (A k + Cterm k), sq_nonneg (B k + Cterm k)]
    calc varDiffHatGammaC _ n t s
        ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, _ := h1
      _ ≤ (n : ℝ)⁻¹ * (3 * ∑ k ∈ Finset.range n, A k ^ 2 + 3 * ∑ k ∈ Finset.range n, B k ^ 2 +
            3 * ∑ k ∈ Finset.range n, Cterm k ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = _ := by ring
  have hpow : (|(t : ℝ) - (s : ℝ)| ^ α) ^ 2 = |(t : ℝ) - (s : ℝ)| ^ (2 * α) := by
    rw [← Real.rpow_natCast (|(t : ℝ) - (s : ℝ)| ^ α) 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  have hA_bd : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, A k ^ 2 ≤
      ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M_k (k : ℤ) ω ^ 2) * |(t : ℝ) - (s : ℝ)| ^ (2 * α) := by
    rw [show ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M_k (k : ℤ) ω ^ 2) *
          |(t : ℝ) - (s : ℝ)| ^ (2 * α) =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (M_k (k : ℤ) ω ^ 2 * |(t : ℝ) - (s : ℝ)| ^ (2 * α))
      by rw [← Finset.sum_mul]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [← sq_abs (A k)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hω k hk t s) 2
    rw [mul_pow, hpow] at h1
    exact h1
  have hB_bd : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B k ^ 2 ≤
      M_ρ ^ 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖M.X (k : ℤ) ω‖ ^ 2) *
        |(t : ℝ) - (s : ℝ)| ^ (2 * α) := by
    rw [show M_ρ ^ 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖M.X (k : ℤ) ω‖ ^ 2) *
          |(t : ℝ) - (s : ℝ)| ^ (2 * α) =
        (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          (M_ρ ^ 2 * ‖M.X (k : ℤ) ω‖ ^ 2 * |(t : ℝ) - (s : ℝ)| ^ (2 * α)) by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [← sq_abs (B k)]
    have hpi : ‖PiPerp (M.X (k : ℤ) ω)‖ ≤ ‖M.X (k : ℤ) ω‖ :=
      (PiPerp.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_sub_hatProj_le_one M.X n T ω))
    have h1 := (hMρ_hold (PiPerp (M.X (k : ℤ) ω)) t s).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpi hMρ_nn) (by positivity))
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow, mul_pow, hpow] at h2
    exact h2
  have hC_bd : (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, Cterm k ^ 2 ≤
      ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M_k (k : ℤ) ω ^ 2) *
        |(t : ℝ) - (s : ℝ)| ^ (2 * α) :=
    (bessel_hatCovXInvTrunc M.X m n ω δ).trans hA_bd
  linarith

/-- **Proposition `p:mainc2` (`L499–506`, `L1508–1567`):**
when `H₂ = C(unitInterval, ℝ)`, Assumption `a:hilbertsetting` and
Assumption `a:continuoussetting` (`ContinuousSetting`) hold (`0 < α ≤ 1`), and `m_n → ∞` satisfies
`m_n = o(n^{\alpha/2})`, the single-truncated FPCA estimator `hatRho` satisfies
Assumption `a:consist2C` (`ContinuousGaussConsistency`). -/
theorem continuousGaussConsistency_hatRho (cs : ContinuousSetting P μ M) {m : ℕ → ℝ}
    (hm_inf : Tendsto m atTop atTop)
    (hm_rate : Tendsto (fun n : ℕ ↦ m n / (n : ℝ) ^ (cs.α / 2)) atTop (𝓝 0)) :
    ContinuousGaussConsistency P M.ρ (fun n ω x ↦ hatRho M.X M.Y m n ω x) M.X M.Y := by
  refine (continuousGaussConsistency_iff ..).mpr
    ⟨tendstoInMeasure_empiricalPredErrKernelC_hatRho cs hm_inf hm_rate, ?_⟩
  obtain ⟨M_k, _, hM_meas, hM_lp, hM_id, _, hM_hold⟩ :=
    (continuousErrorHolder_iff M cs.α).mp cs.errHolder
  obtain ⟨M_ρ, hMρ_nn, hMρ_hold⟩ := (continuousOperatorHolder_iff cs.hs.ρOp cs.α).mp cs.opHolder
  let S : ℕ → Ω → ℝ := fun n ω ↦
    6 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M_k (k : ℤ) ω ^ 2) +
      3 * M_ρ ^ 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖M.X (k : ℤ) ω‖ ^ 2)
  let M_V : ℕ → Ω → ℝ := fun n ω ↦ 1 + Real.sqrt (S n ω)
  let C_env : ℝ := 1 + Real.sqrt
    (6 * (∫ ω, M_k 0 ω ^ 2 ∂P) + 3 * M_ρ ^ 2 * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P))
  refine ⟨cs.α, M_V, C_env, cs.hα_pos, cs.hα_le, fun n ω ↦ by positivity, ?_, ?_, ?_⟩
  · intro n
    have hS_meas : Measurable (S n) :=
      (((Finset.measurable_fun_sum (Finset.range n) fun k _ ↦
        (hM_meas (k : ℤ)).pow_const 2).const_mul _).const_mul _).add
        (((Finset.measurable_fun_sum (Finset.range n) fun k _ ↦
          (M.measurable_X (k : ℤ)).norm.pow_const 2).const_mul _).const_mul _)
    have hM2_int : ∀ k : ℕ, Integrable (fun ω ↦ M_k (k : ℤ) ω ^ 2) P := fun k ↦
      ((hM_lp (k : ℤ)).integrable_norm_pow two_ne_zero).congr
        (Eventually.of_forall fun _ ↦ by simp)
    have hS_int : Integrable (S n) P :=
      (((MeasureTheory.integrable_finsetSum (Finset.range n) fun k _ ↦ hM2_int k).const_mul
        _).const_mul _).add
        (((MeasureTheory.integrable_finsetSum (Finset.range n) fun k _ ↦
          integrable_norm_sq_of_memLp_four_gauss (cs.hs.memLp_X_four k)).const_mul _).const_mul _)
    have hsqrt_mem : MemLp (fun ω ↦ Real.sqrt (S n ω)) 2 P :=
      (memLp_two_iff_integrable_sq hS_meas.sqrt.aestronglyMeasurable).mpr
        (hS_int.congr (Eventually.of_forall fun ω ↦ (Real.sq_sqrt (by positivity)).symm))
    exact (integrable_const 1).add (hsqrt_mem.integrable one_le_two)
  · intro n
    have hS_meas : Measurable (S n) :=
      (((Finset.measurable_fun_sum (Finset.range n) fun k _ ↦
        (hM_meas (k : ℤ)).pow_const 2).const_mul _).const_mul _).add
        (((Finset.measurable_fun_sum (Finset.range n) fun k _ ↦
          (M.measurable_X (k : ℤ)).norm.pow_const 2).const_mul _).const_mul _)
    have hM2_int : ∀ k : ℕ, Integrable (fun ω ↦ M_k (k : ℤ) ω ^ 2) P := fun k ↦
      ((hM_lp (k : ℤ)).integrable_norm_pow two_ne_zero).congr
        (Eventually.of_forall fun _ ↦ by simp)
    have hX2_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖M.X (k : ℤ) ω‖ ^ 2) P := fun k ↦
      integrable_norm_sq_of_memLp_four_gauss (cs.hs.memLp_X_four k)
    have hS_int : Integrable (S n) P :=
      (((MeasureTheory.integrable_finsetSum (Finset.range n) fun k _ ↦ hM2_int k).const_mul
        _).const_mul _).add
        (((MeasureTheory.integrable_finsetSum (Finset.range n) fun k _ ↦ hX2_int k).const_mul
          _).const_mul _)
    have hsqrt_mem : MemLp (fun ω ↦ Real.sqrt (S n ω)) 2 P :=
      (memLp_two_iff_integrable_sq hS_meas.sqrt.aestronglyMeasurable).mpr
        (hS_int.congr (Eventually.of_forall fun ω ↦ (Real.sq_sqrt (by positivity)).symm))
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hsqrt_mem
      (memLp_const (1 : ℝ))
    simp only [mul_one, one_pow, integral_const, smul_eq_mul, probReal_univ] at hcs
    have hsqrt_int_le : ∫ ω, Real.sqrt (S n ω) ∂P ≤ Real.sqrt (∫ ω, S n ω ∂P) := by
      refine (Real.le_sqrt_of_sq_le hcs).trans_eq ?_
      congr 1; exact integral_congr_ae (Eventually.of_forall fun ω ↦ Real.sq_sqrt (by positivity))
    have hS_mean : ∫ ω, S n ω ∂P ≤
        6 * (∫ ω, M_k 0 ω ^ 2 ∂P) + 3 * M_ρ ^ 2 * (∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp only [S, CharP.cast_eq_zero, inv_zero, Finset.range_zero, Finset.sum_empty, mul_zero,
          add_zero, integral_zero]
        exact add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
          (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
      have hM_eq : ∀ k : ℕ, ∫ ω, M_k (k : ℤ) ω ^ 2 ∂P = ∫ ω, M_k 0 ω ^ 2 ∂P := fun k ↦ by
        simpa only [Function.comp_apply, id_eq] using
          ((hM_id (k : ℤ)).comp (measurable_id.pow_const 2)).integral_eq
      have hX_eq : ∀ k : ℕ, ∫ ω, ‖M.X (k : ℤ) ω‖ ^ 2 ∂P = ∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P := fun k ↦ by
        simpa only [Function.comp_apply] using
          ((M.stationary_X (k : ℤ)).comp (measurable_norm.pow_const 2)).integral_eq
      have hint_M : ∫ ω, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M_k (k : ℤ) ω ^ 2 ∂P =
          ∫ ω, M_k 0 ω ^ 2 ∂P := by
        rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun k _ ↦ hM2_int k]
        simp_rw [hM_eq]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]
      have hint_X : ∫ ω, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖M.X (k : ℤ) ω‖ ^ 2 ∂P =
          ∫ ω, ‖M.Xstar ω‖ ^ 2 ∂P := by
        rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun k _ ↦ hX2_int k]
        simp_rw [hX_eq]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]
      rw [show S n = fun ω ↦ 6 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, M_k (k : ℤ) ω ^ 2) +
            3 * M_ρ ^ 2 * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖M.X (k : ℤ) ω‖ ^ 2) from rfl,
        integral_add (((MeasureTheory.integrable_finsetSum _ fun k _ ↦ hM2_int k).const_mul
          _).const_mul _) (((MeasureTheory.integrable_finsetSum _ fun k _ ↦ hX2_int k).const_mul
          _).const_mul _),
        integral_const_mul (6 : ℝ), integral_const_mul (3 * M_ρ ^ 2), hint_M, hint_X]
    calc ∫ ω, M_V n ω ∂P
        = 1 + ∫ ω, Real.sqrt (S n ω) ∂P := by
          rw [show M_V n = fun ω ↦ 1 + Real.sqrt (S n ω) from rfl,
            integral_add (integrable_const _) (hsqrt_mem.integrable one_le_two),
            integral_const, smul_eq_mul, probReal_univ, one_mul]
      _ ≤ 1 + Real.sqrt (∫ ω, S n ω ∂P) := by linarith
      _ ≤ C_env := by dsimp only [C_env]; linarith [Real.sqrt_le_sqrt hS_mean]
  · intro n
    have hae_hold : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range n, ∀ t s : unitInterval,
        |M.ε (k : ℤ) ω t - M.ε (k : ℤ) ω s| ≤ M_k (k : ℤ) ω * |(t : ℝ) - (s : ℝ)| ^ cs.α := by
      simp_rw [← Finset.mem_coe]
      exact (ae_ball_iff (Finset.countable_toSet (Finset.range n))).mpr fun k _ ↦ hM_hold (k : ℤ)
    filter_upwards [hae_hold] with ω hω t s
    have hbd := varDiffHatGammaC_hatRho_le cs.hs (m := m) hMρ_nn hMρ_hold n ω hω t s
    have hS_le : S n ω ≤ M_V n ω ^ 2 := by
      have hsq : Real.sqrt (S n ω) ^ 2 = S n ω := Real.sq_sqrt (by positivity)
      dsimp only [M_V]
      nlinarith [Real.sqrt_nonneg (S n ω)]
    exact hbd.trans (mul_le_mul_of_nonneg_right hS_le (by positivity))

end MainPropositionC2

end

end Papers.arxiv_2105_01412
