module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Probability.LevyProcess.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.BorelCantelli
public import Papers.arxiv_2101_03250.LambertAppendix
public import Papers.arxiv_2101_03250.LampertiSDE
public import Papers.arxiv_2101_03250.PathwiseConstruction
public import Papers.arxiv_2101_03250.PoissonTail
public import Papers.arxiv_2101_03250.WongZakaiApprox

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Strong Convergence Rates for Regime-Switching Wong--Zakai Approximations

Pathwise Grönwall stability of the Lamperti flow (`Lemma 4.4`, `\label{th:inbetween1}`),
geometric jump-epoch error propagation (`Theorem 4.5`, `\label{th:WakoLamp1}`), super-exponential
jump-tail truncation via Lambert $W$ (`Theorem 4.6`, `\label{th:Wakolnlog1}`), inverse Lamperti
Lipschitz transfer (`Proposition 5.1`, `\label{prop:aux7}` and `Remark 5.2`), the main strong
convergence rate and almost-sure convergence theorem (`Theorem 1.1`, `\label{th:mainmainresult}`),
and the Section 6 Markov-modulated Brownian motion / telegraph process specialization
(`Section 6`, `\label{sec:applications}`) of `arXiv:2101.03250v1`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Asymptotics NNReal ENNReal Topology

namespace Papers.arxiv_2101_03250

/-! ### 1. Section 4.2, Lemma 4.4 (`\label{th:inbetween1}`): Inter-Jump Grönwall Stability -/

section Lemma44

/-- Inter-jump Grönwall constant `K₁(M̄, T) = max (2 * M̄ * T) 1 * exp (M̄ * T)`
(`\label{th:inbetween1}`, line 764). At `T = 1`, this equals `max (2 * M̄) 1 * exp M̄`. -/
noncomputable def lampertiInbetweenConst (M_bar T : ℝ) : ℝ :=
  max (2 * M_bar * T) 1 * Real.exp (M_bar * T)

@[simp]
theorem lampertiInbetweenConst_one (M_bar : ℝ) :
    lampertiInbetweenConst M_bar 1 = max (2 * M_bar) 1 * Real.exp M_bar := by
  simp [lampertiInbetweenConst]

theorem one_le_lampertiInbetweenConst {M_bar T : ℝ} (hM : 0 ≤ M_bar) (hT : 0 ≤ T) :
    1 ≤ lampertiInbetweenConst M_bar T :=
  one_le_mul_of_one_le_of_one_le (le_max_right _ 1) (Real.one_le_exp (mul_nonneg hM hT))

theorem lampertiInbetweenConst_pos {M_bar T : ℝ} (hM : 0 ≤ M_bar) (hT : 0 ≤ T) :
    0 < lampertiInbetweenConst M_bar T :=
  zero_lt_one.trans_le (one_le_lampertiInbetweenConst hM hT)

private lemma lampertiFlowY_hdRight {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {W : ℝ≥0 → ℝ} (hW : Continuous W) (i : E) (b : ℝ) (r T : ℝ≥0)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) (T : ℝ)) :
    HasDerivWithinAt (fun τ : ℝ ↦ lampertiFlowY μ σ x₀ W i b r τ.toNNReal)
      (lampertiDrift μ σ x₀ i ((r : ℝ) + u)
        (lampertiFlowY μ σ x₀ W i b r u.toNNReal + W (r + u.toNNReal) - W r))
      (Ici u) u := by
  let arg : ℝ → ℝ × ℝ := fun s ↦ ((r : ℝ) + s,
    lampertiFlowY μ σ x₀ W i b r s.toNNReal + W (r + s.toNNReal) - W r)
  have harg_cont : Continuous arg :=
    (continuous_const.add continuous_id).prodMk
      ((((continuous_lampertiFlowY μ σ x₀ W i b r).comp continuous_real_toNNReal).add
        (hW.comp (continuous_const.add continuous_real_toNNReal))).sub continuous_const)
  let H : ℝ → ℝ := fun s ↦ lampertiDrift μ σ x₀ i (arg s).1 (arg s).2
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) (T : ℝ)) :=
    (isLocallyLipschitzHalfPlane_lampertiDrift h₁ h₂ x₀ i).continuousOn.comp
      harg_cont.continuousOn fun s hs ↦ ⟨add_nonneg r.2 hs.1, trivial⟩
  have huIcc : u ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hu.1, hu.2.le⟩
  have : Fact (u ∈ Icc (0 : ℝ) (T : ℝ)) := ⟨huIcc⟩
  have hint_hd : HasDerivWithinAt (fun τ : ℝ ↦ b + ∫ s in (0 : ℝ)..τ, H s) (H u) (Ici u) u :=
    ((intervalIntegral.integral_hasDerivWithinAt_right (s := Icc (0 : ℝ) (T : ℝ))
      (hH_cont.mono (uIcc_subset_Icc ⟨le_rfl, hu.1.trans hu.2.le⟩ huIcc)).intervalIntegrable
      (hH_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u)
      (hH_cont u huIcc)).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
        ⟨Iio (T : ℝ), isOpen_Iio, hu.2, fun x hx ↦ ⟨hu.1.trans hx.2, hx.1.le⟩⟩)).const_add b
  refine hint_hd.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun τ hτ ↦ ?_) ?_
  · simpa [H, arg, Real.coe_toNNReal τ (hu.1.trans hτ)] using
      lampertiFlowY_eq_add_integral h₁ h₂ x₀ hW i b r τ.toNNReal
  · simpa [H, arg, Real.coe_toNNReal u hu.1] using
      lampertiFlowY_eq_add_integral h₁ h₂ x₀ hW i b r u.toNNReal

/-- **Section 4.2, Lemma 4.4 (`\label{th:inbetween1}`, `\label{eq:Gronwallzeta1}`)**:
for any horizon `T ≥ 0` and uniform second-entry Lipschitz bound `M_bar ≥ 0` on `lampertiDrift`,
`|Y_{i,a,r}(F^λ)(t) - Y_{i,b,r}(B)(t)| ≤ lampertiInbetweenConst M_bar T * (‖F^λ - B‖_∞ + |a - b|)`
for all `r + t ≤ T`. -/
theorem lampertiFlowY_diff_le {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) {M_bar : ℝ}
    (hLip : ∀ i : E, IsSecondEntryLipschitzWith (lampertiDrift μ σ x₀ i) M_bar)
    {F_lam B : ℝ≥0 → ℝ} (hF : Continuous F_lam) (hB : Continuous B)
    (i : E) (a b : ℝ) {T r t : ℝ≥0} (hrt : r + t ≤ T) :
    |lampertiFlowY μ σ x₀ F_lam i a r t - lampertiFlowY μ σ x₀ B i b r t| ≤
      lampertiInbetweenConst M_bar T * (supNormOn T (fun s ↦ F_lam s - B s) + |a - b|) := by
  have hM_pos : 0 < M_bar := (hLip i).pos
  let D : ℝ := supNormOn T (fun s ↦ F_lam s - B s)
  have hD_nn : 0 ≤ D := supNormOn_nonneg T _
  let φ : ℝ → ℝ := fun u ↦
    lampertiFlowY μ σ x₀ F_lam i a r u.toNNReal - lampertiFlowY μ σ x₀ B i b r u.toNNReal
  have hφ_cont : Continuous φ :=
    ((continuous_lampertiFlowY μ σ x₀ F_lam i a r).comp continuous_real_toNNReal).sub
      ((continuous_lampertiFlowY μ σ x₀ B i b r).comp continuous_real_toNNReal)
  have hφ0 : ‖φ 0‖ ≤ |a - b| := by
    simp [φ, Real.norm_eq_abs, lampertiFlowY_zero h₁ h₂ x₀ hF, lampertiFlowY_zero h₁ h₂ x₀ hB]
  have hgb := norm_le_gronwallBound_of_norm_deriv_right_le (δ := |a - b|) (K := M_bar)
    (ε := 2 * M_bar * D) (a := (0 : ℝ)) (b := (t : ℝ)) hφ_cont.continuousOn
    (fun u hu ↦ (lampertiFlowY_hdRight h₁ h₂ x₀ hF i a r t hu).sub
      (lampertiFlowY_hdRight h₁ h₂ x₀ hB i b r t hu))
    hφ0 (fun u hu ↦ ?_) (t : ℝ) ⟨t.2, le_rfl⟩
  · rw [Real.norm_eq_abs, sub_zero, gronwallBound_of_K_ne_0 hM_pos.ne'] at hgb
    dsimp only [φ] at hgb; rw [Real.toNNReal_coe] at hgb
    have hdiv : 2 * M_bar * D / M_bar = 2 * D := by field_simp [hM_pos.ne']
    rw [hdiv] at hgb
    have htT : M_bar * (t : ℝ) ≤ M_bar * (T : ℝ) :=
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (le_add_self.trans hrt)) hM_pos.le
    have hexp_le :
        Real.exp (M_bar * (t : ℝ)) - 1 ≤ M_bar * (T : ℝ) * Real.exp (M_bar * (T : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(M_bar * (t : ℝ))))
        (Real.exp_nonneg (M_bar * (t : ℝ)))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      nlinarith [Real.exp_pos (M_bar * (t : ℝ)), Real.exp_le_exp.mpr htT,
        mul_nonneg hM_pos.le T.coe_nonneg]
    have hcoeff1 : Real.exp (M_bar * (t : ℝ)) ≤
        max (2 * M_bar * (T : ℝ)) 1 * Real.exp (M_bar * (T : ℝ)) :=
      (Real.exp_le_exp.mpr htT).trans (le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_right _ 1))
    have hcoeff2 : 2 * (Real.exp (M_bar * (t : ℝ)) - 1) ≤
        max (2 * M_bar * (T : ℝ)) 1 * Real.exp (M_bar * (T : ℝ)) :=
      (mul_le_mul_of_nonneg_left hexp_le two_pos.le).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
          (le_max_left (2 * M_bar * (T : ℝ)) 1) (Real.exp_nonneg _))
    calc |lampertiFlowY μ σ x₀ F_lam i a r t - lampertiFlowY μ σ x₀ B i b r t|
        ≤ Real.exp (M_bar * (t : ℝ)) * |a - b| + 2 * (Real.exp (M_bar * (t : ℝ)) - 1) * D := by
          linarith [show |a - b| * Real.exp (M_bar * (t : ℝ)) +
            2 * D * (Real.exp (M_bar * (t : ℝ)) - 1) =
            Real.exp (M_bar * (t : ℝ)) * |a - b| + 2 * (Real.exp (M_bar * (t : ℝ)) - 1) * D by ring]
      _ ≤ max (2 * M_bar * (T : ℝ)) 1 * Real.exp (M_bar * (T : ℝ)) * |a - b| +
          max (2 * M_bar * (T : ℝ)) 1 * Real.exp (M_bar * (T : ℝ)) * D :=
          add_le_add (mul_le_mul_of_nonneg_right hcoeff1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hcoeff2 hD_nn)
      _ = lampertiInbetweenConst M_bar T * (D + |a - b|) := by
          dsimp only [lampertiInbetweenConst]; ring
  · let u' : ℝ≥0 := u.toNNReal
    have hu'_le : u' ≤ t := Real.toNNReal_le_iff_le_coe.mpr hu.2.le
    have hd1 : |F_lam (r + u') - B (r + u')| ≤ D :=
      abs_le_supNormOn_of_continuousOn (hF.sub hB).continuousOn
        ((add_le_add_right hu'_le r).trans hrt)
    have hd2 : |F_lam r - B r| ≤ D :=
      abs_le_supNormOn_of_continuousOn (hF.sub hB).continuousOn (le_self_add.trans hrt)
    have hdiff_FB : |(F_lam (r + u') - F_lam r) - (B (r + u') - B r)| ≤ 2 * D := by
      have hrew : (F_lam (r + u') - F_lam r) - (B (r + u') - B r) =
          (F_lam (r + u') - B (r + u')) - (F_lam r - B r) := by ring
      rw [hrew]; exact (abs_sub _ _).trans (by linarith)
    have hlip_step := (hLip i).2 ((r : ℝ) + u) (add_nonneg r.2 hu.1)
      (lampertiFlowY μ σ x₀ F_lam i a r u' + F_lam (r + u') - F_lam r)
      (lampertiFlowY μ σ x₀ B i b r u' + B (r + u') - B r)
    have harg_rew : (lampertiFlowY μ σ x₀ F_lam i a r u' + F_lam (r + u') - F_lam r) -
        (lampertiFlowY μ σ x₀ B i b r u' + B (r + u') - B r) =
        φ u + ((F_lam (r + u') - F_lam r) - (B (r + u') - B r)) := by dsimp only [φ, u']; ring
    dsimp only [φ, u'] at hlip_step harg_rew
    rw [harg_rew] at hlip_step; rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have habs : |φ u + (F_lam (r + u.toNNReal) - F_lam r - (B (r + u.toNNReal) - B r))| ≤
        |φ u| + 2 * D := (abs_add_le _ _).trans (add_le_add_right hdiff_FB _)
    exact hlip_step.trans ((mul_le_mul_of_nonneg_left habs hM_pos.le).trans_eq (by ring))

/-- **Section 4.2, Lemma 4.4 (`\label{th:inbetween1}`)** specialized to `T = 1`. -/
theorem lampertiFlowY_diff_le_one {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) {M_bar : ℝ}
    (hLip : ∀ i : E, IsSecondEntryLipschitzWith (lampertiDrift μ σ x₀ i) M_bar)
    {F_lam B : ℝ≥0 → ℝ} (hF : Continuous F_lam) (hB : Continuous B)
    (i : E) (a b : ℝ) {r t : ℝ≥0} (hrt : r + t ≤ 1) :
    |lampertiFlowY μ σ x₀ F_lam i a r t - lampertiFlowY μ σ x₀ B i b r t| ≤
      max (2 * M_bar) 1 * Real.exp M_bar * (supNormOn 1 (fun s ↦ F_lam s - B s) + |a - b|) := by
  simpa only [lampertiInbetweenConst_one, NNReal.coe_one] using
    lampertiFlowY_diff_le h₁ h₂ x₀ hLip hF hB i a b hrt

end Lemma44

/-! ### 2. Section 4.2, Theorem 4.5 (`\label{th:WakoLamp1}`): Geometric Jump-Epoch Error Bound -/
section Theorem45

/-- Geometric jump-amplification ratio `K₃ = ρ = K₁ * V / v` (`\label{th:WakoLamp1}`, line 806). -/
noncomputable def lampertiGeomRatio (K₁ v V : ℝ) : ℝ := K₁ * V / v

/-- Geometric jump-amplification prefactor `K₂ = K₃ * (2 + K₁) / (K₃ - 1)`
(`\label{th:WakoLamp1}`, line 806). -/
noncomputable def lampertiGeomPrefactor (K₁ v V : ℝ) : ℝ :=
  lampertiGeomRatio K₁ v V * (2 + K₁) / (lampertiGeomRatio K₁ v V - 1)

theorem one_lt_lampertiGeomRatio {K₁ v V : ℝ} (hK₁ : 1 ≤ K₁) (hv : 0 < v) (hvV : v < V) :
    1 < lampertiGeomRatio K₁ v V := by rw [lampertiGeomRatio, one_lt_div hv]; nlinarith

theorem lampertiGeomRatio_pos {K₁ v V : ℝ} (hK₁ : 1 ≤ K₁) (hv : 0 < v) (hvV : v < V) :
    0 < lampertiGeomRatio K₁ v V := zero_lt_one.trans (one_lt_lampertiGeomRatio hK₁ hv hvV)

theorem lampertiGeomPrefactor_pos {K₁ v V : ℝ} (hK₁ : 1 ≤ K₁) (hv : 0 < v) (hvV : v < V) :
    0 < lampertiGeomPrefactor K₁ v V := by
  have hK₃ := one_lt_lampertiGeomRatio hK₁ hv hvV
  have h1 := zero_lt_one.trans hK₃; have h2 : 0 < 2 + K₁ := by linarith
  have h3 := sub_pos.mpr hK₃; unfold lampertiGeomPrefactor; positivity

private lemma geom_sum_le_lampertiGeomPrefactor {K₁ v V : ℝ} (hK₁ : 1 ≤ K₁) (hv : 0 < v)
    (hvV : v < V) {n u : ℕ} (hnu : n ≤ u) :
    (∑ k ∈ Finset.range (n + 1), lampertiGeomRatio K₁ v V ^ k) * (2 + K₁) ≤
      lampertiGeomPrefactor K₁ v V * lampertiGeomRatio K₁ v V ^ u := by
  let K₃ := lampertiGeomRatio K₁ v V
  have hK₃_gt := one_lt_lampertiGeomRatio hK₁ hv hvV
  rw [geom_sum_eq hK₃_gt.ne']
  have hpow_le := pow_le_pow_right₀ hK₃_gt.le (Nat.add_le_add_right hnu 1)
  have hnum_le : K₃ ^ (n + 1) - 1 ≤ K₃ * K₃ ^ u := by rw [pow_succ' K₃ u] at hpow_le; linarith
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_le (sub_pos.mpr hK₃_gt).le)
    (by linarith)).trans_eq (by dsimp only [lampertiGeomPrefactor]; ring)

/-- **Section 4.2, Theorem 4.5 (`\label{th:WakoLamp1}`, `\label{eq:WakolbingerLamp1}`)**:
on `[0, T]`, when `jumpCount J T = u`,
`‖S^λ - S‖_∞ ≤ K₂ * K₃^u * ‖F^λ - B‖_∞` where `K₁ = lampertiInbetweenConst M_bar T`,
`K₃ = lampertiGeomRatio K₁ v V`, and `K₂ = lampertiGeomPrefactor K₁ v V`. -/
theorem lampertiJumpSol_diff_le_of_jumpCount_eq {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) {v V : ℝ} (hσ : HasSigmaBounds σ v V)
    (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) {M_bar : ℝ} (hM : 0 ≤ M_bar)
    (hLip : ∀ i : E, IsSecondEntryLipschitzWith (lampertiDrift μ σ x₀ i) M_bar)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {F_lam B : ℝ≥0 → ℝ}
    (hF : Continuous F_lam) (hB : Continuous B) (T : ℝ≥0) {u : ℕ} (hu : jumpCount J T = u) :
    supNormOn T (fun t ↦ lampertiJumpSol μ σ x₀ J F_lam T t - lampertiJumpSol μ σ x₀ J B T t) ≤
      lampertiGeomPrefactor (lampertiInbetweenConst M_bar T) v V *
        lampertiGeomRatio (lampertiInbetweenConst M_bar T) v V ^ u *
        supNormOn T (fun t ↦ F_lam t - B t) := by
  let K₁ := lampertiInbetweenConst M_bar T
  let K₃ := lampertiGeomRatio K₁ v V
  let K₂ := lampertiGeomPrefactor K₁ v V
  let D := supNormOn T (fun t ↦ F_lam t - B t)
  have hK₁_ge : 1 ≤ K₁ := one_le_lampertiInbetweenConst hM T.2
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le hK₁_ge
  have hD_nn : 0 ≤ D := supNormOn_nonneg T _
  have hK₃_eq : K₁ * (V / v) = K₃ := by dsimp only [K₃, lampertiGeomRatio]; ring
  have hsum_step (m : ℕ) :
      K₃ * (∑ j ∈ Finset.range m, K₃ ^ j) + 1 = ∑ j ∈ Finset.range (m + 1), K₃ ^ j := by
    rw [Finset.sum_range_succ', Finset.mul_sum]; simp_rw [← pow_succ']
    simp only [pow_zero, add_comm]
  let S_lam := lampertiJumpSol μ σ x₀ J F_lam T
  let S := lampertiJumpSol μ σ x₀ J B T
  have hflow_step : ∀ (i : E) (a b : ℝ) {r s : ℝ≥0}, r ≤ s → s ≤ T →
      |(lampertiFlowY μ σ x₀ F_lam i a r (s - r) + F_lam s - F_lam r) -
        (lampertiFlowY μ σ x₀ B i b r (s - r) + B s - B r)| ≤ K₁ * |a - b| + (2 + K₁) * D := by
    intro i a b r s hrs hsT
    have hy := lampertiFlowY_diff_le h₁ h₂ x₀ hLip hF hB i a b
      ((add_tsub_cancel_of_le hrs).trans_le hsT)
    have hd1 : |F_lam s - B s| ≤ D := abs_le_supNormOn_of_continuousOn (hF.sub hB).continuousOn hsT
    have hd2 : |F_lam r - B r| ≤ D :=
      abs_le_supNormOn_of_continuousOn (hF.sub hB).continuousOn (hrs.trans hsT)
    have hrew : (lampertiFlowY μ σ x₀ F_lam i a r (s - r) + F_lam s - F_lam r) -
        (lampertiFlowY μ σ x₀ B i b r (s - r) + B s - B r) =
        (lampertiFlowY μ σ x₀ F_lam i a r (s - r) - lampertiFlowY μ σ x₀ B i b r (s - r)) +
        ((F_lam s - B s) - (F_lam r - B r)) := by ring
    rw [hrew]
    exact ((abs_add_le _ _).trans (add_le_add hy
      ((abs_sub _ _).trans (add_le_add hd1 hd2)))).trans_eq (by dsimp only [K₁, D]; ring)
  have hepoch : ∀ (n : ℕ) (hn : n < jumpCount J T + 1),
      |S_lam (jumpEpoch J T ⟨n, hn⟩) - S (jumpEpoch J T ⟨n, hn⟩)| ≤
        (V / v) * (∑ k ∈ Finset.range n, K₃ ^ k) * (2 + K₁) * D := by
    intro n; induction n with
    | zero =>
      intro hn; have h0 : (⟨0, hn⟩ : Fin (jumpCount J T + 1)) = 0 := rfl
      rw [h0, jumpEpoch_zero]; dsimp only [S_lam, S]
      rw [lampertiJumpSol_zero h₁ h₂ x₀ hJ hF T, lampertiJumpSol_zero h₁ h₂ x₀ hJ hB T]; simp
    | succ m ih =>
      intro hn; have hm : m < jumpCount J T := Nat.lt_of_succ_lt_succ hn
      let k : Fin (jumpCount J T) := ⟨m, hm⟩
      have hk_cast : (⟨m, Nat.lt_succ_of_lt hm⟩ : Fin (jumpCount J T + 1)) = k.castSucc := rfl
      have hk_succ : (⟨m + 1, hn⟩ : Fin (jumpCount J T + 1)) = k.succ := rfl
      let t_prev := jumpEpoch J T k.castSucc; let t_curr := jumpEpoch J T k.succ
      have hS_step : ∀ {W : ℝ≥0 → ℝ} (hW : Continuous W),
          lampertiJumpSol μ σ x₀ J W T t_curr = lampertiH σ x₀ (J t_curr) t_curr
            (lampertiHInv σ x₀ (J t_prev) t_curr
              (lampertiFlowY μ σ x₀ W (J t_prev) (lampertiJumpSol μ σ x₀ J W T t_prev)
                t_prev (t_curr - t_prev) + W t_curr - W t_prev)) := by
        intro W hW
        have hj := lampertiJumpSol_jump h₁ h₂ x₀ hJ hW T k
        have hll := leftLim_lampertiJumpSol_jumpEpoch_succ h₁ h₂ x₀ hJ hW T k
        have hJll := hJ.jumpLeftLimit_jumpEpoch_succ k
        dsimp only [t_curr, t_prev] at *; rw [hJll, hll] at hj; exact sub_left_inj.mp hj
      rw [hk_succ]; change |S_lam t_curr - S t_curr| ≤ _
      dsimp only [S_lam, S]; rw [hS_step hF, hS_step hB]
      have hc_curr : Continuous (fun y ↦ σ (J t_curr) (t_curr : ℝ) y) :=
        (h₁.sigma_c11 (J t_curr)).isC00HalfPlane.comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨t_curr.coe_nonneg, trivial⟩
      have hc_prev : Continuous (fun y ↦ σ (J t_prev) (t_curr : ℝ) y) :=
        (h₁.sigma_c11 (J t_prev)).isC00HalfPlane.comp_continuous
          (continuous_const.prodMk continuous_id) fun _ ↦ ⟨t_curr.coe_nonneg, trivial⟩
      have hZ := hflow_step (J t_prev) (S_lam t_prev) (S t_prev)
        ((strictMono_jumpEpoch hJ).monotone (Fin.castSucc_le_succ k)) (jumpEpoch_le hJ k.succ)
      have hih := ih (Nat.lt_succ_of_lt hm); rw [hk_cast] at hih
      calc |lampertiH σ x₀ (J t_curr) t_curr _ - lampertiH σ x₀ (J t_curr) t_curr _|
          ≤ |lampertiHInv σ x₀ (J t_prev) t_curr _ - lampertiHInv σ x₀ (J t_prev) t_curr _| / v :=
            (abs_lampertiH_sub_bounds hσ t_curr.coe_nonneg hc_curr x₀ _ _).2
        _ ≤ (V * (K₁ * |S_lam t_prev - S t_prev| + (2 + K₁) * D)) / v :=
            div_le_div_of_nonneg_right
              ((abs_lampertiHInv_sub_le hσ t_curr.coe_nonneg hc_prev x₀ _ _).trans
                (mul_le_mul_of_nonneg_left hZ hσ.V_pos.le)) hσ.v_pos.le
        _ ≤ (V / v) * (K₁ * ((V / v) * (∑ j ∈ Finset.range m, K₃ ^ j) * (2 + K₁) * D) +
              (2 + K₁) * D) := by
            rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left
              (add_le_add_left (mul_le_mul_of_nonneg_left hih hK₁_pos.le) _)
              (div_nonneg hσ.V_pos.le hσ.v_pos.le)
        _ = (V / v) * (∑ j ∈ Finset.range (m + 1), K₃ ^ j) * (2 + K₁) * D := by
            rw [← hsum_step, ← hK₃_eq]; ring
  refine supNormOn_le fun t ht ↦ ?_
  have hpoint : ∀ (n : ℕ) (hn : n < jumpCount J T + 1), jumpEpoch J T ⟨n, hn⟩ ≤ t →
      |S_lam t - S t| ≤ K₁ * |S_lam (jumpEpoch J T ⟨n, hn⟩) - S (jumpEpoch J T ⟨n, hn⟩)| +
        (2 + K₁) * D → |S_lam t - S t| ≤ K₂ * K₃ ^ u * D := by
    intro n hn _ hbound
    have hsum_le := geom_sum_le_lampertiGeomPrefactor hK₁_ge hσ.v_pos hσ.v_lt_V
      (hu ▸ Nat.le_of_lt_succ hn)
    calc |S_lam t - S t|
        ≤ K₁ * ((V / v) * (∑ j ∈ Finset.range n, K₃ ^ j) * (2 + K₁) * D) + (2 + K₁) * D :=
          hbound.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hepoch n hn) hK₁_pos.le) _)
      _ = (∑ j ∈ Finset.range (n + 1), K₃ ^ j) * (2 + K₁) * D := by
          rw [← hsum_step, ← hK₃_eq]; ring
      _ ≤ K₂ * K₃ ^ u * D := mul_le_mul_of_nonneg_right hsum_le hD_nn
  rcases mem_Ico_or_Icc_jumpEpoch J ht with ⟨k, hk⟩ | hlast
  · refine hpoint k.1 k.castSucc.2 hk.1 ?_
    have hcast : (⟨k.1, k.castSucc.2⟩ : Fin (jumpCount J T + 1)) = k.castSucc := rfl
    rw [hcast]; dsimp only [S_lam, S]
    rw [lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hF T k hk,
      lampertiJumpSol_eq_on_Ico h₁ h₂ x₀ hJ hB T k hk]; exact hflow_step _ _ _ hk.1 ht
  · refine hpoint (jumpCount J T) (Fin.last (jumpCount J T)).2 hlast.1 ?_
    have hlast_idx : (⟨jumpCount J T, (Fin.last (jumpCount J T)).2⟩ :
        Fin (jumpCount J T + 1)) = Fin.last (jumpCount J T) := rfl
    rw [hlast_idx]; dsimp only [S_lam, S]
    rw [lampertiJumpSol_eq_on_Ici_last h₁ h₂ x₀ hJ hF T hlast.1,
      lampertiJumpSol_eq_on_Ici_last h₁ h₂ x₀ hJ hB T hlast.1]; exact hflow_step _ _ _ hlast.1 ht

/-- **Section 4.2, Theorem 4.5 (`\label{th:WakoLamp1}`)** specialized to `T = 1`. -/
theorem lampertiJumpSol_diff_le_of_jumpCount_eq_one {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) {v V : ℝ} (hσ : HasSigmaBounds σ v V)
    (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) {M_bar : ℝ} (hM : 0 ≤ M_bar)
    (hLip : ∀ i : E, IsSecondEntryLipschitzWith (lampertiDrift μ σ x₀ i) M_bar)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J) {F_lam B : ℝ≥0 → ℝ}
    (hF : Continuous F_lam) (hB : Continuous B) {u : ℕ} (hu : jumpCount J 1 = u) :
    supNormOn 1 (fun t ↦ lampertiJumpSol μ σ x₀ J F_lam 1 t - lampertiJumpSol μ σ x₀ J B 1 t) ≤
      lampertiGeomPrefactor (lampertiInbetweenConst M_bar 1) v V *
        lampertiGeomRatio (lampertiInbetweenConst M_bar 1) v V ^ u *
        supNormOn 1 (fun t ↦ F_lam t - B t) :=
  lampertiJumpSol_diff_le_of_jumpCount_eq h₁ hσ h₂ x₀ hM hLip hJ hF hB 1 hu

end Theorem45

/-! ### 3. Section 4.2, Theorem 4.6 (`\label{th:Wakolnlog1}`): Strong Rate for `S^λ - S` -/
section Theorem46

/-- Under `[Finite E]` and `RegimeSDEAssump3 μ σ x₀`, there exists a uniform non-negative
second-entry Lipschitz constant `M_bar` across all regimes `i : E`. -/
theorem RegimeSDEAssump3.exists_uniform_bound {E : Type*} [Finite E]
    {μ σ : E → ℝ → ℝ → ℝ} {x₀ : ℝ} (h₃ : RegimeSDEAssump3 μ σ x₀) :
    ∃ M_bar : ℝ, 0 ≤ M_bar ∧
      ∀ i : E, IsSecondEntryLipschitzWith (lampertiDrift μ σ x₀ i) M_bar := by
  cases isEmpty_or_nonempty E
  · exact ⟨1, zero_le_one, fun i ↦ isEmptyElim i⟩
  · have : Fintype E := Fintype.ofFinite E
    choose M hM using h₃
    obtain ⟨i₀⟩ := ‹Nonempty E›
    refine ⟨Finset.univ.sup' Finset.univ_nonempty M,
      (hM i₀).pos.le.trans (Finset.le_sup' M (Finset.mem_univ i₀)),
      fun i ↦ (hM i).mono (Finset.le_sup' M (Finset.mem_univ i))⟩

/-- **Section 4.2, Theorem 4.6 (`\label{th:Wakolnlog1}`)**: uniform-Lipschitz version on any
horizon `T : ℝ≥0` (not requiring `[Finite E]`; the rate bound holds for any `δ : ℝ → ℝ` without
requiring `δ(λ) → 0`). -/
theorem lampertiJumpSol_strong_rate_of_unifLip {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {M_bar : ℝ} (hM : 0 ≤ M_bar)
    (hLip : ∀ i : E, IsSecondEntryLipschitzWith (lampertiDrift μ σ x₀ i) M_bar)
    {J : ℝ≥0 → Ω → E} (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω))
    {F : ℝ → ℝ≥0 → Ω → ℝ} (hF : ∀ lam ω, Continuous (fun s ↦ F lam s ω))
    {B : ℝ≥0 → Ω → ℝ} (hB : ∀ ω, Continuous (fun s ↦ B s ω))
    (T : ℝ≥0) (hN4 : RegimeSDEAssump4 P (fun ω ↦ jumpCount (fun t ↦ J t ω) T))
    {δ : ℝ → ℝ}
    (hF_rate : ∀ q : ℝ, 0 < q → ∃ α > 0,
      (fun lam : ℝ ↦ P.real {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B t ω)}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q))) :
    ∀ q : ℝ, 0 < q → ∃ β > 0, ∀ ε : ℝ, 0 < ε →
      (fun lam : ℝ ↦ P.real {ω | β * δ lam * lam ^ ε ≤
        supNormOn T (fun t ↦ lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T t -
          lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B s ω) T t)}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q)) := by
  intro q hq
  obtain ⟨v, V, hσ⟩ := h₂.exists_bounds
  obtain ⟨γ₁, _, hN4_real⟩ := hN4.exists_isLittleO_real
  obtain ⟨α, hα, hF_q⟩ := hF_rate q hq
  let K₁ := lampertiInbetweenConst M_bar T
  let K₃ := lampertiGeomRatio K₁ v V
  let K₂ := lampertiGeomPrefactor K₁ v V
  have hK₁_ge : 1 ≤ K₁ := one_le_lampertiInbetweenConst hM T.2
  have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le hK₁_ge
  have hK₃_gt : 1 < K₃ := one_lt_lampertiGeomRatio hK₁_ge hσ.v_pos hσ.v_lt_V
  have hK₃_pos : 0 < K₃ := zero_lt_one.trans hK₃_gt
  have hK₂_pos : 0 < K₂ := lampertiGeomPrefactor_pos hK₁_ge hσ.v_pos hσ.v_lt_V
  refine ⟨K₂ * K₁ * α, by positivity, fun ε hε ↦ ?_⟩
  let A : ℝ → ℝ := fun lam ↦ lambertRateInv γ₁ q lam
  have hN_lam : (fun lam : ℝ ↦ P.real {ω | A lam < (jumpCount (fun t ↦ J t ω) T : ℝ)}) =o[atTop]
      (fun lam : ℝ ↦ lam ^ (-q)) := by
    refine (hN4_real.comp_tendsto (tendsto_lambertRateInv_atTop (γ := γ₁) hq)).congr'
      EventuallyEq.rfl ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hrew : -A lam * (Real.log (A lam) - γ₁) = -(A lam * (Real.log (A lam) - γ₁)) := by ring
    dsimp only [Function.comp_apply, A]
    rw [hrew, exp_neg_lambertRateInv_eq_rpow_neg hq hlam]
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_) (hF_q.add hN_lam)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_rpow_lambertRateInv_mul_rpow_neg_le_one (γ := γ₁) hq hK₃_pos hε] with lam hlam hdamp
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hsub : {ω | K₂ * K₁ * α * δ lam * lam ^ ε ≤
      supNormOn T (fun t ↦ lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T t -
        lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B s ω) T t)} ⊆
      {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B t ω)} ∪
        {ω | A lam < (jumpCount (fun t ↦ J t ω) T : ℝ)} := by
    intro ω hω
    by_cases hNgt : A lam < (jumpCount (fun t ↦ J t ω) T : ℝ)
    · exact Or.inr hNgt
    · left; push Not at hNgt
      have hsol := lampertiJumpSol_diff_le_of_jumpCount_eq h₁ hσ h₂ x₀ hM hLip (hJ ω)
        (hF lam ω) (hB ω) T (u := jumpCount (fun t ↦ J t ω) T) rfl
      let Dω := supNormOn T (fun t ↦ F lam t ω - B t ω)
      have hDω_nn : 0 ≤ Dω := supNormOn_nonneg T _
      have hpow_le : K₃ ^ jumpCount (fun t ↦ J t ω) T ≤ K₃ ^ A lam := by
        rw [← Real.rpow_natCast K₃]; exact Real.rpow_le_rpow_of_exponent_le hK₃_gt.le hNgt
      have h1 : K₂ * K₁ * α * δ lam * lam ^ ε ≤ K₂ * K₃ ^ A lam * Dω :=
        (hω.trans hsol).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK₂_pos.le) hDω_nn)
      have hcancel : lam ^ ε * lam ^ (-ε) = 1 := by
        rw [← Real.rpow_add hlam_pos, add_neg_cancel, Real.rpow_zero]
      have h5 : (K₂ * K₁) * (α * δ lam) ≤ (K₂ * K₁) * Dω := by
        calc (K₂ * K₁) * (α * δ lam)
            = K₂ * K₁ * α * δ lam * lam ^ ε * lam ^ (-ε) := by
              rw [mul_assoc _ (lam ^ ε), hcancel, mul_one]; ring
          _ ≤ K₂ * (K₃ ^ A lam * lam ^ (-ε)) * Dω := by
              nlinarith [mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlam_pos.le (-ε))]
          _ ≤ (K₂ * K₁) * Dω := by
              have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdamp hK₂_pos.le)
                hDω_nn
              nlinarith [mul_nonneg hK₂_pos.le hDω_nn]
      exact le_of_mul_le_mul_left h5 (mul_pos hK₂_pos hK₁_pos)
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg,
    Real.norm_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Section 4.2, Theorem 4.6 (`\label{th:Wakolnlog1}`)** for finite state space `E` under
`RegimeSDEAssump3 μ σ x₀` (holds for any `δ : ℝ → ℝ` without requiring `δ(λ) → 0`). -/
theorem lampertiJumpSol_strong_rate {Ω E : Type*} [MeasurableSpace Ω] [Finite E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ σ : E → ℝ → ℝ → ℝ} (x₀ : ℝ)
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (h₃ : RegimeSDEAssump3 μ σ x₀)
    {J : ℝ≥0 → Ω → E} (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω))
    {F : ℝ → ℝ≥0 → Ω → ℝ} (hF : ∀ lam ω, Continuous (fun s ↦ F lam s ω))
    {B : ℝ≥0 → Ω → ℝ} (hB : ∀ ω, Continuous (fun s ↦ B s ω))
    (T : ℝ≥0) (hN4 : RegimeSDEAssump4 P (fun ω ↦ jumpCount (fun t ↦ J t ω) T))
    {δ : ℝ → ℝ}
    (hF_rate : ∀ q : ℝ, 0 < q → ∃ α > 0,
      (fun lam : ℝ ↦ P.real {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B t ω)}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q))) :
    ∀ q : ℝ, 0 < q → ∃ β > 0, ∀ ε : ℝ, 0 < ε →
      (fun lam : ℝ ↦ P.real {ω | β * δ lam * lam ^ ε ≤
        supNormOn T (fun t ↦ lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T t -
          lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B s ω) T t)}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q)) := by
  obtain ⟨M_bar, hM, hLip⟩ := h₃.exists_uniform_bound
  exact lampertiJumpSol_strong_rate_of_unifLip h₁ h₂ x₀ hM hLip hJ hF hB T hN4 hF_rate

end Theorem46

/-! ### 4. Section 5, Proposition 5.1 (`\label{prop:aux7}`) and Remark 5.2 -/
section Proposition51

/-- **Section 5, Proposition 5.1 (`\label{prop:aux7}`, `\label{eq:auxVLip4}`) and Remark 5.2**:
for any horizon `T : ℝ≥0`, `‖h^{-1}_{J}(·, S^λ) - h^{-1}_{J}(·, S)‖_∞ ≤ V ‖S^λ - S‖_∞`. -/
theorem supNormOn_wongZakai_sub_le {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) {v V : ℝ} (hσ : HasSigmaBounds σ v V) (x₀ : ℝ)
    (J : ℝ≥0 → E) {S_lam S : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hBdd : BddAbove ((fun s : ℝ≥0 ↦ |S_lam s - S s|) '' Icc 0 T)) :
    supNormOn T (fun t ↦
      lampertiHInv σ x₀ (J t) (t : ℝ) (S_lam t) - lampertiHInv σ x₀ (J t) (t : ℝ) (S t)) ≤
      V * supNormOn T (fun t ↦ S_lam t - S t) := by
  refine supNormOn_le fun t ht ↦ (abs_lampertiHInv_sub_le hσ t.coe_nonneg
    ((h₁.sigma_c11 (J t)).isC00HalfPlane.comp_continuous
      (continuous_const.prodMk continuous_id) fun _ ↦ ⟨t.coe_nonneg, trivial⟩) x₀ _ _).trans
    (mul_le_mul_of_nonneg_left (abs_le_supNormOn hBdd ht) hσ.V_pos.le)

/-- Càdlàg specialization of Proposition 5.1 (`\label{prop:aux7}`), automatically discharging
boundedness of `|S^λ - S|` on `[0, T]`. -/
theorem supNormOn_wongZakai_sub_le_of_isCadlag {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) {v V : ℝ} (hσ : HasSigmaBounds σ v V) (x₀ : ℝ)
    (J : ℝ≥0 → E) {S_lam S : ℝ≥0 → ℝ} (hS_lam : IsCadlag S_lam) (hS : IsCadlag S) (T : ℝ≥0) :
    supNormOn T (fun t ↦
      lampertiHInv σ x₀ (J t) (t : ℝ) (S_lam t) - lampertiHInv σ x₀ (J t) (t : ℝ) (S t)) ≤
      V * supNormOn T (fun t ↦ S_lam t - S t) :=
  supNormOn_wongZakai_sub_le h₁ hσ x₀ J (bddAbove_abs_image_Icc_of_isCadlag (hS_lam.sub hS) T)

end Proposition51

/-! ### 5. Section 1, Theorem 1.1 (`\label{th:mainmainresult}`) & Section 6 MMBM Corollary -/
section Theorem11AndSection6

/-- **Section 1, Theorem 1.1(ii) (`\label{th:mainmainresult}`, `\label{eq:rateRSSDEmain1}`)**:
uniform-Lipschitz version on any horizon `T : ℝ≥0`. -/
theorem wongZakai_mmsde_convergence_rate_of_unifLip {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    {M_bar : ℝ} (hM : 0 ≤ M_bar)
    (hLip : ∀ i : E, IsSecondEntryLipschitzWith (lampertiDrift μ σ x₀ i) M_bar)
    {J : ℝ≥0 → Ω → E} (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω))
    {F : ℝ → ℝ≥0 → Ω → ℝ} (hF : ∀ lam ω, Continuous (fun s ↦ F lam s ω))
    {B : ℝ≥0 → Ω → ℝ} (hB : ∀ ω, Continuous (fun s ↦ B s ω))
    (T : ℝ≥0) (hN4 : RegimeSDEAssump4 P (fun ω ↦ jumpCount (fun t ↦ J t ω) T))
    {δ : ℝ → ℝ}
    (hF_rate : ∀ q : ℝ, 0 < q → ∃ α > 0,
      (fun lam : ℝ ↦ P.real {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B t ω)}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q))) :
    ∀ q : ℝ, 0 < q → ∃ γ > 0, ∀ ε : ℝ, 0 < ε →
      (fun lam : ℝ ↦ P.real {ω | γ * δ lam * lam ^ ε ≤ supNormOn T (fun t ↦
        lampertiHInv σ x₀ (J t ω) (t : ℝ)
          (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T t) -
        lampertiHInv σ x₀ (J t ω) (t : ℝ)
          (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B s ω) T t))}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q)) := by
  intro q hq
  obtain ⟨v, V, hσ⟩ := h₂.exists_bounds
  obtain ⟨β, hβ, hS_rate⟩ :=
    lampertiJumpSol_strong_rate_of_unifLip h₁ h₂ x₀ hM hLip hJ hF hB T hN4 hF_rate q hq
  refine ⟨V * β, mul_pos hσ.V_pos hβ, fun ε hε ↦
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ ?_)).trans_isLittleO
      (hS_rate ε hε)⟩
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  refine measureReal_mono fun ω hω ↦ le_of_mul_le_mul_left ?_ hσ.V_pos
  have hprop := supNormOn_wongZakai_sub_le_of_isCadlag h₁ hσ x₀ (fun t ↦ J t ω)
    (isCadlag_lampertiJumpSol h₁ h₂ x₀ (hJ ω) (hF lam ω) T)
    (isCadlag_lampertiJumpSol h₁ h₂ x₀ (hJ ω) (hB ω) T) T
  calc V * (β * δ lam * lam ^ ε) = (V * β) * δ lam * lam ^ ε := by ring
    _ ≤ supNormOn T (fun t ↦ _ - _) := hω
    _ ≤ V * supNormOn T (fun t ↦ _ - _) := hprop

/-- **Section 1, Theorem 1.1(ii) (`\label{th:mainmainresult}`, `\label{eq:rateRSSDEmain1}`)**:
strong convergence rate `P(sup_{t ∈ [0, T]} |X^λ_t - X_t| ≥ γ δ(λ) λ^ε) = o(λ^{-q})` for finite
state space `E` under `RegimeSDEAssump1`--`RegimeSDEAssump4`. -/
theorem wongZakai_mmsde_convergence_rate {Ω E : Type*} [MeasurableSpace Ω] [Finite E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ σ : E → ℝ → ℝ → ℝ} (x₀ : ℝ)
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (h₃ : RegimeSDEAssump3 μ σ x₀)
    {J : ℝ≥0 → Ω → E} (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω))
    {F : ℝ → ℝ≥0 → Ω → ℝ} (hF : ∀ lam ω, Continuous (fun s ↦ F lam s ω))
    {B : ℝ≥0 → Ω → ℝ} (hB : ∀ ω, Continuous (fun s ↦ B s ω))
    (T : ℝ≥0) (hN4 : RegimeSDEAssump4 P (fun ω ↦ jumpCount (fun t ↦ J t ω) T))
    {δ : ℝ → ℝ}
    (hF_rate : ∀ q : ℝ, 0 < q → ∃ α > 0,
      (fun lam : ℝ ↦ P.real {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B t ω)}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q))) :
    ∀ q : ℝ, 0 < q → ∃ γ > 0, ∀ ε : ℝ, 0 < ε →
      (fun lam : ℝ ↦ P.real {ω | γ * δ lam * lam ^ ε ≤ supNormOn T (fun t ↦
        lampertiHInv σ x₀ (J t ω) (t : ℝ)
          (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T t) -
        lampertiHInv σ x₀ (J t ω) (t : ℝ)
          (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B s ω) T t))}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q)) := by
  obtain ⟨M_bar, hM, hLip⟩ := h₃.exists_uniform_bound
  exact wongZakai_mmsde_convergence_rate_of_unifLip h₁ h₂ x₀ hM hLip hJ hF hB T hN4 hF_rate

/-- **Section 1, Theorem 1.1(i) (pathwise strong convergence)**: along any path where
`sup_{t ∈ [0, T]} |F^λ_t - B_t| → 0` as `λ → ∞`, `sup_{t ∈ [0, T]} |X^λ_t - X_t| → 0`. -/
theorem wongZakai_mmsde_pathwise_tendsto {E : Type*} [Finite E] {μ σ : E → ℝ → ℝ → ℝ} (x₀ : ℝ)
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (h₃ : RegimeSDEAssump3 μ σ x₀)
    {J : ℝ≥0 → E} (hJ : IsCadlagJumpPath J)
    {F : ℝ → ℝ≥0 → ℝ} (hF : ∀ lam, Continuous (F lam))
    {B : ℝ≥0 → ℝ} (hB : Continuous B) (T : ℝ≥0)
    (hFB : Tendsto (fun lam ↦ supNormOn T (fun t ↦ F lam t - B t)) atTop (𝓝 0)) :
    Tendsto (fun lam ↦ supNormOn T (fun t ↦
      lampertiHInv σ x₀ (J t) (t : ℝ) (lampertiJumpSol μ σ x₀ J (F lam) T t) -
      lampertiHInv σ x₀ (J t) (t : ℝ) (lampertiJumpSol μ σ x₀ J B T t))) atTop (𝓝 0) := by
  obtain ⟨v, V, hσ⟩ := h₂.exists_bounds
  obtain ⟨M_bar, hM, hLip⟩ := h₃.exists_uniform_bound
  let C : ℝ := V * (lampertiGeomPrefactor (lampertiInbetweenConst M_bar T) v V *
    lampertiGeomRatio (lampertiInbetweenConst M_bar T) v V ^ jumpCount J T)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hFB.const_mul C)
    (Eventually.of_forall fun _ ↦ supNormOn_nonneg T _) (Eventually.of_forall fun lam ↦ ?_)
  have hprop := supNormOn_wongZakai_sub_le_of_isCadlag h₁ hσ x₀ J
    (isCadlag_lampertiJumpSol h₁ h₂ x₀ hJ (hF lam) T)
    (isCadlag_lampertiJumpSol h₁ h₂ x₀ hJ hB T) T
  have hsol := lampertiJumpSol_diff_le_of_jumpCount_eq h₁ hσ h₂ x₀ hM hLip hJ (hF lam) hB T rfl
  exact hprop.trans ((mul_le_mul_of_nonneg_left hsol hσ.V_pos.le).trans_eq (by ring))

/-- **Section 1, Theorem 1.1(i) (Borel--Cantelli almost-sure sequential convergence)**:
along any diverging sequence `λ_n → ∞` with `Summable (fun n ↦ (lamSeq n) ^ (-2 : ℝ))`, if
`δ(λ) λ^{ε₀} → 0` for some `ε₀ > 0`, then `sup_{t ∈ [0, T]} |X^{λ_n}_t - X_t| → 0` almost surely. -/
theorem wongZakai_mmsde_ae_tendsto_seq {Ω E : Type*} [MeasurableSpace Ω] [Finite E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ σ : E → ℝ → ℝ → ℝ} (x₀ : ℝ)
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (h₃ : RegimeSDEAssump3 μ σ x₀)
    {J : ℝ≥0 → Ω → E} (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω))
    {F : ℝ → ℝ≥0 → Ω → ℝ} (hF : ∀ lam ω, Continuous (fun s ↦ F lam s ω))
    {B : ℝ≥0 → Ω → ℝ} (hB : ∀ ω, Continuous (fun s ↦ B s ω))
    (T : ℝ≥0) (hN4 : RegimeSDEAssump4 P (fun ω ↦ jumpCount (fun t ↦ J t ω) T))
    {δ : ℝ → ℝ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hδε₀ : Tendsto (fun lam ↦ δ lam * lam ^ ε₀) atTop (𝓝 0))
    (hF_rate : ∀ q : ℝ, 0 < q → ∃ α > 0,
      (fun lam : ℝ ↦ P.real {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B t ω)}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q)))
    {lamSeq : ℕ → ℝ} (hlam_top : Tendsto lamSeq atTop atTop)
    (hsumm : Summable (fun n ↦ (lamSeq n) ^ (-2 : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ supNormOn T (fun t ↦
      lampertiHInv σ x₀ (J t ω) (t : ℝ)
        (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F (lamSeq n) s ω) T t) -
      lampertiHInv σ x₀ (J t ω) (t : ℝ)
        (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B s ω) T t))) atTop (𝓝 0) := by
  obtain ⟨γ, _, hrate⟩ :=
    wongZakai_mmsde_convergence_rate x₀ h₁ h₂ h₃ hJ hF hB T hN4 hF_rate 2 two_pos
  let E_set : ℕ → Set Ω := fun n ↦ {ω | γ * δ (lamSeq n) * (lamSeq n) ^ ε₀ ≤ supNormOn T (fun t ↦
    lampertiHInv σ x₀ (J t ω) (t : ℝ)
      (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F (lamSeq n) s ω) T t) -
    lampertiHInv σ x₀ (J t ω) (t : ℝ)
      (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B s ω) T t))}
  obtain ⟨C, hC⟩ := (((hrate ε₀ hε₀).isBigO).comp_tendsto hlam_top).bound
  have hev_le : ∀ᶠ n in atTop, P.real (E_set n) ≤ max C 0 * (lamSeq n) ^ (-2 : ℝ) := by
    filter_upwards [hC, hlam_top.eventually_ge_atTop (0 : ℝ)] with n hn hnn
    dsimp only [Function.comp_apply] at hn
    rw [Real.norm_of_nonneg measureReal_nonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg hnn (-2 : ℝ))] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hnn (-2 : ℝ)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_le
  have hsumm_real : Summable (fun n ↦ P.real (E_set n)) :=
    (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun m ↦ hN (m + N) (Nat.le_add_left N m))
      ((hsumm.comp_injective (add_left_injective N)).mul_left (max C 0)))
  have htsum_ne_top : (∑' n, P (E_set n)) ≠ ⊤ := by
    rw [show (∑' n, P (E_set n)) = ENNReal.ofReal (∑' n, P.real (E_set n)) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm_real]
      exact tsum_congr fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P (E_set n))).symm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  have hlim_rhs : Tendsto (fun n ↦ γ * δ (lamSeq n) * (lamSeq n) ^ ε₀) atTop (𝓝 0) := by
    have h1 := (hδε₀.comp hlam_top).const_mul γ; rw [mul_zero] at h1
    exact h1.congr fun n ↦ by dsimp only [Function.comp_apply]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ supNormOn_nonneg T _) ?_
  filter_upwards [hω] with n hn
  dsimp only [E_set, mem_ofPred_eq] at hn; exact (not_le.mp hn).le

/-- **Section 1, Theorem 1.1(ii) (`\label{th:mainmainresult}`, `\label{eq:rateRSSDEmain1}`,
solution-coupled)**: for any strong solution `X` of the regime-switching SDE (1.1) driven by
`(B, J)` and any family `X_lam` of Wong--Zakai approximations solving (1.2) driven by
continuous bounded-variation processes `F^λ`,
`P(sup_{t ∈ [0, T]} |X^λ_t - X_t| ≥ γ δ(λ) λ^ε) = o(λ^{-q})` as `λ → ∞`. -/
theorem wongZakai_mmsde_sol_convergence_rate {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [Finite E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ σ : E → ℝ → ℝ → ℝ} (x₀ : ℝ)
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (h₃ : RegimeSDEAssump3 μ σ x₀)
    {B X : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → Ω → E}
    (hX : IsRegimeSwitchingSDESol ℱ B P μ σ x₀ X J)
    (hJ_ad : Adapted ℱ J) (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω))
    {F X_lam : ℝ → ℝ≥0 → Ω → ℝ}
    (hF_cont : ∀ lam ω, Continuous (fun s ↦ F lam s ω))
    (T : ℝ≥0)
    (hF_bv : ∀ lam ω,
      BoundedVariationOn (fun v : ℝ ↦ F lam v.toNNReal ω) (Icc (0 : ℝ) (T : ℝ)))
    (hX_lam : ∀ lam ω,
      IsWongZakaiSDESol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T (fun s ↦ X_lam lam s ω))
    (hN4 : RegimeSDEAssump4 P (fun ω ↦ jumpCount (fun t ↦ J t ω) T))
    {δ : ℝ → ℝ}
    (hF_rate : ∀ q : ℝ, 0 < q → ∃ α > 0,
      (fun lam : ℝ ↦ P.real {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B t ω)}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q))) :
    ∀ q : ℝ, 0 < q → ∃ γ > 0, ∀ ε : ℝ, 0 < ε →
      (fun lam : ℝ ↦ P.real {ω | γ * δ lam * lam ^ ε ≤
        supNormOn T (fun t ↦ X_lam lam t ω - X t ω)}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q)) := by
  have hae_rep := ae_eq_lampertiHInv_lampertiJumpSol h₁ h₂ x₀ hX hJ_ad (.of_forall hJ) T
  let B_cont (t : ℝ≥0) (ω : Ω) : ℝ :=
    by classical exact if Continuous (fun s ↦ B s ω) then B t ω else 0
  have hB_cont : ∀ ω, Continuous (fun s ↦ B_cont s ω) := fun ω ↦ by
    classical dsimp only [B_cont]; split_ifs with hc
    · exact hc
    · exact continuous_const
  let N_bad : Set Ω := {ω | ¬ (Continuous (fun s ↦ B s ω) ∧
    ∀ t ≤ T, X t ω = lampertiHInv σ x₀ (J t ω) (t : ℝ)
      (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B s ω) T t))}
  have hN_bad_zero : P.real N_bad = 0 := by
    have hP0 : P N_bad = 0 := ae_iff.mp (hX.1.ae_continuous_W.and hae_rep)
    simp [Measure.real, hP0]
  have hF_rate' : ∀ q : ℝ, 0 < q → ∃ α > 0,
      (fun lam : ℝ ↦ P.real {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B_cont t ω)})
        =o[atTop] (fun lam : ℝ ↦ lam ^ (-q)) := by
    intro q hq
    obtain ⟨α, hα, hFq⟩ := hF_rate q hq
    refine ⟨α, hα,
      (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ ?_)).trans_isLittleO hFq⟩
    rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
    have hsub : {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B_cont t ω)} ⊆
        {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B t ω)} ∪ N_bad := by
      intro ω hω
      by_cases hbad : ω ∈ N_bad
      · exact Or.inr hbad
      · left
        simp only [mem_ofPred_eq] at hω ⊢
        have hcB : Continuous (fun s ↦ B s ω) := (not_not.mp hbad).1
        have hBeq : (fun t ↦ F lam t ω - B_cont t ω) = (fun t ↦ F lam t ω - B t ω) := by
          ext t; classical simp [B_cont, hcB]
        rwa [hBeq] at hω
    calc
      P.real {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B_cont t ω)}
        ≤ P.real ({ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B t ω)} ∪ N_bad) :=
            measureReal_mono hsub
      _ ≤ P.real {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B t ω)} + P.real N_bad :=
            measureReal_union_le _ _
      _ = P.real {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B t ω)} := by
            rw [hN_bad_zero, add_zero]
  intro q hq
  obtain ⟨γ, hγ, hrate⟩ :=
    wongZakai_mmsde_convergence_rate x₀ h₁ h₂ h₃ hJ hF_cont hB_cont T hN4 hF_rate' q hq
  refine ⟨γ, hγ, fun ε hε ↦
    (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun lam ↦ ?_)).trans_isLittleO
      (hrate ε hε)⟩
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  have hsub : {ω | γ * δ lam * lam ^ ε ≤ supNormOn T (fun t ↦ X_lam lam t ω - X t ω)} ⊆
      {ω | γ * δ lam * lam ^ ε ≤ supNormOn T (fun t ↦
        lampertiHInv σ x₀ (J t ω) (t : ℝ)
          (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T t) -
        lampertiHInv σ x₀ (J t ω) (t : ℝ)
          (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B_cont s ω) T t))} ∪ N_bad := by
    intro ω hω
    by_cases hbad : ω ∈ N_bad
    · exact Or.inr hbad
    · left
      simp only [mem_ofPred_eq] at hω ⊢
      obtain ⟨hcB, hXrep⟩ := not_not.mp hbad
      have hXlam_eq := wongZakaiApproxX_unique_bv h₁ h₂ x₀ (hJ ω) (hF_cont lam ω) T
        (hF_bv lam ω) (hX_lam lam ω)
      have hsup_eq : supNormOn T (fun t ↦ X_lam lam t ω - X t ω) =
          supNormOn T (fun t ↦
            lampertiHInv σ x₀ (J t ω) (t : ℝ)
              (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T t) -
            lampertiHInv σ x₀ (J t ω) (t : ℝ)
              (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B_cont s ω) T t)) := by
        simp only [supNormOn_def]
        congr 1
        refine Set.image_congr fun t ht ↦ ?_
        have hBc : (fun s ↦ B_cont s ω) = (fun s ↦ B s ω) := by
          ext s; classical simp [B_cont, hcB]
        rw [hXlam_eq t ht.2, wongZakaiApproxX_apply, hXrep t ht.2, hBc]
      rwa [hsup_eq] at hω
  calc
    P.real {ω | γ * δ lam * lam ^ ε ≤ supNormOn T (fun t ↦ X_lam lam t ω - X t ω)}
      ≤ P.real ({ω | γ * δ lam * lam ^ ε ≤ supNormOn T (fun t ↦
          lampertiHInv σ x₀ (J t ω) (t : ℝ)
            (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T t) -
          lampertiHInv σ x₀ (J t ω) (t : ℝ)
            (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B_cont s ω) T t))} ∪ N_bad) :=
          measureReal_mono hsub
    _ ≤ P.real {ω | γ * δ lam * lam ^ ε ≤ supNormOn T (fun t ↦
          lampertiHInv σ x₀ (J t ω) (t : ℝ)
            (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T t) -
          lampertiHInv σ x₀ (J t ω) (t : ℝ)
            (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B_cont s ω) T t))} + P.real N_bad :=
          measureReal_union_le _ _
    _ = P.real {ω | γ * δ lam * lam ^ ε ≤ supNormOn T (fun t ↦
          lampertiHInv σ x₀ (J t ω) (t : ℝ)
            (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T t) -
          lampertiHInv σ x₀ (J t ω) (t : ℝ)
            (lampertiJumpSol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ B_cont s ω) T t))} := by
          rw [hN_bad_zero, add_zero]

/-- **Section 1, Theorem 1.1(i) (`\label{th:mainmainresult}`, continuous limit)**: for any
strong solution `X` of the regime-switching SDE (1.1) driven by `(B, J)` and any family `X_lam`
of Wong--Zakai approximations solving (1.2) driven by continuous bounded-variation processes `F^λ`,
if `sup_{t ∈ [0, T]} |F^λ_t - B_t| → 0` almost surely as `λ → ∞`, then
`sup_{t ∈ [0, T]} |X^λ_t - X_t| → 0` almost surely as `λ → ∞`. -/
theorem wongZakai_mmsde_sol_ae_tendsto {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [Finite E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {μ σ : E → ℝ → ℝ → ℝ} (x₀ : ℝ)
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (h₃ : RegimeSDEAssump3 μ σ x₀)
    {B X : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → Ω → E}
    (hX : IsRegimeSwitchingSDESol ℱ B P μ σ x₀ X J)
    (hJ_ad : Adapted ℱ J) (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω))
    {F X_lam : ℝ → ℝ≥0 → Ω → ℝ}
    (hF_cont : ∀ lam ω, Continuous (fun s ↦ F lam s ω))
    (T : ℝ≥0)
    (hF_bv : ∀ lam ω,
      BoundedVariationOn (fun v : ℝ ↦ F lam v.toNNReal ω) (Icc (0 : ℝ) (T : ℝ)))
    (hX_lam : ∀ lam ω,
      IsWongZakaiSDESol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T (fun s ↦ X_lam lam s ω))
    (hF_conv : ∀ᵐ ω ∂P,
      Tendsto (fun lam ↦ supNormOn T (fun t ↦ F lam t ω - B t ω)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun lam ↦ supNormOn T (fun t ↦ X_lam lam t ω - X t ω)) atTop (𝓝 0) := by
  have hae_rep := ae_eq_lampertiHInv_lampertiJumpSol h₁ h₂ x₀ hX hJ_ad (.of_forall hJ) T
  filter_upwards [hX.1.ae_continuous_W, hae_rep, hF_conv] with ω hcB hXrep hFB
  have hlim := wongZakai_mmsde_pathwise_tendsto x₀ h₁ h₂ h₃ (hJ ω)
    (fun lam ↦ hF_cont lam ω) hcB T hFB
  refine hlim.congr fun lam ↦ ?_
  have hXlam_eq := wongZakaiApproxX_unique_bv h₁ h₂ x₀ (hJ ω) (hF_cont lam ω) T
    (hF_bv lam ω) (hX_lam lam ω)
  simp only [supNormOn_def]
  congr 1
  refine Set.image_congr fun t ht ↦ ?_
  rw [hXlam_eq t ht.2, wongZakaiApproxX_apply, hXrep t ht.2]

/-- **Section 1, Theorem 1.1(i) (`\label{th:mainmainresult}`, Borel--Cantelli sequential limit)**:
along any diverging sequence `λ_n → ∞` with `Summable (fun n ↦ (lamSeq n) ^ (-2 : ℝ))`, if
`δ(λ) λ^{ε₀} → 0` for some `ε₀ > 0`, then `sup_{t ∈ [0, T]} |X^{λ_n}_t - X_t| → 0` almost
surely. -/
theorem wongZakai_mmsde_sol_ae_tendsto_seq {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [Finite E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ σ : E → ℝ → ℝ → ℝ} (x₀ : ℝ)
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (h₃ : RegimeSDEAssump3 μ σ x₀)
    {B X : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → Ω → E}
    (hX : IsRegimeSwitchingSDESol ℱ B P μ σ x₀ X J)
    (hJ_ad : Adapted ℱ J) (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω))
    {F X_lam : ℝ → ℝ≥0 → Ω → ℝ}
    (hF_cont : ∀ lam ω, Continuous (fun s ↦ F lam s ω))
    (T : ℝ≥0)
    (hF_bv : ∀ lam ω,
      BoundedVariationOn (fun v : ℝ ↦ F lam v.toNNReal ω) (Icc (0 : ℝ) (T : ℝ)))
    (hX_lam : ∀ lam ω,
      IsWongZakaiSDESol μ σ x₀ (fun s ↦ J s ω) (fun s ↦ F lam s ω) T (fun s ↦ X_lam lam s ω))
    (hN4 : RegimeSDEAssump4 P (fun ω ↦ jumpCount (fun t ↦ J t ω) T))
    {δ : ℝ → ℝ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hδε₀ : Tendsto (fun lam ↦ δ lam * lam ^ ε₀) atTop (𝓝 0))
    (hF_rate : ∀ q : ℝ, 0 < q → ∃ α > 0,
      (fun lam : ℝ ↦ P.real {ω | α * δ lam ≤ supNormOn T (fun t ↦ F lam t ω - B t ω)}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q)))
    {lamSeq : ℕ → ℝ} (hlam_top : Tendsto lamSeq atTop atTop)
    (hsumm : Summable (fun n ↦ (lamSeq n) ^ (-2 : ℝ))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ supNormOn T (fun t ↦ X_lam (lamSeq n) t ω - X t ω)) atTop (𝓝 0) := by
  obtain ⟨γ, _, hrate⟩ :=
    wongZakai_mmsde_sol_convergence_rate x₀ h₁ h₂ h₃ hX hJ_ad hJ hF_cont T hF_bv hX_lam
      hN4 hF_rate 2 two_pos
  let E_set : ℕ → Set Ω := fun n ↦
    {ω | γ * δ (lamSeq n) * (lamSeq n) ^ ε₀ ≤ supNormOn T (fun t ↦ X_lam (lamSeq n) t ω - X t ω)}
  obtain ⟨C, hC⟩ := (((hrate ε₀ hε₀).isBigO).comp_tendsto hlam_top).bound
  have hev_le : ∀ᶠ n in atTop, P.real (E_set n) ≤ max C 0 * (lamSeq n) ^ (-2 : ℝ) := by
    filter_upwards [hC, hlam_top.eventually_ge_atTop (0 : ℝ)] with n hn hnn
    dsimp only [Function.comp_apply] at hn
    rw [Real.norm_of_nonneg measureReal_nonneg,
      Real.norm_of_nonneg (Real.rpow_nonneg hnn (-2 : ℝ))] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hnn (-2 : ℝ)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_le
  have hsumm_real : Summable (fun n ↦ P.real (E_set n)) :=
    (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun m ↦ hN (m + N) (Nat.le_add_left N m))
      ((hsumm.comp_injective (add_left_injective N)).mul_left (max C 0)))
  have htsum_ne_top : (∑' n, P (E_set n)) ≠ ⊤ := by
    rw [show (∑' n, P (E_set n)) = ENNReal.ofReal (∑' n, P.real (E_set n)) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm_real]
      exact tsum_congr fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P (E_set n))).symm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum_ne_top] with ω hω
  have hlim_rhs : Tendsto (fun n ↦ γ * δ (lamSeq n) * (lamSeq n) ^ ε₀) atTop (𝓝 0) := by
    have h1 := (hδε₀.comp hlam_top).const_mul γ; rw [mul_zero] at h1
    exact h1.congr fun n ↦ by dsimp only [Function.comp_apply]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun _ ↦ supNormOn_nonneg T _) ?_
  filter_upwards [hω] with n hn
  dsimp only [E_set, mem_ofPred_eq] at hn; exact (not_le.mp hn).le

/-! ### 5. Section 6 (`\label{sec:applications}`): Telegraph Process and MMBM -/

/-- Gorostiza--Griego strong approximation rate `δ₁(λ) = λ^{-1/4} (log λ)^{5/2}`
(`Section 6`, line 988). -/
noncomputable def gorostizaGriegoRate (lam : ℝ) : ℝ :=
  lam ^ (-(1 / 4 : ℝ)) * (Real.log lam) ^ (5 / 2 : ℝ)

/-- Nguyen--Peralta strong approximation rate `δ₂(λ) = λ^{-1/4} log λ`
(`Section 6`, line 988). -/
noncomputable def nguyenPeraltaRate (lam : ℝ) : ℝ :=
  lam ^ (-(1 / 4 : ℝ)) * Real.log lam

theorem tendsto_nguyenPeraltaRate : Tendsto nguyenPeraltaRate atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [nguyenPeraltaRate, Real.rpow_neg hx.le, div_eq_inv_mul, mul_comm]

theorem tendsto_gorostizaGriegoRate : Tendsto gorostizaGriegoRate atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x ^ (5 / 2 : ℝ) / x ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (5 / 2 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [gorostizaGriegoRate, Real.rpow_neg hx.le, div_eq_inv_mul, mul_comm]

/-- Uniform transport (telegraph / flip-flop) process `F^λ_t = √λ ∫_0^t (-1)^{M^λ_s} ds` driven
by a counting process `M^λ` (`Section 6`, line 985). -/
noncomputable def telegraphProcess {Ω : Type*} (M : ℝ → ℝ≥0 → Ω → ℕ)
    (lam : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sqrt lam * ∫ s in (0 : ℝ)..(t : ℝ), (-1 : ℝ) ^ (M lam s.toNNReal ω)

@[simp]
theorem telegraphProcess_zero {Ω : Type*} (M : ℝ → ℝ≥0 → Ω → ℕ) (lam : ℝ) (ω : Ω) :
    telegraphProcess M lam 0 ω = 0 := by
  simp [telegraphProcess]

theorem intervalIntegrable_telegraphIntegrand {Ω : Type*} (M : ℝ → ℝ≥0 → Ω → ℕ)
    (hM_mono : ∀ lam ω, Monotone (fun s : ℝ≥0 ↦ M lam s ω))
    (lam : ℝ) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ (-1 : ℝ) ^ (M lam u.toNNReal ω)) volume a b := by
  have hmeas : Measurable (fun u : ℝ ↦ (-1 : ℝ) ^ (M lam u.toNNReal ω)) :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ (-1 : ℝ) ^ n)).comp
      ((hM_mono lam ω).measurable.comp measurable_real_toNNReal)
  refine ⟨?_, ?_⟩ <;>
    exact (IntegrableOn.of_bound (by simp) hmeas.aestronglyMeasurable 1
      (Eventually.of_forall fun u ↦ by simp)).integrable

theorem abs_telegraphProcess_sub_le {Ω : Type*} (M : ℝ → ℝ≥0 → Ω → ℕ)
    (hM_mono : ∀ lam ω, Monotone (fun s : ℝ≥0 ↦ M lam s ω))
    (lam : ℝ) (ω : Ω) (s t : ℝ≥0) :
    |telegraphProcess M lam t ω - telegraphProcess M lam s ω| ≤
      Real.sqrt lam * |(t : ℝ) - (s : ℝ)| := by
  simp only [telegraphProcess, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg lam)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg lam)
  have h1 : ∀ u ∈ uIoc (s : ℝ) (t : ℝ), ‖(-1 : ℝ) ^ (M lam u.toNNReal ω)‖ ≤ 1 := fun u _ ↦ by
    simp
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rw [one_mul, Real.norm_eq_abs] at hint
  have hsub : (∫ u in (0 : ℝ)..(t : ℝ), (-1 : ℝ) ^ (M lam u.toNNReal ω)) -
      (∫ u in (0 : ℝ)..(s : ℝ), (-1 : ℝ) ^ (M lam u.toNNReal ω)) =
      ∫ u in (s : ℝ)..(t : ℝ), (-1 : ℝ) ^ (M lam u.toNNReal ω) := by
    have h0s := intervalIntegrable_telegraphIntegrand M hM_mono lam ω 0 (s : ℝ)
    have hst := intervalIntegrable_telegraphIntegrand M hM_mono lam ω (s : ℝ) (t : ℝ)
    linarith [intervalIntegral.integral_add_adjacent_intervals h0s hst]
  rwa [hsub]

theorem continuous_telegraphProcess {Ω : Type*} (M : ℝ → ℝ≥0 → Ω → ℕ)
    (hM_mono : ∀ lam ω, Monotone (fun s : ℝ≥0 ↦ M lam s ω))
    (lam : ℝ) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ telegraphProcess M lam t ω) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (Real.sqrt lam + 1), div_pos hε (by positivity), fun s hs ↦ ?_⟩
  rw [Real.dist_eq]
  rw [NNReal.dist_eq] at hs
  refine (abs_telegraphProcess_sub_le M hM_mono lam ω t s).trans_lt ?_
  calc
    Real.sqrt lam * |(s : ℝ) - (t : ℝ)|
      ≤ (Real.sqrt lam + 1) * |(s : ℝ) - (t : ℝ)| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (Real.sqrt lam + 1) * (ε / (Real.sqrt lam + 1)) :=
        mul_lt_mul_of_pos_left hs (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

theorem boundedVariationOn_telegraphProcess {Ω : Type*} (M : ℝ → ℝ≥0 → Ω → ℕ)
    (hM_mono : ∀ lam ω, Monotone (fun s : ℝ≥0 ↦ M lam s ω))
    (lam : ℝ) (ω : Ω) (T : ℝ≥0) :
    BoundedVariationOn (fun v : ℝ ↦ telegraphProcess M lam v.toNNReal ω) (Icc (0 : ℝ) (T : ℝ)) := by
  rw [BoundedVariationOn, eVariationOn]
  refine ne_top_of_le_ne_top
    (b := ENNReal.ofReal (Real.sqrt lam) * ENNReal.ofReal (T : ℝ))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
  refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
  have hterm : ∀ i ∈ Finset.range n,
      edist (telegraphProcess M lam (u (i + 1)).toNNReal ω)
        (telegraphProcess M lam (u i).toNNReal ω) ≤
      ENNReal.ofReal (Real.sqrt lam) * ENNReal.ofReal (u (i + 1) - u i) := by
    intro i _
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg lam)]
    refine ENNReal.ofReal_le_ofReal ((abs_telegraphProcess_sub_le M hM_mono lam ω _ _).trans ?_)
    have h0i : 0 ≤ u i := (hu_mem i).1
    have h0i1 : 0 ≤ u (i + 1) := (hu_mem (i + 1)).1
    have hle : u i ≤ u (i + 1) := hu_mono (Nat.le_succ i)
    rw [Real.coe_toNNReal _ h0i1, Real.coe_toNNReal _ h0i, abs_of_nonneg (sub_nonneg.mpr hle)]
  calc
    ∑ i ∈ Finset.range n,
        edist (telegraphProcess M lam (u (i + 1)).toNNReal ω)
          (telegraphProcess M lam (u i).toNNReal ω)
      ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.sqrt lam) * ENNReal.ofReal (u (i + 1) - u i) :=
          Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (Real.sqrt lam) *
          ∑ i ∈ Finset.range n, ENNReal.ofReal (u (i + 1) - u i) := by
          rw [← Finset.mul_sum]
    _ = ENNReal.ofReal (Real.sqrt lam) * ENNReal.ofReal (u n - u 0) := by
          congr 1
          clear hterm
          induction n with
          | zero => simp
          | succ m ih =>
              rw [Finset.sum_range_succ, ih,
                ← ENNReal.ofReal_add (sub_nonneg.mpr (hu_mono (Nat.zero_le m)))
                  (sub_nonneg.mpr (hu_mono (Nat.le_succ m))), sub_add_sub_cancel']
    _ ≤ ENNReal.ofReal (Real.sqrt lam) * ENNReal.ofReal (T : ℝ) := by
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
          linarith [(hu_mem 0).1, (hu_mem n).2]

/-- Canonical telegraph process built from `ProbabilityTheory.unitPoissonProcess` time-scaled
by `max lam 0`. -/
noncomputable def canonicalTelegraphProcess (lam : ℝ) (t : ℝ≥0) (ω : Measure (ℝ × ℝ)) : ℝ :=
  telegraphProcess
    (fun l s ω' ↦ Nat.floor (ProbabilityTheory.unitPoissonProcess (max l 0 * (s : ℝ)) ω'))
    lam t ω

theorem continuous_canonicalTelegraphProcess (lam : ℝ) (ω : Measure (ℝ × ℝ)) :
    Continuous (fun t : ℝ≥0 ↦ canonicalTelegraphProcess lam t ω) := by
  refine continuous_telegraphProcess _ (fun l ω' s t hst ↦ Nat.floor_mono ?_) lam ω
  exact (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).2 ω'
    (mul_nonneg (le_max_right l 0) (NNReal.coe_nonneg s))
    (mul_nonneg (le_max_right l 0) (NNReal.coe_nonneg t))
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) (le_max_right l 0))

theorem boundedVariationOn_canonicalTelegraphProcess (lam : ℝ) (ω : Measure (ℝ × ℝ)) (T : ℝ≥0) :
    BoundedVariationOn (fun v : ℝ ↦ canonicalTelegraphProcess lam v.toNNReal ω)
      (Icc (0 : ℝ) (T : ℝ)) := by
  refine boundedVariationOn_telegraphProcess _ (fun l ω' s t hst ↦ Nat.floor_mono ?_) lam ω T
  exact (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).2 ω'
    (mul_nonneg (le_max_right l 0) (NNReal.coe_nonneg s))
    (mul_nonneg (le_max_right l 0) (NNReal.coe_nonneg t))
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) (le_max_right l 0))

/-- **Section 6 (`\label{sec:applications}`, lines 982–1000)**: for a Markov-modulated Brownian
motion (or general regime-switching SDE with constant state-dependent drift `μ₀ i` and
uniformly elliptic volatility `0 < v < σ₀ i < V`) driven by `(B, J)`, and its Wong--Zakai
approximation `X^λ` driven by the telegraph process `F^λ_t = √λ ∫_0^t (-1)^{M^λ_s} ds`
converging strongly to `B` at rate `δ(λ)` (such as `gorostizaGriegoRate` or
`nguyenPeraltaRate`),
`P(sup_{t ∈ [0, T]} |X^λ_t - X_t| ≥ γ δ(λ) λ^ε) = o(λ^{-q})` as `λ → ∞`. -/
theorem mmbm_telegraph_sol_convergence_rate {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [Finite E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (μ₀ σ₀ : E → ℝ) {v V : ℝ} (hv : 0 < v) (hvV : v < V)
    (hσ : ∀ i, v < σ₀ i ∧ σ₀ i < V) (x₀ : ℝ)
    {B X : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → Ω → E}
    (hX : IsRegimeSwitchingSDESol ℱ B P (fun i _ _ ↦ μ₀ i) (fun i _ _ ↦ σ₀ i) x₀ X J)
    (hJ_ad : Adapted ℱ J) (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω))
    {M : ℝ → ℝ≥0 → Ω → ℕ} (hM_mono : ∀ lam ω, Monotone (fun s : ℝ≥0 ↦ M lam s ω))
    {X_lam : ℝ → ℝ≥0 → Ω → ℝ} (T : ℝ≥0)
    (hX_lam : ∀ lam ω,
      IsWongZakaiSDESol (fun i _ _ ↦ μ₀ i) (fun i _ _ ↦ σ₀ i) x₀
        (fun s ↦ J s ω) (fun s ↦ telegraphProcess M lam s ω) T (fun s ↦ X_lam lam s ω))
    (hN4 : RegimeSDEAssump4 P (fun ω ↦ jumpCount (fun t ↦ J t ω) T))
    {δ : ℝ → ℝ}
    (hF_rate : ∀ q : ℝ, 0 < q → ∃ α > 0,
      (fun lam : ℝ ↦ P.real {ω | α * δ lam ≤
        supNormOn T (fun t ↦ telegraphProcess M lam t ω - B t ω)}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q))) :
    ∀ q : ℝ, 0 < q → ∃ γ > 0, ∀ ε : ℝ, 0 < ε →
      (fun lam : ℝ ↦ P.real {ω | γ * δ lam * lam ^ ε ≤
        supNormOn T (fun t ↦ X_lam lam t ω - X t ω)}) =o[atTop]
        (fun lam : ℝ ↦ lam ^ (-q)) :=
  wongZakai_mmsde_sol_convergence_rate x₀
    (regimeSDEAssump1_const μ₀ σ₀)
    (regimeSDEAssump2_const hv hvV hσ)
    (regimeSDEAssump3_const μ₀ hv hvV hσ x₀)
    hX hJ_ad hJ
    (fun lam ω ↦ continuous_telegraphProcess M hM_mono lam ω)
    T
    (fun lam ω ↦ boundedVariationOn_telegraphProcess M hM_mono lam ω T)
    hX_lam hN4 hF_rate

/-- **Section 6 (`\label{sec:applications}`, lines 997–999)**: almost-sure uniform convergence
`sup_{t ∈ [0, T]} |X^λ_t - X_t| → 0` as `λ → ∞` for the telegraph-process Wong--Zakai
approximation `X^λ` of a Markov-modulated Brownian motion `X`. -/
theorem mmbm_telegraph_sol_ae_tendsto {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [Finite E] [Nonempty E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (μ₀ σ₀ : E → ℝ) {v V : ℝ} (hv : 0 < v) (hvV : v < V)
    (hσ : ∀ i, v < σ₀ i ∧ σ₀ i < V) (x₀ : ℝ)
    {B X : ℝ≥0 → Ω → ℝ} {J : ℝ≥0 → Ω → E}
    (hX : IsRegimeSwitchingSDESol ℱ B P (fun i _ _ ↦ μ₀ i) (fun i _ _ ↦ σ₀ i) x₀ X J)
    (hJ_ad : Adapted ℱ J) (hJ : ∀ ω, IsCadlagJumpPath (fun s ↦ J s ω))
    {M : ℝ → ℝ≥0 → Ω → ℕ} (hM_mono : ∀ lam ω, Monotone (fun s : ℝ≥0 ↦ M lam s ω))
    {X_lam : ℝ → ℝ≥0 → Ω → ℝ} (T : ℝ≥0)
    (hX_lam : ∀ lam ω,
      IsWongZakaiSDESol (fun i _ _ ↦ μ₀ i) (fun i _ _ ↦ σ₀ i) x₀
        (fun s ↦ J s ω) (fun s ↦ telegraphProcess M lam s ω) T (fun s ↦ X_lam lam s ω))
    (hF_conv : ∀ᵐ ω ∂P,
      Tendsto (fun lam ↦ supNormOn T (fun t ↦ telegraphProcess M lam t ω - B t ω))
        atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun lam ↦ supNormOn T (fun t ↦ X_lam lam t ω - X t ω)) atTop (𝓝 0) :=
  wongZakai_mmsde_sol_ae_tendsto x₀
    (regimeSDEAssump1_const μ₀ σ₀)
    (regimeSDEAssump2_const hv hvV hσ)
    (regimeSDEAssump3_const μ₀ hv hvV hσ x₀)
    hX hJ_ad hJ
    (fun lam ω ↦ continuous_telegraphProcess M hM_mono lam ω)
    T
    (fun lam ω ↦ boundedVariationOn_telegraphProcess M hM_mono lam ω T)
    hX_lam hF_conv

end Theorem11AndSection6
end Papers.arxiv_2101_03250
