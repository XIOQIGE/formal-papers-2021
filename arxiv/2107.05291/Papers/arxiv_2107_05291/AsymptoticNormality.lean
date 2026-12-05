module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05291.AlmostSureIterateRate
public import Papers.arxiv_2107_05291.AsymptoticNormalityV
public import Papers.arxiv_2107_05291.AsymptoticSpectral

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky

/-!
# Asymptotic Normality of `Ŵ_n`, Combined Theorem `theo:anVn`, Lyapunov & Stability

Asymptotic normality `\eqref{eq:anWn}` of the running primal OT cost estimator `Ŵ_n`, combined
Theorem `theo:anVn` (`\eqref{eq:anVn}` and `\eqref{eq:anWn}`), and discussion equations
`\eqref{eq:Lyap}` (Lyapunov equation) and `\eqref{eq:stabcond}` (stability condition) for
*A stochastic Gauss-Newton algorithm for regularized semi-discrete optimal transport*
(`arXiv:2107.05291`):

1. **Second-moment propagation & variance (`memLp_two_hEps`, `memLp_two_sgnV`, `asympVarW`)**:
   under `c(·, y_j) ∈ L²(μ)` and `V₀ ∈ L²(μProb)`, `h_ε(·, v) ∈ L²(μ)`, `V̂_k ∈ L²(μProb)`, and
   the asymptotic variance `σ_ε² = E[h_ε(X, v*)²] - W_ε(μ, ν)²` is finite and nonnegative.
2. **Plug-in martingale CLT for `Ŵ_n` (`tendstoInDistribution_sqrt_mul_sgnW_sub_of_memLp_two`,
   `tendstoInDistribution_sqrt_mul_sgnW_sub`)**: decomposing
   `√n (Ŵ_n - W_ε(μ, ν)) = M_n^(0) + R_n^(W) - B_n` into an unconditional-Lindeberg martingale
   `M_n^(0) → N(0, σ_ε²)`, a residual martingale `R_n^(W) → 0` in probability via predictable
   quadratic variation and Cesàro means, and a bias term `B_n → 0` a.s. via `\eqref{eq:asrateVn}`
   and `log k / k ≤ 4 k^{-3/4}` yields `\eqref{eq:anWn}` (under sharp `L²` cost integrability as
   well as the paper's `L⁴` hypothesis `\eqref{Integrabilitycost4}`).
3. **Combined `theo:anVn`, `\eqref{eq:Lyap}`, and `\eqref{eq:stabcond}`**:
   `sgn_asymptoticNormality_of_half_lt_gamma`, `sgn_asymptoticNormality`, `sgn_lyapunov_equation`,
   and `sgn_stability_condition`.

## Source correspondence

* Section 3.3 (`theo:anVn`, `\eqref{eq:anVn}`, `\eqref{Integrabilitycost4}`, `\eqref{eq:anWn}`,
  `\eqref{eq:Lyap}`, `\eqref{eq:stabcond}`) and Section 6.3 (`subsec:an-conv-proof`) of
  `arXiv:2107.05291`.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Second Moments and Asymptotic Cost Variance `σ_ε²` -/

section VarianceAndMoments

/-- Asymptotic variance `σ_ε² = E[(h_ε(X, v*) - H_ε(v*))²]` of `√n (Ŵ_n - W_ε(μ, ν))` in
`\eqref{eq:anWn}` (coerced to `ℝ≥0`). -/
noncomputable def asympVarW {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar : EuclideanSpace ℝ (Fin J)) : ℝ≥0 :=
  ⟨∫ x, (hEps c ε ν x vStar - HEps c ε μ ν vStar) ^ 2 ∂μ,
    integral_nonneg fun _ ↦ sq_nonneg _⟩

lemma asympVarW_def {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar : EuclideanSpace ℝ (Fin J)) :
    (asympVarW c ε μ ν vStar : ℝ) =
      ∫ x, (hEps c ε ν x vStar - HEps c ε μ ν vStar) ^ 2 ∂μ := rfl

lemma aesm_hEps {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ) (ε : ℝ)
    (μ : Measure X) {ν : Fin J → ℝ} (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    AEStronglyMeasurable (fun x ↦ hEps c ε ν x v) μ := by
  simp_rw [hEps_def]
  exact AEMeasurable.aestronglyMeasurable
    ((aemeasurable_const.add ((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      (Real.continuous_exp.measurable.comp_aemeasurable
        ((aemeasurable_const.sub (hc_meas j).aemeasurable).div_const ε)).const_mul
        (ν j)).log.const_mul ε)).sub aemeasurable_const)

lemma memLp_two_hEps {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hc_L2 : ∀ j, MemLp (fun x ↦ c x j) 2 μ)
    (v : EuclideanSpace ℝ (Fin J)) :
    MemLp (fun x ↦ hEps c ε ν x v) 2 μ := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_L2 j).aestronglyMeasurable
  have hmeas := aesm_hEps c ε μ (ν := ν) hc_aem v
  have hne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  let j₀ : Fin J := ⟨0, hJ⟩
  let C₀ : ℝ := ε + ε * Real.log J +
    ε * ∑ j : Fin J, (|v.ofLp j| / ε + |Real.log (ν j)|) + |∑ j : Fin J, v.ofLp j * ν j|
  have hsum_mem : ∀ s : Finset (Fin J), MemLp (fun x ↦ ∑ j ∈ s, |c x j|) 2 μ := by
    intro s
    classical
    refine Finset.induction_on s ?_ fun a s' has ih ↦ ?_
    · simp only [Finset.sum_empty]
      exact memLp_const (0 : ℝ)
    · simp_rw [Finset.sum_insert has]
      exact (hc_L2 a).abs.add ih
  have hbound_mem : MemLp (fun x ↦ C₀ + ∑ j : Fin J, |c x j|) 2 μ :=
    (memLp_const C₀).add (hsum_mem Finset.univ)
  refine hbound_mem.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [hEps_eq_logSumExp c ε hν, Real.norm_eq_abs]
  let f : Fin J → ℝ := fun j ↦ (v.ofLp j - c x j) / ε + Real.log (ν j)
  let g : Fin J → ℝ := fun j ↦ |v.ofLp j| / ε + |Real.log (ν j)| + |c x j| / ε
  have hlog_card : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hJ)
  have hf_le : ∀ j : Fin J, |f j| ≤ g j := fun j ↦ by
    calc |f j| ≤ |(v.ofLp j - c x j) / ε| + |Real.log (ν j)| := abs_add_le _ _
      _ ≤ (|v.ofLp j| + |c x j|) / ε + |Real.log (ν j)| := by
          rw [abs_div, abs_of_pos hε]; gcongr; exact abs_sub _ _
      _ = g j := by simp only [g]; ring
  have hlse_abs : |Finset.univ.logSumExp f| ≤ Real.log J + ∑ j : Fin J, g j := by
    have hj0 := Finset.le_logSumExp f (Finset.mem_univ j₀)
    have hlow : -(∑ j : Fin J, g j) ≤ Finset.univ.logSumExp f := by
      have hle_sum := (hf_le j₀).trans (Finset.single_le_sum (fun j _ ↦ by positivity)
        (Finset.mem_univ j₀))
      linarith [neg_abs_le (f j₀)]
    have hhi : Finset.univ.logSumExp f ≤ Real.log J + ∑ j : Fin J, g j := by
      have hsup := Finset.logSumExp_le_sup'_add_log_card hne f
      have hsup_le : Finset.univ.sup' hne f ≤ ∑ j : Fin J, g j := Finset.sup'_le hne f fun j _ ↦
        (le_abs_self (f j)).trans ((hf_le j).trans (Finset.single_le_sum (fun k _ ↦ by positivity)
          (Finset.mem_univ j)))
      rw [Finset.card_fin] at hsup; linarith
    exact abs_le.mpr ⟨by linarith, hhi⟩
  have hmul : ε * ∑ j : Fin J, g j =
      ε * ∑ j : Fin J, (|v.ofLp j| / ε + |Real.log (ν j)|) + ∑ j : Fin J, |c x j| := by
    calc ε * ∑ j : Fin J, g j
        = ∑ j : Fin J, (ε * (|v.ofLp j| / ε + |Real.log (ν j)|) + |c x j|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by simp only [g]; field_simp [hε.ne']
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  calc |ε + ε * Finset.univ.logSumExp f - ∑ j : Fin J, v.ofLp j * ν j|
      ≤ |ε + ε * Finset.univ.logSumExp f| + |∑ j : Fin J, v.ofLp j * ν j| := abs_sub _ _
    _ ≤ ε + ε * |Finset.univ.logSumExp f| + |∑ j : Fin J, v.ofLp j * ν j| := by
        gcongr; refine (abs_add_le _ _).trans ?_; rw [abs_of_pos hε, abs_mul, abs_of_pos hε]
    _ ≤ C₀ + ∑ j : Fin J, |c x j| := by nlinarith [hlse_abs, hε]

/-- Formula `σ_ε² = E[h_ε(X, v*)²] - W_ε(μ, ν)²` matching Theorem `theo:anVn`. -/
theorem asympVarW_coe_eq_sub_primalOTCost_sq {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_nonneg : ∀ x j, 0 ≤ c x j) (hc_L2 : ∀ j, MemLp (fun x ↦ c x j) 2 μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar) :
    (asympVarW c ε μ ν vStar : ℝ) =
      ∫ x, hEps c ε ν x vStar ^ 2 ∂μ - (primalOTCost c ε μ ν) ^ 2 := by
  have hJ : 0 < J := by
    by_contra h0
    have : IsEmpty (Fin J) := ⟨fun j ↦ h0 (Nat.pos_of_ne_zero fun hz ↦ by subst hz; exact j.elim0)⟩
    simp at hν_sum
  have hc_int : ∀ j, Integrable (fun x ↦ c x j) μ := fun j ↦ (hc_L2 j).integrable one_le_two
  have hh_mem : MemLp (fun x ↦ hEps c ε ν x vStar) 2 μ :=
    memLp_two_hEps hJ c hε μ hν hc_L2 vStar
  have hh_int : Integrable (fun x ↦ hEps c ε ν x vStar) μ := hh_mem.integrable one_le_two
  have hh_sq : Integrable (fun x ↦ hEps c ε ν x vStar ^ 2) μ := hh_mem.integrable_sq
  have hot : primalOTCost c ε μ ν = -HEps c ε μ ν vStar :=
    primalOTCost_eq_neg_HEps_minimizer c hε μ hν hν_sum hc_nonneg hc_int hvStar_min
  let m : ℝ := HEps c ε μ ν vStar
  have hm_eq : m = ∫ x, hEps c ε ν x vStar ∂μ := HEps_def c ε μ ν vStar
  have hsplit : ∀ x, (hEps c ε ν x vStar - HEps c ε μ ν vStar) ^ 2 =
      (hEps c ε ν x vStar ^ 2 - (2 * m) * hEps c ε ν x vStar) + m ^ 2 := fun x ↦ by
    dsimp only [m]; ring
  have hh_sub : Integrable (fun x ↦ hEps c ε ν x vStar ^ 2 - (2 * m) * hEps c ε ν x vStar) μ :=
    hh_sq.sub (hh_int.const_mul (2 * m))
  have h1 : ∫ x, (hEps c ε ν x vStar ^ 2 - (2 * m) * hEps c ε ν x vStar + m ^ 2) ∂μ =
      ∫ x, (hEps c ε ν x vStar ^ 2 - (2 * m) * hEps c ε ν x vStar) ∂μ +
        ∫ _x : X, m ^ 2 ∂μ := integral_add hh_sub (integrable_const _)
  have h2 : ∫ x, (hEps c ε ν x vStar ^ 2 - (2 * m) * hEps c ε ν x vStar) ∂μ =
      ∫ x, hEps c ε ν x vStar ^ 2 ∂μ - ∫ x, (2 * m) * hEps c ε ν x vStar ∂μ :=
    integral_sub hh_sq (hh_int.const_mul (2 * m))
  rw [asympVarW_def]
  simp_rw [hsplit]
  rw [h1, h2, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    ← hm_eq, hot, neg_sq]
  dsimp only [m]
  ring

lemma memLp_two_sgnV {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μProb : Measure Ω) [IsProbabilityMeasure μProb]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (β : ℝ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_L2 : MemLp V₀ 2 μProb) (n : ℕ) :
    MemLp (sgnV c ε ν Xseq V₀ α γ β n) 2 μProb := by
  have hJ : 0 < J := by
    by_contra h0
    have : IsEmpty (Fin J) := ⟨fun j ↦ h0 (Nat.pos_of_ne_zero fun hz ↦ by subst hz; exact j.elim0)⟩
    simp at hν_sum
  have hadp := stronglyAdapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  induction n with
  | zero => exact hV0_L2
  | succ k ih =>
    have hbound : ∀ ω, ‖sgnV c ε ν Xseq V₀ α γ β (k + 1) ω‖ ≤
        ‖sgnV c ε ν Xseq V₀ α γ β k ω‖ + 2 * (k : ℝ) ^ α := fun ω ↦ by
      rw [sgnV_succ, precondNext_def]
      set Vk := sgnV c ε ν Xseq V₀ α γ β k ω
      set Sk := sgnS c ε ν Xseq V₀ α γ β k ω
      set gk := gradhEps c ε ν (Xseq (k + 1) ω) Vk
      have hSk_pd : Sk.PosDef := sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β k ω
      have heig_inv_le1 : eigMax Sk⁻¹ ≤ 1 :=
        eigMax_sgnS_inv_le_one hJ c ε ν Xseq V₀ α hγ β k ω
      have hSinv_norm : ‖Sk⁻¹.toEuclideanLin gk‖ ≤ 2 := by
        calc ‖Sk⁻¹.toEuclideanLin gk‖ ≤ eigMax Sk⁻¹ * ‖gk‖ :=
              norm_mulVec_le_eigMax_mul hJ hSk_pd.inv.posSemidef gk
          _ ≤ 1 * 2 := mul_le_mul heig_inv_le1 (norm_gradhEps_le c ε hν hν_sum _ _)
              (norm_nonneg _) zero_le_one
          _ = 2 := one_mul 2
      calc ‖(projJ J).toEuclideanLin (Vk - ((k : ℝ) ^ α) • Sk⁻¹.toEuclideanLin gk)‖
          ≤ ‖Vk - ((k : ℝ) ^ α) • Sk⁻¹.toEuclideanLin gk‖ := norm_projJ_toEuclideanLin_le J _
        _ ≤ ‖Vk‖ + ‖((k : ℝ) ^ α) • Sk⁻¹.toEuclideanLin gk‖ := norm_sub_le _ _
        _ = ‖Vk‖ + (k : ℝ) ^ α * ‖Sk⁻¹.toEuclideanLin gk‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) α)]
        _ ≤ ‖Vk‖ + (k : ℝ) ^ α * 2 := by gcongr
        _ = ‖Vk‖ + 2 * (k : ℝ) ^ α := by ring
    refine MemLp.mono' (ih.norm.add (memLp_const (2 * (k : ℝ) ^ α)))
      ((hadp (k + 1)).mono (ℱ.le (k + 1))).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    exact hbound ω

end VarianceAndMoments

/-! ### 2. Scalar Bias & Elementary `log k / k` Summability Bound -/

section BiasHelpers

private lemma rpow_neg_three_fourth_le_diff {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (-3 / 4 : ℝ) ≤ 4 * ((k : ℝ) ^ (1 / 4 : ℝ) - ((k - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by
  let a : ℝ := (k : ℝ) ^ (1 / 4 : ℝ)
  let b : ℝ := ((k - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ha_nn : 0 ≤ a := Real.rpow_nonneg hk_pos.le _
  have hb_nn : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hba : b ≤ a := Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast Nat.sub_le k 1) (by norm_num)
  have ha4 : a ^ 4 = (k : ℝ) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
    norm_num
  have hb4 : b ^ 4 = ((k - 1 : ℕ) : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hdiff4 : a ^ 4 - b ^ 4 = 1 := by
    rw [ha4, hb4, Nat.cast_pred hk]; ring
  have hfac : (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) = 1 := by
    linear_combination hdiff4
  have hpoly : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 * a ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hba (sq_nonneg a),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb_nn hba 2) ha_nn,
      pow_le_pow_left₀ hb_nn hba 3]
  have ha3_pos : 0 < a ^ 3 := by
    have : 0 < a := Real.rpow_pos_of_pos hk_pos _
    positivity
  have h1_le : 1 ≤ 4 * (a - b) * a ^ 3 := by
    have hge : 0 ≤ a - b := sub_nonneg.mpr hba
    calc (1 : ℝ) = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := hfac.symm
      _ ≤ (a - b) * (4 * a ^ 3) := mul_le_mul_of_nonneg_left hpoly hge
      _ = 4 * (a - b) * a ^ 3 := by ring
  have hrpow_eq : (k : ℝ) ^ (-3 / 4 : ℝ) = (a ^ 3)⁻¹ := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, ← Real.rpow_neg hk_pos.le]
    norm_num
  rw [hrpow_eq, inv_le_iff_one_le_mul₀' ha3_pos]
  linarith

private lemma sum_Icc_rpow_neg_three_fourth_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-3 / 4 : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  have htel : ∑ k ∈ Finset.Icc 1 n,
      4 * ((k : ℝ) ^ (1 / 4 : ℝ) - ((k - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) =
      4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih, Nat.add_sub_cancel]
      ring
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq htel
  exact rpow_neg_three_fourth_le_diff (Finset.mem_Icc.mp hk).1

private lemma tendsto_inv_sqrt_mul_sum_log_div_zero :
    Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ *
        ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ ↦ 16 * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, mul_zero] using h1.const_mul (16 : ℝ)
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) htop
  · refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun k hk ↦ ?_)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_of_lt (Finset.mem_Icc.mp hk).1
    exact div_nonneg (Real.log_nonneg hk1) (by positivity)
  · by_cases hn0 : n = 0
    · subst hn0; simp
    have hlog_le : ∀ k ∈ Finset.Icc 2 n,
        Real.log (k : ℝ) / (k : ℝ) ≤ 4 * (k : ℝ) ^ (-3 / 4 : ℝ) := fun k hk ↦ by
      have hk_pos : (0 : ℝ) < k := by
        exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hk).1
      have hl := Real.log_le_rpow_div (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) < 1 / 4)
      have hl4 : Real.log (k : ℝ) ≤ 4 * (k : ℝ) ^ (1 / 4 : ℝ) := by linarith
      calc Real.log (k : ℝ) / (k : ℝ)
          ≤ (4 * (k : ℝ) ^ (1 / 4 : ℝ)) / (k : ℝ) := by gcongr
        _ = 4 * ((k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
        _ = 4 * (k : ℝ) ^ (-3 / 4 : ℝ) := by
            rw [← Real.rpow_add hk_pos]; norm_num
    have hsum_le : ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / (k : ℝ) ≤
        16 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      calc ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / (k : ℝ)
          ≤ ∑ k ∈ Finset.Icc 2 n, 4 * (k : ℝ) ^ (-3 / 4 : ℝ) := Finset.sum_le_sum hlog_le
        _ ≤ ∑ k ∈ Finset.Icc 1 n, 4 * (k : ℝ) ^ (-3 / 4 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_left (by norm_num)) fun k _ _ ↦ by positivity
        _ = 4 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-3 / 4 : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ 4 * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_three_fourth_le n) (by norm_num)
        _ = 16 * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    calc (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / (k : ℝ)
        ≤ (Real.sqrt (n : ℝ))⁻¹ * (16 * (n : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = 16 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 4 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le]; ring
      _ = 16 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hn_pos, show -(1 / 2 : ℝ) + 1 / 4 = -(1 / 4 : ℝ) by norm_num]

end BiasHelpers

/-! ### 3. Asymptotic Normality of `Ŵ_n` (`\eqref{eq:anWn}`) -/

section CostCLT

private lemma sum_Icc_eq_sum_range_add_one {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ j ∈ Finset.range n, f (j + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), Finset.sum_range_succ, ih]

/-- **Asymptotic normality `\eqref{eq:anWn}` under sharp `L²` cost integrability**:
`√n (Ŵ_n - W_ε(μ, ν)) → N(0, σ_ε²)` in distribution under `α = 0`, `0 < β < 1/2`, `0 < γ`,
`0 ≤ c`, `c(·, y_j) ∈ L²(μ)`, `0 < orthLambdaMin G_*`, `1/2 < orthLambdaMin Γ_*`, and
`V₀ ∈ L²(μProb)`. -/
theorem tendstoInDistribution_sqrt_mul_sgnW_sub_of_memLp_two {X Ω Ω' : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] [MeasurableSpace Ω'] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ}
    (hε : 0 < ε) (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X)
    [IsProbabilityMeasure μ] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hγ : 0 < γ) (hc_nonneg : ∀ x j, 0 ≤ c x j)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_L2 : ∀ j, MemLp (fun x ↦ c x j) 2 μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_L2 : MemLp V₀ 2 μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hΓ_gt : 1 / 2 < orthLambdaMin
      (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (asympVarW c ε μ ν vStar)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ)) *
        (sgnW c ε ν Xseq V₀ 0 γ β n ω - primalOTCost c ε μ ν))
      atTop Z (fun _ ↦ μProb) P' := by
  have hJ : 0 < J := by
    by_contra h0
    have : IsEmpty (Fin J) := ⟨fun j ↦ h0 (Nat.pos_of_ne_zero fun hz ↦ by subst hz; exact j.elim0)⟩
    simp at hν_sum
  have hc_int : ∀ j, Integrable (fun x ↦ c x j) μ := fun j ↦ (hc_L2 j).integrable one_le_two
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_L2 j).aestronglyMeasurable
  have hot : primalOTCost c ε μ ν = -HEps c ε μ ν vStar :=
    primalOTCost_eq_neg_HEps_minimizer c hε μ hν hν_sum hc_nonneg hc_int hvStar_min
  let g0 : X → ℝ := fun x ↦ HEps c ε μ ν vStar - hEps c ε ν x vStar
  have hg0_meas : Measurable g0 :=
    measurable_const.sub (measurable_hEps_comp c ε ν hc_meas measurable_id measurable_const)
  have hg0_mem : MemLp g0 2 μ :=
    (memLp_const _).sub (memLp_two_hEps hJ c hε μ hν hc_L2 vStar)
  have hg0_int : Integrable g0 μ := hg0_mem.integrable one_le_two
  have hg0_mean : ∫ x, g0 x ∂μ = 0 := by
    dsimp only [g0]
    rw [integral_sub (integrable_const _) (integrable_hEps hJ c hε μ hν hc_int vStar),
      integral_const, probReal_univ, smul_eq_mul, one_mul, ← HEps_def c ε μ ν vStar, sub_self]
  have hg0_sq_int : Integrable (fun x ↦ g0 x ^ 2) μ := hg0_mem.integrable_sq
  have hg0_var : ∫ x, g0 x ^ 2 ∂μ = (asympVarW c ε μ ν vStar : ℝ) := by
    rw [asympVarW_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [g0]; ring
  have hcont_H : Continuous (HEps c ε μ ν) := continuous_iff_continuousAt.mpr fun v ↦
    (hasGradientAt_HEps c hε μ hν hν_sum hc_int v).hasFDerivAt.differentiableAt.continuousAt
  have hF_meas : Measurable (Function.uncurry fun x (v : EuclideanSpace ℝ (Fin J)) ↦
      HEps c ε μ ν v - hEps c ε ν x v) :=
    (hcont_H.measurable.comp measurable_snd).sub
      (measurable_hEps_comp c ε ν hc_meas measurable_fst measurable_snd)
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin J) := fun k ω ↦ sgnV c ε ν Xseq V₀ 0 γ β k ω
  have hV_mem : ∀ k, MemLp (V k) 2 μProb := fun k ↦
    memLp_two_sgnV c ε μProb hν hν_sum Xseq V₀ 0 hγ.le β hc_meas hX_meas hV0_meas hV0_L2 k
  have hV_adp : ∀ k, Measurable[ℱ k] (V k) :=
    adapted_sgnV c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas
  have hV_sadp : ∀ k, StronglyMeasurable[ℱ k] (V k) :=
    stronglyAdapted_sgnV c ε ν Xseq V₀ 0 γ β hc_meas hX_meas hV0_meas
  have hg0X_mem : ∀ j, MemLp (fun ω ↦ g0 (Xseq (j + 1) ω)) 2 μProb := fun j ↦ by
    have hXamb : Measurable (Xseq (j + 1)) := (hX_meas j).mono (ℱ.le (j + 1)) le_rfl
    exact (memLp_map_measure_iff hg0_meas.stronglyMeasurable.aestronglyMeasurable
      hXamb.aemeasurable).mp (by rwa [hX_law j])
  let ξ₀ : ℕ → ℕ → Ω → ℝ := fun n j ω ↦
    if n = 0 then 0 else (Real.sqrt (n : ℝ))⁻¹ * g0 (Xseq (j + 1) ω)
  let ξ₁ : ℕ → ℕ → Ω → ℝ := fun n j ω ↦
    if n = 0 then 0 else (Real.sqrt (n : ℝ))⁻¹ *
      ((HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) - g0 (Xseq (j + 1) ω))
  let bias : ℕ → Ω → ℝ := fun n ω ↦
    if n = 0 then 0 else -((Real.sqrt (n : ℝ))⁻¹ *
      ∑ j ∈ Finset.range n, (HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar))
  have hξ₀_mda : IsMartingaleDiffArray ξ₀ (fun _ ↦ ℱ) id (fun _ ↦ μProb) := by
    rw [isMartingaleDiffArray_iff]
    intro n j _
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : ξ₀ 0 j = 0 := funext fun _ ↦ by simp [ξ₀]
      rw [h0]
      exact ⟨stronglyMeasurable_const, MemLp.zero, integrable_zero _ _ _, by rw [condExp_zero]⟩
    · have hsm : StronglyMeasurable[ℱ (j + 1)] (ξ₀ n j) := by
        have hx : StronglyMeasurable[ℱ (j + 1)] (fun ω ↦ g0 (Xseq (j + 1) ω)) :=
          (hg0_meas.comp (hX_meas j)).stronglyMeasurable
        simpa only [ξ₀, hn0, ↓reduceIte] using hx.const_mul (Real.sqrt (n : ℝ))⁻¹
      have hmem : MemLp (ξ₀ n j) 2 μProb := by
        simpa only [ξ₀, hn0, ↓reduceIte] using (hg0X_mem j).const_mul (Real.sqrt (n : ℝ))⁻¹
      have hint := hmem.integrable one_le_two
      have hcond : μProb[ξ₀ n j | ℱ j] =ᵐ[μProb] 0 := by
        have hXamb : Measurable (Xseq (j + 1)) := (hX_meas j).mono (ℱ.le (j + 1)) le_rfl
        have hcf := condExp_comp_of_indep (ℱ.le j) hXamb (hX_law j) (hX_indep j)
          (measurable_const : Measurable[ℱ j] (fun _ : Ω ↦ vStar)) hF_meas
          (by simpa [g0] using (hg0X_mem j).integrable one_le_two)
        have hce : μProb[fun ω ↦ g0 (Xseq (j + 1) ω) | ℱ j] =ᵐ[μProb] 0 := by
          filter_upwards [hcf] with ω hω
          change μProb[fun ω' ↦ HEps c ε μ ν vStar - hEps c ε ν (Xseq (j + 1) ω') vStar | ℱ j] ω = 0
          rw [hω]
          exact hg0_mean
        have hsmul := condExp_smul (μ := μProb) ((Real.sqrt (n : ℝ))⁻¹)
          (fun ω ↦ g0 (Xseq (j + 1) ω)) (ℱ j)
        filter_upwards [hsmul, hce] with ω h1 h2
        have hfeq : ξ₀ n j = ((Real.sqrt (n : ℝ))⁻¹) • fun ω ↦ g0 (Xseq (j + 1) ω) := by
          ext ω'; simp [ξ₀, hn0]
        rw [hfeq]
        change (μProb[((Real.sqrt (n : ℝ))⁻¹) • fun ω' ↦ g0 (Xseq (j + 1) ω') | ℱ j]) ω = 0
        rw [h1]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 ⊢
        rw [h2, mul_zero]
      exact ⟨hsm, hmem, hint, hcond⟩
  have hξ₀_quad : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ μProb.real {ω | η ≤
      |rowPredictableQuadVar ξ₀ (fun _ ↦ ℱ) id (fun _ ↦ μProb) n ω -
        ((asympVarW c ε μ ν vStar : ℝ≥0) : ℝ)|}) atTop (𝓝 0) := by
    intro η hη
    have hV_eq : ∀ n : ℕ, 1 ≤ n →
        rowPredictableQuadVar ξ₀ (fun _ ↦ ℱ) id (fun _ ↦ μProb) n =ᵐ[μProb]
          fun _ ↦ (asympVarW c ε μ ν vStar : ℝ) := fun n hn1 ↦ by
      have hn0 : n ≠ 0 := by omega
      let G2 : X → EuclideanSpace ℝ (Fin J) → ℝ := fun x _ ↦ g0 x ^ 2
      have hG2_meas : Measurable (Function.uncurry G2) :=
        (hg0_meas.pow_const 2).comp measurable_fst
      have hterm : ∀ j : Fin n, ∀ᵐ ω ∂μProb,
          (μProb[fun ω' ↦ ξ₀ n j.1 ω' ^ 2 | ℱ j.1]) ω =
            (n : ℝ)⁻¹ * (asympVarW c ε μ ν vStar : ℝ) := fun j ↦ by
        have hXamb : Measurable (Xseq (j.1 + 1)) := (hX_meas j.1).mono (ℱ.le (j.1 + 1)) le_rfl
        have hsq_int : Integrable (fun ω' ↦ g0 (Xseq (j.1 + 1) ω') ^ 2) μProb :=
          (hg0X_mem j.1).integrable_sq
        have hcf := condExp_comp_of_indep (ℱ.le j.1) hXamb (hX_law j.1) (hX_indep j.1)
          (measurable_const : Measurable[ℱ j.1] (fun _ : Ω ↦ vStar)) hG2_meas hsq_int
        have hsmul := condExp_smul (μ := μProb) ((n : ℝ)⁻¹)
          (fun ω' ↦ g0 (Xseq (j.1 + 1) ω') ^ 2) (ℱ j.1)
        have hfun_eq : (fun ω' ↦ ξ₀ n j.1 ω' ^ 2) =
            ((n : ℝ)⁻¹) • fun ω' ↦ g0 (Xseq (j.1 + 1) ω') ^ 2 := by
          ext ω'
          simp only [ξ₀, hn0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
            Real.sq_sqrt (Nat.cast_nonneg n)]
        filter_upwards [hcf, hsmul] with ω h1 h2
        rw [hfun_eq, h2]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [h1]
        simp only [G2, hg0_var]
      filter_upwards [ae_all_iff.mpr hterm] with ω hω
      rw [rowPredictableQuadVar_def]
      calc ∑ j ∈ Finset.range (id n), (μProb[fun ω' ↦ ξ₀ n j ω' ^ 2 | ℱ j]) ω
          = ∑ _j ∈ Finset.range n, ((n : ℝ)⁻¹ * (asympVarW c ε μ ν vStar : ℝ)) :=
            Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
        _ = (n : ℝ) * ((n : ℝ)⁻¹ * (asympVarW c ε μ ν vStar : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (asympVarW c ε μ ν vStar : ℝ) := by
            have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
            field_simp [hn_ne]
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have h0 : μProb.real {ω | η ≤
        |rowPredictableQuadVar ξ₀ (fun _ ↦ ℱ) id (fun _ ↦ μProb) n ω -
          ((asympVarW c ε μ ν vStar : ℝ≥0) : ℝ)|} = 0 := by
      have hm0 : μProb {ω | η ≤
          |rowPredictableQuadVar ξ₀ (fun _ ↦ ℱ) id (fun _ ↦ μProb) n ω -
            ((asympVarW c ε μ ν vStar : ℝ≥0) : ℝ)|} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hV_eq n hn] with ω hω
        simp [hω, not_le_of_gt hη]
      simp [Measure.real, hm0]
    exact h0.symm
  have hξ₀_lind : IsUncondLindebergArray ξ₀ id (fun _ ↦ μProb) := by
    rw [isUncondLindebergArray_iff]
    intro δ hδ
    let F : ℕ → X → ℝ := fun n x ↦
      {x | δ * Real.sqrt (n : ℝ) < |g0 x|}.indicator (fun y ↦ g0 y ^ 2) x
    have hF_meas : ∀ n, Measurable (F n) := fun n ↦
      (hg0_meas.pow_const 2).indicator
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp hg0_meas))
    have hF_lim : ∀ x : X, Tendsto (fun n ↦ F n x) atTop (𝓝 0) := fun x ↦ by
      have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (b ^ 2), fun n hn ↦ by
          by_cases hb : b ≤ 0
          · exact hb.trans (Real.sqrt_nonneg _)
          · exact Real.le_sqrt_of_sq_le
              ((Nat.le_ceil (b ^ 2)).trans (Nat.cast_le.mpr hn))⟩
      have ht1 : Tendsto (fun n : ℕ ↦ δ * Real.sqrt (n : ℝ)) atTop atTop :=
        tendsto_const_nhds.pos_mul_atTop hδ hsqrt_atTop
      refine tendsto_const_nhds.congr' ((ht1.eventually_ge_atTop |g0 x|).mono fun n hn ↦ ?_)
      simp [F, not_lt.mpr hn]
    have hdct : Tendsto (fun n : ℕ ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun x ↦ g0 x ^ 2)
        (fun n ↦ (hF_meas n).stronglyMeasurable.aestronglyMeasurable) hg0_sq_int
        (fun n ↦ ae_of_all _ fun x ↦ by
          dsimp only [F]
          by_cases hx : δ * Real.sqrt (n : ℝ) < |g0 x|
          · simp [hx, Real.norm_eq_abs]
          · simp [hx, sq_nonneg _])
        (ae_of_all _ hF_lim)
    rw [integral_zero] at hdct
    refine hdct.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hterm : ∀ j : ℕ,
        ∫ ω in {ω | δ < |ξ₀ n j ω|}, ξ₀ n j ω ^ 2 ∂μProb = (n : ℝ)⁻¹ * ∫ x, F n x ∂μ := fun j ↦ by
      have hXamb : Measurable (Xseq (j + 1)) := (hX_meas j).mono (ℱ.le (j + 1)) le_rfl
      have hset_eq : {ω : Ω | δ < |ξ₀ n j ω|} =
          (Xseq (j + 1)) ⁻¹' {x : X | δ * Real.sqrt (n : ℝ) < |g0 x|} := by
        ext ω
        simp only [ξ₀, hn0, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_preimage, abs_mul,
          abs_of_pos (inv_pos.mpr hsqrt_pos)]
        rw [inv_mul_eq_div, lt_div_iff₀ hsqrt_pos]
      have hfn_eq : (fun ω ↦ ξ₀ n j ω ^ 2) = fun ω ↦ (n : ℝ)⁻¹ * (g0 (Xseq (j + 1) ω) ^ 2) := by
        ext ω
        simp only [ξ₀, hn0, ↓reduceIte, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
      have hset_meas : MeasurableSet
          (Xseq (j + 1) ⁻¹' {x : X | δ * Real.sqrt (n : ℝ) < |g0 x|}) :=
        hXamb (measurableSet_lt measurable_const
          (show Measurable (fun x ↦ |g0 x|) from continuous_abs.measurable.comp hg0_meas))
      have hind : ∫ ω in Xseq (j + 1) ⁻¹' {x : X | δ * Real.sqrt (n : ℝ) < |g0 x|},
            g0 (Xseq (j + 1) ω) ^ 2 ∂μProb =
          ∫ ω, (Xseq (j + 1) ⁻¹' {x : X | δ * Real.sqrt (n : ℝ) < |g0 x|}).indicator
            (fun ω ↦ g0 (Xseq (j + 1) ω) ^ 2) ω ∂μProb :=
        (integral_indicator hset_meas).symm
      rw [hset_eq, hfn_eq, integral_const_mul, hind]
      have hcomp_eq : (Xseq (j + 1) ⁻¹' {x | δ * Real.sqrt (n : ℝ) < |g0 x|}).indicator
          (fun ω ↦ g0 (Xseq (j + 1) ω) ^ 2) = fun ω ↦ F n (Xseq (j + 1) ω) := by
        ext ω
        by_cases hω : δ * Real.sqrt (n : ℝ) < |g0 (Xseq (j + 1) ω)| <;> simp [F, hω]
      rw [hcomp_eq]
      have hm := integral_map (μ := μProb) hXamb.aemeasurable
        (hF_meas n).stronglyMeasurable.aestronglyMeasurable
      have hm' : ∫ x, F n x ∂Measure.map (Xseq (j + 1)) μProb =
          ∫ ω, F n (Xseq (j + 1) ω) ∂μProb := hm
      rw [hX_law j] at hm'
      rw [hm']
    dsimp only [id_eq]
    symm
    calc ∑ j ∈ Finset.range n, ∫ ω in {ω | δ < |ξ₀ n j ω|}, ξ₀ n j ω ^ 2 ∂μProb
        = ∑ _j ∈ Finset.range n, ((n : ℝ)⁻¹ * ∫ x, F n x ∂μ) :=
          Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = (n : ℝ) * ((n : ℝ)⁻¹ * ∫ x, F n x ∂μ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∫ x, F n x ∂μ := by field_simp [hn_pos.ne']
  have hM0_clt : TendstoInDistribution (fun (n : ℕ) ω ↦ ∑ j ∈ Finset.range n, ξ₀ n j ω)
      atTop Z (fun _ ↦ μProb) P' := by
    simpa only [id_eq] using
      hξ₀_mda.tendstoInDistribution_sum_of_uncondLindeberg hξ₀_quad hξ₀_lind hZ
  have hξ₁_mda : IsMartingaleDiffArray ξ₁ (fun _ ↦ ℱ) id (fun _ ↦ μProb) := by
    rw [isMartingaleDiffArray_iff]
    intro n j _
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : ξ₁ 0 j = 0 := funext fun _ ↦ by simp [ξ₁]
      rw [h0]
      exact ⟨stronglyMeasurable_const, MemLp.zero, integrable_zero _ _ _, by rw [condExp_zero]⟩
    · have hH_v_meas : Measurable[ℱ j] (fun ω ↦ HEps c ε μ ν (V j ω)) :=
        hcont_H.measurable.comp (hV_adp j)
      have hh_xv_meas : Measurable[ℱ (j + 1)] (fun ω ↦ hEps c ε ν (Xseq (j + 1) ω) (V j ω)) :=
        measurable_hEps_comp c ε ν hc_meas (hX_meas j)
          ((hV_adp j).mono (ℱ.mono j.le_succ) le_rfl)
      have hg0_meas_j : Measurable[ℱ (j + 1)] (fun ω ↦ g0 (Xseq (j + 1) ω)) :=
        hg0_meas.comp (hX_meas j)
      have hsm : StronglyMeasurable[ℱ (j + 1)] (ξ₁ n j) := by
        have hdiff : Measurable[ℱ (j + 1)] (fun ω ↦
            (HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) -
              g0 (Xseq (j + 1) ω)) :=
          ((hH_v_meas.mono (ℱ.mono j.le_succ) le_rfl).sub hh_xv_meas).sub hg0_meas_j
        simpa only [ξ₁, hn0, ↓reduceIte] using
          (hdiff.stronglyMeasurable).const_mul (Real.sqrt (n : ℝ))⁻¹
      have hpt_bd : ∀ ω, ‖ξ₁ n j ω‖ ≤
          4 * (Real.sqrt (n : ℝ))⁻¹ * ‖V j ω - vStar‖ := fun ω ↦ by
        simp only [ξ₁, hn0, ↓reduceIte, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have h1 := abs_HEps_sub_le c hε μ hν hν_sum hc_int vStar (V j ω)
        have h2 := abs_hEps_sub_le hJ c hε hν hν_sum (Xseq (j + 1) ω) vStar (V j ω)
        have htri : |(HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) -
            g0 (Xseq (j + 1) ω)| ≤
            |HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar| +
              |hEps c ε ν (Xseq (j + 1) ω) (V j ω) - hEps c ε ν (Xseq (j + 1) ω) vStar| := by
          dsimp only [g0]
          calc |(HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) -
                  (HEps c ε μ ν vStar - hEps c ε ν (Xseq (j + 1) ω) vStar)|
              = |(HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar) -
                  (hEps c ε ν (Xseq (j + 1) ω) (V j ω) - hEps c ε ν (Xseq (j + 1) ω) vStar)| := by
                congr 1; ring
            _ ≤ _ := abs_sub _ _
        calc (Real.sqrt (n : ℝ))⁻¹ *
                |(HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) -
                  g0 (Xseq (j + 1) ω)|
            ≤ (Real.sqrt (n : ℝ))⁻¹ * (4 * ‖V j ω - vStar‖) := by
              gcongr; linarith
          _ = 4 * (Real.sqrt (n : ℝ))⁻¹ * ‖V j ω - vStar‖ := by ring
      have hmem : MemLp (ξ₁ n j) 2 μProb := by
        have hbd_mem : MemLp (fun ω ↦ 4 * (Real.sqrt (n : ℝ))⁻¹ * ‖V j ω - vStar‖) 2 μProb :=
          ((hV_mem j).sub (memLp_const vStar)).norm.const_mul _
        refine hbd_mem.mono' ((hsm.mono (ℱ.le (j + 1))).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs]
        exact hpt_bd ω
      have hint := hmem.integrable one_le_two
      have hcond : μProb[ξ₁ n j | ℱ j] =ᵐ[μProb] 0 := by
        have hXamb : Measurable (Xseq (j + 1)) := (hX_meas j).mono (ℱ.le (j + 1)) le_rfl
        have hdiff_mem : MemLp (fun ω ↦
            HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) 2 μProb := by
          have hb_mem : MemLp (fun ω ↦
              |g0 (Xseq (j + 1) ω)| + 4 * ‖V j ω - vStar‖) 2 μProb :=
            (hg0X_mem j).abs.add (((hV_mem j).sub (memLp_const vStar)).norm.const_mul 4)
          have hm1 : Measurable (fun ω ↦
              HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) :=
            ((hH_v_meas.mono (ℱ.mono j.le_succ) le_rfl).sub hh_xv_meas).mono (ℱ.le (j + 1)) le_rfl
          refine hb_mem.mono' hm1.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
          have h1 := abs_HEps_sub_le c hε μ hν hν_sum hc_int vStar (V j ω)
          have h2 := abs_hEps_sub_le hJ c hε hν hν_sum (Xseq (j + 1) ω) vStar (V j ω)
          rw [Real.norm_eq_abs]
          have hsplit : HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω) =
              g0 (Xseq (j + 1) ω) + (HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar) -
                (hEps c ε ν (Xseq (j + 1) ω) (V j ω) - hEps c ε ν (Xseq (j + 1) ω) vStar) := by
            dsimp only [g0]; ring
          rw [hsplit]
          calc |g0 (Xseq (j + 1) ω) + (HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar) -
                  (hEps c ε ν (Xseq (j + 1) ω) (V j ω) - hEps c ε ν (Xseq (j + 1) ω) vStar)|
              ≤ |g0 (Xseq (j + 1) ω) + (HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar)| +
                  |hEps c ε ν (Xseq (j + 1) ω) (V j ω) - hEps c ε ν (Xseq (j + 1) ω) vStar| :=
                abs_sub _ _
            _ ≤ |g0 (Xseq (j + 1) ω)| + |HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar| +
                  |hEps c ε ν (Xseq (j + 1) ω) (V j ω) - hEps c ε ν (Xseq (j + 1) ω) vStar| := by
                gcongr; exact abs_add_le _ _
            _ ≤ |g0 (Xseq (j + 1) ω)| + 2 * ‖V j ω - vStar‖ + 2 * ‖V j ω - vStar‖ := by gcongr
            _ = _ := by ring
        have hcf_v := condExp_comp_of_indep (ℱ.le j) hXamb (hX_law j) (hX_indep j)
          (hV_adp j) hF_meas (hdiff_mem.integrable one_le_two)
        have hcf_0 := condExp_comp_of_indep (ℱ.le j) hXamb (hX_law j) (hX_indep j)
          (measurable_const : Measurable[ℱ j] (fun _ : Ω ↦ vStar)) hF_meas
          (by simpa [g0] using (hg0X_mem j).integrable one_le_two)
        have hsub_ce := condExp_sub (hdiff_mem.integrable one_le_two)
          ((hg0X_mem j).integrable one_le_two) (ℱ j)
        have hsmul_ce := condExp_smul (μ := μProb) ((Real.sqrt (n : ℝ))⁻¹)
          (fun ω ↦ (HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) -
            g0 (Xseq (j + 1) ω)) (ℱ j)
        have hv_zero : ∀ v : EuclideanSpace ℝ (Fin J),
            ∫ x, (HEps c ε μ ν v - hEps c ε ν x v) ∂μ = 0 := fun v ↦ by
          rw [integral_sub (integrable_const _) (integrable_hEps hJ c hε μ hν hc_int v),
            integral_const, probReal_univ, smul_eq_mul, one_mul, ← HEps_def c ε μ ν v, sub_self]
        filter_upwards [hsmul_ce, hsub_ce, hcf_v, hcf_0] with ω hsm1 hsb1 hv0 h00
        have hfeq : ξ₁ n j = ((Real.sqrt (n : ℝ))⁻¹) • fun ω' ↦
            (HEps c ε μ ν (V j ω') - hEps c ε ν (Xseq (j + 1) ω') (V j ω')) -
              g0 (Xseq (j + 1) ω') := by
          ext ω'; simp [ξ₁, hn0]
        rw [hfeq]
        change (μProb[((Real.sqrt (n : ℝ))⁻¹) • fun ω' ↦
          (HEps c ε μ ν (V j ω') - hEps c ε ν (Xseq (j + 1) ω') (V j ω')) -
            g0 (Xseq (j + 1) ω') | ℱ j]) ω = 0
        rw [hsm1]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at hsb1 hv0 h00 ⊢
        change (Real.sqrt (n : ℝ))⁻¹ *
          (μProb[(fun ω' ↦ HEps c ε μ ν (V j ω') - hEps c ε ν (Xseq (j + 1) ω') (V j ω')) -
            fun ω' ↦ g0 (Xseq (j + 1) ω') | ℱ j] ω) = 0
        rw [hsb1]
        change (Real.sqrt (n : ℝ))⁻¹ *
          (μProb[fun ω' ↦ HEps c ε μ ν (V j ω') - hEps c ε ν (Xseq (j + 1) ω') (V j ω') | ℱ j] ω -
            μProb[fun ω' ↦ g0 (Xseq (j + 1) ω') | ℱ j] ω) = 0
        rw [hv0, h00, hv_zero (V j ω), hg0_mean, sub_zero, mul_zero]
      exact ⟨hsm, hmem, hint, hcond⟩
  have hξ₁_quad : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦
      μProb.real {ω | δ ≤ rowPredictableQuadVar ξ₁ (fun _ ↦ ℱ) id (fun _ ↦ μProb) n ω})
      atTop (𝓝 0) := by
    intro δ hδ
    have hV_ae := ae_tendsto_sgnV c hε μProb μ hν hν_sum Xseq V₀ le_rfl hβ0.le
      (by linarith : 0 + β < 1 / 2) hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas
      (hV0_L2.integrable one_le_two) hV0_orth hvStar_orth hvStar_min
    have hces_ae : ∀ᵐ ω ∂μProb, Tendsto (fun n : ℕ ↦
        (16 : ℝ) * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖V j ω - vStar‖ ^ 2)) atTop (𝓝 0) := by
      filter_upwards [hV_ae] with ω hV_ω
      have hsq_lim : Tendsto (fun j : ℕ ↦ ‖V j ω - vStar‖ ^ 2) atTop (𝓝 0) := by
        have ht : Tendsto (fun j : ℕ ↦ ‖V j ω - vStar‖) atTop (𝓝 0) := by
          simpa only [sub_self, norm_zero] using
            (hV_ω.sub (tendsto_const_nhds (x := vStar))).norm
        simpa using ht.pow 2
      have hreg := Filter.IsRegularMatrix.tendsto_toeplitzTransform
        (W := Filter.cesaroKernel) hsq_lim
      have hces := (hreg.const_mul 16).congr fun n ↦ by
        rw [Filter.toeplitzTransform_cesaroKernel, smul_eq_mul]
      simpa only [mul_zero] using hces
    have hquad_le : ∀ n : ℕ, ∀ᵐ ω ∂μProb,
        rowPredictableQuadVar ξ₁ (fun _ ↦ ℱ) id (fun _ ↦ μProb) n ω ≤
          16 * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖V j ω - vStar‖ ^ 2) := fun n ↦ by
      by_cases hn0 : n = 0
      · subst hn0; exact ae_of_all _ fun ω ↦ by simp [rowPredictableQuadVar_def]
      have hterm : ∀ j : Fin n, ∀ᵐ ω ∂μProb,
          (μProb[fun ω' ↦ ξ₁ n j.1 ω' ^ 2 | ℱ j.1]) ω ≤
            16 * (n : ℝ)⁻¹ * ‖V j.1 ω - vStar‖ ^ 2 := fun j ↦ by
        have hsq_int : Integrable (fun ω' ↦ ξ₁ n j.1 ω' ^ 2) μProb :=
          (hξ₁_mda.memLp n j.2).integrable_sq
        have hbd_int : Integrable (fun ω' ↦ 16 * (n : ℝ)⁻¹ * ‖V j.1 ω' - vStar‖ ^ 2) μProb :=
          ((hV_mem j.1).sub (memLp_const vStar)).norm.integrable_sq.const_mul _
        have hpt : ∀ ω', ξ₁ n j.1 ω' ^ 2 ≤ 16 * (n : ℝ)⁻¹ * ‖V j.1 ω' - vStar‖ ^ 2 := fun ω' ↦ by
          have h1 := abs_HEps_sub_le c hε μ hν hν_sum hc_int vStar (V j.1 ω')
          have h2 := abs_hEps_sub_le hJ c hε hν hν_sum (Xseq (j.1 + 1) ω') vStar (V j.1 ω')
          have hdiff : |(HEps c ε μ ν (V j.1 ω') - hEps c ε ν (Xseq (j.1 + 1) ω') (V j.1 ω')) -
              g0 (Xseq (j.1 + 1) ω')| ≤ 4 * ‖V j.1 ω' - vStar‖ := by
            dsimp only [g0]
            calc |(HEps c ε μ ν (V j.1 ω') - hEps c ε ν (Xseq (j.1 + 1) ω') (V j.1 ω')) -
                    (HEps c ε μ ν vStar - hEps c ε ν (Xseq (j.1 + 1) ω') vStar)|
                = |(HEps c ε μ ν (V j.1 ω') - HEps c ε μ ν vStar) -
                    (hEps c ε ν (Xseq (j.1 + 1) ω') (V j.1 ω') -
                      hEps c ε ν (Xseq (j.1 + 1) ω') vStar)| := by congr 1; ring
              _ ≤ |HEps c ε μ ν (V j.1 ω') - HEps c ε μ ν vStar| +
                    |hEps c ε ν (Xseq (j.1 + 1) ω') (V j.1 ω') -
                      hEps c ε ν (Xseq (j.1 + 1) ω') vStar| := abs_sub _ _
              _ ≤ 4 * ‖V j.1 ω' - vStar‖ := by linarith
          have hsq' := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          rw [sq_abs] at hsq'
          simp only [ξ₁, hn0, ↓reduceIte, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
          calc (n : ℝ)⁻¹ *
                  ((HEps c ε μ ν (V j.1 ω') - hEps c ε ν (Xseq (j.1 + 1) ω') (V j.1 ω')) -
                    g0 (Xseq (j.1 + 1) ω')) ^ 2
              ≤ (n : ℝ)⁻¹ * (4 * ‖V j.1 ω' - vStar‖) ^ 2 := by gcongr
            _ = 16 * (n : ℝ)⁻¹ * ‖V j.1 ω' - vStar‖ ^ 2 := by ring
        have hmono := condExp_mono (m := ℱ j.1) hsq_int hbd_int (ae_of_all _ hpt)
        have hsm : StronglyMeasurable[ℱ j.1]
            (fun ω' ↦ 16 * (n : ℝ)⁻¹ * ‖V j.1 ω' - vStar‖ ^ 2) :=
          (((hV_sadp j.1).sub stronglyMeasurable_const).norm.pow 2).const_mul _
        have hself := condExp_of_stronglyMeasurable (ℱ.le j.1) hsm hbd_int
        filter_upwards [hmono] with ω hω
        rwa [hself] at hω
      filter_upwards [ae_all_iff.mpr hterm] with ω hω
      rw [rowPredictableQuadVar_def]
      calc ∑ j ∈ Finset.range (id n), (μProb[fun ω' ↦ ξ₁ n j ω' ^ 2 | ℱ j]) ω
          ≤ ∑ j ∈ Finset.range n, (16 * (n : ℝ)⁻¹ * ‖V j ω - vStar‖ ^ 2) :=
            Finset.sum_le_sum fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
        _ = 16 * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖V j ω - vStar‖ ^ 2) := by
            simp_rw [← Finset.mul_sum]; ring
    have hces_prob : Tendsto (fun n : ℕ ↦
        μProb.real {ω | δ ≤ 16 * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖V j ω - vStar‖ ^ 2)})
        atTop (𝓝 0) := by
      have hmeas_ces : ∀ n : ℕ, AEMeasurable (fun ω ↦
          16 * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖V j ω - vStar‖ ^ 2)) μProb := fun n ↦
        ((Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          (((hV_sadp j).mono (ℱ.le j)).sub (stronglyMeasurable_const (b := vStar))).norm.pow
            2).const_mul ((n : ℝ)⁻¹)).const_mul 16 |>.aestronglyMeasurable.aemeasurable
      have ht := tendsto_measureReal_dist_ge_of_tendsto_ae hmeas_ces hces_ae hδ
      refine ht.congr fun n ↦ ?_
      congr 1; ext ω
      have hnn : 0 ≤ 16 * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ‖V j ω - vStar‖ ^ 2) :=
        mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hces_prob
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae ((hquad_le n).mono fun _ hω hδle ↦ hδle.trans hω))
  have hR1_prob := hξ₁_mda.tendsto_measureReal_abs_sum_ge_zero hξ₁_quad
  have hR1_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range n, ξ₁ n j ω) μProb :=
    fun n ↦ (Finset.aemeasurable_fun_sum _ fun j hj ↦
      (hξ₁_mda.memLp n (Finset.mem_range.mp hj)).aemeasurable)
  have hbias_meas : ∀ n : ℕ, AEMeasurable (bias n) μProb := fun n ↦ by
    by_cases hn0 : n = 0
    · subst hn0; have : bias 0 = 0 := funext fun _ ↦ by simp [bias]
      rw [this]; exact aemeasurable_const
    · have hsum_sm : StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range n,
          (HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar)) :=
        Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
          ((hcont_H.measurable.comp ((hV_adp j).mono (ℱ.le j) le_rfl)).sub
            measurable_const).stronglyMeasurable
      have hsm' : StronglyMeasurable (fun ω ↦ -((Real.sqrt (n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar))) :=
        (hsum_sm.const_mul (Real.sqrt (n : ℝ))⁻¹).neg
      have hsm : StronglyMeasurable (bias n) := by
        simpa only [bias, hn0, ↓reduceIte] using hsm'
      exact hsm.aestronglyMeasurable.aemeasurable
  have hbias_ae : ∀ᵐ ω ∂μProb, Tendsto (fun n : ℕ ↦ bias n ω) atTop (𝓝 0) := by
    have hV_rate := ae_norm_sq_sgnV_sub_le_log_div_of_half_lt_gamma c hε μProb μ hν hν_sum
      Xseq V₀ hβ0 hβ1 hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas
      (hV0_L2.integrable one_le_two) hV0_orth hvStar_orth hvStar_min hGpos hΓ_gt
    filter_upwards [hV_rate] with ω ⟨C, hC0, hC⟩
    have hbias_nn : ∀ n : ℕ, 0 ≤ -bias n ω := fun n ↦ by
      by_cases hn0 : n = 0
      · subst hn0; simp [bias]
      · simp only [bias, hn0, ↓reduceIte, neg_neg]
        exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hvStar_min (Set.mem_univ _)))
    let A₀ : ℝ := (2 * ε)⁻¹ * (‖V 0 ω - vStar‖ ^ 2 + ‖V 1 ω - vStar‖ ^ 2)
    have htop0 : Tendsto (fun n : ℕ ↦
        (Real.sqrt (n : ℝ))⁻¹ * A₀ + (2 * ε)⁻¹ * C *
          ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / (k : ℝ)))
        atTop (𝓝 0) := by
      have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (b ^ 2), fun n hn ↦ by
          by_cases hb : b ≤ 0
          · exact hb.trans (Real.sqrt_nonneg _)
          · exact Real.le_sqrt_of_sq_le
              ((Nat.le_ceil (b ^ 2)).trans (Nat.cast_le.mpr hn))⟩
      have ht1 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * A₀) atTop (𝓝 0) := by
        have hi := (tendsto_inv_atTop_zero.comp hsqrt_atTop).mul_const A₀
        simpa [Function.comp_def, zero_mul] using hi
      have ht2 := tendsto_inv_sqrt_mul_sum_log_div_zero.const_mul ((2 * ε)⁻¹ * C)
      rw [mul_zero] at ht2
      simpa only [add_zero] using ht1.add ht2
    have hneg_lim : Tendsto (fun n : ℕ ↦ -bias n ω) atTop (𝓝 0) := by
      refine squeeze_zero hbias_nn (fun n ↦ ?_) htop0
      by_cases hn0 : n = 0
      · subst hn0; simp [bias]
      simp only [bias, hn0, ↓reduceIte, neg_neg]
      have hHEps_le : ∑ j ∈ Finset.range n, (HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar) ≤
          (2 * ε)⁻¹ * ∑ j ∈ Finset.range n, ‖V j ω - vStar‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ HEps_sub_min_le c hε μ hν hν_sum hc_int hvStar_min _
      have hnorm_sum : ∑ j ∈ Finset.range n, ‖V j ω - vStar‖ ^ 2 ≤
          (‖V 0 ω - vStar‖ ^ 2 + ‖V 1 ω - vStar‖ ^ 2) +
            C * ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / (k : ℝ) := by
        have hsplit_ge2 : ∑ j ∈ Finset.range n, ‖V j ω - vStar‖ ^ 2 ≤
            (‖V 0 ω - vStar‖ ^ 2 + ‖V 1 ω - vStar‖ ^ 2) +
              ∑ k ∈ Finset.Icc 2 n, ‖V k ω - vStar‖ ^ 2 := by
          have hsub : Finset.range n ⊆ insert 0 (insert 1 (Finset.Icc 2 n)) := fun j hj ↦ by
            rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_Icc]
            have hjn : j < n := Finset.mem_range.mp hj
            omega
          have h0_nmem : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 n) := by simp
          have h1_nmem : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ sq_nonneg _).trans_eq ?_
          rw [Finset.sum_insert h0_nmem, Finset.sum_insert h1_nmem, add_assoc]
        have hlog_sum : ∑ k ∈ Finset.Icc 2 n, ‖V k ω - vStar‖ ^ 2 ≤
            C * ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun k hk ↦ hC k (Finset.mem_Icc.mp hk).1
        linarith
      calc (Real.sqrt (n : ℝ))⁻¹ *
              ∑ j ∈ Finset.range n, (HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar)
          ≤ (Real.sqrt (n : ℝ))⁻¹ * ((2 * ε)⁻¹ * ∑ j ∈ Finset.range n, ‖V j ω - vStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hHEps_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ((2 * ε)⁻¹ * ((‖V 0 ω - vStar‖ ^ 2 + ‖V 1 ω - vStar‖ ^ 2) +
              C * ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / (k : ℝ))) := by gcongr
        _ = (Real.sqrt (n : ℝ))⁻¹ * A₀ + (2 * ε)⁻¹ * C *
              ((Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ Finset.Icc 2 n, Real.log (k : ℝ) / (k : ℝ)) := by
            dsimp only [A₀]; ring
    simpa only [neg_neg, neg_zero] using hneg_lim.neg
  have hbias_prob : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ μProb.real {ω | η ≤ ‖bias n ω‖}) atTop (𝓝 0) := fun η hη ↦ by
    simpa only [Real.dist_eq, sub_zero, Real.norm_eq_abs] using
      tendsto_measureReal_dist_ge_of_tendsto_ae hbias_meas hbias_ae hη
  have hadd1 := hM0_clt.add_of_tendstoInMeasure_zero hR1_meas fun η hη ↦ by
    simpa only [Real.norm_eq_abs, id_eq] using hR1_prob η hη
  have hadd2 := hadd1.add_of_tendstoInMeasure_zero hbias_meas hbias_prob
  have hW_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ (Real.sqrt (n : ℝ)) *
      (sgnW c ε ν Xseq V₀ 0 γ β n ω - primalOTCost c ε μ ν)) μProb := fun n ↦ by
    have hsm : StronglyMeasurable (fun ω ↦ (Real.sqrt (n : ℝ)) *
        (sgnW c ε ν Xseq V₀ 0 γ β n ω - primalOTCost c ε μ ν)) := by
      have hs : Measurable (fun ω ↦ ∑ k ∈ Finset.Icc 1 n,
          hEps c ε ν (Xseq k ω) (V (k - 1) ω)) := by
        refine Finset.measurable_sum _ fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hX_amb : Measurable (Xseq k) := by
          have := (hX_meas (k - 1)).mono (ℱ.le (k - 1 + 1)) le_rfl
          rwa [Nat.sub_add_cancel hk1] at this
        have hV_amb : Measurable (V (k - 1)) :=
          (hV_adp (k - 1)).mono (ℱ.le (k - 1)) le_rfl
        exact measurable_hEps_comp c ε ν hc_meas hX_amb hV_amb
      have hW_m : Measurable (fun ω ↦ sgnW c ε ν Xseq V₀ 0 γ β n ω) := by
        simp_rw [sgnW_def]
        exact ((hs.const_mul (n : ℝ)⁻¹).neg)
      exact ((hW_m.sub measurable_const).const_mul (Real.sqrt (n : ℝ))).stronglyMeasurable
    exact hsm.aestronglyMeasurable.aemeasurable
  refine hadd2.congr_ae_eventually_eq hW_meas (ae_of_all _ fun ω ↦ Eventually.of_forall fun n ↦ ?_)
  by_cases hn0 : n = 0
  · subst hn0; simp [ξ₀, ξ₁, bias]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hsqrt_sq : Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne'
  have hW_sum : sgnW c ε ν Xseq V₀ 0 γ β n ω - primalOTCost c ε μ ν =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
        (HEps c ε μ ν vStar - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) := by
    rw [sgnW_def, hot, sub_neg_eq_add, sum_Icc_eq_sum_range_add_one]
    have hconst : (n : ℝ)⁻¹ * ∑ _j ∈ Finset.range n, HEps c ε μ ν vStar = HEps c ε μ ν vStar := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hn_pos.ne', one_mul]
    calc -((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, hEps c ε ν (Xseq (j + 1) ω) (V j ω)) +
            HEps c ε μ ν vStar
        = (n : ℝ)⁻¹ * ∑ _j ∈ Finset.range n, HEps c ε μ ν vStar -
            (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, hEps c ε ν (Xseq (j + 1) ω) (V j ω) := by
          rw [hconst]; ring
      _ = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n,
            (HEps c ε μ ν vStar - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hdec : ∑ j ∈ Finset.range n, (HEps c ε μ ν vStar - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) =
      (∑ j ∈ Finset.range n, g0 (Xseq (j + 1) ω)) +
      (∑ j ∈ Finset.range n,
        ((HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) - g0 (Xseq (j + 1) ω))) -
      ∑ j ∈ Finset.range n, (HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [g0]; ring
  simp only [ξ₀, ξ₁, bias, hn0, ↓reduceIte, ← Finset.mul_sum]
  rw [hW_sum, hdec]
  have hinv_eq : Real.sqrt (n : ℝ) * (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ := by
    have hns : (n : ℝ)⁻¹ = (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
    rw [hns, ← mul_assoc, hsqrt_sq, one_mul]
  refine Eq.symm ?_
  calc (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, g0 (Xseq (j + 1) ω) +
          (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range n,
            ((HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) -
              g0 (Xseq (j + 1) ω)) +
          -((Real.sqrt (n : ℝ))⁻¹ *
              ∑ j ∈ Finset.range n, (HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar))
      = (Real.sqrt (n : ℝ))⁻¹ *
          ((∑ j ∈ Finset.range n, g0 (Xseq (j + 1) ω)) +
            (∑ j ∈ Finset.range n,
              ((HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) -
                g0 (Xseq (j + 1) ω))) -
            ∑ j ∈ Finset.range n, (HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar)) := by ring
    _ = Real.sqrt (n : ℝ) * ((n : ℝ)⁻¹ *
          ((∑ j ∈ Finset.range n, g0 (Xseq (j + 1) ω)) +
            (∑ j ∈ Finset.range n,
              ((HEps c ε μ ν (V j ω) - hEps c ε ν (Xseq (j + 1) ω) (V j ω)) -
                g0 (Xseq (j + 1) ω))) -
            ∑ j ∈ Finset.range n, (HEps c ε μ ν (V j ω) - HEps c ε μ ν vStar))) := by
        rw [← mul_assoc, hinv_eq]

/-- **Asymptotic normality `\eqref{eq:anWn}` under `\eqref{Integrabilitycost4}` and the repaired
keystone condition**: `√n (Ŵ_n - W_ε(μ, ν)) → N(0, σ_ε²)` in distribution. -/
theorem tendstoInDistribution_sqrt_mul_sgnW_sub {X Ω Ω' : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] [MeasurableSpace Ω'] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ}
    (hε : 0 < ε) (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X)
    [IsProbabilityMeasure μ] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hγ : 0 < γ) (hc_nonneg : ∀ x j, 0 ≤ c x j)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_L4 : ∀ j, Integrable (fun x ↦ c x j ^ 4) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_L2 : MemLp V₀ 2 μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hcond :
      let hJ : 0 < J := Nat.pos_of_ne_zero fun hz ↦ by subst hz; simp at hν_sum
      Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν ≤
        (1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (asympVarW c ε μ ν vStar)) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ)) *
        (sgnW c ε ν Xseq V₀ 0 γ β n ω - primalOTCost c ε μ ν))
      atTop Z (fun _ ↦ μProb) P' := by
  have hc_L2 : ∀ j, MemLp (fun x ↦ c x j) 2 μ := fun j ↦ by
    refine (memLp_two_iff_integrable_sq (hc_meas j).stronglyMeasurable.aestronglyMeasurable).mpr ?_
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hc_L4 j))
      ((hc_meas j).pow_const 2).stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h4 : c x j ^ 2 ≤ 1 + c x j ^ 4 := by
      have hsq : 0 ≤ (c x j ^ 2 - 1 / 2) ^ 2 := sq_nonneg _
      nlinarith
    simpa using h4
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hc_int : ∀ j, Integrable (fun x ↦ c x j) μ := fun j ↦ (hc_L2 j).integrable one_le_two
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_L2 j).aestronglyMeasurable
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min
  have hΓ_ge1 := one_le_orthLambdaMin_gammaMatrix_at_minimizer hJ2 c hε μ hν hν_sum hc_aem
    hgrad0 hGpos hcond
  exact tendstoInDistribution_sqrt_mul_sgnW_sub_of_memLp_two c hε μProb μ hν hν_sum Xseq V₀
    hβ0 hβ1 hγ hc_nonneg hc_meas hc_L2 hX_meas hX_law hX_indep hV0_meas hV0_L2 hV0_orth
    hvStar_orth hvStar_min hGpos (by linarith) hZ

end CostCLT

/-! ### 4. Combined Theorem `theo:anVn`, Lyapunov `\eqref{eq:Lyap}` & `\eqref{eq:stabcond}` -/

section CombinedTheorem

/-- **Combined Theorem `theo:anVn` under `1/2 < orthLambdaMin Γ_*` and `c(·, y_j) ∈ L²(μ)`**:
joint asymptotic normality `\eqref{eq:anVn}` and `\eqref{eq:anWn}`. -/
theorem sgn_asymptoticNormality_of_half_lt_gamma {X Ω Ω₁ Ω₂ : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω) [IsProbabilityMeasure μProb]
    (μ : Measure X) [IsProbabilityMeasure μ] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hγ : 0 < γ) (hc_nonneg : ∀ x j, 0 ≤ c x j)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_L2 : ∀ j, MemLp (fun x ↦ c x j) 2 μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_L2 : MemLp V₀ 2 μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hΓ_gt : 1 / 2 < orthLambdaMin
      (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)))
    {Y : Ω₁ → EuclideanSpace ℝ (Fin J)}
    (hY : HasLaw Y (multivariateGaussian 0
      (sgnAsympCov (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar))) P₁)
    {Z : Ω₂ → ℝ} (hZ : HasLaw Z (gaussianReal 0 (asympVarW c ε μ ν vStar)) P₂) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ)) •
        (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar))
      atTop Y (fun _ ↦ μProb) P₁ ∧
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ)) *
        (sgnW c ε ν Xseq V₀ 0 γ β n ω - primalOTCost c ε μ ν))
      atTop Z (fun _ ↦ μProb) P₂ :=
  ⟨tendstoInDistribution_sqrt_mul_sgnV_sub_of_half_lt_gamma c hε μProb μ hν hν_sum Xseq V₀ hβ0
    hβ1 hγ hc_meas (fun j ↦ (hc_L2 j).integrable one_le_two) hX_meas hX_law hX_indep hV0_meas
    (hV0_L2.integrable one_le_two) hV0_orth hvStar_orth hvStar_min hGpos hΓ_gt hY,
   tendstoInDistribution_sqrt_mul_sgnW_sub_of_memLp_two c hε μProb μ hν hν_sum Xseq V₀ hβ0 hβ1 hγ
    hc_nonneg hc_meas hc_L2 hX_meas hX_law hX_indep hV0_meas hV0_L2 hV0_orth hvStar_orth
    hvStar_min hGpos hΓ_gt hZ⟩

/-- **Combined Theorem `theo:anVn` (`\eqref{eq:anVn}` and `\eqref{eq:anWn}`) under
`\eqref{Integrabilitycost4}` and the repaired keystone condition**. -/
theorem sgn_asymptoticNormality {X Ω Ω₁ Ω₂ : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω) [IsProbabilityMeasure μProb]
    (μ : Measure X) [IsProbabilityMeasure μ] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j)
    (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) {γ β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hγ : 0 < γ) (hc_nonneg : ∀ x j, 0 ≤ c x j)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_L4 : ∀ j, Integrable (fun x ↦ c x j ^ 4) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_L2 : MemLp V₀ 2 μProb)
    (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hcond :
      let hJ : 0 < J := Nat.pos_of_ne_zero fun hz ↦ by subst hz; simp at hν_sum
      Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν ≤
        (1 + ε) * orthLambdaMin (hessHEps c ε μ ν vStar))
    {Y : Ω₁ → EuclideanSpace ℝ (Fin J)}
    (hY : HasLaw Y (multivariateGaussian 0
      (sgnAsympCov (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar))) P₁)
    {Z : Ω₂ → ℝ} (hZ : HasLaw Z (gaussianReal 0 (asympVarW c ε μ ν vStar)) P₂) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ)) •
        (sgnV c ε ν Xseq V₀ 0 γ β n ω - vStar))
      atTop Y (fun _ ↦ μProb) P₁ ∧
    TendstoInDistribution (fun (n : ℕ) ω ↦ (Real.sqrt (n : ℝ)) *
        (sgnW c ε ν Xseq V₀ 0 γ β n ω - primalOTCost c ε μ ν))
      atTop Z (fun _ ↦ μProb) P₂ := by
  have hc_L2 : ∀ j, MemLp (fun x ↦ c x j) 2 μ := fun j ↦ by
    refine (memLp_two_iff_integrable_sq (hc_meas j).stronglyMeasurable.aestronglyMeasurable).mpr ?_
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add (hc_L4 j))
      ((hc_meas j).pow_const 2).stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h4 : c x j ^ 2 ≤ 1 + c x j ^ 4 := by
      have hsq : 0 ≤ (c x j ^ 2 - 1 / 2) ^ 2 := sq_nonneg _
      nlinarith
    simpa using h4
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hc_int : ∀ j, Integrable (fun x ↦ c x j) μ := fun j ↦ (hc_L2 j).integrable one_le_two
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_L2 j).aestronglyMeasurable
  have hgrad0 : gradHEps c ε μ ν vStar = 0 :=
    gradHEps_eq_zero_of_isMinOn c hε μ hν hν_sum hc_int hvStar_min
  have hΓ_ge1 := one_le_orthLambdaMin_gammaMatrix_at_minimizer hJ2 c hε μ hν hν_sum hc_aem
    hgrad0 hGpos hcond
  exact sgn_asymptoticNormality_of_half_lt_gamma c hε μProb μ hν hν_sum Xseq V₀ hβ0 hβ1 hγ
    hc_nonneg hc_meas hc_L2 hX_meas hX_law hX_indep hV0_meas hV0_L2 hV0_orth hvStar_orth
    hvStar_min hGpos (by linarith) hY hZ

/-- **Lyapunov equation `\eqref{eq:Lyap}`** for the SGN asymptotic covariance `Σ_ε(v*)`. -/
theorem sgn_lyapunov_equation {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (_hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (vStar : EuclideanSpace ℝ (Fin J)) (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hΓ_gt : 1 / 2 < orthLambdaMin
      (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar))) :
    let G := gradCov c ε μ ν vStar
    let H := hessHEps c ε μ ν vStar
    let A := G.covariancePseudoInverse
    let Sig := sgnAsympCov G H
    ((1 / 2 : ℝ) • projJ J - A * H) * Sig + Sig * ((1 / 2 : ℝ) • projJ J - A * H)ᵀ =
      -(A * G * A) := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  exact lyapunov_sgnAsympCov (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
    (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar) hGpos
    (hessHEps_isHermitian c ε μ ν vStar) hΓ_gt

/-- **Stability condition `\eqref{eq:stabcond}`** for the SGN preconditioning matrix `G_*⁻`. -/
theorem sgn_stability_condition {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (_hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (vStar : EuclideanSpace ℝ (Fin J))
    (hΓ_ge : 1 / 2 ≤ orthLambdaMin
      (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar))) :
    (1 / 2 : ℝ) • projJ J ≤
      gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar) := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  exact half_projJ_le_gammaMatrix (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar).isHermitian
    (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar)
    (hessHEps_isHermitian c ε μ ν vStar) hΓ_ge

end CombinedTheorem

end Papers.arxiv_2107_05291
