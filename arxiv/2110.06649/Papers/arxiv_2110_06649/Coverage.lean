module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassel Al Homssi, Akram Al-Hourani,
   "Optimal Beamwidth and Altitude for Maximal Uplink Coverage in Satellite Networks",
   arXiv:2110.06649 (v1), https://arxiv.org/abs/2110.06649, DOI:
   https://doi.org/10.1109/LWC.2022.3143498. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.RectangleGreen.Basic
public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2110_06649.Channel
public import TauCeti.Probability.PointProcess.Poisson.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Average Interference, Coverage Probability, and Appendix Proofs

This module formalizes Section II.C (`\label{Sec_Model}`, Probability of Coverage) and both
appendices (`\label{Appendix_a}` and `\label{Appendix_b}`) of Al Homssi and Al-Hourani
(`arXiv:2110.06649v1`).

## Main declarations

- `avgInterference`: the average aggregate interference $\bar{I}$ (Equation (10)).
- `sinr`: the uplink signal-to-interference-and-noise ratio $\gamma$ (Appendix B).
- `excessGainThreshold`: the excess path-gain threshold for SINR exceedence (Appendix B).
- `coverageProb`: the uplink coverage probability $p_{\mathrm{c}}(\gamma_{\mathrm{o}})$
  (Equation (12)).
- `campbell_averageInterference_eq`: derivation of Equation (10) (Appendix A) from Campbell's
  theorem (`TauCeti.Probability.IsPoissonRandomMeasure.integral_shotNoise`) and product
  disintegration over the footprint $\varphi \in [0, \varphi_{\mathrm{m}}]$ and excess gain.
- `coverageProb_eq_integral_one_sub`: Appendix B derivation relating the integral form in
  Equation (12) and the complementary CDF form $\int_0^{\varphi_{\mathrm{m}}}
  (1 - F_\zeta(\cdot)) f_{\varphi_{\mathrm{o}}}(\varphi)\,\mathrm{d}\varphi$.
- `coverageProb_eq_expectation_survival`: Appendix B derivation of Equation (17) directly from
  integration against the conditional survival probability under `excessGainDbMeasure`.
- Continuity of $\bar{I}$ and $p_{\mathrm{c}}$ on compact intervals, bounds
  ($0 \le p_{\mathrm{c}} \le F_{\varphi_{\mathrm{o}}}(\varphi_{\mathrm{m}}) \le 1$), and
  antitonicity in the SINR threshold $\gamma_{\mathrm{o}}$.

## Source correspondence

- `SatelliteOptimizationUplink.tex`, `\label{Sec_Model}` (Equations (9)--(13)),
  `\label{Appendix_a}` (Average Interference Proof), and `\label{Appendix_b}`
  (Coverage Probability Proof, Equation (17)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_06649

open Real Set MeasureTheory ProbabilityTheory TauCeti.Probability

open scoped NNReal

/-! ### Average Aggregate Interference and Appendix A (Equations 9--10) -/

/-- The average aggregate interference $\bar{I}$ at the satellite receiver (Equation (10)). -/
noncomputable def avgInterference
    (lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos φ_m : ℝ) : ℝ :=
  2 * Real.pi * lam * R ^ 2 * κ * P_t * G_t * G_s *
    ∫ φ in (0 : ℝ)..φ_m,
      freeSpacePathGain c f R h φ *
        excessGainMean (losProb β R h φ) μLos σLos μNlos σNlos * Real.sin φ

lemma avgInterference_def
    (lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos φ_m : ℝ) :
    avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos φ_m =
      2 * Real.pi * lam * R ^ 2 * κ * P_t * G_t * G_s *
        ∫ φ in (0 : ℝ)..φ_m,
          freeSpacePathGain c f R h φ *
            excessGainMean (losProb β R h φ) μLos σLos μNlos σNlos * Real.sin φ := by
  unfold avgInterference
  rfl

lemma avgInterference_zero_kappa
    (lam R P_t G_t G_s c f h β μLos σLos μNlos σNlos φ_m : ℝ) :
    avgInterference lam R 0 P_t G_t G_s c f h β μLos σLos μNlos σNlos φ_m = 0 := by
  rw [avgInterference_def]
  ring

lemma avgInterference_zero_angle
    (lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos : ℝ) :
    avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos 0 = 0 := by
  rw [avgInterference_def]
  simp

lemma avgInterference_nonneg
    {lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos φ_m : ℝ}
    (hlam : 0 ≤ lam) (hR : 0 < R) (hh : 0 < h) (hκ : 0 ≤ κ) (hPt : 0 ≤ P_t)
    (hGt : 0 ≤ G_t) (hGs : 0 ≤ G_s) (_hc : 0 ≤ c) (_hf : 0 ≤ f) (hβ : 0 ≤ β)
    (hφ0 : 0 ≤ φ_m) (hφ_le : φ_m ≤ Real.arccos (orbitRatio R h)) :
    0 ≤ avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos φ_m := by
  rw [avgInterference_def]
  have hconst : 0 ≤ 2 * Real.pi * lam * R ^ 2 * κ * P_t * G_t * G_s := by positivity
  refine mul_nonneg hconst ?_
  refine intervalIntegral.integral_nonneg hφ0 ?_
  intro φ hφ
  have hφ_mem : φ ∈ Icc 0 φ_m := hφ
  have hα := orbitRatio_pos hR hh
  have harccos_le : Real.arccos (orbitRatio R h) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr (le_of_lt hα)
  have hφπ : φ ≤ Real.pi := by linarith [hφ_mem.2, hφ_le, Real.pi_pos]
  have hsin : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ_mem.1 hφπ
  have hgain : 0 ≤ freeSpacePathGain c f R h φ := by
    rw [freeSpacePathGain_def]
    exact div_nonneg (sq_nonneg _) (le_of_lt (slantDistSq_pos hR hh φ))
  have hzeta : 0 ≤ excessGainMean (losProb β R h φ) μLos σLos μNlos σNlos := by
    by_cases hlt : φ < Real.arccos (orbitRatio R h)
    · exact le_of_lt (excessGainMean_pos
        (le_of_lt (losProb_pos β R h φ)) (losProb_le_one hβ hR hh hφ_mem.1 hlt)
        μLos σLos μNlos σNlos)
    · have heq : φ = Real.arccos (orbitRatio R h) := by linarith [hφ_mem.2]
      rw [heq]
      have hcos_eq : Real.cos (Real.arccos (orbitRatio R h)) = orbitRatio R h :=
        Real.cos_arccos (by linarith) (le_of_lt (orbitRatio_lt_one hR hh))
      have hlos1 : losProb β R h (Real.arccos (orbitRatio R h)) = 1 := by
        rw [losProb_def, hcos_eq, sub_self, div_zero, Real.exp_zero]
      rw [hlos1]
      exact le_of_lt (excessGainMean_pos zero_le_one le_rfl μLos σLos μNlos σNlos)
  exact mul_nonneg (mul_nonneg hgain hzeta) hsin

lemma maxZenithAngle_lt_arccos_of_lt {R h ψ : ℝ} (hR : 0 < R) (hh : 0 < h)
    (hψ0 : 0 ≤ ψ) (hψ_lt : ψ < horizonBeamwidth R h) :
    maxZenithAngle R h ψ < Real.arccos (orbitRatio R h) := by
  by_cases h0 : ψ = 0
  · subst h0
    rw [maxZenithAngle_zero hR hh]
    exact Real.arccos_pos.mpr (orbitRatio_lt_one hR hh)
  · have hψ_pos : 0 < ψ := lt_of_le_of_ne hψ0 (Ne.symm h0)
    have hα0 := orbitRatio_pos hR hh
    have hα1 := orbitRatio_lt_one hR hh
    have hπ := horizonBeamwidth_lt_pi hR hh
    have hmem : Real.sin (ψ / 2) / orbitRatio R h ∈ Icc (-1) 1 := by
      have hsin_nn : 0 ≤ Real.sin (ψ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hsin_le : Real.sin (ψ / 2) ≤ orbitRatio R h := by
        calc Real.sin (ψ / 2) ≤ Real.sin (horizonBeamwidth R h / 2) :=
              Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
          _ = orbitRatio R h := sin_half_horizonBeamwidth hR hh
      exact ⟨by linarith [div_nonneg hsin_nn (le_of_lt hα0)], (div_le_one hα0).mpr hsin_le⟩
    have hsin_strict : Real.sin (ψ / 2) < orbitRatio R h := by
      rw [← sin_half_horizonBeamwidth hR hh]
      refine Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
        ⟨by linarith [horizonBeamwidth_pos hR hh], by linarith⟩ (by linarith)
    refine lt_of_le_of_ne (maxZenithAngle_le_arccos hR hh hψ0) ?_
    intro heq
    rw [maxZenithAngle_of_lt hψ_lt] at heq
    set A := Real.arcsin (Real.sin (ψ / 2) / orbitRatio R h)
    have hA_eq : A = Real.arccos (orbitRatio R h) + ψ / 2 := by linarith
    have hsinA : Real.sin A = Real.sin (ψ / 2) / orbitRatio R h :=
      Real.sin_arcsin hmem.1 hmem.2
    have hcos_arccos : Real.cos (Real.arccos (orbitRatio R h)) = orbitRatio R h :=
      Real.cos_arccos (by linarith) (le_of_lt hα1)
    have hsin_arccos : Real.sin (Real.arccos (orbitRatio R h)) = √(1 - orbitRatio R h ^ 2) :=
      Real.sin_arccos _
    have hcos_pos : 0 < Real.cos (ψ / 2) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith
    have hsin_pos : 0 < Real.sin (ψ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsin_add :
        Real.sin (Real.arccos (orbitRatio R h) + ψ / 2) =
          √(1 - orbitRatio R h ^ 2) * Real.cos (ψ / 2) + orbitRatio R h * Real.sin (ψ / 2) := by
      rw [Real.sin_add, hsin_arccos, hcos_arccos]
    have hrel :
        Real.sin (ψ / 2) / orbitRatio R h =
          √(1 - orbitRatio R h ^ 2) * Real.cos (ψ / 2) + orbitRatio R h * Real.sin (ψ / 2) := by
      rw [← hsinA, hA_eq, hsin_add]
    have hmul :
        Real.sin (ψ / 2) * (1 - orbitRatio R h ^ 2) =
          orbitRatio R h * √(1 - orbitRatio R h ^ 2) * Real.cos (ψ / 2) := by
      have h1 := congrArg (· * orbitRatio R h) hrel
      rw [div_mul_cancel₀ _ (ne_of_gt hα0)] at h1
      linarith
    have h1_α_pos : 0 < 1 - orbitRatio R h ^ 2 := by nlinarith
    have hsqrt_pos : 0 < √(1 - orbitRatio R h ^ 2) := Real.sqrt_pos.mpr h1_α_pos
    have hmul2 :
        Real.sin (ψ / 2) * √(1 - orbitRatio R h ^ 2) =
          orbitRatio R h * Real.cos (ψ / 2) := by
      have hsq : √(1 - orbitRatio R h ^ 2) * √(1 - orbitRatio R h ^ 2) = 1 - orbitRatio R h ^ 2 :=
        Real.mul_self_sqrt (le_of_lt h1_α_pos)
      have hfact :
          (Real.sin (ψ / 2) * √(1 - orbitRatio R h ^ 2) - orbitRatio R h * Real.cos (ψ / 2)) *
            √(1 - orbitRatio R h ^ 2) = 0 := by
        calc (Real.sin (ψ / 2) * √(1 - orbitRatio R h ^ 2) - orbitRatio R h * Real.cos (ψ / 2)) *
              √(1 - orbitRatio R h ^ 2)
            = Real.sin (ψ / 2) * (√(1 - orbitRatio R h ^ 2) * √(1 - orbitRatio R h ^ 2)) -
                orbitRatio R h * √(1 - orbitRatio R h ^ 2) * Real.cos (ψ / 2) := by ring
          _ = Real.sin (ψ / 2) * (1 - orbitRatio R h ^ 2) -
                orbitRatio R h * √(1 - orbitRatio R h ^ 2) * Real.cos (ψ / 2) := by rw [hsq]
          _ = 0 := by linarith [hmul]
      rcases mul_eq_zero.mp hfact with hz | hzs
      · linarith
      · linarith
    have hsq_sin :
        Real.sin (ψ / 2) ^ 2 = orbitRatio R h ^ 2 := by
      have hc2 : Real.cos (ψ / 2) ^ 2 = 1 - Real.sin (ψ / 2) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (ψ / 2)]
      have hsq := congrArg (· ^ 2) hmul2
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h1_α_pos), hc2] at hsq
      linarith
    have hsin_eq : Real.sin (ψ / 2) = orbitRatio R h := by
      have := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq_sin
      rw [abs_of_pos hsin_pos, abs_of_pos hα0] at this
      exact this
    linarith

/-- Continuity of the parametric interval integral $\int_0^{\varphi_m(p)} F(p, \varphi)\,d\varphi$
on a compact parameter set $K \subset \mathbb{R}$. -/
private lemma continuousOn_intervalIntegral_to_compact
    {K : Set ℝ} (hK : IsCompact K) {φ_m : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hφ0 : ∀ p ∈ K, 0 ≤ φ_m p)
    (hφ_cont : ContinuousOn φ_m K)
    {M : ℝ} (hφ_le : ∀ p ∈ K, φ_m p ≤ M) (_hM0 : 0 ≤ M)
    (hF_cont : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (K ×ˢ Icc 0 M)) :
    ContinuousOn (fun p => ∫ φ in (0 : ℝ)..φ_m p, F p φ) K := by
  have h_eq :
      EqOn (fun p => ∫ φ in (0 : ℝ)..φ_m p, F p φ)
        (fun p => φ_m p * ∫ t in (0 : ℝ)..1, F p (φ_m p * t)) K := by
    intro p hp
    have hmul := intervalIntegral.mul_integral_comp_mul_left
      (f := fun φ => F p φ) (a := (0 : ℝ)) (b := 1) (c := φ_m p)
    rw [mul_zero, mul_one] at hmul
    exact hmul.symm
  refine ContinuousOn.congr ?_ h_eq
  refine hφ_cont.mul ?_
  have hG_cont :
      ContinuousOn (fun q : ℝ × ℝ => F q.1 (φ_m q.1 * q.2)) (K ×ˢ Icc (0 : ℝ) 1) := by
    refine hF_cont.comp (continuousOn_fst.prodMk
      ((hφ_cont.comp continuousOn_fst (fun q hq => by
        rw [mem_prod] at hq; exact hq.1)).mul continuousOn_snd)) ?_
    intro q hq
    rw [mem_prod, mem_Icc] at hq
    refine ⟨hq.1, mul_nonneg (hφ0 q.1 hq.1) hq.2.1, ?_⟩
    calc φ_m q.1 * q.2 ≤ φ_m q.1 * 1 := mul_le_mul_of_nonneg_left hq.2.2 (hφ0 q.1 hq.1)
      _ = φ_m q.1 := mul_one _
      _ ≤ M := hφ_le q.1 hq.1
  have hG_uIcc :
      ContinuousOn (fun q : ℝ × ℝ => F q.1 (φ_m q.1 * q.2)) (K ×ˢ uIcc (0 : ℝ) 1) := by
    rwa [uIcc_of_le zero_le_one]
  exact PDE.continuousOn_intervalIntegral_param hK hG_uIcc

lemma continuousOn_interferenceIntegrand_joint
    {R M h0 h1 c f β μLos σLos μNlos σNlos : ℝ}
    (hR : 0 < R) (hh0 : 0 < h0) (_hM0 : 0 ≤ M)
    (hM_lt : ∀ h ∈ Icc h0 h1, M < Real.arccos (orbitRatio R h)) :
    ContinuousOn
      (fun q : ℝ × ℝ =>
        freeSpacePathGain c f R q.1 q.2 *
          excessGainMean (losProb β R q.1 q.2) μLos σLos μNlos σNlos * Real.sin q.2)
      (Icc h0 h1 ×ˢ Icc 0 M) := by
  have h1_pos : ∀ q ∈ Icc h0 h1 ×ˢ Icc 0 M, 0 < q.1 := fun q hq => lt_of_lt_of_le hh0 hq.1.1
  have hα : ContinuousOn (fun q : ℝ × ℝ => orbitRatio R q.1) (Icc h0 h1 ×ˢ Icc 0 M) := by
    simp_rw [orbitRatio_def]
    refine continuousOn_const.div (continuousOn_const.add continuousOn_fst) ?_
    intro q hq
    have := h1_pos q hq
    linarith
  have hgain : ContinuousOn (fun q : ℝ × ℝ => freeSpacePathGain c f R q.1 q.2)
      (Icc h0 h1 ×ˢ Icc 0 M) := by
    simp_rw [freeSpacePathGain_def, slantDistSq_def]
    refine continuousOn_const.div ?_ ?_
    · refine ((continuousOn_const.add
          ((continuousOn_const.add continuousOn_fst).pow 2)).sub ?_)
      exact ((continuousOn_const.mul (continuousOn_const.add continuousOn_fst)).mul
        (Real.continuous_cos.comp_continuousOn continuousOn_snd))
    · intro q hq
      rw [← slantDistSq_def]
      exact ne_of_gt (slantDistSq_pos hR (h1_pos q hq) q.2)
  have hlos : ContinuousOn (fun q : ℝ × ℝ => losProb β R q.1 q.2) (Icc h0 h1 ×ˢ Icc 0 M) := by
    simp_rw [losProb_def]
    refine Real.continuous_exp.comp_continuousOn ?_
    refine ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn continuousOn_snd)).div
      ((Real.continuous_cos.comp_continuousOn continuousOn_snd).sub hα) ?_)
    intro q hq
    have hhq := h1_pos q hq
    have hα0 := orbitRatio_pos hR hhq
    have hα1 := orbitRatio_lt_one hR hhq
    have harccos_le : Real.arccos (orbitRatio R q.1) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (le_of_lt hα0)
    have hcos_gt : orbitRatio R q.1 < Real.cos q.2 := by
      have hcos_eq : orbitRatio R q.1 = Real.cos (Real.arccos (orbitRatio R q.1)) :=
        (Real.cos_arccos (by linarith) (le_of_lt hα1)).symm
      rw [hcos_eq]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi hq.2.1 (by linarith [Real.pi_pos])
        (lt_of_le_of_lt hq.2.2 (hM_lt q.1 hq.1))
    linarith
  have hmean :
      ContinuousOn
        (fun q : ℝ × ℝ => excessGainMean (losProb β R q.1 q.2) μLos σLos μNlos σNlos)
        (Icc h0 h1 ×ˢ Icc 0 M) := by
    simp_rw [excessGainMean_def]
    exact (hlos.mul continuousOn_const).add ((continuousOn_const.sub hlos).mul continuousOn_const)
  exact (hgain.mul hmean).mul (Real.continuous_sin.comp_continuousOn continuousOn_snd)

/-- Continuity of $\bar{I}$ on any compact altitude interval $[h_0, h_1] \subset (0, \infty)$
with continuous beamwidth $\psi(h) < \psi_{\mathrm{o}}(h)$. -/
theorem continuousOn_avgInterference_of_lt
    {lam R κ P_t G_t G_s c f β μLos σLos μNlos σNlos : ℝ}
    {h0 h1 : ℝ} (hR : 0 < R) (hh0 : 0 < h0) (_hh01 : h0 ≤ h1)
    {ψ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Icc h0 h1)) (hψ_nn : ∀ h ∈ Icc h0 h1, 0 ≤ ψ h)
    (hψ_lt : ∀ h ∈ Icc h0 h1, ψ h < horizonBeamwidth R h) :
    ContinuousOn
      (fun h =>
        avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos
          (maxZenithAngle R h (ψ h)))
      (Icc h0 h1) := by
  have hφ_cont : ContinuousOn (fun h => maxZenithAngle R h (ψ h)) (Icc h0 h1) := by
    refine (continuousOn_maxZenithAngle hR).comp (continuousOn_id.prodMk hψ_cont) ?_
    intro h hh
    exact ⟨lt_of_lt_of_le hh0 hh.1, hψ_nn h hh⟩
  intro x hx
  have hx_pos : 0 < x := lt_of_lt_of_le hh0 hx.1
  have hgap : maxZenithAngle R x (ψ x) < Real.arccos (orbitRatio R x) :=
    maxZenithAngle_lt_arccos_of_lt hR hx_pos (hψ_nn x hx) (hψ_lt x hx)
  set M := (maxZenithAngle R x (ψ x) + Real.arccos (orbitRatio R x)) / 2
  have hM_gt : maxZenithAngle R x (ψ x) < M := by dsimp only [M]; linarith
  have hM_lt : M < Real.arccos (orbitRatio R x) := by dsimp only [M]; linarith
  have hM0 : 0 ≤ M := le_trans (maxZenithAngle_nonneg hR hx_pos (hψ_nn x hx)) (le_of_lt hM_gt)
  have harccos_cont : ContinuousOn (fun h => Real.arccos (orbitRatio R h)) (Ioi 0) :=
    Real.continuous_arccos.comp_continuousOn (continuousOn_orbitRatio hR)
  have hφ_at : ContinuousWithinAt (fun h => maxZenithAngle R h (ψ h)) (Icc h0 h1) x :=
    hφ_cont x hx
  have harc_at : ContinuousAt (fun h => Real.arccos (orbitRatio R h)) x :=
    harccos_cont.continuousAt (isOpen_Ioi.mem_nhds hx_pos)
  have hU1 : {h : ℝ | maxZenithAngle R h (ψ h) < M} ∈ nhdsWithin x (Icc h0 h1) :=
    hφ_at.preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hM_gt)
  have hU2 : {h : ℝ | M < Real.arccos (orbitRatio R h)} ∈ nhds x :=
    harc_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds hM_lt)
  rcases Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hU1 (nhdsWithin_le_nhds hU2))
    with ⟨δ, hδpos, hδsub⟩
  set a := max h0 (x - δ / 2)
  set b := min h1 (x + δ / 2)
  have ha0 : 0 < a := lt_of_lt_of_le hh0 (le_max_left _ _)
  have hK_sub_Icc : Icc a b ⊆ Icc h0 h1 := fun y hy =>
    ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩
  have hK_sub_ball : Icc a b ⊆ Metric.ball x δ ∩ Icc h0 h1 := by
    intro y hy
    refine ⟨?_, hK_sub_Icc hy⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hy1 : x - δ / 2 ≤ y := le_trans (le_max_right _ _) hy.1
    have hy2 : y ≤ x + δ / 2 := le_trans hy.2 (min_le_right _ _)
    constructor <;> linarith
  have hK_cont : ContinuousOn (fun h => avgInterference lam R κ P_t G_t G_s c f h β
      μLos σLos μNlos σNlos (maxZenithAngle R h (ψ h))) (Icc a b) := by
    simp_rw [avgInterference_def]
    refine continuousOn_const.mul (continuousOn_intervalIntegral_to_compact isCompact_Icc
      (fun h hh => maxZenithAngle_nonneg hR (lt_of_lt_of_le hh0 (hK_sub_Icc hh).1)
        (hψ_nn h (hK_sub_Icc hh)))
      (hφ_cont.mono hK_sub_Icc)
      (fun h hh => le_of_lt (hδsub (hK_sub_ball hh)).1) hM0 ?_)
    exact continuousOn_interferenceIntegrand_joint hR ha0 hM0
      (fun h hh => (hδsub (hK_sub_ball hh)).2)
  have hK_nhds : Icc a b ∈ nhdsWithin x (Icc h0 h1) := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Ioo (x - δ / 2) (x + δ / 2), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    intro y hy
    exact ⟨max_le hy.2.1 (le_of_lt hy.1.1), le_min hy.2.2 (le_of_lt hy.1.2)⟩
  have hxK : x ∈ Icc a b := ⟨max_le hx.1 (by linarith), le_min hx.2 (by linarith)⟩
  exact (hK_cont x hxK).mono_of_mem_nhdsWithin hK_nhds

/-- Appendix A: Derivation of Equation (10) from Campbell's theorem for a
marked Poisson point process on $(0, \varphi_{\mathrm{m}}) \times \mathbb{R}$ whose spatial
intensity has density $\lambda f_{\mathcal{A}}(\varphi) =
2 \pi \lambda R_\oplus^2 \sin\varphi$ and whose independent mark kernel at zenith angle $\varphi$
is the Gaussian mixture distribution `excessGainDbMeasure` (Equation (7)).

Given a marked point process $\Phi$ on $\mathbb{R} \times \mathbb{R}$ that is a Poisson random
measure with intensity $\Lambda_{\mathrm{angle}} \otimes \kappa_{\mathrm{mark}}$, the
expectation of the aggregate shot-noise interference
$I(\omega) = \int \kappa P_{\mathrm{t}} G_{\mathrm{t}} G_{\mathrm{s}} l(\varphi) 10^{z/10}
\,\mathrm{d}\Phi_\omega(\varphi, z)$ equals `avgInterference`. -/
theorem campbell_averageInterference_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (ℝ × ℝ)}
    {lam R κ P_t G_t G_s c f h β μLos μNlos φ_m : ℝ} {σLos σNlos : ℝ≥0}
    (hlam : 0 ≤ lam) (hR : 0 < R) (hh : 0 < h) (hκ : 0 ≤ κ) (hPt : 0 ≤ P_t)
    (hGt : 0 ≤ G_t) (hGs : 0 ≤ G_s) (hβ : 0 ≤ β)
    (hφ0 : 0 ≤ φ_m) (hφ_lt : φ_m < Real.arccos (orbitRatio R h))
    (κMark : Kernel ℝ ℝ)
    (hκMark_eq : ∀ φ ∈ Ioo 0 φ_m,
      κMark φ = excessGainDbMeasure (losProb β R h φ) μLos μNlos σLos σNlos)
    (_hκMark_mk : IsMarkovKernel κMark)
    (hPoisson :
      IsPoissonRandomMeasure P Φ
        (((volume.restrict (Ioo 0 φ_m)).withDensity
          (fun φ => ENNReal.ofReal (2 * Real.pi * lam * R ^ 2 * Real.sin φ))) ⊗ₘ κMark)) :
    (∫ ω, ProbabilityTheory.shotNoise Φ
        (fun (p : ℝ × ℝ) (_ : Unit) =>
          κ * P_t * G_t * G_s * freeSpacePathGain c f R h p.1 * (10 : ℝ) ^ (p.2 / 10))
        ω () ∂P) =
      avgInterference lam R κ P_t G_t G_s c f h β μLos (σLos : ℝ) μNlos (σNlos : ℝ) φ_m := by
  set Λ_angle : Measure ℝ :=
    (volume.restrict (Ioo 0 φ_m)).withDensity
      (fun φ => ENNReal.ofReal (2 * Real.pi * lam * R ^ 2 * Real.sin φ))
  set g : ℝ × ℝ → ℝ := fun p =>
    κ * P_t * G_t * G_s * freeSpacePathGain c f R h p.1 * (10 : ℝ) ^ (p.2 / 10)
  have hg_meas : Measurable g := by
    unfold g
    refine Measurable.mul (Measurable.mul measurable_const ?_) ?_
    · exact ((continuous_freeSpacePathGain hR hh).measurable.comp measurable_fst)
    · exact (measurable_const.pow (measurable_snd.div_const 10))
  have hfin_angle : IsFiniteMeasure Λ_angle := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h_le :
        ∀ φ ∈ Ioo 0 φ_m,
          ENNReal.ofReal (2 * Real.pi * lam * R ^ 2 * Real.sin φ) ≤
            ENNReal.ofReal (2 * Real.pi * lam * R ^ 2) := by
      intro φ _
      apply ENNReal.ofReal_le_ofReal
      have hsin_le : Real.sin φ ≤ 1 := Real.sin_le_one φ
      have hc_nn : 0 ≤ 2 * Real.pi * lam * R ^ 2 := by positivity
      nlinarith
    calc ∫⁻ φ, ENNReal.ofReal (2 * Real.pi * lam * R ^ 2 * Real.sin φ)
          ∂volume.restrict (Ioo 0 φ_m)
        ≤ ∫⁻ _, ENNReal.ofReal (2 * Real.pi * lam * R ^ 2) ∂volume.restrict (Ioo 0 φ_m) := by
          refine setLIntegral_mono' measurableSet_Ioo (fun φ hφ => h_le φ hφ)
      _ = ENNReal.ofReal (2 * Real.pi * lam * R ^ 2) * volume (Ioo 0 φ_m) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp [Real.volume_Ioo])
  have h_inner_eq :
      EqOn
        (fun φ => ∫ z, g (φ, z) ∂κMark φ)
        (fun φ =>
          κ * P_t * G_t * G_s * freeSpacePathGain c f R h φ *
            excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ))
        (Ioo 0 φ_m) := by
    intro φ hφ
    have hφ_ge : 0 ≤ φ := le_of_lt hφ.1
    have hφ_lt' : φ < Real.arccos (orbitRatio R h) := lt_trans hφ.2 hφ_lt
    have hp0 : 0 ≤ losProb β R h φ := le_of_lt (losProb_pos β R h φ)
    have hp1 : losProb β R h φ ≤ 1 := losProb_le_one hβ hR hh hφ_ge hφ_lt'
    dsimp only [g]
    rw [integral_const_mul, hκMark_eq φ hφ,
      integral_linearExcessGain_eq_excessGainMean hp0 hp1 μLos μNlos σLos σNlos]
  have hg_nn : ∀ p, 0 ≤ g p := by
    intro p
    dsimp only [g]
    have hgain : 0 ≤ freeSpacePathGain c f R h p.1 := by
      rw [freeSpacePathGain_def]
      exact div_nonneg (sq_nonneg _) (le_of_lt (slantDistSq_pos hR hh p.1))
    have hrpow : 0 ≤ (10 : ℝ) ^ (p.2 / 10) := Real.rpow_nonneg (by norm_num) _
    positivity
  have h_supp : ∀ᵐ φ ∂Λ_angle, φ ∈ Ioo 0 φ_m := by
    rw [ae_withDensity_iff (by fun_prop)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ _
    exact hφ
  have h_int_slice : ∀ᵐ φ ∂Λ_angle, Integrable (fun z => g (φ, z)) (κMark φ) := by
    filter_upwards [h_supp] with φ hφ
    dsimp only [g]
    rw [hκMark_eq φ hφ]
    refine Integrable.const_mul ?_ _
    have hfun : (fun z : ℝ => (10 : ℝ) ^ (z / 10)) = fun z => Real.exp (dbToLinearFactor * z) := by
      ext z
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), dbToLinearFactor_def]
      congr 1
      ring
    rw [hfun, excessGainDbMeasure_def]
    have hint1 :
        Integrable (fun z => Real.exp (dbToLinearFactor * z))
          (ENNReal.ofReal (losProb β R h φ) •
            ProbabilityTheory.gaussianReal (-μLos) (σLos ^ 2)) :=
      (ProbabilityTheory.integrable_exp_mul_gaussianReal dbToLinearFactor).smul_measure
        ENNReal.ofReal_ne_top
    have hint2 :
        Integrable (fun z => Real.exp (dbToLinearFactor * z))
          (ENNReal.ofReal (1 - losProb β R h φ) •
            ProbabilityTheory.gaussianReal (-μNlos) (σNlos ^ 2)) :=
      (ProbabilityTheory.integrable_exp_mul_gaussianReal dbToLinearFactor).smul_measure
        ENNReal.ofReal_ne_top
    exact hint1.add_measure hint2
  have h_bound_norm :
      Integrable (fun φ => ∫ z, ‖g (φ, z)‖ ∂κMark φ) Λ_angle := by
    set C : ℝ :=
      κ * P_t * G_t * G_s * ((c / (4 * Real.pi * f)) ^ 2 / h ^ 2) *
        (Real.exp (dbToLinearFactor ^ 2 * (σLos : ℝ) ^ 2 / 2 - dbToLinearFactor * μLos) +
          Real.exp (dbToLinearFactor ^ 2 * (σNlos : ℝ) ^ 2 / 2 - dbToLinearFactor * μNlos))
    have h_le : ∀ᵐ φ ∂Λ_angle, ‖∫ z, ‖g (φ, z)‖ ∂κMark φ‖ ≤ C := by
      filter_upwards [h_supp] with φ hφ
      have h_eq1 : (∫ z, ‖g (φ, z)‖ ∂κMark φ) = ∫ z, g (φ, z) ∂κMark φ := by
        refine integral_congr_ae (ae_of_all _ fun z => Real.norm_of_nonneg (hg_nn (φ, z)))
      have h_val :
          (∫ z, g (φ, z) ∂κMark φ) =
            κ * P_t * G_t * G_s * freeSpacePathGain c f R h φ *
              excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ) :=
        h_inner_eq hφ
      rw [h_eq1, h_val]
      have hφ_ge : 0 ≤ φ := le_of_lt hφ.1
      have hφ_lt' : φ < Real.arccos (orbitRatio R h) := lt_trans hφ.2 hφ_lt
      have hp0 : 0 ≤ losProb β R h φ := le_of_lt (losProb_pos β R h φ)
      have hp1 : losProb β R h φ ≤ 1 := losProb_le_one hβ hR hh hφ_ge hφ_lt'
      have hm_le :
          excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ) ≤
            Real.exp (dbToLinearFactor ^ 2 * (σLos : ℝ) ^ 2 / 2 - dbToLinearFactor * μLos) +
              Real.exp (dbToLinearFactor ^ 2 * (σNlos : ℝ) ^ 2 / 2 - dbToLinearFactor * μNlos) := by
        rw [excessGainMean_def]
        have he1 : 0 ≤ Real.exp
            (dbToLinearFactor ^ 2 * (σLos : ℝ) ^ 2 / 2 - dbToLinearFactor * μLos) :=
          le_of_lt (Real.exp_pos _)
        have he2 : 0 ≤ Real.exp
            (dbToLinearFactor ^ 2 * (σNlos : ℝ) ^ 2 / 2 - dbToLinearFactor * μNlos) :=
          le_of_lt (Real.exp_pos _)
        nlinarith
      have hm_nn :
          0 ≤ excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ) :=
        le_of_lt (excessGainMean_pos hp0 hp1 μLos (σLos : ℝ) μNlos (σNlos : ℝ))
      have hgain_le := freeSpacePathGain_le_zenith (c := c) (f := f) hR hh φ
      have hgain_nn : 0 ≤ freeSpacePathGain c f R h φ := by
        rw [freeSpacePathGain_def]
        exact div_nonneg (sq_nonneg _) (le_of_lt (slantDistSq_pos hR hh φ))
      have h_prod_nn :
          0 ≤ κ * P_t * G_t * G_s * freeSpacePathGain c f R h φ *
            excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ) := by
        positivity
      rw [Real.norm_of_nonneg h_prod_nn]
      dsimp only [C]
      have hcoef : 0 ≤ κ * P_t * G_t * G_s := by positivity
      have hgain_nonneg : 0 ≤ (c / (4 * Real.pi * f)) ^ 2 / h ^ 2 := by positivity
      have hstep1 :
          κ * P_t * G_t * G_s * freeSpacePathGain c f R h φ *
              excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ) ≤
            κ * P_t * G_t * G_s * ((c / (4 * Real.pi * f)) ^ 2 / h ^ 2) *
              excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgain_le hcoef) hm_nn
      have hstep2 :
          κ * P_t * G_t * G_s * ((c / (4 * Real.pi * f)) ^ 2 / h ^ 2) *
              excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ) ≤
            κ * P_t * G_t * G_s * ((c / (4 * Real.pi * f)) ^ 2 / h ^ 2) *
              (Real.exp (dbToLinearFactor ^ 2 * (σLos : ℝ) ^ 2 / 2 - dbToLinearFactor * μLos) +
                Real.exp (dbToLinearFactor ^ 2 * (σNlos : ℝ) ^ 2 / 2 - dbToLinearFactor * μNlos)) :=
        mul_le_mul_of_nonneg_left hm_le (mul_nonneg hcoef hgain_nonneg)
      exact le_trans hstep1 hstep2
    have hmeas_norm : AEStronglyMeasurable (fun φ => ∫ z, ‖g (φ, z)‖ ∂κMark φ) Λ_angle := by
      have h_ae_eq :
          (fun φ => ∫ z, ‖g (φ, z)‖ ∂κMark φ) =ᵐ[Λ_angle]
            (fun φ =>
              κ * P_t * G_t * G_s * freeSpacePathGain c f R h φ *
                excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ)) := by
        filter_upwards [h_supp] with φ hφ
        have h_eq1 : (∫ z, ‖g (φ, z)‖ ∂κMark φ) = ∫ z, g (φ, z) ∂κMark φ :=
          integral_congr_ae (ae_of_all _ fun z => Real.norm_of_nonneg (hg_nn (φ, z)))
        exact h_eq1.trans (h_inner_eq hφ)
      refine AEStronglyMeasurable.congr ?_ h_ae_eq.symm
      refine Measurable.aestronglyMeasurable ?_
      have hmlos : Measurable (losProb β R h) := by
        have hlos_fun :
            losProb β R h = fun φ => Real.exp (-β * Real.sin φ / (Real.cos φ - orbitRatio R h)) :=
          funext (losProb_def β R h)
        rw [hlos_fun]
        fun_prop
      have hmg : Measurable (freeSpacePathGain c f R h) :=
        (continuous_freeSpacePathGain hR hh).measurable
      have hmmean : Measurable
          (fun φ => excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ)) := by
        have hm_fun :
            (fun φ => excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ)) =
              fun φ =>
                losProb β R h φ *
                  Real.exp (dbToLinearFactor ^ 2 * (σLos : ℝ) ^ 2 / 2 - dbToLinearFactor * μLos) +
                (1 - losProb β R h φ) *
                  Real.exp
                    (dbToLinearFactor ^ 2 * (σNlos : ℝ) ^ 2 / 2 - dbToLinearFactor * μNlos) :=
          funext (fun φ => excessGainMean_def _ _ _ _ _)
        rw [hm_fun]
        exact (hmlos.mul measurable_const).add ((measurable_const.sub hmlos).mul measurable_const)
      exact (measurable_const.mul hmg).mul hmmean
    exact Integrable.of_bound hmeas_norm C h_le
  have hg_int : Integrable g (Λ_angle ⊗ₘ κMark) :=
    (Measure.integrable_compProd_iff hg_meas.aestronglyMeasurable).mpr ⟨h_int_slice, h_bound_norm⟩
  have hCamp := hPoisson.integral_shotNoise (h := fun (p : ℝ × ℝ) (_ : Unit) => g p)
    (y := ()) hg_meas hg_int
  change (∫ ω, ProbabilityTheory.shotNoise Φ (fun (p : ℝ × ℝ) (_ : Unit) => g p) ω () ∂P) = _
  rw [hCamp, Measure.integral_compProd hg_int]
  have h_ae :
      (fun φ => ∫ z, g (φ, z) ∂κMark φ) =ᵐ[Λ_angle]
        (fun φ =>
          κ * P_t * G_t * G_s * freeSpacePathGain c f R h φ *
            excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ)) := by
    filter_upwards [h_supp] with φ hφ
    exact h_inner_eq hφ
  rw [integral_congr_ae h_ae]
  have h_density_meas :
      Measurable (fun φ => ENNReal.ofReal (2 * Real.pi * lam * R ^ 2 * Real.sin φ)) := by
    fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul h_density_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h_ae_vol :
      (fun φ =>
        (ENNReal.ofReal (2 * Real.pi * lam * R ^ 2 * Real.sin φ)).toReal •
          (κ * P_t * G_t * G_s * freeSpacePathGain c f R h φ *
            excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ))) =ᵐ[
          volume.restrict (Ioo 0 φ_m)]
        (fun φ =>
          2 * Real.pi * lam * R ^ 2 * κ * P_t * G_t * G_s *
            (freeSpacePathGain c f R h φ *
              excessGainMean (losProb β R h φ) μLos (σLos : ℝ) μNlos (σNlos : ℝ) *
              Real.sin φ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
    have hα := orbitRatio_pos hR hh
    have harccos_le : Real.arccos (orbitRatio R h) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (le_of_lt hα)
    have hφ_lt' : φ < Real.arccos (orbitRatio R h) := lt_trans hφ.2 hφ_lt
    have hφπ : φ ≤ Real.pi := by linarith [Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hφ.1) hφπ
    have hc_nn : 0 ≤ 2 * Real.pi * lam * R ^ 2 * Real.sin φ := by positivity
    rw [ENNReal.toReal_ofReal hc_nn, smul_eq_mul]
    ring
  rw [integral_congr_ae h_ae_vol, integral_const_mul, avgInterference_def,
    intervalIntegral.integral_of_le hφ0, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-! ### SINR and Coverage Probability (Equations 12 and 17, Appendix B) -/

/-- The uplink signal-to-interference-and-noise ratio (SINR) $\gamma = P_{\mathrm{r}} / (I + W)$
for a ground user at contact angle $\varphi$ with excess path-gain $\zeta$ (Appendix B). -/
noncomputable def sinr (P_t G_t G_s c f R h φ ζ I W : ℝ) : ℝ :=
  receivedPower P_t G_s G_t (freeSpacePathGain c f R h φ) ζ / (I + W)

lemma sinr_def (P_t G_t G_s c f R h φ ζ I W : ℝ) :
    sinr P_t G_t G_s c f R h φ ζ I W =
      receivedPower P_t G_s G_t (freeSpacePathGain c f R h φ) ζ / (I + W) := by
  unfold sinr
  rfl

/-- Threshold excess path-gain required at zenith angle $\varphi$ to achieve SINR $\gamma_0$:
$x(\varphi) = \gamma_0 (\bar{I} + W) / (P_{\mathrm{t}} G_{\mathrm{t}} G_{\mathrm{s}} l(\varphi))$.
-/
noncomputable def excessGainThreshold (γ0 Ibar W P_t G_t G_s c f R h φ : ℝ) : ℝ :=
  γ0 * (Ibar + W) / (P_t * G_t * G_s * freeSpacePathGain c f R h φ)

lemma excessGainThreshold_def (γ0 Ibar W P_t G_t G_s c f R h φ : ℝ) :
    excessGainThreshold γ0 Ibar W P_t G_t G_s c f R h φ =
      γ0 * (Ibar + W) / (P_t * G_t * G_s * freeSpacePathGain c f R h φ) := by
  unfold excessGainThreshold
  rfl

lemma excessGainThreshold_pos
    {γ0 Ibar W P_t G_t G_s c f R h : ℝ}
    (hγ : 0 < γ0) (hIW : 0 < Ibar + W) (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s)
    (hc : 0 < c) (hf : 0 < f) (hR : 0 < R) (hh : 0 < h) (φ : ℝ) :
    0 < excessGainThreshold γ0 Ibar W P_t G_t G_s c f R h φ := by
  rw [excessGainThreshold_def]
  have hl := freeSpacePathGain_pos hc hf hR hh φ
  positivity

/-- The SINR exceedence event $\gamma > \gamma_{\mathrm{o}}$ (with aggregate interference
approximated by $\bar{I}$) is equivalent to the excess path-gain exceeding
`excessGainThreshold`. -/
theorem sinr_gt_iff_excessGain_gt
    {γ0 Ibar W P_t G_t G_s c f R h φ ζ : ℝ}
    (hIW : 0 < Ibar + W) (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s)
    (hc : 0 < c) (hf : 0 < f) (hR : 0 < R) (hh : 0 < h) :
    γ0 < sinr P_t G_t G_s c f R h φ ζ Ibar W ↔
      excessGainThreshold γ0 Ibar W P_t G_t G_s c f R h φ < ζ := by
  rw [sinr_def, receivedPower_def, excessGainThreshold_def]
  have hl : 0 < freeSpacePathGain c f R h φ := freeSpacePathGain_pos hc hf hR hh φ
  have hden1 : 0 < Ibar + W := hIW
  have hden2 : 0 < P_t * G_t * G_s * freeSpacePathGain c f R h φ := by positivity
  rw [lt_div_iff₀ hden1, div_lt_iff₀ hden2]
  constructor <;> intro h <;> nlinarith

/-- The uplink coverage probability $p_{\mathrm{c}}(\gamma_{\mathrm{o}})$ given by Equation (12):
$p_{\mathrm{c}}(\gamma_{\mathrm{o}}) = F_{\varphi_{\mathrm{o}}}(\varphi_{\mathrm{m}}) -
\int_0^{\varphi_{\mathrm{m}}} F_\zeta(\cdot) f_{\varphi_{\mathrm{o}}}(\varphi)\,\mathrm{d}\varphi$.
-/
noncomputable def coverageProb
    (γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ : ℝ) : ℝ :=
  let φ_m := maxZenithAngle R h ψ
  let Ibar := avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos φ_m
  contactAngleCDF N φ_m -
    ∫ φ in (0 : ℝ)..φ_m,
      excessGainCDF (losProb β R h φ) μLos σLos μNlos σNlos
          (excessGainThreshold γ0 Ibar W P_t G_t G_s c f R h φ) *
        contactAnglePDF N φ

lemma coverageProb_def
    (γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ : ℝ) :
    coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ =
      contactAngleCDF N (maxZenithAngle R h ψ) -
        ∫ φ in (0 : ℝ)..maxZenithAngle R h ψ,
          excessGainCDF (losProb β R h φ) μLos σLos μNlos σNlos
              (excessGainThreshold γ0
                (avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos
                  (maxZenithAngle R h ψ))
                W P_t G_t G_s c f R h φ) *
            contactAnglePDF N φ := by
  unfold coverageProb
  rfl

lemma intervalIntegrable_coverageIntegrand
    {γ0 N Ibar W P_t G_t G_s c f R h β μLos σLos μNlos σNlos φ_m : ℝ}
    (hγ : 0 < γ0) (hIW : 0 < Ibar + W) (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s)
    (hc : 0 < c) (hf : 0 < f) (hR : 0 < R) (hh : 0 < h)
    (hφ0 : 0 ≤ φ_m) (hφ_lt : φ_m < Real.arccos (orbitRatio R h)) :
    IntervalIntegrable
      (fun φ =>
        excessGainCDF (losProb β R h φ) μLos σLos μNlos σNlos
            (excessGainThreshold γ0 Ibar W P_t G_t G_s c f R h φ) *
          contactAnglePDF N φ)
      volume 0 φ_m := by
  have hsub : Icc 0 φ_m ⊆ Ico 0 (Real.arccos (orbitRatio R h)) := fun x hx =>
    ⟨hx.1, lt_of_le_of_lt hx.2 hφ_lt⟩
  have hF :
      ContinuousOn
        (fun φ =>
          excessGainCDF (losProb β R h φ) μLos σLos μNlos σNlos
            (excessGainThreshold γ0 Ibar W P_t G_t G_s c f R h φ))
        (Icc 0 φ_m) := by
    refine continuousOn_excessGainCDF ((continuousOn_losProb hR hh).mono hsub) ?_ ?_
      μLos σLos μNlos σNlos
    · refine ContinuousOn.congr ?_
        (fun φ _ => (excessGainThreshold_def γ0 Ibar W P_t G_t G_s c f R h φ).symm)
      refine ContinuousOn.div continuousOn_const
        (ContinuousOn.mul continuousOn_const (continuous_freeSpacePathGain hR hh).continuousOn) ?_
      intro φ _
      have hl := freeSpacePathGain_pos hc hf hR hh φ
      positivity
    · intro φ _
      exact excessGainThreshold_pos hγ hIW hPt hGt hGs hc hf hR hh φ
  have hpdf : ContinuousOn (contactAnglePDF N) (Icc 0 φ_m) := by
    have hpdf_fun :
        contactAnglePDF N =
          fun φ => (N / 2) * Real.sin φ * Real.exp (-(N / 2) * (1 - Real.cos φ)) :=
      funext (contactAnglePDF_def N)
    rw [hpdf_fun]
    fun_prop
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hφ0]
  exact (hF.mul hpdf).integrableOn_Icc

private lemma coverageProb_bounds_aux
    {lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ : ℝ}
    (hW : 0 < W) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s)
    (hc : 0 < c) (hf : 0 < f) (hR : 0 < R) (hh : 0 < h) (hβ : 0 ≤ β)
    (hψ0 : 0 ≤ ψ) (hψ_lt : ψ < horizonBeamwidth R h) :
    0 ≤ maxZenithAngle R h ψ ∧
      maxZenithAngle R h ψ < Real.arccos (orbitRatio R h) ∧
      0 < avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos
        (maxZenithAngle R h ψ) + W := by
  have hφ0 : 0 ≤ maxZenithAngle R h ψ := maxZenithAngle_nonneg hR hh hψ0
  have hφ_lt : maxZenithAngle R h ψ < Real.arccos (orbitRatio R h) :=
    maxZenithAngle_lt_arccos_of_lt hR hh hψ0 hψ_lt
  have hIbar_nn :
      0 ≤ avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos
        (maxZenithAngle R h ψ) :=
    avgInterference_nonneg hlam hR hh hκ (le_of_lt hPt) (le_of_lt hGt) (le_of_lt hGs)
      (le_of_lt hc) (le_of_lt hf) hβ hφ0 (le_of_lt hφ_lt)
  exact ⟨hφ0, hφ_lt, by linarith⟩

/-- Appendix B (`\label{Appendix_b}`, Equation (17)): Equivalence between the Equation (12)
coverage probability formula and the integral of the complementary excess-gain CDF weighted by the
contact angle PDF on $[0, \varphi_{\mathrm{m}}]$. -/
theorem coverageProb_eq_integral_one_sub
    {γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ : ℝ}
    (hγ : 0 < γ0) (hW : 0 < W) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s)
    (hc : 0 < c) (hf : 0 < f) (hR : 0 < R) (hh : 0 < h) (hβ : 0 ≤ β)
    (hψ0 : 0 ≤ ψ) (hψ_lt : ψ < horizonBeamwidth R h) :
    let φ_m := maxZenithAngle R h ψ
    let Ibar := avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos φ_m
    coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ =
      ∫ φ in (0 : ℝ)..φ_m,
        (1 - excessGainCDF (losProb β R h φ) μLos σLos μNlos σNlos
            (excessGainThreshold γ0 Ibar W P_t G_t G_s c f R h φ)) *
          contactAnglePDF N φ := by
  dsimp only
  obtain ⟨hφ0, hφ_lt, hIW⟩ :=
    coverageProb_bounds_aux (σLos := σLos) (σNlos := σNlos)
      hW hlam hκ hPt hGt hGs hc hf hR hh hβ hψ0 hψ_lt
  have hint1 : IntervalIntegrable (contactAnglePDF N) volume 0 (maxZenithAngle R h ψ) := by
    have hpdf_fun :
        contactAnglePDF N =
          fun φ => (N / 2) * Real.sin φ * Real.exp (-(N / 2) * (1 - Real.cos φ)) :=
      funext (contactAnglePDF_def N)
    rw [hpdf_fun]
    exact Continuous.intervalIntegrable (by fun_prop) 0 _
  have hint2 := intervalIntegrable_coverageIntegrand
    (γ0 := γ0) (N := N)
    (Ibar := avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos
      (maxZenithAngle R h ψ))
    (W := W) (P_t := P_t) (G_t := G_t) (G_s := G_s)
    (c := c) (f := f) (R := R) (h := h) (β := β) (μLos := μLos) (σLos := σLos)
    (μNlos := μNlos) (σNlos := σNlos) hγ hIW hPt hGt hGs hc hf hR hh hφ0 hφ_lt
  rw [coverageProb_def, ← integral_contactAnglePDF N (maxZenithAngle R h ψ),
    ← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr (fun φ _ => ?_)
  ring

/-- Appendix B (`\label{Appendix_b}`, Equation (17)): Derivation starting directly from the
survival probability $\mathbb{P}(\gamma(\varphi, \zeta) > \gamma_{\mathrm{o}})$ under the
conditional Gaussian mixture measure `excessGainDbMeasure`, integrated over the contact angle
density $f_{\varphi_{\mathrm{o}}}(\varphi)$ on $[0, \varphi_{\mathrm{m}}]$. -/
theorem coverageProb_eq_expectation_survival
    {γ0 N lam R κ P_t G_t G_s c f h W β μLos μNlos ψ : ℝ} {σLos σNlos : ℝ≥0}
    (hγ : 0 < γ0) (hW : 0 < W) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s)
    (hc : 0 < c) (hf : 0 < f) (hR : 0 < R) (hh : 0 < h) (hβ : 0 ≤ β)
    (hσLos : 0 < σLos) (hσNlos : 0 < σNlos)
    (hψ0 : 0 ≤ ψ) (hψ_lt : ψ < horizonBeamwidth R h) :
    let φ_m := maxZenithAngle R h ψ
    let Ibar :=
      avgInterference lam R κ P_t G_t G_s c f h β μLos (σLos : ℝ) μNlos (σNlos : ℝ) φ_m
    (∫ φ in (0 : ℝ)..φ_m,
        (excessGainDbMeasure (losProb β R h φ) μLos μNlos σLos σNlos).real
          {z | γ0 < sinr P_t G_t G_s c f R h φ ((10 : ℝ) ^ (z / 10)) Ibar W} *
          contactAnglePDF N φ) =
      coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos (σLos : ℝ) μNlos (σNlos : ℝ) ψ := by
  dsimp only
  obtain ⟨hφ0, hφ_lt, hIW⟩ :=
    coverageProb_bounds_aux (σLos := (σLos : ℝ)) (σNlos := (σNlos : ℝ))
      hW hlam hκ hPt hGt hGs hc hf hR hh hβ hψ0 hψ_lt
  rw [coverageProb_eq_integral_one_sub hγ hW hlam hκ hPt hGt hGs hc hf hR hh hβ hψ0 hψ_lt]
  refine intervalIntegral.integral_congr (fun φ hφ => ?_)
  rw [uIcc_of_le hφ0] at hφ
  have hφ_arc : φ < Real.arccos (orbitRatio R h) := lt_of_le_of_lt hφ.2 hφ_lt
  have hp0 : 0 ≤ losProb β R h φ := le_of_lt (losProb_pos β R h φ)
  have hp1 : losProb β R h φ ≤ 1 := losProb_le_one hβ hR hh hφ.1 hφ_arc
  let μ := excessGainDbMeasure (losProb β R h φ) μLos μNlos σLos σNlos
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_excessGainDbMeasure hp0 hp1 μLos μNlos σLos σNlos
  set Ibar := avgInterference lam R κ P_t G_t G_s c f h β μLos (σLos : ℝ) μNlos (σNlos : ℝ)
    (maxZenithAngle R h ψ)
  set x := excessGainThreshold γ0 Ibar W P_t G_t G_s c f R h φ
  have hx : 0 < x := excessGainThreshold_pos hγ hIW hPt hGt hGs hc hf hR hh φ
  have hset :
      {z : ℝ | γ0 < sinr P_t G_t G_s c f R h φ ((10 : ℝ) ^ (z / 10)) Ibar W} =
        ({z : ℝ | (10 : ℝ) ^ (z / 10) ≤ x})ᶜ := by
    ext z
    rw [mem_ofPred_eq, mem_compl_iff, mem_ofPred_eq, not_le]
    exact sinr_gt_iff_excessGain_gt hIW hPt hGt hGs hc hf hR hh
  have hmeas_le : MeasurableSet {z : ℝ | (10 : ℝ) ^ (z / 10) ≤ x} := by
    refine measurableSet_le ?_ measurable_const
    exact measurable_const.pow (measurable_id.div_const 10)
  have hcompl :
      μ.real ({z : ℝ | (10 : ℝ) ^ (z / 10) ≤ x})ᶜ =
        1 - μ.real {z : ℝ | (10 : ℝ) ^ (z / 10) ≤ x} := by
    rw [measureReal_compl hmeas_le, Measure.real_def, hprob.measure_univ, ENNReal.toReal_one]
  rw [hset, hcompl, measureReal_excessGain_le_eq_excessGainCDF hp0 hp1 μLos μNlos hσLos hσNlos hx]

lemma coverageProb_nonneg
    {γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ : ℝ}
    (hγ : 0 < γ0) (hW : 0 < W) (hN : 0 ≤ N) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s)
    (hc : 0 < c) (hf : 0 < f) (hR : 0 < R) (hh : 0 < h) (hβ : 0 ≤ β)
    (hψ0 : 0 ≤ ψ) (hψ_lt : ψ < horizonBeamwidth R h) :
    0 ≤ coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ := by
  rw [coverageProb_eq_integral_one_sub hγ hW hlam hκ hPt hGt hGs hc hf hR hh hβ hψ0 hψ_lt]
  obtain ⟨hφ0, hφ_lt, _⟩ :=
    coverageProb_bounds_aux (μLos := μLos) (σLos := σLos) (μNlos := μNlos) (σNlos := σNlos)
      (lam := lam) (κ := κ) (P_t := P_t) (G_t := G_t) (G_s := G_s) (c := c) (f := f) (β := β)
      hW hlam hκ hPt hGt hGs hc hf hR hh hβ hψ0 hψ_lt
  refine intervalIntegral.integral_nonneg hφ0 (fun φ hφ => ?_)
  have hp0 : 0 ≤ losProb β R h φ := le_of_lt (losProb_pos β R h φ)
  have hp1 : losProb β R h φ ≤ 1 := losProb_le_one hβ hR hh hφ.1 (lt_of_le_of_lt hφ.2 hφ_lt)
  have hF_le :
      excessGainCDF (losProb β R h φ) μLos σLos μNlos σNlos
          (excessGainThreshold γ0
            (avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos
              (maxZenithAngle R h ψ))
            W P_t G_t G_s c f R h φ) ≤ 1 :=
    excessGainCDF_le_one hp0 hp1 μLos σLos μNlos σNlos _
  have hα := orbitRatio_pos hR hh
  have harccos_le : Real.arccos (orbitRatio R h) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr (le_of_lt hα)
  have hpdf_nn : 0 ≤ contactAnglePDF N φ :=
    contactAnglePDF_nonneg hN hφ.1 (by linarith [hφ.2, hφ_lt, Real.pi_pos])
  exact mul_nonneg (sub_nonneg.mpr hF_le) hpdf_nn

lemma coverageProb_le_availability
    {γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ : ℝ}
    (_hγ : 0 < γ0) (hW : 0 < W) (hN : 0 ≤ N) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s)
    (hc : 0 < c) (hf : 0 < f) (hR : 0 < R) (hh : 0 < h) (hβ : 0 ≤ β)
    (hψ0 : 0 ≤ ψ) (hψ_lt : ψ < horizonBeamwidth R h) :
    coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ ≤
      contactAngleCDF N (maxZenithAngle R h ψ) := by
  rw [coverageProb_def]
  obtain ⟨hφ0, hφ_lt, _⟩ :=
    coverageProb_bounds_aux (μLos := μLos) (σLos := σLos) (μNlos := μNlos) (σNlos := σNlos)
      (lam := lam) (κ := κ) (P_t := P_t) (G_t := G_t) (G_s := G_s) (c := c) (f := f) (β := β)
      hW hlam hκ hPt hGt hGs hc hf hR hh hβ hψ0 hψ_lt
  have hint_nn :
      0 ≤ ∫ φ in (0 : ℝ)..maxZenithAngle R h ψ,
        excessGainCDF (losProb β R h φ) μLos σLos μNlos σNlos
            (excessGainThreshold γ0
              (avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos
                (maxZenithAngle R h ψ))
              W P_t G_t G_s c f R h φ) *
          contactAnglePDF N φ := by
    refine intervalIntegral.integral_nonneg hφ0 (fun φ hφ => ?_)
    have hp0 : 0 ≤ losProb β R h φ := le_of_lt (losProb_pos β R h φ)
    have hp1 : losProb β R h φ ≤ 1 := losProb_le_one hβ hR hh hφ.1 (lt_of_le_of_lt hφ.2 hφ_lt)
    have hF_nn :
        0 ≤ excessGainCDF (losProb β R h φ) μLos σLos μNlos σNlos
          (excessGainThreshold γ0
            (avgInterference lam R κ P_t G_t G_s c f h β μLos σLos μNlos σNlos
              (maxZenithAngle R h ψ))
            W P_t G_t G_s c f R h φ) :=
      excessGainCDF_nonneg hp0 hp1 μLos σLos μNlos σNlos _
    have hα := orbitRatio_pos hR hh
    have harccos_le : Real.arccos (orbitRatio R h) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (le_of_lt hα)
    have hpdf_nn : 0 ≤ contactAnglePDF N φ :=
      contactAnglePDF_nonneg hN hφ.1 (by linarith [hφ.2, hφ_lt, Real.pi_pos])
    exact mul_nonneg hF_nn hpdf_nn
  linarith

lemma coverageProb_le_one
    {γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ : ℝ}
    (hγ : 0 < γ0) (hW : 0 < W) (hN : 0 < N) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ)
    (hPt : 0 < P_t) (hGt : 0 < G_t) (hGs : 0 < G_s)
    (hc : 0 < c) (hf : 0 < f) (hR : 0 < R) (hh : 0 < h) (hβ : 0 ≤ β)
    (hψ0 : 0 ≤ ψ) (hψ_lt : ψ < horizonBeamwidth R h) :
    coverageProb γ0 N lam R κ P_t G_t G_s c f h W β μLos σLos μNlos σNlos ψ ≤ 1 := by
  have h1 := coverageProb_le_availability
    (γ0 := γ0) (N := N) (lam := lam) (R := R) (κ := κ) (P_t := P_t) (G_t := G_t) (G_s := G_s)
    (c := c) (f := f) (h := h) (W := W) (β := β) (μLos := μLos) (σLos := σLos)
    (μNlos := μNlos) (σNlos := σNlos) (ψ := ψ)
    hγ hW (le_of_lt hN) hlam hκ hPt hGt hGs hc hf hR hh hβ hψ0 hψ_lt
  have hφ0 := maxZenithAngle_nonneg hR hh hψ0
  have hφ_lt := maxZenithAngle_lt_pi_div_two hR hh hψ0
  by_cases h0 : maxZenithAngle R h ψ = 0
  · rw [h0, contactAngleCDF_zero] at h1
    linarith
  · have hpos : 0 < maxZenithAngle R h ψ := lt_of_le_of_ne hφ0 (Ne.symm h0)
    have hcos : Real.cos (maxZenithAngle R h ψ) < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hpos
    exact le_trans h1 (le_of_lt (contactAngleCDF_lt_one hN hcos))

end Papers.arxiv_2110_06649
