module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06699.AsymmetricCosine
public import Papers.arxiv_2103_06699.DMatrix
public import Papers.arxiv_2103_06699.TwoTorus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Resolubility Set, Coupling Profiles, and Resonance Function Regularity

This module formalizes in Lean under standard Lean axioms Sections 2.1 and 4 (Lemmas 2.1–2.2,
positivity/negativity set integrals, regularity, periodicity, time-reversal symmetry, and the
planar Jacobian of `resonanceFun`) of A. Boscaggin, W. Dambrosio, and D. Papini, *Unbounded
solutions to a system of coupled asymmetric oscillators at resonance* (`arXiv:2103.06699v1`).

## Main declarations

- **Positivity/negativity sets and integrals**: `asymmetricPosSet`, `asymmetricNegSet`,
  `measurableSet_asymmetricPosSet`, `measurableSet_asymmetricNegSet`,
  `volume_asymmetricZeroSet_eq_zero`, `setIntegral_asymmetricCosine_posSet`,
  `setIntegral_asymmetricCosine_negSet`, `setIntegral_asymmetricSine_posSet`,
  `setIntegral_asymmetricSine_negSet`.
- **Coupling profiles `\Lambda_i` and `\Sigma_i` (Lemma 2.1)**:
  `asymmetricSigma_eq_sub_asymmetricCosine`, `hasDerivAt_asymmetricLambda`,
  `contDiff_asymmetricSigma`, `contDiff_asymmetricLambda`, `asymmetricLambda_even`,
  `asymmetricLambda_periodic_two_pi`, `asymmetricSigma_odd`, `asymmetricSigma_periodic_two_pi`,
  `asymmetricSigma_zero`, `asymmetricSigma_pi`, `asymmetricSigma_eq_zero_iff`,
  `asymmetricSigma_neg_on_Ioo`, `strictAntiOn_asymmetricLambda_Icc`,
  `strictMonoOn_asymmetricLambda_neg_Icc`.
- **Resolubility set `\mathcal{R}` (Lemma 2.2)**: `sq_mem_resolubilitySet`,
  `mem_resolubilitySet_sq`, `isOpen_resolubilitySet`, `exists_unique_asymmetricLambda_eq_alpha`,
  `asymmetricLambda_eq_alpha_iff`, `asymmetricSigma_pos_of_neg_mem_Ioo`.
- **Resonance function regularity, periodicity, Jacobian, and time-reversal**:
  `hasDerivAt_scalarResonanceFun`, `deriv_scalarResonanceFun`, `contDiff_scalarResonanceFun`,
  `scalarResonanceFun_periodic`, `scalarResonanceFun_comp_neg`, `contDiff_resonanceFun`,
  `isPlanarTwoPiPeriodic_resonanceFun`, `planarJacobian_resonanceFun_diag`,
  `planarJacobian_resonanceFun_offDiag`, `resonanceFun_timeRev`.

## Source correspondence

- Equations (2.8)–(2.14) (`\label{es-insiemij}`, `\label{eq-intCisuj+}`,
  `\label{eq-espressionesigma}`, `\label{eq-defR}`): `asymmetricPosSet`, `asymmetricNegSet`,
  `setIntegral_asymmetricCosine_posSet`, `asymmetricSigma_eq_sub_asymmetricCosine`.
- Lemma 2.1 (`\label{lem-propLambda}`): `asymmetricLambda_even`,
  `asymmetricLambda_periodic_two_pi`, `strictAntiOn_asymmetricLambda_Icc`,
  `strictMonoOn_asymmetricLambda_neg_Icc`.
- Lemma 2.2 (`\label{lem-risol}`) and Equation (4.13) (`\label{eq-risollambda1}`):
  `sq_mem_resolubilitySet`, `mem_resolubilitySet_sq`, `isOpen_resolubilitySet`,
  `exists_unique_asymmetricLambda_eq_alpha`, `asymmetricLambda_eq_alpha_iff`.
- Section 4 Jacobian (`cor-piccolo`): `hasDerivAt_scalarResonanceFun`,
  `contDiff_scalarResonanceFun`, `contDiff_resonanceFun`, `isPlanarTwoPiPeriodic_resonanceFun`,
  `planarJacobian_resonanceFun_diag`, `planarJacobian_resonanceFun_offDiag`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_06699

/-! ### 1. Positivity/negativity sets `J⁺_{i+1}`, `J⁻_{i+1}` and integrals -/

/-- Positivity set `J⁺ = {t ∈ [0, 2π] : C(θ / n + t) > 0}`. -/
def asymmetricPosSet (n : ℕ) (a b θ : ℝ) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | 0 < asymmetricCosine n a b (θ / (n : ℝ) + t)}

/-- Definitional expansion of `asymmetricPosSet`. -/
theorem asymmetricPosSet_def (n : ℕ) (a b θ : ℝ) :
    asymmetricPosSet n a b θ =
      {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | 0 < asymmetricCosine n a b (θ / (n : ℝ) + t)} := by
  rfl

@[simp, grind =]
theorem mem_asymmetricPosSet_iff {n : ℕ} {a b θ t : ℝ} :
    t ∈ asymmetricPosSet n a b θ ↔
      t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ 0 < asymmetricCosine n a b (θ / (n : ℝ) + t) := by
  rfl

/-- Negativity set `J⁻ = {t ∈ [0, 2π] : C(θ / n + t) < 0}`. -/
def asymmetricNegSet (n : ℕ) (a b θ : ℝ) : Set ℝ :=
  {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | asymmetricCosine n a b (θ / (n : ℝ) + t) < 0}

/-- Definitional expansion of `asymmetricNegSet`. -/
theorem asymmetricNegSet_def (n : ℕ) (a b θ : ℝ) :
    asymmetricNegSet n a b θ =
      {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | asymmetricCosine n a b (θ / (n : ℝ) + t) < 0} := by
  rfl

@[simp, grind =]
theorem mem_asymmetricNegSet_iff {n : ℕ} {a b θ t : ℝ} :
    t ∈ asymmetricNegSet n a b θ ↔
      t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ asymmetricCosine n a b (θ / (n : ℝ) + t) < 0 := by
  rfl

private theorem measurable_asymmetricCosine (n : ℕ) (a b : ℝ) :
    Measurable (asymmetricCosine n a b) := by
  have hmod : Measurable (asymmetricModRep n) := by
    rw [funext (asymmetricModRep_def n)]
    have hfl_mono : Monotone fun x : ℝ ↦ (⌊x⌋ : ℝ) :=
      fun _ _ h ↦ Int.cast_le.mpr (Int.floor_mono h)
    have hfl : Measurable fun t : ℝ ↦
        (⌊(t + asymmetricPeriod n / 2) / asymmetricPeriod n⌋ : ℝ) :=
      hfl_mono.measurable.comp ((measurable_id.add_const _).div_const _)
    exact ((measurable_id.add_const _).sub (hfl.mul_const _)).sub_const _
  have hbase : Measurable (asymmetricCosineBase a b) := by
    rw [funext (asymmetricCosineBase_def a b)]
    refine Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) ?_ ?_
    · exact Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)
    · exact measurable_const.mul <| Real.continuous_sin.measurable.comp <|
        measurable_const.mul (continuous_abs.measurable.sub_const _)
  rw [funext (asymmetricCosine_def n a b)]
  exact hbase.comp hmod

/-- The positivity set `asymmetricPosSet n a b θ` is Lebesgue measurable. -/
theorem measurableSet_asymmetricPosSet (n : ℕ) (a b θ : ℝ) :
    MeasurableSet (asymmetricPosSet n a b θ) := by
  rw [asymmetricPosSet_def]
  exact measurableSet_Icc.inter <| measurableSet_Ioi.preimage
    ((measurable_asymmetricCosine n a b).comp (measurable_const.add measurable_id))

/-- The negativity set `asymmetricNegSet n a b θ` is Lebesgue measurable. -/
theorem measurableSet_asymmetricNegSet (n : ℕ) (a b θ : ℝ) :
    MeasurableSet (asymmetricNegSet n a b θ) := by
  rw [asymmetricNegSet_def]
  exact measurableSet_Icc.inter <| measurableSet_Iio.preimage
    ((measurable_asymmetricCosine n a b).comp (measurable_const.add measurable_id))

/-- The zero set `{t ∈ [0, 2π] : C(θ / n + t) = 0}` has Lebesgue measure zero. -/
theorem volume_asymmetricZeroSet_eq_zero {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (θ : ℝ) :
    MeasureTheory.volume
      {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
        asymmetricCosine n a b (θ / (n : ℝ) + t) = 0} = 0 := by
  obtain ⟨C, hC, hsub⟩ := exists_measure_sublevel_asymmetricCosine_le h
  set Z : Set ℝ :=
    {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | asymmetricCosine n a b (θ / (n : ℝ) + t) = 0}
  have hle : ∀ δ > 0, MeasureTheory.volume Z ≤ ENNReal.ofReal (C * δ) := fun δ hδ ↦ by
    have hsub_set : Z ⊆ {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
        |asymmetricCosine n a b (θ / (n : ℝ) + t)| ≤ δ} :=
      fun t ht ↦ ⟨ht.1, by rw [ht.2, abs_zero]; exact hδ.le⟩
    exact (MeasureTheory.measure_mono hsub_set).trans (hsub δ hδ (θ / (n : ℝ)))
  by_contra hne
  by_cases htop : MeasureTheory.volume Z = ⊤
  · have := hle 1 zero_lt_one; rw [htop, top_le_iff] at this; exact ENNReal.ofReal_ne_top this
  · set r : ℝ := (MeasureTheory.volume Z).toReal
    have hr : 0 < r := ENNReal.toReal_pos hne htop
    have hlt : ENNReal.ofReal (C * (r / (2 * C))) < MeasureTheory.volume Z := by
      rw [show C * (r / (2 * C)) = r / 2 by field_simp [hC.ne'], ← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith)
    exact (lt_of_le_of_lt (hle (r / (2 * C)) (by positivity)) hlt).false

private theorem setIntegral_asymmetricPosSet_of_periodic
    {n : ℕ} {a_next b_next : ℝ} (h_next : IsResonantPair n a_next b_next)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (asymmetricPeriod n)) (θ θ_next : ℝ) :
    ∫ t in asymmetricPosSet n a_next b_next θ_next, f (θ / (n : ℝ) + t) =
      (n : ℝ) * ∫ u in ((θ - θ_next) / (n : ℝ) - Real.pi / (2 * Real.sqrt a_next))..
        ((θ - θ_next) / (n : ℝ) + Real.pi / (2 * Real.sqrt a_next)), f u := by
  set τ := asymmetricPeriod n
  set c := Real.pi / (2 * Real.sqrt a_next)
  have hτ_pos : 0 < τ := asymmetricPeriod_pos h_next.n_pos
  have hc_lt : c < τ / 2 := h_next.half_pos_lt_half_period
  set S : Set ℝ := {t : ℝ | 0 < asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t)}
  have hS_meas : MeasurableSet S := (isOpen_lt continuous_const
    ((continuous_asymmetricCosine h_next).comp
      (continuous_const.add continuous_id))).measurableSet
  set g : ℝ → ℝ := S.indicator fun r ↦ f (θ / (n : ℝ) + r)
  have hg_per : Function.Periodic g τ := fun t ↦ by
    have hmem : t + τ ∈ S ↔ t ∈ S := by
      change 0 < asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + (t + τ)) ↔
        0 < asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t)
      rw [show θ_next / (n : ℝ) + (t + τ) = (θ_next / (n : ℝ) + t) + τ by ring,
        asymmetricCosine_periodic n a_next b_next]
    dsimp only [g]
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem (hmem.mpr ht), Set.indicator_of_mem ht,
        show θ / (n : ℝ) + (t + τ) = (θ / (n : ℝ) + t) + τ by ring, hf_per]
    · rw [Set.indicator_of_notMem (mt hmem.mp ht), Set.indicator_of_notMem ht]
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g MeasureTheory.volume u v := fun u v ↦ by
    have hc : IntervalIntegrable (fun r ↦ f (θ / (n : ℝ) + r)) MeasureTheory.volume u v :=
      (hf_cont.comp (continuous_const.add continuous_id)).intervalIntegrable u v
    exact ⟨hc.1.indicator hS_meas, hc.2.indicator hS_meas⟩
  have hpos_eq :
      asymmetricPosSet n a_next b_next θ_next = Set.Icc (0 : ℝ) (2 * Real.pi) ∩ S := by
    ext t; simp [mem_asymmetricPosSet_iff, S]
  have hstep1 : ∫ t in asymmetricPosSet n a_next b_next θ_next, f (θ / (n : ℝ) + t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), g t := by
    rw [hpos_eq, ← MeasureTheory.setIntegral_indicator hS_meas,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hstep2 : ∫ t in (0 : ℝ)..(2 * Real.pi), g t = (n : ℝ) * ∫ t in (0 : ℝ)..τ, g t := by
    have hz := hg_per.intervalIntegral_add_zsmul_eq (n : ℤ) 0 fun u v ↦ hg_int u v
    simp only [zero_add, zsmul_eq_mul, Int.cast_natCast] at hz
    rwa [asymmetricPeriod_nsmul_eq h_next.n_pos] at hz
  have hstep3 : ∫ t in (0 : ℝ)..τ, g t =
      ∫ t in (-(τ / 2) - θ_next / (n : ℝ))..(τ / 2 - θ_next / (n : ℝ)), g t := by
    have hp := hg_per.intervalIntegral_add_eq (-(τ / 2) - θ_next / (n : ℝ)) 0
    rw [zero_add, show -(τ / 2) - θ_next / (n : ℝ) + τ = τ / 2 - θ_next / (n : ℝ) by ring] at hp
    exact hp.symm
  have hstep4 : ∫ t in (-(τ / 2) - θ_next / (n : ℝ))..(τ / 2 - θ_next / (n : ℝ)), g t =
      ∫ s in (-(τ / 2))..(τ / 2),
        (Set.Ioo (-c) c).indicator (fun r ↦ f ((θ - θ_next) / (n : ℝ) + r)) s := by
    rw [show ∫ t in (-(τ / 2) - θ_next / (n : ℝ))..(τ / 2 - θ_next / (n : ℝ)), g t =
        ∫ s in (-(τ / 2))..(τ / 2), g (s - θ_next / (n : ℝ)) by simp [sub_eq_add_neg]]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith [hτ_pos] : -(τ / 2) ≤ τ / 2)] at hs
    have hmem : s - θ_next / (n : ℝ) ∈ S ↔ s ∈ Set.Ioo (-c) c := by
      change 0 < asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + (s - θ_next / (n : ℝ))) ↔
        s ∈ Set.Ioo (-c) c
      rw [show θ_next / (n : ℝ) + (s - θ_next / (n : ℝ)) = s by ring,
        asymmetricCosine_pos_iff_on_Icc h_next hs, abs_lt, Set.mem_Ioo]
    dsimp only [g]
    by_cases hsm : s ∈ Set.Ioo (-c) c
    · rw [Set.indicator_of_mem (hmem.mpr hsm), Set.indicator_of_mem hsm,
        show θ / (n : ℝ) + (s - θ_next / (n : ℝ)) = (θ - θ_next) / (n : ℝ) + s by ring]
    · rw [Set.indicator_of_notMem (mt hmem.mp hsm), Set.indicator_of_notMem hsm]
  have hstep5 :
      ∫ s in (-(τ / 2))..(τ / 2),
          (Set.Ioo (-c) c).indicator (fun r ↦ f ((θ - θ_next) / (n : ℝ) + r)) s =
        ∫ u in ((θ - θ_next) / (n : ℝ) - c)..((θ - θ_next) / (n : ℝ) + c), f u := by
    rw [intervalIntegral.integral_of_le (by linarith [hτ_pos] : -(τ / 2) ≤ τ / 2),
      MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      show Set.Ioc (-(τ / 2)) (τ / 2) ∩ Set.Ioo (-c) c = Set.Ioo (-c) c from
        Set.inter_eq_right.mpr fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le
        (by linarith [div_pos Real.pi_pos (mul_pos two_pos h_next.sqrt_a_pos)] : -c ≤ c)]
    simp [add_comm, sub_eq_add_neg]
  rw [hstep1, hstep2, hstep3, hstep4, hstep5]

private theorem setIntegral_asymmetricNegSet_add_posSet
    {n : ℕ} {a_next b_next : ℝ} (h_next : IsResonantPair n a_next b_next)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (θ θ_next : ℝ) :
    (∫ t in asymmetricPosSet n a_next b_next θ_next, f (θ / (n : ℝ) + t)) +
        (∫ t in asymmetricNegSet n a_next b_next θ_next, f (θ / (n : ℝ) + t)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  set I := Set.Icc (0 : ℝ) (2 * Real.pi)
  set P := asymmetricPosSet n a_next b_next θ_next
  set N := asymmetricNegSet n a_next b_next θ_next
  set Z : Set ℝ := {t ∈ I | asymmetricCosine n a_next b_next (θ_next / (n : ℝ) + t) = 0}
  let g : ℝ → ℝ := fun t ↦ f (θ / (n : ℝ) + t)
  have hg_int : MeasureTheory.IntegrableOn g I :=
    (hf_cont.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_Icc
  have hP_sub : P ⊆ I := fun t ht ↦ (mem_asymmetricPosSet_iff.mp ht).1
  have hN_sub : N ⊆ I := fun t ht ↦ (mem_asymmetricNegSet_iff.mp ht).1
  have hPN_disj : Disjoint P N := Set.disjoint_left.mpr fun t htP htN ↦
    lt_asymm (mem_asymmetricPosSet_iff.mp htP).2 (mem_asymmetricNegSet_iff.mp htN).2
  have hPN_eq : I \ Z = P ∪ N := by
    ext t; constructor
    · rintro ⟨htI, htZ⟩
      rcases lt_or_gt_of_ne (fun h ↦ htZ ⟨htI, h⟩) with hlt | hgt
      · exact Or.inr (mem_asymmetricNegSet_iff.mpr ⟨htI, hlt⟩)
      · exact Or.inl (mem_asymmetricPosSet_iff.mpr ⟨htI, hgt⟩)
    · rintro (htP | htN)
      · exact ⟨hP_sub htP, fun htZ ↦ ne_of_gt (mem_asymmetricPosSet_iff.mp htP).2 htZ.2⟩
      · exact ⟨hN_sub htN, fun htZ ↦ ne_of_lt (mem_asymmetricNegSet_iff.mp htN).2 htZ.2⟩
  have hZ_meas : MeasurableSet Z := measurableSet_Icc.inter <|
    (measurableSet_singleton (0 : ℝ)).preimage
      ((measurable_asymmetricCosine n a_next b_next).comp (measurable_const.add measurable_id))
  have hdiff := MeasureTheory.setIntegral_sdiff hZ_meas hg_int (fun t ht ↦ ht.1)
  rw [hPN_eq, MeasureTheory.setIntegral_union hPN_disj
    (measurableSet_asymmetricNegSet n a_next b_next θ_next)
    (hg_int.mono_set hP_sub) (hg_int.mono_set hN_sub),
    MeasureTheory.setIntegral_measure_zero g (volume_asymmetricZeroSet_eq_zero h_next θ_next),
    sub_zero] at hdiff
  change (∫ t in P, g t) + ∫ t in N, g t = _
  rw [hdiff, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hper : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    change f (θ / (n : ℝ) + (t + 2 * Real.pi)) = f (θ / (n : ℝ) + t)
    rw [show θ / (n : ℝ) + (t + 2 * Real.pi) = (θ / (n : ℝ) + t) + 2 * Real.pi by ring, hf_per]
  have hshift := hper.intervalIntegral_add_eq (-(θ / (n : ℝ))) 0
  rw [zero_add] at hshift
  rw [← hshift]
  simp [g, add_comm]

private theorem hasDerivAt_asymmetricLambda_aux
    {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (a_next t : ℝ) :
    HasDerivAt (asymmetricLambda n a b a_next)
      ((asymmetricCosine n a b (t / (n : ℝ) + Real.pi / (2 * Real.sqrt a_next)) -
        asymmetricCosine n a b (t / (n : ℝ) - Real.pi / (2 * Real.sqrt a_next))) /
          (n : ℝ)) t := by
  set c := Real.pi / (2 * Real.sqrt a_next)
  have harg : HasDerivAt (fun s : ℝ ↦ s / (n : ℝ)) (1 / (n : ℝ)) t := by
    simpa using (hasDerivAt_id t).div_const (n : ℝ)
  have h1 := (hasDerivAt_asymmetricCosinePrim h (t / (n : ℝ) + c)).comp t (harg.add_const c)
  have h2 := (hasDerivAt_asymmetricCosinePrim h (t / (n : ℝ) - c)).comp t (harg.sub_const c)
  rw [show asymmetricLambda n a b a_next = fun s ↦
      asymmetricCosinePrim n a b (s / (n : ℝ) + c) -
        asymmetricCosinePrim n a b (s / (n : ℝ) - c) from
    funext (asymmetricLambda_def n a b a_next)]
  exact (h1.sub h2).congr_deriv (by ring)

/-- Formula
`\Sigma_i(t) = C_i(t / n + \pi / (2 \sqrt{a_{i+1}})) - C_i(t / n - \pi / (2 \sqrt{a_{i+1}}))`
(`\label{eq-espressionesigma}`). -/
theorem asymmetricSigma_eq_sub_asymmetricCosine
    {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (a_next t : ℝ) :
    asymmetricSigma n a b a_next t =
      asymmetricCosine n a b (t / (n : ℝ) + Real.pi / (2 * Real.sqrt a_next)) -
        asymmetricCosine n a b (t / (n : ℝ) - Real.pi / (2 * Real.sqrt a_next)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.n_pos.ne'
  rw [asymmetricSigma_def, (hasDerivAt_asymmetricLambda_aux h a_next t).deriv]
  field_simp [hn]

/-- Integral of `C_i(\theta_i / n + t)` over `J^+_{i+1}` (`\label{eq-intCisuj+}`). -/
theorem setIntegral_asymmetricCosine_posSet
    {n : ℕ} {a b a_next b_next : ℝ} (h : IsResonantPair n a b)
    (h_next : IsResonantPair n a_next b_next) (θ θ_next : ℝ) :
    ∫ t in asymmetricPosSet n a_next b_next θ_next, asymmetricCosine n a b (θ / (n : ℝ) + t) =
      (n : ℝ) * asymmetricLambda n a b a_next (θ - θ_next) := by
  rw [setIntegral_asymmetricPosSet_of_periodic h_next (continuous_asymmetricCosine h)
      (asymmetricCosine_periodic n a b) θ θ_next,
    integral_asymmetricCosine_eq_sub_prim h, ← asymmetricLambda_def]

/-- Integral of `C_i(\theta_i / n + t)` over `J^-_{i+1}`. -/
theorem setIntegral_asymmetricCosine_negSet
    {n : ℕ} {a b a_next b_next : ℝ} (h : IsResonantPair n a b)
    (h_next : IsResonantPair n a_next b_next) (θ θ_next : ℝ) :
    ∫ t in asymmetricNegSet n a_next b_next θ_next, asymmetricCosine n a b (θ / (n : ℝ) + t) =
      2 * (n : ℝ) * asymmetricAlpha a b -
        (n : ℝ) * asymmetricLambda n a b a_next (θ - θ_next) := by
  have hsum := setIntegral_asymmetricNegSet_add_posSet h_next (continuous_asymmetricCosine h)
    (asymmetricCosine_periodic_two_pi n h.n_pos a b) θ θ_next
  rw [setIntegral_asymmetricCosine_posSet h h_next, integral_asymmetricCosine_two_pi h] at hsum
  linarith

/-- Integral of `S_i(\theta_i / n + t)` over `J^+_{i+1}`. -/
theorem setIntegral_asymmetricSine_posSet
    {n : ℕ} {a b a_next b_next : ℝ} (h : IsResonantPair n a b)
    (h_next : IsResonantPair n a_next b_next) (θ θ_next : ℝ) :
    ∫ t in asymmetricPosSet n a_next b_next θ_next, asymmetricSine n a b (θ / (n : ℝ) + t) =
      (n : ℝ) * asymmetricSigma n a b a_next (θ - θ_next) := by
  rw [setIntegral_asymmetricPosSet_of_periodic h_next (continuous_asymmetricSine h)
      (asymmetricSine_periodic n a b) θ θ_next,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_asymmetricCosine h u)
      ((continuous_asymmetricSine h).intervalIntegrable _ _),
    ← asymmetricSigma_eq_sub_asymmetricCosine h]

/-- Integral of `S_i(\theta_i / n + t)` over `J^-_{i+1}`. -/
theorem setIntegral_asymmetricSine_negSet
    {n : ℕ} {a b a_next b_next : ℝ} (h : IsResonantPair n a b)
    (h_next : IsResonantPair n a_next b_next) (θ θ_next : ℝ) :
    ∫ t in asymmetricNegSet n a_next b_next θ_next, asymmetricSine n a b (θ / (n : ℝ) + t) =
      -(n : ℝ) * asymmetricSigma n a b a_next (θ - θ_next) := by
  have hsum := setIntegral_asymmetricNegSet_add_posSet h_next (continuous_asymmetricSine h)
    (asymmetricSine_periodic_two_pi n h.n_pos a b) θ θ_next
  rw [setIntegral_asymmetricSine_posSet h h_next, integral_asymmetricSine_two_pi h] at hsum
  linarith

/-! ### 2. Properties of `\Lambda_i` and `\Sigma_i` (Lemma 2.1) -/

/-- Derivative of `\Lambda_i`: `\Lambda_i'(t) = \Sigma_i(t) / n`. -/
theorem hasDerivAt_asymmetricLambda {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (a_next t : ℝ) :
    HasDerivAt (asymmetricLambda n a b a_next) (asymmetricSigma n a b a_next t / (n : ℝ)) t := by
  rw [asymmetricSigma_eq_sub_asymmetricCosine h a_next t]
  exact hasDerivAt_asymmetricLambda_aux h a_next t

/-- `C^2` regularity of `\Sigma_i`. -/
theorem contDiff_asymmetricSigma {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (a_next : ℝ) :
    ContDiff ℝ 2 (asymmetricSigma n a b a_next) := by
  rw [show asymmetricSigma n a b a_next = fun t ↦
      asymmetricCosine n a b (t / (n : ℝ) + Real.pi / (2 * Real.sqrt a_next)) -
        asymmetricCosine n a b (t / (n : ℝ) - Real.pi / (2 * Real.sqrt a_next)) from
    funext (asymmetricSigma_eq_sub_asymmetricCosine h a_next)]
  exact ((contDiff_asymmetricCosine h).comp
      ((contDiff_id.div_const (n : ℝ)).add contDiff_const)).sub
    ((contDiff_asymmetricCosine h).comp ((contDiff_id.div_const (n : ℝ)).sub contDiff_const))

/-- `C^3` regularity of `\Lambda_i`. -/
theorem contDiff_asymmetricLambda {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (a_next : ℝ) :
    ContDiff ℝ 3 (asymmetricLambda n a b a_next) := by
  rw [show asymmetricLambda n a b a_next = fun t ↦
      asymmetricCosinePrim n a b (t / (n : ℝ) + Real.pi / (2 * Real.sqrt a_next)) -
        asymmetricCosinePrim n a b (t / (n : ℝ) - Real.pi / (2 * Real.sqrt a_next)) from
    funext (asymmetricLambda_def n a b a_next)]
  exact ((contDiff_asymmetricCosinePrim h).comp
      ((contDiff_id.div_const (n : ℝ)).add contDiff_const)).sub
    ((contDiff_asymmetricCosinePrim h).comp ((contDiff_id.div_const (n : ℝ)).sub contDiff_const))

/-- `\Lambda_i` is an even function. -/
theorem asymmetricLambda_even {n : ℕ} (hn : 0 < n) (a b a_next t : ℝ) :
    asymmetricLambda n a b a_next (-t) = asymmetricLambda n a b a_next t := by
  set c := Real.pi / (2 * Real.sqrt a_next)
  rw [asymmetricLambda_def, asymmetricLambda_def,
    show -t / (n : ℝ) + c = -(t / (n : ℝ) - c) by ring,
    show -t / (n : ℝ) - c = -(t / (n : ℝ) + c) by ring,
    asymmetricCosinePrim_odd hn, asymmetricCosinePrim_odd hn]
  ring

/-- `\Lambda_i` is `2\pi`-periodic. -/
theorem asymmetricLambda_periodic_two_pi {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (a_next : ℝ) : Function.Periodic (asymmetricLambda n a b a_next) (2 * Real.pi) := fun t ↦ by
  set c := Real.pi / (2 * Real.sqrt a_next)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.n_pos.ne'
  have hper : (t + 2 * Real.pi) / (n : ℝ) = t / (n : ℝ) + asymmetricPeriod n := by
    rw [asymmetricPeriod_def]; field_simp [hn]
  rw [asymmetricLambda_def, asymmetricLambda_def, hper,
    show t / (n : ℝ) + asymmetricPeriod n + c = (t / (n : ℝ) + c) + asymmetricPeriod n by ring,
    show t / (n : ℝ) + asymmetricPeriod n - c = (t / (n : ℝ) - c) + asymmetricPeriod n by ring,
    asymmetricCosinePrim_add_period h, asymmetricCosinePrim_add_period h]
  ring

/-- `\Sigma_i` is an odd function. -/
theorem asymmetricSigma_odd {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (a_next t : ℝ) :
    asymmetricSigma n a b a_next (-t) = -asymmetricSigma n a b a_next t := by
  set c := Real.pi / (2 * Real.sqrt a_next)
  rw [asymmetricSigma_eq_sub_asymmetricCosine h, asymmetricSigma_eq_sub_asymmetricCosine h,
    show -t / (n : ℝ) + c = -(t / (n : ℝ) - c) by ring,
    show -t / (n : ℝ) - c = -(t / (n : ℝ) + c) by ring,
    asymmetricCosine_even h.n_pos, asymmetricCosine_even h.n_pos]
  ring

/-- `\Sigma_i` is `2\pi`-periodic. -/
theorem asymmetricSigma_periodic_two_pi {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (a_next : ℝ) : Function.Periodic (asymmetricSigma n a b a_next) (2 * Real.pi) := fun t ↦ by
  set c := Real.pi / (2 * Real.sqrt a_next)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.n_pos.ne'
  have hper : (t + 2 * Real.pi) / (n : ℝ) = t / (n : ℝ) + asymmetricPeriod n := by
    rw [asymmetricPeriod_def]; field_simp [hn]
  rw [asymmetricSigma_eq_sub_asymmetricCosine h, asymmetricSigma_eq_sub_asymmetricCosine h, hper,
    show t / (n : ℝ) + asymmetricPeriod n + c = (t / (n : ℝ) + c) + asymmetricPeriod n by ring,
    show t / (n : ℝ) + asymmetricPeriod n - c = (t / (n : ℝ) - c) + asymmetricPeriod n by ring,
    asymmetricCosine_periodic n a b, asymmetricCosine_periodic n a b]

/-- `\Sigma_i(0) = 0`. -/
theorem asymmetricSigma_zero {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (a_next : ℝ) :
    asymmetricSigma n a b a_next 0 = 0 := by
  have hodd := asymmetricSigma_odd h a_next 0; rw [neg_zero] at hodd; linarith

/-- `\Sigma_i(\pi) = 0`. -/
theorem asymmetricSigma_pi {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) (a_next : ℝ) :
    asymmetricSigma n a b a_next Real.pi = 0 := by
  have hper := (asymmetricSigma_periodic_two_pi h a_next).sub_eq Real.pi
  rw [show Real.pi - 2 * Real.pi = -Real.pi by ring, asymmetricSigma_odd h] at hper
  linarith

private theorem asymmetricCosine_abs_modRep {n : ℕ} (hn : 0 < n) (a b t : ℝ) :
    asymmetricCosine n a b t = asymmetricCosine n a b |asymmetricModRep n t| := by
  set τ := asymmetricPeriod n
  set k : ℤ := ⌊(t + τ / 2) / τ⌋
  have hmod : t = asymmetricModRep n t + (k : ℝ) * τ := by
    dsimp [τ]; rw [asymmetricModRep_def]; ring
  have hper : Function.Periodic (asymmetricCosine n a b) τ := asymmetricCosine_periodic n a b
  have hper_k : asymmetricCosine n a b (asymmetricModRep n t + (k : ℝ) * τ) =
      asymmetricCosine n a b (asymmetricModRep n t) := by
    simpa [zsmul_eq_mul] using hper.int_mul k (asymmetricModRep n t)
  conv_lhs => rw [hmod, hper_k]
  rcases le_total 0 (asymmetricModRep n t) with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0, asymmetricCosine_even hn]

private theorem asymmetricCosine_eq_iff {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    (u v : ℝ) :
    asymmetricCosine n a b u = asymmetricCosine n a b v ↔
      ∃ k : ℤ, u = v + (k : ℝ) * asymmetricPeriod n ∨
        u = -v + (k : ℝ) * asymmetricPeriod n := by
  set τ := asymmetricPeriod n
  have hper : Function.Periodic (asymmetricCosine n a b) τ := asymmetricCosine_periodic n a b
  constructor
  · intro heq
    set u₀ := asymmetricModRep n u; set v₀ := asymmetricModRep n v
    set ku : ℤ := ⌊(u + τ / 2) / τ⌋; set kv : ℤ := ⌊(v + τ / 2) / τ⌋
    have hu_mem := asymmetricModRep_mem_Ico h.n_pos u
    have hv_mem := asymmetricModRep_mem_Ico h.n_pos v
    have hu_eq : u = u₀ + (ku : ℝ) * τ := by dsimp [u₀, τ]; rw [asymmetricModRep_def]; ring
    have hv_eq : v = v₀ + (kv : ℝ) * τ := by dsimp [v₀, τ]; rw [asymmetricModRep_def]; ring
    rw [asymmetricCosine_abs_modRep h.n_pos a b u,
      asymmetricCosine_abs_modRep h.n_pos a b v] at heq
    have habs : |u₀| = |v₀| := (strictAntiOn_asymmetricCosine_Icc h).injOn
      ⟨abs_nonneg u₀, abs_le.mpr ⟨hu_mem.1, hu_mem.2.le⟩⟩
      ⟨abs_nonneg v₀, abs_le.mpr ⟨hv_mem.1, hv_mem.2.le⟩⟩ heq
    rcases abs_eq_abs.mp habs with huv | huv
    · exact ⟨ku - kv, Or.inl (by push_cast; linarith)⟩
    · exact ⟨ku + kv, Or.inr (by push_cast; linarith)⟩
  · rintro ⟨k, rfl | rfl⟩
    · simpa [zsmul_eq_mul] using hper.int_mul k v
    · have hk : asymmetricCosine n a b (-v + (k : ℝ) * τ) = asymmetricCosine n a b (-v) := by
        simpa [zsmul_eq_mul] using hper.int_mul k (-v)
      rw [hk, asymmetricCosine_even h.n_pos]

private theorem half_n_lt_sqrt_and_bounds {n : ℕ} (hn : 0 < n) {a_next : ℝ}
    (ha_next : (n : ℝ) ^ 2 / 4 < a_next) :
    0 < Real.pi / (2 * Real.sqrt a_next) ∧
      2 * (Real.pi / (2 * Real.sqrt a_next)) < asymmetricPeriod n := by
  have hsa_pos : 0 < Real.sqrt a_next :=
    Real.sqrt_pos.mpr (lt_of_le_of_lt (by positivity) ha_next)
  have hhalf : (n : ℝ) / 2 < Real.sqrt a_next := (Real.lt_sqrt (by positivity)).mpr <| by
    rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]; exact ha_next
  have h2c_lt : 2 * (Real.pi / (2 * Real.sqrt a_next)) < asymmetricPeriod n := by
    rw [asymmetricPeriod_def, show 2 * (Real.pi / (2 * Real.sqrt a_next)) =
      Real.pi / Real.sqrt a_next by ring, div_lt_div_iff₀ hsa_pos (Nat.cast_pos.mpr hn)]
    nlinarith [Real.pi_pos]
  exact ⟨div_pos Real.pi_pos (mul_pos two_pos hsa_pos), h2c_lt⟩

/-- Zero set characterization: `\Sigma_i(t) = 0 \iff t \in \pi \mathbb{Z}` when
`a_{i+1} > n^2 / 4`. -/
theorem asymmetricSigma_eq_zero_iff {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    {a_next : ℝ} (ha_next : (n : ℝ) ^ 2 / 4 < a_next) (t : ℝ) :
    asymmetricSigma n a b a_next t = 0 ↔ ∃ k : ℤ, t = (k : ℝ) * Real.pi := by
  set τ := asymmetricPeriod n; set c := Real.pi / (2 * Real.sqrt a_next)
  obtain ⟨hc_pos, h2c_lt⟩ := half_n_lt_sqrt_and_bounds h.n_pos ha_next
  have hτ_pos : 0 < τ := asymmetricPeriod_pos h.n_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.n_pos
  have hnτ : (n : ℝ) * τ = 2 * Real.pi := asymmetricPeriod_nsmul_eq h.n_pos
  rw [asymmetricSigma_eq_sub_asymmetricCosine h, sub_eq_zero, asymmetricCosine_eq_iff h]
  constructor
  · rintro ⟨k, h1 | h2⟩
    · exfalso
      rcases le_or_gt k 0 with hk | hk
      · linarith [mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hk) hτ_pos.le]
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith [le_mul_of_one_le_left hτ_pos.le hk1]
    · refine ⟨k, ?_⟩
      have h2t : 2 * t = (k : ℝ) * ((n : ℝ) * τ) := by
        have := congrArg (fun x ↦ (n : ℝ) * x) (show 2 * (t / (n : ℝ)) = (k : ℝ) * τ by linarith)
        field_simp [hn_pos.ne'] at this; linarith
      rw [hnτ] at h2t; linarith
  · rintro ⟨k, rfl⟩; refine ⟨k, Or.inr ?_⟩; rw [asymmetricPeriod_def]; ring

/-- `\Sigma_i(t) < 0` on `(0, \pi)` when `a_{i+1} > n^2 / 4`. -/
theorem asymmetricSigma_neg_on_Ioo {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    {a_next : ℝ} (ha_next : (n : ℝ) ^ 2 / 4 < a_next) {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    asymmetricSigma n a b a_next t < 0 := by
  set τ := asymmetricPeriod n; set c := Real.pi / (2 * Real.sqrt a_next)
  obtain ⟨hc_pos, h2c_lt⟩ := half_n_lt_sqrt_and_bounds h.n_pos ha_next
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.n_pos
  set t₀ : ℝ := Real.pi - (n : ℝ) * c
  have ht₀_mem : t₀ ∈ Set.Ioo 0 Real.pi := by
    have h1 := mul_pos hn_pos hc_pos
    have h2 := mul_lt_mul_of_pos_left h2c_lt hn_pos
    rw [asymmetricPeriod_nsmul_eq h.n_pos] at h2
    exact ⟨by linarith, by linarith⟩
  have ht₀_neg : asymmetricSigma n a b a_next t₀ < 0 := by
    have hplus : t₀ / (n : ℝ) + c = τ / 2 := by
      dsimp [τ, t₀]; rw [asymmetricPeriod_def]; field_simp [hn_pos.ne']; ring
    have habs_lt : |t₀ / (n : ℝ) - c| < τ / 2 := by
      rw [show t₀ / (n : ℝ) - c = τ / 2 - 2 * c by linarith, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have heven_abs : asymmetricCosine n a b (t₀ / (n : ℝ) - c) =
        asymmetricCosine n a b |t₀ / (n : ℝ) - c| := by
      rcases le_total 0 (t₀ / (n : ℝ) - c) with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, asymmetricCosine_even h.n_pos]
    have hlt := (strictAntiOn_asymmetricCosine_Icc h)
      ⟨abs_nonneg _, habs_lt.le⟩ ⟨by linarith [hc_pos, h2c_lt], le_refl _⟩ habs_lt
    rw [asymmetricSigma_eq_sub_asymmetricCosine h, hplus, heven_abs]; linarith
  have hne_zero : ∀ s ∈ Set.Ioo 0 Real.pi, asymmetricSigma n a b a_next s ≠ 0 := by
    intro s hs heq
    obtain ⟨k, rfl⟩ := (asymmetricSigma_eq_zero_iff h ha_next s).mp heq
    have hk0 : (0 : ℤ) < k :=
      Int.cast_pos.mp (pos_of_mul_pos_left hs.1 Real.pi_pos.le)
    have hk1 : k < 1 := by exact_mod_cast (by nlinarith [hs.2, Real.pi_pos] : (k : ℝ) < 1)
    omega
  by_contra hle
  have hge := lt_of_le_of_ne (not_lt.mp hle) (hne_zero t ht).symm
  have hcont : Continuous (asymmetricSigma n a b a_next) :=
    (contDiff_asymmetricSigma h a_next).continuous
  rcases le_total t t₀ with htt₀ | ht₀t
  · obtain ⟨s, hs, heq⟩ :=
      intermediate_value_Icc' htt₀ hcont.continuousOn ⟨ht₀_neg.le, hge.le⟩
    exact hne_zero s ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 ht₀_mem.2⟩ heq
  · obtain ⟨s, hs, heq⟩ :=
      intermediate_value_Icc ht₀t hcont.continuousOn ⟨ht₀_neg.le, hge.le⟩
    exact hne_zero s ⟨lt_of_lt_of_le ht₀_mem.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩ heq

/-- `\Lambda_i` is strictly decreasing on `[0, \pi]` when `a_{i+1} > n^2 / 4`. -/
theorem strictAntiOn_asymmetricLambda_Icc {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    {a_next : ℝ} (ha_next : (n : ℝ) ^ 2 / 4 < a_next) :
    StrictAntiOn (asymmetricLambda n a b a_next) (Set.Icc 0 Real.pi) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
    (contDiff_asymmetricLambda h a_next).continuous.continuousOn fun t ht ↦ ?_
  rw [interior_Icc] at ht; rw [(hasDerivAt_asymmetricLambda h a_next t).deriv]
  exact div_neg_of_neg_of_pos (asymmetricSigma_neg_on_Ioo h ha_next ht) (Nat.cast_pos.mpr h.n_pos)

/-- `\Lambda_i` is strictly increasing on `[-\pi, 0]` when `a_{i+1} > n^2 / 4`. -/
theorem strictMonoOn_asymmetricLambda_neg_Icc {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b)
    {a_next : ℝ} (ha_next : (n : ℝ) ^ 2 / 4 < a_next) :
    StrictMonoOn (asymmetricLambda n a b a_next) (Set.Icc (-Real.pi) 0) := fun x hx y hy hxy ↦ by
  rw [← asymmetricLambda_even h.n_pos a b a_next x, ← asymmetricLambda_even h.n_pos a b a_next y]
  exact strictAntiOn_asymmetricLambda_Icc h ha_next
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

/-! ### 3. Resolubility set `\mathcal{R}` (Lemma 2.2) -/

/-- `(n^2, a_2) \in \mathcal{R}` for every `a_2 > n^2 / 4` (Lemma 2.2). -/
theorem sq_mem_resolubilitySet {n : ℕ} (hn : 0 < n) {a₂ : ℝ} (ha₂ : (n : ℝ) ^ 2 / 4 < a₂) :
    ((n : ℝ) ^ 2, a₂) ∈ resolubilitySet n := by
  have hnsq : (n : ℝ) ^ 2 / 4 < (n : ℝ) ^ 2 := by
    linarith [show (0 : ℝ) < (n : ℝ) ^ 2 by positivity]
  have hpair := isResonantPair_resonantPartner hn hnsq
  have hb_eq : (n : ℝ) ^ 2 = resonantPartner n ((n : ℝ) ^ 2) := hpair.eq_of_a_eq_sq rfl
  have hα := hpair.asymmetricAlpha_sq rfl
  obtain ⟨hc_pos, h2c_lt⟩ := half_n_lt_sqrt_and_bounds hn ha₂
  set c := Real.pi / (2 * Real.sqrt a₂)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnc_lt : (n : ℝ) * c < Real.pi := by
    have := mul_lt_mul_of_pos_left h2c_lt hn_pos; linarith [asymmetricPeriod_nsmul_eq hn]
  have hsin : 0 < Real.sin ((n : ℝ) * c) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hn_pos hc_pos) hnc_lt
  have hprim : ∀ x : ℝ, asymmetricCosinePrim n ((n : ℝ) ^ 2) (resonantPartner n ((n : ℝ) ^ 2)) x =
      Real.sin ((n : ℝ) * x) / (n : ℝ) := fun x ↦ by
    rw [asymmetricCosinePrim_def,
      intervalIntegral.integral_congr (g := fun s ↦ Real.cos ((n : ℝ) * s)) fun s _ ↦ by
        rw [← hb_eq, asymmetricCosine_symm_eq_cos hn s],
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ Real.sin ((n : ℝ) * s) / (n : ℝ))
        (f' := fun s : ℝ ↦ Real.cos ((n : ℝ) * s)) (fun s _ ↦ by
          have ha : HasDerivAt (fun u : ℝ ↦ (n : ℝ) * u) (n : ℝ) s := by
            simpa using (hasDerivAt_id s).const_mul (n : ℝ)
          refine (ha.sin.div_const (n : ℝ)).congr_deriv ?_; field_simp [hn_pos.ne'])
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp
  have hL0 : 0 < asymmetricLambda n ((n : ℝ) ^ 2) (resonantPartner n ((n : ℝ) ^ 2)) a₂ 0 := by
    rw [asymmetricLambda_def, zero_div, zero_add, zero_sub, hprim, hprim, mul_neg, Real.sin_neg]
    rw [show Real.sin ((n : ℝ) * c) / (n : ℝ) - (-Real.sin ((n : ℝ) * c)) / (n : ℝ) =
      2 * Real.sin ((n : ℝ) * c) / (n : ℝ) by ring]
    positivity
  have hLpi :
      asymmetricLambda n ((n : ℝ) ^ 2) (resonantPartner n ((n : ℝ) ^ 2)) a₂ Real.pi < 0 := by
    rw [asymmetricLambda_def, hprim, hprim,
      show (n : ℝ) * (Real.pi / (n : ℝ) + c) = Real.pi + (n : ℝ) * c by field_simp [hn_pos.ne'],
      show (n : ℝ) * (Real.pi / (n : ℝ) - c) = Real.pi - (n : ℝ) * c by field_simp [hn_pos.ne'],
      Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_sub]
    rw [show (0 * Real.cos ((n : ℝ) * c) + (-1) * Real.sin ((n : ℝ) * c)) / (n : ℝ) -
        Real.sin ((n : ℝ) * c) / (n : ℝ) = -(2 * Real.sin ((n : ℝ) * c) / (n : ℝ)) by ring]
    linarith [div_pos (mul_pos two_pos hsin) hn_pos]
  exact mem_resolubilitySet_iff.mpr ⟨hnsq, ha₂, hα ▸ hLpi, hα ▸ hL0⟩

/-- `(a_1, n^2) \in \mathcal{R}` for every `a_1 > n^2 / 4` (Lemma 2.2). -/
theorem mem_resolubilitySet_sq {n : ℕ} (hn : 0 < n) {a₁ : ℝ} (ha₁ : (n : ℝ) ^ 2 / 4 < a₁) :
    (a₁, (n : ℝ) ^ 2) ∈ resolubilitySet n := by
  have hnsq : (n : ℝ) ^ 2 / 4 < (n : ℝ) ^ 2 := by
    linarith [show (0 : ℝ) < (n : ℝ) ^ 2 by positivity]
  have hpair₁ := isResonantPair_resonantPartner hn ha₁
  set b₁ := resonantPartner n a₁; set τ := asymmetricPeriod n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_eq : Real.pi / (2 * Real.sqrt ((n : ℝ) ^ 2)) = τ / 4 := by
    dsimp [τ]; rw [Real.sqrt_sq hn_pos.le, asymmetricPeriod_def]; ring
  have hpi_eq : Real.pi / (n : ℝ) = τ / 2 := by dsimp [τ]; rw [asymmetricPeriod_def]; ring
  have hL0 : asymmetricLambda n a₁ b₁ ((n : ℝ) ^ 2) 0 =
      2 * asymmetricCosinePrim n a₁ b₁ (τ / 4) := by
    rw [asymmetricLambda_def, hc_eq, zero_div, zero_add, zero_sub,
      asymmetricCosinePrim_odd hn]
    ring
  have hLpi : asymmetricLambda n a₁ b₁ ((n : ℝ) ^ 2) Real.pi =
      2 * asymmetricAlpha a₁ b₁ - asymmetricLambda n a₁ b₁ ((n : ℝ) ^ 2) 0 := by
    rw [asymmetricLambda_def, hc_eq, hpi_eq, hL0, show τ / 2 + τ / 4 = -(τ / 4) + τ by ring,
      show τ / 2 - τ / 4 = τ / 4 by ring, asymmetricCosinePrim_add_period hpair₁,
      asymmetricCosinePrim_odd hn]; ring
  have hanti := strictAntiOn_asymmetricLambda_Icc hpair₁ hnsq
    ⟨le_refl _, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_refl _⟩ Real.pi_pos
  exact mem_resolubilitySet_iff.mpr ⟨ha₁, hnsq, by linarith, by linarith⟩

private theorem continuousAt_asymmetricCosineBase {a₀ b₀ u : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    ContinuousAt (fun p : ℝ × ℝ ↦ asymmetricCosineBase p.1 p.2 u) (a₀, b₀) := by
  have hsa₀ : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha₀
  let g₁ : ℝ × ℝ → ℝ := fun p ↦ Real.cos (Real.sqrt p.1 * u)
  let g₂ : ℝ × ℝ → ℝ := fun p ↦
    -Real.sqrt (p.1 / p.2) * Real.sin (Real.sqrt p.2 * (|u| - Real.pi / (2 * Real.sqrt p.1)))
  have hinv_cont : ContinuousAt (fun p : ℝ × ℝ ↦ Real.pi / (2 * Real.sqrt p.1)) (a₀, b₀) :=
    continuousAt_const.div (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
      continuousAt_fst)) (mul_ne_zero two_ne_zero hsa₀.ne')
  have hg₁_cont : ContinuousAt g₁ (a₀, b₀) := (Real.continuous_cos.comp
    ((Real.continuous_sqrt.comp continuous_fst).mul continuous_const)).continuousAt
  have hg₂_cont : ContinuousAt g₂ (a₀, b₀) := (Real.continuous_sqrt.continuousAt.comp
    (continuousAt_fst.div continuousAt_snd hb₀.ne')).neg.mul <|
    Real.continuous_sin.continuousAt.comp <|
      (Real.continuous_sqrt.continuousAt.comp continuousAt_snd).mul
        (continuousAt_const.sub hinv_cont)
  rcases lt_trichotomy |u| (Real.pi / (2 * Real.sqrt a₀)) with hlt | heq | hgt
  · exact hg₁_cont.congr <| (hinv_cont.eventually (Ioi_mem_nhds hlt)).mono fun p hp ↦ by
      dsimp only
      rw [asymmetricCosineBase_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hp.le).elim]
  · have hzero₁ : g₁ (a₀, b₀) = 0 := by
      dsimp [g₁]
      rcases abs_eq (div_nonneg Real.pi_pos.le (by positivity)) |>.mp heq with hpos | hneg
      · rw [hpos, show Real.sqrt a₀ * (Real.pi / (2 * Real.sqrt a₀)) = Real.pi / 2 by
          field_simp [hsa₀.ne'], Real.cos_pi_div_two]
      · rw [hneg, mul_neg, show Real.sqrt a₀ * (Real.pi / (2 * Real.sqrt a₀)) = Real.pi / 2 by
          field_simp [hsa₀.ne'], Real.cos_neg, Real.cos_pi_div_two]
    have hzero₂ : g₂ (a₀, b₀) = 0 := by
      dsimp [g₂]; rw [heq, sub_self, mul_zero, Real.sin_zero, mul_zero]
    rw [ContinuousAt, asymmetricCosineBase_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot heq.le).elim]
    change Filter.Tendsto (fun p : ℝ × ℝ ↦ asymmetricCosineBase p.1 p.2 u) (nhds (a₀, b₀))
      (nhds (g₁ (a₀, b₀)))
    rw [hzero₁, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (hzero₁ ▸ hg₁_cont.tendsto) ε hε,
      Metric.tendsto_nhds.mp (hzero₂ ▸ hg₂_cont.tendsto) ε hε] with p hp1 hp2
    rw [asymmetricCosineBase_def]; split_ifs
    · simpa [Real.dist_eq] using hp1
    · simpa [g₂, Real.dist_eq, abs_mul] using hp2
  · exact hg₂_cont.congr <| (hinv_cont.eventually (Iio_mem_nhds hgt)).mono fun p hp ↦ by
      dsimp only
      rw [asymmetricCosineBase_def,
        ite_eq_right_iff.mpr fun hle ↦ absurd hp (not_lt_of_ge hle)]

private theorem continuousOn_resonantPartner {n : ℕ} (hn : 0 < n) :
    ContinuousOn (resonantPartner n) {a : ℝ | (n : ℝ) ^ 2 / 4 < a} := fun a₀ ha₀ ↦ by
  have hsa₀_pos : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr (lt_of_le_of_lt (by positivity) ha₀)
  have h1 : (n : ℝ) / 2 < Real.sqrt a₀ :=
    (Real.lt_sqrt (by positivity)).mpr
      (by rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]; exact ha₀)
  have hsub_pos : 0 < 2 / (n : ℝ) - 1 / Real.sqrt a₀ := by
    have h2 : 1 / Real.sqrt a₀ < 2 / (n : ℝ) :=
      (div_lt_div_iff₀ hsa₀_pos (Nat.cast_pos.mpr hn)).mpr (by linarith)
    linarith
  have hres : ContinuousAt (resonantPartner n) a₀ := by
    rw [funext (resonantPartner_def n)]
    exact ((continuousAt_const.sub (continuousAt_const.div Real.continuous_sqrt.continuousAt
      hsa₀_pos.ne')).inv₀ hsub_pos.ne').pow 2
  exact hres.continuousWithinAt

private theorem continuousOn_asymmetricCosinePrim_param {n : ℕ} (hn : 0 < n) {x : ℝ × ℝ → ℝ}
    (hx_cont : ContinuousOn x {q : ℝ × ℝ | (n : ℝ) ^ 2 / 4 < q.1 ∧ (n : ℝ) ^ 2 / 4 < q.2}) :
    ContinuousOn (fun q : ℝ × ℝ ↦ asymmetricCosinePrim n q.1 (resonantPartner n q.1) (x q))
      {q : ℝ × ℝ | (n : ℝ) ^ 2 / 4 < q.1 ∧ (n : ℝ) ^ 2 / 4 < q.2} := by
  set U : Set (ℝ × ℝ) := {q : ℝ × ℝ | (n : ℝ) ^ 2 / 4 < q.1 ∧ (n : ℝ) ^ 2 / 4 < q.2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  intro q₀ hq₀
  refine ContinuousAt.continuousWithinAt ?_
  have hx_at := hx_cont.continuousAt (hU_open.mem_nhds hq₀)
  have hb_at : ContinuousAt (fun q : ℝ × ℝ ↦ resonantPartner n q.1) q₀ :=
    ((continuousOn_resonantPartner hn).continuousAt
      ((isOpen_lt continuous_const continuous_id).mem_nhds hq₀.1)).comp continuousAt_fst
  have hpair₀ := isResonantPair_resonantPartner hn hq₀.1
  let b₀ := resonantPartner n q₀.1
  set M : ℝ := max 1 (Real.sqrt ((q₀.1 + 1) / (b₀ / 2)))
  have hC_bound : ∀ᶠ q in nhds q₀, ∀ s : ℝ,
      ‖asymmetricCosine n q.1 (resonantPartner n q.1) s‖ ≤ M := by
    have hbev := (hU_open.eventually_mem hq₀).and
      ((continuousAt_fst.eventually (ge_mem_nhds (by linarith : q₀.1 < q₀.1 + 1))).and
        (hb_at.eventually (le_mem_nhds (by linarith [hpair₀.b_pos] : b₀ / 2 < b₀))))
    filter_upwards [hbev] with q ⟨hqU, hq1_le, hb_ge⟩ s
    rw [Real.norm_eq_abs]
    refine (abs_asymmetricCosine_le (isResonantPair_resonantPartner hn hqU.1) s).trans
      (max_le (le_max_left _ _) (le_max_of_le_right (Real.sqrt_le_sqrt
        (div_le_div₀ (by linarith [hpair₀.a_pos]) hq1_le (half_pos hpair₀.b_pos) hb_ge))))
  have hfixed : Filter.Tendsto (fun q : ℝ × ℝ ↦
        ∫ s in (0 : ℝ)..(x q₀), asymmetricCosine n q.1 (resonantPartner n q.1) s) (nhds q₀)
      (nhds (∫ s in (0 : ℝ)..(x q₀), asymmetricCosine n q₀.1 (resonantPartner n q₀.1) s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      ((hU_open.eventually_mem hq₀).mono fun q hqU ↦
        (continuous_asymmetricCosine
          (isResonantPair_resonantPartner hn hqU.1)).aestronglyMeasurable)
      (hC_bound.mono fun _ hq ↦ Filter.Eventually.of_forall fun s _ ↦ hq s)
      intervalIntegrable_const (Filter.Eventually.of_forall fun s _ ↦ ?_)
    have hcomp := ContinuousAt.comp (f := fun q : ℝ × ℝ ↦ (q.1, resonantPartner n q.1))
      (continuousAt_asymmetricCosineBase (u := asymmetricModRep n s) hpair₀.a_pos hpair₀.b_pos)
      (continuousAt_fst.prodMk hb_at)
    simpa only [Function.comp_def, asymmetricCosine_def] using hcomp.tendsto
  have htail : Filter.Tendsto (fun q : ℝ × ℝ ↦
        ∫ s in (x q₀)..(x q), asymmetricCosine n q.1 (resonantPartner n q.1) s)
      (nhds q₀) (nhds 0) := by
    have hnorm : Filter.Tendsto (fun q : ℝ × ℝ ↦ M * |x q - x q₀|) (nhds q₀) (nhds 0) := by
      simpa [sub_self, abs_zero, mul_zero] using (tendsto_const_nhds (x := M)).mul
        ((hx_at.tendsto.sub (tendsto_const_nhds (x := x q₀))).abs)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hnorm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hC_bound.mono fun _ hq ↦
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ hq s))
  have heq_sum :
      (fun q : ℝ × ℝ ↦ asymmetricCosinePrim n q.1 (resonantPartner n q.1) (x q)) =ᶠ[nhds q₀]
      fun q : ℝ × ℝ ↦ (∫ s in (0 : ℝ)..(x q₀), asymmetricCosine n q.1 (resonantPartner n q.1) s) +
        ∫ s in (x q₀)..(x q), asymmetricCosine n q.1 (resonantPartner n q.1) s := by
    filter_upwards [hU_open.eventually_mem hq₀] with q hqU
    have hp := isResonantPair_resonantPartner hn hqU.1
    rw [asymmetricCosinePrim_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_asymmetricCosine hp).intervalIntegrable 0 (x q₀))
      ((continuous_asymmetricCosine hp).intervalIntegrable (x q₀) (x q))).symm
  rw [ContinuousAt, asymmetricCosinePrim_def]
  exact Filter.Tendsto.congr' heq_sum.symm (by simpa using hfixed.add htail)

private theorem continuousOn_asymmetricLambda_param {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ asymmetricLambda n q.1 (resonantPartner n q.1) q.2 t)
      {q : ℝ × ℝ | (n : ℝ) ^ 2 / 4 < q.1 ∧ (n : ℝ) ^ 2 / 4 < q.2} := by
  have hc_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Real.pi / (2 * Real.sqrt q.2))
      {q : ℝ × ℝ | (n : ℝ) ^ 2 / 4 < q.1 ∧ (n : ℝ) ^ 2 / 4 < q.2} := fun q hq ↦
    (continuousAt_const.div (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
      continuousAt_snd)) (mul_ne_zero two_ne_zero
      (Real.sqrt_pos.mpr (lt_of_le_of_lt (by positivity) hq.2)).ne')).continuousWithinAt
  exact ((continuousOn_asymmetricCosinePrim_param hn (continuousOn_const.add hc_cont)).sub
    (continuousOn_asymmetricCosinePrim_param hn (continuousOn_const.sub hc_cont))).congr
    fun q _ ↦ asymmetricLambda_def n q.1 (resonantPartner n q.1) q.2 t

/-- The resolubility set `\mathcal{R}` is open in `\mathbb{R}^2`. -/
theorem isOpen_resolubilitySet {n : ℕ} (hn : 0 < n) : IsOpen (resolubilitySet n) := by
  set U : Set (ℝ × ℝ) := {q : ℝ × ℝ | (n : ℝ) ^ 2 / 4 < q.1 ∧ (n : ℝ) ^ 2 / 4 < q.2}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  have hα :
      ContinuousOn (fun q : ℝ × ℝ ↦ asymmetricAlpha q.1 (resonantPartner n q.1)) U := by
    intro q hq
    have hp := isResonantPair_resonantPartner hn hq.1
    have hfst : ContinuousAt (Prod.fst : ℝ × ℝ → ℝ) q := continuousAt_fst
    have hres := ((continuousOn_resonantPartner hn).continuousAt
      ((isOpen_lt continuous_const continuous_id).mem_nhds hq.1)).comp hfst
    have hsq := Real.continuous_sqrt.continuousAt.comp hfst
    have hca : ContinuousAt (fun p : ℝ × ℝ ↦ asymmetricAlpha p.1 (resonantPartner n p.1)) q := by
      rw [show (fun p : ℝ × ℝ ↦ asymmetricAlpha p.1 (resonantPartner n p.1)) =
          fun p ↦ 1 / Real.sqrt p.1 - Real.sqrt p.1 / resonantPartner n p.1 from
        funext fun p ↦ asymmetricAlpha_def p.1 (resonantPartner n p.1)]
      exact (continuousAt_const.div hsq hp.sqrt_a_pos.ne').sub (hsq.div hres hp.b_pos.ne')
    exact hca.continuousWithinAt
  have heq : resolubilitySet n =
      (U ∩ (fun q : ℝ × ℝ ↦ asymmetricLambda n q.1 (resonantPartner n q.1) q.2 Real.pi -
        asymmetricAlpha q.1 (resonantPartner n q.1)) ⁻¹' Set.Iio 0) ∩
      (U ∩ (fun q : ℝ × ℝ ↦ asymmetricAlpha q.1 (resonantPartner n q.1) -
        asymmetricLambda n q.1 (resonantPartner n q.1) q.2 0) ⁻¹' Set.Iio 0) := by
    ext q; simp only [mem_resolubilitySet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_preimage, Set.mem_Iio, sub_lt_zero, U]; tauto
  rw [heq]
  exact (((continuousOn_asymmetricLambda_param hn Real.pi).sub hα).isOpen_inter_preimage hU
    isOpen_Iio).inter
    ((hα.sub (continuousOn_asymmetricLambda_param hn 0)).isOpen_inter_preimage hU isOpen_Iio)

/-- Existence and uniqueness of `\Lambda_1^* \in (0, \pi)` solving `\Lambda_1(\Lambda_1^*) =
\alpha_1` when `(a_1, a_2) \in \mathcal{R}` (`\label{eq-risollambda1}`). -/
theorem exists_unique_asymmetricLambda_eq_alpha
    {n : ℕ} {a₁ b₁ a₂ : ℝ} (h₁ : IsResonantPair n a₁ b₁)
    (hR : (a₁, a₂) ∈ resolubilitySet n) :
    ∃! t₀ ∈ Set.Ioo 0 Real.pi, asymmetricLambda n a₁ b₁ a₂ t₀ = asymmetricAlpha a₁ b₁ := by
  obtain ⟨_, ha₂, hpi, h0⟩ := mem_resolubilitySet_iff.mp hR
  rw [← h₁.eq_resonantPartner] at hpi h0
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' Real.pi_pos.le
    (contDiff_asymmetricLambda h₁ a₂).continuous.continuousOn ⟨hpi.le, h0.le⟩
  have ht₀_Ioo : t₀ ∈ Set.Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne ht₀_mem.1 (fun heq ↦ by rw [← heq] at ht₀_eq; linarith),
     lt_of_le_of_ne ht₀_mem.2 (fun heq ↦ by rw [heq] at ht₀_eq; linarith)⟩
  refine ⟨t₀, ⟨ht₀_Ioo, ht₀_eq⟩, fun t ⟨ht_Ioo, ht_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_asymmetricLambda_Icc h₁ ha₂).injOn
    ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩ ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩ (ht_eq.trans ht₀_eq.symm)

/-- Full solution set of `\Lambda_1(t) = \alpha_1` in terms of `t₀ \in (0, \pi)`
(`\label{eq-risollambda1}`). -/
theorem asymmetricLambda_eq_alpha_iff
    {n : ℕ} {a₁ b₁ a₂ : ℝ} (h₁ : IsResonantPair n a₁ b₁)
    (ha₂ : (n : ℝ) ^ 2 / 4 < a₂) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 Real.pi)
    (hsol : asymmetricLambda n a₁ b₁ a₂ t₀ = asymmetricAlpha a₁ b₁) (t : ℝ) :
    asymmetricLambda n a₁ b₁ a₂ t = asymmetricAlpha a₁ b₁ ↔
      ∃ m : ℤ, t = t₀ + 2 * (m : ℝ) * Real.pi ∨ t = -t₀ + 2 * (m : ℝ) * Real.pi := by
  have hper := asymmetricLambda_periodic_two_pi h₁ a₂
  constructor
  · intro ht
    set m : ℤ := ⌊(t + Real.pi) / (2 * Real.pi)⌋
    set u : ℝ := t - 2 * (m : ℝ) * Real.pi
    have hu_mem : u ∈ Set.Ico (-Real.pi) Real.pi := by
      have hle' := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((t + Real.pi) / (2 * Real.pi)))
      have hlt' := (div_lt_iff₀ Real.two_pi_pos).mp
        (Int.lt_floor_add_one ((t + Real.pi) / (2 * Real.pi)))
      exact ⟨by linarith, by linarith⟩
    have hLu : asymmetricLambda n a₁ b₁ a₂ |u| = asymmetricLambda n a₁ b₁ a₂ t := by
      rw [show t = u + (m : ℝ) * (2 * Real.pi) by dsimp [u]; ring, hper.int_mul]
      rcases le_total 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]
      · rw [abs_of_nonpos hu0, asymmetricLambda_even h₁.n_pos]
    have habs_eq : |u| = t₀ := (strictAntiOn_asymmetricLambda_Icc h₁ ha₂).injOn
      ⟨abs_nonneg u, abs_le.mpr ⟨hu_mem.1, hu_mem.2.le⟩⟩ ⟨ht₀.1.le, ht₀.2.le⟩
      (hLu.trans (ht.trans hsol.symm))
    rcases abs_eq ht₀.1.le |>.mp habs_eq with hu | hu
    · exact ⟨m, Or.inl (by dsimp [u] at hu; linarith)⟩
    · exact ⟨m, Or.inr (by dsimp [u] at hu; linarith)⟩
  · rintro ⟨m, rfl | rfl⟩
    · rw [show t₀ + 2 * (m : ℝ) * Real.pi = t₀ + (m : ℝ) * (2 * Real.pi) by ring,
        hper.int_mul, hsol]
    · rw [show -t₀ + 2 * (m : ℝ) * Real.pi = -t₀ + (m : ℝ) * (2 * Real.pi) by ring,
        hper.int_mul, asymmetricLambda_even h₁.n_pos, hsol]

/-- At the reflected root `-t₀` for `t₀ \in (0, \pi)`, `\Sigma_1(-t₀) > 0`. -/
theorem asymmetricSigma_pos_of_neg_mem_Ioo
    {n : ℕ} {a₁ b₁ a₂ : ℝ} (h₁ : IsResonantPair n a₁ b₁) (ha₂ : (n : ℝ) ^ 2 / 4 < a₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 Real.pi) :
    0 < asymmetricSigma n a₁ b₁ a₂ (-t₀) := by
  rw [asymmetricSigma_odd h₁]; exact neg_pos.mpr (asymmetricSigma_neg_on_Ioo h₁ ha₂ ht₀)

/-! ### 4. Regularity, periodicity, Jacobian, and time-reversal of `resonanceFun` -/

/-- Derivative of the scalar resonance function `\Phi_i` (`\label{proof6}`). -/
theorem hasDerivAt_scalarResonanceFun
    {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) {p : ℝ → ℝ} (hp : Continuous p) (θ : ℝ) :
    HasDerivAt (scalarResonanceFun n a b p)
      (-(asymmetricGamma n a / (2 * (n : ℝ))) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricSine n a b (θ / (n : ℝ) + t) * p t) θ := by
  let μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let F : ℝ → ℝ → ℝ := fun x t ↦ asymmetricCosine n a b (x / (n : ℝ) + t) * p t
  let F' : ℝ → ℝ → ℝ := fun x t ↦ (asymmetricSine n a b (x / (n : ℝ) + t) / (n : ℝ)) * p t
  let bound : ℝ → ℝ := fun t ↦ (Real.sqrt a / (n : ℝ)) * |p t|
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr h.n_pos
  have hint : HasDerivAt (fun x ↦ ∫ t, F x t ∂μ) (∫ t, F' θ t ∂μ) θ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (bound := bound)
      (F := F) (F' := F') (x₀ := θ) (s := Set.univ)
      Filter.univ_mem (Filter.Eventually.of_forall fun x ↦
        ((continuous_asymmetricCosine h).comp (continuous_const.add continuous_id) |>.mul
          hp).aestronglyMeasurable)
      (((continuous_asymmetricCosine h).comp (continuous_const.add continuous_id) |>.mul
        hp).continuousOn.integrableOn_Icc (μ := MeasureTheory.volume) |>.mono_set
          Set.Ioc_subset_Icc_self)
      ((((continuous_asymmetricSine h).comp (continuous_const.add continuous_id) |>.div_const _)
        |>.mul hp).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t x _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hn_pos]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (abs_asymmetricSine_le h _) hn_pos.le) (abs_nonneg _))
      ((continuous_const.mul (continuous_abs.comp hp)).continuousOn.integrableOn_Icc
        (μ := MeasureTheory.volume) |>.mono_set Set.Ioc_subset_Icc_self)
      (Filter.Eventually.of_forall fun t x _ ↦ by
        have harg : HasDerivAt (fun u : ℝ ↦ u / (n : ℝ) + t) (1 / (n : ℝ)) x := by
          simpa using ((hasDerivAt_id x).div_const (n : ℝ)).add_const t
        exact (((hasDerivAt_asymmetricCosine h (x / (n : ℝ) + t)).comp x harg).mul_const
          (p t)).congr_deriv (by ring))).2
  have hscal := hint.const_mul (-(asymmetricGamma n a / 2))
  have hfn : (fun x : ℝ ↦ -(asymmetricGamma n a / 2) * ∫ t, F x t ∂μ) =
      scalarResonanceFun n a b p := by
    ext x; rw [scalarResonanceFun_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [hfn] at hscal
  refine hscal.congr_deriv ?_
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hpul : ∫ t in (0 : ℝ)..(2 * Real.pi), F' θ t = (1 / (n : ℝ)) *
      ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricSine n a b (θ / (n : ℝ) + t) * p t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [F']; ring
  rw [hpul]; ring

/-- Explicit formula for `deriv (scalarResonanceFun n a b p)`. -/
theorem deriv_scalarResonanceFun
    {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) {p : ℝ → ℝ} (hp : Continuous p) (θ : ℝ) :
    deriv (scalarResonanceFun n a b p) θ =
      -(asymmetricGamma n a / (2 * (n : ℝ))) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricSine n a b (θ / (n : ℝ) + t) * p t :=
  (hasDerivAt_scalarResonanceFun h hp θ).deriv

/-- `C^1` regularity of `scalarResonanceFun`. -/
theorem contDiff_scalarResonanceFun
    {n : ℕ} {a b : ℝ} (h : IsResonantPair n a b) {p : ℝ → ℝ} (hp : Continuous p) :
    ContDiff ℝ 1 (scalarResonanceFun n a b p) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun θ ↦ (hasDerivAt_scalarResonanceFun h hp θ).differentiableAt, by simp, ?_⟩
  rw [contDiff_zero, show deriv (scalarResonanceFun n a b p) = fun θ ↦
      -(asymmetricGamma n a / (2 * (n : ℝ))) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricSine n a b (θ / (n : ℝ) + t) * p t from
    funext (deriv_scalarResonanceFun h hp)]
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((continuous_asymmetricSine h).comp
        ((continuous_fst.div_const _).add continuous_snd)).mul (hp.comp continuous_snd))
      0 (2 * Real.pi))

/-- `2\pi`-periodicity of `scalarResonanceFun`. -/
theorem scalarResonanceFun_periodic
    {n : ℕ} (hn : 0 < n) (a b : ℝ) (p : ℝ → ℝ) :
    Function.Periodic (scalarResonanceFun n a b p) (2 * Real.pi) := fun θ ↦ by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hper : (θ + 2 * Real.pi) / (n : ℝ) = θ / (n : ℝ) + asymmetricPeriod n := by
    rw [asymmetricPeriod_def]; field_simp [hn_ne]
  rw [scalarResonanceFun_def, scalarResonanceFun_def]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ by
    rw [hper, show θ / (n : ℝ) + asymmetricPeriod n + t = (θ / (n : ℝ) + t) + asymmetricPeriod n
      by ring, asymmetricCosine_periodic n a b]

/-- Time-reversal identity for `scalarResonanceFun`. -/
theorem scalarResonanceFun_comp_neg
    {n : ℕ} (hn : 0 < n) (a b : ℝ) {p : ℝ → ℝ} (hp : Function.Periodic p (2 * Real.pi))
    (θ : ℝ) :
    scalarResonanceFun n a b (fun t ↦ p (-t)) θ = scalarResonanceFun n a b p (-θ) := by
  rw [scalarResonanceFun_def, scalarResonanceFun_def]
  congr 1
  have hcomp := intervalIntegral.integral_comp_neg
    (fun t ↦ asymmetricCosine n a b (θ / (n : ℝ) - t) * p t) (a := 0) (b := 2 * Real.pi)
  simp only [neg_zero] at hcomp
  have hneg : ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricCosine n a b (θ / (n : ℝ) + t) * p (-t) =
      ∫ t in (-(2 * Real.pi))..(0 : ℝ), asymmetricCosine n a b (-θ / (n : ℝ) + t) * p t := by
    rw [show ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricCosine n a b (θ / (n : ℝ) + t) * p (-t) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), asymmetricCosine n a b (θ / (n : ℝ) - (-t)) * p (-t) from
      intervalIntegral.integral_congr fun t _ ↦ by ring_nf, hcomp]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [show θ / (n : ℝ) - t = -(-θ / (n : ℝ) + t) by ring, asymmetricCosine_even hn]
  have hper : Function.Periodic (fun t ↦ asymmetricCosine n a b (-θ / (n : ℝ) + t) * p t)
      (2 * Real.pi) := fun t ↦ by
    dsimp only
    rw [show -θ / (n : ℝ) + (t + 2 * Real.pi) = (-θ / (n : ℝ) + t) + 2 * Real.pi by ring,
      asymmetricCosine_periodic_two_pi n hn a b, hp]
  have hshift := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [neg_add_cancel, zero_add] at hshift
  exact hneg.trans hshift

/-- `C^1` regularity of `resonanceFun`. -/
theorem contDiff_resonanceFun
    {n : ℕ} {a b : Fin 2 → ℝ} (ha : ∀ i, IsResonantPair n (a i) (b i))
    (φ_inf : Fin 2 → ℝ) {p : Fin 2 → ℝ → ℝ} (hp : ∀ i, Continuous (p i)) :
    ContDiff ℝ 1 (resonanceFun n a b φ_inf p) := by
  have heq : resonanceFun n a b φ_inf p =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘ fun θ i ↦
        scalarResonanceFun n (a i) (b i) (p i) (θ i) + asymmetricGamma n (a i) * (n : ℝ) *
          φ_inf i * (asymmetricLambda n (a i) (b i) (a (i + 1)) (θ i - θ (i + 1)) -
            asymmetricAlpha (a i) (b i)) := by ext θ i; simp [resonanceFun_apply]
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  have hpi : ∀ j : Fin 2, ContDiff ℝ 1 (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ j) :=
    fun j ↦ (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j).contDiff (𝕜 := ℝ) (n := 1)
  have hPhi := (contDiff_scalarResonanceFun (ha i) (hp i)).comp (hpi i)
  have hLam := (contDiff_asymmetricLambda (ha i) (a (i + 1))).of_le (m := 1) (by norm_num)
  exact hPhi.add (contDiff_const.mul ((hLam.comp ((hpi i).sub (hpi (i + 1)))).sub contDiff_const))

/-- `resonanceFun` is planar `2\pi`-periodic. -/
theorem isPlanarTwoPiPeriodic_resonanceFun
    {n : ℕ} {a b : Fin 2 → ℝ} (ha : ∀ i, IsResonantPair n (a i) (b i))
    (φ_inf : Fin 2 → ℝ) (p : Fin 2 → ℝ → ℝ) :
    IsPlanarTwoPiPeriodic (resonanceFun n a b φ_inf p) := by
  have hn : 0 < n := (ha 0).n_pos
  have hs0 : ∀ (θ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      (θ + c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = θ 0 + c ∧
      (θ + c • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = θ 1 := fun θ c ↦ by simp
  have hs1 : ∀ (θ : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      (θ + c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = θ 0 ∧
      (θ + c • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = θ 1 + c := fun θ c ↦ by simp
  refine isPlanarTwoPiPeriodic_iff.mpr ⟨fun θ ↦ ?_, fun θ ↦ ?_⟩ <;> ext i <;>
    revert i <;> refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [resonanceFun_apply]
    rw [show (0 : Fin 2) + 1 = 1 by decide, (hs0 θ (2 * Real.pi)).1, (hs0 θ (2 * Real.pi)).2,
      scalarResonanceFun_periodic hn,
      show θ 0 + 2 * Real.pi - θ 1 = (θ 0 - θ 1) + 2 * Real.pi by ring,
      asymmetricLambda_periodic_two_pi (ha 0)]
  · simp only [resonanceFun_apply]
    rw [show (1 : Fin 2) + 1 = 0 by decide, (hs0 θ (2 * Real.pi)).1, (hs0 θ (2 * Real.pi)).2,
      show θ 1 - (θ 0 + 2 * Real.pi) = (θ 1 - θ 0) - 2 * Real.pi by ring,
      (asymmetricLambda_periodic_two_pi (ha 1) (a 0)).sub_eq]
  · simp only [resonanceFun_apply]
    rw [show (0 : Fin 2) + 1 = 1 by decide, (hs1 θ (2 * Real.pi)).1, (hs1 θ (2 * Real.pi)).2,
      show θ 0 - (θ 1 + 2 * Real.pi) = (θ 0 - θ 1) - 2 * Real.pi by ring,
      (asymmetricLambda_periodic_two_pi (ha 0) (a 1)).sub_eq]
  · simp only [resonanceFun_apply]
    rw [show (1 : Fin 2) + 1 = 0 by decide, (hs1 θ (2 * Real.pi)).1, (hs1 θ (2 * Real.pi)).2,
      scalarResonanceFun_periodic hn,
      show θ 1 + 2 * Real.pi - θ 0 = (θ 1 - θ 0) + 2 * Real.pi by ring,
      asymmetricLambda_periodic_two_pi (ha 1)]

/-- Diagonal entries of `planarJacobian (resonanceFun ...)`. -/
theorem planarJacobian_resonanceFun_diag
    {n : ℕ} {a b : Fin 2 → ℝ} (ha : ∀ i, IsResonantPair n (a i) (b i))
    (φ_inf : Fin 2 → ℝ) {p : Fin 2 → ℝ → ℝ} (hp : ∀ i, Continuous (p i))
    (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarJacobian (resonanceFun n a b φ_inf p) θ i i =
      deriv (scalarResonanceFun n (a i) (b i) (p i)) (θ i) +
        asymmetricGamma n (a i) * φ_inf i *
          asymmetricSigma n (a i) (b i) (a (i + 1)) (θ i - θ (i + 1)) := by
  rw [planarJacobian_apply_eq_deriv
    ((contDiff_resonanceFun ha φ_inf hp).differentiable one_ne_zero θ)]
  have hne : i + 1 ≠ i := by fin_cases i <;> decide
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ha i).n_pos.ne'
  rw [show (fun s : ℝ ↦ resonanceFun n a b φ_inf p (θ + s • EuclideanSpace.single i 1) i) =
      fun s : ℝ ↦ scalarResonanceFun n (a i) (b i) (p i) (θ i + s) + asymmetricGamma n (a i) *
        (n : ℝ) * φ_inf i * (asymmetricLambda n (a i) (b i) (a (i + 1))
          (θ i - θ (i + 1) + s) - asymmetricAlpha (a i) (b i)) from
    funext fun s ↦ by simp [resonanceFun_apply, hne, add_sub_right_comm]]
  have hd1 : HasDerivAt (fun s : ℝ ↦ scalarResonanceFun n (a i) (b i) (p i) (θ i + s))
      (deriv (scalarResonanceFun n (a i) (b i) (p i)) (θ i)) 0 := by
    have harg : HasDerivAt (fun s : ℝ ↦ θ i + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (θ i)
    have hb : HasDerivAt (scalarResonanceFun n (a i) (b i) (p i))
        (deriv (scalarResonanceFun n (a i) (b i) (p i)) (θ i)) (θ i + 0) := by
      rw [add_zero, deriv_scalarResonanceFun (ha i) (hp i) (θ i)]
      exact hasDerivAt_scalarResonanceFun (ha i) (hp i) (θ i)
    simpa only [Function.comp_def, mul_one] using hb.comp 0 harg
  have hd2 : HasDerivAt (fun s : ℝ ↦ asymmetricLambda n (a i) (b i) (a (i + 1))
        (θ i - θ (i + 1) + s) - asymmetricAlpha (a i) (b i))
      (asymmetricSigma n (a i) (b i) (a (i + 1)) (θ i - θ (i + 1)) / (n : ℝ)) 0 := by
    have harg : HasDerivAt (fun s : ℝ ↦ θ i - θ (i + 1) + s) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (θ i - θ (i + 1))
    have hb : HasDerivAt (asymmetricLambda n (a i) (b i) (a (i + 1)))
        (asymmetricSigma n (a i) (b i) (a (i + 1)) (θ i - θ (i + 1)) / (n : ℝ))
        (θ i - θ (i + 1) + 0) := by
      rw [add_zero]; exact hasDerivAt_asymmetricLambda (ha i) (a (i + 1)) (θ i - θ (i + 1))
    simpa only [Function.comp_def, mul_one] using
      (hb.comp 0 harg).sub_const (asymmetricAlpha (a i) (b i))
  refine (hd1.add (hd2.const_mul (asymmetricGamma n (a i) * (n : ℝ) * φ_inf i))).deriv.trans ?_
  field_simp [hn]

/-- Off-diagonal entries of `planarJacobian (resonanceFun ...)`. -/
theorem planarJacobian_resonanceFun_offDiag
    {n : ℕ} {a b : Fin 2 → ℝ} (ha : ∀ i, IsResonantPair n (a i) (b i))
    (φ_inf : Fin 2 → ℝ) {p : Fin 2 → ℝ → ℝ} (hp : ∀ i, Continuous (p i))
    (θ : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarJacobian (resonanceFun n a b φ_inf p) θ i (i + 1) =
      -(asymmetricGamma n (a i) * φ_inf i *
        asymmetricSigma n (a i) (b i) (a (i + 1)) (θ i - θ (i + 1))) := by
  rw [planarJacobian_apply_eq_deriv
    ((contDiff_resonanceFun ha φ_inf hp).differentiable one_ne_zero θ)]
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ha i).n_pos.ne'
  rw [show (fun s : ℝ ↦ resonanceFun n a b φ_inf p (θ + s • EuclideanSpace.single (i + 1) 1) i) =
      fun s : ℝ ↦ scalarResonanceFun n (a i) (b i) (p i) (θ i) + asymmetricGamma n (a i) *
        (n : ℝ) * φ_inf i * (asymmetricLambda n (a i) (b i) (a (i + 1))
          (θ i - θ (i + 1) - s) - asymmetricAlpha (a i) (b i)) from
    funext fun s ↦ by simp [resonanceFun_apply, hne, sub_add_eq_sub_sub]]
  have hd2 : HasDerivAt (fun s : ℝ ↦ asymmetricLambda n (a i) (b i) (a (i + 1))
        (θ i - θ (i + 1) - s) - asymmetricAlpha (a i) (b i))
      (-(asymmetricSigma n (a i) (b i) (a (i + 1)) (θ i - θ (i + 1)) / (n : ℝ))) 0 := by
    have harg : HasDerivAt (fun s : ℝ ↦ θ i - θ (i + 1) - s) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (θ i - θ (i + 1))
    have hb : HasDerivAt (asymmetricLambda n (a i) (b i) (a (i + 1)))
        (asymmetricSigma n (a i) (b i) (a (i + 1)) (θ i - θ (i + 1)) / (n : ℝ))
        (θ i - θ (i + 1) - 0) := by
      rw [sub_zero]; exact hasDerivAt_asymmetricLambda (ha i) (a (i + 1)) (θ i - θ (i + 1))
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (hb.comp 0 harg).sub_const (asymmetricAlpha (a i) (b i))
  have htot := (hasDerivAt_const (0 : ℝ) (scalarResonanceFun n (a i) (b i) (p i) (θ i))).add
    (hd2.const_mul (asymmetricGamma n (a i) * (n : ℝ) * φ_inf i))
  refine htot.deriv.trans ?_; field_simp [hn]; ring

/-- Time-reversal identity for `resonanceFun`. -/
theorem resonanceFun_timeRev
    {n : ℕ} (hn : 0 < n) (a b φ_inf : Fin 2 → ℝ)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    resonanceFun n a b φ_inf (fun i t ↦ p i (-t)) θ =
      resonanceFun n a b φ_inf p (-θ) := by
  ext i; simp only [resonanceFun_apply, PiLp.neg_apply]
  rw [scalarResonanceFun_comp_neg hn (a i) (b i) (hp i) (θ i),
    show -θ i - -θ (i + 1) = -(θ i - θ (i + 1)) by ring, asymmetricLambda_even hn]

end Papers.arxiv_2103_06699

end
