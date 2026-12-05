module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Creutz, Nikita Evseev, "An approach to
   metric space valued Sobolev maps via weak* derivatives", arXiv:2106.15449v1,
   https://arxiv.org/abs/2106.15449v1, DOI: https://doi.org/10.1515/agms-2023-0107. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15449.WeakStarCurves
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The $L^\infty([0, 1])$ Weak-$*$ Derivative Counterexample

Formalizes the isometric curve `γ(t)(s) = |t - s|` in `L^∞([0, 1]) ≅ (L¹([0, 1]))*`, proves
that its weak-$*$ derivative `χ_{(0,t)} - χ_{(t,1)}` has pairwise distances `2` and is not
essentially separably valued (hence not Bochner integrable), and refutes the sign-reversed
formula from the source text.

## Main declarations

- `Papers.arxiv_2106_15449.absCurve`, `Papers.arxiv_2106_15449.absCurveDeriv`,
  `Papers.arxiv_2106_15449.absCurveWrongDeriv`.
- `Papers.arxiv_2106_15449.not_hasWeakStarDerivAt_absCurve_wrongSign`.
- `Papers.arxiv_2106_15449.example_absCurve_LInfty_not_essentiallySeparablyValued`,
  `Papers.arxiv_2106_15449.not_aestronglyMeasurable_absCurveDeriv`.

## Source correspondence

Corresponds to Example 2.6 in Section 2.3 (`main.tex`, lines 249–251 of
`arXiv:2106.15449v1`).

## Formalization notes

In `main.tex` line 250, the weak-$*$ derivative of `γ(t)(s) = |t - s|` is stated as
`-χ_{(0,t)} + χ_{(t,1)}`, which has the opposite sign. The true weak-$*$ derivative is
`χ_{(0,t)} - χ_{(t,1)}` (`absCurveDeriv`). We formalize the refutation
`not_hasWeakStarDerivAt_absCurve_wrongSign` and prove the repaired statement in
`example_absCurve_LInfty_not_essentiallySeparablyValued`.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2106_15449

section ExampleLInfty

private lemma integrable_mul_of_bdd {w : ℝ → ℝ} {C : ℝ}
    (hw : AEStronglyMeasurable w (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hbdd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |w s| ≤ C)
    (g : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Integrable (fun s ↦ w s * g s) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine (L1.integrable_coeFn g).bdd_mul (c := C) hw ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simpa [Real.norm_eq_abs] using hbdd s hs

private noncomputable def kernelDual (w : ℝ → ℝ) (C : ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hbdd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |w s| ≤ C) :
    StrongDual ℝ (Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ s in Set.Icc (0 : ℝ) 1, w s * g s
      map_add' := fun g₁ g₂ ↦ by
        have hae : (fun s ↦ w s * (g₁ + g₂) s) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
            fun s ↦ w s * g₁ s + w s * g₂ s :=
          (Lp.coeFn_add g₁ g₂).mono fun s hs ↦ by simp only [hs, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae,
          integral_add (integrable_mul_of_bdd hw hbdd g₁) (integrable_mul_of_bdd hw hbdd g₂)]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hae : (fun s ↦ w s * (c • g) s) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
            fun s ↦ c * (w s * g s) :=
          (Lp.coeFn_smul c g).mono fun s hs ↦ by
            simp only [hs, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_const_mul] }
    C fun g ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |∫ s in Set.Icc (0 : ℝ) 1, w s * g s|
          ≤ ∫ s in Set.Icc (0 : ℝ) 1, |w s * g s| := abs_integral_le_integral_abs
        _ ≤ ∫ s in Set.Icc (0 : ℝ) 1, C * |g s| := by
            refine integral_mono_ae (integrable_mul_of_bdd hw hbdd g).abs
              ((L1.integrable_coeFn g).abs.const_mul C) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbdd s hs) (abs_nonneg _)
        _ = C * ‖g‖ := by
            rw [integral_const_mul, L1.norm_eq_integral_norm]; simp [Real.norm_eq_abs]

private lemma kernelDual_apply (w : ℝ → ℝ) (C : ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hbdd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |w s| ≤ C)
    (g : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    kernelDual w C hw hbdd g = ∫ s in Set.Icc (0 : ℝ) 1, w s * g s :=
  LinearMap.mkContinuous_apply _ _ _ g

private lemma abs_sub_meas (t : ℝ) :
    AEStronglyMeasurable (fun s : ℝ ↦ |t - s|) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (by fun_prop : Continuous fun s : ℝ ↦ |t - s|).aestronglyMeasurable

private lemma abs_sub_bdd (t : ℝ) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, |(|t - s|)| ≤ |t| + 1 := fun s hs ↦ by
  rw [abs_abs]
  calc |t - s| ≤ |t| + |s| := abs_sub _ _
    _ ≤ |t| + 1 := by gcongr; rw [abs_of_nonneg hs.1]; exact hs.2

private lemma step_meas (t a b : ℝ) :
    AEStronglyMeasurable (fun s : ℝ ↦ if s < t then a else b)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (measurable_const.ite measurableSet_Iio measurable_const).aestronglyMeasurable

private lemma step_pm_bdd (t : ℝ) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, |if s < t then (1 : ℝ) else -1| ≤ 1 := fun _ _ ↦ by
  split_ifs <;> norm_num

private lemma step_mp_bdd (t : ℝ) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, |if s < t then (-1 : ℝ) else 1| ≤ 1 := fun _ _ ↦ by
  split_ifs <;> norm_num

/-- The curve `γ : ℝ → (L¹([0, 1]))*` defined by `γ t g = ∫ s in [0, 1], |t - s| g(s) ds`. -/
noncomputable def absCurve : ℝ → StrongDual ℝ (Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  fun t ↦ kernelDual (fun s ↦ |t - s|) (|t| + 1) (abs_sub_meas t) (abs_sub_bdd t)

@[simp, grind =]
theorem absCurve_apply (t : ℝ) (g : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    absCurve t g = ∫ s in Set.Icc (0 : ℝ) 1, |t - s| * g s :=
  kernelDual_apply _ _ _ _ g

/-- The true weak-$*$ derivative `χ_{(0,t)} - χ_{(t,1)}` of `absCurve` in `(L¹([0, 1]))*`, given
by `γ' t g = ∫ s in [0, 1], (if s < t then 1 else -1) g(s) ds`. -/
noncomputable def absCurveDeriv (t : ℝ) :
    StrongDual ℝ (Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  kernelDual (fun s ↦ if s < t then (1 : ℝ) else -1) 1 (step_meas t 1 (-1)) (step_pm_bdd t)

@[simp, grind =]
theorem absCurveDeriv_apply (t : ℝ) (g : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    absCurveDeriv t g = ∫ s in Set.Icc (0 : ℝ) 1, (if s < t then (1 : ℝ) else -1) * g s :=
  kernelDual_apply _ _ _ _ g

/-- The sign-reversed functional `-χ_{(0,t)} + χ_{(t,1)}` from the source erratum,
`γ'_wrong t g = ∫ s in [0, 1], (if s < t then -1 else 1) g(s) ds`. -/
noncomputable def absCurveWrongDeriv (t : ℝ) :
    StrongDual ℝ (Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  kernelDual (fun s ↦ if s < t then (-1 : ℝ) else 1) 1 (step_meas t (-1) 1) (step_mp_bdd t)

@[simp, grind =]
theorem absCurveWrongDeriv_apply (t : ℝ) (g : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    absCurveWrongDeriv t g =
      ∫ s in Set.Icc (0 : ℝ) 1, (if s < t then (-1 : ℝ) else 1) * g s :=
  kernelDual_apply _ _ _ _ g

private lemma measure_Ico_ne_top (a b : ℝ) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ico a b) ≠ ∞ :=
  ((measure_mono (subset_univ _)).trans_lt
    (by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne

private noncomputable def indicatorIcoLp (a b : ℝ) :
    Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  indicatorConstLp 1 measurableSet_Ico (measure_Ico_ne_top a b) (1 : ℝ)

private lemma indicatorIcoLp_coeFn (a b : ℝ) :
    (indicatorIcoLp a b : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) :=
  indicatorConstLp_coeFn

private lemma setIntegral_Ico_const {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ r in Set.Icc (0 : ℝ) 1, (Set.Ico a b).indicator (fun _ ↦ c) r = c * (b - a) := by
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Measure.real_def,
    Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.2 (Ico_subset_Icc_self.trans (Icc_subset_Icc ha hb)),
    Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 hab), smul_eq_mul, mul_comm]

private lemma norm_indicatorIcoLp {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ‖indicatorIcoLp a b‖ = b - a := by
  rw [L1.norm_eq_integral_norm]
  have hae : (fun s ↦ ‖(indicatorIcoLp a b : ℝ → ℝ) s‖) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) :=
    (indicatorIcoLp_coeFn a b).mono fun s hs ↦ by
      dsimp only; rw [hs]; by_cases hmem : s ∈ Set.Ico a b <;> simp [hmem]
  rw [integral_congr_ae hae, setIntegral_Ico_const ha hab hb, one_mul]

private lemma isometry_absCurve_Icc :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (absCurve s) (absCurve t) = dist s t := by
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]; exact this t ht s hs (le_of_not_ge hst)
  rw [dist_eq_norm, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  have hle : ‖absCurve s - absCurve t‖ ≤ t - s := by
    refine ContinuousLinearMap.opNorm_le_bound _ (sub_nonneg.2 hst) fun g ↦ ?_
    have h₁ := integrable_mul_of_bdd (abs_sub_meas s) (abs_sub_bdd s) g
    have h₂ := integrable_mul_of_bdd (abs_sub_meas t) (abs_sub_bdd t) g
    rw [Real.norm_eq_abs, sub_apply, absCurve_apply, absCurve_apply, ← integral_sub h₁ h₂]
    calc |∫ r in Set.Icc (0 : ℝ) 1, |s - r| * g r - |t - r| * g r|
        ≤ ∫ r in Set.Icc (0 : ℝ) 1, |(|s - r| * g r - |t - r| * g r)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ r in Set.Icc (0 : ℝ) 1, (t - s) * |g r| := by
          refine integral_mono (h₁.sub h₂).abs
            ((L1.integrable_coeFn g).abs.const_mul (t - s)) fun r ↦ ?_
          rw [← sub_mul, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          calc |(|s - r| - |t - r|)| ≤ |(s - r) - (t - r)| := abs_abs_sub_abs_le_abs_sub _ _
            _ = |s - t| := by ring_nf
            _ = t - s := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      _ = (t - s) * ‖g‖ := by
          rw [integral_const_mul, L1.norm_eq_integral_norm]; simp [Real.norm_eq_abs]
  refine le_antisymm hle ?_
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  by_cases hs0 : 0 < s
  · let g := indicatorIcoLp 0 s
    have hdiff : (absCurve t - absCurve s) g = (t - s) * s := by
      have hae : (fun r ↦ |t - r| * g r - |s - r| * g r) =ᵐ[μ₀]
          (Set.Ico 0 s).indicator (fun _ ↦ t - s) :=
        (indicatorIcoLp_coeFn 0 s).mono fun r hr ↦ by
          dsimp only; rw [show g r = _ from hr]; by_cases hmem : r ∈ Set.Ico 0 s
          · simp only [indicator_of_mem hmem, mul_one]
            rw [abs_of_nonneg (by linarith [hmem.2]), abs_of_nonneg (by linarith [hmem.2])]; ring
          · simp [indicator_of_notMem hmem]
      rw [sub_apply, absCurve_apply, absCurve_apply,
        ← integral_sub (integrable_mul_of_bdd (abs_sub_meas t) (abs_sub_bdd t) g)
          (integrable_mul_of_bdd (abs_sub_meas s) (abs_sub_bdd s) g), integral_congr_ae hae,
        setIntegral_Ico_const le_rfl hs0.le hs.2 (c := t - s), sub_zero]
    have hge : (t - s) * s ≤ ‖absCurve s - absCurve t‖ * s := by
      have hgn : ‖g‖ = s := by simpa using norm_indicatorIcoLp le_rfl hs0.le hs.2
      have hle' := (le_abs_self _).trans ((absCurve t - absCurve s).le_opNorm g)
      rw [hdiff, hgn, norm_sub_rev] at hle'
      exact hle'
    exact (mul_le_mul_iff_left₀ hs0).1 hge
  · by_cases ht1 : t < 1
    · let g := indicatorIcoLp t 1
      have hdiff : (absCurve s - absCurve t) g = (t - s) * (1 - t) := by
        have hae : (fun r ↦ |s - r| * g r - |t - r| * g r) =ᵐ[μ₀]
            (Set.Ico t 1).indicator (fun _ ↦ t - s) :=
          (indicatorIcoLp_coeFn t 1).mono fun r hr ↦ by
            dsimp only; rw [show g r = _ from hr]; by_cases hmem : r ∈ Set.Ico t 1
            · simp only [indicator_of_mem hmem, mul_one]
              rw [abs_of_nonpos (by linarith [hmem.1]), abs_of_nonpos (by linarith [hmem.1])]; ring
            · simp [indicator_of_notMem hmem]
        rw [sub_apply, absCurve_apply, absCurve_apply,
          ← integral_sub (integrable_mul_of_bdd (abs_sub_meas s) (abs_sub_bdd s) g)
            (integrable_mul_of_bdd (abs_sub_meas t) (abs_sub_bdd t) g), integral_congr_ae hae]
        exact setIntegral_Ico_const ht.1 ht1.le le_rfl (c := t - s)
      have hge : (t - s) * (1 - t) ≤ ‖absCurve s - absCurve t‖ * (1 - t) := by
        rw [← hdiff, ← norm_indicatorIcoLp ht.1 ht1.le le_rfl]
        exact (le_abs_self _).trans ((absCurve s - absCurve t).le_opNorm g)
      exact (mul_le_mul_iff_left₀ (sub_pos.2 ht1)).1 hge
    · obtain rfl : s = 0 := le_antisymm (not_lt.1 hs0) hs.1
      obtain rfl : t = 1 := le_antisymm ht.2 (not_lt.1 ht1)
      rw [sub_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := min (1 / 2) (ε / 4)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
      let g := indicatorIcoLp (1 - δ) 1
      have hge : (1 - 2 * δ) * δ ≤ (absCurve 0 - absCurve 1) g := by
        have hae : (Set.Ico (1 - δ) 1).indicator (fun _ ↦ 1 - 2 * δ) ≤ᵐ[μ₀]
            fun r ↦ |0 - r| * g r - |1 - r| * g r :=
          (indicatorIcoLp_coeFn (1 - δ) 1).mono fun r hr ↦ by
            dsimp only; rw [show g r = _ from hr]; by_cases hmem : r ∈ Set.Ico (1 - δ) 1
            · simp only [indicator_of_mem hmem, mul_one]
              rw [zero_sub, abs_neg, abs_of_nonneg (by linarith [hmem.1]),
                abs_of_nonneg (by linarith [hmem.2])]; linarith [hmem.1]
            · simp [indicator_of_notMem hmem]
        have hmono := integral_mono_ae ((integrable_const (1 - 2 * δ)).indicator measurableSet_Ico)
          ((integrable_mul_of_bdd (abs_sub_meas 0) (abs_sub_bdd 0) g).sub
            (integrable_mul_of_bdd (abs_sub_meas 1) (abs_sub_bdd 1) g)) hae
        have hlhs := setIntegral_Ico_const (a := 1 - δ) (b := 1) (c := 1 - 2 * δ)
          (by linarith) (by linarith) le_rfl
        rw [sub_sub_cancel] at hlhs; rw [hlhs] at hmono
        rwa [sub_apply, absCurve_apply, absCurve_apply,
          ← integral_sub (integrable_mul_of_bdd (abs_sub_meas 0) (abs_sub_bdd 0) g)
            (integrable_mul_of_bdd (abs_sub_meas 1) (abs_sub_bdd 1) g)]
      have hnorm_ge : 1 - 2 * δ ≤ ‖absCurve 0 - absCurve 1‖ := by
        have h := hge.trans ((le_abs_self _).trans ((absCurve 0 - absCurve 1).le_opNorm g))
        rw [show ‖g‖ = δ by
          simpa [sub_sub_cancel] using norm_indicatorIcoLp (a := 1 - δ) (b := 1)
            (by linarith) (by linarith) le_rfl] at h
        exact (mul_le_mul_iff_left₀ hδ_pos).1 h
      have hδ_lt : 2 * δ < ε := by linarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
      linarith

private lemma hasWeakStarDerivAt_absCurve (t : ℝ) :
    HasWeakStarDerivAt absCurve (absCurveDeriv t) t := by
  rw [hasWeakStarDerivAt_iff_tendsto_slope]
  intro g
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let F : ℝ → ℝ → ℝ := fun h s ↦ (h⁻¹ * (|t + h - s| - |t - s|)) * g s
  let f : ℝ → ℝ := fun s ↦ (if s < t then (1 : ℝ) else -1) * g s
  have hF_meas : ∀ h : ℝ, AEStronglyMeasurable (F h) μ₀ := fun h ↦
    ((by fun_prop : Continuous fun s ↦ h⁻¹ * (|t + h - s| - |t - s|)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable g)
  have h_bound : ∀ h : ℝ, ∀ᵐ s ∂μ₀, ‖F h s‖ ≤ |g s| := fun h ↦
    Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv]
      by_cases hh : h = 0
      · simp [hh]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [← div_eq_inv_mul, div_le_one (abs_pos.2 hh)]
      calc |(|t + h - s| - |t - s|)| ≤ |(t + h - s) - (t - s)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |h| := by ring_nf
  have h_lim : ∀ᵐ s ∂μ₀, Tendsto (fun h ↦ F h s) (𝓝[≠] 0) (𝓝 (f s)) := by
    have hne : ∀ᵐ s ∂μ₀, s ≠ t := by
      rw [ae_iff, show {a : ℝ | ¬a ≠ t} = {t} by ext; simp]
      exact le_zero_iff.1 ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
    have hlim0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] 0) (𝓝 0) :=
      Tendsto.mono_left (by simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto)
        nhdsWithin_le_nhds
    filter_upwards [hne] with s hst
    refine Tendsto.mul ?_ tendsto_const_nhds
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim0 (Iio_mem_nhds (sub_pos.2 hlt)), self_mem_nhdsWithin] with h hhs hh0
      rw [abs_of_pos (by linarith [(abs_lt.1 hhs).1]), abs_of_pos (sub_pos.2 hlt),
        show t + h - s - (t - s) = h by ring, inv_mul_cancel₀ hh0]
    · simp only [not_lt.2 hgt.le, ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hlim0 (Iio_mem_nhds (sub_pos.2 hgt)), self_mem_nhdsWithin] with h hhs hh0
      rw [abs_of_neg (by linarith [(abs_lt.1 hhs).2]), abs_of_neg (sub_neg.2 hgt),
        show -(t + h - s) - -(t - s) = -h by ring, mul_neg, inv_mul_cancel₀ hh0]
  have htend := tendsto_integral_filter_of_dominated_convergence (fun s ↦ |g s|)
    (Eventually.of_forall hF_meas) (Eventually.of_forall h_bound) (L1.integrable_coeFn g).abs h_lim
  rw [absCurveDeriv_apply]
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  rw [smul_apply, sub_apply, absCurve_apply, absCurve_apply,
    ← integral_sub (integrable_mul_of_bdd (abs_sub_meas (t + h)) (abs_sub_bdd (t + h)) g)
      (integrable_mul_of_bdd (abs_sub_meas t) (abs_sub_bdd t) g),
    smul_eq_mul, ← integral_const_mul]
  congr 1; ext s; simp only [F]; ring

/-- **Refutation of the sign erratum in the `L^∞([0, 1])` example:** with the literal sign-reversed
formula `absCurveWrongDeriv t` (`-χ_{(0,t)} + χ_{(t,1)}`), `absCurve` does NOT have weak-$*$
derivative `absCurveWrongDeriv t` at any `t ∈ (0, 1)`. -/
theorem not_hasWeakStarDerivAt_absCurve_wrongSign {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ¬HasWeakStarDerivAt absCurve (absCurveWrongDeriv t) t := by
  intro hwrong
  have heq : absCurveWrongDeriv t = absCurveDeriv t :=
    hwrong.unique (hasWeakStarDerivAt_absCurve t)
  let g := indicatorIcoLp 0 t
  have h1 : absCurveDeriv t g = t := by
    have hae : (fun s ↦ (if s < t then (1 : ℝ) else -1) * g s) =ᵐ[volume.restrict (Set.Icc 0 1)]
        (Set.Ico 0 t).indicator (fun _ ↦ (1 : ℝ)) :=
      (indicatorIcoLp_coeFn 0 t).mono fun s hs ↦ by
        dsimp only; rw [show g s = _ from hs]
        by_cases hmem : s ∈ Set.Ico 0 t <;> [simp [hmem, hmem.2]; simp [hmem] ]
    rw [absCurveDeriv_apply, integral_congr_ae hae]
    simpa using setIntegral_Ico_const le_rfl ht.1.le ht.2.le (c := 1)
  have h2 : absCurveWrongDeriv t g = -t := by
    have hae : (fun s ↦ (if s < t then (-1 : ℝ) else 1) * g s) =ᵐ[volume.restrict (Set.Icc 0 1)]
        (Set.Ico 0 t).indicator (fun _ ↦ (-1 : ℝ)) :=
      (indicatorIcoLp_coeFn 0 t).mono fun s hs ↦ by
        dsimp only; rw [show g s = _ from hs]
        by_cases hmem : s ∈ Set.Ico 0 t <;> [simp [hmem, hmem.2]; simp [hmem] ]
    rw [absCurveWrongDeriv_apply, integral_congr_ae hae]
    simpa using setIntegral_Ico_const le_rfl ht.1.le ht.2.le (c := -1)
  have hval := DFunLike.congr_fun heq g
  rw [h1, h2] at hval; linarith [ht.1]

/-- **Repaired `(L¹([0, 1]))*`-valued counterexample:** `absCurve` is an isometry on `[0, 1]`
(hence absolutely continuous), weak-$*$ differentiable at every `t ∈ [0, 1]` with weak-$*$
derivative `absCurveDeriv t`, satisfies `‖absCurveDeriv s - absCurveDeriv t‖ = 2` for all distinct
`s, t ∈ [0, 1]`, and therefore `absCurveDeriv` is not essentially separably valued on `[0, 1]`. -/
theorem example_absCurve_LInfty_not_essentiallySeparablyValued :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      dist (absCurve s) (absCurve t) = dist s t) ∧
    AbsolutelyContinuousOnInterval absCurve 0 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasWeakStarDerivAt absCurve (absCurveDeriv t) t) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≠ t →
      ‖absCurveDeriv s - absCurveDeriv t‖ = 2) ∧
    ¬IsEssentiallySeparablyValuedOn (Set.Icc (0 : ℝ) 1) volume absCurveDeriv := by
  have hac : AbsolutelyContinuousOnInterval absCurve 0 1 :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun s hs t ht ↦ by
      rw [uIcc_of_le zero_le_one] at hs ht
      rw [NNReal.coe_one, one_mul, isometry_absCurve_Icc s hs t ht]).absolutelyContinuousOnInterval
  have hsep_dist : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≠ t →
      ‖absCurveDeriv s - absCurveDeriv t‖ = 2 := by
    intro s hs t ht hne
    wlog hst : s < t generalizing s t
    · rw [norm_sub_rev]
      exact this t ht s hs hne.symm (lt_of_le_of_ne (not_lt.1 hst) hne.symm)
    have hle : ‖absCurveDeriv s - absCurveDeriv t‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun g ↦ ?_
      have h₁ := integrable_mul_of_bdd (step_meas s 1 (-1)) (step_pm_bdd s) g
      have h₂ := integrable_mul_of_bdd (step_meas t 1 (-1)) (step_pm_bdd t) g
      rw [Real.norm_eq_abs, sub_apply, absCurveDeriv_apply, absCurveDeriv_apply,
        ← integral_sub h₁ h₂]
      calc |∫ r in Set.Icc (0 : ℝ) 1,
            (if r < s then (1 : ℝ) else -1) * g r - (if r < t then (1 : ℝ) else -1) * g r|
          ≤ ∫ r in Set.Icc (0 : ℝ) 1,
              |(if r < s then (1 : ℝ) else -1) * g r - (if r < t then (1 : ℝ) else -1) * g r| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ r in Set.Icc (0 : ℝ) 1, 2 * |g r| := by
            refine integral_mono (h₁.sub h₂).abs
              ((L1.integrable_coeFn g).abs.const_mul 2) fun r ↦ ?_
            rw [← sub_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (abs_nonneg _)
        _ = 2 * ‖g‖ := by
            rw [integral_const_mul, L1.norm_eq_integral_norm]; simp [Real.norm_eq_abs]
    let g := indicatorIcoLp s t
    have hgn : ‖g‖ = t - s := norm_indicatorIcoLp hs.1 hst.le ht.2
    have hval : (absCurveDeriv t - absCurveDeriv s) g = 2 * (t - s) := by
      have hae : (fun r ↦ (if r < t then (1 : ℝ) else -1) * g r -
            (if r < s then (1 : ℝ) else -1) * g r) =ᵐ[volume.restrict (Set.Icc 0 1)]
          (Set.Ico s t).indicator (fun _ ↦ (2 : ℝ)) :=
        (indicatorIcoLp_coeFn s t).mono fun r hr ↦ by
          dsimp only; rw [show g r = _ from hr]; by_cases hmem : r ∈ Set.Ico s t
          · simp only [indicator_of_mem hmem, mul_one, hmem.2, ↓reduceIte, not_lt.2 hmem.1]
            norm_num
          · simp [indicator_of_notMem hmem]
      rw [sub_apply, absCurveDeriv_apply, absCurveDeriv_apply,
        ← integral_sub (integrable_mul_of_bdd (step_meas t 1 (-1)) (step_pm_bdd t) g)
          (integrable_mul_of_bdd (step_meas s 1 (-1)) (step_pm_bdd s) g), integral_congr_ae hae]
      exact setIntegral_Ico_const hs.1 hst.le ht.2 (c := 2)
    have hge : 2 * ‖g‖ ≤ ‖absCurveDeriv t - absCurveDeriv s‖ * ‖g‖ := by
      rw [hgn, ← hval]
      simpa only [hgn] using (le_abs_self _).trans ((absCurveDeriv t - absCurveDeriv s).le_opNorm g)
    have hge' : 2 ≤ ‖absCurveDeriv s - absCurveDeriv t‖ := by
      rw [norm_sub_rev]
      exact (mul_le_mul_iff_left₀ (show 0 < ‖g‖ by rw [hgn]; linarith)).1
        (by simpa [mul_comm] using hge)
    exact le_antisymm hle hge'
  refine ⟨isometry_absCurve_Icc, hac, fun t _ ↦ hasWeakStarDerivAt_absCurve t, hsep_dist, ?_⟩
  rintro ⟨N, _, hN0, D, hD_count, hD_dense⟩
  choose d hdD hddist using fun x (hx : x ∈ absCurveDeriv '' (Set.Icc (0 : ℝ) 1 \ N)) ↦
    Metric.mem_closure_iff.1 (hD_dense hx) 1 one_pos
  let φ : ↥(Set.Icc (0 : ℝ) 1 \ N) → D := fun x ↦
    ⟨d (absCurveDeriv x) (mem_image_of_mem _ x.2), hdD (absCurveDeriv x) (mem_image_of_mem _ x.2)⟩
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have hdeq : d (absCurveDeriv x) (mem_image_of_mem _ x.2) =
        d (absCurveDeriv y) (mem_image_of_mem _ y.2) := congrArg Subtype.val hxy
    have hlt : dist (absCurveDeriv x) (absCurveDeriv y) < 2 := by
      calc dist (absCurveDeriv x) (absCurveDeriv y)
          ≤ dist (absCurveDeriv x) (d (absCurveDeriv x) (mem_image_of_mem _ x.2)) +
            dist (d (absCurveDeriv y) (mem_image_of_mem _ y.2)) (absCurveDeriv y) := by
              rw [hdeq]; exact dist_triangle _ _ _
        _ < 1 + 1 := by
            rw [dist_comm _ (absCurveDeriv y)]; exact add_lt_add (hddist _ _) (hddist _ _)
        _ = 2 := by norm_num
    by_contra hne
    have h2 := hsep_dist x x.2.1 y y.2.1 (fun h ↦ hne (Subtype.ext h))
    rw [← dist_eq_norm] at h2; linarith
  have : Countable D := hD_count.to_subtype
  have hdom_count : (Set.Icc (0 : ℝ) 1 \ N).Countable := hφ_inj.countable
  have hvol_le : volume (Set.Icc (0 : ℝ) 1) ≤ volume (Set.Icc (0 : ℝ) 1 \ N) + volume N :=
    (measure_mono (subset_sdiff_union (Set.Icc (0 : ℝ) 1) N)).trans (measure_union_le _ _)
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one, hdom_count.measure_zero volume, hN0,
    add_zero] at hvol_le
  exact one_ne_zero (le_bot_iff.1 hvol_le)

/-- Consequently, `absCurveDeriv` is not Bochner measurable (nor Bochner integrable) on `[0, 1]`. -/
theorem not_aestronglyMeasurable_absCurveDeriv :
    ¬AEStronglyMeasurable absCurveDeriv (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun hm ↦
  example_absCurve_LInfty_not_essentiallySeparablyValued.2.2.2.2
    ((isEssentiallySeparablyValuedOn_iff_exists_isSeparable_ae
      measurableSet_Icc.nullMeasurableSet).2 hm.isSeparable_ae_range)

end ExampleLInfty

end Papers.arxiv_2106_15449
