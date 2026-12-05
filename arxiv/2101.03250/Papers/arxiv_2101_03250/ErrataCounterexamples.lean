module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_03250.Assumptions
public import Papers.arxiv_2101_03250.JumpPaths
public import Papers.arxiv_2101_03250.LambertAppendix
public import Papers.arxiv_2101_03250.LampertiTransform
public import Papers.arxiv_2101_03250.PoissonTail

import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# Genuine-Carrier Errata Counterexamples and Sharp Repairs

Lean 4 counterexamples on genuine mathematical carriers together with sharp repairs for the five
statement discrepancies in Giang T. Nguyen and Oscar Peralta, *Wong--Zakai approximations with
convergence rate for stochastic differential equations with regime switching*
(`arXiv:2101.03250v1`):

1. **One-sided vs. two-sided linear growth (Section 2, line 389)**: `negSqDrift t x = -x ^ 2` is
   `IsC12`, `IsLocallyLipschitzHalfPlane`, and satisfies the literal one-sided inequality
   `g(t, x) ≤ E(1 + t + |x|)` (`HasOneSidedLinearGrowth`), yet fails two-sided `HasLinearGrowth`
   and exhibits finite-time blowup `negSqBlowupSol t = -1 / (1 - t)` as `t → 1⁻`, precluding any
   global solution on `[0, 1]`.
2. **Sign of `γ₀ = log c + 1` in Lemma 3.2 vs. Assumption 4 (Section 3.1, lines 718 & 726)**:
   At `c = exp (-1)`, `HasJumpTailBound (poissonMeasure c) id (Real.log c + 1)` holds while
   `¬ (0 < Real.log c + 1)`, whereas `HasJumpTailBound.regimeSDEAssump4` upgrades `γ₀` to
   `max (Real.log c + 1) 1 > 0` and feeds into the Lambert-$W$ cutoff estimate.
3. **Uncountable continuous-`λ` almost-sure convergence without pathwise continuity or countable
   grid (Section 1, Theorem 1.1(i), lines 220–237)**: On `(ℝ, volume.restrict (Set.Icc 0 1))`
   with `μ = 0`, `σ = 1`, `x₀ = 0`, `B = 0`, `J = 0`, the smooth driver
   `uncountableWongZakaiDriver lam t ω = if ω = Int.fract lam then (t : ℝ) else 0` satisfies the
   super-polynomial rate bound for every fixed `λ` yet fails to converge as `λ → ∞` along the
   uncountable index `λ ∈ ℝ` on the full-measure event `Set.Ico 0 1`.
4. **Horizon `[0, 1]` vs. `[0, T]` in Assumption 4 (Section 3.1, line 710 & Remark 5.2, line 976)**:
   On `(ℕ, poissonMeasure 1)`, `horizonCounterexampleJump` has `0` jumps on `(0, 1]` (satisfying
   `RegimeSDEAssump4` at `T = 1`) and `2 ^ ω - 1` jumps on `(1, 2)`, violating `RegimeSDEAssump4`
   at `T = 2`.
5. **Initial value `S₀ = h_{J₀}(0, x₀) = 0 ≠ x₀` (Section 3.1, Theorem 3.1, line 562 & Section 4.1,
   Proposition 4.1, line 655)**: By definition `h_i(t, x) = ∫_{x₀}^x σ_i(t, y)⁻¹ dy`, so
   `S₀ = h_{J₀}(0, x₀) = 0` rather than `x₀` whenever `x₀ ≠ 0`.

## Main declarations

* `HasOneSidedLinearGrowth`, `negSqDrift`, `negSqBlowupSol`,
  `hasOneSidedLinearGrowth_negSqDrift`, `isC12_negSqDrift`,
  `isLocallyLipschitzHalfPlane_negSqDrift`, `not_hasLinearGrowth_negSqDrift`,
  `negSqBlowupSol_integral_eq`, `tendsto_abs_negSqBlowupSol_atTop`,
  `not_exists_global_sol_negSqDrift`.
* `erratum2_poisson_nonpos_gamma0`, `erratum2_poisson_repair`.
* `unitIntervalProb`, `isProbabilityMeasure_unitIntervalProb`, `uncountableWongZakaiDriver`,
  `isLittleO_uncountableWongZakaiDriver_rate`, `ae_not_tendsto_uncountableWongZakaiDriver`,
  `ae_tendsto_countable_wongZakaiDriver`.
* `horizonCounterexampleJump`, `isCadlagJumpPath_horizonCounterexampleJump`,
  `regimeSDEAssump4_horizonCounterexampleJump_one`,
  `not_regimeSDEAssump4_horizonCounterexampleJump_two`, `regimeSDEAssump4_of_horizon_mono`.
* `erratum5_lampertiInitial_ne_x0`, `erratum5_lampertiInitial_repair`.

## Source correspondence

* `On_Wong_Zakai_approximations_for_MMSDE.tex`
  (`arXiv:2101.03250v1`):
  * Section 2 (line 389): Erratum 1 (`HasOneSidedLinearGrowth`, `negSqDrift`, `negSqBlowupSol`).
  * Section 3.1 (`\label{ass:tailN}`, line 718; `\label{th:Poissonnlog1}`, line 726): Erratum 2.
  * Section 1 (`\label{th:mainmainresult}`, lines 220–237): Erratum 3.
  * Section 3.1 (`\label{eqn:jumpscounter}`, line 710) and Section 5 (Remark 5.2, line 976):
    Erratum 4.
  * Section 3.1 (`\label{th:Lamperti1}`, line 562) and Section 4.1 (`\label{theo:Xlambda}`,
    line 655): Erratum 5.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped NNReal Nat

namespace Papers.arxiv_2101_03250

/-! ### 1. Erratum 1: One-Sided vs. Two-Sided Linear Growth (Section 2, Line 389) -/

section Erratum1

/-- One-sided linear growth `g(t, x) ≤ E(1 + t + |x|)` on `t ≥ 0, x ∈ ℝ`, without absolute value
on `g(t, x)`. -/
def HasOneSidedLinearGrowth (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ E : ℝ, 0 < E ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, g t x ≤ E * (1 + t + |x|)

theorem hasOneSidedLinearGrowth_def (g : ℝ → ℝ → ℝ) :
    HasOneSidedLinearGrowth g =
      (∃ E : ℝ, 0 < E ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, g t x ≤ E * (1 + t + |x|)) := rfl

@[simp, grind =]
theorem hasOneSidedLinearGrowth_iff (g : ℝ → ℝ → ℝ) :
    HasOneSidedLinearGrowth g ↔
      ∃ E : ℝ, 0 < E ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, g t x ≤ E * (1 + t + |x|) := Iff.rfl

/-- Sharp repair for Erratum 1: two-sided linear growth `HasLinearGrowth g` implies
`HasOneSidedLinearGrowth g`. -/
theorem HasLinearGrowth.hasOneSidedLinearGrowth {g : ℝ → ℝ → ℝ} (hg : HasLinearGrowth g) :
    HasOneSidedLinearGrowth g := by
  rw [hasLinearGrowth_iff] at hg
  obtain ⟨E, hE, hbound⟩ := hg
  exact ⟨E, hE, fun t ht x ↦ (le_abs_self (g t x)).trans (hbound t ht x)⟩

/-- Quadratic negative drift `g(t, x) = -x²` on `ℝ × ℝ`. -/
def negSqDrift (_ x : ℝ) : ℝ := -x ^ 2

theorem negSqDrift_def : negSqDrift = fun _ x : ℝ ↦ -x ^ 2 := rfl

@[simp, grind =]
theorem negSqDrift_apply (t x : ℝ) : negSqDrift t x = -x ^ 2 := rfl

/-- `negSqDrift` satisfies the literal one-sided linear growth inequality with `E = 1`. -/
theorem hasOneSidedLinearGrowth_negSqDrift : HasOneSidedLinearGrowth negSqDrift := by
  refine ⟨1, zero_lt_one, fun t ht x ↦ ?_⟩
  rw [negSqDrift_apply, one_mul]
  nlinarith [sq_nonneg x, abs_nonneg x]

/-- `negSqDrift` belongs to `IsC12`. -/
theorem isC12_negSqDrift : IsC12 negSqDrift := IsC12.of_contDiff ((contDiff_snd.pow 2).neg)

/-- `negSqDrift` is locally Lipschitz on compact subsets of `[0, ∞) × ℝ`. -/
theorem isLocallyLipschitzHalfPlane_negSqDrift : IsLocallyLipschitzHalfPlane negSqDrift := by
  intro K hK _
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  let R : ℝ := max B 0 + 1
  refine ⟨2 * R, by positivity, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hp₁_le : |p₁.2| ≤ R := by
    have h := hB p₁ hp₁; rw [Real.norm_eq_abs] at h; linarith [le_max_left B 0]
  have hp₂_le : |p₂.2| ≤ R := by
    have h := hB p₂ hp₂; rw [Real.norm_eq_abs] at h; linarith [le_max_left B 0]
  have hfac : |negSqDrift p₁.1 p₁.2 - negSqDrift p₂.1 p₂.2| = |p₁.2 + p₂.2| * |p₁.2 - p₂.2| := by
    rw [negSqDrift_apply, negSqDrift_apply,
      show -p₁.2 ^ 2 - -p₂.2 ^ 2 = -(p₁.2 + p₂.2) * (p₁.2 - p₂.2) by ring, abs_mul, abs_neg]
  have hsum : |p₁.2 + p₂.2| ≤ 2 * R := (abs_add_le _ _).trans (by linarith)
  rw [hfac]
  exact (mul_le_mul_of_nonneg_right hsum (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (by positivity))

/-- `negSqDrift` fails two-sided `HasLinearGrowth`. -/
theorem not_hasLinearGrowth_negSqDrift : ¬ HasLinearGrowth negSqDrift := by
  rw [hasLinearGrowth_iff]
  rintro ⟨E, hE, hbound⟩
  have h := hbound 0 le_rfl (2 * E + 2)
  rw [negSqDrift_apply, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by linarith)] at h
  nlinarith

/-- Explicit blowup trajectory `y(t) = -1 / (1 - t)` solving `y' = -y²`, `y(0) = -1` on `[0, 1)`. -/
noncomputable def negSqBlowupSol (t : ℝ) : ℝ := -1 / (1 - t)

theorem negSqBlowupSol_def : negSqBlowupSol = fun t : ℝ ↦ -1 / (1 - t) := rfl

@[simp, grind =]
theorem negSqBlowupSol_apply (t : ℝ) : negSqBlowupSol t = -1 / (1 - t) := rfl

private lemma hasDerivAt_negSqBlowupSol {s : ℝ} (hs : s < 1) :
    HasDerivAt negSqBlowupSol (negSqDrift s (negSqBlowupSol s)) s := by
  have hne : 1 - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
  have h2 : HasDerivAt (fun r : ℝ ↦ -((1 - r)⁻¹)) (-(-(-1) / (1 - s) ^ 2)) s :=
    (((hasDerivAt_id s).const_sub 1).inv hne).neg
  have hfn : (fun r : ℝ ↦ -((1 - r)⁻¹)) = negSqBlowupSol := by
    ext r; simp [negSqBlowupSol_apply, neg_div, one_div]
  rw [hfn] at h2
  convert h2 using 1
  rw [negSqDrift_apply, negSqBlowupSol_apply]
  field_simp [hne]

/-- For every `t ∈ [0, 1)`, `negSqBlowupSol` solves the integral equation
`y(t) = -1 + ∫ s in (0 : ℝ)..t, negSqDrift s (y s)`. -/
theorem negSqBlowupSol_integral_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    negSqBlowupSol t = -1 + ∫ s in (0 : ℝ)..t, negSqDrift s (negSqBlowupSol s) := by
  have hcont : ContinuousOn (fun s ↦ negSqDrift s (negSqBlowupSol s)) (uIcc 0 t) := by
    rw [uIcc_of_le ht0]
    refine ContinuousOn.neg (ContinuousOn.pow ?_ 2)
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun s hs ↦ sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hs.2 ht1))
  have hderiv : ∀ s ∈ uIcc 0 t, HasDerivAt negSqBlowupSol (negSqDrift s (negSqBlowupSol s)) s := by
    rw [uIcc_of_le ht0]
    exact fun s hs ↦ hasDerivAt_negSqBlowupSol (lt_of_le_of_lt hs.2 ht1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    negSqBlowupSol_apply]
  norm_num

/-- `|negSqBlowupSol t|` diverges to `+∞` as `t → 1⁻`. -/
theorem tendsto_abs_negSqBlowupSol_atTop :
    Tendsto (fun t ↦ |negSqBlowupSol t|) (𝓝[<] 1) atTop := by
  have hlim : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub continuousWithinAt_id
  rw [sub_self] at hlim
  have hsub : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, eventually_nhdsWithin_of_forall fun _ ht ↦ sub_pos.mpr ht⟩
  refine (tendsto_inv_nhdsGT_zero.comp hsub).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1)
  have hpos : 0 < 1 - t := sub_pos.mpr ht
  rw [Function.comp_apply, negSqBlowupSol_apply, neg_div, abs_neg, abs_div, abs_one,
    abs_of_pos hpos, one_div]

private lemma hasDerivAt_of_integral_eq {y f : ℝ → ℝ} {c : ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1))
    (hy_sol : ∀ t ∈ Icc (0 : ℝ) 1, y t = c + ∫ s in (0 : ℝ)..t, f s)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt y (f t) t := by
  have hf_int : IntervalIntegrable f volume 0 1 := by
    rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hf_cont
    exact hf_cont.intervalIntegrable
  have hsub : uIcc 0 t ⊆ uIcc 0 1 := by
    rw [uIcc_of_le ht.1.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right ht.2.le
  have hmeas : StronglyMeasurableAtFilter f (𝓝 t) := by
    have hm := hf_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc t
    rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)] at hm
  have h1 := intervalIntegral.integral_hasDerivAt_right (hf_int.mono_set hsub) hmeas
    (hf_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  refine (h1.const_add c).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  exact hy_sol s hs

/-- No continuous global solution to `y(t) = -1 + ∫ s in (0 : ℝ)..t, negSqDrift s (y s)` exists
on `[0, 1]`. -/
theorem not_exists_global_sol_negSqDrift :
    ¬ ∃ y : ℝ → ℝ, ContinuousOn y (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, y t = -1 + ∫ s in (0 : ℝ)..t, negSqDrift s (y s) := by
  rintro ⟨y, hy_cont, hy_sol⟩
  let f : ℝ → ℝ := fun s ↦ negSqDrift s (y s)
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, y s
  have hy_intOn : IntegrableOn y (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]; exact hy_cont.integrableOn_Icc
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval hy_intOn
    rwa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h
  let Φ : ℝ → ℝ := fun t ↦ ((1 - t) * y t + 1) * Real.exp (F t)
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
    (((continuousOn_const.sub continuousOn_id).mul hy_cont).add continuousOn_const).mul
      (Real.continuous_exp.comp_continuousOn hF_cont)
  have hΦ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ 0 t := by
    intro t ht
    have hy_d : HasDerivAt y (f t) t :=
      hasDerivAt_of_integral_eq (hy_cont.pow 2).neg hy_sol ht
    have hF_d : HasDerivAt F (y t) t :=
      hasDerivAt_of_integral_eq hy_cont (fun _ _ ↦ (zero_add _).symm) ht
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * y s + 1)
        ((-1) * y t + (1 - t) * f t) t :=
      (((hasDerivAt_id t).const_sub 1).mul hy_d).add_const 1
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (F s)) (Real.exp (F t) * y t) t :=
      (Real.hasDerivAt_exp (F t)).comp t hF_d
    convert hlin.mul hexp using 1
    dsimp [f, negSqDrift]
    ring
  have hΦ_eq : Φ 1 = Φ 0 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦ_cont
      hΦ_deriv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hint
    linarith
  have hy0 : y 0 = -1 := by simpa using hy_sol 0 ⟨le_rfl, zero_le_one⟩
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hy0]
  rw [hΦ0] at hΦ_eq
  dsimp [Φ] at hΦ_eq
  have h1 : (1 - (1 : ℝ)) * y 1 + 1 = 0 :=
    (mul_eq_zero.mp hΦ_eq).resolve_right (Real.exp_pos _).ne'
  norm_num at h1

end Erratum1

/-! ### 2. Erratum 2: Sign of `γ₀ = log c + 1` in Lemma 3.2 vs. Assumption 4 (Section 3.1) -/

section Erratum2

/-- At the positive Poisson rate `c = exp (-1)`,
`HasJumpTailBound (poissonMeasure c) id (log c + 1)` holds while `γ₀ = log c + 1 = 0` violates
`0 < γ₀`. -/
theorem erratum2_poisson_nonpos_gamma0 :
    ∃ c : ℝ≥0, 0 < c ∧
      HasJumpTailBound (poissonMeasure c) id (Real.log (c : ℝ) + 1) ∧
      RegimeSDEAssump4 (poissonMeasure c) id ∧
      ¬ (0 < Real.log (c : ℝ) + 1) :=
  exists_poissonMeasure_not_pos_log_add_one

/-- Sharp repair for Erratum 2: replacing `log c + 1` by `γ₁ = max (log c + 1) 1 > 0` restores
positivity in `RegimeSDEAssump4` and supplies the Lambert-$W$ cutoff estimate. -/
theorem erratum2_poisson_repair {c : ℝ≥0} (hc : 0 < c) {q lam : ℝ}
    (hq : 0 < q) (hlam : 1 ≤ lam) :
    let γ₁ := max (Real.log (c : ℝ) + 1) 1
    0 < γ₁ ∧
      HasJumpTailBound (poissonMeasure c) id γ₁ ∧
      RegimeSDEAssump4 (poissonMeasure c) id ∧
      Real.exp (-((⌈lambertRateInv γ₁ q lam⌉₊ : ℝ) *
        (Real.log (⌈lambertRateInv γ₁ q lam⌉₊ : ℝ) - γ₁))) ≤ lam ^ (-q) := by
  dsimp only
  have hbase := hasJumpTailBound_poissonMeasure_id hc
  exact ⟨lt_of_lt_of_le zero_lt_one (le_max_right _ 1),
    hbase.mono (le_max_left _ 1),
    hbase.regimeSDEAssump4,
    exp_neg_ceil_lambertRateInv_le_rpow_neg hq hlam⟩

end Erratum2

/-! ### 3. Erratum 3: Uncountable Continuous-`λ` Convergence (Section 1, Theorem 1.1(i)) -/

section Erratum3

/-- Standard Uniform`[0, 1]` probability measure on `ℝ`. -/
noncomputable def unitIntervalProb : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

theorem unitIntervalProb_def : unitIntervalProb = volume.restrict (Icc (0 : ℝ) 1) := rfl

/-- `unitIntervalProb` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_unitIntervalProb : IsProbabilityMeasure unitIntervalProb where
  measure_univ := by simp [unitIntervalProb_def, Real.volume_Icc]

private lemma unitIntervalProb_singleton (x : ℝ) : unitIntervalProb {x} = 0 := by
  rw [unitIntervalProb_def, Measure.restrict_apply (measurableSet_singleton _)]
  exact measure_mono_null inter_subset_left (measure_singleton _)

/-- Smooth driver `F^λ_t(ω) = if ω = fract(λ) then t else 0` indexed by continuous `λ ∈ ℝ`. -/
noncomputable def uncountableWongZakaiDriver (lam : ℝ) (t : ℝ≥0) (ω : ℝ) : ℝ :=
  if ω = Int.fract lam then (t : ℝ) else 0

theorem uncountableWongZakaiDriver_def (lam : ℝ) (t : ℝ≥0) (ω : ℝ) :
    uncountableWongZakaiDriver lam t ω = if ω = Int.fract lam then (t : ℝ) else 0 := rfl

@[simp, grind =]
theorem uncountableWongZakaiDriver_apply (lam : ℝ) (t : ℝ≥0) (ω : ℝ) :
    uncountableWongZakaiDriver lam t ω = if ω = Int.fract lam then (t : ℝ) else 0 := rfl

/-- Each sample path `t ↦ F^λ_t(ω)` is smooth and solves `X^λ_t(ω) = ∫_0^t 1 dF^λ_s(ω)` for
`μ = 0`, `σ = 1`, `x₀ = 0`. -/
theorem uncountableWongZakaiDriver_ode_sol (lam : ℝ) (t : ℝ≥0) (ω : ℝ) :
    uncountableWongZakaiDriver lam t ω =
      0 + ∫ s in (0 : ℝ)..(t : ℝ), deriv (fun r : ℝ ↦ if ω = Int.fract lam then r else 0) s := by
  by_cases hω : ω = Int.fract lam <;> simp [uncountableWongZakaiDriver_apply, hω]

/-- Uniform supremum norm of `F^λ(ω) - 0` on `[0, 1]` equals `1` if `ω = fract(λ)` and `0`
otherwise. -/
theorem supNormOn_one_uncountableWongZakaiDriver (lam ω : ℝ) :
    supNormOn 1 (fun t ↦ uncountableWongZakaiDriver lam t ω) =
      if ω = Int.fract lam then 1 else 0 := by
  by_cases hω : ω = Int.fract lam
  · simp only [uncountableWongZakaiDriver_apply, hω, ↓reduceIte]
    refine le_antisymm (supNormOn_le fun t ht ↦ ?_) ?_
    · rw [abs_of_nonneg (NNReal.coe_nonneg t)]
      exact NNReal.coe_le_coe.mpr ht
    · have hle := abs_le_supNormOn_of_continuousOn NNReal.continuous_coe.continuousOn
        (le_rfl : (1 : ℝ≥0) ≤ 1)
      simpa using hle
  · simp only [uncountableWongZakaiDriver_apply, hω, ↓reduceIte]
    have hzero : (fun _ : ℝ≥0 ↦ (0 : ℝ)) = 0 := rfl
    rw [hzero, supNormOn_zero]

/-- For every fixed `λ : ℝ` and `r > 0`, the tail event `{ω | r ≤ supNormOn 1 (F^λ · ω)}` is a
subset of `{Int.fract lam}` and hence has `unitIntervalProb.real` equal to `0`. -/
theorem unitIntervalProb_real_supNormOn_ge_eq_zero (lam : ℝ) {r : ℝ} (hr : 0 < r) :
    unitIntervalProb.real {ω | r ≤ supNormOn 1 (fun t ↦ uncountableWongZakaiDriver lam t ω)} =
      0 := by
  have hsub :
      {ω | r ≤ supNormOn 1 (fun t ↦ uncountableWongZakaiDriver lam t ω)} ⊆ {Int.fract lam} := by
    intro ω hω
    rw [mem_ofPred_eq, supNormOn_one_uncountableWongZakaiDriver] at hω
    split_ifs at hω with heq
    · exact heq
    · linarith
  have hnull :
      unitIntervalProb {ω | r ≤ supNormOn 1 (fun t ↦ uncountableWongZakaiDriver lam t ω)} = 0 :=
    measure_mono_null hsub (unitIntervalProb_singleton _)
  rw [Measure.real, hnull, ENNReal.toReal_zero]

/-- The super-polynomial rate hypothesis of Theorem 1.1 holds trivially for every `q > 0` and
every positive rate function `δ`. -/
theorem isLittleO_uncountableWongZakaiDriver_rate (δ : ℝ → ℝ) {α : ℝ} (q : ℝ) (hα : 0 < α)
    (hδ : ∀ lam, 0 < δ lam) :
    (fun lam : ℝ ↦
      unitIntervalProb.real
        {ω | α * δ lam ≤ supNormOn 1 (fun t ↦ uncountableWongZakaiDriver lam t ω)}) =o[atTop]
      (fun lam : ℝ ↦ lam ^ (-q)) := by
  have heq :
      (fun lam : ℝ ↦
        unitIntervalProb.real
          {ω | α * δ lam ≤ supNormOn 1 (fun t ↦ uncountableWongZakaiDriver lam t ω)}) =
        fun _ : ℝ ↦ (0 : ℝ) :=
    funext fun lam ↦ unitIntervalProb_real_supNormOn_ge_eq_zero lam (mul_pos hα (hδ lam))
  rw [heq]
  exact isLittleO_zero _ _

/-- For every `ω ∈ [0, 1)`, `supNormOn 1 (F^λ · ω)` fails to converge to `0` as `λ → ∞` along
continuous `λ ∈ ℝ`. -/
theorem not_tendsto_uncountableWongZakaiDriver_of_mem_Ico {ω : ℝ} (hω : ω ∈ Ico (0 : ℝ) 1) :
    ¬ Tendsto (fun lam : ℝ ↦ supNormOn 1 (fun t ↦ uncountableWongZakaiDriver lam t ω))
      atTop (𝓝 0) := by
  intro htend
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let lam : ℝ := (⌈M⌉ : ℝ) + ω
  have hfract : Int.fract lam = ω := by
    dsimp [lam]; rw [Int.fract_intCast_add, Int.fract_eq_self.mpr hω]
  have hlt := hM lam (by linarith [Int.le_ceil M, hω.1])
  rw [supNormOn_one_uncountableWongZakaiDriver] at hlt
  split_ifs at hlt with heq
  · exact lt_irrefl _ hlt
  · exact heq hfract.symm

/-- On an event of `unitIntervalProb`-measure `1`, continuous-`λ` uniform convergence fails. -/
theorem ae_not_tendsto_uncountableWongZakaiDriver :
    ∀ᵐ ω ∂unitIntervalProb,
      ¬ Tendsto (fun lam : ℝ ↦ supNormOn 1 (fun t ↦ uncountableWongZakaiDriver lam t ω))
        atTop (𝓝 0) := by
  have hmem : ∀ᵐ ω ∂unitIntervalProb, ω ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hne1 : ∀ᵐ ω ∂unitIntervalProb, ω ≠ 1 := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using unitIntervalProb_singleton 1
  exact (hmem.and hne1).mono fun ω ⟨h1, h2⟩ ↦
    not_tendsto_uncountableWongZakaiDriver_of_mem_Ico ⟨h1.1, lt_of_le_of_ne h1.2 h2⟩

/-- Sharp repair for Erratum 3: along any countable sequence `λ_k → ∞`, almost-sure uniform
convergence holds. -/
theorem ae_tendsto_countable_wongZakaiDriver (lam : ℕ → ℝ) :
    ∀ᵐ ω ∂unitIntervalProb,
      Tendsto (fun k : ℕ ↦ supNormOn 1 (fun t ↦ uncountableWongZakaiDriver (lam k) t ω))
        atTop (𝓝 0) := by
  have hall : ∀ᵐ ω ∂unitIntervalProb,
      ∀ k : ℕ, supNormOn 1 (fun t ↦ uncountableWongZakaiDriver (lam k) t ω) = 0 := by
    rw [ae_all_iff]
    intro k
    rw [ae_iff]
    have hsub : {ω | supNormOn 1 (fun t ↦ uncountableWongZakaiDriver (lam k) t ω) ≠ 0} ⊆
        {Int.fract (lam k)} := by
      intro ω hω
      rw [mem_ofPred_eq, supNormOn_one_uncountableWongZakaiDriver] at hω
      split_ifs at hω with heq
      · exact heq
      · exact (hω rfl).elim
    exact measure_mono_null hsub (unitIntervalProb_singleton _)
  exact hall.mono fun ω hω ↦ tendsto_const_nhds.congr fun k ↦ (hω k).symm

end Erratum3

/-! ### 4. Erratum 4: Horizon `[0, 1]` vs. `[0, T]` in Assumption 4 (Section 3.1 & Remark 5.2) -/

section Erratum4

/-- Jump process `J_t(ω)` with `0` jumps on `(0, 1]` and `2 ^ ω - 1` jumps on `(1, 2)`. -/
noncomputable def horizonCounterexampleJump (t : ℝ≥0) (ω : ℕ) : Bool :=
  if 1 < t ∧ t < 2 then decide (Odd ⌊((t : ℝ) - 1) * (2 : ℝ) ^ ω⌋₊) else false

theorem horizonCounterexampleJump_def (t : ℝ≥0) (ω : ℕ) :
    horizonCounterexampleJump t ω =
      if 1 < t ∧ t < 2 then decide (Odd ⌊((t : ℝ) - 1) * (2 : ℝ) ^ ω⌋₊) else false := rfl

@[simp, grind =]
theorem horizonCounterexampleJump_apply (t : ℝ≥0) (ω : ℕ) :
    horizonCounterexampleJump t ω =
      if 1 < t ∧ t < 2 then decide (Odd ⌊((t : ℝ) - 1) * (2 : ℝ) ^ ω⌋₊) else false := rfl

private noncomputable def scaledTime (t : ℝ≥0) (ω : ℕ) : ℝ := ((t : ℝ) - 1) * (2 : ℝ) ^ ω

private lemma scaledTime_pos {t : ℝ≥0} (ht : 1 < t) (ω : ℕ) : 0 < scaledTime t ω := by
  dsimp [scaledTime]
  have ht' : (1 : ℝ) < t := ht
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ω := by positivity
  nlinarith

private lemma scaledTime_strictMono (ω : ℕ) : StrictMono (fun t : ℝ≥0 ↦ scaledTime t ω) := by
  intro a b hab
  dsimp [scaledTime]
  have hab' : (a : ℝ) < b := hab
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ω := by positivity
  nlinarith

/-- Every sample path `t ↦ horizonCounterexampleJump t ω` is a càdlàg jump path on `ℝ≥0`. -/
theorem isCadlagJumpPath_horizonCounterexampleJump (ω : ℕ) :
    IsCadlagJumpPath (fun t ↦ horizonCounterexampleJump t ω) := by
  rw [isCadlagJumpPath_iff]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ω := by positivity
  refine ⟨fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · refine ⟨1 - t, tsub_pos_of_lt ht1, fun s _ hst ↦ ?_⟩
      have hs1 : ¬ (1 < s) := not_lt.mpr ((by rwa [add_tsub_cancel_of_le ht1.le] at hst : s < 1).le)
      simp [horizonCounterexampleJump_apply, not_lt.mpr ht1.le, hs1]
    · let δ : ℝ≥0 := min 1 (1 / (2 : ℝ≥0) ^ ω)
      refine ⟨δ, lt_min zero_lt_one (one_div_pos.mpr (by positivity)), fun s h1s hs1 ↦ ?_⟩
      rcases eq_or_lt_of_le h1s with rfl | h1s_lt
      · rfl
      · have hs_lt : ((s : ℝ) - 1) * (2 : ℝ) ^ ω < 1 := by
          have hs_le : (s : ℝ) < 1 + (1 / (2 : ℝ≥0) ^ ω : ℝ≥0) := by
            exact_mod_cast hs1.trans_le (add_le_add_right (min_le_right _ _) 1)
          rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat] at hs_le
          have hsub : (s : ℝ) - 1 < 1 / (2 : ℝ) ^ ω := by linarith
          calc ((s : ℝ) - 1) * (2 : ℝ) ^ ω
              < (1 / (2 : ℝ) ^ ω) * (2 : ℝ) ^ ω := by gcongr
            _ = 1 := one_div_mul_cancel (by positivity)
        have hfl : ⌊((s : ℝ) - 1) * (2 : ℝ) ^ ω⌋₊ = 0 := Nat.floor_eq_zero.mpr hs_lt
        simp [horizonCounterexampleJump_apply, h1s_lt, hfl]
    · by_cases ht2 : t < 2
      · let k : ℕ := ⌊scaledTime t ω⌋₊
        have hk_le : (k : ℝ) ≤ scaledTime t ω := Nat.floor_le (scaledTime_pos ht1 ω).le
        have hk_lt : scaledTime t ω < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        let gap : ℝ := ((k : ℝ) + 1 - scaledTime t ω) / (2 : ℝ) ^ ω
        have hgap_pos : 0 < gap := div_pos (by linarith) hpow_pos
        let δ : ℝ≥0 := min (2 - t) gap.toNNReal
        refine ⟨δ, lt_min (tsub_pos_of_lt ht2) (Real.toNNReal_pos.mpr hgap_pos), fun s hts hst ↦ ?_⟩
        have hs1 : 1 < s := ht1.trans_le hts
        have hs2 : s < 2 := by
          have hlt : s < t + (2 - t) := hst.trans_le (add_le_add_right (min_le_left _ _) t)
          rwa [add_tsub_cancel_of_le ht2.le] at hlt
        have hfl_eq : ⌊scaledTime s ω⌋₊ = k := by
          rw [Nat.floor_eq_iff (scaledTime_pos hs1 ω).le]
          refine ⟨hk_le.trans ((scaledTime_strictMono ω).monotone hts), ?_⟩
          have hst_gap : (s : ℝ) < (t : ℝ) + gap := by
            have hlt' : (s : ℝ) < (t + gap.toNNReal : ℝ≥0) :=
              hst.trans_le (add_le_add_right (min_le_right _ _) t)
            rwa [NNReal.coe_add, Real.coe_toNNReal _ hgap_pos.le] at hlt'
          dsimp [scaledTime, gap] at hst_gap ⊢
          have hmul := mul_lt_mul_of_pos_right hst_gap hpow_pos
          have hrhs : ((t : ℝ) + ((k : ℝ) + 1 - ((t : ℝ) - 1) * (2 : ℝ) ^ ω) / (2 : ℝ) ^ ω - 1) *
              (2 : ℝ) ^ ω = (k : ℝ) + 1 := by field_simp [hpow_pos.ne']; ring
          linarith
        dsimp only [scaledTime, k] at hfl_eq ⊢
        simp [horizonCounterexampleJump_apply, ht1, ht2, hs1, hs2, hfl_eq]
      · refine ⟨1, zero_lt_one, fun s hts _ ↦ ?_⟩
        have hs2 : ¬ (s < 2) := fun hs ↦ ht2 (hts.trans_lt hs)
        simp [horizonCounterexampleJump_apply, ht2, hs2]
  · rcases le_or_gt t 1 with ht1 | ht1
    · refine ⟨t, ht, false, fun s hst _ ↦ ?_⟩
      have hs1 : ¬ (1 < s) := not_lt.mpr (hst.le.trans ht1)
      simp [horizonCounterexampleJump_apply, hs1]
    · by_cases ht2 : t ≤ 2
      · let u : ℝ := scaledTime t ω
        have hu_pos : 0 < u := scaledTime_pos ht1 ω
        let m : ℕ := ⌈u⌉₊ - 1
        have hm_pos : 0 < ⌈u⌉₊ := Nat.ceil_pos.mpr hu_pos
        have hm_lt : (m : ℝ) < u := (Nat.lt_ceil).mp (Nat.sub_lt hm_pos Nat.one_pos)
        have hu_le : u ≤ (m : ℝ) + 1 := by
          have hcast : ((m : ℝ) + 1) = (⌈u⌉₊ : ℝ) := by
            dsimp [m]; exact_mod_cast Nat.sub_add_cancel hm_pos
          rw [hcast]; exact Nat.le_ceil u
        let gap : ℝ := (u - (m : ℝ)) / (2 : ℝ) ^ ω
        have hgap_pos : 0 < gap := div_pos (by linarith) hpow_pos
        let δ : ℝ≥0 := min (t - 1) gap.toNNReal
        refine ⟨δ, lt_min (tsub_pos_of_lt ht1) (Real.toNNReal_pos.mpr hgap_pos),
          decide (Odd m), fun s hst hts ↦ ?_⟩
        have hs1 : 1 < s := by
          have hlt : t < s + (t - 1) := hts.trans_le (add_le_add_right (min_le_left _ _) s)
          exact lt_of_add_lt_add_right (a := t - 1) (by rwa [add_tsub_cancel_of_le ht1.le])
        have hs2 : s < 2 := hst.trans_le ht2
        have hfl_eq : ⌊scaledTime s ω⌋₊ = m := by
          rw [Nat.floor_eq_iff (scaledTime_pos hs1 ω).le]
          refine ⟨?_, ((scaledTime_strictMono ω) hst).trans_le hu_le⟩
          have hts_gap : (t : ℝ) < (s : ℝ) + gap := by
            have hlt' : (t : ℝ) < (s + gap.toNNReal : ℝ≥0) :=
              hts.trans_le (add_le_add_right (min_le_right _ _) s)
            rwa [NNReal.coe_add, Real.coe_toNNReal _ hgap_pos.le] at hlt'
          dsimp [scaledTime, u, gap] at hts_gap ⊢
          have hmul := mul_lt_mul_of_pos_right hts_gap hpow_pos
          have hlhs : ((t : ℝ) - 1) * (2 : ℝ) ^ ω -
              (((t : ℝ) - 1) * (2 : ℝ) ^ ω - (m : ℝ)) / (2 : ℝ) ^ ω * (2 : ℝ) ^ ω = (m : ℝ) := by
            field_simp [hpow_pos.ne']; ring
          linarith
        dsimp only [scaledTime] at hfl_eq
        simp [horizonCounterexampleJump_apply, hs1, hs2, hfl_eq]
      · push Not at ht2
        refine ⟨t - 2, tsub_pos_of_lt ht2, false, fun s _ hts ↦ ?_⟩
        have hs2 : ¬ (s < 2) := not_lt.mpr <| le_of_lt <|
          lt_of_add_lt_add_right (a := t - 2) (by rwa [add_tsub_cancel_of_le ht2.le])
        simp [horizonCounterexampleJump_apply, hs2]

/-- On `(0, 1]`, `horizonCounterexampleJump` has zero jumps for every `ω : ℕ`. -/
theorem jumpCount_horizonCounterexampleJump_one (ω : ℕ) :
    jumpCount (fun t ↦ horizonCounterexampleJump t ω) 1 = 0 := by
  have hJ := isCadlagJumpPath_horizonCounterexampleJump ω
  rw [jumpCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  rw [mem_jumpTimesFinset_iff hJ, mem_jumpTimesSet_iff] at hs
  have hlim : jumpLeftLimit (fun t ↦ horizonCounterexampleJump t ω) s = false :=
    jumpLeftLimit_eq_of_const_on_Ioo hs.1 fun u hu ↦ by
      simp [horizonCounterexampleJump_apply, not_lt.mpr (hu.2.le.trans hs.2.1)]
  have hval : horizonCounterexampleJump s ω = false := by
    simp [horizonCounterexampleJump_apply, not_lt.mpr hs.2.1]
  exact hs.2.2 (hlim.trans hval.symm)

/-- Under `(ℕ, poissonMeasure 1)`, `horizonCounterexampleJump` satisfies `RegimeSDEAssump4` on
`(0, 1]`. -/
theorem regimeSDEAssump4_horizonCounterexampleJump_one :
    RegimeSDEAssump4 (poissonMeasure 1)
      (fun ω ↦ jumpCount (fun t ↦ horizonCounterexampleJump t ω) 1) := by
  simp_rw [jumpCount_horizonCounterexampleJump_one]
  exact regimeSDEAssump4_const (poissonMeasure 1) 0

private noncomputable def jumpGridPoint (ω k : ℕ) : ℝ≥0 := 1 + (k : ℝ≥0) / (2 : ℝ≥0) ^ ω

private lemma scaledTime_jumpGridPoint (ω k : ℕ) :
    ((jumpGridPoint ω k : ℝ) - 1) * (2 : ℝ) ^ ω = (k : ℝ) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ω := by positivity
  simp only [jumpGridPoint, NNReal.coe_add, NNReal.coe_one, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat]
  field_simp [hpow_pos.ne']; ring

private lemma jumpGridPoint_jump_mem {ω k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ ω) :
    jumpGridPoint ω k ∈ jumpTimesSet (fun t ↦ horizonCounterexampleJump t ω) 2 := by
  have hpow_pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ ω := by positivity
  have hgt1 : 1 < jumpGridPoint ω k :=
    lt_add_of_pos_right 1 (div_pos (by exact_mod_cast hk1) hpow_pos)
  have hlt2 : jumpGridPoint ω k < 2 := by
    have hk_lt_pow : (k : ℝ≥0) < (2 : ℝ≥0) ^ ω := by exact_mod_cast hk2
    simpa [jumpGridPoint, one_add_one_eq_two] using
      add_lt_add_right ((div_lt_one hpow_pos).mpr hk_lt_pow) 1
  refine ⟨zero_lt_one.trans hgt1, hlt2.le, ?_⟩
  have hval : horizonCounterexampleJump (jumpGridPoint ω k) ω = decide (Odd k) := by
    simp [horizonCounterexampleJump_apply, hgt1, hlt2, scaledTime_jumpGridPoint]
  have hlim : jumpLeftLimit (fun t ↦ horizonCounterexampleJump t ω) (jumpGridPoint ω k) =
      decide (Odd (k - 1)) := by
    refine jumpLeftLimit_eq_of_const_on_Ioo (a := jumpGridPoint ω (k - 1)) ?_ fun s hs ↦ ?_
    · have hk_sub : ((k - 1 : ℕ) : ℝ≥0) < (k : ℝ≥0) := by
        exact_mod_cast Nat.sub_lt hk1 Nat.one_pos
      dsimp [jumpGridPoint]
      exact add_lt_add_right (div_lt_div_of_pos_right hk_sub (by positivity)) 1
    · have hs1 : 1 < s := lt_of_le_of_lt (by simp [jumpGridPoint]) hs.1
      have hs2 : s < 2 := hs.2.trans hlt2
      have hfl : ⌊((s : ℝ) - 1) * (2 : ℝ) ^ ω⌋₊ = k - 1 := by
        have hs1' := (scaledTime_strictMono ω) hs.1
        have hs2' := (scaledTime_strictMono ω) hs.2
        dsimp [scaledTime] at hs1' hs2'
        rw [scaledTime_jumpGridPoint] at hs1' hs2'
        have hsucc : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hk1
        have hnonneg : 0 ≤ ((s : ℝ) - 1) * (2 : ℝ) ^ ω := (scaledTime_pos hs1 ω).le
        rw [Nat.floor_eq_iff hnonneg]
        exact ⟨by linarith, by linarith⟩
      simp [horizonCounterexampleJump_apply, hs1, hs2, hfl]
  dsimp only
  rw [hlim, hval, ne_eq, decide_eq_decide]
  intro hiff
  have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk1
  rcases Nat.even_or_odd (k - 1) with hev | hodd
  · exact (Nat.not_odd_iff_even.mpr hev) (hiff.mpr (hk_eq ▸ hev.add_one))
  · exact (Nat.not_odd_iff_even.mpr (hk_eq ▸ hodd.add_one)) (hiff.mp hodd)

/-- On `(0, 2]`, `horizonCounterexampleJump` has at least `2 ^ ω - 1` jumps for every `ω : ℕ`. -/
theorem pow_sub_one_le_jumpCount_horizonCounterexampleJump_two (ω : ℕ) :
    2 ^ ω - 1 ≤ jumpCount (fun t ↦ horizonCounterexampleJump t ω) 2 := by
  have hJ := isCadlagJumpPath_horizonCounterexampleJump ω
  let S := Finset.Ico 1 (2 ^ ω)
  have hsub : S.image (jumpGridPoint ω) ⊆
      jumpTimesFinset (fun t ↦ horizonCounterexampleJump t ω) 2 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Ico] at hk
    exact (mem_jumpTimesFinset_iff hJ).mpr (jumpGridPoint_jump_mem hk.1 hk.2)
  have hinj : Set.InjOn (jumpGridPoint ω) S := by
    intro k₁ _ k₂ _ hEq
    dsimp [jumpGridPoint] at hEq
    have hdiv := add_left_cancel hEq
    have hpow_ne : (2 : ℝ≥0) ^ ω ≠ 0 := pow_ne_zero ω two_ne_zero
    rw [div_eq_div_iff hpow_ne hpow_ne] at hdiv
    exact Nat.cast_injective (mul_right_cancel₀ hpow_ne hdiv)
  calc 2 ^ ω - 1 = S.card := by simp [S]
    _ = (S.image (jumpGridPoint ω)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ jumpCount (fun t ↦ horizonCounterexampleJump t ω) 2 := Finset.card_le_card hsub

private lemma sq_le_two_pow : ∀ k : ℕ, 4 ≤ k → k ^ 2 ≤ 2 ^ k
  | 0, hk => by omega
  | 1, hk => by omega
  | 2, hk => by omega
  | 3, hk => by omega
  | 4, _ => by norm_num
  | k + 5, _ => by
    have ih := sq_le_two_pow (k + 4) (by omega)
    have hstep : (k + 5) ^ 2 ≤ 2 * (k + 4) ^ 2 := by nlinarith
    have hpow : 2 ^ (k + 5) = 2 * 2 ^ (k + 4) := by ring
    omega

private lemma factorial_le_pow_self : ∀ m : ℕ, m.factorial ≤ m ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (m + 1)
      ((factorial_le_pow_self m).trans (Nat.pow_le_pow_left (Nat.le_succ m) m))

/-- Extending the horizon from `[0, 1]` to `[0, 2]` breaks `RegimeSDEAssump4` under
`poissonMeasure 1`: the jump count on `(0, 2]` decays slower than `exp (-n (log n - γ₀))`. -/
theorem not_regimeSDEAssump4_horizonCounterexampleJump_two :
    ¬ RegimeSDEAssump4 (poissonMeasure 1)
      (fun ω ↦ jumpCount (fun t ↦ horizonCounterexampleJump t ω) 2) := by
  rw [regimeSDEAssump4_iff]
  rintro ⟨γ₀, hγ₀, htail⟩
  rw [hasJumpTailBound_iff] at htail
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htail.bound (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop (2 * γ₀ + 2))
  let N₁ : ℕ := ⌈R₁⌉₊
  let n : ℕ := max (max N₀ N₁) (max 64 (⌈(2 * γ₀ + 4) ^ 2⌉₊ + 16))
  have hn_N₀ : N₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn_N₁ : N₁ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn_64 : 64 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_pos : (0 : ℝ) < n := by positivity
  let k : ℕ := Nat.log 2 (n + 1)
  have hk4 : 4 ≤ k := Nat.le_log_of_pow_le one_lt_two (by omega)
  let m : ℕ := k + 1
  have hm_pos : 1 ≤ m := by omega
  have hpow_le : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : n + 1 < 2 ^ m := Nat.lt_pow_succ_log_self one_lt_two (n + 1)
  have hk_sq : k ^ 2 ≤ n + 1 := (sq_le_two_pow k hk4).trans hpow_le
  have hm_le_n : m ≤ n := by
    have hk_add2 : k + 2 ≤ k ^ 2 := by nlinarith
    have hm_le_sq : m + 1 ≤ k ^ 2 := hk_add2
    omega
  have hsub_Ici :
      Ici m ⊆ {ω | n < jumpCount (fun t ↦ horizonCounterexampleJump t ω) 2} := by
    intro ω hω
    have h2 : 2 ^ m ≤ 2 ^ ω := Nat.pow_le_pow_right (by decide) hω
    have hcnt := pow_sub_one_le_jumpCount_horizonCounterexampleJump_two ω
    simp only [mem_ofPred_eq]; omega
  have hprob_ge : Real.exp (-1) / (m.factorial : ℝ) ≤
      (poissonMeasure 1).real {ω | n < jumpCount (fun t ↦ horizonCounterexampleJump t ω) 2} := by
    calc Real.exp (-1) / (m.factorial : ℝ)
        = (poissonMeasure 1).real {m} := by rw [poissonMeasure_real_singleton]; simp
      _ ≤ (poissonMeasure 1).real (Ici m) :=
          measureReal_mono (singleton_subset_iff.mpr Set.self_mem_Ici)
      _ ≤ (poissonMeasure 1).real {ω | n < jumpCount (fun t ↦ horizonCounterexampleJump t ω) 2} :=
          measureReal_mono hsub_Ici
  have hfac_le : (m.factorial : ℝ) ≤ Real.exp ((m : ℝ) * Real.log n) := by
    have h1 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast factorial_le_pow_self m
    have h2 : (m : ℝ) ^ m ≤ (n : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm_le_n) m
    rw [← Real.rpow_natCast (n : ℝ) m, Real.rpow_def_of_pos hn_pos, mul_comm] at h2
    exact h1.trans h2
  have hlog_ge : 2 * γ₀ + 2 ≤ Real.log n :=
    hR₁ n ((Nat.le_ceil R₁).trans (Nat.cast_le.mpr hn_N₁))
  have hlog_pos : 0 < Real.log n := by linarith
  have hm_quarter : 4 * (m : ℝ) ≤ (n : ℝ) := by
    have hk_sq_r : (k : ℝ) ^ 2 ≤ (n : ℝ) + 1 := by exact_mod_cast hk_sq
    have hn_r : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_64
    have hm_r : (m : ℝ) = (k : ℝ) + 1 := by simp [m]
    nlinarith
  have hexp_cmp :
      Real.exp (-(n : ℝ) * (Real.log n - γ₀)) ≤ Real.exp (-1) / (m.factorial : ℝ) := by
    have hfac_pos : (0 : ℝ) < m.factorial := by positivity
    have hmul_log : 4 * (m : ℝ) * Real.log n ≤ (n : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right hm_quarter hlog_pos.le
    have hn_r : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_64
    rw [le_div_iff₀ hfac_pos, mul_comm]
    calc (m.factorial : ℝ) * Real.exp (-(n : ℝ) * (Real.log n - γ₀))
        ≤ Real.exp ((m : ℝ) * Real.log n) * Real.exp (-(n : ℝ) * (Real.log n - γ₀)) :=
          mul_le_mul_of_nonneg_right hfac_le (Real.exp_nonneg _)
      _ = Real.exp ((m : ℝ) * Real.log n + -(n : ℝ) * (Real.log n - γ₀)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
  have h_upper := hN₀ n hn_N₀
  rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (Real.exp_nonneg _)] at h_upper
  have hexp_pos : 0 < Real.exp (-(n : ℝ) * (Real.log n - γ₀)) := Real.exp_pos _
  linarith [hexp_cmp.trans hprob_ge]

/-- Sharp repair for Erratum 4: assuming `RegimeSDEAssump4` on `(0, T₂]` implies
`RegimeSDEAssump4` on `(0, T₁]` for every `T₁ ≤ T₂`. -/
theorem regimeSDEAssump4_of_horizon_mono {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {J : ℝ≥0 → Ω → E} (hJ : ∀ ω, IsCadlagJumpPath (fun t ↦ J t ω))
    {T₁ T₂ : ℝ≥0} (hT : T₁ ≤ T₂)
    (h2 : RegimeSDEAssump4 P (fun ω ↦ jumpCount (fun t ↦ J t ω) T₂)) :
    RegimeSDEAssump4 P (fun ω ↦ jumpCount (fun t ↦ J t ω) T₁) := by
  obtain ⟨γ₀, hγ₀, htail⟩ := h2
  refine ⟨γ₀, hγ₀, ?_⟩
  rw [hasJumpTailBound_iff] at htail ⊢
  refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)).trans_isLittleO htail
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono fun ω hω ↦ lt_of_lt_of_le hω ((hJ ω).jumpCount_mono hT)

end Erratum4

/-! ### 5. Erratum 5: Initial Value `S₀ = h_{J₀}(0, x₀) = 0 ≠ x₀` (Sections 3.1 & 4.1) -/

section Erratum5

/-- Counterexample for Erratum 5: for unit diffusion `σ i t y = 1` (which satisfies
`RegimeSDEAssump1` and `RegimeSDEAssump2` with `(v, V) = (1/2, 2)`) and nonzero initial state
`x₀ = 1`, the Lamperti initial value `S₀ = h_{J₀}(0, x₀)` equals `0` rather than `x₀ = 1`. -/
theorem erratum5_lampertiInitial_ne_x0 :
    let σ : Unit → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let x₀ : ℝ := 1
    RegimeSDEAssump1 (fun _ _ _ ↦ (0 : ℝ)) σ ∧
      RegimeSDEAssump2 σ ∧
      lampertiH σ x₀ () 0 x₀ = 0 ∧
      lampertiH σ x₀ () 0 x₀ ≠ x₀ := by
  dsimp only
  refine ⟨regimeSDEAssump1_const (fun _ ↦ 0) (fun _ ↦ 1),
    regimeSDEAssump2_const (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2)
      (fun _ ↦ ⟨by norm_num, by norm_num⟩),
    lampertiH_self _ 1 () 0, ?_⟩
  rw [lampertiH_self]
  exact zero_ne_one

/-- Sharp repair for Erratum 5: for any diffusion `σ`, initial state `x₀ : ℝ`, and regime `i : E`,
the Lamperti initial value satisfies `h_i(0, x₀) = 0` and `h_i^{-1}(0, 0) = x₀`. -/
theorem erratum5_lampertiInitial_repair {E : Type*} {σ : E → ℝ → ℝ → ℝ}
    (h₂ : RegimeSDEAssump2 σ) (hσ_cont : ∀ i, Continuous (fun y ↦ σ i 0 y))
    (x₀ : ℝ) (i : E) :
    lampertiH σ x₀ i 0 x₀ = 0 ∧ lampertiHInv σ x₀ i 0 0 = x₀ := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  exact ⟨lampertiH_self σ x₀ i 0,
    by simpa only [lampertiH_self] using
      lampertiHInv_lampertiH hb le_rfl (hσ_cont i) x₀ x₀⟩

end Erratum5

end Papers.arxiv_2101_03250
