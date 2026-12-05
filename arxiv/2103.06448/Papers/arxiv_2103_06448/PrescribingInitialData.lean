module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Ho Tsai, "Prescribing Oscillation
   Behavior of Solutions to the Heat Equation on $\mathbb{R}^n$ via the Initial Data and its
   Average Integral", arXiv:2103.06448 (v1), https://arxiv.org/abs/2103.06448. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2103_06448.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2103_06448.MellinGaussian
import Papers.arxiv_2103_06448.OscillationTools

/-!
# Prescribing Oscillation of Radial Initial Data and the Cauchy Heat Potential

This module formalizes Sections 2.2, 2.2.2, and 2.3 of Dong-Ho Tsai, *Prescribing Oscillation
Behavior of Solutions to the Heat Equation on $\mathbb{R}^n$ via the Initial Data and its
Average Integral* (`arXiv:2103.06448v1`), on a nontrivial finite-dimensional real inner product
space `E` under standard Lean axioms:

* **Periodic radial averaging (`lem_ave`)**: continuous `(2 * π)`-periodic profiles on `[0, ∞)`
  belong to `L^∞([0, ∞))`, and `H(τ)` and `u(0, t)` both converge to `(2 * π)⁻¹ ∫_0^{2π} φ₀`.
* **Slow oscillation via ODE reconstruction (`slowOscLogProfile`, `lem_slow`)**: for non-constant
  `C^2` `(2 * π)`-periodic `g`, `(τ / n)(g(log(τ + 1)))' + g(log(τ + 1))` has slow oscillation,
  reconstructs `H(τ) = g(log(τ + 1))`, and forces `oscAlpha < oscBeta`.
* **Strict prescription (`thm_main_2_symmetric`, `thm_main_2_explicit`, `thm_main_2`)**: for any
  `r < α < β < s`, combining a slow-oscillation logarithmic sine wave with a continuous
  `2π`-periodic zero-mean tent realizes `(oscR, oscAlpha, oscBeta, oscS) = (r, α, β, s)`.
* **Boundary cases and full characterization (`thm_main_3`,
  `prescribe_initial_and_heat_oscillation_iff`)**: `extremelySlowProfile` and `sparseBumpTrain`
  realize all six degenerate boundary cases, proving realizability iff `r ≤ α ≤ β ≤ s`.

## Main declarations

* `Papers.«arxiv-2103.06448».memLp_top_Ici_of_continuousOn_two_pi_periodic`,
  `Papers.«arxiv-2103.06448».lem_ave`
* `Papers.«arxiv-2103.06448».slowOscLogProfile`, `Papers.«arxiv-2103.06448».lem_slow`
* `Papers.«arxiv-2103.06448».thm_main_2_symmetric`,
  `Papers.«arxiv-2103.06448».thm_main_2_explicit`, `Papers.«arxiv-2103.06448».thm_main_2`
* `Papers.«arxiv-2103.06448».extremelySlowProfile`,
  `Papers.«arxiv-2103.06448».tendsto_abs_heatCauchyPotential_extremelySlowProfile_sub`,
  `Papers.«arxiv-2103.06448».sparseBumpCenter`, `Papers.«arxiv-2103.06448».sparseBumpZero`,
  `Papers.«arxiv-2103.06448».sparseBumpTrain`
* `Papers.«arxiv-2103.06448».thm_main_3`,
  `Papers.«arxiv-2103.06448».prescribe_initial_and_heat_oscillation_iff`

## Source correspondence (`arXiv:2103.06448v1`, `main.tex`)

* Lemma 17, Eq. (43) (lines 844–1000): `lem_ave`.
* Lemma 18, Eq. (50) (lines 1011–1072): `slowOscLogProfile`, `lem_slow`.
* Theorem 8, Eqs. (19) and (51) (lines 438–461, 1076–1270):
  `thm_main_2_symmetric`, `thm_main_2_explicit`, `thm_main_2`.
* Theorem 20, Eqs. (65), (68), and (71) (lines 1296–1532):
  `extremelySlowProfile`, `tendsto_abs_heatCauchyPotential_extremelySlowProfile_sub`,
  `sparseBumpTrain`, `thm_main_3`.
* Remarks 9 and 21 (lines 463–467, 1331–1334) + `oscillation_six_chain`:
  `prescribe_initial_and_heat_oscillation_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_06448

open Filter InnerProductSpace MeasureTheory Metric Module Real Set TauCeti
open scoped Topology

/-! ### 1. Periodic half-line boundedness and `lem_ave` -/

section PeriodicAveraging

private lemma periodic_Ici_nat_mul_eq {φ₀ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hper : ∀ τ ≥ 0, φ₀ (τ + T) = φ₀ τ) {τ : ℝ} (hτ : 0 ≤ τ) (k : ℕ) :
    φ₀ (τ + (k : ℝ) * T) = φ₀ τ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show τ + ((k + 1 : ℕ) : ℝ) * T = (τ + (k : ℝ) * T) + T by push_cast; ring,
        hper _ (by positivity), ih]

private lemma exists_abs_le_of_continuousOn_two_pi_periodic {φ₀ : ℝ → ℝ}
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0)) (hφ₀_per : ∀ τ ≥ 0, φ₀ (τ + 2 * Real.pi) = φ₀ τ) :
    ∃ M ≥ 0, ∀ τ ≥ 0, |φ₀ τ| ≤ M := by
  have hP := Real.two_pi_pos
  have hK : IsCompact ((fun x ↦ |φ₀ x|) '' Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.image_of_continuousOn
      (continuous_abs.comp_continuousOn (hφ₀_cont.mono Set.Icc_subset_Ici_self))
  refine ⟨sSup ((fun x ↦ |φ₀ x|) '' Set.Icc 0 (2 * Real.pi)),
    (abs_nonneg (φ₀ 0)).trans (le_csSup hK.bddAbove ⟨0, ⟨le_rfl, hP.le⟩, rfl⟩), fun τ hτ ↦ ?_⟩
  set m : ℕ := ⌊τ / (2 * Real.pi)⌋₊; set r : ℝ := τ - (m : ℝ) * (2 * Real.pi)
  have hr0 : 0 ≤ r := sub_nonneg.mpr ((le_div_iff₀ hP).mp (Nat.floor_le (div_nonneg hτ hP.le)))
  have hrP : r ≤ 2 * Real.pi := by
    linarith [(div_lt_iff₀ hP).mp (Nat.lt_floor_add_one (τ / (2 * Real.pi)))]
  rw [show τ = r + (m : ℝ) * (2 * Real.pi) by dsimp only [r]; ring,
    periodic_Ici_nat_mul_eq hP.le hφ₀_per hr0 m]
  exact le_csSup hK.bddAbove ⟨r, ⟨hr0, hrP⟩, rfl⟩

/-- Any function `φ₀` continuous on `[0, ∞)` and `(2 * π)`-periodic on `[0, ∞)` belongs to
`L^∞([0, ∞))`. -/
theorem memLp_top_Ici_of_continuousOn_two_pi_periodic {φ₀ : ℝ → ℝ}
    (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0)) (hφ₀_per : ∀ τ ≥ 0, φ₀ (τ + 2 * Real.pi) = φ₀ τ) :
    MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) :=
  (PDE.memLp_top_Ici_iff_exists_abs_le hφ₀_cont).mpr
    (exists_abs_le_of_continuousOn_two_pi_periodic hφ₀_cont hφ₀_per)

/-- Periodic radial averaging limit: if `φ₀ : ℝ → ℝ` is continuous and `(2 * π)`-periodic on
`[0, ∞)`, then the radial power moment `(n / τ^n) ∫_0^τ φ₀(r) r^{n-1} dr`, the origin ball
average `originBallAverage (radialInitialData E φ₀) τ`, and the Cauchy heat potential
`TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0` all converge to the period average
`(2 * π)⁻¹ ∫_0^{2π} φ₀(τ) dτ`. -/
theorem lem_ave {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {φ₀ : ℝ → ℝ} (hφ₀_cont : ContinuousOn φ₀ (Set.Ici 0))
    (hφ₀_per : ∀ τ ≥ 0, φ₀ (τ + 2 * Real.pi) = φ₀ τ) :
    Filter.Tendsto
        (fun τ : ℝ ↦ ((Module.finrank ℝ E : ℝ) / τ ^ Module.finrank ℝ E) *
          ∫ r in (0 : ℝ)..τ, φ₀ r * r ^ (Module.finrank ℝ E - 1))
        Filter.atTop (𝓝 ((2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), φ₀ τ)) ∧
      Filter.Tendsto (originBallAverage (radialInitialData E φ₀)) Filter.atTop
        (𝓝 ((2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), φ₀ τ)) ∧
      Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0)
        Filter.atTop (𝓝 ((2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), φ₀ τ)) := by
  have hm_tend := tendsto_intervalIntegral_power_moment_two_pi_periodic
    (n := Module.finrank ℝ E) Module.finrank_pos hφ₀_cont hφ₀_per
  have hH_tend : Filter.Tendsto (originBallAverage (radialInitialData E φ₀)) Filter.atTop
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), φ₀ τ)) := hm_tend.congr'
    (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun _ hτ ↦
      (originBallAverage_radialInitialData_eq hφ₀_cont hτ).symm)
  exact ⟨hm_tend, hH_tend, (rmk0_shift (continuous_radialInitialData (E := E) hφ₀_cont)
    (memLp_radialInitialData_top (E := E) hφ₀_cont
      (memLp_top_Ici_of_continuousOn_two_pi_periodic hφ₀_cont hφ₀_per)) _).mpr hH_tend⟩

end PeriodicAveraging

/-! ### 2. Slow oscillation via ODE reconstruction (`lem_slow`) -/

section SlowOscillationProfile

/-- Radial profile `φ₀(τ) = (τ / dim E) * (g ∘ log (· + 1))'(τ) + g(log(τ + 1))` whose origin
ball average reconstructs `τ ↦ g(log(τ + 1))` on `[0, ∞)`. -/
def slowOscLogProfile (E : Type*) [AddCommMonoid E] [Module ℝ E]
    (g : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (τ / (Module.finrank ℝ E : ℝ)) * deriv (fun s ↦ g (Real.log (s + 1))) τ +
    g (Real.log (τ + 1))

theorem slowOscLogProfile_def (E : Type*) [AddCommMonoid E] [Module ℝ E] (g : ℝ → ℝ) :
    slowOscLogProfile E g = fun τ ↦
      (τ / (Module.finrank ℝ E : ℝ)) * deriv (fun s ↦ g (Real.log (s + 1))) τ +
        g (Real.log (τ + 1)) := by rfl

@[simp, grind =]
theorem slowOscLogProfile_apply (E : Type*) [AddCommMonoid E] [Module ℝ E]
    (g : ℝ → ℝ) (τ : ℝ) :
    slowOscLogProfile E g τ =
      (τ / (Module.finrank ℝ E : ℝ)) * deriv (fun s ↦ g (Real.log (s + 1))) τ +
        g (Real.log (τ + 1)) := by rfl

private lemma derivWithin_Ici_two_pi_periodic {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Ici 0))
    (hper : ∀ τ ≥ 0, f (τ + 2 * Real.pi) = f τ) :
    ∀ τ ≥ 0, derivWithin f (Set.Ici 0) (τ + 2 * Real.pi) = derivWithin f (Set.Ici 0) τ := by
  intro τ hτ
  have hshift_pos : 0 < τ + 2 * Real.pi := by linarith [Real.two_pi_pos]
  have hmem : Set.Ici (0 : ℝ) ∈ 𝓝 (τ + 2 * Real.pi) := Ici_mem_nhds hshift_pos
  have hdiff : DifferentiableAt ℝ f (τ + 2 * Real.pi) :=
    ((hf.differentiableOn one_ne_zero) _ hshift_pos.le).differentiableAt hmem
  have hlin : HasDerivWithinAt (fun y : ℝ ↦ y + 2 * Real.pi) 1 (Set.Ici 0) τ :=
    (hasDerivAt_id' τ).hasDerivWithinAt.add_const (2 * Real.pi)
  have hd_f : HasDerivWithinAt f (deriv f (τ + 2 * Real.pi)) (Set.Ici 0) τ :=
    ((hdiff.hasDerivAt.comp_hasDerivWithinAt τ hlin).congr_deriv (mul_one _)).congr
      (fun y hy ↦ (hper y hy).symm) (hper τ hτ).symm
  rw [derivWithin_of_mem_nhds hmem, hd_f.derivWithin ((uniqueDiffOn_Ici 0) τ hτ)]

/-- If `g` is `C^2` and `(2 * π)`-periodic on `[0, ∞)` and non-constant on `[0, ∞)`, then
`slowOscLogProfile E g` is continuous and bounded on `[0, ∞)`, satisfies `HasSlowOscillation`,
reconstructs `originBallAverage (radialInitialData E (slowOscLogProfile E g)) τ = g (log (τ + 1))`
for every `τ ≥ 0`, and forces `oscAlpha < oscBeta`. -/
theorem lem_slow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {g : ℝ → ℝ} (hg_c2 : ContDiffOn ℝ 2 g (Set.Ici 0))
    (hg_per : ∀ τ ≥ 0, g (τ + 2 * Real.pi) = g τ)
    (hg_nc : ∃ τ₁ ≥ 0, ∃ τ₂ ≥ 0, g τ₁ ≠ g τ₂) :
    HasSlowOscillation (slowOscLogProfile E g) ∧
      ContinuousOn (slowOscLogProfile E g) (Set.Ici 0) ∧
      MemLp (slowOscLogProfile E g) ⊤ (volume.restrict (Set.Ici 0)) ∧
      (∀ τ ≥ 0, originBallAverage (radialInitialData E (slowOscLogProfile E g)) τ =
        g (Real.log (τ + 1))) ∧
      oscP (radialInitialData E (slowOscLogProfile E g)) = Filter.liminf g Filter.atTop ∧
      oscQ (radialInitialData E (slowOscLogProfile E g)) = Filter.limsup g Filter.atTop ∧
      Filter.liminf g Filter.atTop < Filter.limsup g Filter.atTop ∧
      oscAlpha (radialInitialData E (slowOscLogProfile E g)) <
        oscBeta (radialInitialData E (slowOscLogProfile E g)) := by
  have hs_ud : UniqueDiffOn ℝ (Set.Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  let g' : ℝ → ℝ := derivWithin g (Set.Ici 0)
  let g'' : ℝ → ℝ := derivWithin g' (Set.Ici 0)
  have hg_c1 : ContDiffOn ℝ 1 g (Set.Ici 0) := hg_c2.of_le (by norm_num)
  have hg_cont : ContinuousOn g (Set.Ici 0) := hg_c2.continuousOn
  have hg'_c1 : ContDiffOn ℝ 1 g' (Set.Ici 0) := hg_c2.derivWithin hs_ud (by norm_num)
  have hg'_cont : ContinuousOn g' (Set.Ici 0) := hg'_c1.continuousOn
  have hg''_cont : ContinuousOn g'' (Set.Ici 0) := hg'_c1.continuousOn_derivWithin hs_ud le_rfl
  have hg'_per := derivWithin_Ici_two_pi_periodic hg_c1 hg_per
  have hg''_per := derivWithin_Ici_two_pi_periodic hg'_c1 hg'_per
  obtain ⟨M₀, _, hg_le⟩ := exists_abs_le_of_continuousOn_two_pi_periodic hg_cont hg_per
  obtain ⟨M₁, hM₁, hg'_le⟩ := exists_abs_le_of_continuousOn_two_pi_periodic hg'_cont hg'_per
  obtain ⟨M₂, _, hg''_le⟩ := exists_abs_le_of_continuousOn_two_pi_periodic hg''_cont hg''_per
  have hd_log : ∀ {τ : ℝ}, 0 < τ → HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (τ + 1)⁻¹ τ :=
    fun {τ} hτ ↦ (((hasDerivAt_id' τ).add_const 1).log (by linarith)).congr_deriv (by simp)
  have hd_comp : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ 1 f (Set.Ici 0) → ∀ {τ : ℝ}, 0 < τ →
      HasDerivAt (fun s ↦ f (Real.log (s + 1)))
        (derivWithin f (Set.Ici 0) (Real.log (τ + 1)) * (τ + 1)⁻¹) τ := by
    intro f hf τ hτ
    have hl : 0 < Real.log (τ + 1) := Real.log_pos (by linarith)
    have hdf : HasDerivAt f (derivWithin f (Set.Ici 0) (Real.log (τ + 1))) (Real.log (τ + 1)) := by
      have h := (((hf.differentiableOn one_ne_zero) _ hl.le).differentiableAt
        (Ici_mem_nhds hl)).hasDerivAt
      rwa [← derivWithin_of_mem_nhds (Ici_mem_nhds hl)] at h
    exact hdf.comp τ (hd_log hτ)
  have hcomp_deriv : ∀ {τ : ℝ}, 0 < τ →
      HasDerivAt (fun s ↦ g (Real.log (s + 1))) (g' (Real.log (τ + 1)) * (τ + 1)⁻¹) τ :=
    fun hτ ↦ hd_comp hg_c1 hτ
  have hφ_pos_eq : ∀ {τ : ℝ}, 0 < τ →
      slowOscLogProfile E g τ =
        (τ / (Module.finrank ℝ E : ℝ)) * (g' (Real.log (τ + 1)) / (τ + 1)) +
          g (Real.log (τ + 1)) := fun hτ ↦ by
    rw [slowOscLogProfile_apply, (hcomp_deriv hτ).deriv]; ring
  have hlog_add_one : ContinuousOn (fun τ : ℝ ↦ Real.log (τ + 1)) (Set.Ici 0) :=
    Real.continuousOn_log.comp (continuous_id'.add continuous_const).continuousOn
      fun τ hτ ↦ (by linarith [Set.mem_Ici.mp hτ] : (0 : ℝ) < τ + 1).ne'
  have hG_cont : ContinuousOn (fun τ : ℝ ↦ g (Real.log (τ + 1))) (Set.Ici 0) :=
    hg_cont.comp hlog_add_one fun τ hτ ↦ Real.log_nonneg (by linarith [Set.mem_Ici.mp hτ])
  have hn_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hφ_cont : ContinuousOn (slowOscLogProfile E g) (Set.Ici 0) := by
    intro τ hτ
    rcases (Set.mem_Ici.mp hτ).eq_or_lt with rfl | hτ_pos
    · have hlin : Filter.Tendsto (fun s : ℝ ↦ (M₁ / (Module.finrank ℝ E : ℝ)) * s)
          (𝓝 0) (𝓝 0) := by
        simpa only [mul_zero, id_eq] using
          (tendsto_const_nhds (x := M₁ / (Module.finrank ℝ E : ℝ))).mul
            (tendsto_id : Filter.Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      have hdiff_zero : Filter.Tendsto
          (fun s : ℝ ↦ slowOscLogProfile E g s - g (Real.log (s + 1)))
          (𝓝[Set.Ici 0] 0) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (hlin.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
        rw [Real.norm_eq_abs]; rcases hs.eq_or_lt with rfl | hs_pos
        · simp
        · rw [hφ_pos_eq hs_pos, add_sub_cancel_right, abs_mul, abs_div, abs_div,
            abs_of_nonneg hs_pos.le, abs_of_pos hn_pos, abs_of_pos (by linarith : (0 : ℝ) < s + 1)]
          have h1 := hg'_le _ (Real.log_nonneg (by linarith : 1 ≤ s + 1))
          have h2 : (1 : ℝ) ≤ s + 1 := by linarith
          calc (s / (Module.finrank ℝ E : ℝ)) * (|g' (Real.log (s + 1))| / (s + 1))
              ≤ (s / (Module.finrank ℝ E : ℝ)) * (M₁ / 1) := by gcongr
            _ = (M₁ / (Module.finrank ℝ E : ℝ)) * s := by ring
      have hsum := hdiff_zero.add (by
        simpa [Real.log_one] using (hG_cont 0 (Set.mem_Ici.mpr le_rfl)).tendsto)
      simp only [sub_add_cancel, zero_add] at hsum
      rw [ContinuousWithinAt, show slowOscLogProfile E g 0 = g 0 by simp]; exact hsum
    · have hIoi_cont : ContinuousOn
          (fun s : ℝ ↦ (s / (Module.finrank ℝ E : ℝ)) * (g' (Real.log (s + 1)) / (s + 1)) +
            g (Real.log (s + 1))) (Set.Ioi 0) :=
        ((continuousOn_id.div_const _).mul
          ((hg'_cont.comp (hlog_add_one.mono Set.Ioi_subset_Ici_self)
            fun s hs ↦ Real.log_nonneg (by linarith [Set.mem_Ioi.mp hs])).div
            (continuous_id'.add continuous_const).continuousOn
            fun s hs ↦ (by linarith [Set.mem_Ioi.mp hs] : (0 : ℝ) < s + 1).ne')).add
          (hG_cont.mono Set.Ioi_subset_Ici_self)
      exact ((hIoi_cont.continuousAt (Ioi_mem_nhds hτ_pos)).congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hτ_pos)
          fun s hs ↦ (hφ_pos_eq hs).symm)).continuousWithinAt
  have hφ_bdd : MemLp (slowOscLogProfile E g) ⊤ (volume.restrict (Set.Ici 0)) := by
    refine (PDE.memLp_top_Ici_iff_exists_abs_le hφ_cont).mpr
      ⟨M₁ / (Module.finrank ℝ E : ℝ) + M₀, by positivity, fun τ hτ ↦ ?_⟩
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · simpa using (hg_le 0 le_rfl).trans (le_add_of_nonneg_left (by positivity))
    · rw [hφ_pos_eq hτ_pos]
      have hterm : |(τ / (Module.finrank ℝ E : ℝ)) * (g' (Real.log (τ + 1)) / (τ + 1))| ≤
          M₁ / (Module.finrank ℝ E : ℝ) := by
        rw [abs_mul, abs_div, abs_div, abs_of_nonneg hτ_pos.le, abs_of_pos hn_pos,
          abs_of_pos (by linarith : (0 : ℝ) < τ + 1)]
        have hratio : τ / (τ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hg'b := hg'_le _ (Real.log_nonneg (by linarith : 1 ≤ τ + 1))
        calc (τ / (Module.finrank ℝ E : ℝ)) * (|g' (Real.log (τ + 1))| / (τ + 1))
            = (τ / (τ + 1)) * |g' (Real.log (τ + 1))| / (Module.finrank ℝ E : ℝ) := by ring
          _ ≤ 1 * M₁ / (Module.finrank ℝ E : ℝ) := by gcongr
          _ = M₁ / (Module.finrank ℝ E : ℝ) := by ring
      exact (abs_add_le _ _).trans (add_le_add hterm (hg_le _ (Real.log_nonneg (by linarith))))
  have hφ_slow : HasSlowOscillation (slowOscLogProfile E g) := by
    rw [hasSlowOscillation_iff]
    set C : ℝ := (1 + (Module.finrank ℝ E : ℝ)⁻¹) * M₁ + (Module.finrank ℝ E : ℝ)⁻¹ * (M₂ + M₁)
    refine ⟨C, by positivity, Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_⟩
    have hτ1 : 0 < τ + 1 := by linarith
    have hl : 0 < Real.log (τ + 1) := Real.log_pos (by linarith)
    have hd_rat : HasDerivAt (fun s : ℝ ↦ s / (s + 1))
        ((1 * (τ + 1) - τ * 1) / (τ + 1) ^ 2) τ :=
      (hasDerivAt_id' τ).div ((hasDerivAt_id' τ).add_const 1) hτ1.ne'
    set v := g' (Real.log (τ + 1)); set w := g'' (Real.log (τ + 1))
    have hd_sum : HasDerivAt
        (fun s : ℝ ↦ (Module.finrank ℝ E : ℝ)⁻¹ * ((s / (s + 1)) * g' (Real.log (s + 1))) +
          g (Real.log (s + 1)))
        ((1 + (Module.finrank ℝ E : ℝ)⁻¹) * (v / (τ + 1)) +
          (Module.finrank ℝ E : ℝ)⁻¹ * ((w - v) * (τ / (τ + 1) ^ 2))) τ := by
      refine (((hd_rat.mul (hd_comp hg'_c1 hτ)).const_mul (Module.finrank ℝ E : ℝ)⁻¹).add
        (hcomp_deriv hτ)).congr_deriv ?_
      dsimp only [v, w]; field_simp [hn_pos.ne', hτ1.ne']; ring
    have heq_nhds :
        (fun s : ℝ ↦ (Module.finrank ℝ E : ℝ)⁻¹ * ((s / (s + 1)) * g' (Real.log (s + 1))) +
          g (Real.log (s + 1))) =ᶠ[𝓝 τ] slowOscLogProfile E g :=
      Filter.eventually_of_mem (Ioi_mem_nhds hτ) fun s hs ↦ by rw [hφ_pos_eq hs]; ring
    have hd_φ := hd_sum.congr_of_eventuallyEq heq_nhds.symm
    refine ⟨hd_φ.differentiableAt, ?_⟩; rw [hd_φ.deriv]
    have hinv1 : (τ + 1)⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ (by linarith)
    have hinv2 : τ / (τ + 1) ^ 2 ≤ τ⁻¹ := by
      rw [← one_div]
      exact (div_le_div_iff₀ (sq_pos_of_pos hτ1) hτ).mpr (by nlinarith [sq_nonneg (τ - 1)])
    have hwv : |w - v| ≤ M₂ + M₁ :=
      (abs_sub w v).trans (add_le_add (hg''_le _ hl.le) (hg'_le _ hl.le))
    have hv1 : |v| ≤ M₁ := hg'_le _ hl.le
    calc |(1 + (Module.finrank ℝ E : ℝ)⁻¹) * (v / (τ + 1)) +
          (Module.finrank ℝ E : ℝ)⁻¹ * ((w - v) * (τ / (τ + 1) ^ 2))|
        ≤ (1 + (Module.finrank ℝ E : ℝ)⁻¹) * (|v| * (τ + 1)⁻¹) +
            (Module.finrank ℝ E : ℝ)⁻¹ * (|w - v| * (τ / (τ + 1) ^ 2)) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_div,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + (Module.finrank ℝ E : ℝ)⁻¹),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ)⁻¹),
            abs_of_pos hτ1, abs_of_nonneg (div_nonneg hτ.le (sq_nonneg _)), div_eq_mul_inv]
      _ ≤ (1 + (Module.finrank ℝ E : ℝ)⁻¹) * (M₁ * τ⁻¹) +
            (Module.finrank ℝ E : ℝ)⁻¹ * ((M₂ + M₁) * τ⁻¹) := by gcongr
      _ = C / τ := by rw [div_eq_mul_inv]; dsimp only [C]; ring
  have hH_eq : ∀ τ ≥ 0,
      originBallAverage (radialInitialData E (slowOscLogProfile E g)) τ =
        g (Real.log (τ + 1)) := fun τ hτ ↦
    originBallAverage_radial_eq_of_ode hG_cont (fun r hr ↦ (hcomp_deriv hr).differentiableAt)
      hφ_cont (by simp) (fun r _ ↦ by rw [slowOscLogProfile_apply]) hτ
  have h_liminf_g : Filter.liminf g Filter.atTop = sInf (g '' Set.Icc 0 (2 * Real.pi)) :=
    liminf_comp_unbounded_periodic (ω := id) Real.two_pi_pos hg_cont hg_per
      ⟨0, continuousOn_id⟩ Filter.tendsto_id
  have h_limsup_g : Filter.limsup g Filter.atTop = sSup (g '' Set.Icc 0 (2 * Real.pi)) :=
    limsup_comp_unbounded_periodic (ω := id) Real.two_pi_pos hg_cont hg_per
      ⟨0, continuousOn_id⟩ Filter.tendsto_id
  have hω_top : Filter.Tendsto (fun τ : ℝ ↦ Real.log (τ + 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_id.atTop_add tendsto_const_nhds)
  have hp_eq : oscP (radialInitialData E (slowOscLogProfile E g)) = Filter.liminf g Filter.atTop :=
    (oscP_eq_of_eqOn_Ici hH_eq).trans ((liminf_comp_unbounded_periodic Real.two_pi_pos hg_cont
      hg_per ⟨0, hlog_add_one⟩ hω_top).trans h_liminf_g.symm)
  have hq_eq : oscQ (radialInitialData E (slowOscLogProfile E g)) = Filter.limsup g Filter.atTop :=
    (oscQ_eq_of_eqOn_Ici hH_eq).trans ((limsup_comp_unbounded_periodic Real.two_pi_pos hg_cont
      hg_per ⟨0, hlog_add_one⟩ hω_top).trans h_limsup_g.symm)
  have hlt_g : Filter.liminf g Filter.atTop < Filter.limsup g Filter.atTop := by
    rw [h_liminf_g, h_limsup_g]
    exact sInf_lt_sSup_of_periodic_nonconstant Real.two_pi_pos hg_cont hg_per hg_nc
  have hlt_αβ : oscAlpha (radialInitialData E (slowOscLogProfile E g)) <
      oscBeta (radialInitialData E (slowOscLogProfile E g)) := by
    refine (oscAlpha_lt_oscBeta_iff (continuous_radialInitialData (E := E) hφ_cont)
      (memLp_radialInitialData_top (E := E) hφ_cont hφ_bdd)).mpr ?_
    rw [hp_eq, hq_eq]; exact hlt_g
  exact ⟨hφ_slow, hφ_cont, hφ_bdd, hH_eq, hp_eq, hq_eq, hlt_g, hlt_αβ⟩

end SlowOscillationProfile

/-! ### 3. Prescribing `r < α < β < s` (`thm_main_2_symmetric`, `thm_main_2_explicit`) -/

section TheoremMain2

private lemma heatCauchyPotential_radialInitialData_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (Set.Ici 0)) (hφ₁_bdd : MemLp φ₁ ⊤ (volume.restrict (Set.Ici 0)))
    (hφ₂_cont : ContinuousOn φ₂ (Set.Ici 0)) (hφ₂_bdd : MemLp φ₂ ⊤ (volume.restrict (Set.Ici 0)))
    (t : ℝ) :
    TauCeti.heatCauchyPotential (radialInitialData E (φ₁ + φ₂)) t 0 =
      TauCeti.heatCauchyPotential (radialInitialData E φ₁) t 0 +
        TauCeti.heatCauchyPotential (radialInitialData E φ₂) t 0 := by
  obtain ⟨M₁, _, hM₁⟩ := exists_abs_radialInitialData_le (E := E) hφ₁_cont hφ₁_bdd
  obtain ⟨M₂, _, hM₂⟩ := exists_abs_radialInitialData_le (E := E) hφ₂_cont hφ₂_bdd
  rw [show radialInitialData E (φ₁ + φ₂) = radialInitialData E φ₁ + radialInitialData E φ₂ from
    funext fun x ↦ by simp [radialInitialData_apply]]
  exact TauCeti.heatCauchyPotential_add (continuous_radialInitialData hφ₁_cont)
    (fun x ↦ by simpa only [Real.norm_eq_abs] using hM₁ x)
    (continuous_radialInitialData hφ₂_cont)
    (fun x ↦ by simpa only [Real.norm_eq_abs] using hM₂ x) t 0

private lemma oscAlpha_beta_radial_add_of_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (Set.Ici 0)) (hφ₁_bdd : MemLp φ₁ ⊤ (volume.restrict (Set.Ici 0)))
    (hφ₂_cont : ContinuousOn φ₂ (Set.Ici 0)) (hφ₂_bdd : MemLp φ₂ ⊤ (volume.restrict (Set.Ici 0)))
    (htend : Filter.Tendsto
      (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E φ₂) t 0) Filter.atTop (𝓝 0)) :
    oscAlpha (radialInitialData E (φ₁ + φ₂)) = oscAlpha (radialInitialData E φ₁) ∧
      oscBeta (radialInitialData E (φ₁ + φ₂)) = oscBeta (radialInitialData E φ₁) := by
  have hu_diff : Filter.Tendsto
      (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E (φ₁ + φ₂)) t 0 -
        TauCeti.heatCauchyPotential (radialInitialData E φ₁) t 0) Filter.atTop (𝓝 0) := by
    simpa [heatCauchyPotential_radialInitialData_add hφ₁_cont hφ₁_bdd hφ₂_cont hφ₂_bdd] using
      htend
  obtain ⟨M₁, _, hM₁⟩ := exists_abs_radialInitialData_le (E := E) hφ₁_cont hφ₁_bdd
  have hu₁_bdd : ∃ M, ∀ᶠ t in Filter.atTop,
      |TauCeti.heatCauchyPotential (radialInitialData E φ₁) t 0| ≤ M :=
    ⟨M₁, Filter.Eventually.of_forall fun t ↦ abs_heatCauchyPotential_le_of_abs_le hM₁ t 0⟩
  exact ⟨by rw [oscAlpha_apply, liminf_eq_of_tendsto_sub_zero hu_diff hu₁_bdd, ← oscAlpha_apply],
    by rw [oscBeta_apply, limsup_eq_of_tendsto_sub_zero hu_diff hu₁_bdd, ← oscBeta_apply]⟩

private lemma heatCauchyPotential_radialInitialData_affine
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ψ₀ : ℝ → ℝ}
    (hψ₀_cont : ContinuousOn ψ₀ (Set.Ici 0)) (hψ₀_bdd : MemLp ψ₀ ⊤ (volume.restrict (Set.Ici 0)))
    (c₁ c₂ t : ℝ) :
    TauCeti.heatCauchyPotential (radialInitialData E (fun τ ↦ c₁ * ψ₀ τ + c₂)) t 0 =
      c₁ * TauCeti.heatCauchyPotential (radialInitialData E ψ₀) t 0 + c₂ := by
  obtain ⟨M, _, hM⟩ := exists_abs_radialInitialData_le (E := E) hψ₀_cont hψ₀_bdd
  rw [show radialInitialData E (fun τ ↦ c₁ * ψ₀ τ + c₂) =
      c₁ • radialInitialData E ψ₀ + fun _ : E ↦ c₂ from
      funext fun x ↦ by simp [radialInitialData_apply, smul_eq_mul],
    TauCeti.heatCauchyPotential_add ((continuous_radialInitialData hψ₀_cont).const_smul c₁)
      (fun x ↦ by rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _))
      continuous_const (fun _ ↦ by rw [Real.norm_eq_abs]),
    TauCeti.heatCauchyPotential_smul, heatCauchyPotential_const, smul_eq_mul]

private lemma hasSlowOscillation_sin_log_affine {a b m : ℝ} (hm : 0 < m) :
    HasSlowOscillation (fun τ : ℝ ↦ a * Real.sin (m * Real.log (τ + 1)) + b) := by
  rw [hasSlowOscillation_iff]
  refine ⟨|a| * m, by positivity, Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun τ hτ ↦ ?_⟩
  have hτ1 : 0 < τ + 1 := by linarith
  have hd : HasDerivAt (fun s : ℝ ↦ a * Real.sin (m * Real.log (s + 1)) + b)
      (a * (Real.cos (m * Real.log (τ + 1)) * (m * (τ + 1)⁻¹))) τ :=
    ((((((hasDerivAt_id' τ).add_const 1).log hτ1.ne').const_mul m).congr_deriv
      (by ring)).sin.const_mul a).add_const b
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, abs_mul, abs_mul, abs_mul, abs_of_pos hm, abs_of_pos (inv_pos.mpr hτ1)]
  calc |a| * (|Real.cos (m * Real.log (τ + 1))| * (m * (τ + 1)⁻¹))
      ≤ |a| * (1 * (m * τ⁻¹)) := by gcongr <;> [exact Real.abs_cos_le_one _; linarith]
    _ = |a| * m / τ := by rw [one_mul, div_eq_mul_inv]; ring

private lemma continuousOn_sin_log_affine (a b m : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ a * Real.sin (m * Real.log (τ + 1)) + b) (Set.Ici 0) :=
  (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul
    (Real.continuousOn_log.comp (continuous_id'.add continuous_const).continuousOn
      fun τ hτ ↦ (by linarith [Set.mem_Ici.mp hτ] : (0 : ℝ) < τ + 1).ne')))).add
    continuousOn_const

private lemma abs_sin_log_affine_le (a b m τ : ℝ) :
    |a * Real.sin (m * Real.log (τ + 1)) + b| ≤ |a| + |b| :=
  (abs_add_le _ _).trans (by
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) le_rfl)

/-- Symmetric case (`r + s = α + β`) of prescribing `r < α < β < s`: using
`φ₁(τ) = ((s - r) / 2) * sin(m * log(τ + 1)) + (s + r) / 2` with `m > 0` chosen via
intermediate value theorem so `√(mellinTildeA E m ^ 2 + mellinTildeB E m ^ 2) = (β - α) / (s - r)`,
we obtain `HasSlowOscillation φ₁` and
`(oscR φ₁, oscAlpha (radialInitialData E φ₁), oscBeta (radialInitialData E φ₁), oscS φ₁) =
(r, α, β, s)`. -/
theorem thm_main_2_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {r α β s : ℝ} (hrα : r < α) (hαβ : α < β) (hβs : β < s) (hsym : r + s = α + β) :
    ∃ m > 0,
      let φ₁ : ℝ → ℝ := fun τ ↦ ((s - r) / 2) * Real.sin (m * Real.log (τ + 1)) + (s + r) / 2
      ContinuousOn φ₁ (Set.Ici 0) ∧ MemLp φ₁ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E φ₁) ∧ MemLp (radialInitialData E φ₁) ⊤ volume ∧
      HasSlowOscillation φ₁ ∧ oscR φ₁ = r ∧ oscAlpha (radialInitialData E φ₁) = α ∧
      oscBeta (radialInitialData E φ₁) = β ∧ oscS φ₁ = s := by
  have hrs : 0 < s - r := by linarith
  obtain ⟨m, hm, hm_eq⟩ := exists_pos_mellinTildeA_mellinTildeB_sqrt_eq E
    (⟨div_pos (sub_pos.mpr hαβ) hrs, (div_lt_one hrs).mpr (by linarith)⟩ :
      (β - α) / (s - r) ∈ Set.Ioo (0 : ℝ) 1)
  refine ⟨m, hm, ?_⟩; dsimp only
  set C₁ : ℝ := (s - r) / 2; set C₂ : ℝ := (s + r) / 2
  set φ₁ : ℝ → ℝ := fun τ ↦ C₁ * Real.sin (m * Real.log (τ + 1)) + C₂
  have hC₁ : 0 < C₁ := by dsimp [C₁]; linarith
  have hφ₁_cont : ContinuousOn φ₁ (Set.Ici 0) := continuousOn_sin_log_affine C₁ C₂ m
  have hφ₁_bdd : MemLp φ₁ ⊤ (volume.restrict (Set.Ici 0)) :=
    (PDE.memLp_top_Ici_iff_exists_abs_le hφ₁_cont).mpr
      ⟨|C₁| + |C₂|, by positivity, fun τ _ ↦ abs_sin_log_affine_le C₁ C₂ m τ⟩
  have hφ₁_eq : φ₁ = fun t ↦ C₁ * Real.sin (m * Real.log (t + 1)) +
      0 * Real.cos (m * Real.log (t + 1)) + C₂ := funext fun _ ↦ by simp [φ₁]
  set ψ₀ : ℝ → ℝ := fun τ ↦ Real.sin (m * Real.log (τ + 1))
  have hψ₀_cont : ContinuousOn ψ₀ (Set.Ici 0) := by
    simpa [ψ₀] using continuousOn_sin_log_affine 1 0 m
  have hψ₀_bdd : MemLp ψ₀ ⊤ (volume.restrict (Set.Ici 0)) :=
    (PDE.memLp_top_Ici_iff_exists_abs_le hψ₀_cont).mpr
      ⟨1, zero_le_one, fun _ _ ↦ Real.abs_sin_le_one _⟩
  set A := mellinTildeA E m; set B := mellinTildeB E m
  set g : ℝ → ℝ := fun t ↦ (C₁ * A) * Real.sin (m * Real.log √(4 * t)) +
    (C₁ * B) * Real.cos (m * Real.log √(4 * t)) + C₂
  have hdiff_tend : Filter.Tendsto
      (fun t ↦ |TauCeti.heatCauchyPotential (radialInitialData E φ₁) t 0 - g t|)
      Filter.atTop (𝓝 0) := by
    have hmain :=
      (tendsto_abs_integral_sin_log_sqrt_four_mul_sub_mellinTildeA_mellinTildeB E m).const_mul C₁
    rw [mul_zero] at hmain
    refine hmain.congr' (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    dsimp only
    rw [show φ₁ = fun τ ↦ C₁ * ψ₀ τ + C₂ from rfl,
      heatCauchyPotential_radialInitialData_affine hψ₀_cont hψ₀_bdd C₁ C₂ t,
      heatCauchyPotential_radialInitialData_zero_eq hψ₀_cont hψ₀_bdd ht]
    dsimp only [g, ψ₀, A, B]; rw [← abs_of_pos hC₁, ← abs_mul, abs_of_pos hC₁]; congr 1; ring
  have hg_bdd : ∃ M, ∀ᶠ t in Filter.atTop, |g t| ≤ M := by
    refine ⟨|C₁ * A| + |C₁ * B| + |C₂|, Filter.Eventually.of_forall fun t ↦ ?_⟩
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
    rw [abs_mul (C₁ * A), abs_mul (C₁ * B)]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hsqrt : √((C₁ * A) ^ 2 + (C₁ * B) ^ 2) = (β - α) / 2 := by
    rw [show (C₁ * A) ^ 2 + (C₁ * B) ^ 2 = C₁ ^ 2 * (A ^ 2 + B ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg C₁), Real.sqrt_sq hC₁.le]
    dsimp only [A, B]; rw [hm_eq]; dsimp [C₁]; field_simp [hrs.ne']
  refine ⟨hφ₁_cont, hφ₁_bdd, continuous_radialInitialData hφ₁_cont,
    memLp_radialInitialData_top hφ₁_cont hφ₁_bdd, hasSlowOscillation_sin_log_affine hm,
    by rw [oscR_apply, hφ₁_eq, liminf_sin_cos_mul_log_add_one hm C₁ 0 C₂]
       simp [Real.sqrt_sq hC₁.le]; dsimp [C₁, C₂]; linarith,
    by rw [oscAlpha_apply, liminf_eq_of_tendsto_abs_sub_zero hdiff_tend hg_bdd,
         liminf_sin_cos_mul_log_sqrt_four_mul hm (C₁ * A) (C₁ * B) C₂, hsqrt]
       dsimp [C₂]; linarith,
    by rw [oscBeta_apply, limsup_eq_of_tendsto_abs_sub_zero hdiff_tend hg_bdd,
         limsup_sin_cos_mul_log_sqrt_four_mul hm (C₁ * A) (C₁ * B) C₂, hsqrt]
       dsimp [C₂]; linarith,
    by rw [oscS_apply, hφ₁_eq, limsup_sin_cos_mul_log_add_one hm C₁ 0 C₂]
       simp [Real.sqrt_sq hC₁.le]; dsimp [C₁, C₂]; linarith⟩

/-- Explicit decomposition form for prescribing arbitrary real numbers `r < α < β < s`: there
exist constants `m > 0`, `C₁ > 0`, `C₂ : ℝ`, and a continuous `2π`-periodic nonzero zero-mean
function `ψ : ℝ → ℝ` such that `φ₀(τ) = (C₁ * sin(m * log(τ + 1)) + C₂) + ψ(τ)` achieves
`(oscR, oscAlpha, oscBeta, oscS) = (r, α, β, s)`. -/
theorem thm_main_2_explicit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {r α β s : ℝ} (hrα : r < α) (hαβ : α < β) (hβs : β < s) :
    ∃ m > 0, ∃ C₁ > 0, ∃ C₂ : ℝ, ∃ ψ : ℝ → ℝ,
      Continuous ψ ∧ Function.Periodic ψ (2 * Real.pi) ∧ ψ ≠ 0 ∧
      (2 * Real.pi)⁻¹ * (∫ τ in (0 : ℝ)..(2 * Real.pi), ψ τ) = 0 ∧
      (let φ₀ := fun τ ↦ (C₁ * Real.sin (m * Real.log (τ + 1)) + C₂) + ψ τ
       ContinuousOn φ₀ (Set.Ici 0) ∧ MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
       Continuous (radialInitialData E φ₀) ∧ MemLp (radialInitialData E φ₀) ⊤ volume ∧
       oscR φ₀ = r ∧ oscAlpha (radialInitialData E φ₀) = α ∧
       oscBeta (radialInitialData E φ₀) = β ∧ oscS φ₀ = s) := by
  set η : ℝ := min (α - r) (s - β) / 2; set r' : ℝ := α - η; set δ : ℝ := β + η
  have hrr' : r < r' := by
    have : η ≤ (α - r) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    dsimp [r', η] at *; linarith [sub_pos.mpr hrα]
  have hδs : δ < s := by
    have : η ≤ (s - β) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    dsimp [δ, η] at *; linarith [sub_pos.mpr hβs]
  have hη : 0 < η := half_pos (lt_min (sub_pos.mpr hrα) (sub_pos.mpr hβs))
  obtain ⟨m, hm, hsym⟩ := thm_main_2_symmetric (E := E) (show r' < α by dsimp [r']; linarith)
    hαβ (show β < δ by dsimp [δ]; linarith) (show r' + δ = α + β by dsimp [r', δ]; ring)
  dsimp only at hsym; rcases hsym with ⟨hφ₁_cont, hφ₁_bdd, _, _, _, _, hα₁, hβ₁, _⟩
  set C₁ : ℝ := (δ - r') / 2; set C₂ : ℝ := (δ + r') / 2
  have hC₁ : 0 < C₁ := by dsimp [C₁]; linarith
  set φ₁ : ℝ → ℝ := fun τ ↦ C₁ * Real.sin (m * Real.log (τ + 1)) + C₂
  set a : ℝ := r' - r; set b : ℝ := s - δ
  have ha : 0 < a := sub_pos.mpr hrr'; have hb : 0 < b := sub_pos.mpr hδs
  set ψ : ℝ → ℝ := periodicZeroMeanTent a b
  have hψ_cont : Continuous ψ := continuous_periodicZeroMeanTent ha hb
  have hψ_per : Function.Periodic ψ (2 * Real.pi) := periodic_periodicZeroMeanTent a b
  have hψ_mean : (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), ψ τ = 0 :=
    integral_periodicZeroMeanTent_eq_zero ha hb
  refine ⟨m, hm, C₁, hC₁, C₂, ψ, hψ_cont, hψ_per, periodicZeroMeanTent_fun_ne_zero ha hb,
    hψ_mean, ?_⟩
  dsimp only; set φ₀ : ℝ → ℝ := fun τ ↦ (C₁ * Real.sin (m * Real.log (τ + 1)) + C₂) + ψ τ
  have hψ_bdd : MemLp ψ ⊤ (volume.restrict (Set.Ici 0)) :=
    memLp_top_Ici_of_continuousOn_two_pi_periodic hψ_cont.continuousOn fun τ _ ↦ hψ_per τ
  have hu₂_tend : Filter.Tendsto
      (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E ψ) t 0) Filter.atTop (𝓝 0) := by
    simpa only [hψ_mean] using (lem_ave (E := E) hψ_cont.continuousOn fun τ _ ↦ hψ_per τ).2.2
  obtain ⟨hα_shift, hβ_shift⟩ := oscAlpha_beta_radial_add_of_tendsto_zero
    hφ₁_cont hφ₁_bdd hψ_cont.continuousOn hψ_bdd hu₂_tend
  refine ⟨hφ₁_cont.add hψ_cont.continuousOn, hφ₁_bdd.add hψ_bdd,
    continuous_radialInitialData (hφ₁_cont.add hψ_cont.continuousOn),
    memLp_radialInitialData_top (hφ₁_cont.add hψ_cont.continuousOn) (hφ₁_bdd.add hψ_bdd),
    ?_, by rw [show φ₀ = φ₁ + ψ from rfl, hα_shift, hα₁],
    by rw [show φ₀ = φ₁ + ψ from rfl, hβ_shift, hβ₁], ?_⟩
  · rw [oscR_apply, liminf_sin_log_add_periodic hm hC₁.le hψ_cont hψ_per,
      sInf_periodicZeroMeanTent ha hb]; dsimp [C₁, C₂, a]; ring
  · rw [oscS_apply, limsup_sin_log_add_periodic hm hC₁.le hψ_cont hψ_per,
      sSup_periodicZeroMeanTent ha hb]; dsimp [C₁, C₂, b]; ring

/-- Prescribing four arbitrary strictly ordered asymptotic oscillation values `r < α < β < s`:
there exists radial initial data `φ₀ ∈ C^0([0, ∞)) ∩ L^∞([0, ∞))` satisfying
`liminf φ₀ = r`, `liminf u(0, t) = α`, `limsup u(0, t) = β`, and `limsup φ₀ = s`. -/
theorem thm_main_2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {r α β s : ℝ} (hrα : r < α) (hαβ : α < β) (hβs : β < s) :
    ∃ φ₀ : ℝ → ℝ,
      ContinuousOn φ₀ (Set.Ici 0) ∧ MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E φ₀) ∧ MemLp (radialInitialData E φ₀) ⊤ volume ∧
      Filter.liminf φ₀ Filter.atTop = r ∧
      Filter.liminf (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0)
        Filter.atTop = α ∧
      Filter.limsup (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0)
        Filter.atTop = β ∧
      Filter.limsup φ₀ Filter.atTop = s := by
  obtain ⟨m, _, C₁, _, C₂, ψ, _, _, _, _, hφ₀⟩ := thm_main_2_explicit (E := E) hrα hαβ hβs
  dsimp only at hφ₀
  exact ⟨fun τ ↦ (C₁ * Real.sin (m * Real.log (τ + 1)) + C₂) + ψ τ,
    hφ₀.1, hφ₀.2.1, hφ₀.2.2.1, hφ₀.2.2.2.1,
    by simpa only [oscR_apply] using hφ₀.2.2.2.2.1,
    by simpa only [oscAlpha_apply] using hφ₀.2.2.2.2.2.1,
    by simpa only [oscBeta_apply] using hφ₀.2.2.2.2.2.2.1,
    by simpa only [oscS_apply] using hφ₀.2.2.2.2.2.2.2⟩

end TheoremMain2

/-! ### 4. Degenerate cases (`thm_main_3`) and complete `r ≤ α ≤ β ≤ s` characterization -/

section TheoremMain3

/-- Extremely slow oscillatory radial profile `((β - α) / 2) * sin(log(log(τ + 2))) + (β + α) / 2`
achieving `r = α < β = s`. -/
def extremelySlowProfile (α β τ : ℝ) : ℝ :=
  ((β - α) / 2) * Real.sin (Real.log (Real.log (τ + 2))) + (β + α) / 2

theorem extremelySlowProfile_def (α β : ℝ) :
    extremelySlowProfile α β = fun τ ↦
      ((β - α) / 2) * Real.sin (Real.log (Real.log (τ + 2))) + (β + α) / 2 := by rfl

@[simp, grind =]
theorem extremelySlowProfile_apply (α β τ : ℝ) :
    extremelySlowProfile α β τ =
      ((β - α) / 2) * Real.sin (Real.log (Real.log (τ + 2))) + (β + α) / 2 := by rfl

private lemma continuousOn_sin_log_log_mul_add_two {c : ℝ} (hc : 0 ≤ c) :
    ContinuousOn (fun z : ℝ ↦ Real.sin (Real.log (Real.log (c * z + 2)))) (Set.Ici 0) :=
  Real.continuous_sin.comp_continuousOn
    (Real.continuousOn_log.comp (Real.continuousOn_log.comp
      ((continuous_const.mul continuous_id').add continuous_const).continuousOn
      fun z hz ↦ (by nlinarith [Set.mem_Ici.mp hz] : (0 : ℝ) < c * z + 2).ne')
      fun z hz ↦ (Real.log_pos (by nlinarith [Set.mem_Ici.mp hz] : (1 : ℝ) < c * z + 2)).ne')

private lemma continuousOn_extremelySlowProfile (α β : ℝ) :
    ContinuousOn (extremelySlowProfile α β) (Set.Ici 0) := by
  rw [extremelySlowProfile_def]
  exact (continuousOn_const.mul (by simpa only [one_mul] using
    continuousOn_sin_log_log_mul_add_two zero_le_one)).add continuousOn_const

private lemma memLp_extremelySlowProfile_top (α β : ℝ) :
    MemLp (extremelySlowProfile α β) ⊤ (volume.restrict (Set.Ici 0)) := by
  refine (PDE.memLp_top_Ici_iff_exists_abs_le (continuousOn_extremelySlowProfile α β)).mpr
    ⟨|(β - α) / 2| + |(β + α) / 2|, by positivity, fun τ _ ↦ ?_⟩
  rw [extremelySlowProfile_apply]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul]; exact add_le_add (mul_le_of_le_one_right (abs_nonneg _)
      (Real.abs_sin_le_one _)) le_rfl)

private lemma extremelySlowProfile_mem_Icc {α β : ℝ} (hαβ : α ≤ β) (τ : ℝ) :
    extremelySlowProfile α β τ ∈ Set.Icc α β := by
  rw [extremelySlowProfile_apply]
  have ⟨h1, h2⟩ := abs_le.mp (Real.abs_sin_le_one (Real.log (Real.log (τ + 2))))
  have hd : 0 ≤ (β - α) / 2 := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma integrableOn_exp_neg_sq_mul_pow_nat (k : ℕ) :
    IntegrableOn (fun z : ℝ ↦ Real.exp (-z ^ 2) * z ^ k) (Set.Ioi 0) :=
  IntegrableOn.congr_fun (integrableOn_exp_neg_sq_mul_rpow (k := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])) (fun _ _ ↦ by rw [Real.rpow_natCast])
    measurableSet_Ioi

private lemma tendsto_log_log_sqrt_four_mul_sub {z : ℝ} (hz : 0 < z) :
    Filter.Tendsto
      (fun t : ℝ ↦ Real.log (Real.log (√(4 * t) * z + 2)) - Real.log (Real.log √(4 * t)))
      Filter.atTop (𝓝 0) := by
  have hsqrt : Filter.Tendsto (fun t : ℝ ↦ √(4 * t)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id)
  have hlog : Filter.Tendsto (fun t : ℝ ↦ Real.log √(4 * t)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hsqrt
  have hnum : Filter.Tendsto (fun t : ℝ ↦ Real.log (z + 2 / √(4 * t)))
      Filter.atTop (𝓝 (Real.log z)) := (Real.continuousAt_log hz.ne').tendsto.comp
    (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt))
  have hlog_ratio : Filter.Tendsto
      (fun t : ℝ ↦ Real.log (1 + Real.log (z + 2 / √(4 * t)) / Real.log √(4 * t)))
      Filter.atTop (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa only [add_zero] using tendsto_const_nhds.add (hnum.div_atTop hlog))
  refine hlog_ratio.congr' (hsqrt.eventually_gt_atTop 1 |>.mono fun t ht1 ↦ ?_)
  have hs : 0 < √(4 * t) := zero_lt_one.trans ht1
  have hls : 0 < Real.log √(4 * t) := Real.log_pos ht1
  have hadd : 0 < z + 2 / √(4 * t) := add_pos hz (div_pos two_pos hs)
  have hprod : √(4 * t) * z + 2 = √(4 * t) * (z + 2 / √(4 * t)) := by field_simp [hs.ne']
  have hlprod : 0 < Real.log (√(4 * t) * z + 2) := Real.log_pos (by nlinarith)
  dsimp only; rw [← Real.log_div hlprod.ne' hls.ne', hprod, Real.log_mul hs.ne' hadd.ne']
  congr 1; field_simp [hls.ne']

/-- Asymptotic tracking of the Cauchy heat potential of `extremelySlowProfile α β` at the origin:
`u(0, t) - (((β - α) / 2) * sin(log(log √(4 * t))) + (β + α) / 2) → 0` as `t → ∞`. -/
theorem tendsto_abs_heatCauchyPotential_extremelySlowProfile_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (α β : ℝ) :
    Filter.Tendsto
      (fun t : ℝ ↦
        |TauCeti.heatCauchyPotential (radialInitialData E (extremelySlowProfile α β)) t 0 -
          (((β - α) / 2) * Real.sin (Real.log (Real.log √(4 * t))) + (β + α) / 2)|)
      Filter.atTop (𝓝 0) := by
  set C_dim : ℝ := (Module.finrank ℝ E : ℝ) * volume.real (Metric.ball (0 : E) 1) /
    Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hC_pos : 0 ≤ C_dim := by positivity
  let w : ℝ → ℝ := fun z ↦ Real.exp (-z ^ 2) * z ^ (Module.finrank ℝ E - 1)
  have hw_nonneg : ∀ {z : ℝ}, 0 < z → 0 ≤ w z := fun hz ↦
    mul_nonneg (Real.exp_pos _).le (pow_nonneg hz.le _)
  have hw_cont : ContinuousOn w (Set.Ioi 0) :=
    ((Real.continuous_exp.comp (continuous_pow 2).neg).mul (continuous_pow _)).continuousOn
  have hnorm_one : C_dim * ∫ z in Set.Ioi (0 : ℝ), w z = 1 := by
    have hm0 := mellinTildeA_zero E; rw [mellinTildeA_apply] at hm0
    simpa only [zero_mul, Real.cos_zero, mul_one] using hm0
  set ψ₀ : ℝ → ℝ := fun τ ↦ Real.sin (Real.log (Real.log (τ + 2)))
  have hψ₀_cont : ContinuousOn ψ₀ (Set.Ici 0) := by
    simpa only [ψ₀, one_mul] using continuousOn_sin_log_log_mul_add_two zero_le_one
  have hψ₀_bdd : MemLp ψ₀ ⊤ (volume.restrict (Set.Ici 0)) :=
    (PDE.memLp_top_Ici_iff_exists_abs_le hψ₀_cont).mpr
      ⟨1, zero_le_one, fun _ _ ↦ Real.abs_sin_le_one _⟩
  let F : ℝ → ℝ → ℝ := fun t z ↦ w z *
    |Real.sin (Real.log (Real.log (√(4 * t) * z + 2))) - Real.sin (Real.log (Real.log √(4 * t)))|
  have hint_base := integrableOn_exp_neg_sq_mul_pow_nat (Module.finrank ℝ E - 1)
  have hF_tend : Filter.Tendsto (fun t : ℝ ↦ ∫ z in Set.Ioi (0 : ℝ), F t z) Filter.atTop (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _ in Set.Ioi (0 : ℝ), (0 : ℝ) by simp]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun z ↦ 2 * w z)
      (Filter.Eventually.of_forall fun t ↦ (hw_cont.mul (continuous_abs.comp_continuousOn
        (((continuousOn_sin_log_log_mul_add_two (Real.sqrt_nonneg _)).mono
          Set.Ioi_subset_Ici_self).sub continuousOn_const))).aestronglyMeasurable
        measurableSet_Ioi)
      ?_ (hint_base.const_mul 2) ?_
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg hz), abs_abs]
      have hsub : |Real.sin (Real.log (Real.log (√(4 * t) * z + 2))) -
          Real.sin (Real.log (Real.log √(4 * t)))| ≤ 2 := (abs_sub _ _).trans (by
        linarith [Real.abs_sin_le_one (Real.log (Real.log (√(4 * t) * z + 2))),
          Real.abs_sin_le_one (Real.log (Real.log √(4 * t)))])
      simpa only [mul_comm (w z) 2] using mul_le_mul_of_nonneg_left hsub (hw_nonneg hz)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      have hsin : Filter.Tendsto
          (fun t : ℝ ↦ |Real.sin (Real.log (Real.log (√(4 * t) * z + 2))) -
            Real.sin (Real.log (Real.log √(4 * t)))|) Filter.atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ Real.abs_sin_sub_sin_le _ _)
          (by simpa only [abs_zero, Function.comp_def] using
            (continuous_abs.tendsto 0).comp (tendsto_log_log_sqrt_four_mul_sub hz))
      simpa [F] using hsin.const_mul (w z)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    (by simpa only [mul_zero] using hF_tend.const_mul (|(β - α) / 2| * C_dim))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [show extremelySlowProfile α β = fun τ ↦ ((β - α) / 2) * ψ₀ τ + (β + α) / 2 from rfl,
    heatCauchyPotential_radialInitialData_affine hψ₀_cont hψ₀_bdd ((β - α) / 2) ((β + α) / 2) t,
    heatCauchyPotential_radialInitialData_zero_eq hψ₀_cont hψ₀_bdd ht]
  set I₁ := ∫ z in Set.Ioi (0 : ℝ), w z * Real.sin (Real.log (Real.log (√(4 * t) * z + 2)))
  set c := Real.sin (Real.log (Real.log √(4 * t)))
  have hint1 : IntegrableOn
      (fun z : ℝ ↦ w z * Real.sin (Real.log (Real.log (√(4 * t) * z + 2)))) (Set.Ioi 0) := by
    refine hint_base.integrable.mono'
      ((hw_cont.mul ((continuousOn_sin_log_log_mul_add_two (Real.sqrt_nonneg _)).mono
        Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg hz)]
    exact mul_le_of_le_one_right (hw_nonneg hz) (Real.abs_sin_le_one _)
  have hcongr : (∫ z in Set.Ioi (0 : ℝ), w z *
      (Real.sin (Real.log (Real.log (√(4 * t) * z + 2))) - c)) =
      I₁ - (∫ z in Set.Ioi (0 : ℝ), w z) * c := by
    have h1 := MeasureTheory.integral_sub hint1 (hint_base.mul_const c)
    rw [MeasureTheory.integral_mul_const] at h1; rw [← h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by ring
  have hdiff_c : C_dim * I₁ - c = C_dim * ∫ z in Set.Ioi (0 : ℝ),
      w z * (Real.sin (Real.log (Real.log (√(4 * t) * z + 2))) - c) := by
    rw [hcongr, mul_sub, ← mul_assoc, hnorm_one, one_mul]
  calc |((β - α) / 2 * (C_dim * I₁) + (β + α) / 2) - ((β - α) / 2 * c + (β + α) / 2)|
      = |(β - α) / 2| * (C_dim * |∫ z in Set.Ioi (0 : ℝ),
          w z * (Real.sin (Real.log (Real.log (√(4 * t) * z + 2))) - c)|) := by
        rw [show ((β - α) / 2 * (C_dim * I₁) + (β + α) / 2) -
            ((β - α) / 2 * c + (β + α) / 2) = (β - α) / 2 * (C_dim * I₁ - c) by ring,
          abs_mul, hdiff_c, abs_mul, abs_of_nonneg hC_pos]
    _ ≤ |(β - α) / 2| * C_dim * ∫ z in Set.Ioi (0 : ℝ), F t z := by
        rw [mul_assoc]; gcongr
        refine (Real.norm_eq_abs _ ▸ MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
        exact setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg hz)]

private lemma osc_extremelySlowProfile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {α β : ℝ} (hαβ : α ≤ β) :
    ContinuousOn (extremelySlowProfile α β) (Set.Ici 0) ∧
      MemLp (extremelySlowProfile α β) ⊤ (volume.restrict (Set.Ici 0)) ∧
      oscR (extremelySlowProfile α β) = α ∧
      oscAlpha (radialInitialData E (extremelySlowProfile α β)) = α ∧
      oscBeta (radialInitialData E (extremelySlowProfile α β)) = β ∧
      oscS (extremelySlowProfile α β) = β := by
  have hC : 0 ≤ (β - α) / 2 := by linarith
  have h1 : extremelySlowProfile α β =
      fun τ ↦ ((β - α) / 2) * Real.sin (Real.log (Real.log (τ + 2))) +
        0 * Real.cos (Real.log (Real.log (τ + 2))) + (β + α) / 2 := by ext τ; simp
  have hg_bdd : ∃ M, ∀ᶠ t in Filter.atTop,
      |((β - α) / 2) * Real.sin (Real.log (Real.log √(4 * t))) + (β + α) / 2| ≤ M :=
    ⟨(β - α) / 2 + |(β + α) / 2|, Filter.Eventually.of_forall fun t ↦ (abs_add_le _ _).trans
      (by rw [abs_mul, abs_of_nonneg hC]
          exact add_le_add (mul_le_of_le_one_right hC (Real.abs_sin_le_one _)) le_rfl)⟩
  have htrack := tendsto_abs_heatCauchyPotential_extremelySlowProfile_sub (E := E) α β
  have hrew : (fun t : ℝ ↦ ((β - α) / 2) * Real.sin (Real.log (Real.log √(4 * t))) + (β + α) / 2) =
      fun t ↦ ((β - α) / 2) * Real.sin (Real.log (Real.log √(4 * t))) +
        0 * Real.cos (Real.log (Real.log √(4 * t))) + (β + α) / 2 := funext fun _ ↦ by ring
  refine ⟨continuousOn_extremelySlowProfile α β, memLp_extremelySlowProfile_top α β, ?_, ?_, ?_, ?_⟩
  · rw [oscR_apply, h1, liminf_sin_cos_log_log_add_two]; simp [Real.sqrt_sq hC]; linarith
  · rw [oscAlpha_apply, liminf_eq_of_tendsto_abs_sub_zero htrack hg_bdd, hrew,
      liminf_sin_cos_log_log_sqrt_four_mul]; simp [Real.sqrt_sq hC]; linarith
  · rw [oscBeta_apply, limsup_eq_of_tendsto_abs_sub_zero htrack hg_bdd, hrew,
      limsup_sin_cos_log_log_sqrt_four_mul]; simp [Real.sqrt_sq hC]; linarith
  · rw [oscS_apply, h1, limsup_sin_cos_log_log_add_two]; simp [Real.sqrt_sq hC]; linarith

/-- Peak centers `τ_m = exp(exp(2 m π + π / 2)) - 2` for the sparse triangular bump train. -/
def sparseBumpCenter (m : ℕ) : ℝ :=
  Real.exp (Real.exp (2 * (m : ℝ) * Real.pi + Real.pi / 2)) - 2

theorem sparseBumpCenter_def :
    sparseBumpCenter = fun m : ℕ ↦
      Real.exp (Real.exp (2 * (m : ℝ) * Real.pi + Real.pi / 2)) - 2 := by rfl

@[simp, grind =]
theorem sparseBumpCenter_apply (m : ℕ) :
    sparseBumpCenter m = Real.exp (Real.exp (2 * (m : ℝ) * Real.pi + Real.pi / 2)) - 2 := by rfl

/-- Trough points `τ̃_m = exp(exp(2 m π + 3 π / 2)) - 2` interleaved between consecutive
`sparseBumpCenter` peaks. -/
def sparseBumpZero (m : ℕ) : ℝ :=
  Real.exp (Real.exp (2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2)) - 2

theorem sparseBumpZero_def :
    sparseBumpZero = fun m : ℕ ↦
      Real.exp (Real.exp (2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2)) - 2 := by rfl

@[simp, grind =]
theorem sparseBumpZero_apply (m : ℕ) :
    sparseBumpZero m = Real.exp (Real.exp (2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2)) - 2 := by rfl

/-- Sparse triangular bump train of height `h` and half-width `1 / 2` centered at
`sparseBumpCenter m` (`m : ℕ`). -/
def sparseBumpTrain (h τ : ℝ) : ℝ :=
  ∑' m : ℕ, h * max 0 (1 - 2 * |τ - sparseBumpCenter m|)

theorem sparseBumpTrain_def (h : ℝ) :
    sparseBumpTrain h = fun τ ↦
      ∑' m : ℕ, h * max 0 (1 - 2 * |τ - sparseBumpCenter m|) := by rfl

@[simp, grind =]
theorem sparseBumpTrain_apply (h τ : ℝ) :
    sparseBumpTrain h τ = ∑' m : ℕ, h * max 0 (1 - 2 * |τ - sparseBumpCenter m|) := by rfl

private lemma sparseBumpCenter_ge_sq_add_three (m : ℕ) :
    (m : ℝ) ^ 2 + 3 ≤ sparseBumpCenter m := by
  rw [sparseBumpCenter_apply]; set x : ℝ := 2 * (m : ℝ) * Real.pi + Real.pi / 2
  have hx : 6 * (m : ℝ) + 3 / 2 ≤ x := by
    have := Real.pi_gt_three; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; dsimp [x]; nlinarith
  have hu : 6 * (m : ℝ) + 5 / 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hsq : (1 + Real.exp x / 2) ^ 2 ≤ Real.exp (Real.exp x) := by
    rw [← show (Real.exp (Real.exp x / 2)) ^ 2 = Real.exp (Real.exp x) from by
      rw [sq, ← Real.exp_add, add_halves]]
    exact pow_le_pow_left₀ (by linarith [(Real.exp_pos x).le])
      (by linarith [Real.add_one_le_exp (Real.exp x / 2)]) 2
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma exp_exp_gap_ge_twelve {u v : ℝ} (hu : 1 ≤ u) (huv : 3 ≤ v - u) :
    12 ≤ Real.exp (Real.exp v) - Real.exp (Real.exp u) := by
  have heu : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h1 : 4 ≤ Real.exp (v - u) := by linarith [Real.add_one_le_exp (v - u)]
  have hev : Real.exp v = Real.exp u * Real.exp (v - u) := by rw [← Real.exp_add, add_sub_cancel]
  have hdiff_e : 6 ≤ Real.exp v - Real.exp u := by nlinarith
  have h3 : 1 + (Real.exp v - Real.exp u) ≤ Real.exp (Real.exp v - Real.exp u) := by
    linarith [Real.add_one_le_exp (Real.exp v - Real.exp u)]
  have heeu : 2 ≤ Real.exp (Real.exp u) := by linarith [Real.add_one_le_exp (Real.exp u)]
  have hmul : Real.exp (Real.exp v) =
      Real.exp (Real.exp u) * Real.exp (Real.exp v - Real.exp u) := by
    rw [← Real.exp_add, add_sub_cancel]
  nlinarith

private lemma sparseBumpCenter_add_twelve_le_zero (m : ℕ) :
    sparseBumpCenter m + 12 ≤ sparseBumpZero m := by
  rw [sparseBumpCenter_apply, sparseBumpZero_apply]
  have hpi := Real.pi_gt_three; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith [exp_exp_gap_ge_twelve (by nlinarith : 1 ≤ 2 * (m : ℝ) * Real.pi + Real.pi / 2)
    (by linarith : 3 ≤ (2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2) -
      (2 * (m : ℝ) * Real.pi + Real.pi / 2))]

private lemma sparseBumpZero_add_twelve_le_center_succ (m : ℕ) :
    sparseBumpZero m + 12 ≤ sparseBumpCenter (m + 1) := by
  rw [sparseBumpZero_apply, sparseBumpCenter_apply]
  have hpi := Real.pi_gt_three; have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : 3 ≤ (2 * ((m + 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2) -
      (2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2) := by push_cast; linarith
  linarith [exp_exp_gap_ge_twelve (by nlinarith : 1 ≤ 2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2) h2]

private lemma sparseBumpCenter_mono {m k : ℕ} (hmk : m ≤ k) :
    sparseBumpCenter m ≤ sparseBumpCenter k := by
  induction k with
  | zero => simp [Nat.le_zero.mp hmk]
  | succ k ih =>
      rcases hmk.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (by
          linarith [sparseBumpCenter_add_twelve_le_zero k,
            sparseBumpZero_add_twelve_le_center_succ k])

private lemma twelve_le_abs_sparseBumpZero_sub_center (m k : ℕ) :
    12 ≤ |sparseBumpZero k - sparseBumpCenter m| := by
  rcases le_or_gt m k with hmk | hkm
  · have := sparseBumpCenter_add_twelve_le_zero k; have := sparseBumpCenter_mono hmk
    rw [abs_of_nonneg (by linarith)]; linarith
  · have := sparseBumpZero_add_twelve_le_center_succ k; have := sparseBumpCenter_mono hkm
    rw [abs_of_nonpos (by linarith)]; linarith

private lemma twentyFour_le_abs_sparseBumpCenter_sub {m k : ℕ} (hmk : m ≠ k) :
    24 ≤ |sparseBumpCenter m - sparseBumpCenter k| := by
  rcases lt_or_gt_of_ne hmk with hlt | hgt
  · have := sparseBumpCenter_add_twelve_le_zero m
    have := sparseBumpZero_add_twelve_le_center_succ m; have := sparseBumpCenter_mono hlt
    rw [abs_of_nonpos (by linarith)]; linarith
  · have := sparseBumpCenter_add_twelve_le_zero k
    have := sparseBumpZero_add_twelve_le_center_succ k; have := sparseBumpCenter_mono hgt
    rw [abs_of_nonneg (by linarith)]; linarith

private lemma sparseBumpTrain_eq_finset_sum {h τ R : ℝ} (hτ : τ ≤ R) :
    sparseBumpTrain h τ =
      ∑ m ∈ Finset.range (Nat.floor √(max R 0) + 1),
        h * max 0 (1 - 2 * |τ - sparseBumpCenter m|) := by
  rw [sparseBumpTrain_apply]; refine tsum_eq_sum fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  have hm_gt : √(max R 0) < (m : ℝ) :=
    (Nat.lt_floor_add_one √(max R 0)).trans_le (by exact_mod_cast hm)
  have hsq : √(max R 0) ^ 2 = max R 0 := Real.sq_sqrt (le_max_right R 0)
  have hR_lt : R < (m : ℝ) ^ 2 :=
    (le_max_left R 0).trans_lt (by nlinarith [Real.sqrt_nonneg (max R 0)])
  have habs : 1 / 2 < |τ - sparseBumpCenter m| := by
    rw [abs_of_nonpos (by linarith [sparseBumpCenter_ge_sq_add_three m])]
    linarith [sparseBumpCenter_ge_sq_add_three m]
  rw [max_eq_left (by linarith), mul_zero]

private lemma continuous_sparseBumpTrain (h : ℝ) : Continuous (sparseBumpTrain h) := by
  rw [continuous_iff_continuousAt]; intro τ₀
  have heq : (fun τ ↦ ∑ m ∈ Finset.range (Nat.floor √(max (τ₀ + 1) 0) + 1),
      h * max 0 (1 - 2 * |τ - sparseBumpCenter m|)) =ᶠ[𝓝 τ₀] sparseBumpTrain h :=
    Filter.eventually_of_mem (Iio_mem_nhds (by linarith : τ₀ < τ₀ + 1)) fun τ hτ ↦
      (sparseBumpTrain_eq_finset_sum hτ.le).symm
  exact (by fun_prop : Continuous fun τ : ℝ ↦
    ∑ m ∈ Finset.range (Nat.floor √(max (τ₀ + 1) 0) + 1),
      h * max 0 (1 - 2 * |τ - sparseBumpCenter m|)).continuousAt.congr heq

private lemma sparseBumpTrain_nonneg {h : ℝ} (hh : 0 ≤ h) (τ : ℝ) : 0 ≤ sparseBumpTrain h τ := by
  rw [sparseBumpTrain_eq_finset_sum le_rfl]
  exact Finset.sum_nonneg fun m _ ↦ mul_nonneg hh (le_max_left _ _)

private lemma sparseBumpTrain_le {h : ℝ} (hh : 0 ≤ h) (τ : ℝ) : sparseBumpTrain h τ ≤ h := by
  by_cases hex : ∃ m : ℕ, |τ - sparseBumpCenter m| < 1 / 2
  · obtain ⟨m, hm⟩ := hex; rw [sparseBumpTrain_apply, tsum_eq_single m]
    · exact mul_le_of_le_one_right hh
        (max_le zero_le_one (by linarith [abs_nonneg (τ - sparseBumpCenter m)]))
    · intro k hkm
      have h24 := twentyFour_le_abs_sparseBumpCenter_sub hkm
      have := abs_sub_le (sparseBumpCenter m) τ (sparseBumpCenter k)
      rw [abs_sub_comm (sparseBumpCenter m) τ,
        abs_sub_comm (sparseBumpCenter m) (sparseBumpCenter k)] at this
      rw [max_eq_left (by linarith), mul_zero]
  · push Not at hex; rw [sparseBumpTrain_apply]
    simp only [fun m ↦ show h * max 0 (1 - 2 * |τ - sparseBumpCenter m|) = 0 by
      rw [max_eq_left (by linarith [hex m]), mul_zero], tsum_zero, hh]

private lemma memLp_sparseBumpTrain_top {h : ℝ} (hh : 0 ≤ h) :
    MemLp (sparseBumpTrain h) ⊤ (volume.restrict (Set.Ici 0)) :=
  (PDE.memLp_top_Ici_iff_exists_abs_le (continuous_sparseBumpTrain h).continuousOn).mpr ⟨h, hh,
    fun τ _ ↦ by rw [abs_of_nonneg (sparseBumpTrain_nonneg hh τ)]; exact sparseBumpTrain_le hh τ⟩

private lemma sparseBumpTrain_center (h : ℝ) (m : ℕ) :
    sparseBumpTrain h (sparseBumpCenter m) = h := by
  rw [sparseBumpTrain_apply, tsum_eq_single m]
  · simp
  · intro k hkm
    rw [max_eq_left (by linarith [twentyFour_le_abs_sparseBumpCenter_sub (Ne.symm hkm)]), mul_zero]

private lemma sparseBumpTrain_zero (h : ℝ) (m : ℕ) :
    sparseBumpTrain h (sparseBumpZero m) = 0 := by
  rw [sparseBumpTrain_apply]
  simp only [fun k ↦ show h * max 0 (1 - 2 * |sparseBumpZero m - sparseBumpCenter k|) = 0 by
    rw [max_eq_left (by linarith [twelve_le_abs_sparseBumpZero_sub_center k m]), mul_zero],
    tsum_zero]

private lemma intervalIntegral_sum_nat {s : Finset ℕ} {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
      simp_rw [Finset.sum_insert hj]
      have ht : IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b := by
        rw [show (fun x ↦ ∑ i ∈ t, f i x) = ∑ i ∈ t, f i from
          funext fun x ↦ (Finset.sum_apply x t f).symm]
        exact IntervalIntegrable.sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j t)) ht,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegral_tent_le {h : ℝ} (hh : 0 ≤ h) (c τ : ℝ) (hτ : 0 ≤ τ) :
    ∫ r in (0 : ℝ)..τ, h * max 0 (1 - 2 * |r - c|) ≤ h := by
  let ind : ℝ → ℝ := (Set.Icc (c - 1 / 2) (c + 1 / 2)).indicator (fun _ ↦ h)
  have hind_int : Integrable ind volume :=
    (integrableOn_const (C := h) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hind_val : ∫ r : ℝ, ind r = h := by
    rw [MeasureTheory.integral_indicator_const h measurableSet_Icc, Measure.real,
      Real.volume_Icc, show c + 1 / 2 - (c - 1 / 2) = (1 : ℝ) by ring,
      ENNReal.toReal_ofReal zero_le_one, one_smul]
  rw [intervalIntegral.integral_of_le hτ]
  refine (setIntegral_mono_on
    ((Continuous.const_mul (continuous_const.max (by fun_prop)) h).integrableOn_Ioc)
    hind_int.integrableOn measurableSet_Ioc fun r _ ↦ ?_).trans
    ((setIntegral_le_integral hind_int
      (Filter.Eventually.of_forall fun r ↦ Set.indicator_nonneg (fun _ _ ↦ hh) r)).trans_eq
      hind_val)
  dsimp only [ind]; by_cases hr_mem : r ∈ Set.Icc (c - 1 / 2) (c + 1 / 2)
  · rw [Set.indicator_of_mem hr_mem]
    exact mul_le_of_le_one_right hh (max_le zero_le_one (by linarith [abs_nonneg (r - c)]))
  · rw [Set.indicator_of_notMem hr_mem]; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr_mem
    have habs : 1 / 2 < |r - c| := by
      rcases hr_mem with hlo | hhi <;> [rw [abs_of_nonpos (by linarith)];
        rw [abs_of_nonneg (by linarith)]] <;> linarith
    rw [max_eq_left (by linarith), mul_zero]

private lemma tendsto_originBallAverage_sparseBumpTrain
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {h : ℝ} (hh : 0 ≤ h) :
    Filter.Tendsto (originBallAverage (radialInitialData E (sparseBumpTrain h)))
      Filter.atTop (𝓝 0) := by
  set n : ℕ := Module.finrank ℝ E; have hn1 : 1 ≤ n := Module.finrank_pos
  have hbound_zero : Filter.Tendsto (fun τ : ℝ ↦ (n : ℝ) * h * ((√τ)⁻¹ + τ⁻¹))
      Filter.atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero, Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).add
        (tendsto_inv_atTop_zero (𝕜 := ℝ))).const_mul ((n : ℝ) * h)
  refine squeeze_zero' ?_ ?_ hbound_zero
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [originBallAverage_radialInitialData_eq (continuous_sparseBumpTrain h).continuousOn hτ]
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hτ.le fun r hr ↦
      mul_nonneg (sparseBumpTrain_nonneg hh r) (pow_nonneg hr.1 _))
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [originBallAverage_radialInitialData_eq (continuous_sparseBumpTrain h).continuousOn hτ]
    set N : ℕ := Nat.floor √τ + 1
    have hpow_le : ∫ r in (0 : ℝ)..τ, sparseBumpTrain h r * r ^ (n - 1) ≤
        τ ^ (n - 1) * ∫ r in (0 : ℝ)..τ, sparseBumpTrain h r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hτ.le
        (((continuous_sparseBumpTrain h).mul (continuous_pow (n - 1))).intervalIntegrable _ _)
        ((continuous_const.mul (continuous_sparseBumpTrain h)).intervalIntegrable _ _) fun r hr ↦ ?_
      rw [mul_comm (τ ^ (n - 1))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 (n - 1))
        (sparseBumpTrain_nonneg hh r)
    have hint_le : ∫ r in (0 : ℝ)..τ, sparseBumpTrain h r ≤ (√τ + 1) * h := by
      have hcongr : EqOn (sparseBumpTrain h) (fun r ↦ ∑ m ∈ Finset.range N,
          h * max 0 (1 - 2 * |r - sparseBumpCenter m|)) (Set.uIcc 0 τ) := by
        rw [Set.uIcc_of_le hτ.le]; intro r hr
        rw [sparseBumpTrain_eq_finset_sum (R := τ) hr.2, max_eq_left hτ.le]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral_sum_nat fun _ _ ↦
        (Continuous.const_mul (continuous_const.max (by fun_prop)) h).intervalIntegrable _ _]
      calc ∑ m ∈ Finset.range N, ∫ r in (0 : ℝ)..τ, h * max 0 (1 - 2 * |r - sparseBumpCenter m|)
          ≤ ∑ _m ∈ Finset.range N, h :=
            Finset.sum_le_sum fun _ _ ↦ intervalIntegral_tent_le hh _ τ hτ.le
        _ = (N : ℝ) * h := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (√τ + 1) * h := by
            gcongr; dsimp only [N]; push_cast; linarith [Nat.floor_le (Real.sqrt_nonneg τ)]
    have hτn : τ ^ n = τ ^ (n - 1) * τ := by
      conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
    have hsq : √τ / τ = (√τ)⁻¹ := by
      conv_lhs => rhs; rw [← Real.mul_self_sqrt hτ.le]
      rw [div_mul_cancel_left₀ (Real.sqrt_pos.mpr hτ).ne']
    calc ((n : ℝ) / τ ^ n) * ∫ r in (0 : ℝ)..τ, sparseBumpTrain h r * r ^ (n - 1)
        ≤ ((n : ℝ) / τ ^ n) * (τ ^ (n - 1) * ∫ r in (0 : ℝ)..τ, sparseBumpTrain h r) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = ((n : ℝ) / τ) * ∫ r in (0 : ℝ)..τ, sparseBumpTrain h r := by rw [hτn]; field_simp [hτ.ne']
      _ ≤ ((n : ℝ) / τ) * ((√τ + 1) * h) := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (n : ℝ) * h * ((√τ)⁻¹ + τ⁻¹) := by rw [← hsq]; ring

private lemma tendsto_heatCauchyPotential_sparseBumpTrain
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {h : ℝ} (hh : 0 ≤ h) :
    Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E (sparseBumpTrain h))
      t 0) Filter.atTop (𝓝 0) :=
  (thm_K_origin_originBallAverage
    (continuous_radialInitialData (continuous_sparseBumpTrain h).continuousOn)
    (memLp_radialInitialData_top (continuous_sparseBumpTrain h).continuousOn
      (memLp_sparseBumpTrain_top hh))).mpr (tendsto_originBallAverage_sparseBumpTrain hh)

private lemma sparseBumpCenter_tendsto_atTop :
    Filter.Tendsto sparseBumpCenter Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun m ↦ le_trans (by linarith : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 + 3)
    (sparseBumpCenter_ge_sq_add_three m))
    ((Filter.tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)

private lemma sparseBumpZero_tendsto_atTop :
    Filter.Tendsto sparseBumpZero Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun m ↦ by
    linarith [sparseBumpCenter_ge_sq_add_three m, sparseBumpCenter_add_twelve_le_zero m])
    sparseBumpCenter_tendsto_atTop

private lemma extremelySlowProfile_at_center (α β : ℝ) (m : ℕ) :
    extremelySlowProfile α β (sparseBumpCenter m) = β := by
  rw [extremelySlowProfile_apply, sparseBumpCenter_apply,
    show Real.exp (Real.exp (2 * (m : ℝ) * Real.pi + Real.pi / 2)) - 2 + 2 =
      Real.exp (Real.exp (2 * (m : ℝ) * Real.pi + Real.pi / 2)) by ring,
    Real.log_exp, Real.log_exp,
    show 2 * (m : ℝ) * Real.pi + Real.pi / 2 = Real.pi / 2 + (m : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]; ring

private lemma extremelySlowProfile_at_zero (α β : ℝ) (m : ℕ) :
    extremelySlowProfile α β (sparseBumpZero m) = α := by
  rw [extremelySlowProfile_apply, sparseBumpZero_apply,
    show Real.exp (Real.exp (2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2)) - 2 + 2 =
      Real.exp (Real.exp (2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2)) by ring,
    Real.log_exp, Real.log_exp,
    show 2 * (m : ℝ) * Real.pi + 3 * Real.pi / 2 =
      (Real.pi / 2 + Real.pi) + (m : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]; ring

private lemma oscR_add_sparseBumpTrain {f : ℝ → ℝ} {a h : ℝ} (hh : 0 ≤ h)
    (hlo : ∀ τ, a ≤ f τ) (hat : ∀ m, f (sparseBumpZero m) = a) :
    oscR (f + sparseBumpTrain h) = a := by
  rw [oscR_apply]
  refine liminf_eq_of_eventually_ge_of_tendsto (Filter.Eventually.of_forall fun τ ↦ by
    dsimp; linarith [hlo τ, sparseBumpTrain_nonneg hh τ]) sparseBumpZero_tendsto_atTop ?_
  rw [show (f + sparseBumpTrain h) ∘ sparseBumpZero = fun _ ↦ a from funext fun m ↦ by
    simp only [Function.comp_apply, Pi.add_apply, hat m, sparseBumpTrain_zero, add_zero]]
  exact tendsto_const_nhds

private lemma oscS_add_sparseBumpTrain {f : ℝ → ℝ} {b h : ℝ} (hh : 0 ≤ h)
    (hhi : ∀ τ, f τ ≤ b) (hat : ∀ m, f (sparseBumpCenter m) = b) :
    oscS (f + sparseBumpTrain h) = b + h := by
  rw [oscS_apply]
  refine limsup_eq_of_eventually_le_of_tendsto (Filter.Eventually.of_forall fun τ ↦ by
    dsimp; linarith [hhi τ, sparseBumpTrain_le hh τ]) sparseBumpCenter_tendsto_atTop ?_
  rw [show (f + sparseBumpTrain h) ∘ sparseBumpCenter = fun _ ↦ b + h from funext fun m ↦ by
    simp only [Function.comp_apply, Pi.add_apply, hat m, sparseBumpTrain_center]]
  exact tendsto_const_nhds

private lemma negation_osc_transfer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {r α β s : ℝ}
    (h : ∃ φ₀ : ℝ → ℝ,
      ContinuousOn φ₀ (Set.Ici 0) ∧ MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E φ₀) ∧ MemLp (radialInitialData E φ₀) ⊤ volume ∧
      oscR φ₀ = -s ∧ oscAlpha (radialInitialData E φ₀) = -β ∧
      oscBeta (radialInitialData E φ₀) = -α ∧ oscS φ₀ = -r) :
    ∃ φ₀ : ℝ → ℝ,
      ContinuousOn φ₀ (Set.Ici 0) ∧ MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E φ₀) ∧ MemLp (radialInitialData E φ₀) ⊤ volume ∧
      oscR φ₀ = r ∧ oscAlpha (radialInitialData E φ₀) = α ∧
      oscBeta (radialInitialData E φ₀) = β ∧ oscS φ₀ = s := by
  rcases h with ⟨φ₀, hcont, hbdd, _, _, hr, hα, hβ, hs⟩
  obtain ⟨M, _, hM⟩ := (PDE.memLp_top_Ici_iff_exists_abs_le hcont).mp hbdd
  have hφ_ev : ∃ M₀, ∀ᶠ τ in Filter.atTop, |φ₀ τ| ≤ M₀ :=
    ⟨M, (Filter.eventually_ge_atTop (0 : ℝ)).mono hM⟩
  have hu_ev : ∃ M₀, ∀ᶠ t in Filter.atTop,
      |TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0| ≤ M₀ :=
    ⟨M, Filter.Eventually.of_forall fun t ↦ abs_heatCauchyPotential_le_of_abs_le
      (fun x ↦ by rw [radialInitialData_apply]; exact hM ‖x‖ (norm_nonneg x)) t 0⟩
  have hu_neg : ∀ t : ℝ, TauCeti.heatCauchyPotential (radialInitialData E (-φ₀)) t 0 =
      -TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0 := fun t ↦ by
    rw [show radialInitialData E (-φ₀) = (-1 : ℝ) • radialInitialData E φ₀ from
      funext fun x ↦ by simp [radialInitialData_apply],
      TauCeti.heatCauchyPotential_smul, neg_one_smul]
  refine ⟨-φ₀, hcont.neg, hbdd.neg, continuous_radialInitialData hcont.neg,
    memLp_radialInitialData_top hcont.neg hbdd.neg, ?_, ?_, ?_, ?_⟩
  · rw [oscR_apply]; change Filter.liminf (fun τ ↦ -φ₀ τ) Filter.atTop = r
    rw [liminf_neg_eq_neg_limsup hφ_ev, ← oscS_apply, hs, neg_neg]
  · rw [oscAlpha_apply]; simp_rw [hu_neg]
    rw [liminf_neg_eq_neg_limsup hu_ev, ← oscBeta_apply, hβ, neg_neg]
  · rw [oscBeta_apply]; simp_rw [hu_neg]
    rw [limsup_neg_eq_neg_liminf hu_ev, ← oscAlpha_apply, hα, neg_neg]
  · rw [oscS_apply]; change Filter.limsup (fun τ ↦ -φ₀ τ) Filter.atTop = s
    rw [limsup_neg_eq_neg_liminf hφ_ev, ← oscR_apply, hr, neg_neg]

private lemma thm_main_3_case1
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {r α β s : ℝ}
    (hrα : r = α) (hαβ : α < β) (hβs : β < s) :
    ∃ φ₀ : ℝ → ℝ,
      ContinuousOn φ₀ (Set.Ici 0) ∧ MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E φ₀) ∧ MemLp (radialInitialData E φ₀) ⊤ volume ∧
      oscR φ₀ = r ∧ oscAlpha (radialInitialData E φ₀) = α ∧
      oscBeta (radialInitialData E φ₀) = β ∧ oscS φ₀ = s := by
  rw [hrα]; set φ₁ := extremelySlowProfile α β; set φ₂ := sparseBumpTrain (s - β)
  have hh : 0 ≤ s - β := by linarith
  have hφ₁ := osc_extremelySlowProfile (E := E) hαβ.le
  have hφ₂_cont : ContinuousOn φ₂ (Set.Ici 0) := (continuous_sparseBumpTrain (s - β)).continuousOn
  have hφ₂_bdd := memLp_sparseBumpTrain_top hh
  obtain ⟨hα_shift, hβ_shift⟩ := oscAlpha_beta_radial_add_of_tendsto_zero
    hφ₁.1 hφ₁.2.1 hφ₂_cont hφ₂_bdd (tendsto_heatCauchyPotential_sparseBumpTrain (E := E) hh)
  refine ⟨φ₁ + φ₂, hφ₁.1.add hφ₂_cont, hφ₁.2.1.add hφ₂_bdd,
    continuous_radialInitialData (hφ₁.1.add hφ₂_cont),
    memLp_radialInitialData_top (hφ₁.1.add hφ₂_cont) (hφ₁.2.1.add hφ₂_bdd),
    oscR_add_sparseBumpTrain hh (fun τ ↦ (extremelySlowProfile_mem_Icc hαβ.le τ).1)
      (extremelySlowProfile_at_zero α β),
    by rw [hα_shift, hφ₁.2.2.2.1], by rw [hβ_shift, hφ₁.2.2.2.2.1],
    by rw [oscS_add_sparseBumpTrain hh (fun τ ↦ (extremelySlowProfile_mem_Icc hαβ.le τ).2)
      (extremelySlowProfile_at_center α β)]; ring⟩

private lemma thm_main_3_case4
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {r α β s : ℝ}
    (hrα : r = α) (hαβ : α = β) (hβs : β < s) :
    ∃ φ₀ : ℝ → ℝ,
      ContinuousOn φ₀ (Set.Ici 0) ∧ MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E φ₀) ∧ MemLp (radialInitialData E φ₀) ⊤ volume ∧
      oscR φ₀ = r ∧ oscAlpha (radialInitialData E φ₀) = α ∧
      oscBeta (radialInitialData E φ₀) = β ∧ oscS φ₀ = s := by
  rw [hrα, ← hαβ]; set φ₂ := sparseBumpTrain (s - α); set φ₀ : ℝ → ℝ := (fun _ ↦ α) + φ₂
  have hh : 0 ≤ s - α := by linarith
  have hφ₂_cont : ContinuousOn φ₂ (Set.Ici 0) := (continuous_sparseBumpTrain (s - α)).continuousOn
  have hφ₂_bdd := memLp_sparseBumpTrain_top hh
  have hconst_bdd : MemLp (fun _ : ℝ ↦ α) ⊤ (volume.restrict (Set.Ici 0)) :=
    (PDE.memLp_top_Ici_iff_exists_abs_le continuousOn_const).mpr
      ⟨|α|, abs_nonneg α, fun _ _ ↦ le_rfl⟩
  have hu_tend : Filter.Tendsto
      (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0) Filter.atTop (𝓝 α) := by
    have hu_add : ∀ t : ℝ, TauCeti.heatCauchyPotential (radialInitialData E φ₀) t 0 =
        α + TauCeti.heatCauchyPotential (radialInitialData E φ₂) t 0 := fun t ↦ by
      rw [show φ₀ = (fun _ ↦ α) + φ₂ from rfl,
        heatCauchyPotential_radialInitialData_add continuousOn_const hconst_bdd hφ₂_cont hφ₂_bdd,
        show radialInitialData E (fun _ ↦ α) = fun _ : E ↦ α from
          funext fun _ ↦ radialInitialData_apply _ _ _, heatCauchyPotential_const]
    simp_rw [hu_add]
    simpa only [add_zero] using
      tendsto_const_nhds.add (tendsto_heatCauchyPotential_sparseBumpTrain (E := E) hh)
  refine ⟨φ₀, continuousOn_const.add hφ₂_cont, hconst_bdd.add hφ₂_bdd,
    continuous_radialInitialData (continuousOn_const.add hφ₂_cont),
    memLp_radialInitialData_top (continuousOn_const.add hφ₂_cont) (hconst_bdd.add hφ₂_bdd),
    oscR_add_sparseBumpTrain hh (fun _ ↦ le_rfl) (fun _ ↦ rfl),
    by rw [oscAlpha_apply, hu_tend.liminf_eq], by rw [oscBeta_apply, hu_tend.limsup_eq],
    by rw [oscS_add_sparseBumpTrain hh (fun _ ↦ le_rfl) (fun _ ↦ rfl)]; ring⟩

/-- Realization of the six degenerate boundary configurations of `r ≤ α ≤ β ≤ s`:
`(1) r = α < β < s`, `(2) r < α = β < s`, `(3) r < α < β = s`,
`(4) r = α = β < s`, `(5) r = α < β = s`, and `(6) r < α = β = s`. -/
theorem thm_main_3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {r α β s : ℝ}
    (hcases :
      (r = α ∧ α < β ∧ β < s) ∨ (r < α ∧ α = β ∧ β < s) ∨ (r < α ∧ α < β ∧ β = s) ∨
      (r = α ∧ α = β ∧ β < s) ∨ (r = α ∧ α < β ∧ β = s) ∨ (r < α ∧ α = β ∧ β = s)) :
    ∃ φ₀ : ℝ → ℝ,
      ContinuousOn φ₀ (Set.Ici 0) ∧ MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E φ₀) ∧ MemLp (radialInitialData E φ₀) ⊤ volume ∧
      oscR φ₀ = r ∧ oscAlpha (radialInitialData E φ₀) = α ∧
      oscBeta (radialInitialData E φ₀) = β ∧ oscS φ₀ = s := by
  rcases hcases with ⟨hrα, hαβ, hβs⟩ | ⟨hrα, hαβ, hβs⟩ | ⟨hrα, hαβ, hβs⟩ |
      ⟨hrα, hαβ, hβs⟩ | ⟨hrα, hαβ, hβs⟩ | ⟨hrα, hαβ, hβs⟩
  · exact thm_main_3_case1 hrα hαβ hβs
  · rw [← hαβ]; have ha : 0 < α - r := sub_pos.mpr hrα
    have hb : 0 < s - α := sub_pos.mpr (by linarith)
    set ψ := periodicZeroMeanTent (α - r) (s - α); set φ₀ : ℝ → ℝ := fun τ ↦ α + ψ τ
    have hψ_cont := continuous_periodicZeroMeanTent ha hb
    have hψ_per : Function.Periodic ψ (2 * Real.pi) := periodic_periodicZeroMeanTent (α - r) (s - α)
    have hφ₀_cont : Continuous φ₀ := continuous_const.add hψ_cont
    have hφ₀_per : ∀ τ ≥ 0, φ₀ (τ + 2 * Real.pi) = φ₀ τ := fun τ _ ↦ by dsimp [φ₀]; rw [hψ_per τ]
    have hφ₀_bdd := memLp_top_Ici_of_continuousOn_two_pi_periodic hφ₀_cont.continuousOn hφ₀_per
    have hmean : (2 * Real.pi)⁻¹ * ∫ τ in (0 : ℝ)..(2 * Real.pi), φ₀ τ = α := by
      rw [show (∫ τ in (0 : ℝ)..(2 * Real.pi), φ₀ τ) =
          (∫ _ in (0 : ℝ)..(2 * Real.pi), α) + ∫ τ in (0 : ℝ)..(2 * Real.pi), ψ τ from
        intervalIntegral.integral_add intervalIntegrable_const (hψ_cont.intervalIntegrable _ _),
        intervalIntegral_periodicZeroMeanTent_eq_zero ha hb, add_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.two_pi_pos.ne']
    have hu_tend : Filter.Tendsto (fun t ↦ TauCeti.heatCauchyPotential
        (radialInitialData E φ₀) t 0) Filter.atTop (𝓝 α) := by
      simpa only [hmean] using (lem_ave (E := E) hφ₀_cont.continuousOn hφ₀_per).2.2
    have hψ_bdd : ∃ M, ∀ᶠ τ in Filter.atTop, |ψ τ| ≤ M :=
      ⟨max (α - r) (s - α), Filter.Eventually.of_forall fun τ ↦ abs_le.mpr
        ⟨by linarith [neg_le_periodicZeroMeanTent ha hb τ, le_max_left (α - r) (s - α)],
          (periodicZeroMeanTent_le ha hb τ).trans (le_max_right _ _)⟩⟩
    exact ⟨φ₀, hφ₀_cont.continuousOn, hφ₀_bdd, continuous_radialInitialData hφ₀_cont.continuousOn,
      memLp_radialInitialData_top hφ₀_cont.continuousOn hφ₀_bdd,
      by rw [oscR_apply, show φ₀ = fun τ ↦ 1 * ψ τ + α from funext fun _ ↦ by ring,
          liminf_const_mul_add zero_le_one hψ_bdd, one_mul,
          liminf_periodicZeroMeanTent ha hb]; ring,
      by rw [oscAlpha_apply, hu_tend.liminf_eq], by rw [oscBeta_apply, hu_tend.limsup_eq],
      by rw [oscS_apply, show φ₀ = fun τ ↦ 1 * ψ τ + α from funext fun _ ↦ by ring,
          limsup_const_mul_add zero_le_one hψ_bdd, one_mul,
          limsup_periodicZeroMeanTent ha hb]; ring⟩
  · exact negation_osc_transfer (thm_main_3_case1 (E := E) (r := -s) (α := -β) (β := -α) (s := -r)
      (by linarith) (by linarith) (by linarith))
  · exact thm_main_3_case4 hrα hαβ hβs
  · rw [hrα, ← hβs]; have h5 := osc_extremelySlowProfile (E := E) hαβ.le
    exact ⟨extremelySlowProfile α β, h5.1, h5.2.1, continuous_radialInitialData h5.1,
      memLp_radialInitialData_top h5.1 h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2⟩
  · exact negation_osc_transfer (thm_main_3_case4 (E := E) (r := -s) (α := -β) (β := -α) (s := -r)
      (by linarith) (by linarith) (by linarith))

/-- Complete characterization of realizable four-tuple asymptotic oscillation values
`(oscR φ₀, oscAlpha (radialInitialData E φ₀), oscBeta (radialInitialData E φ₀), oscS φ₀) =
(r, α, β, s)` over `φ₀ ∈ C^0([0, ∞)) ∩ L^∞([0, ∞))`: realizable if and only if
`r ≤ α ∧ α ≤ β ∧ β ≤ s`. -/
theorem prescribe_initial_and_heat_oscillation_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (r α β s : ℝ) :
    (∃ φ₀ : ℝ → ℝ,
      ContinuousOn φ₀ (Set.Ici 0) ∧ MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      oscR φ₀ = r ∧ oscAlpha (radialInitialData E φ₀) = α ∧
      oscBeta (radialInitialData E φ₀) = β ∧ oscS φ₀ = s) ↔ r ≤ α ∧ α ≤ β ∧ β ≤ s := by
  constructor
  · rintro ⟨φ₀, hcont, hbdd, hr, hα, hβ, hs⟩
    have h6 := oscillation_six_chain (E := E) hcont hbdd; rw [hr, hα, hβ, hs] at h6
    exact ⟨h6.1.trans h6.2.1, h6.2.2.1, h6.2.2.2.1.trans h6.2.2.2.2⟩
  · rintro ⟨hrα, hαβ, hβs⟩
    have hmain3 : ∀ h, ∃ φ₀ : ℝ → ℝ, ContinuousOn φ₀ (Set.Ici 0) ∧
        MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧ oscR φ₀ = r ∧
        oscAlpha (radialInitialData E φ₀) = α ∧ oscBeta (radialInitialData E φ₀) = β ∧
        oscS φ₀ = s := fun h ↦
      let ⟨φ₀, h1, h2, _, _, h5, h6, h7, h8⟩ := thm_main_3 (E := E) h; ⟨φ₀, h1, h2, h5, h6, h7, h8⟩
    rcases hrα.eq_or_lt with h1 | h1 <;> rcases hαβ.eq_or_lt with h2 | h2 <;>
      rcases hβs.eq_or_lt with h3 | h3
    · subst h1 h2 h3
      have hrc : radialInitialData E (fun _ ↦ r) = fun _ ↦ r :=
        funext fun _ ↦ radialInitialData_apply _ _ _
      exact ⟨fun _ ↦ r, continuousOn_const, (PDE.memLp_top_Ici_iff_exists_abs_le
        continuousOn_const).mpr ⟨|r|, abs_nonneg r, fun _ _ ↦ le_rfl⟩, oscR_const r,
        by rw [hrc, (oscillation_const (E := E) r).2.2.1],
        by rw [hrc, (oscillation_const (E := E) r).2.2.2], oscS_const r⟩
    · exact hmain3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))
    · exact hmain3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))))
    · exact hmain3 (Or.inl ⟨h1, h2, h3⟩)
    · exact hmain3 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩)))))
    · exact hmain3 (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    · exact hmain3 (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
    · obtain ⟨φ₀, h₁, h₂, _, _, h₅, h₆, h₇, h₈⟩ := thm_main_2 (E := E) h1 h2 h3
      exact ⟨φ₀, h₁, h₂, by simpa only [oscR_apply] using h₅,
        by simpa only [oscAlpha_apply] using h₆, by simpa only [oscBeta_apply] using h₇,
        by simpa only [oscS_apply] using h₈⟩

/-- Concrete closed-context witness for `thm_main_2` at `(-5, -1, 2, 4)` (asymmetric:
`-5 + 4 ≠ -1 + 2`) on `EuclideanSpace ℝ (Fin 3)`. -/
theorem thm_main_2_euclideanSpace_fin_three :
    let E3 := EuclideanSpace ℝ (Fin 3)
    ∃ φ₀ : ℝ → ℝ,
      ContinuousOn φ₀ (Set.Ici 0) ∧ MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E3 φ₀) ∧ MemLp (radialInitialData E3 φ₀) ⊤ volume ∧
      Filter.liminf φ₀ Filter.atTop = -5 ∧
      Filter.liminf (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E3 φ₀) t 0)
        Filter.atTop = -1 ∧
      Filter.limsup (fun t ↦ TauCeti.heatCauchyPotential (radialInitialData E3 φ₀) t 0)
        Filter.atTop = 2 ∧
      Filter.limsup φ₀ Filter.atTop = 4 :=
  thm_main_2 (E := EuclideanSpace ℝ (Fin 3)) (by norm_num) (by norm_num) (by norm_num)

/-- Concrete closed-context witness for `thm_main_3` at `(-1, -1, 2, 4)` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem thm_main_3_euclideanSpace_fin_three :
    let E3 := EuclideanSpace ℝ (Fin 3)
    ∃ φ₀ : ℝ → ℝ,
      ContinuousOn φ₀ (Set.Ici 0) ∧ MemLp φ₀ ⊤ (volume.restrict (Set.Ici 0)) ∧
      Continuous (radialInitialData E3 φ₀) ∧ MemLp (radialInitialData E3 φ₀) ⊤ volume ∧
      oscR φ₀ = -1 ∧ oscAlpha (radialInitialData E3 φ₀) = -1 ∧
      oscBeta (radialInitialData E3 φ₀) = 2 ∧ oscS φ₀ = 4 :=
  thm_main_3 (E := EuclideanSpace ℝ (Fin 3)) (Or.inl ⟨rfl, by norm_num, by norm_num⟩)

end TheoremMain3
end Papers.arxiv_2103_06448
end
end
