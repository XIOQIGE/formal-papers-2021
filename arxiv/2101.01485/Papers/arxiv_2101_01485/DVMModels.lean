module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Yu. Morozov, Oleg Kuzenkov, Simran
   K. Sandhu, "Global Optimisation in Hilbert Spaces using the Survival of the Fittest
   Algorithm", arXiv:2101.01485, https://arxiv.org/abs/2101.01485. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Probability.Kernel.WithDensity

/-!
# Diel Vertical Migration Models, Subpopulation Selection, and Simplified Cauchy SoFA

This module formalizes under standard Lean axioms the biological motivation, diel vertical
migration (DVM) trajectory parameterizations, stage-structured von-Foerster fitness equation, and
finite-box Cauchy-density Survival of the Fittest Algorithm (SoFA) from Morozov, Kuzenkov, and
Sandhu, *Global Optimisation in Hilbert Spaces using the Survival of the Fittest Algorithm*
(`arXiv:2101.01485`).

## Main declarations

* `Papers.arxiv_2101_01485.popStep`, `Papers.arxiv_2101_01485.popOrbit`: discrete-time
  competing subpopulation density recurrence with proportional harvesting to unit carrying
  capacity, along with conservation (`popOrbit_sum_eq_one`), explicit geometric-power representation
  (`popOrbit_eq_explicit`, `popOrbit_uniform_eq_explicit`), and competitive exclusion convergence
  (`tendsto_popOrbit_unique_max`).
* `Papers.arxiv_2101_01485.fourierTrajectory`, `Papers.arxiv_2101_01485.DevelopmentalStage`,
  `Papers.arxiv_2101_01485.threeStageFourierTrajectory`: truncated Fourier expansion of daily
  vertical migration trajectories with continuity, `1`-periodicity, and unit-interval mean equal to
  the constant Fourier mode.
* `Papers.arxiv_2101_01485.piecewiseLinearTrajectory`: five-phase piecewise linear DVM trajectory
  approximation with branch evaluation, continuity, and midday (`t = 1 / 2`) symmetry theorems.
* `Papers.arxiv_2101_01485.characteristicRhs`,
  `Papers.arxiv_2101_01485.SatisfiesCharacteristicEq`,
  `Papers.arxiv_2101_01485.dominantCharacteristicRoot`,
  `Papers.arxiv_2101_01485.re_le_dominantCharacteristicRoot`,
  `Papers.arxiv_2101_01485.evolutionaryFitness`: characteristic eigenvalue equation and
  evolutionary fitness for the three-stage (young, juvenile, adult) von-Foerster model, together
  with equivalence to the Euler–Lotka renewal integral, existence-uniqueness of the dominant
  real eigenvalue above `-aA`, and the upper bound on real parts of all complex roots.
* `Papers.arxiv_2101_01485.selectionRawWeight`, `Papers.arxiv_2101_01485.selectionProb`,
  `Papers.arxiv_2101_01485.measurable_selectionProb`: generic fitness-power reference-point
  selection probabilities on `Finset.Iic k → α`.
* `Papers.arxiv_2101_01485.cauchyWeight`, `Papers.arxiv_2101_01485.cauchyNormConst`,
  `Papers.arxiv_2101_01485.cauchyCoordMeasure`, `Papers.arxiv_2101_01485.cauchyBoxMeasure`,
  `Papers.arxiv_2101_01485.uniformCoordMeasure`, `Papers.arxiv_2101_01485.uniformBoxMeasure`,
  `Papers.arxiv_2101_01485.simplifiedSoFAStepKernel`,
  `Papers.arxiv_2101_01485.simplifiedSoFALaw`, `Papers.arxiv_2101_01485.fastSchedule`,
  `Papers.arxiv_2101_01485.simplifiedSoFAUniformLaw_fastSchedule_feasible`: Cauchy and uniform
  mutation/initialization measures, fitness-weighted Markov transition kernels, Ionescu–Tulcea
  trajectory law, almost-sure box feasibility, and the fast power-exponential schedule.

## Source correspondence

* Section 2.1, first remark & Appendix A (`arXiv:2101.01485`, lines 127–132, 502–513):
  `cauchyWeight`, `cauchyNormConst`, `cauchyCoordMeasure`, `cauchyBoxMeasure`,
  `simplifiedSoFAStepKernel`, `simplifiedSoFALaw`, `ae_mem_box_simplifiedSoFAUniformLaw`.
* Section 2.1, second remark (`arXiv:2101.01485`, lines 137–146):
  `popStep`, `popOrbit`, `popOrbit_sum_eq_one`, `popOrbit_eq_explicit`,
  `popOrbit_uniform_eq_explicit`, `tendsto_popOrbit_unique_max`, `selectionProb`.
* Section 2.2, equations (`eq:fitness1`), (`eq:fitness`), (`eq:fouier`), and (`eq:linear`)
  (`arXiv:2101.01485`, lines 187–286): `evolutionaryFitness`, `characteristicRhs`,
  `SatisfiesCharacteristicEq`, `dominantCharacteristicRoot`, `re_le_dominantCharacteristicRoot`,
  `fourierTrajectory`, `piecewiseLinearTrajectory`.
* Section 3.2 (`arXiv:2101.01485`, line 376): `fastSchedule`, `fastSchedule_pos`,
  `simplifiedSoFAUniformLaw_fastSchedule_feasible`.

## Formalization Notes

None. (In the discrete subpopulation illustration of Section 2.1, the unweighted ratio
`J_i^k / ∑_j J_j^k` corresponds to equal initial subpopulation densities `y_i(0) = m⁻¹`, while
general nonnegative initial densities summing to `1` satisfy `popOrbit_eq_explicit` and the same
competitive-exclusion limit `tendsto_popOrbit_unique_max`. In equation (`eq:fitness`), stage index
`2` in `a_2` denotes the adult stage mortality `a_A`, while `τ_1` and `τ_Y` are kept as separate
parameters in `characteristicRhs`.)
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2101_01485

/-! ### Discrete subpopulation selection model -/

/-- One-generation discrete subpopulation update with per-capita growth rates `a` and proportional
harvesting to unit total carrying capacity. -/
noncomputable def popStep {m : ℕ} (a : Fin m → ℝ) (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  y i * (1 + a i) / ∑ j : Fin m, y j * (1 + a j)

/-- Unfolding lemma for `popStep`. -/
theorem popStep_def {m : ℕ} (a y : Fin m → ℝ) (i : Fin m) :
    popStep a y i = y i * (1 + a i) / ∑ j : Fin m, y j * (1 + a j) :=
  rfl

/-- Trajectory of competing subpopulation densities across generations `k : ℕ`, starting from `y₀`
and iterating `popStep a`. -/
noncomputable def popOrbit {m : ℕ} (a y₀ : Fin m → ℝ) : ℕ → (Fin m → ℝ) :=
  Nat.rec y₀ (fun _ y ↦ popStep a y)

@[simp, grind =]
theorem popOrbit_zero {m : ℕ} (a y₀ : Fin m → ℝ) : popOrbit a y₀ 0 = y₀ :=
  rfl

@[simp, grind =]
theorem popOrbit_succ {m : ℕ} (a y₀ : Fin m → ℝ) (k : ℕ) :
    popOrbit a y₀ (k + 1) = popStep a (popOrbit a y₀ k) :=
  rfl

private lemma sum_mul_pow_pos_of_exists_pos {m : ℕ} {a y : Fin m → ℝ}
    (hy_nonneg : ∀ j, 0 ≤ y j) (hy_pos : ∃ j, 0 < y j) (ha_pos : ∀ j, 0 < 1 + a j) (k : ℕ) :
    0 < ∑ j : Fin m, y j * (1 + a j) ^ k := by
  rcases hy_pos with ⟨j₀, hj₀⟩
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hy_nonneg j) (pow_nonneg (ha_pos j).le k)) ?_
  exact ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (pow_pos (ha_pos j₀) k)⟩

private lemma exists_pos_of_sum_eq_one {m : ℕ} {y : Fin m → ℝ}
    (hy_sum : ∑ j : Fin m, y j = 1) (hy_nonneg : ∀ j, 0 ≤ y j) :
    ∃ j : Fin m, 0 < y j := by
  by_contra! hle
  have hzero : ∀ j : Fin m, y j = 0 := fun j ↦ le_antisymm (hle j) (hy_nonneg j)
  have hsum0 : ∑ j : Fin m, y j = 0 := Finset.sum_eq_zero (fun j _ ↦ hzero j)
  linarith

/-- Conservation of unit total population density and nonnegativity of subpopulation densities
across all generations `k : ℕ`. -/
theorem popOrbit_sum_eq_one {m : ℕ} {a y₀ : Fin m → ℝ}
    (hy_sum : ∑ j : Fin m, y₀ j = 1) (hy_nonneg : ∀ j, 0 ≤ y₀ j)
    (ha_pos : ∀ j, 0 < 1 + a j) (k : ℕ) :
    (∑ j : Fin m, popOrbit a y₀ k j = 1) ∧ (∀ j : Fin m, 0 ≤ popOrbit a y₀ k j) := by
  induction k with
  | zero => exact ⟨hy_sum, hy_nonneg⟩
  | succ k ih =>
    rcases ih with ⟨hsum_k, hnn_k⟩
    have hden_pos : 0 < ∑ j : Fin m, popOrbit a y₀ k j * (1 + a j) := by
      simpa only [pow_one] using
        sum_mul_pow_pos_of_exists_pos hnn_k (exists_pos_of_sum_eq_one hsum_k hnn_k) ha_pos 1
    refine ⟨?_, fun i ↦ ?_⟩
    · simp only [popOrbit_succ, popStep_def, ← Finset.sum_div]
      exact div_self hden_pos.ne'
    · simp only [popOrbit_succ, popStep_def]
      exact div_nonneg (mul_nonneg (hnn_k i) (ha_pos i).le) hden_pos.le

private lemma popOrbit_eq_explicit_of_one_le {m : ℕ} {a y₀ : Fin m → ℝ}
    (hy_nonneg : ∀ j, 0 ≤ y₀ j) (hy_pos : ∃ j, 0 < y₀ j) (ha_pos : ∀ j, 0 < 1 + a j)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin m) :
    popOrbit a y₀ k i =
      y₀ i * (1 + a i) ^ k / ∑ j : Fin m, y₀ j * (1 + a j) ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d generalizing i with
  | zero =>
    simp [popOrbit_succ, popOrbit_zero, popStep_def]
  | succ d ih =>
    have hden_pos : 0 < ∑ j : Fin m, y₀ j * (1 + a j) ^ (1 + d) :=
      sum_mul_pow_pos_of_exists_pos hy_nonneg hy_pos ha_pos (1 + d)
    have hstep : popOrbit a y₀ (1 + (d + 1)) i = popStep a (popOrbit a y₀ (1 + d)) i := by
      rw [show 1 + (d + 1) = (1 + d) + 1 by omega, popOrbit_succ]
    rw [hstep, popStep_def]
    simp_rw [ih]
    have hnum :
        y₀ i * (1 + a i) ^ (1 + d) / (∑ j : Fin m, y₀ j * (1 + a j) ^ (1 + d)) * (1 + a i) =
          (y₀ i * (1 + a i) ^ (1 + (d + 1))) / (∑ j : Fin m, y₀ j * (1 + a j) ^ (1 + d)) := by
      rw [div_mul_eq_mul_div, mul_assoc, ← pow_succ, show (1 + d) + 1 = 1 + (d + 1) by omega]
    have hden :
        (∑ j : Fin m,
            y₀ j * (1 + a j) ^ (1 + d) / (∑ l : Fin m, y₀ l * (1 + a l) ^ (1 + d)) * (1 + a j)) =
          (∑ j : Fin m, y₀ j * (1 + a j) ^ (1 + (d + 1))) /
            (∑ l : Fin m, y₀ l * (1 + a l) ^ (1 + d)) := by
      calc
        (∑ j : Fin m,
            y₀ j * (1 + a j) ^ (1 + d) / (∑ l : Fin m, y₀ l * (1 + a l) ^ (1 + d)) * (1 + a j))
          = ∑ j : Fin m,
              (y₀ j * (1 + a j) ^ (1 + (d + 1))) /
                (∑ l : Fin m, y₀ l * (1 + a l) ^ (1 + d)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [div_mul_eq_mul_div, mul_assoc, ← pow_succ,
              show (1 + d) + 1 = 1 + (d + 1) by omega]
        _ = (∑ j : Fin m, y₀ j * (1 + a j) ^ (1 + (d + 1))) /
              (∑ l : Fin m, y₀ l * (1 + a l) ^ (1 + d)) := by
            rw [← Finset.sum_div]
    rw [hnum, hden, div_div_div_cancel_right₀ hden_pos.ne']

/-- Explicit closed-form formula for the subpopulation density `popOrbit a y₀ k i` at generation
`k` in terms of `k`-th powers of the fitness factors `1 + a j`. -/
theorem popOrbit_eq_explicit {m : ℕ} {a y₀ : Fin m → ℝ}
    (hy_sum : ∑ j : Fin m, y₀ j = 1) (hy_nonneg : ∀ j, 0 ≤ y₀ j)
    (ha_pos : ∀ j, 0 < 1 + a j) (k : ℕ) (i : Fin m) :
    popOrbit a y₀ k i =
      y₀ i * (1 + a i) ^ k / ∑ j : Fin m, y₀ j * (1 + a j) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [hy_sum]
  · exact popOrbit_eq_explicit_of_one_le hy_nonneg
      (exists_pos_of_sum_eq_one hy_sum hy_nonneg) ha_pos hk i

/-- For uniform initial subpopulation densities `y₀ = fun _ ↦ (m : ℝ)⁻¹` on `m > 0` strains,
the generation-`k` density equals `(1 + a i) ^ k / ∑ j, (1 + a j) ^ k`. -/
theorem popOrbit_uniform_eq_explicit {m : ℕ} (hm : 0 < m) {a : Fin m → ℝ}
    (ha_pos : ∀ j, 0 < 1 + a j) (k : ℕ) (i : Fin m) :
    popOrbit a (fun _ ↦ (m : ℝ)⁻¹) k i =
      (1 + a i) ^ k / ∑ j : Fin m, (1 + a j) ^ k := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hy_sum : ∑ _j : Fin m, (m : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, hm_ne]
  have hy_nn : ∀ _j : Fin m, (0 : ℝ) ≤ (m : ℝ)⁻¹ := fun _ ↦ by positivity
  rw [popOrbit_eq_explicit hy_sum hy_nn ha_pos k i, ← Finset.mul_sum,
    mul_div_mul_left _ _ (inv_ne_zero hm_ne)]

/-- Competitive exclusion in the discrete selection model: if `iStar` uniquely maximizes the
fitness `1 + a j > 0` and has positive initial density `0 < y₀ iStar`, then its relative density
converges to `1` while every other strain's density converges to `0` as `k → ∞`. -/
theorem tendsto_popOrbit_unique_max {m : ℕ} {a y₀ : Fin m → ℝ} {iStar : Fin m}
    (hy_nonneg : ∀ j, 0 ≤ y₀ j) (hy_iStar : 0 < y₀ iStar)
    (ha_pos : ∀ j, 0 < 1 + a j) (hmax : ∀ j, j ≠ iStar → 1 + a j < 1 + a iStar) :
    Tendsto (fun k ↦ popOrbit a y₀ k iStar) atTop (𝓝 1) ∧
      ∀ j, j ≠ iStar → Tendsto (fun k ↦ popOrbit a y₀ k j) atTop (𝓝 0) := by
  have hJ_pos : 0 < 1 + a iStar := ha_pos iStar
  have hterm_lim : ∀ j : Fin m,
      Tendsto (fun k : ℕ ↦ y₀ j * ((1 + a j) / (1 + a iStar)) ^ k) atTop
        (𝓝 (if j = iStar then y₀ iStar else 0)) := by
    intro j
    by_cases hj : j = iStar
    · subst hj
      simp [div_self hJ_pos.ne']
    · simp only [hj, ↓reduceIte]
      have hr_nn : 0 ≤ (1 + a j) / (1 + a iStar) := div_nonneg (ha_pos j).le hJ_pos.le
      have hr_lt : (1 + a j) / (1 + a iStar) < 1 := (div_lt_one hJ_pos).mpr (hmax j hj)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul (y₀ j)
  have hden_lim :
      Tendsto (fun k : ℕ ↦ ∑ j : Fin m, y₀ j * ((1 + a j) / (1 + a iStar)) ^ k) atTop
        (𝓝 (y₀ iStar)) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ ↦ hterm_lim j)
  have heq_ratio : ∀ i : Fin m, ∀ᶠ k : ℕ in atTop,
      (y₀ i * ((1 + a i) / (1 + a iStar)) ^ k) /
          (∑ j : Fin m, y₀ j * ((1 + a j) / (1 + a iStar)) ^ k) =
        popOrbit a y₀ k i := by
    intro i
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [popOrbit_eq_explicit_of_one_le hy_nonneg ⟨iStar, hy_iStar⟩ ha_pos hk i]
    have hpow_ne : (1 + a iStar) ^ k ≠ 0 := (pow_pos hJ_pos k).ne'
    have hnum_eq :
        y₀ i * ((1 + a i) / (1 + a iStar)) ^ k =
          y₀ i * (1 + a i) ^ k / (1 + a iStar) ^ k := by
      rw [div_pow, mul_div_assoc]
    have hden_eq :
        (∑ j : Fin m, y₀ j * ((1 + a j) / (1 + a iStar)) ^ k) =
          (∑ j : Fin m, y₀ j * (1 + a j) ^ k) / (1 + a iStar) ^ k := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, mul_div_assoc]
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hpow_ne]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have hdiv := (hterm_lim iStar).div hden_lim hy_iStar.ne'
    simp only [↓reduceIte, div_self hy_iStar.ne'] at hdiv
    exact (hdiv.congr (Pi.div_apply _ _)).congr' (heq_ratio iStar)
  · have hdiv := (hterm_lim j).div hden_lim hy_iStar.ne'
    simp only [hj, ↓reduceIte, zero_div] at hdiv
    exact (hdiv.congr (Pi.div_apply _ _)).congr' (heq_ratio j)

/-! ### Diel vertical migration trajectories and von-Foerster fitness -/

/-- Truncated Fourier trajectory of order `2 * N + 1` representing the daily vertical position of a
zooplankton developmental stage at scaled time `t ∈ ℝ`. -/
noncomputable def fourierTrajectory (N : ℕ) (v : Fin (2 * N + 1) → ℝ) (t : ℝ) : ℝ :=
  v 0 + ∑ m : Fin N,
    (v ⟨2 * m.1 + 1, by omega⟩ * Real.sin (2 * Real.pi * t * (m.1 + 1 : ℝ)) +
      v ⟨2 * m.1 + 2, by omega⟩ * Real.cos (2 * Real.pi * t * (m.1 + 1 : ℝ)))

/-- Unfolding lemma for `fourierTrajectory`. -/
theorem fourierTrajectory_def (N : ℕ) (v : Fin (2 * N + 1) → ℝ) (t : ℝ) :
    fourierTrajectory N v t =
      v 0 + ∑ m : Fin N,
        (v ⟨2 * m.1 + 1, by omega⟩ * Real.sin (2 * Real.pi * t * (m.1 + 1 : ℝ)) +
          v ⟨2 * m.1 + 2, by omega⟩ * Real.cos (2 * Real.pi * t * (m.1 + 1 : ℝ))) :=
  rfl

@[simp, grind =]
theorem fourierTrajectory_zero_order (v : Fin 1 → ℝ) (t : ℝ) :
    fourierTrajectory 0 v t = v 0 := by
  simp [fourierTrajectory]

/-- Every truncated Fourier DVM trajectory is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_fourierTrajectory (N : ℕ) (v : Fin (2 * N + 1) → ℝ) :
    Continuous (fourierTrajectory N v) := by
  unfold fourierTrajectory
  fun_prop

/-- Every truncated Fourier DVM trajectory is `1`-periodic in scaled daily time `t`. -/
theorem fourierTrajectory_periodic (N : ℕ) (v : Fin (2 * N + 1) → ℝ) (t : ℝ) :
    fourierTrajectory N v (t + 1) = fourierTrajectory N v t := by
  simp only [fourierTrajectory]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have harg :
      2 * Real.pi * (t + 1) * (m.1 + 1 : ℝ) =
        2 * Real.pi * t * (m.1 + 1 : ℝ) + ((m.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

/-- `Function.Periodic` formulation of `fourierTrajectory_periodic`. -/
theorem periodic_fourierTrajectory (N : ℕ) (v : Fin (2 * N + 1) → ℝ) :
    Function.Periodic (fourierTrajectory N v) 1 :=
  fourierTrajectory_periodic N v

/-- The average daily depth of `fourierTrajectory N v` over `[0, 1]` equals the constant mode
`v 0`. -/
theorem integral_fourierTrajectory_unit_interval (N : ℕ) (v : Fin (2 * N + 1) → ℝ) :
    (∫ t in (0 : ℝ)..1, fourierTrajectory N v t) = v 0 := by
  unfold fourierTrajectory
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  have hconst : (∫ _t in (0 : ℝ)..1, v 0) = v 0 := by simp
  rw [hconst, intervalIntegral.integral_finsetSum
      (fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
  suffices hsum :
      (∑ m : Fin N,
        ∫ t in (0 : ℝ)..1,
          (v ⟨2 * m.1 + 1, by omega⟩ * Real.sin (2 * Real.pi * t * (m.1 + 1 : ℝ)) +
            v ⟨2 * m.1 + 2, by omega⟩ * Real.cos (2 * Real.pi * t * (m.1 + 1 : ℝ)))) = 0 by
    linarith
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  let ω : ℝ := 2 * Real.pi * (m.1 + 1 : ℝ)
  have harg : ∀ t : ℝ, 2 * Real.pi * t * (m.1 + 1 : ℝ) = ω * t := fun t ↦ by
    dsimp [ω]
    ring
  simp_rw [harg]
  have hω_ne : ω ≠ 0 := by positivity
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.sin hω_ne,
    intervalIntegral.integral_comp_mul_left Real.cos hω_ne]
  have hω1 : ω * 1 = 0 + ((m.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp [ω]
    push_cast
    ring
  have hsin : (∫ x in ω * 0..ω * 1, Real.sin x) = 0 := by
    rw [mul_zero, integral_sin, hω1, Real.cos_zero, Real.cos_add_nat_mul_two_pi, Real.cos_zero,
      sub_self]
  have hcos : (∫ x in ω * 0..ω * 1, Real.cos x) = 0 := by
    rw [mul_zero, integral_cos, hω1, Real.sin_zero, Real.sin_add_nat_mul_two_pi, Real.sin_zero,
      sub_self]
  rw [smul_eq_mul, smul_eq_mul, hsin, hcos]
  ring

/-- The three developmental stages of herbivorous zooplankton in the von-Foerster DVM model:
young (`Y`), juvenile (`J`), and adult (`A`). -/
inductive DevelopmentalStage : Type
  /-- Young developmental stage (`Y`). -/
  | young
  /-- Juvenile developmental stage (`J`). -/
  | juvenile
  /-- Adult developmental stage (`A`). -/
  | adult
  deriving DecidableEq, Repr

/-- Combined `3 * (2 * N + 1)`-dimensional Fourier DVM strategy assigning a `2 * N + 1`-term
Fourier trajectory to each developmental stage (`Y`, `J`, `A`). -/
noncomputable def threeStageFourierTrajectory (N : ℕ) (v : Fin (3 * (2 * N + 1)) → ℝ)
    (s : DevelopmentalStage) (t : ℝ) : ℝ :=
  match s with
  | .young => fourierTrajectory N (fun i ↦ v ⟨i.1, by omega⟩) t
  | .juvenile => fourierTrajectory N (fun i ↦ v ⟨(2 * N + 1) + i.1, by omega⟩) t
  | .adult => fourierTrajectory N (fun i ↦ v ⟨2 * (2 * N + 1) + i.1, by omega⟩) t

/-- Continuity of each developmental stage's trajectory in `threeStageFourierTrajectory`. -/
theorem continuous_threeStageFourierTrajectory (N : ℕ) (v : Fin (3 * (2 * N + 1)) → ℝ)
    (s : DevelopmentalStage) :
    Continuous (threeStageFourierTrajectory N v s) := by
  unfold threeStageFourierTrajectory
  cases s <;> exact continuous_fourierTrajectory N _

/-- `1`-periodicity of each developmental stage's trajectory in `threeStageFourierTrajectory`. -/
theorem threeStageFourierTrajectory_periodic (N : ℕ) (v : Fin (3 * (2 * N + 1)) → ℝ)
    (s : DevelopmentalStage) (t : ℝ) :
    threeStageFourierTrajectory N v s (t + 1) = threeStageFourierTrajectory N v s t := by
  unfold threeStageFourierTrajectory
  cases s <;> exact fourierTrajectory_periodic N _ t

/-- Five-phase piecewise linear DVM trajectory with shallow depth `H₀`, deep depth `H₁`, vertical
migration speeds `c₀` and `c₁`, and phase-switching times `t₀`, `t₁`, `t₂`, `t₃`. -/
noncomputable def piecewiseLinearTrajectory (H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t : ℝ) : ℝ :=
  if t < t₀ then H₀
  else if t < t₁ then c₀ * (t - t₀) + H₀
  else if t < t₂ then H₁
  else if t < t₃ then c₁ * (t - t₂) + H₁
  else H₀

/-- Unfolding lemma for `piecewiseLinearTrajectory`. -/
theorem piecewiseLinearTrajectory_def (H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t : ℝ) :
    piecewiseLinearTrajectory H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t =
      if t < t₀ then H₀
      else if t < t₁ then c₀ * (t - t₀) + H₀
      else if t < t₂ then H₁
      else if t < t₃ then c₁ * (t - t₂) + H₁
      else H₀ :=
  rfl

/-- First shallow phase (`t < t₀`, covering `0 ≤ t < t₀`) of `piecewiseLinearTrajectory`. -/
theorem piecewiseLinearTrajectory_of_lt_t₀ {H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t : ℝ} (ht : t < t₀) :
    piecewiseLinearTrajectory H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t = H₀ := by
  simp [piecewiseLinearTrajectory, ht]

/-- First vertical migration phase (`t₀ ≤ t < t₁`) of `piecewiseLinearTrajectory`. -/
theorem piecewiseLinearTrajectory_of_mem_Ico_t₀_t₁ {H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t : ℝ}
    (ht₀ : t₀ ≤ t) (ht₁ : t < t₁) :
    piecewiseLinearTrajectory H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t = c₀ * (t - t₀) + H₀ := by
  have hnt0 : ¬ t < t₀ := not_lt.mpr ht₀
  simp [piecewiseLinearTrajectory, hnt0, ht₁]

/-- Deep residence phase (`t₁ ≤ t < t₂`, with `t₀ ≤ t₁`) of `piecewiseLinearTrajectory`. -/
theorem piecewiseLinearTrajectory_of_mem_Ico_t₁_t₂ {H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t : ℝ}
    (h01 : t₀ ≤ t₁) (ht₁ : t₁ ≤ t) (ht₂ : t < t₂) :
    piecewiseLinearTrajectory H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t = H₁ := by
  have hnt0 : ¬ t < t₀ := not_lt.mpr (h01.trans ht₁)
  have hnt1 : ¬ t < t₁ := not_lt.mpr ht₁
  simp [piecewiseLinearTrajectory, hnt0, hnt1, ht₂]

/-- Second vertical migration phase (`t₂ ≤ t < t₃`, with `t₀ ≤ t₁ ≤ t₂`) of
`piecewiseLinearTrajectory`. -/
theorem piecewiseLinearTrajectory_of_mem_Ico_t₂_t₃ {H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t : ℝ}
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ t) (ht₃ : t < t₃) :
    piecewiseLinearTrajectory H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t = c₁ * (t - t₂) + H₁ := by
  have hnt0 : ¬ t < t₀ := not_lt.mpr ((h01.trans h12).trans ht₂)
  have hnt1 : ¬ t < t₁ := not_lt.mpr (h12.trans ht₂)
  have hnt2 : ¬ t < t₂ := not_lt.mpr ht₂
  simp [piecewiseLinearTrajectory, hnt0, hnt1, hnt2, ht₃]

/-- Final shallow phase (`t₃ ≤ t`, covering `t₃ ≤ t ≤ 1`, with `t₀ ≤ t₁ ≤ t₂ ≤ t₃`) of
`piecewiseLinearTrajectory`. -/
theorem piecewiseLinearTrajectory_of_t₃_le {H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t : ℝ}
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) (ht₃ : t₃ ≤ t) :
    piecewiseLinearTrajectory H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ t = H₀ := by
  have hnt0 : ¬ t < t₀ := not_lt.mpr (((h01.trans h12).trans h23).trans ht₃)
  have hnt1 : ¬ t < t₁ := not_lt.mpr ((h12.trans h23).trans ht₃)
  have hnt2 : ¬ t < t₂ := not_lt.mpr (h23.trans ht₃)
  have hnt3 : ¬ t < t₃ := not_lt.mpr ht₃
  simp [piecewiseLinearTrajectory, hnt0, hnt1, hnt2, hnt3]

private lemma continuous_ite_lt {f g : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfg : f a = g a) :
    Continuous (fun t : ℝ ↦ if t < a then f t else g t) := by
  refine hf.if (fun t ht ↦ ?_) hg
  have hfr : frontier {x : ℝ | x < a} = {a} := frontier_Iio
  rw [hfr, Set.mem_singleton_iff] at ht
  subst ht
  exact hfg

/-- When the phase-switching times are ordered (`t₀ ≤ t₁ ≤ t₂ ≤ t₃`) and the vertical speeds match
the depth transitions (`c₀ * (t₁ - t₀) + H₀ = H₁` and `c₁ * (t₃ - t₂) + H₁ = H₀`),
`piecewiseLinearTrajectory` is continuous on `ℝ`. -/
theorem continuous_piecewiseLinearTrajectory {H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃ : ℝ}
    (h01 : t₀ ≤ t₁) (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃)
    (hc₀ : c₀ * (t₁ - t₀) + H₀ = H₁) (hc₁ : c₁ * (t₃ - t₂) + H₁ = H₀) :
    Continuous (piecewiseLinearTrajectory H₀ H₁ c₀ c₁ t₀ t₁ t₂ t₃) := by
  unfold piecewiseLinearTrajectory
  have h3 : Continuous (fun t : ℝ ↦ if t < t₃ then c₁ * (t - t₂) + H₁ else H₀) :=
    continuous_ite_lt (by fun_prop) continuous_const hc₁
  have h2 : Continuous (fun t : ℝ ↦
      if t < t₂ then H₁ else if t < t₃ then c₁ * (t - t₂) + H₁ else H₀) := by
    refine continuous_ite_lt continuous_const h3 ?_
    rcases eq_or_lt_of_le h23 with rfl | hlt23
    · rw [sub_self, mul_zero, zero_add] at hc₁
      simp [hc₁]
    · simp [hlt23]
  have h1 : Continuous (fun t : ℝ ↦
      if t < t₁ then c₀ * (t - t₀) + H₀
      else if t < t₂ then H₁
      else if t < t₃ then c₁ * (t - t₂) + H₁ else H₀) := by
    refine continuous_ite_lt (by fun_prop) h2 ?_
    rcases eq_or_lt_of_le h12 with rfl | hlt12
    · rcases eq_or_lt_of_le h23 with rfl | hlt23
      · rw [sub_self, mul_zero, zero_add] at hc₁
        simp [hc₀, hc₁]
      · simp [hlt23, hc₀]
    · simp [hlt12, hc₀]
  refine continuous_ite_lt continuous_const h1 ?_
  rcases eq_or_lt_of_le h01 with rfl | hlt01
  · rw [sub_self, mul_zero, zero_add] at hc₀
    subst hc₀
    rcases eq_or_lt_of_le h12 with rfl | hlt12
    · rcases eq_or_lt_of_le h23 with rfl | hlt23
      · simp
      · simp [hlt23]
    · simp [hlt12]
  · simp [hlt01]

/-- Midday symmetry (`t ↦ 1 - t`, symmetric around `t = 1 / 2`) of the three-parameter symmetric
piecewise linear DVM trajectory (`t₂ = 1 - t₁`, `t₃ = 1 - t₀`, `c₁ = -c₀`). -/
theorem piecewiseLinearTrajectory_symm {H₀ H₁ c₀ t₀ t₁ : ℝ}
    (h01 : t₀ ≤ t₁) (h1h : t₁ ≤ 1 / 2) (hc₀ : c₀ * (t₁ - t₀) + H₀ = H₁) (t : ℝ) :
    piecewiseLinearTrajectory H₀ H₁ c₀ (-c₀) t₀ t₁ (1 - t₁) (1 - t₀) (1 - t) =
      piecewiseLinearTrajectory H₀ H₁ c₀ (-c₀) t₀ t₁ (1 - t₁) (1 - t₀) t := by
  have h12 : t₁ ≤ 1 - t₁ := by linarith
  have h23 : 1 - t₁ ≤ 1 - t₀ := by linarith
  suffices hle : ∀ s : ℝ, s ≤ 1 / 2 →
      piecewiseLinearTrajectory H₀ H₁ c₀ (-c₀) t₀ t₁ (1 - t₁) (1 - t₀) (1 - s) =
        piecewiseLinearTrajectory H₀ H₁ c₀ (-c₀) t₀ t₁ (1 - t₁) (1 - t₀) s by
    rcases le_total t (1 / 2) with ht | ht
    · exact hle t ht
    · have h1t : 1 - t ≤ 1 / 2 := by linarith
      simpa [sub_sub_cancel] using (hle (1 - t) h1t).symm
  intro s hs
  rcases lt_or_ge s t₀ with hst0 | hst0
  · rw [piecewiseLinearTrajectory_of_lt_t₀ hst0,
      piecewiseLinearTrajectory_of_t₃_le h01 h12 h23 (by linarith)]
  · rcases eq_or_lt_of_le hst0 with rfl | hst0_lt
    · rw [piecewiseLinearTrajectory_of_t₃_le h01 h12 h23 le_rfl]
      rcases eq_or_lt_of_le h01 with rfl | hlt01
      · rw [sub_self, mul_zero, zero_add] at hc₀
        subst hc₀
        rcases eq_or_lt_of_le h12 with h12_eq | hlt12
        · rw [piecewiseLinearTrajectory_of_t₃_le le_rfl h12_eq.le le_rfl h12_eq.ge]
        · rw [piecewiseLinearTrajectory_of_mem_Ico_t₁_t₂ le_rfl le_rfl hlt12]
      · rw [piecewiseLinearTrajectory_of_mem_Ico_t₀_t₁ le_rfl hlt01]
        ring
    · rcases lt_or_ge s t₁ with hst1 | hst1
      · rw [piecewiseLinearTrajectory_of_mem_Ico_t₀_t₁ hst0_lt.le hst1,
          piecewiseLinearTrajectory_of_mem_Ico_t₂_t₃ h01 h12 (by linarith) (by linarith),
          ← hc₀]
        ring
      · rcases eq_or_lt_of_le hst1 with rfl | hst1_lt
        · rcases eq_or_lt_of_le h1h with rfl | hlt1h
          · norm_num
          · rw [piecewiseLinearTrajectory_of_mem_Ico_t₁_t₂ h01 le_rfl (by linarith),
              piecewiseLinearTrajectory_of_mem_Ico_t₂_t₃ h01 h12 le_rfl (by linarith)]
            ring
        · rw [piecewiseLinearTrajectory_of_mem_Ico_t₁_t₂ h01 hst1_lt.le (by linarith),
            piecewiseLinearTrajectory_of_mem_Ico_t₁_t₂ h01 (by linarith) (by linarith)]

/-- Right-hand side of the characteristic eigenvalue equation for the three-stage (`Y`, `J`, `A`)
von-Foerster zooplankton model. -/
noncomputable def characteristicRhs (b aY aJ aA τ₁ τY τJ τA lam : ℝ) : ℝ :=
  b * Real.exp (-aY * τ₁ - aJ * (τJ - τY)) *
    (Real.exp (-τJ * lam) - Real.exp (-τA * lam - aA * (τA - τJ))) - aA

/-- Unfolding lemma for `characteristicRhs`. -/
theorem characteristicRhs_def (b aY aJ aA τ₁ τY τJ τA lam : ℝ) :
    characteristicRhs b aY aJ aA τ₁ τY τJ τA lam =
      b * Real.exp (-aY * τ₁ - aJ * (τJ - τY)) *
        (Real.exp (-τJ * lam) - Real.exp (-τA * lam - aA * (τA - τJ))) - aA :=
  rfl

/-- Characteristic eigenvalue predicate `lam = characteristicRhs b aY aJ aA τ₁ τY τJ τA lam` for
the three-stage von-Foerster population model. -/
def SatisfiesCharacteristicEq (b aY aJ aA τ₁ τY τJ τA lam : ℝ) : Prop :=
  lam = characteristicRhs b aY aJ aA τ₁ τY τJ τA lam

@[simp, grind =]
theorem satisfiesCharacteristicEq_iff (b aY aJ aA τ₁ τY τJ τA lam : ℝ) :
    SatisfiesCharacteristicEq b aY aJ aA τ₁ τY τJ τA lam ↔
      lam = characteristicRhs b aY aJ aA τ₁ τY τJ τA lam :=
  Iff.rfl

/-- `lam = -aA` is always an algebraic root of `SatisfiesCharacteristicEq`, arising from clearing
the factor `lam + aA` in the adult-stage renewal integral. -/
theorem satisfiesCharacteristicEq_neg_mortality (b aY aJ aA τ₁ τY τJ τA : ℝ) :
    SatisfiesCharacteristicEq b aY aJ aA τ₁ τY τJ τA (-aA) := by
  rw [satisfiesCharacteristicEq_iff, characteristicRhs_def]
  have hexp : -τA * (-aA) - aA * (τA - τJ) = -τJ * (-aA) := by ring
  rw [hexp, sub_self, mul_zero, zero_sub]

private lemma eulerLotka_integral_eq {aA τJ τA lam : ℝ} (hlam : lam + aA ≠ 0) :
    (∫ a in τJ..τA, Real.exp (-lam * a - aA * (a - τJ))) =
      (Real.exp (-τJ * lam) - Real.exp (-τA * lam - aA * (τA - τJ))) / (lam + aA) := by
  have hderiv : ∀ a ∈ Set.uIcc τJ τA,
      HasDerivAt
        (fun x : ℝ ↦ -Real.exp (-lam * x - aA * (x - τJ)) / (lam + aA))
        (Real.exp (-lam * a - aA * (a - τJ))) a := by
    intro a _
    have hlin : HasDerivAt (fun x : ℝ ↦ -lam * x - aA * (x - τJ)) (-(lam + aA)) a := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -lam * x) (-lam) a := by
        simpa using (hasDerivAt_id a).const_mul (-lam)
      have h2 : HasDerivAt (fun x : ℝ ↦ aA * (x - τJ)) aA a := by
        simpa using ((hasDerivAt_id a).sub_const τJ).const_mul aA
      convert h1.sub h2 using 1
      ring
    convert hlin.exp.neg.div_const (lam + aA) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) τJ τA)]
  have hJ : -lam * τJ - aA * (τJ - τJ) = -τJ * lam := by ring
  have hA : -lam * τA - aA * (τA - τJ) = -τA * lam - aA * (τA - τJ) := by ring
  rw [hJ, hA]
  ring

/-- For `lam + aA ≠ 0`, `SatisfiesCharacteristicEq` is equivalent to the stage-structured
Euler–Lotka renewal equation over the adult reproductive age window `[τJ, τA]`. -/
theorem satisfiesCharacteristicEq_iff_eulerLotka
    {b aY aJ aA τ₁ τY τJ τA lam : ℝ} (hlam : lam + aA ≠ 0) :
    SatisfiesCharacteristicEq b aY aJ aA τ₁ τY τJ τA lam ↔
      b * Real.exp (-aY * τ₁ - aJ * (τJ - τY)) *
          (∫ a in τJ..τA, Real.exp (-lam * a - aA * (a - τJ))) = 1 := by
  rw [satisfiesCharacteristicEq_iff, characteristicRhs_def, eulerLotka_integral_eq hlam,
    ← mul_div_assoc, div_eq_iff hlam, one_mul]
  constructor <;> intro h <;> linarith

private lemma strictAnti_eulerLotka {b aY aJ aA τ₁ τY τJ τA : ℝ}
    (hb : 0 < b) (hτJ : 0 < τJ) (hτJA : τJ < τA) :
    StrictAnti (fun lam : ℝ ↦
      b * Real.exp (-aY * τ₁ - aJ * (τJ - τY)) *
        ∫ a in τJ..τA, Real.exp (-lam * a - aA * (a - τJ))) := by
  intro lam₁ lam₂ h12
  refine mul_lt_mul_of_pos_left ?_ (mul_pos hb (Real.exp_pos _))
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hτJA
    (by fun_prop) (by fun_prop) (fun a ha ↦ ?_) ⟨τA, Set.right_mem_Icc.mpr hτJA.le, ?_⟩
  · have ha_pos : 0 < a := hτJ.trans ha.1
    exact Real.exp_le_exp.mpr (by nlinarith)
  · exact Real.exp_lt_exp.mpr (by nlinarith)

/-- When `0 < b`, `0 < τJ`, `τJ < τA`, and the boundary reproductive factor at `lam = -aA` exceeds
`1`, there exists a unique real eigenvalue `lam > -aA` satisfying `SatisfiesCharacteristicEq`. -/
theorem existsUnique_gt_characteristicEq {b aY aJ aA τ₁ τY τJ τA : ℝ}
    (hb : 0 < b) (hτJ : 0 < τJ) (hτJA : τJ < τA)
    (hR : 1 < b * Real.exp (-aY * τ₁ - aJ * (τJ - τY) + aA * τJ) * (τA - τJ)) :
    ∃! lam : ℝ, -aA < lam ∧ SatisfiesCharacteristicEq b aY aJ aA τ₁ τY τJ τA lam := by
  let R₀ : ℝ := b * Real.exp (-aY * τ₁ - aJ * (τJ - τY) + aA * τJ) * (τA - τJ)
  let K : ℝ := b * Real.exp (-aY * τ₁ - aJ * (τJ - τY))
  have hK : 0 < K := mul_pos hb (Real.exp_pos _)
  have hτA : 0 < τA := hτJ.trans hτJA
  let F : ℝ → ℝ := fun lam ↦ K * ∫ a in τJ..τA, Real.exp (-lam * a - aA * (a - τJ))
  have hF_iff : ∀ {lam : ℝ}, -aA < lam →
      (SatisfiesCharacteristicEq b aY aJ aA τ₁ τY τJ τA lam ↔ F lam = 1) := by
    intro lam hlam
    exact satisfiesCharacteristicEq_iff_eulerLotka (by linarith)
  have hF_anti : StrictAnti F := strictAnti_eulerLotka hb hτJ hτJA
  let q : ℝ := 2 * R₀ / (R₀ + 1)
  have hq_gt : 1 < q := by
    dsimp [q]
    rw [one_lt_div (by linarith [hR])]
    linarith [hR]
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt
  let δ : ℝ := Real.log q / τA
  have hδ_pos : 0 < δ := div_pos (Real.log_pos hq_gt) hτA
  let lam₀ : ℝ := -aA + δ
  have hF_lam₀ : 1 < F lam₀ := by
    have hint_ge :
        (τA - τJ) * Real.exp (aA * τJ - δ * τA) ≤
          ∫ a in τJ..τA, Real.exp (-lam₀ * a - aA * (a - τJ)) := by
      have hc : (∫ _a in τJ..τA, Real.exp (aA * τJ - δ * τA)) =
          (τA - τJ) * Real.exp (aA * τJ - δ * τA) := by
        simp [smul_eq_mul]
      rw [← hc]
      exact intervalIntegral.integral_mono_on hτJA.le intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) τJ τA) (fun a ha ↦ by
          refine Real.exp_le_exp.mpr ?_
          have h1 : δ * a ≤ δ * τA := mul_le_mul_of_nonneg_left ha.2 hδ_pos.le
          dsimp [lam₀]
          linarith)
    have hval : K * ((τA - τJ) * Real.exp (aA * τJ - δ * τA)) = (R₀ + 1) / 2 := by
      have hδτ : δ * τA = Real.log q := div_mul_cancel₀ (Real.log q) hτA.ne'
      have hsub : Real.exp (aA * τJ - δ * τA) = Real.exp (aA * τJ) * q⁻¹ := by
        rw [hδτ, Real.exp_sub, Real.exp_log hq_pos, div_eq_mul_inv]
      have hexp : K * ((τA - τJ) * Real.exp (aA * τJ - δ * τA)) = R₀ * q⁻¹ := by
        dsimp [K, R₀]
        rw [hsub, Real.exp_add (-aY * τ₁ - aJ * (τJ - τY)) (aA * τJ)]
        ring
      rw [hexp]
      dsimp [q]
      field_simp [show R₀ + 1 ≠ 0 by linarith [hR], show R₀ ≠ 0 by linarith [hR]]
    have hmid : 1 < (R₀ + 1) / 2 := by linarith [hR]
    calc
      1 < (R₀ + 1) / 2 := hmid
      _ = K * ((τA - τJ) * Real.exp (aA * τJ - δ * τA)) := hval.symm
      _ ≤ F lam₀ := mul_le_mul_of_nonneg_left hint_ge hK.le
  let ψ : ℝ → ℝ := fun lam ↦ lam - characteristicRhs b aY aJ aA τ₁ τY τJ τA lam
  have hψ_lam₀ : ψ lam₀ ≤ 0 := by
    have hlam₀_ne : lam₀ + aA ≠ 0 := by
      dsimp [lam₀]
      linarith
    have hF_rel : characteristicRhs b aY aJ aA τ₁ τY τJ τA lam₀ + aA = (lam₀ + aA) * F lam₀ := by
      dsimp [F, K, characteristicRhs]
      rw [eulerLotka_integral_eq hlam₀_ne]
      field_simp [hlam₀_ne]
      ring
    have hlam₀_pos : 0 < lam₀ + aA := by
      dsimp [lam₀]
      linarith
    have hlt : ψ lam₀ < 0 := by
      have heq : ψ lam₀ = (lam₀ + aA) * (1 - F lam₀) := by
        dsimp [ψ]
        linarith
      rw [heq]
      exact mul_neg_of_pos_of_neg hlam₀_pos (by linarith)
    exact hlt.le
  let M : ℝ := max lam₀ (K * Real.exp (τJ * aA) - aA + 1)
  have hlam₀_le_M : lam₀ ≤ M := le_max_left _ _
  have hψ_M : 0 ≤ ψ M := by
    have hexp_le : Real.exp (-τJ * M) ≤ Real.exp (τJ * aA) := by
      have hM_ge : -aA ≤ M := by
        have : -aA < lam₀ := by dsimp [lam₀]; linarith
        exact this.le.trans hlam₀_le_M
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hexp_nn : 0 ≤ Real.exp (-τA * M - aA * (τA - τJ)) := (Real.exp_pos _).le
    have hrhs_le : characteristicRhs b aY aJ aA τ₁ τY τJ τA M ≤ K * Real.exp (τJ * aA) - aA := by
      dsimp [characteristicRhs, K]
      have hbr : Real.exp (-τJ * M) - Real.exp (-τA * M - aA * (τA - τJ)) ≤ Real.exp (τJ * aA) :=
        by linarith
      nlinarith
    have hM_ge2 : K * Real.exp (τJ * aA) - aA + 1 ≤ M := le_max_right _ _
    dsimp [ψ]
    linarith
  have hψ_cont : ContinuousOn ψ (Set.Icc lam₀ M) :=
    (by dsimp [ψ, characteristicRhs]; fun_prop : Continuous ψ).continuousOn
  obtain ⟨lamStar, hmem, hψ_zero⟩ :=
    intermediate_value_Icc hlam₀_le_M hψ_cont ⟨hψ_lam₀, hψ_M⟩
  have hgt_star : -aA < lamStar := by
    have : -aA < lam₀ := by dsimp [lam₀]; linarith
    exact lt_of_lt_of_le this hmem.1
  have hsat_star : SatisfiesCharacteristicEq b aY aJ aA τ₁ τY τJ τA lamStar := by
    rw [satisfiesCharacteristicEq_iff]
    dsimp [ψ] at hψ_zero
    linarith
  refine ⟨lamStar, ⟨hgt_star, hsat_star⟩, ?_⟩
  rintro y ⟨hy_gt, hy_sat⟩
  have hFy : F y = 1 := (hF_iff hy_gt).mp hy_sat
  have hFstar : F lamStar = 1 := (hF_iff hgt_star).mp hsat_star
  exact hF_anti.injective (hFy.trans hFstar.symm)

/-- Unique dominant real eigenvalue `lam > -aA` of the three-stage von-Foerster characteristic
equation when `0 < b`, `0 < τJ < τA`, and the boundary reproductive factor exceeds `1`. -/
noncomputable def dominantCharacteristicRoot {b aY aJ aA τ₁ τY τJ τA : ℝ}
    (hb : 0 < b) (hτJ : 0 < τJ) (hτJA : τJ < τA)
    (hR : 1 < b * Real.exp (-aY * τ₁ - aJ * (τJ - τY) + aA * τJ) * (τA - τJ)) : ℝ :=
  Classical.choose (existsUnique_gt_characteristicEq hb hτJ hτJA hR)

/-- The dominant real eigenvalue `dominantCharacteristicRoot` strictly exceeds `-aA`. -/
theorem dominantCharacteristicRoot_gt {b aY aJ aA τ₁ τY τJ τA : ℝ}
    (hb : 0 < b) (hτJ : 0 < τJ) (hτJA : τJ < τA)
    (hR : 1 < b * Real.exp (-aY * τ₁ - aJ * (τJ - τY) + aA * τJ) * (τA - τJ)) :
    -aA < dominantCharacteristicRoot hb hτJ hτJA hR :=
  (Classical.choose_spec (existsUnique_gt_characteristicEq hb hτJ hτJA hR)).1.1

/-- `dominantCharacteristicRoot` satisfies the three-stage von-Foerster characteristic equation. -/
theorem satisfiesCharacteristicEq_dominantCharacteristicRoot {b aY aJ aA τ₁ τY τJ τA : ℝ}
    (hb : 0 < b) (hτJ : 0 < τJ) (hτJA : τJ < τA)
    (hR : 1 < b * Real.exp (-aY * τ₁ - aJ * (τJ - τY) + aA * τJ) * (τA - τJ)) :
    SatisfiesCharacteristicEq b aY aJ aA τ₁ τY τJ τA
      (dominantCharacteristicRoot hb hτJ hτJA hR) :=
  (Classical.choose_spec (existsUnique_gt_characteristicEq hb hτJ hτJA hR)).1.2

/-- Uniqueness of `dominantCharacteristicRoot`: any real eigenvalue `lam > -aA` solving the
characteristic equation equals `dominantCharacteristicRoot`. -/
theorem eq_dominantCharacteristicRoot {b aY aJ aA τ₁ τY τJ τA lam : ℝ}
    (hb : 0 < b) (hτJ : 0 < τJ) (hτJA : τJ < τA)
    (hR : 1 < b * Real.exp (-aY * τ₁ - aJ * (τJ - τY) + aA * τJ) * (τA - τJ))
    (hgt : -aA < lam) (hsat : SatisfiesCharacteristicEq b aY aJ aA τ₁ τY τJ τA lam) :
    lam = dominantCharacteristicRoot hb hτJ hτJA hR :=
  (Classical.choose_spec (existsUnique_gt_characteristicEq hb hτJ hτJA hR)).2 lam ⟨hgt, hsat⟩

private lemma eulerLotka_complex_integral_eq {aA τJ τA : ℝ} {lam : ℂ}
    (hlam : lam + (aA : ℂ) ≠ 0) :
    (∫ a in τJ..τA, Complex.exp (-lam * (a : ℂ) - (aA : ℂ) * ((a : ℂ) - (τJ : ℂ)))) =
      (Complex.exp (-(τJ : ℂ) * lam) -
        Complex.exp (-(τA : ℂ) * lam - (aA : ℂ) * ((τA : ℂ) - (τJ : ℂ)))) /
        (lam + (aA : ℂ)) := by
  have heq : ∀ a : ℝ,
      Complex.exp (-lam * (a : ℂ) - (aA : ℂ) * ((a : ℂ) - (τJ : ℂ))) =
        Complex.exp ((aA : ℂ) * (τJ : ℂ)) * Complex.exp (-(lam + (aA : ℂ)) * (a : ℂ)) := by
    intro a
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex (neg_ne_zero.mpr hlam)]
  have h1 : Complex.exp ((aA : ℂ) * (τJ : ℂ)) * Complex.exp (-(lam + (aA : ℂ)) * (τA : ℂ)) =
      Complex.exp (-(τA : ℂ) * lam - (aA : ℂ) * ((τA : ℂ) - (τJ : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h2 : Complex.exp ((aA : ℂ) * (τJ : ℂ)) * Complex.exp (-(lam + (aA : ℂ)) * (τJ : ℂ)) =
      Complex.exp (-(τJ : ℂ) * lam) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [mul_div_assoc', mul_sub, h1, h2, div_neg, neg_div', neg_sub]

/-- Every complex eigenvalue `lam : ℂ` (`lam + aA ≠ 0`) of the three-stage von-Foerster
characteristic equation has real part bounded above by `dominantCharacteristicRoot`. -/
theorem re_le_dominantCharacteristicRoot {b aY aJ aA τ₁ τY τJ τA : ℝ}
    (hb : 0 < b) (hτJ : 0 < τJ) (hτJA : τJ < τA)
    (hR : 1 < b * Real.exp (-aY * τ₁ - aJ * (τJ - τY) + aA * τJ) * (τA - τJ))
    {lam : ℂ} (hlam_ne : lam + (aA : ℂ) ≠ 0)
    (hlam_eq :
      lam = (b : ℂ) *
          Complex.exp (-(aY : ℂ) * (τ₁ : ℂ) - (aJ : ℂ) * ((τJ : ℂ) - (τY : ℂ))) *
          (Complex.exp (-(τJ : ℂ) * lam) -
            Complex.exp (-(τA : ℂ) * lam - (aA : ℂ) * ((τA : ℂ) - (τJ : ℂ)))) -
        (aA : ℂ)) :
    lam.re ≤ dominantCharacteristicRoot hb hτJ hτJA hR := by
  let K : ℝ := b * Real.exp (-aY * τ₁ - aJ * (τJ - τY))
  have hK : 0 < K := mul_pos hb (Real.exp_pos _)
  have hK_coe : (K : ℂ) = (b : ℂ) *
      Complex.exp (-(aY : ℂ) * (τ₁ : ℂ) - (aJ : ℂ) * ((τJ : ℂ) - (τY : ℂ))) := by
    dsimp [K]
    push_cast [Complex.ofReal_exp]
    rfl
  have hEL_complex :
      (K : ℂ) *
          ∫ a in τJ..τA, Complex.exp (-lam * (a : ℂ) - (aA : ℂ) * ((a : ℂ) - (τJ : ℂ))) =
        1 := by
    rw [eulerLotka_complex_integral_eq hlam_ne, ← mul_div_assoc, hK_coe]
    have hnum : (b : ℂ) *
        Complex.exp (-(aY : ℂ) * (τ₁ : ℂ) - (aJ : ℂ) * ((τJ : ℂ) - (τY : ℂ))) *
        (Complex.exp (-(τJ : ℂ) * lam) -
          Complex.exp (-(τA : ℂ) * lam - (aA : ℂ) * ((τA : ℂ) - (τJ : ℂ)))) =
        lam + (aA : ℂ) := by
      linear_combination (hlam_eq.symm)
    rw [hnum, div_self hlam_ne]
  have hnorm_eq :
      1 = K *
          ‖∫ a in τJ..τA,
            Complex.exp (-lam * (a : ℂ) - (aA : ℂ) * ((a : ℂ) - (τJ : ℂ)))‖ := by
    have h1 : (1 : ℝ) =
        ‖(K : ℂ) *
          ∫ a in τJ..τA, Complex.exp (-lam * (a : ℂ) - (aA : ℂ) * ((a : ℂ) - (τJ : ℂ)))‖ := by
      rw [hEL_complex, norm_one]
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hK.le]
  have hnorm_le :
      ‖∫ a in τJ..τA, Complex.exp (-lam * (a : ℂ) - (aA : ℂ) * ((a : ℂ) - (τJ : ℂ)))‖ ≤
        ∫ a in τJ..τA, Real.exp (-lam.re * a - aA * (a - τJ)) := by
    calc
      ‖∫ a in τJ..τA, Complex.exp (-lam * (a : ℂ) - (aA : ℂ) * ((a : ℂ) - (τJ : ℂ)))‖
        ≤ ∫ a in τJ..τA,
            ‖Complex.exp (-lam * (a : ℂ) - (aA : ℂ) * ((a : ℂ) - (τJ : ℂ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hτJA.le
      _ = ∫ a in τJ..τA, Real.exp (-lam.re * a - aA * (a - τJ)) := by
          refine intervalIntegral.integral_congr (fun a _ ↦ ?_)
          rw [Complex.norm_exp]
          congr 1
          simp
  have hF_ge :
      1 ≤ K * ∫ a in τJ..τA, Real.exp (-lam.re * a - aA * (a - τJ)) := by
    calc
      1 = K *
          ‖∫ a in τJ..τA,
            Complex.exp (-lam * (a : ℂ) - (aA : ℂ) * ((a : ℂ) - (τJ : ℂ)))‖ := hnorm_eq
      _ ≤ K * ∫ a in τJ..τA, Real.exp (-lam.re * a - aA * (a - τJ)) :=
        mul_le_mul_of_nonneg_left hnorm_le hK.le
  let lamStar := dominantCharacteristicRoot hb hτJ hτJA hR
  have hgt_star : -aA < lamStar := dominantCharacteristicRoot_gt hb hτJ hτJA hR
  have hsat_star : SatisfiesCharacteristicEq b aY aJ aA τ₁ τY τJ τA lamStar :=
    satisfiesCharacteristicEq_dominantCharacteristicRoot hb hτJ hτJA hR
  have hF_star :
      K * ∫ a in τJ..τA, Real.exp (-lamStar * a - aA * (a - τJ)) = 1 :=
    (satisfiesCharacteristicEq_iff_eulerLotka (by linarith)).mp hsat_star
  exact (strictAnti_eulerLotka hb hτJ hτJA).le_iff_ge.mp (hF_star.symm ▸ hF_ge)

/-- Stage-structured evolutionary fitness `maxRealEig / R`, dividing the maximal real part of the
characteristic eigenvalues by the intraspecific competition functional `R`. -/
noncomputable def evolutionaryFitness (maxRealEig R : ℝ) : ℝ :=
  maxRealEig / R

/-- Unfolding lemma for `evolutionaryFitness`. -/
theorem evolutionaryFitness_def (maxRealEig R : ℝ) :
    evolutionaryFitness maxRealEig R = maxRealEig / R :=
  rfl

@[simp, grind =]
theorem evolutionaryFitness_one (maxRealEig : ℝ) :
    evolutionaryFitness maxRealEig 1 = maxRealEig :=
  div_one maxRealEig

/-! ### Simplified Cauchy-density SoFA algorithm on finite rectangular boxes -/

/-- One-dimensional unnormalized Cauchy mutation weight `(eps + (y - center) ^ 2)⁻¹` centered at
`center` with dispersion parameter `eps`. -/
noncomputable def cauchyWeight (eps center y : ℝ) : ℝ :=
  (eps + (y - center) ^ 2)⁻¹

/-- Unfolding lemma for `cauchyWeight`. -/
theorem cauchyWeight_def (eps center y : ℝ) :
    cauchyWeight eps center y = (eps + (y - center) ^ 2)⁻¹ :=
  rfl

/-- Strict positivity of `cauchyWeight eps center y` when `0 < eps`. -/
theorem cauchyWeight_pos {eps : ℝ} (heps : 0 < eps) (center y : ℝ) :
    0 < cauchyWeight eps center y :=
  inv_pos.mpr (by positivity)

/-- Joint continuity of `(center, y) ↦ cauchyWeight eps center y` when `0 < eps`. -/
theorem continuous_uncurry_cauchyWeight {eps : ℝ} (heps : 0 < eps) :
    Continuous (fun p : ℝ × ℝ ↦ cauchyWeight eps p.1 p.2) :=
  Continuous.inv₀ (by fun_prop) (fun _ ↦ by positivity)

/-- Continuity of `y ↦ cauchyWeight eps center y` when `0 < eps`. -/
@[fun_prop]
theorem continuous_cauchyWeight {eps : ℝ} (heps : 0 < eps) (center : ℝ) :
    Continuous (cauchyWeight eps center) :=
  Continuous.inv₀ (by fun_prop) (fun _ ↦ by positivity)

/-- Normalizing constant `A^j_{k+1} = (∫ y in lo..hi, cauchyWeight eps center y)⁻¹` for the
one-dimensional Cauchy mutation density over `[lo, hi]`. -/
noncomputable def cauchyNormConst (eps lo hi center : ℝ) : ℝ :=
  (∫ y in lo..hi, cauchyWeight eps center y)⁻¹

/-- Unfolding lemma for `cauchyNormConst`. -/
theorem cauchyNormConst_def (eps lo hi center : ℝ) :
    cauchyNormConst eps lo hi center = (∫ y in lo..hi, cauchyWeight eps center y)⁻¹ :=
  rfl

/-- Closed-form arctangent evaluation of `∫ y in lo..hi, cauchyWeight eps center y` for `0 < eps`.
-/
theorem integral_cauchyWeight_eq_arctan {eps : ℝ} (heps : 0 < eps) (lo hi center : ℝ) :
    (∫ y in lo..hi, cauchyWeight eps center y) =
      (√eps)⁻¹ * (Real.arctan ((hi - center) / √eps) - Real.arctan ((lo - center) / √eps)) := by
  have hs_ne : √eps ≠ 0 := (Real.sqrt_pos.mpr heps).ne'
  have hfn : ∀ y : ℝ, cauchyWeight eps center y = ((√eps) ^ 2 + (y - center) ^ 2)⁻¹ :=
    fun y ↦ by rw [cauchyWeight, Real.sq_sqrt heps.le]
  simp_rw [hfn]
  rw [intervalIntegral.integral_comp_sub_right (fun x ↦ ((√eps) ^ 2 + x ^ 2)⁻¹) center,
    integral_inv_sq_add_sq hs_ne]

/-- Strict positivity of `∫ y in lo..hi, cauchyWeight eps center y` when `0 < eps` and `lo < hi`. -/
theorem integral_cauchyWeight_pos {eps lo hi : ℝ} (heps : 0 < eps) (hlh : lo < hi) (center : ℝ) :
    0 < ∫ y in lo..hi, cauchyWeight eps center y := by
  rw [integral_cauchyWeight_eq_arctan heps lo hi center]
  have hs_pos : 0 < √eps := Real.sqrt_pos.mpr heps
  have hlt : (lo - center) / √eps < (hi - center) / √eps :=
    div_lt_div_of_pos_right (sub_lt_sub_right hlh center) hs_pos
  exact mul_pos (inv_pos.mpr hs_pos) (sub_pos.mpr (Real.arctan_lt_arctan_iff.mpr hlt))

/-- Closed-form arctangent expression for `cauchyNormConst`. -/
theorem cauchyNormConst_eq_arctan {eps : ℝ} (heps : 0 < eps) (lo hi center : ℝ) :
    cauchyNormConst eps lo hi center =
      ((√eps)⁻¹ *
        (Real.arctan ((hi - center) / √eps) - Real.arctan ((lo - center) / √eps)))⁻¹ := by
  rw [cauchyNormConst_def, integral_cauchyWeight_eq_arctan heps]

/-- Strict positivity of `cauchyNormConst eps lo hi center` when `0 < eps` and `lo < hi`. -/
theorem cauchyNormConst_pos {eps lo hi : ℝ} (heps : 0 < eps) (hlh : lo < hi) (center : ℝ) :
    0 < cauchyNormConst eps lo hi center :=
  inv_pos.mpr (integral_cauchyWeight_pos heps hlh center)

/-- Continuity of `center ↦ cauchyNormConst eps lo hi center` when `0 < eps` and `lo < hi`. -/
theorem continuous_cauchyNormConst {eps lo hi : ℝ} (heps : 0 < eps) (hlh : lo < hi) :
    Continuous (cauchyNormConst eps lo hi) := by
  have heq : cauchyNormConst eps lo hi = fun center ↦
      ((√eps)⁻¹ *
        (Real.arctan ((hi - center) / √eps) - Real.arctan ((lo - center) / √eps)))⁻¹ :=
    funext (cauchyNormConst_eq_arctan heps lo hi)
  rw [heq]
  have hcont_arctan : Continuous Real.arctan := Real.continuous_arctan
  have hcont_inner : Continuous (fun center : ℝ ↦
      (√eps)⁻¹ * (Real.arctan ((hi - center) / √eps) - Real.arctan ((lo - center) / √eps))) :=
    continuous_const.mul
      ((hcont_arctan.comp (by fun_prop)).sub (hcont_arctan.comp (by fun_prop)))
  refine hcont_inner.inv₀ (fun center ↦ ?_)
  rw [← integral_cauchyWeight_eq_arctan heps lo hi center]
  exact (integral_cauchyWeight_pos heps hlh center).ne'

/-- One-dimensional normalized Cauchy mutation measure on `(lo, hi]` centered at `center` with
dispersion parameter `eps`. -/
noncomputable def cauchyCoordMeasure (eps lo hi center : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Set.Ioc lo hi)).withDensity
    (fun y ↦ ENNReal.ofReal (cauchyNormConst eps lo hi center * cauchyWeight eps center y))

/-- Unfolding lemma for `cauchyCoordMeasure`. -/
theorem cauchyCoordMeasure_def (eps lo hi center : ℝ) :
    cauchyCoordMeasure eps lo hi center =
      ((volume : Measure ℝ).restrict (Set.Ioc lo hi)).withDensity
        (fun y ↦ ENNReal.ofReal (cauchyNormConst eps lo hi center * cauchyWeight eps center y)) :=
  rfl

/-- For `0 < eps` and `lo < hi`, `cauchyCoordMeasure eps lo hi center` is a probability measure on
`ℝ`. -/
theorem isProbabilityMeasure_cauchyCoordMeasure {eps lo hi : ℝ}
    (heps : 0 < eps) (hlh : lo < hi) (center : ℝ) :
    IsProbabilityMeasure (cauchyCoordMeasure eps lo hi center) := by
  refine ⟨?_⟩
  rw [cauchyCoordMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let f : ℝ → ℝ := fun y ↦ cauchyNormConst eps lo hi center * cauchyWeight eps center y
  have hf_cont : Continuous f := continuous_const.mul (continuous_cauchyWeight heps center)
  have hf_int : Integrable f ((volume : Measure ℝ).restrict (Set.Ioc lo hi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlh.le).mp (hf_cont.intervalIntegrable lo hi)
  have hf_nn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc lo hi)] f :=
    Eventually.of_forall (fun y ↦
      mul_nonneg (cauchyNormConst_pos heps hlh center).le (cauchyWeight_pos heps center y).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
    ← intervalIntegral.integral_of_le hlh.le]
  dsimp [f]
  rw [intervalIntegral.integral_const_mul, cauchyNormConst_def,
    inv_mul_cancel₀ (integral_cauchyWeight_pos heps hlh center).ne', ENNReal.ofReal_one]

/-- `cauchyCoordMeasure eps lo hi center` assigns zero mass outside `Set.Ioc lo hi`. -/
theorem cauchyCoordMeasure_compl_Ioc_eq_zero (eps lo hi center : ℝ) :
    cauchyCoordMeasure eps lo hi center (Set.Ioc lo hi)ᶜ = 0 := by
  rw [cauchyCoordMeasure_def, withDensity_apply _ measurableSet_Ioc.compl,
    Measure.restrict_restrict measurableSet_Ioc.compl, Set.compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- For `0 < eps` and `lo < hi`, `cauchyCoordMeasure eps lo hi center` assigns full mass `1` to
`Set.Ioc lo hi`. -/
theorem cauchyCoordMeasure_Ioc_eq_one {eps lo hi : ℝ}
    (heps : 0 < eps) (hlh : lo < hi) (center : ℝ) :
    cauchyCoordMeasure eps lo hi center (Set.Ioc lo hi) = 1 := by
  let _ : IsProbabilityMeasure (cauchyCoordMeasure eps lo hi center) :=
    isProbabilityMeasure_cauchyCoordMeasure heps hlh center
  exact (prob_compl_eq_zero_iff measurableSet_Ioc).mp
    (cauchyCoordMeasure_compl_Ioc_eq_zero eps lo hi center)

/-- Measurability of `center ↦ cauchyCoordMeasure eps lo hi center` when `0 < eps` and `lo < hi`. -/
theorem measurable_cauchyCoordMeasure {eps lo hi : ℝ} (heps : 0 < eps) (hlh : lo < hi) :
    Measurable (cauchyCoordMeasure eps lo hi) := by
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc lo hi)) :=
    ⟨by simp⟩
  let κ₀ : Kernel ℝ ℝ := Kernel.const ℝ ((volume : Measure ℝ).restrict (Set.Ioc lo hi))
  let g : ℝ → ℝ → ℝ≥0∞ :=
    fun center y ↦ ENNReal.ofReal (cauchyNormConst eps lo hi center * cauchyWeight eps center y)
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦
      cauchyNormConst eps lo hi p.1 * cauchyWeight eps p.1 p.2) :=
    ((continuous_cauchyNormConst heps hlh).comp continuous_fst).mul
      (continuous_uncurry_cauchyWeight heps)
  have hg_meas : Measurable (Function.uncurry g) := hg_cont.measurable.ennreal_ofReal
  have heq : cauchyCoordMeasure eps lo hi = ⇑(Kernel.withDensity κ₀ g) := by
    ext center s hs
    rw [Kernel.withDensity_apply κ₀ hg_meas center]
    rfl
  rw [heq]
  exact Kernel.measurable _

/-- Product Cauchy mutation measure on the `n`-dimensional rectangular box `∏ j, (a j, b j]`
centered at `center` with dispersion parameter `eps`. -/
noncomputable def cauchyBoxMeasure {n : ℕ} (a b : Fin n → ℝ) (eps : ℝ)
    (center : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun j ↦ cauchyCoordMeasure eps (a j) (b j) (center j))

/-- Unfolding lemma for `cauchyBoxMeasure`. -/
theorem cauchyBoxMeasure_def {n : ℕ} (a b : Fin n → ℝ) (eps : ℝ) (center : Fin n → ℝ) :
    cauchyBoxMeasure a b eps center =
      Measure.pi (fun j ↦ cauchyCoordMeasure eps (a j) (b j) (center j)) :=
  rfl

/-- For `∀ j, a j < b j` and `0 < eps`, `cauchyBoxMeasure a b eps center` is a probability measure
on `Fin n → ℝ`. -/
theorem isProbabilityMeasure_cauchyBoxMeasure {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ j, a j < b j)
    {eps : ℝ} (heps : 0 < eps) (center : Fin n → ℝ) :
    IsProbabilityMeasure (cauchyBoxMeasure a b eps center) := by
  let _ : ∀ j : Fin n, IsProbabilityMeasure (cauchyCoordMeasure eps (a j) (b j) (center j)) :=
    fun j ↦ isProbabilityMeasure_cauchyCoordMeasure heps (hab j) (center j)
  rw [cauchyBoxMeasure_def]
  infer_instance

/-- `cauchyBoxMeasure a b eps center` assigns full mass `1` to the rectangular box
`Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j))` when `∀ j, a j < b j` and `0 < eps`. -/
theorem cauchyBoxMeasure_box_eq_one {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ j, a j < b j)
    {eps : ℝ} (heps : 0 < eps) (center : Fin n → ℝ) :
    cauchyBoxMeasure a b eps center (Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j))) = 1 := by
  let _ : ∀ j : Fin n, IsProbabilityMeasure (cauchyCoordMeasure eps (a j) (b j) (center j)) :=
    fun j ↦ isProbabilityMeasure_cauchyCoordMeasure heps (hab j) (center j)
  rw [cauchyBoxMeasure_def, Measure.pi_pi]
  exact Finset.prod_eq_one (fun j _ ↦ cauchyCoordMeasure_Ioc_eq_one heps (hab j) (center j))

/-- `cauchyBoxMeasure a b eps center` assigns zero mass outside the rectangular box
`Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j))` when `∀ j, a j < b j` and `0 < eps`. -/
theorem cauchyBoxMeasure_compl_box_eq_zero {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ j, a j < b j)
    {eps : ℝ} (heps : 0 < eps) (center : Fin n → ℝ) :
    cauchyBoxMeasure a b eps center (Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j)))ᶜ = 0 := by
  let _ : IsProbabilityMeasure (cauchyBoxMeasure a b eps center) :=
    isProbabilityMeasure_cauchyBoxMeasure hab heps center
  have hmeas : MeasurableSet (Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j))) :=
    MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc)
  rw [prob_compl_eq_one_sub hmeas, cauchyBoxMeasure_box_eq_one hab heps center, tsub_self]

/-- Measurability of `center ↦ cauchyBoxMeasure a b eps center` when `∀ j, a j < b j` and
`0 < eps`. -/
theorem measurable_cauchyBoxMeasure {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ j, a j < b j)
    {eps : ℝ} (heps : 0 < eps) :
    Measurable (cauchyBoxMeasure a b eps) := by
  let _ : ∀ center : Fin n → ℝ, IsProbabilityMeasure (cauchyBoxMeasure a b eps center) :=
    isProbabilityMeasure_cauchyBoxMeasure hab heps
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  have hpi : ∀ center : Fin n → ℝ,
      cauchyBoxMeasure a b eps center (Set.pi Set.univ s) =
        ∏ j : Fin n, cauchyCoordMeasure eps (a j) (b j) (center j) (s j) := by
    intro center
    let _ : ∀ j : Fin n, IsProbabilityMeasure (cauchyCoordMeasure eps (a j) (b j) (center j)) :=
      fun j ↦ isProbabilityMeasure_cauchyCoordMeasure heps (hab j) (center j)
    exact Measure.pi_pi _ s
  simp_rw [hpi]
  refine Finset.measurable_prod Finset.univ (fun j _ ↦ ?_)
  exact (Measure.measurable_coe (hs j (Set.mem_univ j))).comp
    ((measurable_cauchyCoordMeasure heps (hab j)).comp (measurable_pi_apply j))

/-- Unnormalized fitness weight `(max (J (u i)) 0) ^ (k + 1)` assigned to candidate `i` in the
history `u : Finset.Iic k → α` at step `k`. -/
def selectionRawWeight {α : Type*} (J : α → ℝ) (k : ℕ)
    (u : Finset.Iic k → α) (i : Finset.Iic k) : ℝ :=
  (max (J (u i)) 0) ^ (k + 1)

/-- Normalized reference-point selection probability on `Finset.Iic k`, proportional to
`(max (J (u i)) 0) ^ (k + 1)` with uniform fallback `(k + 1 : ℝ)⁻¹` when total weight vanishes. -/
noncomputable def selectionProb {α : Type*} (J : α → ℝ) (k : ℕ)
    (u : Finset.Iic k → α) (i : Finset.Iic k) : ℝ :=
  let total := ∑ j : Finset.Iic k, selectionRawWeight J k u j
  if total = 0 then ((k + 1 : ℝ))⁻¹ else selectionRawWeight J k u i / total

/-- Nonnegativity of `selectionProb J k u i`. -/
theorem selectionProb_nonneg {α : Type*} (J : α → ℝ) (k : ℕ)
    (u : Finset.Iic k → α) (i : Finset.Iic k) :
    0 ≤ selectionProb J k u i := by
  unfold selectionProb
  dsimp only
  split_ifs
  · positivity
  · refine div_nonneg (pow_nonneg (le_max_right _ _) _) ?_
    exact Finset.sum_nonneg (fun _ _ ↦ pow_nonneg (le_max_right _ _) _)

/-- The reference-point selection probabilities `selectionProb J k u i` sum to `1` over
`Finset.Iic k`. -/
theorem sum_selectionProb_eq_one {α : Type*} (J : α → ℝ) (k : ℕ)
    (u : Finset.Iic k → α) :
    ∑ i : Finset.Iic k, selectionProb J k u i = 1 := by
  unfold selectionProb
  dsimp only
  by_cases htot : (∑ j : Finset.Iic k, selectionRawWeight J k u j) = 0
  · simp only [htot, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Nat.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)
  · simp only [htot, ↓reduceIte, ← Finset.sum_div]
    exact div_self htot

/-- When `J (u j) > 0` for all `j : Finset.Iic k`, `selectionProb` reduces to the exact fitness
power ratio `J (u i) ^ (k + 1) / ∑ j, J (u j) ^ (k + 1)`. -/
theorem selectionProb_eq_div_of_pos {α : Type*} {J : α → ℝ} {k : ℕ}
    {u : Finset.Iic k → α} (hJ_pos : ∀ j : Finset.Iic k, 0 < J (u j)) (i : Finset.Iic k) :
    selectionProb J k u i =
      J (u i) ^ (k + 1) / ∑ j : Finset.Iic k, J (u j) ^ (k + 1) := by
  have hraw : ∀ j : Finset.Iic k, selectionRawWeight J k u j = J (u j) ^ (k + 1) := fun j ↦ by
    simp [selectionRawWeight, max_eq_left (hJ_pos j).le]
  have htot_pos : 0 < ∑ j : Finset.Iic k, J (u j) ^ (k + 1) := by
    let i₀ : Finset.Iic k := ⟨0, Finset.mem_Iic.mpr (Nat.zero_le k)⟩
    refine Finset.sum_pos' (fun j _ ↦ pow_nonneg (hJ_pos j).le _) ?_
    exact ⟨i₀, Finset.mem_univ i₀, pow_pos (hJ_pos i₀) _⟩
  unfold selectionProb
  simp_rw [hraw]
  exact ite_eq_right htot_pos.ne'

/-- Measurability of `u ↦ selectionProb J k u i` when `J : α → ℝ` is measurable. -/
theorem measurable_selectionProb {α : Type*} [MeasurableSpace α] {J : α → ℝ}
    (hJ_meas : Measurable J) (k : ℕ) (i : Finset.Iic k) :
    Measurable (fun u : Finset.Iic k → α ↦ selectionProb J k u i) := by
  have hraw : ∀ j : Finset.Iic k,
      Measurable (fun u : Finset.Iic k → α ↦ selectionRawWeight J k u j) := fun j ↦
    ((hJ_meas.comp (measurable_pi_apply j)).max measurable_const).pow_const (k + 1)
  have htot : Measurable
      (fun u : Finset.Iic k → α ↦ ∑ j : Finset.Iic k, selectionRawWeight J k u j) :=
    Finset.measurable_sum Finset.univ (fun j _ ↦ hraw j)
  have hset : MeasurableSet
      {u : Finset.Iic k → α | (∑ j : Finset.Iic k, selectionRawWeight J k u j) = 0} :=
    measurableSet_eq_fun htot measurable_const
  exact Measurable.ite hset measurable_const ((hraw i).div htot)

/-- One-step transition kernel of the simplified finite-box Cauchy SoFA algorithm at step `k`:
selects reference point `u i` (`i : Finset.Iic k`) with probability `selectionProb J k u i` and
draws the next iterate from `cauchyBoxMeasure a b (ε (k + 1)) (u i)`. -/
noncomputable def simplifiedSoFAStepKernel {n : ℕ}
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (a b : Fin n → ℝ) (hab : ∀ j, a j < b j)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (k : ℕ) :
    Kernel (Finset.Iic k → Fin n → ℝ) (Fin n → ℝ) where
  toFun u :=
    ∑ i : Finset.Iic k,
      ENNReal.ofReal (selectionProb J k u i) • cauchyBoxMeasure a b (ε (k + 1)) (u i)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs ↦ ?_)
    have hbox := measurable_cauchyBoxMeasure hab (hε (k + 1))
    simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
    refine Finset.measurable_sum Finset.univ (fun i _ ↦ ?_)
    exact (measurable_selectionProb hJ_meas k i).ennreal_ofReal.mul
      ((Measure.measurable_coe hs).comp (hbox.comp (measurable_pi_apply i)))

@[simp]
theorem simplifiedSoFAStepKernel_apply {n : ℕ}
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (a b : Fin n → ℝ) (hab : ∀ j, a j < b j)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (k : ℕ)
    (u : Finset.Iic k → Fin n → ℝ) :
    simplifiedSoFAStepKernel J hJ_meas a b hab ε hε k u =
      ∑ i : Finset.Iic k,
        ENNReal.ofReal (selectionProb J k u i) • cauchyBoxMeasure a b (ε (k + 1)) (u i) :=
  rfl

/-- Total-probability mixture formula for `simplifiedSoFAStepKernel` when all evaluated fitnesses
are strictly positive. -/
theorem simplifiedSoFAStepKernel_apply_of_pos {n : ℕ}
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (a b : Fin n → ℝ) (hab : ∀ j, a j < b j)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (k : ℕ)
    {u : Finset.Iic k → Fin n → ℝ} (hJ_pos : ∀ j : Finset.Iic k, 0 < J (u j)) :
    simplifiedSoFAStepKernel J hJ_meas a b hab ε hε k u =
      ∑ i : Finset.Iic k,
        ENNReal.ofReal (J (u i) ^ (k + 1) / ∑ j : Finset.Iic k, J (u j) ^ (k + 1)) •
          cauchyBoxMeasure a b (ε (k + 1)) (u i) := by
  rw [simplifiedSoFAStepKernel_apply]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [selectionProb_eq_div_of_pos hJ_pos i]

/-- `simplifiedSoFAStepKernel` is a Markov kernel for every step `k : ℕ`. -/
instance isMarkovKernel_simplifiedSoFAStepKernel {n : ℕ}
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (a b : Fin n → ℝ) (hab : ∀ j, a j < b j)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (k : ℕ) :
    IsMarkovKernel (simplifiedSoFAStepKernel J hJ_meas a b hab ε hε k) where
  isProbabilityMeasure u := by
    refine ⟨?_⟩
    have hprob : ∀ i : Finset.Iic k, cauchyBoxMeasure a b (ε (k + 1)) (u i) Set.univ = 1 :=
      fun i ↦ (isProbabilityMeasure_cauchyBoxMeasure hab (hε (k + 1)) (u i)).measure_univ
    rw [simplifiedSoFAStepKernel_apply, _root_.sum_apply]
    simp only [smul_apply, smul_eq_mul, hprob, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ selectionProb_nonneg J k u i),
      sum_selectionProb_eq_one, ENNReal.ofReal_one]

/-- Every transition step of `simplifiedSoFAStepKernel` assigns zero mass outside the rectangular
box `Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j))`. -/
theorem simplifiedSoFAStepKernel_compl_box_eq_zero {n : ℕ}
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (a b : Fin n → ℝ) (hab : ∀ j, a j < b j)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (k : ℕ)
    (u : Finset.Iic k → Fin n → ℝ) :
    simplifiedSoFAStepKernel J hJ_meas a b hab ε hε k u
        (Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j)))ᶜ = 0 := by
  rw [simplifiedSoFAStepKernel_apply, _root_.sum_apply]
  refine Finset.sum_eq_zero (fun i _ ↦ ?_)
  simp [cauchyBoxMeasure_compl_box_eq_zero hab (hε (k + 1)) (u i)]

/-- Infinite-horizon trajectory law on `ℕ → Fin n → ℝ` of the simplified Cauchy-density SoFA
algorithm started from initial distribution `μ₀`, constructed via Ionescu–Tulcea's theorem. -/
noncomputable def simplifiedSoFALaw {n : ℕ}
    (μ₀ : Measure (Fin n → ℝ))
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (a b : Fin n → ℝ) (hab : ∀ j, a j < b j)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) :
    Measure (ℕ → Fin n → ℝ) :=
  Kernel.trajMeasure (X := fun _ ↦ Fin n → ℝ) μ₀
    (simplifiedSoFAStepKernel J hJ_meas a b hab ε hε)

/-- Unfolding lemma for `simplifiedSoFALaw`. -/
theorem simplifiedSoFALaw_def {n : ℕ}
    (μ₀ : Measure (Fin n → ℝ))
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (a b : Fin n → ℝ) (hab : ∀ j, a j < b j)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) :
    simplifiedSoFALaw μ₀ J hJ_meas a b hab ε hε =
      Kernel.trajMeasure (X := fun _ ↦ Fin n → ℝ) μ₀
        (simplifiedSoFAStepKernel J hJ_meas a b hab ε hε) :=
  rfl

/-- Whenever the initial distribution `μ₀` is a probability measure, `simplifiedSoFALaw` is a
probability measure on the trajectory space `ℕ → Fin n → ℝ`. -/
instance isProbabilityMeasure_simplifiedSoFALaw {n : ℕ}
    (μ₀ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ₀]
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (a b : Fin n → ℝ) (hab : ∀ j, a j < b j)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) :
    IsProbabilityMeasure (simplifiedSoFALaw μ₀ J hJ_meas a b hab ε hε) := by
  rw [simplifiedSoFALaw_def]
  infer_instance

/-- Uniform probability measure on `(lo, hi]` used for initializing a coordinate inside a box. -/
noncomputable def uniformCoordMeasure (lo hi : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (hi - lo))⁻¹ • (volume : Measure ℝ).restrict (Set.Ioc lo hi)

/-- For `lo < hi`, `uniformCoordMeasure lo hi` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformCoordMeasure {lo hi : ℝ} (hlh : lo < hi) :
    IsProbabilityMeasure (uniformCoordMeasure lo hi) := by
  refine ⟨?_⟩
  rw [uniformCoordMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul]
  have hpos : 0 < hi - lo := sub_pos.mpr hlh
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

/-- Uniform product probability measure on the rectangular box `∏ j, (a j, b j]`. -/
noncomputable def uniformBoxMeasure {n : ℕ} (a b : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun j ↦ uniformCoordMeasure (a j) (b j))

/-- For `∀ j, a j < b j`, `uniformBoxMeasure a b` is a probability measure on `Fin n → ℝ`. -/
theorem isProbabilityMeasure_uniformBoxMeasure {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ j, a j < b j) :
    IsProbabilityMeasure (uniformBoxMeasure a b) := by
  let _ : ∀ j : Fin n, IsProbabilityMeasure (uniformCoordMeasure (a j) (b j)) :=
    fun j ↦ isProbabilityMeasure_uniformCoordMeasure (hab j)
  rw [uniformBoxMeasure]
  infer_instance

/-- `uniformBoxMeasure a b` assigns zero mass outside `Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j))`
when `∀ j, a j < b j`. -/
theorem uniformBoxMeasure_compl_box_eq_zero {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ j, a j < b j) :
    uniformBoxMeasure a b (Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j)))ᶜ = 0 := by
  let _ : ∀ j : Fin n, IsProbabilityMeasure (uniformCoordMeasure (a j) (b j)) :=
    fun j ↦ isProbabilityMeasure_uniformCoordMeasure (hab j)
  let _ : IsProbabilityMeasure (uniformBoxMeasure a b) :=
    isProbabilityMeasure_uniformBoxMeasure hab
  have hmeas : MeasurableSet (Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j))) :=
    MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc)
  rw [prob_compl_eq_one_sub hmeas, uniformBoxMeasure, Measure.pi_pi]
  have h1 : (∏ j : Fin n, uniformCoordMeasure (a j) (b j) (Set.Ioc (a j) (b j))) = 1 := by
    refine Finset.prod_eq_one (fun j _ ↦ ?_)
    rw [uniformCoordMeasure, smul_apply, Measure.restrict_apply_self, Real.volume_Ioc, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab j))).ne'
      ENNReal.ofReal_ne_top
  rw [h1, tsub_self]

/-- Canonical trajectory law of the simplified Cauchy SoFA algorithm initialized from the uniform
distribution `uniformBoxMeasure a b` on the feasible box. -/
noncomputable def simplifiedSoFAUniformLaw {n : ℕ}
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (a b : Fin n → ℝ) (hab : ∀ j, a j < b j)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) :
    Measure (ℕ → Fin n → ℝ) :=
  simplifiedSoFALaw (uniformBoxMeasure a b) J hJ_meas a b hab ε hε

/-- `simplifiedSoFAUniformLaw` is unconditionally a probability measure on `ℕ → Fin n → ℝ`. -/
instance isProbabilityMeasure_simplifiedSoFAUniformLaw {n : ℕ}
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (a b : Fin n → ℝ) (hab : ∀ j, a j < b j)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) :
    IsProbabilityMeasure (simplifiedSoFAUniformLaw J hJ_meas a b hab ε hε) := by
  let _ : IsProbabilityMeasure (uniformBoxMeasure a b) :=
    isProbabilityMeasure_uniformBoxMeasure hab
  rw [simplifiedSoFAUniformLaw]
  infer_instance

/-- Under `simplifiedSoFALaw`, every positive-step iterate `ω (k + 1)` almost surely lies in the
feasible box `Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j))`. -/
theorem ae_mem_box_succ_simplifiedSoFALaw {n : ℕ}
    (μ₀ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ₀]
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (a b : Fin n → ℝ) (hab : ∀ j, a j < b j)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) :
    ∀ᵐ ω ∂(simplifiedSoFALaw μ₀ J hJ_meas a b hab ε hε),
      ∀ k : ℕ, ω (k + 1) ∈ Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j)) := by
  rw [ae_all_iff]
  intro k
  let B : Set (Fin n → ℝ) := Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j))
  have hB : MeasurableSet B := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc)
  let κ := simplifiedSoFAStepKernel J hJ_meas a b hab ε hε
  let P := simplifiedSoFALaw μ₀ J hJ_meas a b hab ε hε
  rw [ae_iff]
  change P ((fun ω : ℕ → Fin n → ℝ ↦ ω (k + 1)) ⁻¹' Bᶜ) = 0
  have hmap : P.map (fun ω : ℕ → Fin n → ℝ ↦ ω (k + 1)) =
      (κ k) ∘ₘ (P.map (Preorder.frestrictLe k)) := by
    have hcp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ Fin n → ℝ) (μ₀ := μ₀) (κ := κ) (a := k)
    have hsnd := congrArg Measure.snd hcp
    rw [Measure.snd_compProd, Measure.snd,
      Measure.map_map measurable_snd (by fun_prop)] at hsnd
    exact hsnd.symm
  rw [← Measure.map_apply (measurable_pi_apply (k + 1)) hB.compl, hmap,
    Measure.bind_apply hB.compl (Kernel.measurable _).aemeasurable]
  dsimp only [κ, B]
  simp only [simplifiedSoFAStepKernel_compl_box_eq_zero, lintegral_zero]

/-- Under `simplifiedSoFAUniformLaw`, every iterate `ω k` (`k : ℕ`, including `k = 0`) almost
surely lies in the feasible box `Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j))`, establishing zero
unfeasible iterations for the simplified Cauchy SoFA algorithm. -/
theorem ae_mem_box_simplifiedSoFAUniformLaw {n : ℕ}
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (a b : Fin n → ℝ) (hab : ∀ j, a j < b j)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) :
    ∀ᵐ ω ∂(simplifiedSoFAUniformLaw J hJ_meas a b hab ε hε),
      ∀ k : ℕ, ω k ∈ Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j)) := by
  let _ : IsProbabilityMeasure (uniformBoxMeasure a b) :=
    isProbabilityMeasure_uniformBoxMeasure hab
  let B : Set (Fin n → ℝ) := Set.univ.pi (fun j ↦ Set.Ioc (a j) (b j))
  have hB : MeasurableSet B := MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioc)
  let κ := simplifiedSoFAStepKernel J hJ_meas a b hab ε hε
  let P := simplifiedSoFAUniformLaw J hJ_meas a b hab ε hε
  have h0 : ∀ᵐ ω ∂P, ω 0 ∈ B := by
    rw [ae_iff]
    change P ((fun ω : ℕ → Fin n → ℝ ↦ ω 0) ⁻¹' Bᶜ) = 0
    have hmap0 : P.map (fun ω : ℕ → Fin n → ℝ ↦ ω 0) = uniformBoxMeasure a b := by
      let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Fin n → ℝ)
      have heval : (fun ω : ℕ → Fin n → ℝ ↦ ω 0) =
          e ∘ Preorder.frestrictLe (π := fun _ ↦ Fin n → ℝ) 0 := by
        ext ω
        rfl
      rw [heval, ← Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0)]
      change ((Kernel.traj (X := fun _ ↦ Fin n → ℝ) κ 0 ∘ₘ
          ((uniformBoxMeasure a b).map e.symm)).map
          (Preorder.frestrictLe (π := fun _ ↦ Fin n → ℝ) 0)).map e = uniformBoxMeasure a b
      rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe_of_le (le_rfl : 0 ≤ 0)]
      have hid : Preorder.frestrictLe₂ (π := fun _ ↦ Fin n → ℝ) (le_rfl : 0 ≤ 0) = id := by
        ext x i
        rfl
      rw [Measure.deterministic_comp_eq_map, hid, Measure.map_id, MeasurableEquiv.map_map_symm]
    rw [← Measure.map_apply (measurable_pi_apply 0) hB.compl, hmap0]
    exact uniformBoxMeasure_compl_box_eq_zero hab
  filter_upwards [h0, ae_mem_box_succ_simplifiedSoFALaw (uniformBoxMeasure a b) J hJ_meas a b hab
    ε hε] with ω hω0 hωsucc k
  rcases k with _ | k
  · exact hω0
  · exact hωsucc k

/-- Fast power-exponential dispersion schedule `ε(k) = (k + 1) ^ (-(a + b * k))` indexed from
`k = 0` so that the base `(k : ℝ) + 1` is strictly positive for all `k : ℕ`. -/
noncomputable def fastSchedule (a b : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ (-(a + b * k))

/-- Unfolding lemma for `fastSchedule`. -/
theorem fastSchedule_def (a b : ℝ) (k : ℕ) :
    fastSchedule a b k = ((k : ℝ) + 1) ^ (-(a + b * k)) :=
  rfl

/-- Strict positivity of `fastSchedule a b k` for all `k : ℕ` and parameters `a b : ℝ`. -/
theorem fastSchedule_pos (a b : ℝ) (k : ℕ) : 0 < fastSchedule a b k :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Under the fast dispersion schedule `fastSchedule a b`, every iterate of the simplified Cauchy
SoFA algorithm initialized uniformly on `(lo, hi]` almost surely lies in the closed feasible box
`Set.univ.pi (fun j ↦ Set.Icc (lo j) (hi j))`. -/
theorem simplifiedSoFAUniformLaw_fastSchedule_feasible {n : ℕ}
    (J : (Fin n → ℝ) → ℝ) (hJ_meas : Measurable J)
    (lo hi : Fin n → ℝ) (hlh : ∀ j, lo j < hi j) (a b : ℝ) :
    ∀ᵐ ω ∂(simplifiedSoFAUniformLaw J hJ_meas lo hi hlh (fastSchedule a b)
        (fastSchedule_pos a b)),
      ∀ k : ℕ, ω k ∈ Set.univ.pi (fun j ↦ Set.Icc (lo j) (hi j)) := by
  filter_upwards [ae_mem_box_simplifiedSoFAUniformLaw J hJ_meas lo hi hlh
    (fastSchedule a b) (fastSchedule_pos a b)] with ω hω k j hj
  exact Set.Ioc_subset_Icc_self (hω k j hj)

end Papers.arxiv_2101_01485
