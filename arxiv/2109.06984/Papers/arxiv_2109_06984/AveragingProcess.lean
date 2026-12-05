module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Ben-Naim, P. L. Krapivsky, "Monotonicity
   in the averaging process", arXiv:2109.06984 (v1), https://arxiv.org/abs/2109.06984, DOI:
   https://doi.org/10.1088/1751-8121/ac354f. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Pairwise Averaging Process and Nonlinear Kinetic Rate Equations

This module formalizes the pairwise averaging and partial averaging rules, trajectory
monotonicity, nonlinear kinetic collision operators, symmetry invariances, moment conservation
laws, and exponential second-moment decay from Section 1, Section 2, and Appendix A of
E. Ben-Naim and P. L. Krapivsky, *Monotonicity in the averaging process* (`arXiv:2109.06984v1`).

## Main declarations

- `Papers.arxiv_2109_06984.partialPairStep`: pairwise partial compromise map
  `(v₁, v₂) ↦ (p v₁ + q v₂, q v₁ + p v₂)` with `q = 1 - p`.
- `Papers.arxiv_2109_06984.pairStep`: symmetric pairwise averaging map
  `(v₁, v₂) ↦ ((v₁ + v₂) / 2, (v₁ + v₂) / 2)`.
- `Papers.arxiv_2109_06984.agentPairUpdate`: discrete `N`-agent pairwise partial averaging step.
- `Papers.arxiv_2109_06984.IsMonotonicAgent`: predicate that an agent trajectory is antitone up
  to time `t`.
- `Papers.arxiv_2109_06984.partialCollisionOp` and `Papers.arxiv_2109_06984.collisionOp`:
  nonlinear kinetic rate operators governing the opinion density `F(v, t)`.
- `Papers.arxiv_2109_06984.integral_partialCollisionOp_eq_zero`,
  `Papers.arxiv_2109_06984.integral_mul_partialCollisionOp_eq_zero`, and
  `Papers.arxiv_2109_06984.integral_sq_mul_partialCollisionOp_eq`: conservation of total mass
  and mean opinion, and exact `-2 p (1 - p)` dissipation rate of the second moment.
- `Papers.arxiv_2109_06984.second_moment_decay_partial` and
  `Papers.arxiv_2109_06984.second_moment_decay`: exponential decay `⟨v²(t)⟩ = ⟨v²(0)⟩ e^{-2pqt}`
  and `⟨v²(t)⟩ = e^{-t/2}`.

## Source correspondence

- `\eqref{averaging}` (`monotonicity.tex:40`): `pairStep`.
- `\eqref{partial}` (`monotonicity.tex:602`): `partialPairStep`.
- `\eqref{Fvt-eq}` (`monotonicity.tex:117`): `collisionOp`.
- `\eqref{Fvt-eq-p}` (`monotonicity.tex:614`): `partialCollisionOp`.
- `\eqref{M2}` (`monotonicity.tex:146`): `second_moment_decay`, `second_moment_decay_partial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06984

open MeasureTheory

/-! ### Pairwise and N-agent Averaging Rules -/

/-- Pairwise partial averaging interaction `(v₁, v₂) ↦ (p v₁ + q v₂, q v₁ + p v₂)` where
`q = 1 - p` (`\eqref{partial}`). -/
@[expose] noncomputable def partialPairStep (p v₁ v₂ : ℝ) : ℝ × ℝ :=
  (p * v₁ + (1 - p) * v₂, (1 - p) * v₁ + p * v₂)

/-- Pure pairwise averaging interaction `(v₁, v₂) ↦ ((v₁ + v₂) / 2, (v₁ + v₂) / 2)`
(`\eqref{averaging}`). -/
@[expose] noncomputable def pairStep (v₁ v₂ : ℝ) : ℝ × ℝ :=
  ((v₁ + v₂) / 2, (v₁ + v₂) / 2)

@[simp]
theorem partialPairStep_apply (p v₁ v₂ : ℝ) :
    partialPairStep p v₁ v₂ = (p * v₁ + (1 - p) * v₂, (1 - p) * v₁ + p * v₂) :=
  rfl

@[simp]
theorem pairStep_apply (v₁ v₂ : ℝ) :
    pairStep v₁ v₂ = ((v₁ + v₂) / 2, (v₁ + v₂) / 2) :=
  rfl

/-- At `p = 1/2`, pairwise partial compromise specializes to `pairStep`. -/
theorem partialPairStep_half (v₁ v₂ : ℝ) :
    partialPairStep (1 / 2) v₁ v₂ = pairStep v₁ v₂ := by
  ext <;> simp [partialPairStep, pairStep] <;> ring

/-- Pairwise partial averaging conserves the sum of the two opinions. -/
theorem partialPairStep_sum (p v₁ v₂ : ℝ) :
    (partialPairStep p v₁ v₂).1 + (partialPairStep p v₁ v₂).2 = v₁ + v₂ := by
  simp only [partialPairStep_apply]
  ring

/-- Pure pairwise averaging conserves the sum of the two opinions. -/
theorem pairStep_sum (v₁ v₂ : ℝ) :
    (pairStep v₁ v₂).1 + (pairStep v₁ v₂).2 = v₁ + v₂ := by
  simp only [pairStep_apply]
  ring

/-- Pairwise partial averaging contracts the opinion difference by `|p - q| = |2 p - 1|`. -/
theorem partialPairStep_diff (p v₁ v₂ : ℝ) :
    (partialPairStep p v₁ v₂).1 - (partialPairStep p v₁ v₂).2 =
      (p - (1 - p)) * (v₁ - v₂) := by
  simp only [partialPairStep_apply]
  ring

/-- Exact pairwise energy identity under partial averaging. -/
theorem partialPairStep_sq_sum (p v₁ v₂ : ℝ) :
    (partialPairStep p v₁ v₂).1 ^ 2 + (partialPairStep p v₁ v₂).2 ^ 2 =
      v₁ ^ 2 + v₂ ^ 2 - 2 * p * (1 - p) * (v₁ - v₂) ^ 2 := by
  simp only [partialPairStep_apply]
  ring

/-- Exact pairwise energy identity under pure averaging. -/
theorem pairStep_sq_sum (v₁ v₂ : ℝ) :
    (pairStep v₁ v₂).1 ^ 2 + (pairStep v₁ v₂).2 ^ 2 =
      v₁ ^ 2 + v₂ ^ 2 - (v₁ - v₂) ^ 2 / 2 := by
  simp only [pairStep_apply]
  ring

/-- Translation equivariance of pairwise partial averaging. -/
theorem partialPairStep_translate (p c v₁ v₂ : ℝ) :
    partialPairStep p (v₁ + c) (v₂ + c) =
      ((partialPairStep p v₁ v₂).1 + c, (partialPairStep p v₁ v₂).2 + c) := by
  ext <;> simp only [partialPairStep_apply] <;> ring

/-- Dilation equivariance of pairwise partial averaging. -/
theorem partialPairStep_dilate (p s v₁ v₂ : ℝ) :
    partialPairStep p (s * v₁) (s * v₂) =
      (s * (partialPairStep p v₁ v₂).1, s * (partialPairStep p v₁ v₂).2) := by
  ext <;> simp only [partialPairStep_apply] <;> ring

/-- Under pure averaging, an agent's opinion decreases if and only if its interaction partner
has a smaller or equal opinion. -/
theorem pairStep_fst_le_iff (v₁ v₂ : ℝ) :
    (pairStep v₁ v₂).1 ≤ v₁ ↔ v₂ ≤ v₁ := by
  simp only [pairStep_apply]
  constructor <;> intro h <;> linarith

/-- Under pure averaging, an agent's opinion strictly decreases if and only if its interaction
partner has a strictly smaller opinion. -/
theorem pairStep_fst_lt_iff (v₁ v₂ : ℝ) :
    (pairStep v₁ v₂).1 < v₁ ↔ v₂ < v₁ := by
  simp only [pairStep_apply]
  constructor <;> intro h <;> linarith

/-- Discrete `N`-agent update replacing opinions of distinct agents `i` and `j` by their partial
average (`\eqref{partial}`). -/
@[expose] noncomputable def agentPairUpdate {N : ℕ} (p : ℝ) (v : Fin N → ℝ) (i j : Fin N) :
    Fin N → ℝ :=
  fun k ↦ if k = i then (partialPairStep p (v i) (v j)).1
    else if k = j then (partialPairStep p (v i) (v j)).2
    else v k

theorem agentPairUpdate_apply {N : ℕ} (p : ℝ) (v : Fin N → ℝ) (i j k : Fin N) :
    agentPairUpdate p v i j k =
      if k = i then (partialPairStep p (v i) (v j)).1
      else if k = j then (partialPairStep p (v i) (v j)).2
      else v k :=
  rfl

/-- Discrete `N`-agent partial averaging conserves the total opinion across all agents. -/
theorem sum_agentPairUpdate {N : ℕ} (p : ℝ) (v : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∑ k : Fin N, agentPairUpdate p v i j k = ∑ k : Fin N, v k := by
  classical
  have hsum : ∑ k : Fin N, (agentPairUpdate p v i j k - v k) = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, (agentPairUpdate p v i j k - v k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_erase] at hk
      simp [agentPairUpdate, hk.1, hk.2.1]
    rw [hrest, add_zero]
    have h1 : agentPairUpdate p v i j i - v i = (partialPairStep p (v i) (v j)).1 - v i := by
      simp [agentPairUpdate]
    have h2 : agentPairUpdate p v i j j - v j = (partialPairStep p (v i) (v j)).2 - v j := by
      simp [agentPairUpdate, hij.symm]
    rw [h1, h2]
    linarith [partialPairStep_sum p (v i) (v j)]
  simpa [Finset.sum_sub_distrib, sub_eq_zero] using hsum

/-- Discrete `N`-agent partial averaging dissipates the sum of squared opinions by
`2 p (1 - p) (v i - v j)²`. -/
theorem sum_sq_agentPairUpdate {N : ℕ} (p : ℝ) (v : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    ∑ k : Fin N, agentPairUpdate p v i j k ^ 2 =
      (∑ k : Fin N, v k ^ 2) - 2 * p * (1 - p) * (v i - v j) ^ 2 := by
  classical
  have hsum : ∑ k : Fin N, (agentPairUpdate p v i j k ^ 2 - v k ^ 2) =
      -2 * p * (1 - p) * (v i - v j) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i) _ hj_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
        (agentPairUpdate p v i j k ^ 2 - v k ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_erase] at hk
      simp [agentPairUpdate, hk.1, hk.2.1]
    rw [hrest, add_zero]
    have h1 : agentPairUpdate p v i j i ^ 2 - v i ^ 2 =
        (partialPairStep p (v i) (v j)).1 ^ 2 - v i ^ 2 := by
      simp [agentPairUpdate]
    have h2 : agentPairUpdate p v i j j ^ 2 - v j ^ 2 =
        (partialPairStep p (v i) (v j)).2 ^ 2 - v j ^ 2 := by
      simp [agentPairUpdate, hij.symm]
    rw [h1, h2]
    linarith [partialPairStep_sq_sum p (v i) (v j)]
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at hsum
  linarith

/-- An agent trajectory `v : ℝ → ℝ` is monotonically decreasing up to time `t` if
`v(t₁) ≥ v(t₂)` for all `t₁ ≤ t₂ ≤ t`. -/
@[expose] def IsMonotonicAgent (v : ℝ → ℝ) (t : ℝ) : Prop :=
  AntitoneOn v (Set.Iic t)

@[simp]
theorem isMonotonicAgent_iff (v : ℝ → ℝ) (t : ℝ) :
    IsMonotonicAgent v t ↔ ∀ ⦃t₁ : ℝ⦄, t₁ ≤ t → ∀ ⦃t₂ : ℝ⦄, t₂ ≤ t → t₁ ≤ t₂ → v t₂ ≤ v t₁ :=
  Iff.rfl

/-- Monotonicity up to time `t` persists backward to any earlier time `s ≤ t`. -/
theorem IsMonotonicAgent.mono_time {v : ℝ → ℝ} {s t : ℝ} (hv : IsMonotonicAgent v t)
    (hst : s ≤ t) : IsMonotonicAgent v s :=
  hv.mono (Set.Iic_subset_Iic.mpr hst)

/-! ### Nonlinear Kinetic Rate Operators -/

/-- Gain term `(1 / q) ∫_{-∞}^∞ du f(u) f((v - p u) / q)` with `q = 1 - p` in the partial
averaging kinetic equation (`\eqref{Fvt-eq-p}`). -/
@[expose] noncomputable def partialCollisionGain (p : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1 / (1 - p)) * ∫ u : ℝ, f u * f ((v - p * u) / (1 - p))

/-- Right-hand side `(1 / q) ∫ du f(u) f((v - p u) / q) - f(v)` of the nonlinear rate
equation for partial averaging (`\eqref{Fvt-eq-p}`). -/
@[expose] noncomputable def partialCollisionOp (p : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  partialCollisionGain p f v - f v

/-- Gain term `2 ∫_{-∞}^∞ du f(u) f(2v - u)` of the pure averaging kinetic equation
(`\eqref{Fvt-eq}`). -/
@[expose] noncomputable def collisionGain (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  2 * ∫ u : ℝ, f u * f (2 * v - u)

/-- Right-hand side `2 ∫ du f(u) f(2v - u) - f(v)` of the nonlinear rate equation for pure
averaging (`\eqref{Fvt-eq}`). -/
@[expose] noncomputable def collisionOp (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  collisionGain f v - f v

theorem partialCollisionGain_def (p : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    partialCollisionGain p f v = (1 / (1 - p)) * ∫ u : ℝ, f u * f ((v - p * u) / (1 - p)) :=
  rfl

theorem partialCollisionOp_def (p : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    partialCollisionOp p f v = partialCollisionGain p f v - f v :=
  rfl

theorem collisionGain_def (f : ℝ → ℝ) (v : ℝ) :
    collisionGain f v = 2 * ∫ u : ℝ, f u * f (2 * v - u) :=
  rfl

theorem collisionOp_def (f : ℝ → ℝ) (v : ℝ) :
    collisionOp f v = collisionGain f v - f v :=
  rfl

/-- At `p = 1/2`, the partial averaging gain term specializes to `collisionGain`. -/
theorem partialCollisionGain_half (f : ℝ → ℝ) (v : ℝ) :
    partialCollisionGain (1 / 2) f v = collisionGain f v := by
  simp only [partialCollisionGain_def, collisionGain_def]
  have h1 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [h1]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  congr 1
  have h2 : (v - 1 / 2 * u) / (1 - 1 / 2) = 2 * v - u := by ring
  rw [h2]

/-- At `p = 1/2`, the partial averaging collision operator specializes to `collisionOp`. -/
theorem partialCollisionOp_half (f : ℝ → ℝ) (v : ℝ) :
    partialCollisionOp (1 / 2) f v = collisionOp f v := by
  rw [partialCollisionOp_def, collisionOp_def, partialCollisionGain_half]

/-! ### Symmetries: Translation, Dilation, and Parity -/

/-- Translation invariance of the partial averaging collision operator (`v ↦ v + c`) for
`p ≠ 1`. -/
theorem partialCollisionOp_translate {p : ℝ} (hp : p ≠ 1) (c : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    partialCollisionOp p (fun x ↦ f (x - c)) v = partialCollisionOp p f (v - c) := by
  have hq : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  simp only [partialCollisionOp_def, partialCollisionGain_def]
  congr 1
  congr 1
  have hsub :
      (∫ u : ℝ, f (u - c) * f ((v - p * u) / (1 - p) - c)) =
        ∫ u : ℝ, f u * f ((v - p * (u + c)) / (1 - p) - c) := by
    simpa using (integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ ↦ f u * f ((v - p * (u + c)) / (1 - p) - c)) c)
  rw [hsub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  congr 1
  have harg : (v - p * (u + c)) / (1 - p) - c = (v - c - p * u) / (1 - p) := by
    field_simp [hq]
    ring
  rw [harg]

/-- Dilation invariance of the partial averaging collision operator
(`f ↦ s⁻¹ f(· / s)` for `0 < s`). -/
theorem partialCollisionOp_dilate (p : ℝ) {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) (v : ℝ) :
    partialCollisionOp p (fun x ↦ s⁻¹ * f (x / s)) v =
      s⁻¹ * partialCollisionOp p f (v / s) := by
  have hmul :
      (∫ u : ℝ, (s⁻¹ * f (u / s)) * (s⁻¹ * f (((v - p * u) / (1 - p)) / s))) =
        s * ∫ u : ℝ, (s⁻¹ * f u) * (s⁻¹ * f (((v - p * (s * u)) / (1 - p)) / s)) := by
    have hcomp := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ (s⁻¹ * f (u / s)) * (s⁻¹ * f (((v - p * u) / (1 - p)) / s))) s
    have hcancel :
        (∫ x : ℝ, (s⁻¹ * f (s * x / s)) * (s⁻¹ * f (((v - p * (s * x)) / (1 - p)) / s))) =
          ∫ u : ℝ, (s⁻¹ * f u) * (s⁻¹ * f (((v - p * (s * u)) / (1 - p)) / s)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [mul_div_cancel_left₀ u hs.ne']
    rw [hcancel] at hcomp
    calc
      (∫ u : ℝ, (s⁻¹ * f (u / s)) * (s⁻¹ * f (((v - p * u) / (1 - p)) / s))) =
          s * (|s⁻¹| * ∫ u : ℝ, (s⁻¹ * f (u / s)) * (s⁻¹ * f (((v - p * u) / (1 - p)) / s))) := by
        rw [abs_inv, abs_of_pos hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
      _ = s * (|s⁻¹| • ∫ u : ℝ, (s⁻¹ * f (u / s)) * (s⁻¹ * f (((v - p * u) / (1 - p)) / s))) := by
        rw [smul_eq_mul]
      _ = s * ∫ u : ℝ, (s⁻¹ * f u) * (s⁻¹ * f (((v - p * (s * u)) / (1 - p)) / s)) := by
        rw [← hcomp]
  have hpull :
      (∫ u : ℝ, (s⁻¹ * f u) * (s⁻¹ * f (((v - p * (s * u)) / (1 - p)) / s))) =
        (s⁻¹ * s⁻¹) * ∫ u : ℝ, f u * f (((v - p * (s * u)) / (1 - p)) / s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    ring
  have harg :
      (∫ u : ℝ, f u * f (((v - p * (s * u)) / (1 - p)) / s)) =
        ∫ u : ℝ, f u * f ((v / s - p * u) / (1 - p)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    congr 1
    have hdiv : ((v - p * (s * u)) / (1 - p)) / s = (v / s - p * u) / (1 - p) := by
      by_cases hq : 1 - p = 0
      · simp [hq]
      · field_simp [hs.ne', hq]
    rw [hdiv]
  have hs' : s * (s⁻¹ * s⁻¹) = s⁻¹ := by
    field_simp [hs.ne']
  calc
    partialCollisionOp p (fun x ↦ s⁻¹ * f (x / s)) v =
        1 / (1 - p) * (s * ((s⁻¹ * s⁻¹) * ∫ u : ℝ, f u * f ((v / s - p * u) / (1 - p)))) -
          s⁻¹ * f (v / s) := by
      simp only [partialCollisionOp_def, partialCollisionGain_def, hmul, hpull, harg]
    _ = (s * (s⁻¹ * s⁻¹)) * partialCollisionGain p f (v / s) - s⁻¹ * f (v / s) := by
      simp only [partialCollisionGain_def]
      ring
    _ = s⁻¹ * partialCollisionOp p f (v / s) := by
      rw [hs']
      simp only [partialCollisionOp_def]
      ring

/-- Parity covariance of the partial averaging collision operator (`v ↦ -v`). -/
theorem partialCollisionOp_neg (p : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    partialCollisionOp p (fun x ↦ f (-x)) v = partialCollisionOp p f (-v) := by
  simp only [partialCollisionOp_def, partialCollisionGain_def]
  congr 1
  congr 1
  have hrefl := Measure.integral_comp_mul_left
    (fun u : ℝ ↦ f u * f (-((v - p * (-u)) / (1 - p)))) (-1 : ℝ)
  have hnorm : |(-1 : ℝ)⁻¹| = 1 := by norm_num
  rw [hnorm, one_smul] at hrefl
  have hneg :
      (∫ u : ℝ, f (-u) * f (-((v - p * u) / (1 - p)))) =
        ∫ u : ℝ, f u * f (-((v - p * (-u)) / (1 - p))) := by
    rw [← hrefl]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    ring_nf
  rw [hneg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  congr 2
  ring

/-- Evenness of the opinion density is preserved by the partial averaging collision operator. -/
theorem partialCollisionOp_even (p : ℝ) {f : ℝ → ℝ} (heven : ∀ x : ℝ, f (-x) = f x) (v : ℝ) :
    partialCollisionOp p f (-v) = partialCollisionOp p f v := by
  have hfun : (fun x : ℝ ↦ f (-x)) = f := funext heven
  rw [← partialCollisionOp_neg, hfun]

/-! ### Moment Conservation and Second-Moment Exponential Decay -/

private lemma integrable_comp_affine_right {B : ℝ → ℝ} (hB : Integrable B)
    {p : ℝ} (hp : p < 1) (u : ℝ) :
    Integrable (fun v : ℝ ↦ B ((v - p * u) / (1 - p))) := by
  have hq : 0 < 1 - p := sub_pos.mpr hp
  have h1 : Integrable (fun y : ℝ ↦ B ((1 - p)⁻¹ * y)) :=
    hB.comp_mul_left' (inv_ne_zero hq.ne')
  have h2 : Integrable (fun v : ℝ ↦ B ((1 - p)⁻¹ * (v - p * u))) :=
    h1.comp_sub_right (p * u)
  refine h2.congr (Filter.Eventually.of_forall fun v ↦ ?_)
  simp [div_eq_inv_mul, mul_comm]

private lemma integral_comp_affine_right {B : ℝ → ℝ} {p : ℝ} (hp : p < 1) (u : ℝ) :
    (∫ v : ℝ, B ((v - p * u) / (1 - p))) = (1 - p) * ∫ w : ℝ, B w := by
  have hq : 0 < 1 - p := sub_pos.mpr hp
  have hshift :
      (∫ v : ℝ, B ((v - p * u) / (1 - p))) = ∫ y : ℝ, B ((1 - p)⁻¹ * y) := by
    have := integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ B ((1 - p)⁻¹ * y)) (p * u)
    simpa [div_eq_inv_mul, mul_comm] using this
  rw [hshift]
  have hscale := Measure.integral_comp_mul_left (fun y : ℝ ↦ B ((1 - p)⁻¹ * y)) (1 - p)
  have hcancel : (∫ w : ℝ, B ((1 - p)⁻¹ * ((1 - p) * w))) = ∫ w : ℝ, B w := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [inv_mul_cancel_left₀ hq.ne']
  rw [hcancel] at hscale
  calc
    (∫ y : ℝ, B ((1 - p)⁻¹ * y)) =
        (1 - p) * (|(1 - p)⁻¹| * ∫ y : ℝ, B ((1 - p)⁻¹ * y)) := by
      rw [abs_inv, abs_of_pos hq, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    _ = (1 - p) * (|(1 - p)⁻¹| • ∫ y : ℝ, B ((1 - p)⁻¹ * y)) := by
      rw [smul_eq_mul]
    _ = (1 - p) * ∫ w : ℝ, B w := by
      rw [← hscale]

private lemma quasiMeasurePreserving_affine_prod {p : ℝ} (hp : p < 1) :
    QuasiMeasurePreserving (fun a : ℝ × ℝ ↦ (a.2 - p * a.1) / (1 - p))
      (volume.prod volume) volume := by
  have hq : 0 < 1 - p := sub_pos.mpr hp
  by_cases hp0 : p = 0
  · subst hp0
    have hfun : (fun a : ℝ × ℝ ↦ (a.2 - 0 * a.1) / (1 - 0)) = Prod.snd := by
      ext a
      simp
    rw [hfun]
    exact Measure.quasiMeasurePreserving_snd
  · have h1 : QuasiMeasurePreserving (fun a : ℝ × ℝ ↦ (a.2, p * a.1))
        (volume.prod volume) (volume.prod volume) := by
      let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
        { toFun := fun a ↦ (p * a.1, a.2)
          invFun := fun a ↦ (p⁻¹ * a.1, a.2)
          left_inv := fun a ↦ Prod.ext (inv_mul_cancel_left₀ hp0 a.1) rfl
          right_inv := fun a ↦ Prod.ext (mul_inv_cancel_left₀ hp0 a.1) rfl
          map_add' := fun a b ↦ Prod.ext (mul_add p a.1 b.1) rfl
          map_smul' := fun r a ↦ Prod.ext (by simp [mul_left_comm]) rfl }
      have hdet : LinearMap.det e.toLinearMap ≠ 0 := by
        rw [← LinearEquiv.coe_det]
        exact Units.ne_zero _
      have hmap : (fun a : ℝ × ℝ ↦ (a.2, p * a.1)) = Prod.swap ∘ e := by
        ext a <;> simp [e]
      rw [hmap]
      exact (Measure.measurePreserving_swap).quasiMeasurePreserving.comp
        (Measure.LinearMap.quasiMeasurePreserving (volume.prod volume) e.toLinearMap hdet)
    have h2 : QuasiMeasurePreserving (fun b : ℝ × ℝ ↦ b.1 - b.2)
        (volume.prod volume) volume :=
      quasiMeasurePreserving_sub volume volume
    have h3 : QuasiMeasurePreserving (fun y : ℝ ↦ (1 - p)⁻¹ * y) volume volume :=
      Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hq.ne')
    have hcomp :
        (fun a : ℝ × ℝ ↦ (a.2 - p * a.1) / (1 - p)) =
          (fun y : ℝ ↦ (1 - p)⁻¹ * y) ∘
            (fun b : ℝ × ℝ ↦ b.1 - b.2) ∘
            (fun a : ℝ × ℝ ↦ (a.2, p * a.1)) := by
      ext a
      simp [div_eq_inv_mul, mul_comm]
    rw [hcomp]
    exact h3.comp (h2.comp h1)

private lemma integrable_prod_affine_uv {A B : ℝ → ℝ} (hA : Integrable A) (hB : Integrable B)
    {p : ℝ} (hp : p < 1) :
    Integrable (Function.uncurry fun u v : ℝ ↦ A u * B ((v - p * u) / (1 - p)))
      (volume.prod volume) := by
  have hasm :
      AEStronglyMeasurable
        (Function.uncurry fun u v : ℝ ↦ A u * B ((v - p * u) / (1 - p)))
        (volume.prod volume) :=
    (hA.aestronglyMeasurable.comp_fst).mul
      (hB.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_affine_prod hp))
  rw [integrable_prod_iff hasm]
  refine ⟨Filter.Eventually.of_forall fun u ↦ ?_, ?_⟩
  · simpa [Function.uncurry] using (integrable_comp_affine_right hB hp u).const_mul (A u)
  · have hnorm :
        (fun u : ℝ ↦ ∫ v : ℝ, ‖Function.uncurry (fun u v : ℝ ↦ A u * B ((v - p * u) / (1 - p)))
          (u, v)‖) =
          fun u : ℝ ↦ ((1 - p) * ∫ w : ℝ, ‖B w‖) * ‖A u‖ := by
      ext u
      simp only [Function.uncurry, norm_mul, integral_const_mul]
      rw [integral_comp_affine_right (B := fun w ↦ ‖B w‖) hp u]
      ring
    rw [hnorm]
    exact hA.norm.const_mul _

private lemma integrable_prod_affine_vu {A B : ℝ → ℝ} (hA : Integrable A) (hB : Integrable B)
    {p : ℝ} (hp : p < 1) :
    Integrable (Function.uncurry fun v u : ℝ ↦ A u * B ((v - p * u) / (1 - p)))
      (volume.prod volume) :=
  (integrable_prod_affine_uv hA hB hp).swap

private lemma integrable_integral_affine {A B : ℝ → ℝ} (hA : Integrable A) (hB : Integrable B)
    {p : ℝ} (hp : p < 1) :
    Integrable (fun v : ℝ ↦ ∫ u : ℝ, A u * B ((v - p * u) / (1 - p))) :=
  (integrable_prod_affine_vu hA hB hp).integral_prod_left

private lemma integral_integral_affine {A B : ℝ → ℝ} (hA : Integrable A) (hB : Integrable B)
    {p : ℝ} (hp : p < 1) :
    (∫ v : ℝ, ∫ u : ℝ, A u * B ((v - p * u) / (1 - p))) =
      (1 - p) * (∫ u : ℝ, A u) * (∫ w : ℝ, B w) := by
  rw [integral_integral_swap (integrable_prod_affine_vu hA hB hp)]
  have hinner :
      (fun u : ℝ ↦ ∫ v : ℝ, A u * B ((v - p * u) / (1 - p))) =
        fun u : ℝ ↦ ((1 - p) * ∫ w : ℝ, B w) * A u := by
    ext u
    rw [integral_const_mul, integral_comp_affine_right hp u]
    ring
  rw [hinner, integral_const_mul]
  ring

/-- Total mass of the partial averaging gain term equals `(∫ f)²` for `p < 1`. -/
theorem integral_partialCollisionGain_eq {f : ℝ → ℝ} (hf : Integrable f) {p : ℝ} (hp : p < 1) :
    (∫ v : ℝ, partialCollisionGain p f v) = (∫ u : ℝ, f u) ^ 2 := by
  have hq : 1 - p ≠ 0 := (sub_pos.mpr hp).ne'
  simp only [partialCollisionGain_def]
  rw [integral_const_mul, integral_integral_affine hf hf hp]
  field_simp [hq]

/-- Conservation of normalization (`∫ dv f(v) = 1`): the partial averaging collision operator
has zero total integral (`\eqref{Fvt-eq}`, `\eqref{Fvt-eq-p}`). -/
theorem integral_partialCollisionOp_eq_zero {f : ℝ → ℝ} (hf : Integrable f) {p : ℝ} (hp : p < 1)
    (hmass : (∫ v : ℝ, f v) = 1) :
    (∫ v : ℝ, partialCollisionOp p f v) = 0 := by
  have hgain_int : Integrable (partialCollisionGain p f) :=
    (integrable_integral_affine hf hf hp).const_mul _
  simp only [partialCollisionOp_def]
  rw [integral_sub hgain_int hf, integral_partialCollisionGain_eq hf hp, hmass]
  ring

/-- Conservation of average opinion (`∫ dv v f(v) = const`): the first moment of the partial
averaging collision operator vanishes identically for `p < 1`. -/
theorem integral_mul_partialCollisionOp_eq_zero {f : ℝ → ℝ} (hf : Integrable f)
    (hxf : Integrable (fun v : ℝ ↦ v * f v)) {p : ℝ} (hp : p < 1)
    (hmass : (∫ v : ℝ, f v) = 1) :
    (∫ v : ℝ, v * partialCollisionOp p f v) = 0 := by
  have hq : 1 - p ≠ 0 := (sub_pos.mpr hp).ne'
  have hI1 : Integrable (fun v : ℝ ↦ ∫ u : ℝ, (u * f u) * f ((v - p * u) / (1 - p))) :=
    integrable_integral_affine hxf hf hp
  have hI2 : Integrable
      (fun v : ℝ ↦ ∫ u : ℝ, f u * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p)))) :=
    integrable_integral_affine hf hxf hp
  have hae1 := (integrable_prod_affine_vu hxf hf hp).prod_right_ae
  have hae2 := (integrable_prod_affine_vu hf hxf hp).prod_right_ae
  have hpw :
      ∀ᵐ v : ℝ,
        v * partialCollisionGain p f v =
          (p / (1 - p)) * (∫ u : ℝ, (u * f u) * f ((v - p * u) / (1 - p))) +
            (∫ u : ℝ, f u * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p)))) := by
    refine (hae1.and hae2).mono fun v ⟨hv1, hv2⟩ ↦ ?_
    simp only [partialCollisionGain_def]
    have hsplit :
        (∫ u : ℝ,
          p * ((u * f u) * f ((v - p * u) / (1 - p))) +
            (1 - p) * (f u * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p))))) =
          p * (∫ u : ℝ, (u * f u) * f ((v - p * u) / (1 - p))) +
            (1 - p) *
              (∫ u : ℝ, f u * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p)))) := by
      have hadd :
          (∫ u : ℝ,
            p * ((u * f u) * f ((v - p * u) / (1 - p))) +
              (1 - p) * (f u * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p))))) =
            (∫ u : ℝ, p * ((u * f u) * f ((v - p * u) / (1 - p)))) +
              ∫ u : ℝ,
                (1 - p) * (f u * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p)))) :=
        integral_add (hv1.const_mul p) (hv2.const_mul (1 - p))
      rw [hadd, integral_const_mul, integral_const_mul]
    have hpt :
        (∫ u : ℝ, v * (f u * f ((v - p * u) / (1 - p)))) =
          ∫ u : ℝ,
            p * ((u * f u) * f ((v - p * u) / (1 - p))) +
              (1 - p) * (f u * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p)))) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      have hv_id : v = p * u + (1 - p) * ((v - p * u) / (1 - p)) := by
        field_simp [hq]
        ring
      have hmul_id :
          v * (f u * f ((v - p * u) / (1 - p))) =
            (p * u + (1 - p) * ((v - p * u) / (1 - p))) *
              (f u * f ((v - p * u) / (1 - p))) :=
        congrArg (· * (f u * f ((v - p * u) / (1 - p)))) hv_id
      rw [hmul_id]
      ring
    rw [mul_left_comm, ← integral_const_mul, hpt, hsplit]
    have hpq : (1 / (1 - p)) * (p * ∫ u : ℝ, u * f u * f ((v - p * u) / (1 - p))) =
        (p / (1 - p)) * ∫ u : ℝ, u * f u * f ((v - p * u) / (1 - p)) := by ring
    have hqq : (1 / (1 - p)) * ((1 - p) *
        ∫ u : ℝ, f u * ((v - p * u) / (1 - p) * f ((v - p * u) / (1 - p)))) =
        ∫ u : ℝ, f u * ((v - p * u) / (1 - p) * f ((v - p * u) / (1 - p))) := by
      field_simp [hq]
    calc
      1 / (1 - p) *
          ((p * ∫ u : ℝ, u * f u * f ((v - p * u) / (1 - p))) +
            (1 - p) *
              ∫ u : ℝ, f u * ((v - p * u) / (1 - p) * f ((v - p * u) / (1 - p)))) =
          (1 / (1 - p)) * (p * ∫ u : ℝ, u * f u * f ((v - p * u) / (1 - p))) +
            (1 / (1 - p)) * ((1 - p) *
              ∫ u : ℝ, f u * ((v - p * u) / (1 - p) * f ((v - p * u) / (1 - p)))) := by
        ring
      _ = (p / (1 - p)) * (∫ u : ℝ, u * f u * f ((v - p * u) / (1 - p))) +
            ∫ u : ℝ, f u * ((v - p * u) / (1 - p) * f ((v - p * u) / (1 - p))) := by
        rw [hpq, hqq]
  have hgain_int : Integrable (fun v : ℝ ↦ v * partialCollisionGain p f v) :=
    ((hI1.const_mul (p / (1 - p))).add hI2).congr (hpw.mono fun _ h ↦ h.symm)
  have hgain_eq :
      (∫ v : ℝ, v * partialCollisionGain p f v) =
        (p / (1 - p)) * (∫ v : ℝ, ∫ u : ℝ, (u * f u) * f ((v - p * u) / (1 - p))) +
          (∫ v : ℝ, ∫ u : ℝ, f u * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p)))) := by
    rw [integral_congr_ae hpw]
    have hadd_v := integral_add (hI1.const_mul (p / (1 - p))) hI2
    rw [hadd_v, integral_const_mul]
  have hsub :
      (fun v : ℝ ↦ v * partialCollisionOp p f v) =
        fun v : ℝ ↦ v * partialCollisionGain p f v - v * f v := by
    ext v
    simp [partialCollisionOp_def, mul_sub]
  rw [hsub, integral_sub hgain_int hxf, hgain_eq, integral_integral_affine hxf hf hp,
    integral_integral_affine hf hxf hp, hmass]
  field_simp [hq]
  ring

/-- Second-moment dissipation identity: for a centered normalized distribution (`∫ f = 1`,
`∫ v f(v) = 0`), the second moment of the partial averaging collision operator equals
`-2 p (1 - p) ∫ v² f(v)` (`\eqref{M2}`). -/
theorem integral_sq_mul_partialCollisionOp_eq {f : ℝ → ℝ} (hf : Integrable f)
    (hxf : Integrable (fun v : ℝ ↦ v * f v)) (hx2f : Integrable (fun v : ℝ ↦ v ^ 2 * f v))
    {p : ℝ} (hp : p < 1) (hmass : (∫ v : ℝ, f v) = 1) (hmean : (∫ v : ℝ, v * f v) = 0) :
    (∫ v : ℝ, v ^ 2 * partialCollisionOp p f v) =
      -2 * p * (1 - p) * (∫ v : ℝ, v ^ 2 * f v) := by
  have hq : 1 - p ≠ 0 := (sub_pos.mpr hp).ne'
  have hI1 : Integrable (fun v : ℝ ↦ ∫ u : ℝ, (u ^ 2 * f u) * f ((v - p * u) / (1 - p))) :=
    integrable_integral_affine hx2f hf hp
  have hI2 : Integrable
      (fun v : ℝ ↦ ∫ u : ℝ, (u * f u) * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p)))) :=
    integrable_integral_affine hxf hxf hp
  have hI3 : Integrable
      (fun v : ℝ ↦ ∫ u : ℝ, f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p)))) :=
    integrable_integral_affine hf hx2f hp
  have hae1 := (integrable_prod_affine_vu hx2f hf hp).prod_right_ae
  have hae2 := (integrable_prod_affine_vu hxf hxf hp).prod_right_ae
  have hae3 := (integrable_prod_affine_vu hf hx2f hp).prod_right_ae
  have hpw :
      ∀ᵐ v : ℝ,
        v ^ 2 * partialCollisionGain p f v =
          (p ^ 2 / (1 - p)) * (∫ u : ℝ, (u ^ 2 * f u) * f ((v - p * u) / (1 - p))) +
            2 * p * (∫ u : ℝ, (u * f u) * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p)))) +
            (1 - p) *
              (∫ u : ℝ, f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p)))) := by
    refine (hae1.and (hae2.and hae3)).mono fun v ⟨hv1, hv2, hv3⟩ ↦ ?_
    simp only [partialCollisionGain_def]
    have hsplit12 :
        (∫ u : ℝ,
          p ^ 2 * ((u ^ 2 * f u) * f ((v - p * u) / (1 - p))) +
            2 * p * (1 - p) *
              ((u * f u) * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p))))) =
          p ^ 2 * (∫ u : ℝ, (u ^ 2 * f u) * f ((v - p * u) / (1 - p))) +
            2 * p * (1 - p) *
              (∫ u : ℝ, (u * f u) * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p)))) := by
      have hadd :
          (∫ u : ℝ,
            p ^ 2 * ((u ^ 2 * f u) * f ((v - p * u) / (1 - p))) +
              2 * p * (1 - p) *
                ((u * f u) * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p))))) =
            (∫ u : ℝ, p ^ 2 * ((u ^ 2 * f u) * f ((v - p * u) / (1 - p)))) +
              ∫ u : ℝ,
                2 * p * (1 - p) *
                  ((u * f u) * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p)))) :=
        integral_add (hv1.const_mul (p ^ 2)) (hv2.const_mul (2 * p * (1 - p)))
      rw [hadd, integral_const_mul, integral_const_mul]
    have hsplit123 :
        (∫ u : ℝ,
          (p ^ 2 * ((u ^ 2 * f u) * f ((v - p * u) / (1 - p))) +
            2 * p * (1 - p) *
              ((u * f u) * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p))))) +
            (1 - p) ^ 2 *
              (f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p))))) =
          p ^ 2 * (∫ u : ℝ, (u ^ 2 * f u) * f ((v - p * u) / (1 - p))) +
            2 * p * (1 - p) *
              (∫ u : ℝ, (u * f u) * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p)))) +
            (1 - p) ^ 2 *
              (∫ u : ℝ, f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p)))) := by
      have hadd := integral_add
        ((hv1.const_mul (p ^ 2)).add (hv2.const_mul (2 * p * (1 - p))))
        (hv3.const_mul ((1 - p) ^ 2))
      have hadd' :
          (∫ u : ℝ,
            (p ^ 2 * ((u ^ 2 * f u) * f ((v - p * u) / (1 - p))) +
              2 * p * (1 - p) *
                ((u * f u) * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p))))) +
              (1 - p) ^ 2 *
                (f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p))))) =
            (∫ u : ℝ,
              p ^ 2 * ((u ^ 2 * f u) * f ((v - p * u) / (1 - p))) +
                2 * p * (1 - p) *
                  ((u * f u) * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p))))) +
              ∫ u : ℝ, (1 - p) ^ 2 *
                (f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p)))) :=
        hadd
      rw [hadd', hsplit12, integral_const_mul]
    have hpt :
        (∫ u : ℝ, v ^ 2 * (f u * f ((v - p * u) / (1 - p)))) =
          ∫ u : ℝ,
            (p ^ 2 * ((u ^ 2 * f u) * f ((v - p * u) / (1 - p))) +
              2 * p * (1 - p) *
                ((u * f u) * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p))))) +
              (1 - p) ^ 2 *
                (f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p)))) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      have hv_id : v = p * u + (1 - p) * ((v - p * u) / (1 - p)) := by
        field_simp [hq]
        ring
      have hv2_id : v ^ 2 = (p * u + (1 - p) * ((v - p * u) / (1 - p))) ^ 2 :=
        congrArg (· ^ 2) hv_id
      have hmul_id :
          v ^ 2 * (f u * f ((v - p * u) / (1 - p))) =
            (p * u + (1 - p) * ((v - p * u) / (1 - p))) ^ 2 *
              (f u * f ((v - p * u) / (1 - p))) :=
        congrArg (· * (f u * f ((v - p * u) / (1 - p)))) hv2_id
      rw [hmul_id]
      ring
    rw [mul_left_comm, ← integral_const_mul, hpt, hsplit123]
    have hc1 : (1 / (1 - p)) * (p ^ 2 * ∫ u : ℝ, u ^ 2 * f u * f ((v - p * u) / (1 - p))) =
        (p ^ 2 / (1 - p)) * ∫ u : ℝ, u ^ 2 * f u * f ((v - p * u) / (1 - p)) := by ring
    have hc2 : (1 / (1 - p)) * (2 * p * (1 - p) *
        ∫ u : ℝ, u * f u * ((v - p * u) / (1 - p) * f ((v - p * u) / (1 - p)))) =
        2 * p * ∫ u : ℝ, u * f u * ((v - p * u) / (1 - p) * f ((v - p * u) / (1 - p))) := by
      field_simp [hq]
    have hc3 : (1 / (1 - p)) * ((1 - p) ^ 2 *
        ∫ u : ℝ, f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p)))) =
        (1 - p) * ∫ u : ℝ, f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p))) := by
      field_simp [hq]
    calc
      1 / (1 - p) *
          (((p ^ 2 * ∫ u : ℝ, u ^ 2 * f u * f ((v - p * u) / (1 - p))) +
            2 * p * (1 - p) *
              ∫ u : ℝ, u * f u * ((v - p * u) / (1 - p) * f ((v - p * u) / (1 - p)))) +
            (1 - p) ^ 2 *
              ∫ u : ℝ, f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p)))) =
          (1 / (1 - p)) * (p ^ 2 * ∫ u : ℝ, u ^ 2 * f u * f ((v - p * u) / (1 - p))) +
            (1 / (1 - p)) * (2 * p * (1 - p) *
              ∫ u : ℝ, u * f u * ((v - p * u) / (1 - p) * f ((v - p * u) / (1 - p)))) +
            (1 / (1 - p)) * ((1 - p) ^ 2 *
              ∫ u : ℝ, f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p)))) := by
        ring
      _ = (p ^ 2 / (1 - p)) * (∫ u : ℝ, u ^ 2 * f u * f ((v - p * u) / (1 - p))) +
            2 * p *
              (∫ u : ℝ, u * f u * ((v - p * u) / (1 - p) * f ((v - p * u) / (1 - p)))) +
            (1 - p) *
              ∫ u : ℝ, f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p))) := by
        rw [hc1, hc2, hc3]
  have hgain_int : Integrable (fun v : ℝ ↦ v ^ 2 * partialCollisionGain p f v) :=
    (((hI1.const_mul _).add (hI2.const_mul _)).add (hI3.const_mul _)).congr
      (hpw.mono fun _ h ↦ h.symm)
  have hgain_eq :
      (∫ v : ℝ, v ^ 2 * partialCollisionGain p f v) =
        (p ^ 2 / (1 - p)) * (∫ v : ℝ, ∫ u : ℝ, (u ^ 2 * f u) * f ((v - p * u) / (1 - p))) +
          2 * p *
            (∫ v : ℝ, ∫ u : ℝ,
              (u * f u) * (((v - p * u) / (1 - p)) * f ((v - p * u) / (1 - p)))) +
          (1 - p) *
            (∫ v : ℝ, ∫ u : ℝ,
              f u * (((v - p * u) / (1 - p)) ^ 2 * f ((v - p * u) / (1 - p)))) := by
    rw [integral_congr_ae hpw]
    have hadd_v := integral_add ((hI1.const_mul (p ^ 2 / (1 - p))).add (hI2.const_mul (2 * p)))
      (hI3.const_mul (1 - p))
    dsimp only [Pi.add_apply] at hadd_v
    rw [hadd_v, integral_add (hI1.const_mul _) (hI2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hsub :
      (fun v : ℝ ↦ v ^ 2 * partialCollisionOp p f v) =
        fun v : ℝ ↦ v ^ 2 * partialCollisionGain p f v - v ^ 2 * f v := by
    ext v
    simp [partialCollisionOp_def, mul_sub]
  rw [hsub, integral_sub hgain_int hx2f, hgain_eq, integral_integral_affine hx2f hf hp,
    integral_integral_affine hxf hxf hp, integral_integral_affine hf hx2f hp, hmass, hmean]
  field_simp [hq]
  ring

/-- Exponential decay of the second moment under partial averaging: if `M₂'(t) = -2 p (1 - p) M₂(t)`
for all `t`, then `M₂(t) = M₂(0) e^{-2 p (1 - p) t}` (Appendix A). -/
theorem second_moment_decay_partial {p : ℝ} {M₂ : ℝ → ℝ}
    (hode : ∀ t : ℝ, HasDerivAt M₂ (-2 * p * (1 - p) * M₂ t) t) (t : ℝ) :
    M₂ t = M₂ 0 * Real.exp (-2 * p * (1 - p) * t) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * p * (1 - p) * s) * M₂ s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * p * (1 - p) * x))
        (Real.exp (2 * p * (1 - p) * s) * (2 * p * (1 - p))) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * p * (1 - p))).exp
    convert h1.mul (hode s) using 1
    ring
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hg_const
  calc
    M₂ t = Real.exp (-(2 * p * (1 - p) * t)) * (Real.exp (2 * p * (1 - p) * t) * M₂ t) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = M₂ 0 * Real.exp (-2 * p * (1 - p) * t) := by
      rw [hg_const]
      ring_nf

/-- Exponential decay of the second moment under pure averaging (`p = 1/2`, `M₂(0) = 1`):
`⟨v²(t)⟩ = e^{-t / 2}` (`\eqref{M2}`). -/
theorem second_moment_decay {M₂ : ℝ → ℝ} (h0 : M₂ 0 = 1)
    (hode : ∀ t : ℝ, HasDerivAt M₂ (-(1 / 2) * M₂ t) t) (t : ℝ) :
    M₂ t = Real.exp (-t / 2) := by
  have hode' : ∀ s : ℝ, HasDerivAt M₂ (-2 * (1 / 2) * (1 - 1 / 2) * M₂ s) s := by
    intro s
    convert hode s using 2
    ring
  have h := second_moment_decay_partial hode' t
  rw [h0, one_mul] at h
  rw [h]
  congr 1
  ring

private lemma hasDerivAt_weighted_integral_of_rateEq {p : ℝ} {F : ℝ → ℝ → ℝ} (w : ℝ → ℝ)
    (hode : ∀ v t : ℝ, HasDerivAt (fun s : ℝ ↦ F v s) (partialCollisionOp p (fun u ↦ F u t) v) t)
    (hint : ∀ t : ℝ, Integrable (fun v : ℝ ↦ w v * F v t))
    (hdom : ∀ t₀ : ℝ, ∃ ε > 0, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ᵐ v : ℝ, ∀ t ∈ Metric.ball t₀ ε, ‖w v * partialCollisionOp p (fun u ↦ F u t) v‖ ≤ g v)
    (t₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∫ v : ℝ, w v * F v s)
      (∫ v : ℝ, w v * partialCollisionOp p (fun u ↦ F u t₀) v) t₀ := by
  obtain ⟨ε, hε, g, hg_int, hg_bound⟩ := hdom t₀
  have hdiff : ∀ v : ℝ, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ w v * F v s) (w v * partialCollisionOp p (fun u ↦ F u t) v) t :=
    fun v t ↦ (hode v t).const_mul (w v)
  have hF'_meas :
      AEStronglyMeasurable (fun v : ℝ ↦ w v * partialCollisionOp p (fun u ↦ F u t₀) v) volume := by
    let seq : ℕ → ℝ → ℝ := fun n v ↦
      ((n : ℝ) + 1) * (w v * F v (t₀ + ((n : ℝ) + 1)⁻¹) - w v * F v t₀)
    have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable (seq n) volume := fun n ↦
      ((hint (t₀ + ((n : ℝ) + 1)⁻¹)).sub (hint t₀)).aestronglyMeasurable.const_mul _
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hseq_meas
      (Filter.Eventually.of_forall fun v ↦ ?_)
    have hslope := (hdiff v t₀).tendsto_slope_zero
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr (fun n ↦ one_div _),
        Filter.Eventually.of_forall fun n ↦ ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero]
      positivity
    have hcomp := hslope.comp hinv
    refine hcomp.congr fun n ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, inv_inv, seq]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ hε)
    (Filter.Eventually.of_forall fun t ↦ (hint t).aestronglyMeasurable)
    (hint t₀) hF'_meas hg_bound hg_int
    (Filter.Eventually.of_forall fun v t _ ↦ hdiff v t)).2

/-- Conservation of mean opinion along a normalized solution `F(v, t)` of the partial-averaging
kinetic rate equation `\eqref{Fvt-eq-p}` (`monotonicity.tex:127-129, 619-620`). -/
theorem partialCollisionOp_solution_mean_const {p : ℝ} (hp : p < 1) {F : ℝ → ℝ → ℝ}
    (hode : ∀ v t : ℝ, HasDerivAt (fun s : ℝ ↦ F v s) (partialCollisionOp p (fun u ↦ F u t) v) t)
    (hf : ∀ t : ℝ, Integrable (fun v : ℝ ↦ F v t))
    (hxf : ∀ t : ℝ, Integrable (fun v : ℝ ↦ v * F v t))
    (hmass : ∀ t : ℝ, (∫ v : ℝ, F v t) = 1)
    (hdom : ∀ t₀ : ℝ, ∃ ε > 0, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ᵐ v : ℝ, ∀ t ∈ Metric.ball t₀ ε, ‖v * partialCollisionOp p (fun u ↦ F u t) v‖ ≤ g v)
    (t : ℝ) :
    (∫ v : ℝ, v * F v t) = ∫ v : ℝ, v * F v 0 := by
  have hderiv : ∀ t₀ : ℝ, HasDerivAt (fun s : ℝ ↦ ∫ v : ℝ, v * F v s) 0 t₀ := by
    intro t₀
    have hd := hasDerivAt_weighted_integral_of_rateEq (fun v : ℝ ↦ v) hode hxf hdom t₀
    rw [integral_mul_partialCollisionOp_eq_zero (hf t₀) (hxf t₀) hp (hmass t₀)] at hd
    exact hd
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Exponential decay of the second moment along a centered, normalized solution `F(v, t)` of
the partial-averaging kinetic rate equation `\eqref{Fvt-eq-p}` (`monotonicity.tex:621-623`):
`∫ v² F(v, t) dv = (∫ v² F(v, 0) dv) e^{-2 p (1 - p) t}`. -/
theorem partialCollisionOp_solution_second_moment_decay {p : ℝ} (hp : p < 1) {F : ℝ → ℝ → ℝ}
    (hode : ∀ v t : ℝ, HasDerivAt (fun s : ℝ ↦ F v s) (partialCollisionOp p (fun u ↦ F u t) v) t)
    (hf : ∀ t : ℝ, Integrable (fun v : ℝ ↦ F v t))
    (hxf : ∀ t : ℝ, Integrable (fun v : ℝ ↦ v * F v t))
    (hx2f : ∀ t : ℝ, Integrable (fun v : ℝ ↦ v ^ 2 * F v t))
    (hmass : ∀ t : ℝ, (∫ v : ℝ, F v t) = 1)
    (hmean0 : (∫ v : ℝ, v * F v 0) = 0)
    (hdom1 : ∀ t₀ : ℝ, ∃ ε > 0, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ᵐ v : ℝ, ∀ t ∈ Metric.ball t₀ ε, ‖v * partialCollisionOp p (fun u ↦ F u t) v‖ ≤ g v)
    (hdom2 : ∀ t₀ : ℝ, ∃ ε > 0, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ᵐ v : ℝ, ∀ t ∈ Metric.ball t₀ ε, ‖v ^ 2 * partialCollisionOp p (fun u ↦ F u t) v‖ ≤ g v)
    (t : ℝ) :
    (∫ v : ℝ, v ^ 2 * F v t) = (∫ v : ℝ, v ^ 2 * F v 0) * Real.exp (-2 * p * (1 - p) * t) := by
  have hmean : ∀ s : ℝ, (∫ v : ℝ, v * F v s) = 0 := fun s ↦ by
    rw [partialCollisionOp_solution_mean_const hp hode hf hxf hmass hdom1 s, hmean0]
  have hderiv : ∀ t₀ : ℝ,
      HasDerivAt (fun s : ℝ ↦ ∫ v : ℝ, v ^ 2 * F v s)
        (-2 * p * (1 - p) * ∫ v : ℝ, v ^ 2 * F v t₀) t₀ := by
    intro t₀
    have hd := hasDerivAt_weighted_integral_of_rateEq (fun v : ℝ ↦ v ^ 2) hode hx2f hdom2 t₀
    rw [integral_sq_mul_partialCollisionOp_eq (hf t₀) (hxf t₀) (hx2f t₀) hp (hmass t₀)
      (hmean t₀)] at hd
    exact hd
  exact second_moment_decay_partial hderiv t

/-- Exponential decay `⟨v²(t)⟩ = e^{-t / 2}` along a centered, normalized solution `F(v, t)` of
the pure averaging rate equation `\eqref{Fvt-eq}` with unit initial variance (`\eqref{M2}`). -/
theorem collisionOp_solution_second_moment_decay {F : ℝ → ℝ → ℝ}
    (hode : ∀ v t : ℝ, HasDerivAt (fun s : ℝ ↦ F v s) (collisionOp (fun u ↦ F u t) v) t)
    (hf : ∀ t : ℝ, Integrable (fun v : ℝ ↦ F v t))
    (hxf : ∀ t : ℝ, Integrable (fun v : ℝ ↦ v * F v t))
    (hx2f : ∀ t : ℝ, Integrable (fun v : ℝ ↦ v ^ 2 * F v t))
    (hmass : ∀ t : ℝ, (∫ v : ℝ, F v t) = 1)
    (hmean0 : (∫ v : ℝ, v * F v 0) = 0)
    (hvar0 : (∫ v : ℝ, v ^ 2 * F v 0) = 1)
    (hdom1 : ∀ t₀ : ℝ, ∃ ε > 0, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ᵐ v : ℝ, ∀ t ∈ Metric.ball t₀ ε, ‖v * collisionOp (fun u ↦ F u t) v‖ ≤ g v)
    (hdom2 : ∀ t₀ : ℝ, ∃ ε > 0, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ᵐ v : ℝ, ∀ t ∈ Metric.ball t₀ ε, ‖v ^ 2 * collisionOp (fun u ↦ F u t) v‖ ≤ g v)
    (t : ℝ) :
    (∫ v : ℝ, v ^ 2 * F v t) = Real.exp (-t / 2) := by
  have hode' : ∀ v s : ℝ,
      HasDerivAt (fun r : ℝ ↦ F v r) (partialCollisionOp (1 / 2) (fun u ↦ F u s) v) s := by
    intro v s
    rw [partialCollisionOp_half]
    exact hode v s
  have hdom1' : ∀ t₀ : ℝ, ∃ ε > 0, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ᵐ v : ℝ, ∀ s ∈ Metric.ball t₀ ε,
        ‖v * partialCollisionOp (1 / 2) (fun u ↦ F u s) v‖ ≤ g v := by
    intro t₀
    obtain ⟨ε, hε, g, hg_int, hg_bound⟩ := hdom1 t₀
    refine ⟨ε, hε, g, hg_int, hg_bound.mono fun v hv s hs ↦ ?_⟩
    rw [partialCollisionOp_half]
    exact hv s hs
  have hdom2' : ∀ t₀ : ℝ, ∃ ε > 0, ∃ g : ℝ → ℝ, Integrable g ∧
      ∀ᵐ v : ℝ, ∀ s ∈ Metric.ball t₀ ε,
        ‖v ^ 2 * partialCollisionOp (1 / 2) (fun u ↦ F u s) v‖ ≤ g v := by
    intro t₀
    obtain ⟨ε, hε, g, hg_int, hg_bound⟩ := hdom2 t₀
    refine ⟨ε, hε, g, hg_int, hg_bound.mono fun v hv s hs ↦ ?_⟩
    rw [partialCollisionOp_half]
    exact hv s hs
  have h := partialCollisionOp_solution_second_moment_decay (by norm_num) hode' hf hxf hx2f
    hmass hmean0 hdom1' hdom2' t
  rw [hvar0, one_mul] at h
  rw [h]
  congr 1
  ring

end Papers.arxiv_2109_06984
