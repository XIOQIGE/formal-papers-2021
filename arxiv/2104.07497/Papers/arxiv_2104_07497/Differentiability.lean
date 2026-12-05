module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Debnath, Debdas Ghosh, Radko
   Mesiar, Ram Surat Chauhan, "Generalized-Hukuhara Subgradient and its Application in
   Optimization Problem with Interval-valued Functions", arXiv:2104.07497 (v1),
   https://arxiv.org/abs/2104.07497. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07497.LinearOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total `gH`-Differentiability and Gradient Dominance for Convex IVFs

This module formalizes total `gH`-differentiability (Section 2.2, lines 465--505) and Appendix D
(``) of Debnath, Ghosh, Mesiar, and Chauhan (`arXiv:2104.07497v1`) under standard
Lean axioms:

1. **Metric/`gH`-remainder vs Minkowski-addition `gH`-differentiability**: `HasGHDiffAt`,
   `IsGHDiffAt`, `HasGHDiffAtAdd`, `IsGHDiffAtAdd`, `hasGHDiffAt_iff_markovSub_remainder`,
   `HasGHDiffAtAdd.hasGHDiffAt`, and the smooth convex polynomial counterexample
   `exists_hasGHDiffAt_not_isGHDiffAtAdd`.
2. **Gradient representation, directional derivatives, and convexity dominance**:
   `HasGHDiffAt.hasIntervalPartialDerivAt`, `HasGHDiffAt.intervalGrad_eq`,
   `HasGHDiffAt.intervalDot_eq_intervalGrad`, `hasGHDiffAt_iff_hasMarkovFDerivAt`,
   `IsGHDiffAt.hasGHDirDerivAt`, `IsGHDiffAt.ghDirDeriv_eq`, and
   `compLe_intervalDot_intervalGrad_markovSub` (Appendix D).

## Main declarations

* `Papers.arxiv_2104_07497.HasGHDiffAt`, `Papers.arxiv_2104_07497.IsGHDiffAt`,
  `Papers.arxiv_2104_07497.HasGHDiffAtAdd`, `Papers.arxiv_2104_07497.IsGHDiffAtAdd`,
  `Papers.arxiv_2104_07497.exists_hasGHDiffAt_not_isGHDiffAtAdd`.
* `Papers.arxiv_2104_07497.HasGHDiffAt.intervalGrad_eq`,
  `Papers.arxiv_2104_07497.IsGHDiffAt.hasGHDirDerivAt`,
  `Papers.arxiv_2104_07497.IsGHDiffAt.ghDirDeriv_eq`,
  `Papers.arxiv_2104_07497.compLe_intervalDot_intervalGrad_markovSub`.

## Source correspondence

* Section 2.2 (lines 465--505) & Appendix D: `HasGHDiffAt` / `HasGHDiffAtAdd` (``),
  `HasGHDiffAt.hasIntervalPartialDerivAt` & `HasGHDiffAt.intervalDot_eq_intervalGrad`
  (``, ``), `IsGHDiffAt.hasGHDirDerivAt` & `IsGHDiffAt.ghDirDeriv_eq`
  (``), `compLe_intervalDot_intervalGrad_markovSub` (``,
  ``).

## Formalization Notes

* In Definition 2.17 (``), the remainder display writes Minkowski addition
  `F(x₀ + d) ⊖_{gH} F(x₀) = L_{x₀}(d) ⊕ ‖d‖ ⊙ E(F(x₀); d)`, whereas Minkowski addition cannot
  decrease interval width (`exists_hasGHDiffAt_not_isGHDiffAtAdd`). Both `HasGHDiffAt` /
  `IsGHDiffAt` (matching Proposition 7 of Stefanini and Arana-Jiménez 2019) and `HasGHDiffAtAdd` /
  `IsGHDiffAtAdd` are formalized, with `HasGHDiffAtAdd.hasGHDiffAt` connecting them.
-/

@[expose] public section

open Set Filter Topology NonemptyInterval
open scoped Pointwise

namespace Papers.arxiv_2104_07497

/-! ### `gH`-Differentiability and Gradient Dominance -/

/-- Metric/`gH`-remainder Fr\'echet differentiability of `F` at `x₀` with linear coefficient tuple
`A : Fin n → NonemptyInterval ℝ`:
`dist (F (x₀ + d) ⊖_{gH} F x₀) (intervalDot d A) = o(‖d‖)` as `d → 0`. -/
def HasGHDiffAt {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (A : Fin n → NonemptyInterval ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  Tendsto (fun d : EuclideanSpace ℝ (Fin n) ↦
      ‖d‖⁻¹ * dist (markovSub (F (x₀ + d)) (F x₀)) (intervalDot d A))
    (𝓝[≠] 0) (𝓝 0)

/-- `F` is `gH`-differentiable at `x₀` if `HasGHDiffAt F A x₀` holds for some `A`. -/
def IsGHDiffAt {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ A : Fin n → NonemptyInterval ℝ, HasGHDiffAt F A x₀

/-- Literal Minkowski-additive remainder formulation of `gH`-differentiability:
there exist `E : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ` tending to `0` at `0` and `δ > 0`
such that `(F (x₀ + d) ⊖_{gH} F x₀) = intervalDot d A + ‖d‖ • E d` for all `‖d‖ < δ`. -/
def HasGHDiffAtAdd {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (A : Fin n → NonemptyInterval ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ (E : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) (δ : ℝ),
    0 < δ ∧ Tendsto E (𝓝 0) (𝓝 0) ∧
    ∀ d : EuclideanSpace ℝ (Fin n), ‖d‖ < δ →
      markovSub (F (x₀ + d)) (F x₀) = intervalDot d A + ‖d‖ • E d

/-- Existential literal Minkowski-additive `gH`-differentiability at `x₀`. -/
def IsGHDiffAtAdd {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ A : Fin n → NonemptyInterval ℝ, HasGHDiffAtAdd F A x₀

theorem hasGHDiffAt_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (A : Fin n → NonemptyInterval ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    HasGHDiffAt F A x₀ ↔ Tendsto (fun d : EuclideanSpace ℝ (Fin n) ↦
      ‖d‖⁻¹ * dist (markovSub (F (x₀ + d)) (F x₀)) (intervalDot d A)) (𝓝[≠] 0) (𝓝 0) := Iff.rfl

theorem isGHDiffAt_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : IsGHDiffAt F x₀ ↔ ∃ A, HasGHDiffAt F A x₀ := Iff.rfl

private lemma continuous_norm_nonemptyInterval :
    Continuous (fun a : NonemptyInterval ℝ ↦ ‖a‖) := by
  rw [show (fun a : NonemptyInterval ℝ ↦ ‖a‖) = fun a ↦ dist a 0 from funext norm_eq_dist_zero]
  exact continuous_id.dist continuous_const

/-- Equivalence of `HasGHDiffAt` with the `gH`-remainder expansion
`((F (x₀ + d) ⊖_{gH} F x₀) ⊖_{gH} intervalDot d A) = ‖d‖ • E d` for `‖d‖ < δ` with `E d → 0`. -/
theorem hasGHDiffAt_iff_markovSub_remainder {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {A : Fin n → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    HasGHDiffAt F A x₀ ↔
      ∃ (E : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ) (δ : ℝ),
        0 < δ ∧ Tendsto E (𝓝 0) (𝓝 0) ∧
        ∀ d : EuclideanSpace ℝ (Fin n), ‖d‖ < δ →
          markovSub (markovSub (F (x₀ + d)) (F x₀)) (intervalDot d A) = ‖d‖ • E d := by
  rw [hasGHDiffAt_def]
  refine ⟨fun hlim ↦ ⟨fun d ↦ ‖d‖⁻¹ • markovSub (markovSub (F (x₀ + d)) (F x₀)) (intervalDot d A),
    1, zero_lt_one, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun d _ ↦ ?_⟩, ?_⟩
  · filter_upwards [eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hlim ε hε)] with d hd
    by_cases hd0 : d = 0
    · subst hd0; simpa using hε
    · have hlt := hd hd0
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg d)) dist_nonneg)] at hlt
      rwa [← norm_eq_dist_zero, NonemptyInterval.norm_smul, abs_inv,
        abs_of_nonneg (norm_nonneg d), norm_markovSub]
  · by_cases hd0 : d = 0
    · subst hd0; simp
    · rw [← mul_smul_real, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd0), one_smul]
  · rintro ⟨E, δ, hδ, hE, heq⟩
    have hnorm : Tendsto (fun d ↦ ‖E d‖) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, NonemptyInterval.norm_zero] using
        (continuous_norm_nonemptyInterval.tendsto 0).comp hE
    refine (hnorm.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin]
      with d hd (hd0 : d ≠ 0)
    rw [Metric.mem_ball, dist_zero_right] at hd
    rw [← norm_markovSub, heq d hd, NonemptyInterval.norm_smul, abs_of_nonneg (norm_nonneg d),
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd0), one_mul]

/-- Literal Minkowski-additive `HasGHDiffAtAdd` implies metric/`gH`-remainder `HasGHDiffAt` with the
same linear coefficient tuple `A`. -/
theorem HasGHDiffAtAdd.hasGHDiffAt {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {A : Fin n → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : HasGHDiffAtAdd F A x₀) : HasGHDiffAt F A x₀ := by
  rcases h with ⟨E, δ, hδ, hE, heq⟩
  refine hasGHDiffAt_iff_markovSub_remainder.mpr ⟨E, δ, hδ, hE, fun d hd ↦ ?_⟩
  rw [heq d hd]; simpa using add_markovSub_add_left (intervalDot d A) (‖d‖ • E d) 0

theorem IsGHDiffAtAdd.isGHDiffAt {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsGHDiffAtAdd F x₀) : IsGHDiffAt F x₀ :=
  let ⟨A, hA⟩ := h; ⟨A, hA.hasGHDiffAt⟩

/-- Directional Markov differentiability from `HasGHDiffAt`: along every direction `v`, the
two-sided directional `gH`-derivative equals `intervalDot v A`. -/
theorem HasGHDiffAt.hasMarkovLineDerivAt {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {A : Fin n → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : HasGHDiffAt F A x₀) (v : EuclideanSpace ℝ (Fin n)) :
    HasMarkovLineDerivAt F (intervalDot v A) x₀ v := by
  rw [hasMarkovLineDerivAt_def, hasMarkovDerivAt_iff_tendsto_dist]
  simp only [zero_add, _root_.zero_smul, add_zero]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmap : Tendsto (fun t : ℝ ↦ t • v) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(((continuous_id.smul continuous_const : Continuous fun t : ℝ ↦ t • v).tendsto' 0 0
          (_root_.zero_smul ℝ v))).mono_left nhdsWithin_le_nhds,
          Filter.mem_of_superset self_mem_nhdsWithin fun _ ht ↦ smul_ne_zero ht hv⟩
    have hcomp := (h.comp hmap).const_mul ‖v‖
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : t ≠ 0)
    dsimp only [Function.comp_def]
    rw [intervalDot_smul_left, _root_.norm_smul, Real.norm_eq_abs, ← mul_assoc]
    congr 1; rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hvnorm.ne', mul_one]

/-- Partial `gH`-differentiability from `HasGHDiffAt`: each coordinate `i`-th partial
`gH`-derivative of `F` at `x₀` exists and equals `A i`. -/
theorem HasGHDiffAt.hasIntervalPartialDerivAt {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {A : Fin n → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : HasGHDiffAt F A x₀) (i : Fin n) : HasIntervalPartialDerivAt F (A i) i x₀ := by
  have hline := h.hasMarkovLineDerivAt (EuclideanSpace.single i 1)
  rwa [intervalDot_single_left, one_smul, ← hasIntervalPartialDerivAt_def] at hline

/-- Gradient identification under `HasGHDiffAt`: `intervalGrad F x₀ = A`. -/
theorem HasGHDiffAt.intervalGrad_eq {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {A : Fin n → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : HasGHDiffAt F A x₀) : intervalGrad F x₀ = A :=
  funext fun i ↦ (h.hasIntervalPartialDerivAt i).intervalPartialDeriv

theorem HasGHDiffAt.unique {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {A B : Fin n → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hA : HasGHDiffAt F A x₀) (hB : HasGHDiffAt F B x₀) : A = B :=
  hA.intervalGrad_eq.symm.trans hB.intervalGrad_eq

/-- Under `HasGHDiffAt F A x₀`, the linear approximating operator `d ↦ intervalDot d A` equals
`intervalDot d (intervalGrad F x₀) = ∑ i, d i • intervalPartialDeriv F i x₀`. -/
theorem HasGHDiffAt.intervalDot_eq_intervalGrad {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {A : Fin n → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : HasGHDiffAt F A x₀) (d : EuclideanSpace ℝ (Fin n)) :
    intervalDot d A = intervalDot d (intervalGrad F x₀) ∧
      intervalDot d (intervalGrad F x₀) = ∑ i : Fin n, d i • intervalPartialDeriv F i x₀ :=
  ⟨by rw [h.intervalGrad_eq], rfl⟩

/-- `HasGHDiffAt F A x₀` is equivalent to `NonemptyInterval.HasMarkovFDerivAt F A x₀`. -/
theorem hasGHDiffAt_iff_hasMarkovFDerivAt {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {A : Fin n → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} :
    HasGHDiffAt F A x₀ ↔ HasMarkovFDerivAt F A x₀ :=
  ⟨fun h ↦ ⟨h.hasIntervalPartialDerivAt, h⟩, fun h ↦ h.2⟩

theorem IsGHDiffAt.hasGHDiffAt_intervalGrad {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsGHDiffAt F x₀) : HasGHDiffAt F (intervalGrad F x₀) x₀ :=
  let ⟨_, hA⟩ := h; hA.intervalGrad_eq ▸ hA

/-- Right-sided directional `gH`-differentiability from `HasGHDiffAt`. -/
theorem HasGHDiffAt.hasGHDirDerivAt {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {A : Fin n → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : HasGHDiffAt F A x₀) (d : EuclideanSpace ℝ (Fin n)) :
    HasGHDirDerivAt F (intervalDot d A) x₀ d :=
  hasGHDirDerivAt_of_hasMarkovLineDerivAt (h.hasMarkovLineDerivAt d)

/-- Directional `gH`-derivative formula for a `gH`-differentiable interval-valued function:
for every direction `d`, `F` has directional `gH`-derivative `intervalDot d (intervalGrad F x₀)`. -/
theorem IsGHDiffAt.hasGHDirDerivAt {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsGHDiffAt F x₀) (d : EuclideanSpace ℝ (Fin n)) :
    HasGHDirDerivAt F (intervalDot d (intervalGrad F x₀)) x₀ d :=
  h.hasGHDiffAt_intervalGrad.hasGHDirDerivAt d

/-- Value of `ghDirDeriv` at a point of `gH`-differentiability:
`ghDirDeriv F x₀ d = intervalDot d (intervalGrad F x₀)`. -/
theorem IsGHDiffAt.ghDirDeriv_eq {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (h : IsGHDiffAt F x₀) (d : EuclideanSpace ℝ (Fin n)) :
    ghDirDeriv F x₀ d = intervalDot d (intervalGrad F x₀) :=
  (h.hasGHDirDerivAt d).ghDirDeriv_eq

/-- One-dimensional equivalence between `HasGHDiffAt` on `EuclideanSpace ℝ (Fin 1)` and
`HasMarkovDerivAt` on `ℝ`. -/
theorem hasGHDiffAt_fin_one_iff_hasMarkovDerivAt
    {f : ℝ → NonemptyInterval ℝ} {f' : NonemptyInterval ℝ} {x₀ : EuclideanSpace ℝ (Fin 1)} :
    HasGHDiffAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) (fun _ ↦ f') x₀ ↔
      HasMarkovDerivAt f f' (x₀ 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h.hasIntervalPartialDerivAt 0
    rw [hasIntervalPartialDerivAt_def, hasMarkovLineDerivAt_def,
      hasMarkovDerivAt_iff_tendsto_add_zero] at h0
    exact hasMarkovDerivAt_iff_tendsto_add_zero.mpr (h0.congr fun t ↦ by simp)
  · rw [hasMarkovDerivAt_iff_tendsto_dist] at h; rw [hasGHDiffAt_def]
    have hmap : Tendsto (fun d : EuclideanSpace ℝ (Fin 1) ↦ d 0) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto' 0 0 rfl).mono_left
          nhdsWithin_le_nhds,
          Filter.mem_of_superset self_mem_nhdsWithin fun _ hd h0 ↦
            hd (by ext i; fin_cases i; exact h0)⟩
    refine (h.comp hmap).congr fun d ↦ ?_
    dsimp only [Function.comp_def]
    have hnorm : ‖d‖ = |d 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm, show intervalDot d (fun _ : Fin 1 ↦ f') = d 0 • f' by simp [intervalDot_def],
      PiLp.add_apply]

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)`: the smooth convex polynomial interval-valued
function `F(x) = [0, (x 0)^2 + x 0 + 1]` satisfies `IsConvexIVF univ F`, `IsEndpointDiffOn F univ`,
and `HasGHDiffAt` at `0` with gradient `A 0 = [0, 1]`, yet `¬ IsGHDiffAtAdd F 0`. -/
theorem exists_hasGHDiffAt_not_isGHDiffAtAdd :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ) (A : Fin 1 → NonemptyInterval ℝ),
      IsConvexIVF univ F ∧ IsEndpointDiffOn F univ ∧ HasGHDiffAt F A 0 ∧ ¬ IsGHDiffAtAdd F 0 := by
  let f : ℝ → NonemptyInterval ℝ := fun t ↦
    ⟨(0, t ^ 2 + t + 1), by nlinarith [sq_nonneg (t + 1 / 2)]⟩
  let F : EuclideanSpace ℝ (Fin 1) → NonemptyInterval ℝ := fun x ↦ f (x 0)
  let A : Fin 1 → NonemptyInterval ℝ := fun _ ↦ ⟨(0, 1), zero_le_one⟩
  have hconv : IsConvexIVF univ F := isConvexIVF_iff_endpoints.mpr
    ⟨convexOn_const 0 convex_univ, convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [F, f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hdiff : a * (x 0) ^ 2 + b * (y 0) ^ 2 - (a * x 0 + b * y 0) ^ 2 =
          a * b * (x 0 - y 0) ^ 2 := by
        rw [← one_mul (a * (x 0) ^ 2 + b * (y 0) ^ 2), ← hab]; ring
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]⟩
  have hend : IsEndpointDiffOn F univ := fun x _ ↦ ⟨differentiableAt_const 0, by
    have hp : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) x :=
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
        (x := x)).differentiableAt
    exact ((hp.pow 2).add hp).add (differentiableAt_const 1)⟩
  have hf_deriv : HasMarkovDerivAt f ⟨(0, 1), zero_le_one⟩ 0 := by
    have h2 : HasDerivAt (fun t : ℝ ↦ (f t).snd) 1 0 := by
      have hd := (((hasDerivAt_id (0 : ℝ)).pow 2).add (hasDerivAt_id (0 : ℝ))).add_const 1
      simpa [f] using hd.congr_deriv (by norm_num)
    simpa [unordered_of_le zero_le_one] using
      HasMarkovDerivAt.of_endpoints (hasDerivAt_const 0 0) h2
  have hgh : HasGHDiffAt F A 0 :=
    hasGHDiffAt_fin_one_iff_hasMarkovDerivAt.mpr (by simpa using hf_deriv)
  refine ⟨F, A, hconv, hend, hgh, ?_⟩
  rintro ⟨B, hBadd⟩
  rcases hBadd.hasGHDiffAt.unique hgh ▸ hBadd with ⟨E, δ, hδ, _, heq⟩
  let t : ℝ := -min (δ / 2) (1 / 2)
  have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (half_pos hδ) (by norm_num))
  have ht_gt : -1 < t := by dsimp [t]; linarith [min_le_right (δ / 2) (1 / 2)]
  let d : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t
  have hd0 : d 0 = t := by simp [d]
  have hd_norm : ‖d‖ < δ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, hd0, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs, abs_of_neg ht_neg]; dsimp [t]; rw [neg_neg]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hspec := heq d hd_norm
  rw [zero_add, intervalDot_single_left] at hspec
  have hlt1 : t ^ 2 + t < 0 := by nlinarith [ht_gt, ht_neg]
  have hm : markovSub (F d) (F 0) = ⟨(t ^ 2 + t, 0), hlt1.le⟩ := by
    rw [markovSub_def, show (F d).fst - (F 0).fst = 0 by simp [F, f],
      show (F d).snd - (F 0).snd = t ^ 2 + t by simp [F, f, hd0], unordered_of_ge hlt1.le]
  have hsmul : t • A 0 = ⟨(t, 0), ht_neg.le⟩ := by
    rw [smul_of_nonpos ht_neg.le]; ext <;> simp [A]
  rw [hm, hsmul, smul_of_nonneg (norm_nonneg d) (E d)] at hspec
  have hfst := congrArg (fun q : NonemptyInterval ℝ ↦ q.fst) hspec
  have hsnd := congrArg (fun q : NonemptyInterval ℝ ↦ q.snd) hspec
  change t ^ 2 + t = t + ‖d‖ * (E d).fst at hfst
  change (0 : ℝ) = 0 + ‖d‖ * (E d).snd at hsnd
  linarith [mul_le_mul_of_nonneg_left (E d).fst_le_snd (norm_nonneg d), sq_pos_of_ne_zero ht_neg.ne]

/-- Convex-combination `gH`-difference identity: for `t ∈ [0, 1]`,
`(t • A + (1 - t) • B) ⊖_{gH} B = t • (A ⊖_{gH} B)`. -/
theorem markovSub_convexCombo_right {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (A B : NonemptyInterval ℝ) :
    markovSub (t • A + (1 - t) • B) B = t • markovSub A B := by
  rw [smul_of_nonneg ht0, smul_of_nonneg (sub_nonneg.mpr ht1), smul_of_nonneg ht0]
  ext
  · change min ((t * A.fst + (1 - t) * B.fst) - B.fst)
        ((t * A.snd + (1 - t) * B.snd) - B.snd) = t * min (A.fst - B.fst) (A.snd - B.snd)
    rw [show (t * A.fst + (1 - t) * B.fst) - B.fst = t * (A.fst - B.fst) by ring,
      show (t * A.snd + (1 - t) * B.snd) - B.snd = t * (A.snd - B.snd) by ring,
      mul_min_of_nonneg _ _ ht0]
  · change max ((t * A.fst + (1 - t) * B.fst) - B.fst)
        ((t * A.snd + (1 - t) * B.snd) - B.snd) = t * max (A.fst - B.fst) (A.snd - B.snd)
    rw [show (t * A.fst + (1 - t) * B.fst) - B.fst = t * (A.fst - B.fst) by ring,
      show (t * A.snd + (1 - t) * B.snd) - B.snd = t * (A.snd - B.snd) by ring,
      mul_max_of_nonneg _ _ ht0]

/-- Difference-quotient dominance bound for convex interval-valued functions: for `x, y ∈ X` and
`t ∈ (0, 1]`, `t⁻¹ • (F (x + t • (y - x)) ⊖_{gH} F x) ≼ F y ⊖_{gH} F x`. -/
theorem IsConvexIVF.inv_smul_markovSub_compLe {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {F : E → NonemptyInterval ℝ} (hF : IsConvexIVF X F)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    compLe (t⁻¹ • markovSub (F (x + t • (y - x))) (F x)) (markovSub (F y) (F x)) := by
  have hpt : x + t • (y - x) = t • y + (1 - t) • x := by rw [sub_smul, one_smul, smul_sub]; abel
  have hm := markovSub_compLe_markovSub_right
    (hpt ▸ hF.2 hy hx ht0.le (sub_nonneg.mpr ht1) (add_sub_cancel t 1)) (F x)
  rw [markovSub_convexCombo_right ht0.le ht1] at hm
  have hscale := compLe_smul_of_nonneg (inv_nonneg.mpr ht0.le) hm
  rwa [← mul_smul_real, inv_mul_cancel₀ ht0.ne', one_smul] at hscale

/-- Directional-derivative dominance inequality for convex interval-valued functions: if
`IsConvexIVF X F`, `x, y ∈ X`, and `HasGHDirDerivAt F L x (y - x)`, then
`L ≼ F y ⊖_{gH} F x`. -/
theorem IsConvexIVF.compLe_of_hasGHDirDerivAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {F : E → NonemptyInterval ℝ} (hF : IsConvexIVF X F)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) {L : NonemptyInterval ℝ}
    (hd : HasGHDirDerivAt F L x (y - x)) : compLe L (markovSub (F y) (F x)) :=
  compLe_of_tendsto hd tendsto_const_nhds
    (Filter.mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) fun _ ht ↦
      hF.inv_smul_markovSub_compLe hx hy ht.1 ht.2)

/-- Gradient dominance inequality for convex `gH`-differentiable interval-valued functions: if `F`
is convex on `X`, `x, y ∈ X`, and `F` is `gH`-differentiable at `x`, then
`intervalDot (y - x) (intervalGrad F x) ≼ F y ⊖_{gH} F x`. -/
theorem compLe_intervalDot_intervalGrad_markovSub {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    (hF : IsConvexIVF X F) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (hy : y ∈ X)
    (hd : IsGHDiffAt F x) :
    compLe (intervalDot (y - x) (intervalGrad F x)) (markovSub (F y) (F x)) :=
  hF.compLe_of_hasGHDirDerivAt hx hy (hd.hasGHDirDerivAt (y - x))

/-- Corollary of `compLe_intervalDot_intervalGrad_markovSub` under the literal Minkowski-additive
differentiability predicate `IsGHDiffAtAdd`. -/
theorem compLe_intervalDot_intervalGrad_markovSub_of_isGHDiffAtAdd {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    (hF : IsConvexIVF X F) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) (hy : y ∈ X)
    (hd : IsGHDiffAtAdd F x) :
    compLe (intervalDot (y - x) (intervalGrad F x)) (markovSub (F y) (F x)) :=
  compLe_intervalDot_intervalGrad_markovSub hF hx hy hd.isGHDiffAt


end Papers.arxiv_2104_07497
