module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "Geodesic curves in
   Gaussian random field manifolds", arXiv:2111.03905 (v1), https://arxiv.org/abs/2111.03905.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_03905.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Module
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Discrete Arc-Length Convergence and Second-Order RK4 Infrastructure

Formalizes discrete arc-length approximations, integral convergence theorems, and coupled
second-order ODE fourth-order Runge–Kutta discretization for Alexandre L. M. Levada's
*Geodesic curves in Gaussian random field manifolds* (`arXiv:2111.03905v1`):

1. **Uniform partitions, Riemann/chord sums, and 3D identities**: `uniformStep`, `uniformGridPt`,
   `riemannLeftSum`, `euclideanChordSum`, `bilinearChordSum`, `bilinearRiemannSum`, and coordinate
   identities on `EuclideanSpace ℝ (Fin 3)`.
2. **Convergence to integral arc length**: `tendsto_riemannLeftSum_integral`,
   `tendsto_euclideanChordSum_integral`, `tendsto_bilinearRiemannSum_integral`, and
   `tendsto_bilinearChordSum_integral` (with `ContDiffOn ℝ 1` specializations).
3. **Coupled second-order ODE to RK4**: `secondOrderVF`, `rk4Stage1_secondOrderVF` through
   `rk4Stage4_secondOrderVF`, `rk4Step_secondOrderVF`, `rk4Trajectory_secondOrderVF_time`, and
   `rk4DiscreteRiemannLength` (equilibrium and zero-acceleration straight-line exactness).

## Main declarations

- `Papers.arxiv_2111_03905.uniformStep`, `uniformGridPt`, `riemannLeftSum`, `euclideanChordSum`,
  `bilinearChordSum`, `bilinearRiemannSum`: uniform partition sums.
- `Papers.arxiv_2111_03905.tendsto_riemannLeftSum_integral`, `tendsto_euclideanChordSum_integral`,
  `tendsto_bilinearRiemannSum_integral`, `tendsto_bilinearChordSum_integral`: Riemann and polygonal
  chord convergence theorems.
- `Papers.arxiv_2111_03905.secondOrderVF`, `rk4Stage1_secondOrderVF`..`rk4Stage4_secondOrderVF`,
  `rk4Step_secondOrderVF`, `rk4DiscreteRiemannLength`: coupled second-order RK4 discretization.

## Source correspondence

- Section 4 (`elsarticle-template.tex:569-651`, ``; lines 696-726,
  `\ref{fig:arc_length}`).

## Formalization Notes

- Equation `\eqref{eq:dist}` (`elsarticle-template.tex:725`) and Algorithm `\ref{alg:gd}` (line
  647) write Euclidean speed `‖γ'(i)‖ h` instead of metric speed `√(g(γ(t))(γ'(t), γ'(t))) h`.
- Algorithm `\ref{alg:gd}` (lines 617-640) passes position increments `k` into velocity stages and
  reuses indices `k₂, l₂, m₂, x₂, y₂, z₂`; `secondOrderVF` and `rk4Stage1`..`rk4Stage4` give the
  true coupled RK4 stages.
-/

public section

open Filter MeasureTheory
open scoped BigOperators Topology RealInnerProductSpace

namespace Papers.arxiv_2111_03905

/-! ### 1. Uniform grid partitions, chord sums, and 3D coordinate identities -/

section UniformPartitions

/-- Uniform step size `(b - a) / (n + 1)` partitioning `[a, b]` into `n + 1` subintervals. -/
noncomputable def uniformStep (a b : ℝ) (n : ℕ) : ℝ :=
  (b - a) / ((n : ℝ) + 1)

/-- Definitional unfolding of `uniformStep`. -/
lemma uniformStep_def :
    uniformStep = fun a b (n : ℕ) ↦ (b - a) / ((n : ℝ) + 1) := by rfl

/-- Pointwise evaluation of `uniformStep`. -/
@[simp, grind =] lemma uniformStep_apply (a b : ℝ) (n : ℕ) :
    uniformStep a b n = (b - a) / ((n : ℝ) + 1) := by rfl

/-- `uniformStep` is strictly positive whenever `a < b`. -/
lemma uniformStep_pos {a b : ℝ} (hab : a < b) (n : ℕ) : 0 < uniformStep a b n := by
  rw [uniformStep_apply]; positivity

/-- `uniformStep` is nonnegative whenever `a ≤ b`. -/
lemma uniformStep_nonneg {a b : ℝ} (hab : a ≤ b) (n : ℕ) : 0 ≤ uniformStep a b n := by
  rw [uniformStep_apply]; exact div_nonneg (sub_nonneg.mpr hab) (by positivity)

/-- `uniformStep` vanishes on a degenerate interval `[a, a]`. -/
lemma uniformStep_self (a : ℝ) (n : ℕ) : uniformStep a a n = 0 := by
  simp [uniformStep_apply]

/-- As `n → ∞`, `uniformStep a b n` tends to `0`. -/
lemma tendsto_uniformStep_zero (a b : ℝ) :
    Tendsto (uniformStep a b) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa only [uniformStep_def] using tendsto_const_nhds.div_atTop h1

/-- `k`-th grid point `a + k * uniformStep a b n` of the `(n + 1)`-subinterval partition of
`[a, b]`. -/
noncomputable def uniformGridPt (a b : ℝ) (n k : ℕ) : ℝ :=
  a + (k : ℝ) * uniformStep a b n

/-- Definitional unfolding of `uniformGridPt`. -/
lemma uniformGridPt_def :
    uniformGridPt = fun a b (n k : ℕ) ↦ a + (k : ℝ) * uniformStep a b n := by rfl

/-- Pointwise evaluation of `uniformGridPt`. -/
lemma uniformGridPt_apply (a b : ℝ) (n k : ℕ) :
    uniformGridPt a b n k = a + (k : ℝ) * uniformStep a b n := by rfl

/-- Initial grid point at `k = 0` equals `a`. -/
@[simp, grind =] lemma uniformGridPt_zero (a b : ℝ) (n : ℕ) :
    uniformGridPt a b n 0 = a := by simp [uniformGridPt_apply]

/-- Consecutive grid points advance by `uniformStep a b n`. -/
lemma uniformGridPt_succ (a b : ℝ) (n k : ℕ) :
    uniformGridPt a b n (k + 1) = uniformGridPt a b n k + uniformStep a b n := by
  simp only [uniformGridPt_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Difference between consecutive grid points equals `uniformStep a b n`. -/
lemma uniformGridPt_succ_sub (a b : ℝ) (n k : ℕ) :
    uniformGridPt a b n (k + 1) - uniformGridPt a b n k = uniformStep a b n := by
  rw [uniformGridPt_succ, add_sub_cancel_left]

/-- Terminal grid point at `k = n + 1` equals `b`. -/
@[simp, grind =] lemma uniformGridPt_last (a b : ℝ) (n : ℕ) :
    uniformGridPt a b n (n + 1) = b := by
  rw [uniformGridPt_apply, uniformStep_apply]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp [hne]; ring

/-- Grid points are monotone in the index `k` when `a ≤ b`. -/
lemma uniformGridPt_mono {a b : ℝ} (hab : a ≤ b) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    uniformGridPt a b n j ≤ uniformGridPt a b n k := by
  rw [uniformGridPt_apply, uniformGridPt_apply]
  have hstep : 0 ≤ uniformStep a b n := uniformStep_nonneg hab n
  have hjk' : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
  nlinarith

/-- Every grid point with `k ≤ n + 1` lies in `Set.Icc a b` when `a ≤ b`. -/
lemma uniformGridPt_mem_Icc {a b : ℝ} (hab : a ≤ b) {n k : ℕ} (hk : k ≤ n + 1) :
    uniformGridPt a b n k ∈ Set.Icc a b := by
  refine ⟨?_, by simpa only [uniformGridPt_last] using uniformGridPt_mono hab n hk⟩
  rw [uniformGridPt_apply]
  linarith [mul_nonneg (Nat.cast_nonneg k) (uniformStep_nonneg hab n)]

/-- Uniform left Riemann sum `∑ k : Fin (n + 1), f (t_k) * h` on `[a, b]`. -/
noncomputable def riemannLeftSum (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), f (uniformGridPt a b n k) * uniformStep a b n

/-- Definitional unfolding of `riemannLeftSum`. -/
lemma riemannLeftSum_def :
    riemannLeftSum = fun (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) ↦
      ∑ k : Fin (n + 1), f (uniformGridPt a b n k) * uniformStep a b n := by rfl

/-- Pointwise evaluation of `riemannLeftSum`. -/
lemma riemannLeftSum_apply (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    riemannLeftSum f a b n =
      ∑ k : Fin (n + 1), f (uniformGridPt a b n k) * uniformStep a b n := by rfl

/-- Polygonal Euclidean chord sum `∑ k : Fin (n + 1), ‖γ t_{k+1} - γ t_k‖` along `[a, b]`. -/
noncomputable def euclideanChordSum {E : Type*} [NormedAddCommGroup E]
    (γ : ℝ → E) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), ‖γ (uniformGridPt a b n ((k : ℕ) + 1)) - γ (uniformGridPt a b n k)‖

/-- Definitional unfolding of `euclideanChordSum`. -/
lemma euclideanChordSum_def {E : Type*} [NormedAddCommGroup E] :
    (euclideanChordSum : (ℝ → E) → ℝ → ℝ → ℕ → ℝ) = fun γ a b n ↦
      ∑ k : Fin (n + 1),
        ‖γ (uniformGridPt a b n ((k : ℕ) + 1)) - γ (uniformGridPt a b n k)‖ := by rfl

/-- Pointwise evaluation of `euclideanChordSum`. -/
lemma euclideanChordSum_apply {E : Type*} [NormedAddCommGroup E]
    (γ : ℝ → E) (a b : ℝ) (n : ℕ) :
    euclideanChordSum γ a b n =
      ∑ k : Fin (n + 1),
        ‖γ (uniformGridPt a b n ((k : ℕ) + 1)) - γ (uniformGridPt a b n k)‖ := by rfl

/-- Polygonal chord sum induced by a state-dependent bilinear form `G`, namely
`∑ k : Fin (n + 1), Real.sqrt (G (γ t_k) (γ t_{k+1} - γ t_k) (γ t_{k+1} - γ t_k))`. -/
noncomputable def bilinearChordSum {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (γ : ℝ → E) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), Real.sqrt (G (γ (uniformGridPt a b n k))
    (γ (uniformGridPt a b n ((k : ℕ) + 1)) - γ (uniformGridPt a b n k))
    (γ (uniformGridPt a b n ((k : ℕ) + 1)) - γ (uniformGridPt a b n k)))

/-- Definitional unfolding of `bilinearChordSum`. -/
lemma bilinearChordSum_def {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) :
    bilinearChordSum G = fun (γ : ℝ → E) (a b : ℝ) (n : ℕ) ↦
      ∑ k : Fin (n + 1), Real.sqrt (G (γ (uniformGridPt a b n k))
        (γ (uniformGridPt a b n ((k : ℕ) + 1)) - γ (uniformGridPt a b n k))
        (γ (uniformGridPt a b n ((k : ℕ) + 1)) - γ (uniformGridPt a b n k))) := by rfl

/-- Pointwise evaluation of `bilinearChordSum`. -/
lemma bilinearChordSum_apply {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (γ : ℝ → E) (a b : ℝ) (n : ℕ) :
    bilinearChordSum G γ a b n =
      ∑ k : Fin (n + 1), Real.sqrt (G (γ (uniformGridPt a b n k))
        (γ (uniformGridPt a b n ((k : ℕ) + 1)) - γ (uniformGridPt a b n k))
        (γ (uniformGridPt a b n ((k : ℕ) + 1)) - γ (uniformGridPt a b n k))) := by rfl

/-- Left Riemann sum for the metric speed `√(G (γ t) (γ' t) (γ' t))` along `[a, b]`. -/
noncomputable def bilinearRiemannSum {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (γ γ' : ℝ → E) (a b : ℝ) (n : ℕ) : ℝ :=
  ∑ k : Fin (n + 1), Real.sqrt (G (γ (uniformGridPt a b n k))
    (γ' (uniformGridPt a b n k)) (γ' (uniformGridPt a b n k))) * uniformStep a b n

/-- Definitional unfolding of `bilinearRiemannSum`. -/
lemma bilinearRiemannSum_def {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) :
    bilinearRiemannSum G = fun (γ γ' : ℝ → E) (a b : ℝ) (n : ℕ) ↦
      ∑ k : Fin (n + 1), Real.sqrt (G (γ (uniformGridPt a b n k))
        (γ' (uniformGridPt a b n k)) (γ' (uniformGridPt a b n k))) * uniformStep a b n := by rfl

/-- Pointwise evaluation of `bilinearRiemannSum`. -/
lemma bilinearRiemannSum_apply {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (γ γ' : ℝ → E) (a b : ℝ) (n : ℕ) :
    bilinearRiemannSum G γ γ' a b n =
      ∑ k : Fin (n + 1), Real.sqrt (G (γ (uniformGridPt a b n k))
        (γ' (uniformGridPt a b n k)) (γ' (uniformGridPt a b n k))) * uniformStep a b n := by rfl

/-- `bilinearRiemannSum` is the left Riemann sum of the metric speed function. -/
lemma bilinearRiemannSum_eq_riemannLeftSum {E : Type*}
    [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (γ γ' : ℝ → E) (a b : ℝ) (n : ℕ) :
    bilinearRiemannSum G γ γ' a b n =
      riemannLeftSum (fun t ↦ Real.sqrt (G (γ t) (γ' t) (γ' t))) a b n := by rfl

/-- Euclidean norm on `EuclideanSpace ℝ (Fin 3)` in terms of its three coordinates. -/
theorem euclideanSpace_fin3_norm_eq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ = Real.sqrt ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, add_assoc]

/-- Coordinate square-root expansion of `euclideanChordSum` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem euclideanChordSum_fin3_eq_coord_sqrt
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : ℝ) (n : ℕ) :
    euclideanChordSum γ a b n = ∑ k : Fin (n + 1), Real.sqrt
      ((γ (uniformGridPt a b n ((k : ℕ) + 1)) 0 - γ (uniformGridPt a b n k) 0) ^ 2 +
       (γ (uniformGridPt a b n ((k : ℕ) + 1)) 1 - γ (uniformGridPt a b n k) 1) ^ 2 +
       (γ (uniformGridPt a b n ((k : ℕ) + 1)) 2 - γ (uniformGridPt a b n k) 2) ^ 2) := by
  rw [euclideanChordSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [euclideanSpace_fin3_norm_eq]; simp only [PiLp.sub_apply]

/-- Equality between the chord-norm sum and the difference-quotient Riemann form on
`EuclideanSpace ℝ (Fin 3)` for `a < b`. -/
theorem euclideanChordSum_fin3_eq_quotient_form
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) {a b : ℝ} (hab : a < b) (n : ℕ) :
    euclideanChordSum γ a b n = ∑ k : Fin (n + 1), Real.sqrt
      (((γ (uniformGridPt a b n ((k : ℕ) + 1)) 0 - γ (uniformGridPt a b n k) 0) /
          uniformStep a b n) ^ 2 +
       ((γ (uniformGridPt a b n ((k : ℕ) + 1)) 1 - γ (uniformGridPt a b n k) 1) /
          uniformStep a b n) ^ 2 +
       ((γ (uniformGridPt a b n ((k : ℕ) + 1)) 2 - γ (uniformGridPt a b n k) 2) /
          uniformStep a b n) ^ 2) * uniformStep a b n := by
  rw [euclideanChordSum_fin3_eq_coord_sqrt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set h := uniformStep a b n
  have hpos : 0 < h := uniformStep_pos hab n
  set dx := γ (uniformGridPt a b n ((k : ℕ) + 1)) 0 - γ (uniformGridPt a b n k) 0
  set dy := γ (uniformGridPt a b n ((k : ℕ) + 1)) 1 - γ (uniformGridPt a b n k) 1
  set dz := γ (uniformGridPt a b n ((k : ℕ) + 1)) 2 - γ (uniformGridPt a b n k) 2
  have hid : (dx / h) ^ 2 + (dy / h) ^ 2 + (dz / h) ^ 2 =
      (dx ^ 2 + dy ^ 2 + dz ^ 2) / h ^ 2 := by field_simp [hpos.ne']
  rw [hid, Real.sqrt_div (by positivity), Real.sqrt_sq hpos.le, div_mul_cancel₀ _ hpos.ne']

end UniformPartitions

/-! ### 2. Convergence of Riemann sums, Euclidean chords, and metric chords -/

section Convergence

private lemma grid_subinterval_subset {a b : ℝ} (hab : a ≤ b) {n : ℕ} (k : Fin (n + 1)) :
    Set.Icc (uniformGridPt a b n k) (uniformGridPt a b n ((k : ℕ) + 1)) ⊆ Set.Icc a b :=
  Set.Icc_subset_Icc (uniformGridPt_mem_Icc hab k.isLt.le).1 (uniformGridPt_mem_Icc hab k.isLt).2

private lemma sum_const_step_eq (a b c : ℝ) (n : ℕ) :
    (∑ _k : Fin (n + 1), c * uniformStep a b n) = c * (b - a) := by
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, uniformStep_apply]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp [hne]

private lemma eventually_grid_oscillation_le {X : Type*} [PseudoMetricSpace X]
    {g : ℝ → X} {a b η : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Set.Icc a b)) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ k : Fin (n + 1),
      ∀ t ∈ Set.Icc (uniformGridPt a b n k) (uniformGridPt a b n ((k : ℕ) + 1)),
        dist (g t) (g (uniformGridPt a b n k)) ≤ η := by
  rcases Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) η hη with ⟨δ, hδ, hdist⟩
  refine ((tendsto_uniformStep_zero a b).eventually (eventually_lt_nhds hδ)).mono fun n hn ↦ ?_
  intro k t ht
  have hdt : dist t (uniformGridPt a b n k) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hle : t - uniformGridPt a b n k ≤ uniformStep a b n := by
      rw [← uniformGridPt_succ_sub a b n k]; linarith [ht.2]
    exact hle.trans_lt hn
  exact (hdist _ (grid_subinterval_subset hab k ht)
    _ (uniformGridPt_mem_Icc hab k.isLt.le) hdt).le

private lemma tendsto_finSum_sub_zero {a b : ℝ} (hab : a ≤ b) {A B : (n : ℕ) → Fin (n + 1) → ℝ}
    (hbound : ∀ ε' > 0,
      ∀ᶠ n in atTop, ∀ k : Fin (n + 1), ‖A n k - B n k‖ ≤ ε' * uniformStep a b n) :
    Tendsto (fun n ↦ (∑ k : Fin (n + 1), A n k) - ∑ k : Fin (n + 1), B n k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set ε' := ε / (b - a + 1); have hden : 0 < b - a + 1 := by linarith
  have hε' : 0 < ε' := div_pos hε hden
  rcases eventually_atTop.mp (hbound ε' hε') with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, ← Finset.sum_sub_distrib]
  have hlt : ε' * (b - a) < ε := by
    simpa only [ε', div_mul_cancel₀ _ hden.ne'] using
      mul_lt_mul_of_pos_left (show b - a < b - a + 1 by linarith) hε'
  have hsum : (∑ k : Fin (n + 1), ‖A n k - B n k‖) < ε :=
    (Finset.sum_le_sum fun k _ ↦ hN n hn k).trans_lt (by rwa [sum_const_step_eq])
  exact (norm_sum_le Finset.univ fun k : Fin (n + 1) ↦ A n k - B n k).trans_lt hsum

private lemma sum_intervalIntegral_grid {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (n : ℕ) :
    (∑ k : Fin (n + 1),
        ∫ t in uniformGridPt a b n k..uniformGridPt a b n ((k : ℕ) + 1), f t) =
      ∫ t in a..b, f t := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ ∫ t in uniformGridPt a b n k..uniformGridPt a b n (k + 1), f t) (n + 1)]
  have hint : ∀ k < n + 1,
      IntervalIntegrable f volume (uniformGridPt a b n k) (uniformGridPt a b n (k + 1)) := by
    intro k hk; refine (hf.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (uniformGridPt_mono hab n (Nat.le_succ k))]
    exact Set.Icc_subset_Icc (uniformGridPt_mem_Icc hab hk.le).1 (uniformGridPt_mem_Icc hab hk).2
  rw [intervalIntegral.sum_integral_adjacent_intervals hint,
    uniformGridPt_zero, uniformGridPt_last]

/-- Convergence of uniform left Riemann sums for any function continuous on `[a, b]` (`a ≤ b`). -/
theorem tendsto_riemannLeftSum_integral {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (riemannLeftSum f a b) atTop (𝓝 (∫ t in a..b, f t)) := by
  have hzero : Tendsto (fun n ↦ riemannLeftSum f a b n - ∫ t in a..b, f t) atTop (𝓝 0) := by
    have hrew : (fun n ↦ riemannLeftSum f a b n - ∫ t in a..b, f t) = fun n ↦
        (∑ k : Fin (n + 1), ∫ _t in uniformGridPt a b n k..uniformGridPt a b n ((k : ℕ) + 1),
          f (uniformGridPt a b n k)) -
        ∑ k : Fin (n + 1),
          ∫ t in uniformGridPt a b n k..uniformGridPt a b n ((k : ℕ) + 1), f t := by
      ext n; rw [riemannLeftSum_apply, ← sum_intervalIntegral_grid hab hf n]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, uniformGridPt_succ_sub, mul_comm]
    rw [hrew]
    refine tendsto_finSum_sub_zero hab fun ε' hε' ↦
      (eventually_grid_oscillation_le hab hf hε').mono fun n hosc k ↦ ?_
    have hsub : Set.uIcc (uniformGridPt a b n k) (uniformGridPt a b n ((k : ℕ) + 1)) ⊆
        Set.Icc a b := by
      rw [Set.uIcc_of_le (uniformGridPt_mono hab n (Nat.le_succ _))]
      exact grid_subinterval_subset hab k
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hf.mono hsub).intervalIntegrable]
    have hbound : ∀ t ∈ Set.uIoc (uniformGridPt a b n k) (uniformGridPt a b n ((k : ℕ) + 1)),
        ‖f (uniformGridPt a b n k) - f t‖ ≤ ε' := by
      intro t ht
      rw [Set.uIoc_of_le (uniformGridPt_mono hab n (Nat.le_succ _))] at ht
      simpa only [Real.norm_eq_abs, ← Real.dist_eq, dist_comm] using hosc k t ⟨ht.1.le, ht.2⟩
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rwa [uniformGridPt_succ_sub, abs_of_nonneg (uniformStep_nonneg hab n)] at hnorm
  simpa using hzero.add_const (∫ t in a..b, f t)

private lemma chord_sub_step_smul_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ γ' : ℝ → E} {a b η : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt γ (γ' t) (Set.Icc a b) t)
    {n : ℕ} (k : Fin (n + 1))
    (hη : ∀ t ∈ Set.Icc (uniformGridPt a b n k) (uniformGridPt a b n ((k : ℕ) + 1)),
      ‖γ' t - γ' (uniformGridPt a b n k)‖ ≤ η) :
    ‖(γ (uniformGridPt a b n ((k : ℕ) + 1)) - γ (uniformGridPt a b n k)) -
        uniformStep a b n • γ' (uniformGridPt a b n k)‖ ≤
      η * uniformStep a b n := by
  set t₀ := uniformGridPt a b n k
  set t₁ := uniformGridPt a b n ((k : ℕ) + 1)
  have hsub : Set.Icc t₀ t₁ ⊆ Set.Icc a b := grid_subinterval_subset hab k
  let g : ℝ → E := γ - fun t ↦ t • γ' t₀
  have hg_deriv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivWithinAt g (γ' t - γ' t₀) (Set.Icc t₀ t₁) t :=
    fun t ht ↦ by
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ s • γ' t₀) ((1 : ℝ) • γ' t₀) (Set.Icc t₀ t₁) t :=
        (hasDerivWithinAt_id t (Set.Icc t₀ t₁)).smul_const (γ' t₀)
      simpa only [one_smul] using ((hderiv t (hsub ht)).mono hsub).sub h2
  have hle_t : t₀ ≤ t₁ := uniformGridPt_mono hab n (Nat.le_succ _)
  have hmv := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hη
    (Set.left_mem_Icc.mpr hle_t) (Set.right_mem_Icc.mpr hle_t)
  have hdiff : g t₁ - g t₀ = (γ t₁ - γ t₀) - uniformStep a b n • γ' t₀ := by
    simp only [g, Pi.sub_apply, t₀, t₁]; rw [← uniformGridPt_succ_sub a b n k, sub_smul]; module
  have hdist : ‖t₁ - t₀‖ = uniformStep a b n := by
    rw [Real.norm_eq_abs, uniformGridPt_succ_sub, abs_of_nonneg (uniformStep_nonneg hab n)]
  rwa [hdiff, hdist] at hmv

/-- Convergence of polygonal Euclidean chord sums for `C¹` curves on `[a, b]` to the arc-length
integral `∫ t in a..b, ‖γ' t‖`. -/
theorem tendsto_euclideanChordSum_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ γ' : ℝ → E} {a b : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt γ (γ' t) (Set.Icc a b) t)
    (hcont : ContinuousOn γ' (Set.Icc a b)) :
    Tendsto (euclideanChordSum γ a b) atTop (𝓝 (∫ t in a..b, ‖γ' t‖)) := by
  have hriem := tendsto_riemannLeftSum_integral hab.le hcont.norm
  have hdiff : Tendsto (fun n ↦ euclideanChordSum γ a b n - riemannLeftSum (fun t ↦ ‖γ' t‖) a b n)
      atTop (𝓝 0) := by
    simp only [euclideanChordSum_apply, riemannLeftSum_apply]
    refine tendsto_finSum_sub_zero hab.le fun ε' hε' ↦
      (eventually_grid_oscillation_le hab.le hcont hε').mono fun n hosc k ↦ ?_
    have hmv := chord_sub_step_smul_norm_le hab.le hderiv k
      (fun t ht ↦ by simpa only [dist_eq_norm] using hosc k t ht)
    have hsmul : ‖γ' (uniformGridPt a b n k)‖ * uniformStep a b n =
        ‖uniformStep a b n • γ' (uniformGridPt a b n k)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (uniformStep_nonneg hab.le n), mul_comm]
    rw [hsmul]; exact (abs_norm_sub_norm_le _ _).trans hmv
  simpa using hdiff.add hriem

/-- `ContDiffOn ℝ 1` specialization of `tendsto_euclideanChordSum_integral`. -/
theorem tendsto_euclideanChordSum_integral_of_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b)) :
    Tendsto (euclideanChordSum γ a b) atTop
      (𝓝 (∫ t in a..b, ‖derivWithin γ (Set.Icc a b) t‖)) :=
  tendsto_euclideanChordSum_integral hab
    (fun t ht ↦ ((hγ.differentiableOn one_ne_zero) t ht).hasDerivWithinAt)
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)

/-- Convergence of the metric-speed Riemann sum `bilinearRiemannSum` to the Riemannian arc-length
integral `∫ t in a..b, Real.sqrt (G (γ t) (γ' t) (γ' t))`. -/
theorem tendsto_bilinearRiemannSum_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {γ γ' : ℝ → E} {a b : ℝ} (hab : a < b)
    (hG : ContinuousOn (fun t ↦ G (γ t)) (Set.Icc a b))
    (hγ' : ContinuousOn γ' (Set.Icc a b)) :
    Tendsto (bilinearRiemannSum G γ γ' a b) atTop
      (𝓝 (∫ t in a..b, Real.sqrt (G (γ t) (γ' t) (γ' t)))) :=
  tendsto_riemannLeftSum_integral hab.le
    (Real.continuous_sqrt.comp_continuousOn ((hG.clm_apply hγ').clm_apply hγ'))

/-- Convergence of polygonal metric chord sums `bilinearChordSum` to the Riemannian arc-length
integral `∫ t in a..b, Real.sqrt (G (γ t) (γ' t) (γ' t))` under positive semidefiniteness of `G`
along `γ`. -/
theorem tendsto_bilinearChordSum_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {γ γ' : ℝ → E} {a b : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt γ (γ' t) (Set.Icc a b) t)
    (hγ' : ContinuousOn γ' (Set.Icc a b))
    (hG : ContinuousOn (fun t ↦ G (γ t)) (Set.Icc a b))
    (hnn : ∀ t ∈ Set.Icc a b, ∀ v : E, 0 ≤ G (γ t) v v) :
    Tendsto (bilinearChordSum G γ a b) atTop
      (𝓝 (∫ t in a..b, Real.sqrt (G (γ t) (γ' t) (γ' t)))) := by
  have hriem := tendsto_bilinearRiemannSum_integral hab hG hγ'
  have hdiff : Tendsto (fun n ↦ bilinearChordSum G γ a b n - bilinearRiemannSum G γ γ' a b n)
      atTop (𝓝 0) := by
    simp only [bilinearChordSum_apply, bilinearRiemannSum_apply]
    refine tendsto_finSum_sub_zero hab.le fun ε' hε' ↦ ?_
    have hne_ab : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
    obtain ⟨t_G, _, ht_G⟩ := isCompact_Icc.exists_isMaxOn hne_ab hG.norm
    obtain ⟨t_v, _, ht_v⟩ := isCompact_Icc.exists_isMaxOn hne_ab hγ'.norm
    set C_G := ‖G (γ t_G)‖; set M := ‖γ' t_v‖; set B := C_G * (M + 1) ^ 2
    have hCG : 0 ≤ C_G := norm_nonneg _; have hM : 0 ≤ M := norm_nonneg _
    have huc_sqrt : UniformContinuousOn Real.sqrt (Set.Icc 0 B) :=
      isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_sqrt.continuousOn
    rcases Metric.uniformContinuousOn_iff.mp huc_sqrt ε' hε' with ⟨δ₁, hδ₁, hsqrt_dist⟩
    set K := 2 * C_G * (M + 1) + 1; have hK : 0 < K := by positivity
    set η := min 1 (δ₁ / (2 * K))
    have hη_pos : 0 < η := lt_min one_pos (div_pos hδ₁ (by positivity))
    refine (eventually_grid_oscillation_le hab.le hγ' hη_pos).mono fun n hosc k ↦ ?_
    set h := uniformStep a b n; have hstep_pos : 0 < h := uniformStep_pos hab n
    set tₖ := uniformGridPt a b n k; set tₖ₁ := uniformGridPt a b n ((k : ℕ) + 1)
    set vₖ : E := h⁻¹ • (γ tₖ₁ - γ tₖ)
    have htk_mem : tₖ ∈ Set.Icc a b := uniformGridPt_mem_Icc hab.le k.isLt.le
    have hG_chord : Real.sqrt (G (γ tₖ) (γ tₖ₁ - γ tₖ) (γ tₖ₁ - γ tₖ)) =
        Real.sqrt (G (γ tₖ) vₖ vₖ) * h := by
      have hsub : γ tₖ₁ - γ tₖ = h • vₖ := by
        simp only [vₖ, smul_smul, mul_inv_cancel₀ hstep_pos.ne', one_smul]
      rw [hsub]; simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← sq]
      rw [Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hstep_pos.le, mul_comm]
    have hmv : ‖(γ tₖ₁ - γ tₖ) - h • γ' tₖ‖ ≤ η * h := chord_sub_step_smul_norm_le hab.le hderiv
      k (fun t ht ↦ by simpa only [dist_eq_norm] using hosc k t ht)
    have hv_diff : ‖vₖ - γ' tₖ‖ ≤ η := by
      have h1 : vₖ - γ' tₖ = h⁻¹ • ((γ tₖ₁ - γ tₖ) - h • γ' tₖ) := by
        simp only [vₖ, smul_sub, smul_smul, inv_mul_cancel₀ hstep_pos.ne', one_smul]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hstep_pos.le)]
      have hmul := mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr hstep_pos.le)
      rwa [mul_comm η h, ← mul_assoc, inv_mul_cancel₀ hstep_pos.ne', one_mul] at hmul
    have hγ'tk_norm : ‖γ' tₖ‖ ≤ M := ht_v htk_mem
    have hvk_norm : ‖vₖ‖ ≤ M + 1 := by
      have := norm_le_norm_sub_add vₖ (γ' tₖ); linarith [min_le_left (1 : ℝ) (δ₁ / (2 * K))]
    have hGtk_norm : ‖G (γ tₖ)‖ ≤ C_G := ht_G htk_mem
    have hG_quad_le : ∀ u : E, ‖u‖ ≤ M + 1 → G (γ tₖ) u u ≤ B := fun u hu ↦ by
      have h2 := (le_abs_self (G (γ tₖ) u u)).trans (ContinuousLinearMap.le_opNorm₂ (G (γ tₖ)) u u)
      have h3 : ‖G (γ tₖ)‖ * ‖u‖ * ‖u‖ ≤ C_G * (M + 1) * (M + 1) := by gcongr
      linarith [show C_G * (M + 1) * (M + 1) = B by ring]
    have hmem1 : G (γ tₖ) vₖ vₖ ∈ Set.Icc 0 B := ⟨hnn tₖ htk_mem vₖ, hG_quad_le vₖ hvk_norm⟩
    have hmem2 : G (γ tₖ) (γ' tₖ) (γ' tₖ) ∈ Set.Icc 0 B :=
      ⟨hnn tₖ htk_mem (γ' tₖ), hG_quad_le (γ' tₖ) (hγ'tk_norm.trans (by linarith))⟩
    have hquad_diff : |G (γ tₖ) vₖ vₖ - G (γ tₖ) (γ' tₖ) (γ' tₖ)| < δ₁ := by
      have hid : G (γ tₖ) vₖ vₖ - G (γ tₖ) (γ' tₖ) (γ' tₖ) =
          G (γ tₖ) (vₖ - γ' tₖ) vₖ + G (γ tₖ) (γ' tₖ) (vₖ - γ' tₖ) := by
        simp only [map_sub, sub_apply]; ring
      have ht1 : |G (γ tₖ) (vₖ - γ' tₖ) vₖ| ≤ C_G * η * (M + 1) :=
        (ContinuousLinearMap.le_opNorm₂ (G (γ tₖ)) _ _).trans (by gcongr)
      have ht2 : |G (γ tₖ) (γ' tₖ) (vₖ - γ' tₖ)| ≤ C_G * (M + 1) * η :=
        (ContinuousLinearMap.le_opNorm₂ (G (γ tₖ)) _ _).trans
          (by gcongr; exact hγ'tk_norm.trans (by linarith))
      have hle_K : |G (γ tₖ) (vₖ - γ' tₖ) vₖ + G (γ tₖ) (γ' tₖ) (vₖ - γ' tₖ)| ≤ K * η := by
        have h2K : (2 * C_G * (M + 1)) * η ≤ K * η :=
          mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
        linarith [abs_add_le (G (γ tₖ) (vₖ - γ' tₖ) vₖ) (G (γ tₖ) (γ' tₖ) (vₖ - γ' tₖ))]
      have hη_K : K * η ≤ δ₁ / 2 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le).trans_eq (by field_simp [hK.ne'])
      rw [hid]; exact lt_of_le_of_lt (hle_K.trans hη_K) (half_lt_self hδ₁)
    have hsqrt_le :
        |Real.sqrt (G (γ tₖ) vₖ vₖ) - Real.sqrt (G (γ tₖ) (γ' tₖ) (γ' tₖ))| ≤ ε' := by
      rw [← Real.dist_eq]; exact (hsqrt_dist _ hmem1 _ hmem2 (by rwa [Real.dist_eq])).le
    rw [hG_chord, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hstep_pos.le]
    exact mul_le_mul_of_nonneg_right hsqrt_le hstep_pos.le
  simpa using hdiff.add hriem

/-- `ContDiffOn ℝ 1` specialization of `tendsto_bilinearChordSum_integral`. -/
theorem tendsto_bilinearChordSum_integral_of_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → E →L[ℝ] E →L[ℝ] ℝ}
    {γ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 γ (Set.Icc a b))
    (hG : ContinuousOn (fun t ↦ G (γ t)) (Set.Icc a b))
    (hnn : ∀ t ∈ Set.Icc a b, ∀ v : E, 0 ≤ G (γ t) v v) :
    Tendsto (bilinearChordSum G γ a b) atTop
      (𝓝 (∫ t in a..b, Real.sqrt (G (γ t) (derivWithin γ (Set.Icc a b) t)
        (derivWithin γ (Set.Icc a b) t)))) := by
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivWithinAt γ (derivWithin γ (Set.Icc a b) t) (Set.Icc a b) t := fun t ht ↦
    ((hγ.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
  exact tendsto_bilinearChordSum_integral hab hderiv
    (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl) hG hnn

end Convergence

/-! ### 3. Coupled second-order ODE to first-order RK4 discretization -/

section SecondOrderRK4

/-- First-order vector field `(t, (γ, α)) ↦ (α, accel γ α)` corresponding to a second-order
autonomous ODE `γ'' = accel γ γ'` on `E × E`. -/
def secondOrderVF {E : Type*} (accel : E → E → E) : ℝ → E × E → E × E :=
  fun _ z ↦ (z.2, accel z.1 z.2)

/-- Definitional unfolding of `secondOrderVF`. -/
lemma secondOrderVF_def {E : Type*} (accel : E → E → E) :
    secondOrderVF accel = fun _ (z : E × E) ↦ (z.2, accel z.1 z.2) := by rfl

/-- Pointwise evaluation of `secondOrderVF`. -/
@[simp, grind =] lemma secondOrderVF_apply {E : Type*} (accel : E → E → E)
    (t : ℝ) (z : E × E) : secondOrderVF accel t z = (z.2, accel z.1 z.2) := by rfl

section StageUnpacking

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [AddCommGroup E] [Module ℝ E] in
/-- First RK4 stage for `secondOrderVF accel`: `(α, accel γ α)`. -/
theorem rk4Stage1_secondOrderVF (accel : E → E → E) (t : ℝ) (γ α : E) :
    rk4Stage1 (secondOrderVF accel) t (γ, α) = (α, accel γ α) := by simp [rk4Stage1_apply]

/-- Second RK4 stage for `secondOrderVF accel`: position uses velocity stage `α + (h / 2) • x₁`
while velocity evaluates `accel` at `(γ + (h / 2) • k₁, α + (h / 2) • x₁)`. -/
theorem rk4Stage2_secondOrderVF (accel : E → E → E) (h t : ℝ) (γ α : E) :
    rk4Stage2 (secondOrderVF accel) h t (γ, α) =
      (α + (h / 2) • (rk4Stage1 (secondOrderVF accel) t (γ, α)).2,
       accel (γ + (h / 2) • (rk4Stage1 (secondOrderVF accel) t (γ, α)).1)
         (α + (h / 2) • (rk4Stage1 (secondOrderVF accel) t (γ, α)).2)) := by
  simp [rk4Stage2_apply, rk4Stage1_apply]

/-- Third RK4 stage for `secondOrderVF accel`: position uses velocity stage `α + (h / 2) • x₂`
while velocity evaluates `accel` at `(γ + (h / 2) • k₂, α + (h / 2) • x₂)`. -/
theorem rk4Stage3_secondOrderVF (accel : E → E → E) (h t : ℝ) (γ α : E) :
    rk4Stage3 (secondOrderVF accel) h t (γ, α) =
      (α + (h / 2) • (rk4Stage2 (secondOrderVF accel) h t (γ, α)).2,
       accel (γ + (h / 2) • (rk4Stage2 (secondOrderVF accel) h t (γ, α)).1)
         (α + (h / 2) • (rk4Stage2 (secondOrderVF accel) h t (γ, α)).2)) := by
  simp [rk4Stage3_apply]

/-- Fourth RK4 stage for `secondOrderVF accel`: position uses velocity stage `α + h • x₃`
while velocity evaluates `accel` at `(γ + h • k₃, α + h • x₃)`. -/
theorem rk4Stage4_secondOrderVF (accel : E → E → E) (h t : ℝ) (γ α : E) :
    rk4Stage4 (secondOrderVF accel) h t (γ, α) =
      (α + h • (rk4Stage3 (secondOrderVF accel) h t (γ, α)).2,
       accel (γ + h • (rk4Stage3 (secondOrderVF accel) h t (γ, α)).1)
         (α + h • (rk4Stage3 (secondOrderVF accel) h t (γ, α)).2)) := by
  simp [rk4Stage4_apply]

/-- One-step RK4 update for `secondOrderVF accel` split into position and velocity updates. -/
theorem rk4Step_secondOrderVF (accel : E → E → E) (h t : ℝ) (γ α : E) :
    rk4Step (secondOrderVF accel) h t (γ, α) =
      (γ + (h / 6 : ℝ) • ((rk4Stage1 (secondOrderVF accel) t (γ, α)).1 +
          (2 : ℝ) • (rk4Stage2 (secondOrderVF accel) h t (γ, α)).1 +
          (2 : ℝ) • (rk4Stage3 (secondOrderVF accel) h t (γ, α)).1 +
          (rk4Stage4 (secondOrderVF accel) h t (γ, α)).1),
       α + (h / 6 : ℝ) • ((rk4Stage1 (secondOrderVF accel) t (γ, α)).2 +
          (2 : ℝ) • (rk4Stage2 (secondOrderVF accel) h t (γ, α)).2 +
          (2 : ℝ) • (rk4Stage3 (secondOrderVF accel) h t (γ, α)).2 +
          (rk4Stage4 (secondOrderVF accel) h t (γ, α)).2)) := by
  rw [rk4Step_eq_add_div_six_smul]; rfl

/-- At step size `h = 0`, `rk4Step` on `secondOrderVF accel` leaves `(γ, α)` unchanged. -/
theorem rk4Step_secondOrderVF_zero_step (accel : E → E → E) (t : ℝ) (γ α : E) :
    rk4Step (secondOrderVF accel) 0 t (γ, α) = (γ, α) := rk4Step_zero _ t (γ, α)

/-- `rk4Trajectory` for `secondOrderVF accel` is independent of initial time `x0`. -/
theorem rk4Trajectory_secondOrderVF_autonomous (accel : E → E → E)
    (h x₁ x₂ : ℝ) (z0 : E × E) (k : ℕ) :
    rk4Trajectory (secondOrderVF accel) h x₁ z0 k =
      rk4Trajectory (secondOrderVF accel) h x₂ z0 k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [rk4Trajectory_succ, rk4Trajectory_succ, ih]
    exact rk4Step_autonomous_eq (fun z ↦ (z.2, accel z.1 z.2)) h _ _ _

/-- With `h = uniformStep a b n`, `n + 1` steps reach endpoint `a + (n + 1) * h = b`. -/
theorem rk4Trajectory_secondOrderVF_time (a b : ℝ) (n : ℕ) :
    a + ((n + 1 : ℕ) : ℝ) * uniformStep a b n = b := by
  simpa only [uniformGridPt_apply] using uniformGridPt_last a b n

/-- Equilibrium preservation: if `accel γ0 0 = 0`, the trajectory stays at `(γ0, 0)`. -/
theorem rk4Trajectory_secondOrderVF_equilibrium {accel : E → E → E} {γ0 : E}
    (h0 : accel γ0 0 = 0) (h x0 : ℝ) (k : ℕ) :
    rk4Trajectory (secondOrderVF accel) h x0 (γ0, 0) k = (γ0, 0) :=
  rk4Trajectory_eq_self_of_equilibrium (fun _ ↦ by simp [h0]) h x0 k

/-- One-step RK4 update for zero acceleration advances position by `h • α` and keeps `α`. -/
theorem rk4Step_secondOrderVF_zeroAccel (h t : ℝ) (γ α : E) :
    rk4Step (secondOrderVF (fun _ _ ↦ (0 : E))) h t (γ, α) = (γ + h • α, α) := by
  rw [rk4Step_secondOrderVF, rk4Stage4_secondOrderVF, rk4Stage3_secondOrderVF,
    rk4Stage2_secondOrderVF, rk4Stage1_secondOrderVF]
  simp only [smul_zero, add_zero]
  refine Prod.ext ?_ rfl; dsimp; module

/-- Multi-step RK4 trajectory for zero acceleration follows `(γ0 + (k * h) • α0, α0)`. -/
theorem rk4Trajectory_secondOrderVF_zeroAccel (h x0 : ℝ) (γ0 α0 : E) (k : ℕ) :
    rk4Trajectory (secondOrderVF (fun _ _ ↦ (0 : E))) h x0 (γ0, α0) k =
      (γ0 + ((k : ℝ) * h) • α0, α0) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [rk4Trajectory_succ, ih, rk4Step_secondOrderVF_zeroAccel]
    refine Prod.ext ?_ rfl; dsimp; push_cast; module

/-- Discrete Riemannian arc length of an RK4 trajectory over `[a, b]` with `n + 1` steps, using
the metric speed `√(G (z_k.1) (z_k.2, z_k.2))` evaluated along the numerical trajectory `z`. -/
noncomputable def rk4DiscreteRiemannLength [TopologicalSpace E] (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (vf : ℝ → E × E → E × E) (a b : ℝ) (n : ℕ) (γ0 α0 : E) : ℝ :=
  ∑ k : Fin (n + 1), Real.sqrt (G (rk4Trajectory vf (uniformStep a b n) a (γ0, α0) k).1
    (rk4Trajectory vf (uniformStep a b n) a (γ0, α0) k).2
    (rk4Trajectory vf (uniformStep a b n) a (γ0, α0) k).2) * uniformStep a b n

/-- Definitional unfolding of `rk4DiscreteRiemannLength`. -/
lemma rk4DiscreteRiemannLength_def [TopologicalSpace E] (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (vf : ℝ → E × E → E × E) :
    rk4DiscreteRiemannLength G vf = fun (a b : ℝ) (n : ℕ) (γ0 α0 : E) ↦
      ∑ k : Fin (n + 1), Real.sqrt (G (rk4Trajectory vf (uniformStep a b n) a (γ0, α0) k).1
        (rk4Trajectory vf (uniformStep a b n) a (γ0, α0) k).2
        (rk4Trajectory vf (uniformStep a b n) a (γ0, α0) k).2) * uniformStep a b n := by rfl

/-- Pointwise evaluation of `rk4DiscreteRiemannLength`. -/
lemma rk4DiscreteRiemannLength_apply [TopologicalSpace E] (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (vf : ℝ → E × E → E × E) (a b : ℝ) (n : ℕ) (γ0 α0 : E) :
    rk4DiscreteRiemannLength G vf a b n γ0 α0 =
      ∑ k : Fin (n + 1), Real.sqrt (G (rk4Trajectory vf (uniformStep a b n) a (γ0, α0) k).1
        (rk4Trajectory vf (uniformStep a b n) a (γ0, α0) k).2
        (rk4Trajectory vf (uniformStep a b n) a (γ0, α0) k).2) * uniformStep a b n := by rfl

/-- On a degenerate interval `[a, a]`, `rk4DiscreteRiemannLength` vanishes. -/
@[simp, grind =] theorem rk4DiscreteRiemannLength_self [TopologicalSpace E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (vf : ℝ → E × E → E × E) (a : ℝ) (n : ℕ) (γ0 α0 : E) :
    rk4DiscreteRiemannLength G vf a a n γ0 α0 = 0 := by
  simp [rk4DiscreteRiemannLength_apply]

/-- For an equilibrium state `(γ0, 0)` with `accel γ0 0 = 0`, `rk4DiscreteRiemannLength` vanishes
for any step count `n`. -/
theorem rk4DiscreteRiemannLength_equilibrium [TopologicalSpace E]
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) {accel : E → E → E} {γ0 : E}
    (h0 : accel γ0 0 = 0) (a b : ℝ) (n : ℕ) :
    rk4DiscreteRiemannLength G (secondOrderVF accel) a b n γ0 0 = 0 := by
  rw [rk4DiscreteRiemannLength_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [rk4Trajectory_secondOrderVF_equilibrium h0]; simp

/-- For zero acceleration and a constant bilinear metric `G = fun _ ↦ B`,
`rk4DiscreteRiemannLength` equals `(b - a) * Real.sqrt (B α0 α0)`. -/
theorem rk4DiscreteRiemannLength_zeroAccel_constMetric [TopologicalSpace E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (a b : ℝ) (n : ℕ) (γ0 α0 : E) :
    rk4DiscreteRiemannLength (fun _ ↦ B) (secondOrderVF (fun _ _ ↦ (0 : E))) a b n γ0 α0 =
      (b - a) * Real.sqrt (B α0 α0) := by
  rw [rk4DiscreteRiemannLength_apply]
  simp only [rk4Trajectory_secondOrderVF_zeroAccel, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, uniformStep_apply]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp [hne]

end StageUnpacking

/-- For zero acceleration on an inner product space with the flat Euclidean metric
`G = fun _ ↦ innerSL ℝ`, `rk4DiscreteRiemannLength` equals `(b - a) * ‖α0‖`. -/
theorem rk4DiscreteRiemannLength_zeroAccel_innerSL {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (n : ℕ) (γ0 α0 : E) :
    rk4DiscreteRiemannLength (fun _ ↦ innerSL ℝ)
        (secondOrderVF (fun _ _ ↦ (0 : E))) a b n γ0 α0 =
      (b - a) * ‖α0‖ := by
  rw [rk4DiscreteRiemannLength_zeroAccel_constMetric, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg α0)]

end SecondOrderRK4

end Papers.arxiv_2111_03905
