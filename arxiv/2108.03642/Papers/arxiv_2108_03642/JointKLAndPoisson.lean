module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Toader, Jerome Boulanger, Yury
   Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan, "Image
   reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise",
   arXiv:2108.03642 (v1), https://arxiv.org/abs/2108.03642. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2108_03642.PrimalDualSplitting
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Joint Kullback-Leibler Proximal and Conjugate Operators and Poisson Discrepancy

This module formalizes the pixelwise proximal operator and Newton iteration for the discrete joint
Kullback-Leibler divergence (Section 4.2), the pixelwise convex conjugate and Karush-Kuhn-Tucker
optimality system for the box-constrained discrete joint Kullback-Leibler divergence (Section 4.3),
and the asymptotic Poisson Kullback-Leibler discrepancy expectation `𝔼[F(Y_β)] = 1 + O(1 / β)` of
Lemma 10 (Section 5.1) from `arXiv:2108.03642v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_03642.jointKLProxObj`, `Papers.arxiv_2108_03642.jointKLProxERealObj`,
  `Papers.arxiv_2108_03642.discreteJointKL_add_sq_norm_eq_sum`, and
  `Papers.arxiv_2108_03642.isMinOn_discreteJointKLProx_iff`: pixelwise decomposition and
  separability of the `N`-pixel discrete joint KL proximal problem.
* `Papers.arxiv_2108_03642.deriv_jointKLProxObj_u`,
  `Papers.arxiv_2108_03642.deriv_jointKLProxObj_v`,
  `Papers.arxiv_2108_03642.jointKLProx_stationary_iff_decoupled`,
  `Papers.arxiv_2108_03642.jointKLProxResidual`, `Papers.arxiv_2108_03642.jointKLNewtonStep`,
  `Papers.arxiv_2108_03642.jointKLNewtonStep_eq_sub_div_deriv`,
  `Papers.arxiv_2108_03642.existsUnique_pos_jointKLProxResidual_eq_zero`,
  `Papers.arxiv_2108_03642.existsUnique_pos_jointKLProxResidual_of_pos_nonneg`, and
  `Papers.arxiv_2108_03642.isMinOn_jointKLProxERealObj_of_residual_eq_zero`: decoupled gradient
  equations, Newton step, sharp positive-root existence and uniqueness, and global optimality.
* `Papers.arxiv_2108_03642.jointKLConjObj`, `Papers.arxiv_2108_03642.discreteBoxKLConjugate`,
  `Papers.arxiv_2108_03642.discreteBoxKLConjugate_eq_sum`,
  `Papers.arxiv_2108_03642.jointKLBoxConstraint`,
  `Papers.arxiv_2108_03642.jointKLConj_kkt_stationarity_iff`, and
  `Papers.arxiv_2108_03642.isMaxOn_jointKLConjObj_iff_kkt`: separability and necessary and
  sufficient KKT optimality conditions for the box-constrained joint KL convex conjugate.
* `Papers.arxiv_2108_03642.poissonKLDiscrepancy`,
  `Papers.arxiv_2108_03642.integrable_poissonKLDiscrepancy`,
  `Papers.arxiv_2108_03642.integral_poissonKLDiscrepancy_sub_one_bounds`,
  `Papers.arxiv_2108_03642.abs_integral_poissonKLDiscrepancy_sub_one_le`, and
  `Papers.arxiv_2108_03642.integral_poissonKLDiscrepancy_sub_one_isBigO`: integrability,
  quantitative Taylor-moment bounds, and `𝔼[F(Y_β)] = 1 + O(1 / β)` asymptotics (Lemma 10).

## Source correspondence

* `arXiv:2108.03642v1`, Section 4.2 (``): ``, pixelwise
  proximal objective `Φ`, decoupled stationary system, and ``.
* `arXiv:2108.03642v1`, Section 4.3 (``): ``,
  ``, and ``.
* `arXiv:2108.03642v1`, Section 5.1 (``): `` (Lemma 10).

## Formalization Notes

None. Minor formalization notes: in ``, the unnumbered display swaps the argument
order of `D_{KL}` relative to `\eqref{eq:discrete dkl}` while writing the identical integrand
`u_j - v_j + v_j log(v_j / u_j)`. The interior stationary root `v_j > 0` of `\eqref{eq:newton v}`
exists if and only if `γ (1 - e^{v_j^* / γ}) < u_j^*` (in particular for all `u_j^* > 0` and
`v_j^* ≥ 0`).
-/

public section

namespace Papers.arxiv_2108_03642

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology InnerProductSpace

private lemma finset_sum_ereal_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, EReal.coe_add]

private lemma finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma finset_ereal_ne_top_of_sum_ne_top {ι : Type*} [Fintype ι] {f : ι → EReal}
    (hf : ∀ i, f i ≠ ⊥) (hsum : (∑ i : ι, f i) ≠ ⊤) (i : ι) : f i ≠ ⊤ := fun ht ↦ hsum <| by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ht]
  exact EReal.top_add_of_ne_bot (finset_sum_ereal_ne_bot _ fun j _ ↦ hf j)

/-! ### Section 4.2: Proximal Operator of the Joint KL Divergence and Newton's Method -/

/-- Scalar proximal objective `Φ(u, v) = u - v + v log(v / u) + ((u - u^*)^2 + (v - v^*)^2) / (2 γ)`
for a single pixel of the joint KL proximal map. -/
noncomputable def jointKLProxObj (γ u_star v_star u v : ℝ) : ℝ :=
  u - v + v * Real.log (v / u) + ((u - u_star) ^ 2 + (v - v_star) ^ 2) / (2 * γ)

theorem jointKLProxObj_def (γ u_star v_star : ℝ) :
    jointKLProxObj γ u_star v_star = fun u v ↦
      u - v + v * Real.log (v / u) + ((u - u_star) ^ 2 + (v - v_star) ^ 2) / (2 * γ) := (rfl)

@[simp] theorem jointKLProxObj_apply (γ u_star v_star u v : ℝ) :
    jointKLProxObj γ u_star v_star u v =
      u - v + v * Real.log (v / u) + ((u - u_star) ^ 2 + (v - v_star) ^ 2) / (2 * γ) := (rfl)

/-- Extended-real scalar proximal objective extending `jointKLProxObj` by `⊤` outside the joint KL
domain. -/
noncomputable def jointKLProxERealObj (γ u_star v_star u v : ℝ) : EReal :=
  scalarJointKL v u + ((((u - u_star) ^ 2 + (v - v_star) ^ 2) / (2 * γ) : ℝ) : EReal)

theorem jointKLProxERealObj_def (γ u_star v_star : ℝ) :
    jointKLProxERealObj γ u_star v_star = fun u v ↦
      scalarJointKL v u + ((((u - u_star) ^ 2 + (v - v_star) ^ 2) / (2 * γ) : ℝ) : EReal) := (rfl)

@[simp] theorem jointKLProxERealObj_apply (γ u_star v_star u v : ℝ) :
    jointKLProxERealObj γ u_star v_star u v =
      scalarJointKL v u + ((((u - u_star) ^ 2 + (v - v_star) ^ 2) / (2 * γ) : ℝ) : EReal) := (rfl)

theorem jointKLProxERealObj_of_pos (γ u_star v_star : ℝ) {u v : ℝ} (hv : 0 ≤ v) (hu : 0 < u) :
    jointKLProxERealObj γ u_star v_star u v =
      ((jointKLProxObj γ u_star v_star u v : ℝ) : EReal) := by
  rw [jointKLProxERealObj_apply, scalarJointKL_of_pos hv hu, ← EReal.coe_add, jointKLProxObj_apply]

theorem jointKLProxERealObj_ne_bot (γ u_star v_star u v : ℝ) :
    jointKLProxERealObj γ u_star v_star u v ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨scalarJointKL_ne_bot v u, EReal.coe_ne_bot _⟩

/-- Pixelwise decomposition of the `N`-pixel discrete joint KL proximal objective. -/
theorem discreteJointKL_add_sq_norm_eq_sum {N : ℕ} (γ : ℝ)
    (u_star v_star u v : EuclideanSpace ℝ (Fin N)) :
    discreteJointKL N v u +
        ((‖WithLp.toLp 2 (u, v) - WithLp.toLp 2 (u_star, v_star)‖ ^ 2 / (2 * γ) : ℝ) : EReal) =
      ∑ j : Fin N, jointKLProxERealObj γ (u_star j) (v_star j) (u j) (v j) := by
  have hnorm : ‖WithLp.toLp 2 (u, v) - WithLp.toLp 2 (u_star, v_star)‖ ^ 2 / (2 * γ) =
      ∑ j : Fin N, (((u j - u_star j) ^ 2 + (v j - v_star j) ^ 2) / (2 * γ)) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change (‖u - u_star‖ ^ 2 + ‖v - v_star‖ ^ 2) / (2 * γ) = _
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [discreteJointKL_apply, hnorm, ← finset_sum_ereal_coe, ← Finset.sum_add_distrib]; rfl

/-- Pixelwise separability of the discrete joint KL proximal minimization problem: `(u, v)`
minimizes the `N`-pixel joint proximal objective if and only if each pixel `(u_j, v_j)` minimizes
`jointKLProxERealObj γ (u_star j) (v_star j)`. -/
theorem isMinOn_discreteJointKLProx_iff {N : ℕ} (γ : ℝ)
    (u_star v_star u v : EuclideanSpace ℝ (Fin N)) :
    IsMinOn (fun w : WithLp 2 (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) ↦
        discreteJointKL N w.ofLp.2 w.ofLp.1 +
          ((‖w - WithLp.toLp 2 (u_star, v_star)‖ ^ 2 / (2 * γ) : ℝ) : EReal))
      univ (WithLp.toLp 2 (u, v)) ↔
      ∀ j : Fin N, IsMinOn
        (fun p : ℝ × ℝ ↦ jointKLProxERealObj γ (u_star j) (v_star j) p.1 p.2) univ (u j, v j) := by
  classical
  constructor
  · intro hmin j₀ ⟨u', v'⟩ _
    have h0_top : discreteJointKL N 0 0 +
        ((‖WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin N)), (0 : EuclideanSpace ℝ (Fin N))) -
          WithLp.toLp 2 (u_star, v_star)‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≠ ⊤ := by
      simp [discreteJointKL_apply]
    have hsum_top : (∑ j : Fin N, jointKLProxERealObj γ (u_star j) (v_star j) (u j) (v j)) ≠ ⊤ :=
      ne_top_of_le_ne_top h0_top
        (discreteJointKL_add_sq_norm_eq_sum γ u_star v_star u v ▸
          hmin (mem_univ (WithLp.toLp 2 (0, 0))))
    have hj_top := finset_ereal_ne_top_of_sum_ne_top
      (fun k ↦ jointKLProxERealObj_ne_bot γ (u_star k) (v_star k) (u k) (v k)) hsum_top
    let u_upd : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Function.update u.ofLp j₀ u')
    let v_upd : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Function.update v.ofLp j₀ v')
    have hcmp := hmin (mem_univ (WithLp.toLp 2 (u_upd, v_upd)))
    change discreteJointKL N v u +
        ((‖WithLp.toLp 2 (u, v) - WithLp.toLp 2 (u_star, v_star)‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≤
      discreteJointKL N v_upd u_upd +
        ((‖WithLp.toLp 2 (u_upd, v_upd) - WithLp.toLp 2 (u_star, v_star)‖ ^ 2 / (2 * γ) : ℝ) :
          EReal) at hcmp
    rw [discreteJointKL_add_sq_norm_eq_sum, discreteJointKL_add_sq_norm_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hcmp
    set rest := ∑ j ∈ Finset.univ.erase j₀,
      (jointKLProxERealObj γ (u_star j) (v_star j) (u j) (v j)).toReal
    have herase₁ : ∑ j ∈ Finset.univ.erase j₀,
        jointKLProxERealObj γ (u_star j) (v_star j) (u j) (v j) = (rest : EReal) := by
      rw [← finset_sum_ereal_coe]
      exact Finset.sum_congr rfl fun j _ ↦
        (EReal.coe_toReal (hj_top j) (jointKLProxERealObj_ne_bot _ _ _ _ _)).symm
    have herase₂ : ∑ j ∈ Finset.univ.erase j₀,
        jointKLProxERealObj γ (u_star j) (v_star j) (u_upd j) (v_upd j) = (rest : EReal) :=
      herase₁ ▸ Finset.sum_congr rfl fun j hj ↦ by simp [u_upd, v_upd, Finset.ne_of_mem_erase hj]
    rw [herase₁, herase₂, show u_upd j₀ = u' from Function.update_self j₀ u' u.ofLp,
      show v_upd j₀ = v' from Function.update_self j₀ v' v.ofLp] at hcmp
    exact (EReal.addLECancellable_coe rest).add_le_add_iff_right.mp hcmp
  · intro hmin w _
    change discreteJointKL N v u +
        ((‖WithLp.toLp 2 (u, v) - WithLp.toLp 2 (u_star, v_star)‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≤
      discreteJointKL N w.ofLp.2 w.ofLp.1 +
        ((‖WithLp.toLp 2 (w.ofLp.1, w.ofLp.2) - WithLp.toLp 2 (u_star, v_star)‖ ^ 2 /
          (2 * γ) : ℝ) : EReal)
    rw [discreteJointKL_add_sq_norm_eq_sum, discreteJointKL_add_sq_norm_eq_sum]
    exact Finset.sum_le_sum fun j _ ↦ hmin j (mem_univ (w.ofLp.1 j, w.ofLp.2 j))

private lemma hasDerivAt_jointKLProxObj_u {γ u_star v_star u v : ℝ} (hγ : 0 < γ)
    (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (fun u' ↦ jointKLProxObj γ u_star v_star u' v)
      (1 - v / u + (u - u_star) / γ) u := by
  have heq : (fun u' ↦ u' - v + v * (Real.log v - Real.log u') +
      ((u' - u_star) ^ 2 + (v - v_star) ^ 2) / (2 * γ)) =ᶠ[𝓝 u]
      (fun u' ↦ jointKLProxObj γ u_star v_star u' v) := by
    filter_upwards [Ioi_mem_nhds hu] with u' hu'
    simp [jointKLProxObj_apply, Real.log_div hv.ne' hu'.ne']
  exact (((((hasDerivAt_id' u).sub_const v).add
    (((Real.hasDerivAt_log hu.ne').const_sub (Real.log v)).const_mul v)).congr_deriv (by ring)).add
    ((((((hasDerivAt_id' u).sub_const u_star).pow 2).add_const
      ((v - v_star) ^ 2)).div_const (2 * γ)).congr_deriv
      (by have := hγ.ne'; push_cast; field_simp))).congr_of_eventuallyEq heq.symm

private lemma hasDerivAt_jointKLProxObj_v {γ u_star v_star u v : ℝ} (hγ : 0 < γ)
    (hu : 0 < u) (hv : 0 < v) :
    HasDerivAt (fun v' ↦ jointKLProxObj γ u_star v_star u v')
      (Real.log v - Real.log u + (v - v_star) / γ) v := by
  have heq : (fun v' ↦ u - v' + v' * Real.log v' - v' * Real.log u +
      ((u - u_star) ^ 2 + (v' - v_star) ^ 2) / (2 * γ)) =ᶠ[𝓝 v]
      (fun v' ↦ jointKLProxObj γ u_star v_star u v') := by
    filter_upwards [Ioi_mem_nhds hv] with v' hv'
    rw [jointKLProxObj_apply, Real.log_div hv'.ne' hu.ne']; ring
  exact ((((((hasDerivAt_id' v).const_sub u).add
      ((hasDerivAt_id' v).mul (Real.hasDerivAt_log hv.ne'))).sub
      ((hasDerivAt_id' v).mul_const (Real.log u))).congr_deriv
      (by rw [mul_inv_cancel₀ hv.ne']; ring)).add
    ((((((hasDerivAt_id' v).sub_const v_star).pow 2).const_add
      ((u - u_star) ^ 2)).div_const (2 * γ)).congr_deriv
      (by have := hγ.ne'; push_cast; field_simp))).congr_of_eventuallyEq heq.symm

/-- Partial derivative of `jointKLProxObj` with respect to `u` on `(0, ∞)²`. -/
theorem deriv_jointKLProxObj_u {γ u_star v_star u v : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hv : 0 < v) :
    deriv (fun u' ↦ jointKLProxObj γ u_star v_star u' v) u = 1 - v / u + (u - u_star) / γ :=
  (hasDerivAt_jointKLProxObj_u hγ hu hv).deriv

/-- Partial derivative of `jointKLProxObj` with respect to `v` on `(0, ∞)²`. -/
theorem deriv_jointKLProxObj_v {γ u_star v_star u v : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hv : 0 < v) :
    deriv (fun v' ↦ jointKLProxObj γ u_star v_star u v') v =
      Real.log v - Real.log u + (v - v_star) / γ :=
  (hasDerivAt_jointKLProxObj_v hγ hu hv).deriv

/-- Equivalence of the interior stationary system `∂_u Φ(u, v) = 0 ∧ ∂_v Φ(u, v) = 0` with the
decoupled scalar root equation in `v` and explicit elimination `u = v e^{(v - v^*) / γ}`. -/
theorem jointKLProx_stationary_iff_decoupled {γ u_star v_star u v : ℝ} (hγ : 0 < γ)
    (hu : 0 < u) (hv : 0 < v) :
    (deriv (fun u' ↦ jointKLProxObj γ u_star v_star u' v) u = 0 ∧
      deriv (fun v' ↦ jointKLProxObj γ u_star v_star u v') v = 0) ↔
    (1 - Real.exp (-(v - v_star) / γ) +
        (1 / γ) * (v * Real.exp ((v - v_star) / γ) - u_star) = 0 ∧
      u = v * Real.exp ((v - v_star) / γ)) := by
  rw [deriv_jointKLProxObj_u hγ hu hv, deriv_jointKLProxObj_v hγ hu hv]
  have hu_iff : Real.log v - Real.log u + (v - v_star) / γ = 0 ↔
      u = v * Real.exp ((v - v_star) / γ) :=
    ⟨fun h ↦ by
      rw [← Real.exp_log hu, show Real.log u = Real.log v + (v - v_star) / γ by linarith,
        Real.exp_add, Real.exp_log hv],
     fun h ↦ by rw [h, Real.log_mul hv.ne' (Real.exp_pos _).ne', Real.log_exp]; ring⟩
  rw [hu_iff]; refine and_congr_left fun hu_eq ↦ ?_
  have hdiv : v / u = Real.exp (-(v - v_star) / γ) := by
    rw [hu_eq, div_mul_eq_div_div, div_self hv.ne', one_div, ← Real.exp_neg, neg_div]
  rw [hdiv, hu_eq, one_div, inv_mul_eq_div]

/-- Scalar root residual `γ - γ e^{-(v - v^*)/γ} + v e^{(v - v^*)/γ} - u^*` governing the
`v`-component of the joint KL proximal operator. -/
noncomputable def jointKLProxResidual (γ u_star v_star v : ℝ) : ℝ :=
  γ - γ * Real.exp (-(v - v_star) / γ) + v * Real.exp ((v - v_star) / γ) - u_star

theorem jointKLProxResidual_def (γ u_star v_star : ℝ) :
    jointKLProxResidual γ u_star v_star = fun v ↦
      γ - γ * Real.exp (-(v - v_star) / γ) + v * Real.exp ((v - v_star) / γ) - u_star := (rfl)

@[simp] theorem jointKLProxResidual_apply (γ u_star v_star v : ℝ) :
    jointKLProxResidual γ u_star v_star v =
      γ - γ * Real.exp (-(v - v_star) / γ) + v * Real.exp ((v - v_star) / γ) - u_star := (rfl)

/-- Single Newton update for `jointKLProxResidual` (``). -/
noncomputable def jointKLNewtonStep (γ u_star v_star v : ℝ) : ℝ :=
  v - (γ - γ * Real.exp (-(v - v_star) / γ) + v * Real.exp ((v - v_star) / γ) - u_star) /
    (Real.exp (-(v - v_star) / γ) + (1 + v / γ) * Real.exp ((v - v_star) / γ))

theorem jointKLNewtonStep_def (γ u_star v_star : ℝ) :
    jointKLNewtonStep γ u_star v_star = fun v ↦
      v - (γ - γ * Real.exp (-(v - v_star) / γ) + v * Real.exp ((v - v_star) / γ) - u_star) /
        (Real.exp (-(v - v_star) / γ) + (1 + v / γ) * Real.exp ((v - v_star) / γ)) := (rfl)

@[simp] theorem jointKLNewtonStep_apply (γ u_star v_star v : ℝ) :
    jointKLNewtonStep γ u_star v_star v =
      v - (γ - γ * Real.exp (-(v - v_star) / γ) + v * Real.exp ((v - v_star) / γ) - u_star) /
        (Real.exp (-(v - v_star) / γ) + (1 + v / γ) * Real.exp ((v - v_star) / γ)) := (rfl)

private lemma hasDerivAt_jointKLProxResidual {γ : ℝ} (hγ : 0 < γ) (u_star v_star v : ℝ) :
    HasDerivAt (jointKLProxResidual γ u_star v_star)
      (Real.exp (-(v - v_star) / γ) + (1 + v / γ) * Real.exp ((v - v_star) / γ)) v := by
  rw [jointKLProxResidual_def]
  have hd_pos : HasDerivAt (fun x ↦ (x - v_star) / γ) (1 / γ) v := by
    simpa using ((hasDerivAt_id' v).sub_const v_star).div_const γ
  have hd_neg : HasDerivAt (fun x ↦ -(x - v_star) / γ) (-1 / γ) v :=
    ((((hasDerivAt_id' v).sub_const v_star).neg).div_const γ).congr_deriv (by ring)
  exact (((((hd_neg.exp).const_mul γ).const_sub γ).add
    ((hasDerivAt_id' v).mul hd_pos.exp)).sub_const u_star).congr_deriv
    (by have := hγ.ne'; field_simp)

/-- Exact derivative of `jointKLProxResidual`, which is strictly positive on `[0, ∞)`. -/
theorem deriv_jointKLProxResidual {γ : ℝ} (hγ : 0 < γ) (u_star v_star v : ℝ) :
    deriv (jointKLProxResidual γ u_star v_star) v =
      Real.exp (-(v - v_star) / γ) + (1 + v / γ) * Real.exp ((v - v_star) / γ) :=
  (hasDerivAt_jointKLProxResidual hγ u_star v_star v).deriv

theorem deriv_jointKLProxResidual_pos {γ : ℝ} (hγ : 0 < γ) (u_star v_star : ℝ) {v : ℝ}
    (hv : 0 ≤ v) : 0 < deriv (jointKLProxResidual γ u_star v_star) v := by
  rw [deriv_jointKLProxResidual hγ]; positivity

/-- `jointKLNewtonStep` coincides with the exact Newton-Raphson update `v - r(v) / r'(v)` for
`jointKLProxResidual` (``). -/
theorem jointKLNewtonStep_eq_sub_div_deriv {γ : ℝ} (hγ : 0 < γ) (u_star v_star v : ℝ) :
    jointKLNewtonStep γ u_star v_star v =
      v - jointKLProxResidual γ u_star v_star v /
        deriv (jointKLProxResidual γ u_star v_star) v := by
  rw [jointKLNewtonStep_apply, jointKLProxResidual_apply, deriv_jointKLProxResidual hγ]

/-- Sharp necessary and sufficient condition for the existence and uniqueness of a strictly
positive root `v > 0` of `jointKLProxResidual`: a positive root exists (and is unique) if and only
if `γ (1 - e^{v^* / γ}) < u^*`. -/
theorem existsUnique_pos_jointKLProxResidual_eq_zero {γ : ℝ} (hγ : 0 < γ) (u_star v_star : ℝ) :
    (∃! v : ℝ, 0 < v ∧ jointKLProxResidual γ u_star v_star v = 0) ↔
      γ * (1 - Real.exp (v_star / γ)) < u_star := by
  set r := jointKLProxResidual γ u_star v_star
  have hr_cont : Continuous r := continuous_iff_continuousAt.mpr
    fun v ↦ (hasDerivAt_jointKLProxResidual hγ u_star v_star v).continuousAt
  have hr_mono : StrictMonoOn r (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hr_cont.continuousOn fun x hx ↦
      deriv_jointKLProxResidual_pos hγ u_star v_star (le_of_lt (by simpa using hx))
  have hr0 : r 0 = γ * (1 - Real.exp (v_star / γ)) - u_star := by
    simp only [r, jointKLProxResidual_apply, zero_sub, neg_neg, zero_mul, add_zero]; ring
  refine ⟨fun ⟨v, ⟨hv_pos, hv_eq⟩, _⟩ ↦ by
    linarith [hr_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv_pos.le) hv_pos], fun hlt ↦ ?_⟩
  set v_hi := max v_star 0 + max u_star 0 + 1
  have hr_hi_pos : 0 ≤ r v_hi := by
    simp only [r, jointKLProxResidual_apply]
    have hdiff : 0 ≤ (v_hi - v_star) / γ :=
      div_nonneg (by linarith [le_max_left v_star 0, le_max_right u_star 0]) hγ.le
    have hexp_le : Real.exp (-(v_hi - v_star) / γ) ≤ 1 := by
      rw [neg_div]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hv_le : v_hi ≤ v_hi * Real.exp ((v_hi - v_star) / γ) := by
      simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp hdiff) (by positivity : 0 ≤ v_hi)
    have hγ_le : γ * Real.exp (-(v_hi - v_star) / γ) ≤ γ := by
      simpa using mul_le_mul_of_nonneg_left hexp_le hγ.le
    linarith [le_max_right v_star 0, le_max_left u_star 0]
  rcases intermediate_value_Icc (by positivity : 0 ≤ v_hi) hr_cont.continuousOn
    ⟨by linarith, hr_hi_pos⟩ with ⟨v, hv_icc, hv_eq⟩
  have hv_pos : 0 < v := lt_of_le_of_ne hv_icc.1 fun h0 ↦ by subst h0; linarith
  exact ⟨v, ⟨hv_pos, hv_eq⟩, fun w ⟨hw_pos, hw_eq⟩ ↦
    hr_mono.injOn (mem_Ici.mpr hw_pos.le) (mem_Ici.mpr hv_pos.le) (hw_eq.trans hv_eq.symm)⟩

/-- For `u^* > 0` and `v^* ≥ 0`, `jointKLProxResidual` admits a unique strictly positive root. -/
theorem existsUnique_pos_jointKLProxResidual_of_pos_nonneg {γ u_star v_star : ℝ}
    (hγ : 0 < γ) (hu : 0 < u_star) (hv : 0 ≤ v_star) :
    ∃! v : ℝ, 0 < v ∧ jointKLProxResidual γ u_star v_star v = 0 :=
  (existsUnique_pos_jointKLProxResidual_eq_zero hγ u_star v_star).mpr
    (by nlinarith [Real.one_le_exp (div_nonneg hv hγ.le)])

private lemma scalarJointKL_bregman_nonneg {v u v' u' : ℝ} (hv : 0 < v) (hu : 0 < u)
    (hv' : 0 ≤ v') (hu' : 0 ≤ u') (huv' : u' = 0 → v' = 0) :
    0 ≤ (u' - v' + v' * Real.log (v' / u')) - (u - v + v * Real.log (v / u)) +
      ((v / u - 1) * (u' - u) - Real.log (v / u) * (v' - v)) := by
  have hlin : (u' - v' + v' * Real.log (v' / u')) - (u - v + v * Real.log (v / u)) +
      ((v / u - 1) * (u' - u) - Real.log (v / u) * (v' - v)) =
      (v / u) * u' - v' + v' * (Real.log (v' / u') - Real.log (v / u)) := by
    have := hu.ne'; field_simp; ring
  rw [hlin]
  rcases eq_or_lt_of_le hv' with rfl | hv'_pos
  · simp only [sub_zero, zero_mul, add_zero]; exact mul_nonneg (div_nonneg hv.le hu.le) hu'
  · have hu'_pos : 0 < u' := lt_of_le_of_ne hu' fun h0 ↦ hv'_pos.ne' (huv' h0.symm)
    rw [Real.log_div hv'_pos.ne' hu'_pos.ne', Real.log_div hv.ne' hu.ne',
      show Real.log v' - Real.log u' - (Real.log v - Real.log u) =
        -Real.log ((v * u') / (u * v')) by
        rw [Real.log_div (mul_pos hv hu'_pos).ne' (mul_pos hu hv'_pos).ne',
          Real.log_mul hv.ne' hu'_pos.ne', Real.log_mul hu.ne' hv'_pos.ne']; ring]
    have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos hv hu'_pos) (mul_pos hu hv'_pos))) hv'_pos.le
    have hsimp : v' * ((v * u') / (u * v') - 1) = (v / u) * u' - v' := by
      have := hu.ne'; have := hv'_pos.ne'; field_simp
    linarith

/-- Any positive root `v > 0` of `jointKLProxResidual` paired with `u = v e^{(v - v^*) / γ}`
globally minimizes `jointKLProxERealObj` over `ℝ²`. -/
theorem isMinOn_jointKLProxERealObj_of_residual_eq_zero {γ u_star v_star u v : ℝ} (hγ : 0 < γ)
    (hv : 0 < v) (hres : jointKLProxResidual γ u_star v_star v = 0)
    (hu_eq : u = v * Real.exp ((v - v_star) / γ)) :
    IsMinOn (fun p : ℝ × ℝ ↦ jointKLProxERealObj γ u_star v_star p.1 p.2) univ (u, v) := by
  have hu : 0 < u := by rw [hu_eq]; exact mul_pos hv (Real.exp_pos _)
  rintro ⟨u', v'⟩ _
  change jointKLProxERealObj γ u_star v_star u v ≤ jointKLProxERealObj γ u_star v_star u' v'
  by_cases hd : 0 ≤ v' ∧ 0 ≤ u' ∧ (u' = 0 → v' = 0)
  · rw [jointKLProxERealObj_of_pos γ u_star v_star hv.le hu, jointKLProxERealObj_apply,
      scalarJointKL_of_domain hd.1 hd.2.1 hd.2.2, ← EReal.coe_add, EReal.coe_le_coe_iff,
      jointKLProxObj_apply]
    have hstat_u : (u - u_star) / γ = v / u - 1 := by
      rw [jointKLProxResidual_apply] at hres
      have hdiv : v / u = Real.exp (-(v - v_star) / γ) := by
        rw [hu_eq, div_mul_eq_div_div, div_self hv.ne', one_div, ← Real.exp_neg, neg_div]
      rw [hdiv, hu_eq]; have := hγ.ne'; field_simp at hres ⊢; linarith
    have hstat_v : (v - v_star) / γ = -Real.log (v / u) := by
      rw [Real.log_div hv.ne' hu.ne', hu_eq, Real.log_mul hv.ne' (Real.exp_pos _).ne',
        Real.log_exp]; ring
    have hquad : ((u - u_star) / γ) * (u' - u) + ((v - v_star) / γ) * (v' - v) ≤
        ((u' - u_star) ^ 2 + (v' - v_star) ^ 2) / (2 * γ) -
          ((u - u_star) ^ 2 + (v - v_star) ^ 2) / (2 * γ) := by
      have hdiff : ((u' - u_star) ^ 2 + (v' - v_star) ^ 2) / (2 * γ) -
          ((u - u_star) ^ 2 + (v - v_star) ^ 2) / (2 * γ) -
          (((u - u_star) / γ) * (u' - u) + ((v - v_star) / γ) * (v' - v)) =
          ((u' - u) ^ 2 + (v' - v) ^ 2) / (2 * γ) := by have := hγ.ne'; field_simp; ring
      linarith [show 0 ≤ ((u' - u) ^ 2 + (v' - v) ^ 2) / (2 * γ) by positivity]
    rw [hstat_u, hstat_v, neg_mul] at hquad
    linarith [scalarJointKL_bregman_nonneg hv hu hd.1 hd.2.1 hd.2.2]
  · rw [jointKLProxERealObj_apply γ u_star v_star u' v', scalarJointKL_of_not_domain hd,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-! ### Section 4.3: Convex Conjugate of Box-Constrained Joint KL and KKT Conditions -/

/-- Scalar pixelwise objective `Ψ(v, u) = u u^* + v v^* - u + v - v log(v / u)` for the
box-constrained joint KL convex conjugate (``). -/
noncomputable def jointKLConjObj (u_star v_star v u : ℝ) : ℝ :=
  u * u_star + v * v_star - u + v - v * Real.log (v / u)

theorem jointKLConjObj_def (u_star v_star : ℝ) :
    jointKLConjObj u_star v_star = fun v u ↦
      u * u_star + v * v_star - u + v - v * Real.log (v / u) := (rfl)

@[simp] theorem jointKLConjObj_apply (u_star v_star v u : ℝ) :
    jointKLConjObj u_star v_star v u =
      u * u_star + v * v_star - u + v - v * Real.log (v / u) := (rfl)

/-- Convex conjugate `D_{KL}^*(v^*, u^*)` of the discrete joint KL divergence restricted to the
box `[l₁, l₂]^N × [l₁, l₂]^N` (``). -/
noncomputable def discreteBoxKLConjugate (N : ℕ) (l₁ l₂ : ℝ)
    (v_star u_star : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
    inner ℝ p.2 u_star + inner ℝ p.1 v_star -
      ∑ j : Fin N, (p.2 j - p.1 j + p.1 j * Real.log (p.1 j / p.2 j))) ''
    ({v : EuclideanSpace ℝ (Fin N) | ∀ j, v j ∈ Icc l₁ l₂} ×ˢ
      {u : EuclideanSpace ℝ (Fin N) | ∀ j, u j ∈ Icc l₁ l₂}))

theorem discreteBoxKLConjugate_def (N : ℕ) (l₁ l₂ : ℝ) :
    discreteBoxKLConjugate N l₁ l₂ = fun v_star u_star ↦
      sSup ((fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
        inner ℝ p.2 u_star + inner ℝ p.1 v_star -
          ∑ j : Fin N, (p.2 j - p.1 j + p.1 j * Real.log (p.1 j / p.2 j))) ''
        ({v : EuclideanSpace ℝ (Fin N) | ∀ j, v j ∈ Icc l₁ l₂} ×ˢ
          {u : EuclideanSpace ℝ (Fin N) | ∀ j, u j ∈ Icc l₁ l₂})) := (rfl)

private lemma exists_isMaxOn_jointKLConjObj {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl : l₁ ≤ l₂)
    (u_star v_star : ℝ) :
    ∃ q ∈ Icc l₁ l₂ ×ˢ Icc l₁ l₂,
      IsMaxOn (fun q : ℝ × ℝ ↦ jointKLConjObj u_star v_star q.1 q.2)
        (Icc l₁ l₂ ×ˢ Icc l₁ l₂) q := by
  refine (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ((nonempty_Icc.mpr hl).prod (nonempty_Icc.mpr hl)) ?_
  refine (((continuousOn_snd.mul continuousOn_const).add
    (continuousOn_fst.mul continuousOn_const)).sub continuousOn_snd).add
    continuousOn_fst |>.sub (continuousOn_fst.mul ?_)
  exact ContinuousOn.log (continuousOn_fst.div continuousOn_snd
    fun q hq ↦ (lt_of_lt_of_le hl₁ hq.2.1).ne')
    fun q hq ↦ (div_pos (lt_of_lt_of_le hl₁ hq.1.1) (lt_of_lt_of_le hl₁ hq.2.1)).ne'

/-- Pixelwise separability of the box-constrained discrete joint KL convex conjugate over
`[l₁, l₂]^N × [l₁, l₂]^N` for `0 < l₁ ≤ l₂` (``). -/
theorem discreteBoxKLConjugate_eq_sum {N : ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl : l₁ ≤ l₂)
    (v_star u_star : EuclideanSpace ℝ (Fin N)) :
    discreteBoxKLConjugate N l₁ l₂ v_star u_star =
      ∑ j : Fin N, sSup ((fun q : ℝ × ℝ ↦ jointKLConjObj (u_star j) (v_star j) q.1 q.2) ''
        (Icc l₁ l₂ ×ˢ Icc l₁ l₂)) := by
  choose q_opt hq_mem hq_max using
    fun j : Fin N ↦ exists_isMaxOn_jointKLConjObj hl₁ hl (u_star j) (v_star j)
  have hsup_j (j : Fin N) :
      sSup ((fun q : ℝ × ℝ ↦ jointKLConjObj (u_star j) (v_star j) q.1 q.2) ''
        (Icc l₁ l₂ ×ˢ Icc l₁ l₂)) =
      jointKLConjObj (u_star j) (v_star j) (q_opt j).1 (q_opt j).2 :=
    csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨q_opt j, hq_mem j, rfl⟩⟩
      (by rintro _ ⟨q, hq, rfl⟩; exact hq_max j hq)
      (fun w hw ↦ ⟨_, ⟨q_opt j, hq_mem j, rfl⟩, hw⟩)
  simp only [hsup_j, discreteBoxKLConjugate_def]
  have hobj_eq (v u : EuclideanSpace ℝ (Fin N)) :
      inner ℝ u u_star + inner ℝ v v_star -
        ∑ j : Fin N, (u j - v j + v j * Real.log (v j / u j)) =
      ∑ j : Fin N, jointKLConjObj (u_star j) (v_star j) (v j) (u j) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, jointKLConjObj_apply]; ring
  let v_opt : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j ↦ (q_opt j).1
  let u_opt : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun j ↦ (q_opt j).2
  have hmem_opt : (v_opt, u_opt) ∈
      {v : EuclideanSpace ℝ (Fin N) | ∀ j, v j ∈ Icc l₁ l₂} ×ˢ
        {u : EuclideanSpace ℝ (Fin N) | ∀ j, u j ∈ Icc l₁ l₂} :=
    ⟨fun j ↦ (hq_mem j).1, fun j ↦ (hq_mem j).2⟩
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, ⟨(v_opt, u_opt), hmem_opt, rfl⟩⟩ ?_ ?_
  · rintro _ ⟨⟨v, u⟩, hvu, rfl⟩
    dsimp only; rw [hobj_eq]
    exact Finset.sum_le_sum fun j _ ↦ hq_max j (mk_mem_prod (hvu.1 j) (hvu.2 j))
  · intro w hw
    exact ⟨_, ⟨(v_opt, u_opt), hmem_opt, rfl⟩, by simpa [hobj_eq, v_opt, u_opt] using hw⟩

/-- The four scalar box inequality constraints `g₁(v, u) = u - l₂`, `g₂(v, u) = v - l₂`,
`g₃(v, u) = -u + l₁`, and `g₄(v, u) = -v + l₁` for `[l₁, l₂]²`. -/
def jointKLBoxConstraint (l₁ l₂ : ℝ) : Fin 4 → ℝ → ℝ → ℝ
  | 0 => fun _ u ↦ u - l₂
  | 1 => fun v _ ↦ v - l₂
  | 2 => fun _ u ↦ -u + l₁
  | 3 => fun v _ ↦ -v + l₁

@[simp] theorem jointKLBoxConstraint_zero (l₁ l₂ v u : ℝ) :
    jointKLBoxConstraint l₁ l₂ 0 v u = u - l₂ := (rfl)
@[simp] theorem jointKLBoxConstraint_one (l₁ l₂ v u : ℝ) :
    jointKLBoxConstraint l₁ l₂ 1 v u = v - l₂ := (rfl)
@[simp] theorem jointKLBoxConstraint_two (l₁ l₂ v u : ℝ) :
    jointKLBoxConstraint l₁ l₂ 2 v u = -u + l₁ := (rfl)
@[simp] theorem jointKLBoxConstraint_three (l₁ l₂ v u : ℝ) :
    jointKLBoxConstraint l₁ l₂ 3 v u = -v + l₁ := (rfl)

theorem forall_jointKLBoxConstraint_nonpos_iff (l₁ l₂ v u : ℝ) :
    (∀ i : Fin 4, jointKLBoxConstraint l₁ l₂ i v u ≤ 0) ↔
      v ∈ Icc l₁ l₂ ∧ u ∈ Icc l₁ l₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨hv1, hv2⟩, ⟨hu1, hu2⟩⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [jointKLBoxConstraint_zero, jointKLBoxConstraint_one, jointKLBoxConstraint_two,
      jointKLBoxConstraint_three] at h0 h1 h2 h3
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · fin_cases i <;> simp <;> linarith

private lemma hasDerivAt_jointKLConjObj_u {u_star v_star v u : ℝ} (hv : 0 < v) (hu : 0 < u) :
    HasDerivAt (fun u' ↦ jointKLConjObj u_star v_star v u') (u_star - 1 + v / u) u := by
  have heq : (fun u' ↦ u' * u_star + v * v_star - u' + v - v * (Real.log v - Real.log u')) =ᶠ[𝓝 u]
      (fun u' ↦ jointKLConjObj u_star v_star v u') := by
    filter_upwards [Ioi_mem_nhds hu] with u' hu'
    simp [jointKLConjObj_apply, Real.log_div hv.ne' hu'.ne']
  exact ((((((hasDerivAt_id' u).mul_const u_star).add_const (v * v_star)).sub
    (hasDerivAt_id' u)).add_const v).sub
    (((Real.hasDerivAt_log hu.ne').const_sub (Real.log v)).const_mul v)).congr_deriv
    (by ring) |>.congr_of_eventuallyEq heq.symm

private lemma hasDerivAt_jointKLConjObj_v {u_star v_star v u : ℝ} (hv : 0 < v) (hu : 0 < u) :
    HasDerivAt (fun v' ↦ jointKLConjObj u_star v_star v' u)
      (v_star - Real.log v + Real.log u) v := by
  have heq : (fun v' ↦ u * u_star + v' * v_star - u + v' - v' * Real.log v' +
      v' * Real.log u) =ᶠ[𝓝 v] (fun v' ↦ jointKLConjObj u_star v_star v' u) := by
    filter_upwards [Ioi_mem_nhds hv] with v' hv'
    rw [jointKLConjObj_apply, Real.log_div hv'.ne' hu.ne']; ring
  exact (((((((hasDerivAt_id' v).mul_const v_star).const_add (u * u_star)).sub_const u).add
    (hasDerivAt_id' v)).sub ((hasDerivAt_id' v).mul (Real.hasDerivAt_log hv.ne'))).add
    ((hasDerivAt_id' v).mul_const (Real.log u))).congr_deriv
    (by rw [mul_inv_cancel₀ hv.ne']; ring) |>.congr_of_eventuallyEq heq.symm

/-- Equivalence of the KKT gradient stationarity equation
`-∇Ψ(v, u) + ∑_{i=1}^4 μ_i ∇g_i(v, u) = 0` (``) with the explicit componentwise
algebraic equations `-u^* + 1 - v/u + μ₁ - μ₃ = 0` and `-v^* + log v - log u + μ₂ - μ₄ = 0` on
`(0, ∞)²`. -/
theorem jointKLConj_kkt_stationarity_iff {u_star v_star l₁ l₂ v u : ℝ}
    (hv : 0 < v) (hu : 0 < u) (μ : Fin 4 → ℝ) :
    (-deriv (fun u' ↦ jointKLConjObj u_star v_star v u') u +
        ∑ i : Fin 4, μ i * deriv (fun u' ↦ jointKLBoxConstraint l₁ l₂ i v u') u = 0 ∧
      -deriv (fun v' ↦ jointKLConjObj u_star v_star v' u) v +
        ∑ i : Fin 4, μ i * deriv (fun v' ↦ jointKLBoxConstraint l₁ l₂ i v' u) v = 0) ↔
    (-u_star + 1 - v / u + μ 0 - μ 2 = 0 ∧
      -v_star + Real.log v - Real.log u + μ 1 - μ 3 = 0) := by
  have hdu0 : deriv (fun u' ↦ u' - l₂) u = 1 := ((hasDerivAt_id' u).sub_const l₂).deriv
  have hdu2 : deriv (fun u' ↦ -u' + l₁) u = -1 := (((hasDerivAt_id' u).neg).add_const l₁).deriv
  have hdv1 : deriv (fun v' ↦ v' - l₂) v = 1 := ((hasDerivAt_id' v).sub_const l₂).deriv
  have hdv3 : deriv (fun v' ↦ -v' + l₁) v = -1 := (((hasDerivAt_id' v).neg).add_const l₁).deriv
  rw [(hasDerivAt_jointKLConjObj_u hv hu).deriv, (hasDerivAt_jointKLConjObj_v hv hu).deriv,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [jointKLBoxConstraint_zero, jointKLBoxConstraint_one, jointKLBoxConstraint_two,
    jointKLBoxConstraint_three, deriv_const, hdu0, hdu2, hdv1, hdv3]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma max_compl_of_isMaxOn_Icc {φ : ℝ → ℝ} {l₁ l₂ x d : ℝ} (hx : x ∈ Icc l₁ l₂)
    (hmax : IsMaxOn φ (Icc l₁ l₂) x) (hd : HasDerivAt φ d x) :
    max d 0 * (x - l₂) = 0 ∧ max (-d) 0 * (-x + l₁) = 0 := by
  constructor
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt; · simp
    have hd_le : d ≤ 0 := by
      refine le_of_tendsto hd.tendsto_slope_zero_right ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hlt)] with t ht
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
        (sub_nonpos.mpr (hmax ⟨by linarith [hx.1, ht.1], by linarith [ht.2]⟩))
    simp [max_eq_right hd_le]
  · rcases eq_or_lt_of_le hx.1 with rfl | hlt; · simp
    have hd_ge : 0 ≤ d := by
      refine ge_of_tendsto hd.tendsto_slope_zero_left ?_
      filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hlt)] with t ht
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le)
        (sub_nonpos.mpr (hmax ⟨by linarith [ht.1], by linarith [hx.2, ht.2]⟩))
    simp [max_eq_right (neg_nonpos.mpr hd_ge)]

/-- Necessary and sufficient Karush-Kuhn-Tucker optimality conditions (`` and
``) for maximizing the concave conjugate integrand `jointKLConjObj u_star v_star`
over the compact box `[l₁, l₂] × [l₁, l₂]` (`0 < l₁ ≤ l₂`). -/
theorem isMaxOn_jointKLConjObj_iff_kkt {u_star v_star l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (v u : ℝ) :
    ((v, u) ∈ Icc l₁ l₂ ×ˢ Icc l₁ l₂ ∧
      IsMaxOn (fun q : ℝ × ℝ ↦ jointKLConjObj u_star v_star q.1 q.2)
        (Icc l₁ l₂ ×ˢ Icc l₁ l₂) (v, u)) ↔
    ∃ μ : Fin 4 → ℝ,
      (∀ i, 0 ≤ μ i) ∧ (∀ i, jointKLBoxConstraint l₁ l₂ i v u ≤ 0) ∧
      (∀ i, μ i * jointKLBoxConstraint l₁ l₂ i v u = 0) ∧
      -u_star + 1 - v / u + μ 0 - μ 2 = 0 ∧
      -v_star + Real.log v - Real.log u + μ 1 - μ 3 = 0 := by
  constructor
  · rintro ⟨hmem, hmax⟩
    have hv_icc : v ∈ Icc l₁ l₂ := hmem.1; have hu_icc : u ∈ Icc l₁ l₂ := hmem.2
    have hv : 0 < v := lt_of_lt_of_le hl₁ hv_icc.1; have hu : 0 < u := lt_of_lt_of_le hl₁ hu_icc.1
    set du := u_star - 1 + v / u; set dv := v_star - Real.log v + Real.log u
    obtain ⟨hcu0, hcu2⟩ := max_compl_of_isMaxOn_Icc
      (φ := fun u' ↦ jointKLConjObj u_star v_star v u') hu_icc
      (fun u' hu' ↦ hmax (mk_mem_prod hv_icc hu')) (hasDerivAt_jointKLConjObj_u hv hu)
    obtain ⟨hcv1, hcv3⟩ := max_compl_of_isMaxOn_Icc
      (φ := fun v' ↦ jointKLConjObj u_star v_star v' u) hv_icc
      (fun v' hv' ↦ hmax (mk_mem_prod hv' hu_icc)) (hasDerivAt_jointKLConjObj_v hv hu)
    let μ : Fin 4 → ℝ | 0 => max du 0 | 1 => max dv 0 | 2 => max (-du) 0 | 3 => max (-dv) 0
    have hmax_sub (x : ℝ) : max x 0 - max (-x) 0 = x := by
      rcases le_total x 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    refine ⟨μ, fun i ↦ by fin_cases i <;> exact le_max_right _ 0,
      (forall_jointKLBoxConstraint_nonpos_iff l₁ l₂ v u).mpr ⟨hv_icc, hu_icc⟩,
      fun i ↦ by fin_cases i; exacts [hcu0, hcv1, hcu2, hcv3], ?_, ?_⟩
    · change -u_star + 1 - v / u + max du 0 - max (-du) 0 = 0
      linarith [hmax_sub du, show du = u_star - 1 + v / u from rfl]
    · change -v_star + Real.log v - Real.log u + max dv 0 - max (-dv) 0 = 0
      linarith [hmax_sub dv, show dv = v_star - Real.log v + Real.log u from rfl]
  · rintro ⟨μ, hμ_nn, hfeas, hcompl, hstat_u, hstat_v⟩
    have hvu := (forall_jointKLBoxConstraint_nonpos_iff l₁ l₂ v u).mp hfeas
    have hv : 0 < v := lt_of_lt_of_le hl₁ hvu.1.1; have hu : 0 < u := lt_of_lt_of_le hl₁ hvu.2.1
    refine ⟨hvu, ?_⟩
    rintro ⟨v', u'⟩ hmem'
    have hv'_icc : v' ∈ Icc l₁ l₂ := hmem'.1; have hu'_icc : u' ∈ Icc l₁ l₂ := hmem'.2
    have hv' : 0 < v' := lt_of_lt_of_le hl₁ hv'_icc.1
    have hu' : 0 < u' := lt_of_lt_of_le hl₁ hu'_icc.1
    change jointKLConjObj u_star v_star v' u' ≤ jointKLConjObj u_star v_star v u
    rw [jointKLConjObj_apply, jointKLConjObj_apply]
    have hkl_conv := scalarJointKL_bregman_nonneg hv hu hv'.le hu'.le fun h0 ↦ absurd h0 hu'.ne'
    have hc0 := hcompl 0; have hc1 := hcompl 1; have hc2 := hcompl 2; have hc3 := hcompl 3
    simp only [jointKLBoxConstraint_zero, jointKLBoxConstraint_one, jointKLBoxConstraint_two,
      jointKLBoxConstraint_three] at hc0 hc1 hc2 hc3
    have hg0 := mul_nonpos_of_nonneg_of_nonpos (hμ_nn 0) (by linarith [hu'_icc.2] : u' - l₂ ≤ 0)
    have hg1 := mul_nonpos_of_nonneg_of_nonpos (hμ_nn 1) (by linarith [hv'_icc.2] : v' - l₂ ≤ 0)
    have hg2 := mul_nonpos_of_nonneg_of_nonpos (hμ_nn 2) (by linarith [hu'_icc.1] : -u' + l₁ ≤ 0)
    have hg3 := mul_nonpos_of_nonneg_of_nonpos (hμ_nn 3) (by linarith [hv'_icc.1] : -v' + l₁ ≤ 0)
    have hmu_u : (μ 0 - μ 2) * (u' - u) ≤ 0 := by
      linarith [show (μ 0 - μ 2) * (u' - u) =
        μ 0 * (u' - l₂) - μ 0 * (u - l₂) + μ 2 * (-u' + l₁) - μ 2 * (-u + l₁) by ring]
    have hmu_v : (μ 1 - μ 3) * (v' - v) ≤ 0 := by
      linarith [show (μ 1 - μ 3) * (v' - v) =
        μ 1 * (v' - l₂) - μ 1 * (v - l₂) + μ 3 * (-v' + l₁) - μ 3 * (-v + l₁) by ring]
    have hsu : u' * u_star - u * u_star =
        -((v / u - 1) * (u' - u)) + (μ 0 - μ 2) * (u' - u) := by
      rw [show u_star = 1 - v / u + (μ 0 - μ 2) by linarith]; ring
    have hsv : v' * v_star - v * v_star =
        Real.log (v / u) * (v' - v) + (μ 1 - μ 3) * (v' - v) := by
      rw [show v_star = Real.log (v / u) + (μ 1 - μ 3) by linarith [Real.log_div hv.ne' hu.ne']]
      ring
    linarith

/-! ### Section 5.1: Poisson Kullback-Leibler Discrepancy Expectation Estimate (Lemma 10) -/

/-- Scaled Poisson Kullback-Leibler discrepancy `F(y) = 2 (y log(y / β) + β - y)` for photon count
`y ∈ ℕ` and rate `β` (``). -/
noncomputable def poissonKLDiscrepancy (β : ℝ) (y : ℕ) : ℝ :=
  2 * ((y : ℝ) * Real.log ((y : ℝ) / β) + β - (y : ℝ))

theorem poissonKLDiscrepancy_def (β : ℝ) :
    poissonKLDiscrepancy β =
      fun y : ℕ ↦ 2 * ((y : ℝ) * Real.log ((y : ℝ) / β) + β - (y : ℝ)) := (rfl)

@[simp] theorem poissonKLDiscrepancy_apply (β : ℝ) (y : ℕ) :
    poissonKLDiscrepancy β y = 2 * ((y : ℝ) * Real.log ((y : ℝ) / β) + β - (y : ℝ)) := (rfl)

theorem poissonKLDiscrepancy_eq_mul_klFun {β : ℝ} (hβ : 0 < β) (y : ℕ) :
    poissonKLDiscrepancy β y = 2 * β * klFun ((y : ℝ) / β) := by
  rw [poissonKLDiscrepancy_apply, klFun_apply]; have := hβ.ne'; field_simp

theorem poissonKLDiscrepancy_nonneg {β : ℝ} (hβ : 0 < β) (y : ℕ) :
    0 ≤ poissonKLDiscrepancy β y := by
  rw [poissonKLDiscrepancy_eq_mul_klFun hβ]
  exact mul_nonneg (by positivity) (klFun_nonneg (div_nonneg (Nat.cast_nonneg y) hβ.le))

private lemma le_of_hasDerivAt_nonneg {φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, HasDerivAt φ (φ' s) s) (hnn : ∀ s ∈ Icc a b, 0 ≤ φ' s) :
    φ a ≤ φ b :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      have hs' : s ∈ Icc a b := interior_subset hs
      rw [(hd s hs').deriv]; exact hnn s hs')
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private lemma klFun_taylor_sandwich {t : ℝ} (ht : -1 ≤ t) :
    0 ≤ 2 * klFun (1 + t) - (t ^ 2 - t ^ 3 / 3) ∧
      2 * klFun (1 + t) - (t ^ 2 - t ^ 3 / 3) ≤ 32 * t ^ 4 := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · norm_num [klFun_zero]
  set r : ℝ → ℝ := fun s ↦ 2 * klFun (1 + s) - (s ^ 2 - s ^ 3 / 3)
  set g : ℝ → ℝ := fun s ↦ 2 * Real.log (1 + s) - 2 * s + s ^ 2
  have hr_deriv {s : ℝ} (hs : -1 < s) : HasDerivAt r (g s) s := by
    have hkl : HasDerivAt (fun x ↦ klFun (1 + x)) (Real.log (1 + s)) s :=
      ((hasDerivAt_klFun (by linarith)).comp s ((hasDerivAt_id' s).const_add 1)).congr_deriv
        (mul_one _)
    have hpoly : HasDerivAt (fun x ↦ x ^ 2 - x ^ 3 / 3) (2 * s - s ^ 2) s :=
      (((hasDerivAt_id' s).pow 2).sub (((hasDerivAt_id' s).pow 3).div_const 3)).congr_deriv
        (by push_cast; ring)
    exact ((hkl.const_mul 2).sub hpoly).congr_deriv (by simp [g]; ring)
  have hg_deriv {s : ℝ} (hs : -1 < s) : HasDerivAt g (2 * s ^ 2 / (1 + s)) s := by
    have h1s : 1 + s ≠ 0 := by linarith
    have hlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + s)) s :=
      ((Real.hasDerivAt_log h1s).comp s ((hasDerivAt_id' s).const_add 1)).congr_deriv (by ring)
    exact (((hlog.const_mul 2).sub ((hasDerivAt_id' s).const_mul 2)).add
      ((hasDerivAt_id' s).pow 2)).congr_deriv (by field_simp [h1s]; ring)
  have hg0 : g 0 = 0 := by simp [g]
  have hr0 : r 0 = 0 := by simp [r, klFun_one]
  have hnonneg : 0 ≤ r t := by
    rcases le_total t 0 with ht0 | ht0
    · have h := le_of_hasDerivAt_nonneg (φ := fun x ↦ -r x) ht0
        (fun s hs ↦ (hr_deriv (by linarith [hs.1])).neg) fun s hs ↦ neg_nonneg.mpr <| hg0 ▸
          le_of_hasDerivAt_nonneg hs.2 (fun x hx ↦ hg_deriv (by linarith [hs.1, hx.1]))
            fun x hx ↦ div_nonneg (by positivity) (by linarith [hs.1, hx.1])
      change -r t ≤ -r 0 at h; linarith
    · exact hr0 ▸ le_of_hasDerivAt_nonneg ht0 (fun s hs ↦ hr_deriv (by linarith [hs.1]))
        fun s hs ↦ hg0 ▸ le_of_hasDerivAt_nonneg hs.1 (fun x hx ↦ hg_deriv (by linarith [hx.1]))
          fun x hx ↦ div_nonneg (by positivity) (by linarith [hx.1])
  refine ⟨hnonneg, ?_⟩
  rcases le_total (-1 / 2) t with hthalf | hthalf
  · set u : ℝ → ℝ := fun s ↦ s ^ 4 / 3 - r s
    set du : ℝ → ℝ := fun s ↦ 4 * s ^ 3 / 3 - g s
    have hu_deriv {s : ℝ} (hs : -1 / 2 ≤ s) : HasDerivAt u (du s) s :=
      ((((hasDerivAt_id' s).pow 4).div_const 3).sub (hr_deriv (by linarith))).congr_deriv
        (by simp [du])
    have hdu_deriv {s : ℝ} (hs : -1 / 2 ≤ s) :
        HasDerivAt du (2 * s ^ 2 * (1 + 2 * s) / (1 + s)) s := by
      have h1s : 1 + s ≠ 0 := by linarith
      exact (((((hasDerivAt_id' s).pow 3).const_mul 4).div_const 3).sub
        (hg_deriv (by linarith))).congr_deriv (by field_simp [h1s]; push_cast; ring)
    have hdu0 : du 0 = 0 := by simp [du, hg0]
    have hu0 : u 0 = 0 := by simp [u, hr0]
    have hu_nonneg : 0 ≤ u t := by
      rcases le_total t 0 with ht0 | ht0
      · have h := le_of_hasDerivAt_nonneg (φ := fun x ↦ -u x) ht0
          (fun s hs ↦ (hu_deriv (hthalf.trans hs.1)).neg) fun s hs ↦ neg_nonneg.mpr <| hdu0 ▸
            le_of_hasDerivAt_nonneg hs.2 (fun x hx ↦ hdu_deriv (by linarith [hs.1, hx.1]))
              fun x hx ↦ div_nonneg (mul_nonneg (by positivity) (by linarith [hs.1, hx.1]))
                (by linarith [hs.1, hx.1])
        change -u t ≤ -u 0 at h; linarith
      · exact hu0 ▸ le_of_hasDerivAt_nonneg ht0 (fun s hs ↦ hu_deriv (by linarith [hs.1]))
          fun s hs ↦ hdu0 ▸ le_of_hasDerivAt_nonneg hs.1 (fun x hx ↦ hdu_deriv (by linarith [hx.1]))
            fun x hx ↦ div_nonneg (mul_nonneg (by positivity) (by linarith [hx.1]))
              (by linarith [hx.1])
    have ht4 : 0 ≤ t ^ 4 := by positivity
    change 0 ≤ t ^ 4 / 3 - (2 * klFun (1 + t) - (t ^ 2 - t ^ 3 / 3)) at hu_nonneg
    linarith
  · have hkl : klFun (1 + t) = (1 + t) * Real.log (1 + t) - t := by rw [klFun_apply]; ring
    have hlog : (1 + t) * Real.log (1 + t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
    have ht2 : 1 / 4 ≤ t ^ 2 := by nlinarith
    have ht4 : 1 / 16 ≤ t ^ 4 := by nlinarith
    have ht3 : t ^ 3 ≤ 0 := by nlinarith [sq_nonneg t]
    rw [hkl]; linarith

private lemma poisson_centered_moments (r : ℝ≥0) :
    HasSum (fun k : ℕ ↦ Real.exp (-r) * (r : ℝ) ^ k / k.factorial * ((k : ℝ) - r) ^ 2) (r : ℝ) ∧
    HasSum (fun k : ℕ ↦ Real.exp (-r) * (r : ℝ) ^ k / k.factorial * ((k : ℝ) - r) ^ 3) (r : ℝ) ∧
    HasSum (fun k : ℕ ↦ Real.exp (-r) * (r : ℝ) ^ k / k.factorial * ((k : ℝ) - r) ^ 4)
      (3 * (r : ℝ) ^ 2 + r) := by
  set p : ℕ → ℝ := fun k ↦ Real.exp (-r) * (r : ℝ) ^ k / k.factorial
  have h0 : HasSum (fun k : ℕ ↦ p k * 1) 1 := by simpa [p] using hasSum_one_poissonMeasure r
  have h1 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 1
  have h2 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 2
  have h3 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 3
  have h4 := TauCeti.Probability.hasSum_descFactorial_poissonMeasure r 4
  have hd1 (k : ℕ) : (k.descFactorial 1 : ℝ) = (k : ℝ) := by simp
  have hd2 (k : ℕ) : (k.descFactorial 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    rcases k with _ | _ | k <;> simp [Nat.descFactorial_succ]; ring
  have hd3 (k : ℕ) : (k.descFactorial 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
    rcases k with _ | _ | _ | k <;> simp [Nat.descFactorial_succ]; ring
  have hd4 (k : ℕ) : (k.descFactorial 4 : ℝ) =
      (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
    rcases k with _ | _ | _ | _ | k <;> simp [Nat.descFactorial_succ]; ring
  refine ⟨?_, ?_, ?_⟩
  · convert (h2.add (h1.mul_right (1 - 2 * (r : ℝ)))).add (h0.mul_right ((r : ℝ) ^ 2)) using 1
    · ext k; simp only [p, hd1, hd2]; ring
    · ring
  · convert ((h3.add (h2.mul_right (3 - 3 * (r : ℝ)))).add
      (h1.mul_right (1 - 3 * (r : ℝ) + 3 * (r : ℝ) ^ 2))).add
      (h0.mul_right (-(r : ℝ) ^ 3)) using 1
    · ext k; simp only [p, hd1, hd2, hd3]; ring
    · ring
  · convert (((h4.add (h3.mul_right (6 - 4 * (r : ℝ)))).add
      (h2.mul_right (7 - 12 * (r : ℝ) + 6 * (r : ℝ) ^ 2))).add
      (h1.mul_right (1 - 4 * (r : ℝ) + 6 * (r : ℝ) ^ 2 - 4 * (r : ℝ) ^ 3))).add
      (h0.mul_right ((r : ℝ) ^ 4)) using 1
    · ext k; simp only [p, hd1, hd2, hd3, hd4]; ring
    · ring

private lemma poissonKLDiscrepancy_series_sandwich {β : ℝ} (hβ : 0 < β) :
    ∃ L U : ℕ → ℝ,
      (∀ y : ℕ,
        Real.exp (-β.toNNReal) * (β.toNNReal : ℝ) ^ y / y.factorial * L y ≤
          Real.exp (-β.toNNReal) * (β.toNNReal : ℝ) ^ y / y.factorial * poissonKLDiscrepancy β y ∧
        Real.exp (-β.toNNReal) * (β.toNNReal : ℝ) ^ y / y.factorial * poissonKLDiscrepancy β y ≤
          Real.exp (-β.toNNReal) * (β.toNNReal : ℝ) ^ y / y.factorial * U y) ∧
      HasSum (fun y : ℕ ↦ Real.exp (-β.toNNReal) * (β.toNNReal : ℝ) ^ y / y.factorial * L y)
        (1 - 1 / (3 * β)) ∧
      HasSum (fun y : ℕ ↦ Real.exp (-β.toNNReal) * (β.toNNReal : ℝ) ^ y / y.factorial * U y)
        (1 - 1 / (3 * β) + 96 / β + 32 / β ^ 2) := by
  set r := β.toNNReal; set p : ℕ → ℝ := fun y ↦ Real.exp (-r) * (r : ℝ) ^ y / y.factorial
  have hr : (r : ℝ) = β := Real.coe_toNNReal β hβ.le
  obtain ⟨hm2, hm3, hm4⟩ := poisson_centered_moments r
  let L : ℕ → ℝ := fun y ↦ ((y : ℝ) - β) ^ 2 / β - ((y : ℝ) - β) ^ 3 / (3 * β ^ 2)
  let U : ℕ → ℝ := fun y ↦ L y + 32 * ((y : ℝ) - β) ^ 4 / β ^ 3
  refine ⟨L, U, fun y ↦ ?_, ?_, ?_⟩
  · have hp : 0 ≤ p y := by dsimp [p]; positivity
    set t := ((y : ℝ) - β) / β
    have ht : -1 ≤ t := by dsimp [t]; rw [le_div_iff₀ hβ]; linarith [Nat.cast_nonneg (α := ℝ) y]
    have h1t : 1 + t = (y : ℝ) / β := by dsimp [t]; have := hβ.ne'; field_simp; ring
    obtain ⟨hs_lo, hs_hi⟩ := klFun_taylor_sandwich ht
    have hF : poissonKLDiscrepancy β y = β * (2 * klFun (1 + t)) := by
      rw [poissonKLDiscrepancy_eq_mul_klFun hβ, h1t]; ring
    have hL_eq : L y = β * (t ^ 2 - t ^ 3 / 3) := by dsimp [L, t]; have := hβ.ne'; field_simp
    have hU_eq : U y = β * (t ^ 2 - t ^ 3 / 3 + 32 * t ^ 4) := by
      dsimp [U, L, t]; have := hβ.ne'; field_simp
    exact ⟨mul_le_mul_of_nonneg_left (by rw [hL_eq, hF]; nlinarith) hp,
      mul_le_mul_of_nonneg_left (by rw [hF, hU_eq]; nlinarith) hp⟩
  · convert (hm2.mul_right (1 / β)).sub (hm3.mul_right (1 / (3 * β ^ 2))) using 1
    · ext y; dsimp [p, L]; rw [hr]; ring
    · rw [hr]; have := hβ.ne'; field_simp
  · convert ((hm2.mul_right (1 / β)).sub (hm3.mul_right (1 / (3 * β ^ 2)))).add
      (hm4.mul_right (32 / β ^ 3)) using 1
    · ext y; dsimp [p, U, L]; rw [hr]; ring
    · rw [hr]; have := hβ.ne'; field_simp; ring

/-- For every `β > 0`, `poissonKLDiscrepancy β` is integrable with respect to the Poisson
distribution `Po(β.toNNReal)`. -/
theorem integrable_poissonKLDiscrepancy {β : ℝ} (hβ : 0 < β) :
    Integrable (poissonKLDiscrepancy β) Po(β.toNNReal) := by
  obtain ⟨L, U, hpt, -, hU⟩ := poissonKLDiscrepancy_series_sandwich hβ
  rw [integrable_poissonMeasure_iff]
  refine Summable.of_nonneg_of_le (fun y ↦ by positivity) (fun y ↦ ?_) hU.summable
  rw [Real.norm_of_nonneg (poissonKLDiscrepancy_nonneg hβ y)]; exact (hpt y).2

/-- Explicit two-sided Taylor-moment bounds on `𝔼[F(Y_β)] - 1` for every `β > 0`. -/
theorem integral_poissonKLDiscrepancy_sub_one_bounds {β : ℝ} (hβ : 0 < β) :
    -1 / (3 * β) ≤ (∫ y, poissonKLDiscrepancy β y ∂Po(β.toNNReal)) - 1 ∧
      (∫ y, poissonKLDiscrepancy β y ∂Po(β.toNNReal)) - 1 ≤
        -1 / (3 * β) + 96 / β + 32 / β ^ 2 := by
  obtain ⟨L, U, hpt, hL, hU⟩ := poissonKLDiscrepancy_series_sandwich hβ
  have hF : HasSum (fun y : ℕ ↦
      Real.exp (-β.toNNReal) * (β.toNNReal : ℝ) ^ y / y.factorial * poissonKLDiscrepancy β y)
      (∫ y, poissonKLDiscrepancy β y ∂Po(β.toNNReal)) := by
    simpa [smul_eq_mul] using hasSum_integral_poissonMeasure (integrable_poissonKLDiscrepancy hβ)
  have hle1 := hasSum_le (fun y ↦ (hpt y).1) hL hF
  have hle2 := hasSum_le (fun y ↦ (hpt y).2) hF hU
  have hneg : -1 / (3 * β) = -(1 / (3 * β)) := neg_div _ _
  exact ⟨by linarith, by linarith⟩

/-- Explicit quantitative bound `|𝔼[F(Y_β)] - 1| ≤ 128 / β` for all `β ≥ 1`. -/
theorem abs_integral_poissonKLDiscrepancy_sub_one_le {β : ℝ} (hβ : 1 ≤ β) :
    |(∫ y, poissonKLDiscrepancy β y ∂Po(β.toNNReal)) - 1| ≤ 128 / β := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  obtain ⟨hlo, hhi⟩ := integral_poissonKLDiscrepancy_sub_one_bounds hβ_pos
  have hsq : 32 / β ^ 2 ≤ 32 / β := by rw [div_le_div_iff₀ (pow_pos hβ_pos 2) hβ_pos]; nlinarith
  have hinv_pos : 0 ≤ 1 / β := by positivity
  rw [abs_le]
  exact ⟨by linarith [show -1 / (3 * β) = -(1 / 3) * (1 / β) by ring,
      show 128 / β = 128 * (1 / β) by ring],
    by linarith [show -1 / (3 * β) = -(1 / 3) * (1 / β) by ring,
      show 96 / β = 96 * (1 / β) by ring, show 32 / β = 32 * (1 / β) by ring,
      show 128 / β = 128 * (1 / β) by ring]⟩

/-- **Poisson Kullback-Leibler discrepancy estimate** (Lemma 10, ``): for
`Y_β ~ Po(β)`, `𝔼[F(Y_β)] - 1 = O(1 / β)` as `β → ∞`. -/
theorem integral_poissonKLDiscrepancy_sub_one_isBigO :
    (fun β : ℝ ↦ (∫ y, poissonKLDiscrepancy β y ∂Po(β.toNNReal)) - 1) =O[atTop]
      (fun β : ℝ ↦ 1 / β) := by
  refine Asymptotics.IsBigO.of_bound 128 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / β)]
  exact (abs_integral_poissonKLDiscrepancy_sub_one_le hβ).trans_eq (by ring)

end Papers.arxiv_2108_03642
