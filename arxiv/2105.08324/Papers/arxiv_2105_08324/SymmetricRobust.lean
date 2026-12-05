module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihua Wu, Runzi Liu, Qinghai Yang, Tony Q.
   S. Quek, "Learning-Based Robust Resource allocation for D2D Underlaying Cellular Network",
   arXiv:2105.08324 (v1), https://arxiv.org/abs/2105.08324. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08324.SystemModel
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.Conic.SecondOrderCone

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Symmetrical-Geometry Uncertainty Models and Robust Counterparts

This module formalizes Section III-A, Section III-B, and Section III-C (Equations (8)--(28)) of
Wu, Liu, Yang, and Quek, *"Learning-Based Robust Resource allocation for D2D Underlaying Cellular
Network"* (arXiv:2105.08324v1), under standard Lean axioms.

## Main declarations

* **Polytope model (Section III-A, eqs. (8)--(15))**: `polytopeScore`, `polytopeSet`,
  `calibratedPolytopeRadius`, `polytopeMatrix`, `polytopeDualObj`, `PolytopeExactDualFeasible`,
  `forall_mem_polytopeSet_iff_exists_exactDual`, `forall_mem_polytopeSet_iff_closedForm`,
  `PolytopeRobustDualConstraint`, `exists_polytopeRobustDualConstraint_iff_forall_nonneg`,
  `exists_polytopeRobustDualConstraint_iff_exact_of_sign`,
  `polytope_radius_lt_of_exists_robustDualConstraint`,
  `exists_polytopeRobustDualConstraint_unconstrained_counterexample`,
  `chanceAllocationFeasible_of_polytope`.
* **Ellipsoidal model (Section III-B, eqs. (16)--(22))**: `ellipsoidScore`, `ellipsoidSet`,
  `calibratedEllipsoidRadius`, `ellipsoidSet_eq_ball_image`, `ellipsoidSupport_attained`,
  `ellipsoidSupport_iff`, `EllipsoidRobustConstraint`,
  `ellipsoidRobustConstraint_iff_mem_secondOrderCone`, `convex_ellipsoidRobustConstraint`,
  `forall_mem_ellipsoidSet_iff_robustConstraint`, `ellipsoid_quantile_delta_counterexample`,
  `chanceAllocationFeasible_of_ellipsoid`.
* **Box model (Section III-C, eqs. (23)--(28))**: `boxScore`, `boxSet`, `calibratedBoxRadius`,
  `boxMatrix`, `boxDualObj`, `BoxExactDualFeasible`, `forall_mem_boxSet_iff_exists_exactDual`,
  `forall_mem_boxSet_iff_closedForm`, `BoxRobustDualConstraint`,
  `exists_boxRobustDualConstraint_iff_forall_nonneg`,
  `exists_boxRobustDualConstraint_iff_exact_of_sign`,
  `box_radius_lt_of_exists_robustDualConstraint`,
  `exists_boxRobustDualConstraint_unconstrained_counterexample`, `chanceAllocationFeasible_of_box`.
* **Geometric hierarchy & witness**: `polytopeSet_subset_ellipsoidSet_sq`,
  `ellipsoidSet_sq_subset_boxSet`, `polytopeSet_subset_boxSet`,
  `exists_nondegenerate_symmetric_robust_witness`.

## Formalization Notes

* Equations (14)--(15) and (27)--(28): the literal dual constraints `-(Mᵀ *ᵥ x) ≤ p` and
  `-(Mᵀ *ᵥ y) ≤ p` equal exact LP duality on `g ≥ 0` (and for physical D2D vectors `p 1 ≤ 0`
  with `γ_min^d > 0, ḡ ≥ 0`), yet fail unconstrained robust feasibility when `g` can take
  negative coordinates.
* Equation (18) (line 279): `k_e* = ⌈(1 - δ) N⌉` uses the estimation-error parameter `δ` in place
  of the outage tolerance `ε`, failing `(1 - ε)` empirical coverage whenever `δ > ε`.
-/

public section

namespace Papers.arxiv_2105_08324

open MeasureTheory Set Finset
open scoped InnerProductSpace Matrix ENNReal NNReal

/-! ### Private Inner-Product, Convexity, and Polyhedral LP Duality Helpers -/

section PrivateHelpers

private lemma inner_eq_dotProduct (p g : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, g⟫_ℝ = p.ofLp ⬝ᵥ g.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

private lemma inner_eq_two (p g : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, g⟫_ℝ = p 0 * g 0 + p 1 * g 1 := by
  rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_two]

private lemma forall_fin_four_iff (P : Fin 4 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma abs_convex_comb_sub_le (gBar g₁ g₂ : EuclideanSpace ℝ (Fin 2)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (i : Fin 2) :
    |(a • g₁ + b • g₂) i - gBar i| ≤ a * |g₁ i - gBar i| + b * |g₂ i - gBar i| := by
  have hsplit : (a • g₁ + b • g₂) i - gBar i = a * (g₁ i - gBar i) + b * (g₂ i - gBar i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      a * g₁ i + b * g₂ i - gBar i = a * g₁ i + b * g₂ i - (a + b) * gBar i := by
        rw [hab, one_mul]
      _ = a * (g₁ i - gBar i) + b * (g₂ i - gBar i) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans
    (add_le_add (by rw [abs_mul, abs_of_nonneg ha]) (by rw [abs_mul, abs_of_nonneg hb]))

private lemma dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : m → ℝ) (v : n → ℝ) : (Aᵀ *ᵥ x) ⬝ᵥ v = x ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

private lemma dotProduct_elim {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (x : m₁ → ℝ) (u : m₂ → ℝ) (a : m₁ → ℝ) (b : m₂ → ℝ) :
    Sum.elim x u ⬝ᵥ Sum.elim a b = x ⬝ᵥ a + u ⬝ᵥ b := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma fromRows_transpose_mulVec_elim (M : Matrix (Fin 4) (Fin 2) ℝ)
    (x : Fin 4 → ℝ) (u : Fin 2 → ℝ) :
    (Matrix.fromRows M (-1))ᵀ *ᵥ Sum.elim x u = Mᵀ *ᵥ x - u := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
    Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Sum.elim_inl, Sum.elim_inr,
    Pi.sub_apply, Matrix.neg_apply, Matrix.one_apply]
  have hunit : (∑ k : Fin 2, -(if k = j then (1 : ℝ) else 0) * u k) = -u j := by
    fin_cases j <;> simp
  rw [hunit, sub_eq_add_neg]

private lemma robustDual_smul_aux (M : Matrix (Fin 4) (Fin 2) ℝ)
    {gBar p : EuclideanSpace ℝ (Fin 2)} {R γdMin α : ℝ} {x : Fin 4 → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hMx : -(Mᵀ *ᵥ x) ≤ p.ofLp)
    (hObj : γdMin ≤ -((fun _ ↦ R) + M *ᵥ gBar.ofLp) ⬝ᵥ x) (hα : 1 ≤ α) (hγ : 0 ≤ γdMin) :
    (∀ i, 0 ≤ (α • x) i) ∧ -(Mᵀ *ᵥ (α • x)) ≤ (α • p).ofLp ∧
      γdMin ≤ -((fun _ ↦ R) + M *ᵥ gBar.ofLp) ⬝ᵥ (α • x) := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  refine ⟨fun i ↦ mul_nonneg hα0 (hx0 i), fun j ↦ ?_, ?_⟩
  · have hj := hMx j
    simp only [Matrix.mulVec_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_smul] at hj ⊢
    nlinarith
  · rw [dotProduct_smul, smul_eq_mul]
    calc
      γdMin ≤ α * γdMin := by nlinarith
      _ ≤ α * (-((fun _ ↦ R) + M *ᵥ gBar.ofLp) ⬝ᵥ x) := mul_le_mul_of_nonneg_left hObj hα0

private lemma forall_mem_polyhedron_iff_exactDual_aux (M : Matrix (Fin 4) (Fin 2) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (gBar p : EuclideanSpace ℝ (Fin 2)) (R γdMin : ℝ)
    (hR : 0 ≤ R)
    (hS : ∀ g, g ∈ S ↔ g.ofLp - gBar.ofLp ∈ Matrix.matrixPolyhedron M (fun _ ↦ R)) :
    (∀ g ∈ S, γdMin ≤ ⟪p, g⟫_ℝ) ↔
      ∃ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) ∧ -(Mᵀ *ᵥ x) = p.ofLp ∧
        γdMin ≤ -((fun _ ↦ R) + M *ᵥ gBar.ofLp) ⬝ᵥ x := by
  have hne : (Matrix.matrixPolyhedron M (fun _ ↦ R)).Nonempty :=
    ⟨0, by simp [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, hR]⟩
  have htrans : (∀ g ∈ S, γdMin ≤ ⟪p, g⟫_ℝ) ↔
      ∀ s ∈ Matrix.matrixPolyhedron M (fun _ ↦ R),
        (-p.ofLp) ⬝ᵥ s ≤ p.ofLp ⬝ᵥ gBar.ofLp - γdMin := by
    refine ⟨fun h s hs ↦ ?_, fun h g hgS ↦ ?_⟩
    · let g : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (s + gBar.ofLp)
      have hpg := h g ((hS g).mpr (by simpa [g] using hs))
      rw [inner_eq_dotProduct, show g.ofLp = s + gBar.ofLp from rfl, dotProduct_add] at hpg
      rw [neg_dotProduct]; linarith
    · have hs := h (g.ofLp - gBar.ofLp) ((hS g).mp hgS)
      rw [neg_dotProduct, dotProduct_sub] at hs; rw [inner_eq_dotProduct]; linarith
  rw [htrans, Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hne (-p.ofLp) _]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx0, hMx, hObj⟩
    have hneg : -(Mᵀ *ᵥ x) = p.ofLp := by rw [hMx, neg_neg]
    have hpair : p.ofLp ⬝ᵥ gBar.ofLp = -(x ⬝ᵥ (M *ᵥ gBar.ofLp)) := by
      rw [← hneg, neg_dotProduct, dotProduct_transpose_mulVec]
    rw [hpair] at hObj
    have hgoal : γdMin ≤ -((fun _ ↦ R) + M *ᵥ gBar.ofLp) ⬝ᵥ x := by
      rw [neg_dotProduct, add_dotProduct, dotProduct_comm (M *ᵥ gBar.ofLp) x,
        dotProduct_comm (fun _ : Fin 4 ↦ R) x]
      linarith
    exact ⟨x, fun i ↦ hx0 i, hneg, hgoal⟩
  · rintro ⟨x, hx0, hneg, hObj⟩
    have hMx : Mᵀ *ᵥ x = -p.ofLp := by rw [← hneg, neg_neg]
    have hpair : p.ofLp ⬝ᵥ gBar.ofLp = -(x ⬝ᵥ (M *ᵥ gBar.ofLp)) := by
      rw [← hneg, neg_dotProduct, dotProduct_transpose_mulVec]
    rw [hpair]
    rw [neg_dotProduct, add_dotProduct, dotProduct_comm (M *ᵥ gBar.ofLp) x,
      dotProduct_comm (fun _ : Fin 4 ↦ R) x] at hObj
    exact ⟨x, fun i ↦ hx0 i, hMx, by linarith⟩

private lemma exists_robustDual_iff_forall_nonneg_aux (M : Matrix (Fin 4) (Fin 2) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (gBar p : EuclideanSpace ℝ (Fin 2)) (R γdMin : ℝ)
    (hR : 0 ≤ R) (hg0 : 0 ≤ gBar 0) (hg1 : 0 ≤ gBar 1)
    (hS : ∀ g, g ∈ S ↔ g.ofLp - gBar.ofLp ∈ Matrix.matrixPolyhedron M (fun _ ↦ R)) :
    (∃ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) ∧ -(Mᵀ *ᵥ x) ≤ p.ofLp ∧
        γdMin ≤ -((fun _ ↦ R) + M *ᵥ gBar.ofLp) ⬝ᵥ x) ↔
      ∀ g ∈ S, 0 ≤ g 0 → 0 ≤ g 1 → γdMin ≤ ⟪p, g⟫_ℝ := by
  let G : Matrix (Fin 4 ⊕ Fin 2) (Fin 2) ℝ := Matrix.fromRows M (-1)
  let rhs : Fin 4 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ R) gBar.ofLp
  have hne : (Matrix.matrixPolyhedron G rhs).Nonempty := ⟨0, fun i ↦ by
    rcases i with i | j
    · simp [G, rhs, hR]
    · fin_cases j <;> simp [G, rhs, hg0, hg1]⟩
  have hmem : ∀ s : Fin 2 → ℝ, s ∈ Matrix.matrixPolyhedron G rhs ↔
      s ∈ Matrix.matrixPolyhedron M (fun _ ↦ R) ∧ 0 ≤ s 0 + gBar 0 ∧ 0 ≤ s 1 + gBar 1 := by
    intro s
    simp only [Matrix.mem_matrixPolyhedron_iff, G, Matrix.fromRows_mulVec, Pi.le_def, Sum.forall,
      Sum.elim_inl, Sum.elim_inr, rhs, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply,
      Fin.forall_fin_two]
    exact ⟨fun ⟨h1, h20, h21⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h20, h21⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  have htrans : (∀ g ∈ S, 0 ≤ g 0 → 0 ≤ g 1 → γdMin ≤ ⟪p, g⟫_ℝ) ↔
      ∀ s ∈ Matrix.matrixPolyhedron G rhs, (-p.ofLp) ⬝ᵥ s ≤ p.ofLp ⬝ᵥ gBar.ofLp - γdMin := by
    refine ⟨fun h s hs ↦ ?_, fun h g hgS hg0' hg1' ↦ ?_⟩
    · rcases (hmem s).mp hs with ⟨hsM, hs0, hs1⟩
      let g : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (s + gBar.ofLp)
      have hpg := h g ((hS g).mpr (by simpa [g] using hsM)) hs0 hs1
      rw [inner_eq_dotProduct, show g.ofLp = s + gBar.ofLp from rfl, dotProduct_add] at hpg
      rw [neg_dotProduct]; linarith
    · have hsG : g.ofLp - gBar.ofLp ∈ Matrix.matrixPolyhedron G rhs :=
        (hmem _).mpr ⟨(hS g).mp hgS, by dsimp; linarith, by dsimp; linarith⟩
      have hs := h (g.ofLp - gBar.ofLp) hsG
      rw [neg_dotProduct, dotProduct_sub] at hs; rw [inner_eq_dotProduct]; linarith
  rw [htrans, Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hne (-p.ofLp) _]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx0, hle, hObj⟩
    let u : Fin 2 → ℝ := p.ofLp + Mᵀ *ᵥ x
    refine ⟨Sum.elim x u, fun i ↦ ?_, ?_, ?_⟩
    · rcases i with i | j
      · exact hx0 i
      · change 0 ≤ u j; dsimp [u]; have hj := hle j; dsimp at hj; linarith
    · rw [fromRows_transpose_mulVec_elim]; ext j; simp [u]
    · rw [dotProduct_elim]
      have hu_dot : u ⬝ᵥ gBar.ofLp = p.ofLp ⬝ᵥ gBar.ofLp + x ⬝ᵥ (M *ᵥ gBar.ofLp) := by
        simp only [u, add_dotProduct, dotProduct_transpose_mulVec]
      rw [hu_dot]
      rw [neg_dotProduct, add_dotProduct, dotProduct_comm (M *ᵥ gBar.ofLp) x,
        dotProduct_comm (fun _ : Fin 4 ↦ R) x] at hObj
      linarith
  · rintro ⟨μ, hμ0, hGμ, hObj⟩
    let x : Fin 4 → ℝ := fun i ↦ μ (Sum.inl i)
    let u : Fin 2 → ℝ := fun j ↦ μ (Sum.inr j)
    have hμ_eq : μ = Sum.elim x u := by ext i; rcases i with i | j <;> rfl
    rw [hμ_eq, fromRows_transpose_mulVec_elim] at hGμ
    rw [hμ_eq, dotProduct_elim] at hObj
    have hu_eq : u = p.ofLp + Mᵀ *ᵥ x := by
      ext j; have hj := congrFun hGμ j; dsimp at hj ⊢; linarith
    have hu_dot : u ⬝ᵥ gBar.ofLp = p.ofLp ⬝ᵥ gBar.ofLp + x ⬝ᵥ (M *ᵥ gBar.ofLp) := by
      rw [hu_eq, add_dotProduct, dotProduct_transpose_mulVec]
    rw [hu_dot] at hObj
    refine ⟨x, fun i ↦ hμ0 (Sum.inl i), fun j ↦ ?_, ?_⟩
    · have hj : 0 ≤ μ (Sum.inr j) := hμ0 (Sum.inr j)
      have hju := congrFun hu_eq j
      dsimp [u] at hju; dsimp; linarith
    · rw [neg_dotProduct, add_dotProduct, dotProduct_comm (M *ᵥ gBar.ofLp) x,
        dotProduct_comm (fun _ : Fin 4 ↦ R) x]
      linarith

end PrivateHelpers

/-! ### 1. Polytope Uncertainty Model (Section III-A, Equations (8)--(15)) -/

section PolytopeModel

/-- Polytope deviation score `t_p(g) = |g 0 - gBar 0| + |g 1 - gBar 1|` (Equation (10)). -/
noncomputable def polytopeScore (gBar g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |g 0 - gBar 0| + |g 1 - gBar 1|

/-- Definitional equality for `polytopeScore`. -/
theorem polytopeScore_def : polytopeScore = fun gBar g ↦ |g 0 - gBar 0| + |g 1 - gBar 1| := by rfl

/-- Evaluation formula for `polytopeScore`. -/
@[simp, grind =] theorem polytopeScore_apply (gBar g : EuclideanSpace ℝ (Fin 2)) :
    polytopeScore gBar g = |g 0 - gBar 0| + |g 1 - gBar 1| := by rfl

theorem polytopeScore_nonneg (gBar g : EuclideanSpace ℝ (Fin 2)) : 0 ≤ polytopeScore gBar g :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

@[grind =] theorem polytopeScore_self (gBar : EuclideanSpace ℝ (Fin 2)) :
    polytopeScore gBar gBar = 0 := by simp

theorem continuous_polytopeScore (gBar : EuclideanSpace ℝ (Fin 2)) :
    Continuous (polytopeScore gBar) := by
  have hfn : polytopeScore gBar = fun g ↦ |g 0 - gBar 0| + |g 1 - gBar 1| := by
    ext g; exact polytopeScore_apply gBar g
  rw [hfn]
  exact (((PiLp.continuous_apply 2 _ 0).sub continuous_const).abs).add
    (((PiLp.continuous_apply 2 _ 1).sub continuous_const).abs)

theorem measurable_polytopeScore (gBar : EuclideanSpace ℝ (Fin 2)) :
    Measurable (polytopeScore gBar) := (continuous_polytopeScore gBar).measurable

/-- Polytope uncertainty set `{g | |g 0 - gBar 0| + |g 1 - gBar 1| ≤ Γ}` (Equation (8)). -/
def polytopeSet (gBar : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {g | polytopeScore gBar g ≤ Γ}

/-- Definitional equality for `polytopeSet`. -/
theorem polytopeSet_def (gBar : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) :
    polytopeSet gBar Γ = {g | polytopeScore gBar g ≤ Γ} := by rfl

/-- Membership characterization for `polytopeSet`. -/
@[simp, grind =] theorem mem_polytopeSet_iff {gBar g : EuclideanSpace ℝ (Fin 2)} {Γ : ℝ} :
    g ∈ polytopeSet gBar Γ ↔ polytopeScore gBar g ≤ Γ := Iff.rfl

theorem measurableSet_polytopeSet (gBar : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) :
    MeasurableSet (polytopeSet gBar Γ) :=
  measurableSet_le (measurable_polytopeScore gBar) measurable_const

theorem nonempty_polytopeSet_iff (gBar : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) :
    (polytopeSet gBar Γ).Nonempty ↔ 0 ≤ Γ :=
  ⟨fun ⟨g, hg⟩ ↦ (polytopeScore_nonneg gBar g).trans hg, fun hΓ ↦ ⟨gBar, by simp [hΓ]⟩⟩

theorem convex_polytopeSet (gBar : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) :
    Convex ℝ (polytopeSet gBar Γ) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rw [mem_polytopeSet_iff, polytopeScore_apply] at hg₁ hg₂ ⊢
  calc
    |(a • g₁ + b • g₂) 0 - gBar 0| + |(a • g₁ + b • g₂) 1 - gBar 1|
      ≤ (a * |g₁ 0 - gBar 0| + b * |g₂ 0 - gBar 0|) +
          (a * |g₁ 1 - gBar 1| + b * |g₂ 1 - gBar 1|) :=
          add_le_add (abs_convex_comb_sub_le gBar g₁ g₂ ha hb hab 0)
            (abs_convex_comb_sub_le gBar g₁ g₂ ha hb hab 1)
    _ = a * (|g₁ 0 - gBar 0| + |g₁ 1 - gBar 1|) +
          b * (|g₂ 0 - gBar 0| + |g₂ 1 - gBar 1|) := by ring
    _ ≤ a * Γ + b * Γ :=
          add_le_add (mul_le_mul_of_nonneg_left hg₁ ha) (mul_le_mul_of_nonneg_left hg₂ hb)
    _ = Γ := by rw [← add_mul, hab, one_mul]

/-- Quantile-calibrated polytope radius `Γ` around `sampleMean ξ` (Equations (9), (11)--(12)). -/
noncomputable def calibratedPolytopeRadius {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : ℝ :=
  empiricalQuantileRadius hN (polytopeScore (sampleMean ξ)) ξ ε

/-- Definitional unfolding of `calibratedPolytopeRadius`. -/
theorem calibratedPolytopeRadius_def {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    calibratedPolytopeRadius hN ξ ε =
      empiricalQuantileRadius hN (polytopeScore (sampleMean ξ)) ξ ε := by rfl

theorem calibratedPolytopeRadius_nonneg {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : 0 ≤ calibratedPolytopeRadius hN ξ ε := by
  rw [calibratedPolytopeRadius_def]
  exact empiricalQuantileRadius_nonneg hN (polytopeScore_nonneg _) ξ ε

theorem empiricalFiniteMeasure_real_polytopeSet_ge {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - ε ≤
      (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (EuclideanSpace ℝ (Fin 2))).real
        (polytopeSet (sampleMean ξ) (calibratedPolytopeRadius hN ξ ε)) := by
  rw [polytopeSet_def, calibratedPolytopeRadius_def]
  exact empiricalFiniteMeasure_real_empiricalQuantile_ge hN (measurable_polytopeScore _) ξ hε

/-- Weight matrix `M_p ∈ ℝ^{4 × 2}` representing the `ℓ₁` polytope constraints (line 247). -/
def polytopeMatrix : Matrix (Fin 4) (Fin 2) ℝ := !![1, 1; 1, -1; -1, 1; -1, -1]

/-- Definitional equality for `polytopeMatrix`. -/
theorem polytopeMatrix_def : polytopeMatrix = !![1, 1; 1, -1; -1, 1; -1, -1] := by rfl

@[simp, grind =] theorem polytopeMatrix_mulVec (v : Fin 2 → ℝ) :
    polytopeMatrix *ᵥ v = ![v 0 + v 1, v 0 - v 1, -v 0 + v 1, -v 0 - v 1] := by
  ext i
  fin_cases i <;> simp [polytopeMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

@[simp, grind =] theorem polytopeMatrix_transpose_mulVec (x : Fin 4 → ℝ) :
    polytopeMatrixᵀ *ᵥ x = ![x 0 + x 1 - x 2 - x 3, x 0 - x 1 + x 2 - x 3] := by
  ext j
  fin_cases j <;>
    simp [polytopeMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem mem_polytopeSet_iff_matrixPolyhedron (gBar g : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) :
    g ∈ polytopeSet gBar Γ ↔
      g.ofLp - gBar.ofLp ∈ Matrix.matrixPolyhedron polytopeMatrix (fun _ ↦ Γ) := by
  rw [mem_polytopeSet_iff, polytopeScore_apply, Matrix.mem_matrixPolyhedron_iff,
    polytopeMatrix_mulVec, Pi.le_def, forall_fin_four_iff]
  change |g 0 - gBar 0| + |g 1 - gBar 1| ≤ Γ ↔
    (g 0 - gBar 0) + (g 1 - gBar 1) ≤ Γ ∧ (g 0 - gBar 0) - (g 1 - gBar 1) ≤ Γ ∧
      -(g 0 - gBar 0) + (g 1 - gBar 1) ≤ Γ ∧ -(g 0 - gBar 0) - (g 1 - gBar 1) ≤ Γ
  rcases le_or_gt 0 (g 0 - gBar 0) with h0 | h0 <;>
    rcases le_or_gt 0 (g 1 - gBar 1) with h1 | h1
  · rw [abs_of_nonneg h0, abs_of_nonneg h1]
    exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩, fun h ↦ h.1⟩
  · rw [abs_of_nonneg h0, abs_of_neg h1]
    exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩, fun h ↦ h.2.1⟩
  · rw [abs_of_neg h0, abs_of_nonneg h1]
    exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩, fun h ↦ h.2.2.1⟩
  · rw [abs_of_neg h0, abs_of_neg h1]
    exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩, fun h ↦ h.2.2.2⟩

theorem mem_polytopeSet_iff_mulVec_le (gBar g : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) :
    g ∈ polytopeSet gBar Γ ↔
      polytopeMatrix *ᵥ g.ofLp ≤ (fun _ ↦ Γ) + polytopeMatrix *ᵥ gBar.ofLp := by
  rw [mem_polytopeSet_iff_matrixPolyhedron, Matrix.mem_matrixPolyhedron_iff, Matrix.mulVec_sub]
  exact ⟨fun h i ↦ by have hi := h i; dsimp at hi ⊢; linarith,
    fun h i ↦ by have hi := h i; dsimp at hi ⊢; linarith⟩

/-- Dual objective `-((fun _ ↦ Γ) + polytopeMatrix *ᵥ gBar.ofLp) ⬝ᵥ x` (Equation (14)). -/
noncomputable def polytopeDualObj (gBar : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  -((fun _ ↦ Γ) + polytopeMatrix *ᵥ gBar.ofLp) ⬝ᵥ x

/-- Definitional equality for `polytopeDualObj`. -/
theorem polytopeDualObj_def :
    polytopeDualObj = fun gBar Γ x ↦ -((fun _ ↦ Γ) + polytopeMatrix *ᵥ gBar.ofLp) ⬝ᵥ x := by
  rfl

@[simp, grind =] theorem polytopeDualObj_apply (gBar : EuclideanSpace ℝ (Fin 2)) (Γ : ℝ)
    (x : Fin 4 → ℝ) :
    polytopeDualObj gBar Γ x = -((fun _ ↦ Γ) + polytopeMatrix *ᵥ gBar.ofLp) ⬝ᵥ x := by rfl

/-- Exact equality-constrained Lagrange dual feasibility for the polytope robust counterpart. -/
def PolytopeExactDualFeasible (p : EuclideanSpace ℝ (Fin 2)) (x : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ -(polytopeMatrixᵀ *ᵥ x) = p.ofLp

/-- Definitional equality for `PolytopeExactDualFeasible`. -/
theorem polytopeExactDualFeasible_def (p : EuclideanSpace ℝ (Fin 2)) (x : Fin 4 → ℝ) :
    PolytopeExactDualFeasible p x = ((∀ i, 0 ≤ x i) ∧ -(polytopeMatrixᵀ *ᵥ x) = p.ofLp) := by
  rfl

@[simp, grind =] theorem polytopeExactDualFeasible_iff {p : EuclideanSpace ℝ (Fin 2)}
    {x : Fin 4 → ℝ} :
    PolytopeExactDualFeasible p x ↔ (∀ i, 0 ≤ x i) ∧ -(polytopeMatrixᵀ *ᵥ x) = p.ofLp := Iff.rfl

/-- Exact strong LP duality for the polytope robust counterpart (Equation (13)). -/
theorem forall_mem_polytopeSet_iff_exists_exactDual {gBar p : EuclideanSpace ℝ (Fin 2)}
    {Γ γdMin : ℝ} (hΓ : 0 ≤ Γ) :
    (∀ g ∈ polytopeSet gBar Γ, γdMin ≤ ⟪p, g⟫_ℝ) ↔
      ∃ x : Fin 4 → ℝ, PolytopeExactDualFeasible p x ∧ γdMin ≤ polytopeDualObj gBar Γ x := by
  simpa only [polytopeExactDualFeasible_iff, polytopeDualObj_apply, and_assoc] using
    forall_mem_polyhedron_iff_exactDual_aux polytopeMatrix (polytopeSet gBar Γ) gBar p Γ γdMin hΓ
      (fun g ↦ mem_polytopeSet_iff_matrixPolyhedron gBar g Γ)

/-- Closed-form support-function evaluation over `polytopeSet gBar Γ` for `0 ≤ Γ`. -/
theorem forall_mem_polytopeSet_iff_closedForm {gBar p : EuclideanSpace ℝ (Fin 2)}
    {Γ γdMin : ℝ} (hΓ : 0 ≤ Γ) :
    (∀ g ∈ polytopeSet gBar Γ, γdMin ≤ ⟪p, g⟫_ℝ) ↔
      γdMin ≤ ⟪p, gBar⟫_ℝ - Γ * max |p 0| |p 1| := by
  constructor
  · intro h
    by_cases hmax : |p 1| ≤ |p 0|
    · rw [max_eq_left hmax]
      let g : EuclideanSpace ℝ (Fin 2) := gBar + !₂[if 0 ≤ p 0 then -Γ else Γ, 0]
      have hg : g ∈ polytopeSet gBar Γ := by
        rw [mem_polytopeSet_iff, polytopeScore_apply]
        simp only [g, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          add_sub_cancel_left, add_zero]
        split_ifs <;> simp [abs_of_nonneg hΓ]
      have hpg := h g hg; rw [inner_eq_two] at hpg ⊢
      simp only [g, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hpg
      by_cases hp0 : 0 ≤ p 0 <;> simp only [hp0, ↓reduceIte] at hpg
      · rw [abs_of_nonneg hp0]; linarith
      · rw [abs_of_neg (lt_of_not_ge hp0)]; linarith
    · rw [max_eq_right (le_of_not_ge hmax)]
      let g : EuclideanSpace ℝ (Fin 2) := gBar + !₂[0, if 0 ≤ p 1 then -Γ else Γ]
      have hg : g ∈ polytopeSet gBar Γ := by
        rw [mem_polytopeSet_iff, polytopeScore_apply]
        simp only [g, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          add_sub_cancel_left]
        split_ifs <;> simp [abs_of_nonneg hΓ]
      have hpg := h g hg; rw [inner_eq_two] at hpg ⊢
      simp only [g, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hpg
      by_cases hp1 : 0 ≤ p 1 <;> simp only [hp1, ↓reduceIte] at hpg
      · rw [abs_of_nonneg hp1]; linarith
      · rw [abs_of_neg (lt_of_not_ge hp1)]; linarith
  · intro h g hg
    rw [mem_polytopeSet_iff, polytopeScore_apply] at hg
    have hdiff : |⟪p, g - gBar⟫_ℝ| ≤ Γ * max |p 0| |p 1| := by
      rw [inner_eq_two]
      calc
        |p 0 * (g - gBar) 0 + p 1 * (g - gBar) 1|
          ≤ |p 0 * (g - gBar) 0| + |p 1 * (g - gBar) 1| := abs_add_le _ _
        _ = |p 0| * |g 0 - gBar 0| + |p 1| * |g 1 - gBar 1| := by
            simp only [abs_mul, PiLp.sub_apply]
        _ ≤ max |p 0| |p 1| * (|g 0 - gBar 0| + |g 1 - gBar 1|) := by
            have h0 := mul_le_mul_of_nonneg_right
              (le_max_left |p 0| |p 1|) (abs_nonneg (g 0 - gBar 0))
            have h1 := mul_le_mul_of_nonneg_right
              (le_max_right |p 0| |p 1|) (abs_nonneg (g 1 - gBar 1))
            linarith
        _ ≤ max |p 0| |p 1| * Γ :=
            mul_le_mul_of_nonneg_left hg (le_max_of_le_left (abs_nonneg _))
        _ = Γ * max |p 0| |p 1| := mul_comm _ _
    have hlow := (abs_le.mp hdiff).1
    have hlin : ⟪p, g⟫_ℝ = ⟪p, gBar⟫_ℝ + ⟪p, g - gBar⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    linarith

/-- Literal polytope dual constraint from Equations (14)--(15). -/
def PolytopeRobustDualConstraint (gBar p : EuclideanSpace ℝ (Fin 2)) (Γ γdMin : ℝ)
    (x : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ -(polytopeMatrixᵀ *ᵥ x) ≤ p.ofLp ∧ γdMin ≤ polytopeDualObj gBar Γ x

/-- Definitional equality for `PolytopeRobustDualConstraint`. -/
theorem polytopeRobustDualConstraint_def (gBar p : EuclideanSpace ℝ (Fin 2)) (Γ γdMin : ℝ)
    (x : Fin 4 → ℝ) :
    PolytopeRobustDualConstraint gBar p Γ γdMin x =
      ((∀ i, 0 ≤ x i) ∧ -(polytopeMatrixᵀ *ᵥ x) ≤ p.ofLp ∧
        γdMin ≤ polytopeDualObj gBar Γ x) := by rfl

@[simp, grind =] theorem polytopeRobustDualConstraint_iff {gBar p : EuclideanSpace ℝ (Fin 2)}
    {Γ γdMin : ℝ} {x : Fin 4 → ℝ} :
    PolytopeRobustDualConstraint gBar p Γ γdMin x ↔
      (∀ i, 0 ≤ x i) ∧ -(polytopeMatrixᵀ *ᵥ x) ≤ p.ofLp ∧ γdMin ≤ polytopeDualObj gBar Γ x :=
  Iff.rfl

theorem PolytopeRobustDualConstraint.smul {gBar p : EuclideanSpace ℝ (Fin 2)} {Γ γdMin α : ℝ}
    {x : Fin 4 → ℝ} (h : PolytopeRobustDualConstraint gBar p Γ γdMin x)
    (hα : 1 ≤ α) (hγ : 0 ≤ γdMin) :
    PolytopeRobustDualConstraint gBar (α • p) Γ γdMin (α • x) :=
  robustDual_smul_aux polytopeMatrix h.1 h.2.1 h.2.2 hα hγ

/-- Equivalence between Equations (14)--(15) and robust linear feasibility on
`polytopeSet gBar Γ ∩ {g | 0 ≤ g 0 ∧ 0 ≤ g 1}`. -/
theorem exists_polytopeRobustDualConstraint_iff_forall_nonneg
    {gBar p : EuclideanSpace ℝ (Fin 2)} {Γ γdMin : ℝ} (hΓ : 0 ≤ Γ)
    (hg0 : 0 ≤ gBar 0) (hg1 : 0 ≤ gBar 1) :
    (∃ x : Fin 4 → ℝ, PolytopeRobustDualConstraint gBar p Γ γdMin x) ↔
      ∀ g ∈ polytopeSet gBar Γ, 0 ≤ g 0 → 0 ≤ g 1 → γdMin ≤ ⟪p, g⟫_ℝ := by
  simpa only [polytopeRobustDualConstraint_iff, polytopeDualObj_apply, and_assoc] using
    exists_robustDual_iff_forall_nonneg_aux polytopeMatrix (polytopeSet gBar Γ) gBar p Γ γdMin
      hΓ hg0 hg1 (fun g ↦ mem_polytopeSet_iff_matrixPolyhedron gBar g Γ)

/-- Under physical D2D assumptions (`0 ≤ Γ`, `0 ≤ gBar`, `0 < γdMin`, `p 1 ≤ 0`), feasibility of
Equations (14)--(15) implies `Γ < gBar 0`. -/
theorem polytope_radius_lt_of_exists_robustDualConstraint
    {gBar p : EuclideanSpace ℝ (Fin 2)} {Γ γdMin : ℝ} (hΓ : 0 ≤ Γ)
    (hg0 : 0 ≤ gBar 0) (hg1 : 0 ≤ gBar 1) (hγ : 0 < γdMin) (hp1 : p 1 ≤ 0)
    (hx : ∃ x : Fin 4 → ℝ, PolytopeRobustDualConstraint gBar p Γ γdMin x) : Γ < gBar 0 := by
  have hall := (exists_polytopeRobustDualConstraint_iff_forall_nonneg hΓ hg0 hg1).mp hx
  by_contra hle
  let g : EuclideanSpace ℝ (Fin 2) := !₂[0, gBar 1]
  have hg_mem : g ∈ polytopeSet gBar Γ := by
    rw [mem_polytopeSet_iff, polytopeScore_apply]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero, add_zero,
      zero_sub, abs_neg, abs_of_nonneg hg0]
    exact not_lt.mp hle
  have hpg := hall g hg_mem (by simp [g]) (by simpa [g] using hg1)
  rw [inner_eq_two] at hpg
  simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at hpg
  linarith [mul_nonpos_of_nonpos_of_nonneg hp1 hg1]

/-- Under physical D2D assumptions (`0 ≤ Γ`, `0 ≤ gBar`, `0 < γdMin`, `p 1 ≤ 0`), Equations
(14)--(15) are equivalent to exact robust feasibility on all of `polytopeSet gBar Γ`. -/
theorem exists_polytopeRobustDualConstraint_iff_exact_of_sign
    {gBar p : EuclideanSpace ℝ (Fin 2)} {Γ γdMin : ℝ} (hΓ : 0 ≤ Γ)
    (hg0 : 0 ≤ gBar 0) (hg1 : 0 ≤ gBar 1) (hγ : 0 < γdMin) (hp1 : p 1 ≤ 0) :
    (∃ x : Fin 4 → ℝ, PolytopeRobustDualConstraint gBar p Γ γdMin x) ↔
      ∀ g ∈ polytopeSet gBar Γ, γdMin ≤ ⟪p, g⟫_ℝ := by
  constructor
  · intro hx g hg
    have hlt := polytope_radius_lt_of_exists_robustDualConstraint hΓ hg0 hg1 hγ hp1 hx
    have hall := (exists_polytopeRobustDualConstraint_iff_forall_nonneg hΓ hg0 hg1).mp hx
    have hg0_pos : 0 < g 0 := by
      rw [mem_polytopeSet_iff, polytopeScore_apply] at hg
      have h0 : |g 0 - gBar 0| ≤ Γ :=
        (le_add_of_nonneg_right (abs_nonneg (g 1 - gBar 1))).trans hg
      linarith [(abs_le.mp h0).1]
    by_cases hg1_nonneg : 0 ≤ g 1
    · exact hall g hg hg0_pos.le hg1_nonneg
    · have hg1_neg : g 1 < 0 := lt_of_not_ge hg1_nonneg
      let g' : EuclideanSpace ℝ (Fin 2) := !₂[g 0, 0]
      have hg'_mem : g' ∈ polytopeSet gBar Γ := by
        rw [mem_polytopeSet_iff, polytopeScore_apply] at hg ⊢
        have habs1 : |0 - gBar 1| ≤ |g 1 - gBar 1| := by
          rw [zero_sub, abs_neg, abs_of_nonneg hg1, abs_of_neg (by linarith)]; linarith
        simpa [g'] using (add_le_add le_rfl habs1).trans hg
      have hpg' := hall g' hg'_mem (by simpa [g'] using hg0_pos.le) (by simp [g'])
      rw [inner_eq_two] at hpg' ⊢
      simp only [g', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hpg'
      linarith [mul_nonneg_of_nonpos_of_nonpos hp1 hg1_neg.le]
  · intro h
    exact (exists_polytopeRobustDualConstraint_iff_forall_nonneg hΓ hg0 hg1).mpr
      fun g hg _ _ ↦ h g hg

/-- Counterexample showing that without physical nonnegativity/sign assumptions, Equations
(14)--(15) can be feasible while the unconstrained primal robust inequality fails on
`polytopeSet`. -/
theorem exists_polytopeRobustDualConstraint_unconstrained_counterexample :
    ∃ (gBar p : EuclideanSpace ℝ (Fin 2)) (Γ γdMin : ℝ),
      0 ≤ Γ ∧ 0 < γdMin ∧ (∃ x : Fin 4 → ℝ, PolytopeRobustDualConstraint gBar p Γ γdMin x) ∧
      ∃ g ∈ polytopeSet gBar Γ, ⟪p, g⟫_ℝ < γdMin := by
  let gBar : EuclideanSpace ℝ (Fin 2) := !₂[-10, 0]
  let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let x : Fin 4 → ℝ := ![1, 1, 0, 0]
  refine ⟨gBar, p, 1, 1, zero_le_one, zero_lt_one, ⟨x, ?_⟩, gBar, by simp, ?_⟩
  · refine ⟨fun i ↦ by fin_cases i <;> simp [x], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [x, p]
      norm_num
    · rw [polytopeDualObj_apply, neg_dotProduct, dotProduct, Fin.sum_univ_four]
      simp only [Pi.add_apply, polytopeMatrix_mulVec, gBar, x, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      norm_num
  · rw [inner_eq_two]; norm_num [p, gBar]

/-- Polytope robust counterpart certificate for `ChanceAllocationFeasible`. -/
theorem chanceAllocationFeasible_of_polytope {P : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure P] {prm : D2DNetworkParams} {gBar : EuclideanSpace ℝ (Fin 2)}
    {Γ pc pd : ℝ} {x : Fin 4 → ℝ}
    (hσ : 0 < prm.σ2) (hγd : 0 < prm.γdMin) (hΓ : 0 ≤ Γ) (hg0 : 0 ≤ gBar 0) (hg1 : 0 ≤ gBar 1)
    (hP : 1 - prm.ε ≤ P.real (polytopeSet gBar Γ))
    (hc : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd)
    (hpc0 : 0 ≤ pc) (hpcMax : pc ≤ prm.pcMax) (hpd0 : 0 ≤ pd) (hpdMax : pd ≤ prm.pdMax)
    (hg_nonneg : ∀ g ∈ polytopeSet gBar Γ, 0 ≤ g 1)
    (hx : PolytopeRobustDualConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd) Γ prm.γdMin x) :
    ChanceAllocationFeasible P prm pc pd := by
  have hp1 : powerVec prm.σ2 prm.γdMin pc pd 1 ≤ 0 := by
    rw [powerVec_one]; exact neg_nonpos.mpr (div_nonneg (mul_nonneg hpc0 hγd.le) hσ.le)
  exact chanceAllocationFeasible_of_hpr hσ hP hc hpc0 hpcMax hpd0 hpdMax hg_nonneg
    ((exists_polytopeRobustDualConstraint_iff_exact_of_sign hΓ hg0 hg1 hγd hp1).mp ⟨x, hx⟩)

end PolytopeModel

/-! ### 2. Ellipsoidal Uncertainty Set (Section III-B, Equations (16)--(22)) -/

section EllipsoidalModel

/-- Ellipsoidal squared-distance score `t_e(g) = ‖g - gBar‖ ^ 2` (Equation (17)). -/
noncomputable def ellipsoidScore (gBar g : EuclideanSpace ℝ (Fin 2)) : ℝ := ‖g - gBar‖ ^ 2

/-- Definitional equality for `ellipsoidScore`. -/
theorem ellipsoidScore_def : ellipsoidScore = fun gBar g ↦ ‖g - gBar‖ ^ 2 := by rfl

@[simp, grind =] theorem ellipsoidScore_apply (gBar g : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidScore gBar g = ‖g - gBar‖ ^ 2 := by rfl

theorem ellipsoidScore_nonneg (gBar g : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ellipsoidScore gBar g :=
  sq_nonneg _

@[grind =] theorem ellipsoidScore_self (gBar : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidScore gBar gBar = 0 := by simp

theorem ellipsoidScore_eq_dotProduct (gBar g : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidScore gBar g = (g.ofLp - gBar.ofLp) ⬝ᵥ (g.ofLp - gBar.ofLp) := by
  rw [ellipsoidScore_apply, ← real_inner_self_eq_norm_sq, inner_eq_dotProduct]; rfl

theorem ellipsoidScore_eq_sq_add_sq (gBar g : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidScore gBar g = (g 0 - gBar 0) ^ 2 + (g 1 - gBar 1) ^ 2 := by
  rw [ellipsoidScore_eq_dotProduct, dotProduct, Fin.sum_univ_two]; simp only [Pi.sub_apply]; ring

theorem continuous_ellipsoidScore (gBar : EuclideanSpace ℝ (Fin 2)) :
    Continuous (ellipsoidScore gBar) := by
  have hfn : ellipsoidScore gBar = fun g ↦ ‖g - gBar‖ ^ 2 := by
    ext g; exact ellipsoidScore_apply gBar g
  rw [hfn]; exact (continuous_id.sub continuous_const).norm.pow 2

theorem measurable_ellipsoidScore (gBar : EuclideanSpace ℝ (Fin 2)) :
    Measurable (ellipsoidScore gBar) := (continuous_ellipsoidScore gBar).measurable

/-- Ellipsoidal uncertainty set `{g | ‖g - gBar‖ ^ 2 ≤ Λ}` (Equation (16)). -/
def ellipsoidSet (gBar : EuclideanSpace ℝ (Fin 2)) (Λ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {g | ellipsoidScore gBar g ≤ Λ}

/-- Definitional equality for `ellipsoidSet`. -/
theorem ellipsoidSet_def (gBar : EuclideanSpace ℝ (Fin 2)) (Λ : ℝ) :
    ellipsoidSet gBar Λ = {g | ellipsoidScore gBar g ≤ Λ} := by rfl

@[simp, grind =] theorem mem_ellipsoidSet_iff {gBar g : EuclideanSpace ℝ (Fin 2)} {Λ : ℝ} :
    g ∈ ellipsoidSet gBar Λ ↔ ellipsoidScore gBar g ≤ Λ := Iff.rfl

theorem measurableSet_ellipsoidSet (gBar : EuclideanSpace ℝ (Fin 2)) (Λ : ℝ) :
    MeasurableSet (ellipsoidSet gBar Λ) :=
  measurableSet_le (measurable_ellipsoidScore gBar) measurable_const

theorem nonempty_ellipsoidSet_iff (gBar : EuclideanSpace ℝ (Fin 2)) (Λ : ℝ) :
    (ellipsoidSet gBar Λ).Nonempty ↔ 0 ≤ Λ :=
  ⟨fun ⟨g, hg⟩ ↦ (ellipsoidScore_nonneg gBar g).trans hg, fun hΛ ↦ ⟨gBar, by simp [hΛ]⟩⟩

theorem convex_ellipsoidSet (gBar : EuclideanSpace ℝ (Fin 2)) (Λ : ℝ) :
    Convex ℝ (ellipsoidSet gBar Λ) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rw [mem_ellipsoidSet_iff, ellipsoidScore_apply] at hg₁ hg₂ ⊢
  have hΛ : 0 ≤ Λ := (sq_nonneg _).trans hg₁
  have h1 : ‖g₁ - gBar‖ ≤ Real.sqrt Λ := (Real.le_sqrt (norm_nonneg _) hΛ).mpr hg₁
  have h2 : ‖g₂ - gBar‖ ≤ Real.sqrt Λ := (Real.le_sqrt (norm_nonneg _) hΛ).mpr hg₂
  have hcomb : (a • g₁ + b • g₂) - gBar = a • (g₁ - gBar) + b • (g₂ - gBar) := by
    calc
      a • g₁ + b • g₂ - gBar = a • g₁ + b • g₂ - (a + b) • gBar := by rw [hab, one_smul]
      _ = a • (g₁ - gBar) + b • (g₂ - gBar) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm : ‖(a • g₁ + b • g₂) - gBar‖ ≤ Real.sqrt Λ := by
    rw [hcomb]
    calc
      ‖a • (g₁ - gBar) + b • (g₂ - gBar)‖ ≤ a * ‖g₁ - gBar‖ + b * ‖g₂ - gBar‖ :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      _ ≤ a * Real.sqrt Λ + b * Real.sqrt Λ :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = Real.sqrt Λ := by rw [← add_mul, hab, one_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hΛ)

/-- Unit-ball image representation of `ellipsoidSet gBar (ζ ^ 2)` for `0 ≤ ζ`. -/
theorem ellipsoidSet_sq_eq_ball_image (gBar : EuclideanSpace ℝ (Fin 2)) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ellipsoidSet gBar (ζ ^ 2) =
      {g | ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 1 ∧ g = gBar + ζ • u} := by
  ext g
  rw [mem_ellipsoidSet_iff, ellipsoidScore_apply, Set.mem_ofPred_eq]
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rcases hζ.eq_or_lt with rfl | hζpos
    · have hg_eq : g = gBar := sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith))
      exact ⟨0, by simp, by simp [hg_eq]⟩
    · refine ⟨ζ⁻¹ • (g - gBar), ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hζ)]
        exact (inv_mul_le_one₀ hζpos).mpr ((sq_le_sq₀ (norm_nonneg _) hζ).mp hg)
      · rw [smul_smul, mul_inv_cancel₀ hζpos.ne', one_smul, add_sub_cancel]
  · rintro ⟨u, hu, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hζ, mul_pow]
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    nlinarith [sq_nonneg ζ]

/-- Unit-ball image representation of `ellipsoidSet gBar Λ` with `ζ = √Λ` (Equation (19)). -/
theorem ellipsoidSet_eq_ball_image (gBar : EuclideanSpace ℝ (Fin 2)) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ellipsoidSet gBar Λ =
      {g | ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 1 ∧ g = gBar + Real.sqrt Λ • u} := by
  simpa only [Real.sq_sqrt hΛ] using ellipsoidSet_sq_eq_ball_image gBar (Real.sqrt_nonneg Λ)

/-- Attainment of the Cauchy--Schwarz worst-case vector on the unit ball (Equation (21)). -/
theorem ellipsoidSupport_attained (gBar p : EuclideanSpace ℝ (Fin 2)) (ζ : ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 1 ∧ ⟪p, gBar + ζ • u⟫_ℝ = ⟪p, gBar⟫_ℝ - ζ * ‖p‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, by simp, by simp⟩
  · have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    refine ⟨-(‖p‖⁻¹ • p), ?_, ?_⟩
    · rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
    · rw [inner_add_right, inner_smul_right, inner_neg_right, inner_smul_right,
        real_inner_self_eq_norm_sq, show ‖p‖⁻¹ * ‖p‖ ^ 2 = ‖p‖ by
          rw [sq, inv_mul_cancel_left₀ hpos.ne']]
      ring

/-- Closed-form worst-case support characterization over the unit Euclidean ball (Equation (21)). -/
theorem ellipsoidSupport_iff {gBar p : EuclideanSpace ℝ (Fin 2)} {ζ γdMin : ℝ} (hζ : 0 ≤ ζ) :
    (∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ≤ 1 → γdMin ≤ ⟪p, gBar + ζ • u⟫_ℝ) ↔
      γdMin ≤ ⟪p, gBar⟫_ℝ - ζ * ‖p‖ := by
  refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨u, hu, heq⟩ := ellipsoidSupport_attained gBar p ζ; linarith [h u hu]
  · have hcs : -(‖p‖ * ‖u‖) ≤ ⟪p, u⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm p u)).1
    have hmul : ‖p‖ * ‖u‖ ≤ ‖p‖ := mul_le_of_le_one_right (norm_nonneg p) hu
    rw [inner_add_right, inner_smul_right]; nlinarith

/-- Second-order cone robust counterpart constraint for the ellipsoidal set (Equation (22)). -/
def EllipsoidRobustConstraint (gBar p : EuclideanSpace ℝ (Fin 2)) (ζ γdMin : ℝ) : Prop :=
  γdMin ≤ ⟪p, gBar⟫_ℝ - ζ * ‖p‖

/-- Definitional equality for `EllipsoidRobustConstraint`. -/
theorem ellipsoidRobustConstraint_def (gBar p : EuclideanSpace ℝ (Fin 2)) (ζ γdMin : ℝ) :
    EllipsoidRobustConstraint gBar p ζ γdMin = (γdMin ≤ ⟪p, gBar⟫_ℝ - ζ * ‖p‖) := by rfl

@[simp, grind =] theorem ellipsoidRobustConstraint_iff {gBar p : EuclideanSpace ℝ (Fin 2)}
    {ζ γdMin : ℝ} :
    EllipsoidRobustConstraint gBar p ζ γdMin ↔ γdMin ≤ ⟪p, gBar⟫_ℝ - ζ * ‖p‖ := Iff.rfl

theorem EllipsoidRobustConstraint.smul {gBar p : EuclideanSpace ℝ (Fin 2)} {ζ γdMin α : ℝ}
    (h : EllipsoidRobustConstraint gBar p ζ γdMin) (hα : 1 ≤ α) (hγ : 0 ≤ γdMin) :
    EllipsoidRobustConstraint gBar (α • p) ζ γdMin := by
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  rw [ellipsoidRobustConstraint_iff] at h ⊢
  rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hα0]
  nlinarith

/-- Bridge equating `EllipsoidRobustConstraint` (for `0 ≤ ζ`) with `ProperCone.secondOrderCone`. -/
theorem ellipsoidRobustConstraint_iff_mem_secondOrderCone {gBar p : EuclideanSpace ℝ (Fin 2)}
    {ζ γdMin : ℝ} (hζ : 0 ≤ ζ) :
    EllipsoidRobustConstraint gBar p ζ γdMin ↔
      WithLp.toLp 2 (⟪p, gBar⟫_ℝ - γdMin, ζ • p) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [ProperCone.mem_secondOrderCone_iff, ellipsoidRobustConstraint_iff, WithLp.toLp_snd,
    WithLp.toLp_fst, norm_smul, Real.norm_of_nonneg hζ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem convex_ellipsoidRobustConstraint (gBar : EuclideanSpace ℝ (Fin 2)) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (γdMin : ℝ) : Convex ℝ {p | EllipsoidRobustConstraint gBar p ζ γdMin} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, ellipsoidRobustConstraint_iff] at hp₁ hp₂ ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hnorm : ‖a • p₁ + b • p₂‖ ≤ a * ‖p₁‖ + b * ‖p₂‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have ha1 := mul_le_mul_of_nonneg_left hp₁ ha
  have hb1 := mul_le_mul_of_nonneg_left hp₂ hb
  have hζn := mul_le_mul_of_nonneg_left hnorm hζ
  have hγ : (a + b) * γdMin = γdMin := by rw [hab, one_mul]
  linarith

theorem forall_mem_ellipsoidSet_iff_robustConstraint {gBar p : EuclideanSpace ℝ (Fin 2)}
    {Λ γdMin : ℝ} (hΛ : 0 ≤ Λ) :
    (∀ g ∈ ellipsoidSet gBar Λ, γdMin ≤ ⟪p, g⟫_ℝ) ↔
      EllipsoidRobustConstraint gBar p (Real.sqrt Λ) γdMin := by
  rw [ellipsoidSet_eq_ball_image gBar hΛ, ellipsoidRobustConstraint_iff,
    ← ellipsoidSupport_iff (Real.sqrt_nonneg Λ)]
  exact ⟨fun h u hu ↦ h (gBar + Real.sqrt Λ • u) ⟨u, hu, rfl⟩,
    fun h g ⟨u, hu, hgu⟩ ↦ hgu ▸ h u hu⟩

/-- Quantile-calibrated ellipsoidal radius `Λ` at outage tolerance `ε` around `sampleMean ξ`
(Equations (9), (11)--(12), (18) repaired from `δ` to `ε`). -/
noncomputable def calibratedEllipsoidRadius {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : ℝ :=
  empiricalQuantileRadius hN (ellipsoidScore (sampleMean ξ)) ξ ε

/-- Definitional unfolding of `calibratedEllipsoidRadius`. -/
theorem calibratedEllipsoidRadius_def {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    calibratedEllipsoidRadius hN ξ ε =
      empiricalQuantileRadius hN (ellipsoidScore (sampleMean ξ)) ξ ε := by rfl

theorem calibratedEllipsoidRadius_nonneg {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    0 ≤ calibratedEllipsoidRadius hN ξ ε := by
  rw [calibratedEllipsoidRadius_def]
  exact empiricalQuantileRadius_nonneg hN (ellipsoidScore_nonneg _) ξ ε

theorem empiricalFiniteMeasure_real_ellipsoidSet_ge {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - ε ≤
      (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (EuclideanSpace ℝ (Fin 2))).real
        (ellipsoidSet (sampleMean ξ) (calibratedEllipsoidRadius hN ξ ε)) := by
  rw [ellipsoidSet_def, calibratedEllipsoidRadius_def]
  exact empiricalFiniteMeasure_real_empiricalQuantile_ge hN (measurable_ellipsoidScore _) ξ hε

/-- Counterexample showing that using `k_e* = ⌈(1 - δ) N⌉` (line 279) instead of `⌈(1 - ε) N⌉`
violates the `(1 - ε)` empirical coverage guarantee whenever `δ > ε`. -/
theorem ellipsoid_quantile_delta_counterexample :
    ∃ (N : ℕ) (hN : 0 < N) (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε δ : ℝ),
      0 < ε ∧ ε < δ ∧ δ < 1 ∧ (∀ i j, 0 < ξ i j) ∧
      0 < calibratedEllipsoidRadius hN ξ δ ∧
      (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (EuclideanSpace ℝ (Fin 2))).real
        (ellipsoidSet (sampleMean ξ) (calibratedEllipsoidRadius hN ξ δ)) < 1 - ε := by
  let ξ : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![!₂[11, 10], !₂[9, 10], !₂[12, 10], !₂[8, 10]]
  have hN : 0 < (4 : ℕ) := by norm_num
  have hmean : sampleMean ξ = !₂[10, 10] := by
    ext j; rw [sampleMean_apply, Fin.sum_univ_four]; fin_cases j <;> simp [ξ] <;> norm_num
  let scores : Fin 4 → ℝ := fun i ↦ ellipsoidScore (sampleMean ξ) (ξ i)
  have hscores : scores = ![1, 1, 4, 4] := by
    ext i; dsimp [scores]; rw [ellipsoidScore_eq_sq_add_sq, hmean]
    fin_cases i <;> simp [ξ] <;> norm_num
  have hceil : Nat.ceil ((4 : ℝ) * (1 - 1 / 2)) = 2 := by norm_num
  have hrad_eq : calibratedEllipsoidRadius hN ξ (1 / 2) =
      TauCeti.orderStatistic (1 : Fin 4) scores := by
    rw [calibratedEllipsoidRadius_def, empiricalQuantileRadius_def,
      PaperLib.Optimization.empiricalOrderQuantile_def, TauCeti.orderStatistic_def]
    change (scores ∘ Tuple.sort scores)
        ⟨min (max (Nat.ceil ((4 : ℝ) * (1 - 1 / 2))) 1 - 1) (4 - 1), _⟩ =
      scores (Tuple.sort scores (1 : Fin 4))
    simp only [hceil, Function.comp_apply]; rfl
  have hs1 : Finset.univ.filter (fun i : Fin 4 ↦ scores i ≤ 1) = {0, 1} := by
    ext i; rw [Finset.mem_filter, hscores]; fin_cases i <;> simp
  have hs0 : Finset.univ.filter (fun i : Fin 4 ↦ scores i < 1) = ∅ := by
    ext i; rw [Finset.mem_filter, hscores]; fin_cases i <;> simp
  have hle1 : calibratedEllipsoidRadius hN ξ (1 / 2) ≤ 1 := by
    rw [hrad_eq, TauCeti.orderStatistic_le_iff, hs1]; norm_num
  have hge1 : 1 ≤ calibratedEllipsoidRadius hN ξ (1 / 2) := by
    rw [hrad_eq]; by_contra hlt
    have hlt' := (TauCeti.orderStatistic_lt_iff (1 : Fin 4) scores 1).mp (lt_of_not_ge hlt)
    rw [hs0] at hlt'; simp at hlt'
  have hrad_val : calibratedEllipsoidRadius hN ξ (1 / 2) = 1 := le_antisymm hle1 hge1
  have h0 : ξ 0 ∈ ellipsoidSet (sampleMean ξ) 1 := by
    rw [mem_ellipsoidSet_iff]; change scores 0 ≤ 1; rw [hscores]; norm_num
  have h1 : ξ 1 ∈ ellipsoidSet (sampleMean ξ) 1 := by
    rw [mem_ellipsoidSet_iff]; change scores 1 ≤ 1; rw [hscores]; norm_num
  have h2 : ξ 2 ∉ ellipsoidSet (sampleMean ξ) 1 := by
    rw [mem_ellipsoidSet_iff]; change ¬(scores 2 ≤ 1); rw [hscores]; norm_num
  have h3 : ξ 3 ∉ ellipsoidSet (sampleMean ξ) 1 := by
    rw [mem_ellipsoidSet_iff]; change ¬(scores 3 ≤ 1); rw [hscores]; norm_num
  refine ⟨4, hN, ξ, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ξ]
  · rw [hrad_val]; exact zero_lt_one
  · rw [hrad_val, Measure.real,
      TauCeti.Probability.empiricalFiniteMeasure_apply (measurableSet_ellipsoidSet _ 1),
      Fintype.card_fin, Fin.sum_univ_four, Set.indicator_of_mem h0, Set.indicator_of_mem h1,
      Set.indicator_of_notMem h2, Set.indicator_of_notMem h3]
    simp; norm_num

/-- Ellipsoidal SOC robust counterpart certificate for `ChanceAllocationFeasible`. -/
theorem chanceAllocationFeasible_of_ellipsoid {P : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure P] {prm : D2DNetworkParams} {gBar : EuclideanSpace ℝ (Fin 2)}
    {Λ pc pd : ℝ} (hσ : 0 < prm.σ2) (hΛ : 0 ≤ Λ)
    (hP : 1 - prm.ε ≤ P.real (ellipsoidSet gBar Λ))
    (hc : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd)
    (hpc0 : 0 ≤ pc) (hpcMax : pc ≤ prm.pcMax) (hpd0 : 0 ≤ pd) (hpdMax : pd ≤ prm.pdMax)
    (hg_nonneg : ∀ g ∈ ellipsoidSet gBar Λ, 0 ≤ g 1)
    (hrob : EllipsoidRobustConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd)
      (Real.sqrt Λ) prm.γdMin) :
    ChanceAllocationFeasible P prm pc pd :=
  chanceAllocationFeasible_of_hpr hσ hP hc hpc0 hpcMax hpd0 hpdMax hg_nonneg
    ((forall_mem_ellipsoidSet_iff_robustConstraint hΛ).mpr hrob)

end EllipsoidalModel

/-! ### 3. Box Uncertainty Set (Section III-C, Equations (23)--(28)) -/

section BoxModel

/-- Box deviation score `t_b(g) = max |g 0 - gBar 0| |g 1 - gBar 1|` (Equation (24)). -/
noncomputable def boxScore (gBar g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max |g 0 - gBar 0| |g 1 - gBar 1|

/-- Definitional equality for `boxScore`. -/
theorem boxScore_def : boxScore = fun gBar g ↦ max |g 0 - gBar 0| |g 1 - gBar 1| := by rfl

@[simp, grind =] theorem boxScore_apply (gBar g : EuclideanSpace ℝ (Fin 2)) :
    boxScore gBar g = max |g 0 - gBar 0| |g 1 - gBar 1| := by rfl

theorem boxScore_nonneg (gBar g : EuclideanSpace ℝ (Fin 2)) : 0 ≤ boxScore gBar g :=
  le_max_of_le_left (abs_nonneg _)

@[grind =] theorem boxScore_self (gBar : EuclideanSpace ℝ (Fin 2)) :
    boxScore gBar gBar = 0 := by simp

theorem continuous_boxScore (gBar : EuclideanSpace ℝ (Fin 2)) : Continuous (boxScore gBar) := by
  have hfn : boxScore gBar = fun g ↦ max |g 0 - gBar 0| |g 1 - gBar 1| := by
    ext g; exact boxScore_apply gBar g
  rw [hfn]
  exact (((PiLp.continuous_apply 2 _ 0).sub continuous_const).abs).max
    (((PiLp.continuous_apply 2 _ 1).sub continuous_const).abs)

theorem measurable_boxScore (gBar : EuclideanSpace ℝ (Fin 2)) : Measurable (boxScore gBar) :=
  (continuous_boxScore gBar).measurable

/-- Box uncertainty set `{g | max |g 0 - gBar 0| |g 1 - gBar 1| ≤ Ψ}` (Equation (23)). -/
def boxSet (gBar : EuclideanSpace ℝ (Fin 2)) (Ψ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {g | boxScore gBar g ≤ Ψ}

/-- Definitional equality for `boxSet`. -/
theorem boxSet_def (gBar : EuclideanSpace ℝ (Fin 2)) (Ψ : ℝ) :
    boxSet gBar Ψ = {g | boxScore gBar g ≤ Ψ} := by rfl

@[simp, grind =] theorem mem_boxSet_iff {gBar g : EuclideanSpace ℝ (Fin 2)} {Ψ : ℝ} :
    g ∈ boxSet gBar Ψ ↔ boxScore gBar g ≤ Ψ := Iff.rfl

theorem mem_boxSet_iff_abs_le {gBar g : EuclideanSpace ℝ (Fin 2)} {Ψ : ℝ} :
    g ∈ boxSet gBar Ψ ↔ |g 0 - gBar 0| ≤ Ψ ∧ |g 1 - gBar 1| ≤ Ψ := by
  rw [mem_boxSet_iff, boxScore_apply, max_le_iff]

theorem measurableSet_boxSet (gBar : EuclideanSpace ℝ (Fin 2)) (Ψ : ℝ) :
    MeasurableSet (boxSet gBar Ψ) := measurableSet_le (measurable_boxScore gBar) measurable_const

theorem nonempty_boxSet_iff (gBar : EuclideanSpace ℝ (Fin 2)) (Ψ : ℝ) :
    (boxSet gBar Ψ).Nonempty ↔ 0 ≤ Ψ :=
  ⟨fun ⟨g, hg⟩ ↦ (boxScore_nonneg gBar g).trans hg, fun hΨ ↦ ⟨gBar, by simp [hΨ]⟩⟩

theorem convex_boxSet (gBar : EuclideanSpace ℝ (Fin 2)) (Ψ : ℝ) : Convex ℝ (boxSet gBar Ψ) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rw [mem_boxSet_iff_abs_le] at hg₁ hg₂ ⊢
  refine ⟨?_, ?_⟩
  · calc
      |(a • g₁ + b • g₂) 0 - gBar 0| ≤ a * |g₁ 0 - gBar 0| + b * |g₂ 0 - gBar 0| :=
        abs_convex_comb_sub_le gBar g₁ g₂ ha hb hab 0
      _ ≤ a * Ψ + b * Ψ :=
        add_le_add (mul_le_mul_of_nonneg_left hg₁.1 ha) (mul_le_mul_of_nonneg_left hg₂.1 hb)
      _ = Ψ := by rw [← add_mul, hab, one_mul]
  · calc
      |(a • g₁ + b • g₂) 1 - gBar 1| ≤ a * |g₁ 1 - gBar 1| + b * |g₂ 1 - gBar 1| :=
        abs_convex_comb_sub_le gBar g₁ g₂ ha hb hab 1
      _ ≤ a * Ψ + b * Ψ :=
        add_le_add (mul_le_mul_of_nonneg_left hg₁.2 ha) (mul_le_mul_of_nonneg_left hg₂.2 hb)
      _ = Ψ := by rw [← add_mul, hab, one_mul]

/-- Quantile-calibrated box radius `Ψ` around `sampleMean ξ` (line 320). -/
noncomputable def calibratedBoxRadius {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : ℝ :=
  empiricalQuantileRadius hN (boxScore (sampleMean ξ)) ξ ε

/-- Definitional unfolding of `calibratedBoxRadius`. -/
theorem calibratedBoxRadius_def {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    calibratedBoxRadius hN ξ ε = empiricalQuantileRadius hN (boxScore (sampleMean ξ)) ξ ε := by
  rfl

theorem calibratedBoxRadius_nonneg {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : 0 ≤ calibratedBoxRadius hN ξ ε := by
  rw [calibratedBoxRadius_def]
  exact empiricalQuantileRadius_nonneg hN (boxScore_nonneg _) ξ ε

theorem empiricalFiniteMeasure_real_boxSet_ge {N : ℕ} (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 ≤ ε) :
    1 - ε ≤
      (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (EuclideanSpace ℝ (Fin 2))).real
        (boxSet (sampleMean ξ) (calibratedBoxRadius hN ξ ε)) := by
  rw [boxSet_def, calibratedBoxRadius_def]
  exact empiricalFiniteMeasure_real_empiricalQuantile_ge hN (measurable_boxScore _) ξ hε

/-- Weight matrix `M_b ∈ ℝ^{4 × 2}` representing the `ℓ_∞` box constraints (line 326). -/
def boxMatrix : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; -1, 0; 0, 1; 0, -1]

/-- Definitional equality for `boxMatrix`. -/
theorem boxMatrix_def : boxMatrix = !![1, 0; -1, 0; 0, 1; 0, -1] := by rfl

@[simp, grind =] theorem boxMatrix_mulVec (v : Fin 2 → ℝ) :
    boxMatrix *ᵥ v = ![v 0, -v 0, v 1, -v 1] := by
  ext i; fin_cases i <;> simp [boxMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem boxMatrix_transpose_mulVec (y : Fin 4 → ℝ) :
    boxMatrixᵀ *ᵥ y = ![y 0 - y 1, y 2 - y 3] := by
  ext j; fin_cases j <;> simp [boxMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem mem_boxSet_iff_matrixPolyhedron (gBar g : EuclideanSpace ℝ (Fin 2)) (Ψ : ℝ) :
    g ∈ boxSet gBar Ψ ↔ g.ofLp - gBar.ofLp ∈ Matrix.matrixPolyhedron boxMatrix (fun _ ↦ Ψ) := by
  rw [mem_boxSet_iff_abs_le, Matrix.mem_matrixPolyhedron_iff, boxMatrix_mulVec, Pi.le_def,
    forall_fin_four_iff]
  change |g 0 - gBar 0| ≤ Ψ ∧ |g 1 - gBar 1| ≤ Ψ ↔
    g 0 - gBar 0 ≤ Ψ ∧ -(g 0 - gBar 0) ≤ Ψ ∧ g 1 - gBar 1 ≤ Ψ ∧ -(g 1 - gBar 1) ≤ Ψ
  rw [abs_le, abs_le]
  exact ⟨fun ⟨⟨_, h0u⟩, ⟨_, h1u⟩⟩ ↦ ⟨h0u, by linarith, h1u, by linarith⟩,
    fun ⟨h0u, h0l, h1u, h1l⟩ ↦ ⟨⟨by linarith, h0u⟩, ⟨by linarith, h1u⟩⟩⟩

theorem mem_boxSet_iff_mulVec_le (gBar g : EuclideanSpace ℝ (Fin 2)) (Ψ : ℝ) :
    g ∈ boxSet gBar Ψ ↔ boxMatrix *ᵥ g.ofLp ≤ (fun _ ↦ Ψ) + boxMatrix *ᵥ gBar.ofLp := by
  rw [mem_boxSet_iff_matrixPolyhedron, Matrix.mem_matrixPolyhedron_iff, Matrix.mulVec_sub]
  exact ⟨fun h i ↦ by have hi := h i; dsimp at hi ⊢; linarith,
    fun h i ↦ by have hi := h i; dsimp at hi ⊢; linarith⟩

/-- Dual objective `-((fun _ ↦ Ψ) + boxMatrix *ᵥ gBar.ofLp) ⬝ᵥ y` (Equation (27)). -/
noncomputable def boxDualObj (gBar : EuclideanSpace ℝ (Fin 2)) (Ψ : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  -((fun _ ↦ Ψ) + boxMatrix *ᵥ gBar.ofLp) ⬝ᵥ y

/-- Definitional equality for `boxDualObj`. -/
theorem boxDualObj_def :
    boxDualObj = fun gBar Ψ y ↦ -((fun _ ↦ Ψ) + boxMatrix *ᵥ gBar.ofLp) ⬝ᵥ y := by rfl

@[simp, grind =] theorem boxDualObj_apply (gBar : EuclideanSpace ℝ (Fin 2)) (Ψ : ℝ)
    (y : Fin 4 → ℝ) :
    boxDualObj gBar Ψ y = -((fun _ ↦ Ψ) + boxMatrix *ᵥ gBar.ofLp) ⬝ᵥ y := by rfl

/-- Exact equality-constrained Lagrange dual feasibility for the box robust counterpart. -/
def BoxExactDualFeasible (p : EuclideanSpace ℝ (Fin 2)) (y : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ -(boxMatrixᵀ *ᵥ y) = p.ofLp

/-- Definitional equality for `BoxExactDualFeasible`. -/
theorem boxExactDualFeasible_def (p : EuclideanSpace ℝ (Fin 2)) (y : Fin 4 → ℝ) :
    BoxExactDualFeasible p y = ((∀ i, 0 ≤ y i) ∧ -(boxMatrixᵀ *ᵥ y) = p.ofLp) := by rfl

@[simp, grind =] theorem boxExactDualFeasible_iff {p : EuclideanSpace ℝ (Fin 2)} {y : Fin 4 → ℝ} :
    BoxExactDualFeasible p y ↔ (∀ i, 0 ≤ y i) ∧ -(boxMatrixᵀ *ᵥ y) = p.ofLp := Iff.rfl

/-- Exact strong LP duality for the box robust counterpart (Equation (26)). -/
theorem forall_mem_boxSet_iff_exists_exactDual {gBar p : EuclideanSpace ℝ (Fin 2)}
    {Ψ γdMin : ℝ} (hΨ : 0 ≤ Ψ) :
    (∀ g ∈ boxSet gBar Ψ, γdMin ≤ ⟪p, g⟫_ℝ) ↔
      ∃ y : Fin 4 → ℝ, BoxExactDualFeasible p y ∧ γdMin ≤ boxDualObj gBar Ψ y := by
  simpa only [boxExactDualFeasible_iff, boxDualObj_apply, and_assoc] using
    forall_mem_polyhedron_iff_exactDual_aux boxMatrix (boxSet gBar Ψ) gBar p Ψ γdMin hΨ
      (fun g ↦ mem_boxSet_iff_matrixPolyhedron gBar g Ψ)

/-- Closed-form support-function evaluation over `boxSet gBar Ψ` for `0 ≤ Ψ`. -/
theorem forall_mem_boxSet_iff_closedForm {gBar p : EuclideanSpace ℝ (Fin 2)}
    {Ψ γdMin : ℝ} (hΨ : 0 ≤ Ψ) :
    (∀ g ∈ boxSet gBar Ψ, γdMin ≤ ⟪p, g⟫_ℝ) ↔ γdMin ≤ ⟪p, gBar⟫_ℝ - Ψ * (|p 0| + |p 1|) := by
  constructor
  · intro h
    let g : EuclideanSpace ℝ (Fin 2) :=
      gBar + !₂[if 0 ≤ p 0 then -Ψ else Ψ, if 0 ≤ p 1 then -Ψ else Ψ]
    have hg : g ∈ boxSet gBar Ψ := by
      rw [mem_boxSet_iff_abs_le]
      simp only [g, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]
      constructor <;> split_ifs <;> simp [abs_of_nonneg hΨ]
    have hpg := h g hg; rw [inner_eq_two] at hpg ⊢
    simp only [g, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hpg
    by_cases hp0 : 0 ≤ p 0 <;> by_cases hp1 : 0 ≤ p 1 <;> simp only [hp0, hp1, ↓reduceIte] at hpg
    · rw [abs_of_nonneg hp0, abs_of_nonneg hp1]; linarith
    · rw [abs_of_nonneg hp0, abs_of_neg (lt_of_not_ge hp1)]; linarith
    · rw [abs_of_neg (lt_of_not_ge hp0), abs_of_nonneg hp1]; linarith
    · rw [abs_of_neg (lt_of_not_ge hp0), abs_of_neg (lt_of_not_ge hp1)]; linarith
  · intro h g hg
    rw [mem_boxSet_iff_abs_le] at hg
    have hdiff : |⟪p, g - gBar⟫_ℝ| ≤ Ψ * (|p 0| + |p 1|) := by
      rw [inner_eq_two]
      calc
        |p 0 * (g - gBar) 0 + p 1 * (g - gBar) 1|
          ≤ |p 0 * (g - gBar) 0| + |p 1 * (g - gBar) 1| := abs_add_le _ _
        _ = |p 0| * |g 0 - gBar 0| + |p 1| * |g 1 - gBar 1| := by
            simp only [abs_mul, PiLp.sub_apply]
        _ ≤ |p 0| * Ψ + |p 1| * Ψ :=
            add_le_add (mul_le_mul_of_nonneg_left hg.1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hg.2 (abs_nonneg _))
        _ = Ψ * (|p 0| + |p 1|) := by ring
    have hlow := (abs_le.mp hdiff).1
    have hlin : ⟪p, g⟫_ℝ = ⟪p, gBar⟫_ℝ + ⟪p, g - gBar⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    linarith

/-- Literal box dual constraint from Equations (27)--(28). -/
def BoxRobustDualConstraint (gBar p : EuclideanSpace ℝ (Fin 2)) (Ψ γdMin : ℝ)
    (y : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ -(boxMatrixᵀ *ᵥ y) ≤ p.ofLp ∧ γdMin ≤ boxDualObj gBar Ψ y

/-- Definitional equality for `BoxRobustDualConstraint`. -/
theorem boxRobustDualConstraint_def (gBar p : EuclideanSpace ℝ (Fin 2)) (Ψ γdMin : ℝ)
    (y : Fin 4 → ℝ) :
    BoxRobustDualConstraint gBar p Ψ γdMin y =
      ((∀ i, 0 ≤ y i) ∧ -(boxMatrixᵀ *ᵥ y) ≤ p.ofLp ∧ γdMin ≤ boxDualObj gBar Ψ y) := by rfl

@[simp, grind =] theorem boxRobustDualConstraint_iff {gBar p : EuclideanSpace ℝ (Fin 2)}
    {Ψ γdMin : ℝ} {y : Fin 4 → ℝ} :
    BoxRobustDualConstraint gBar p Ψ γdMin y ↔
      (∀ i, 0 ≤ y i) ∧ -(boxMatrixᵀ *ᵥ y) ≤ p.ofLp ∧ γdMin ≤ boxDualObj gBar Ψ y := Iff.rfl

theorem BoxRobustDualConstraint.smul {gBar p : EuclideanSpace ℝ (Fin 2)} {Ψ γdMin α : ℝ}
    {y : Fin 4 → ℝ} (h : BoxRobustDualConstraint gBar p Ψ γdMin y)
    (hα : 1 ≤ α) (hγ : 0 ≤ γdMin) :
    BoxRobustDualConstraint gBar (α • p) Ψ γdMin (α • y) :=
  robustDual_smul_aux boxMatrix h.1 h.2.1 h.2.2 hα hγ

theorem exists_boxRobustDualConstraint_iff_forall_nonneg
    {gBar p : EuclideanSpace ℝ (Fin 2)} {Ψ γdMin : ℝ} (hΨ : 0 ≤ Ψ)
    (hg0 : 0 ≤ gBar 0) (hg1 : 0 ≤ gBar 1) :
    (∃ y : Fin 4 → ℝ, BoxRobustDualConstraint gBar p Ψ γdMin y) ↔
      ∀ g ∈ boxSet gBar Ψ, 0 ≤ g 0 → 0 ≤ g 1 → γdMin ≤ ⟪p, g⟫_ℝ := by
  simpa only [boxRobustDualConstraint_iff, boxDualObj_apply, and_assoc] using
    exists_robustDual_iff_forall_nonneg_aux boxMatrix (boxSet gBar Ψ) gBar p Ψ γdMin
      hΨ hg0 hg1 (fun g ↦ mem_boxSet_iff_matrixPolyhedron gBar g Ψ)

/-- Under physical D2D assumptions (`0 ≤ Ψ`, `0 ≤ gBar`, `0 < γdMin`, `p 1 ≤ 0`), feasibility of
Equations (27)--(28) implies `Ψ < gBar 0`. -/
theorem box_radius_lt_of_exists_robustDualConstraint
    {gBar p : EuclideanSpace ℝ (Fin 2)} {Ψ γdMin : ℝ} (hΨ : 0 ≤ Ψ)
    (hg0 : 0 ≤ gBar 0) (hg1 : 0 ≤ gBar 1) (hγ : 0 < γdMin) (hp1 : p 1 ≤ 0)
    (hy : ∃ y : Fin 4 → ℝ, BoxRobustDualConstraint gBar p Ψ γdMin y) : Ψ < gBar 0 := by
  have hall := (exists_boxRobustDualConstraint_iff_forall_nonneg hΨ hg0 hg1).mp hy
  by_contra hle
  let g : EuclideanSpace ℝ (Fin 2) := !₂[0, gBar 1]
  have hg_mem : g ∈ boxSet gBar Ψ := by
    rw [mem_boxSet_iff_abs_le]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, abs_neg,
      abs_of_nonneg hg0, sub_self, abs_zero]
    exact ⟨not_lt.mp hle, hΨ⟩
  have hpg := hall g hg_mem (by simp [g]) (by simpa [g] using hg1)
  rw [inner_eq_two] at hpg
  simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add] at hpg
  linarith [mul_nonpos_of_nonpos_of_nonneg hp1 hg1]

/-- Under physical D2D assumptions (`0 ≤ Ψ`, `0 ≤ gBar`, `0 < γdMin`, `p 1 ≤ 0`), Equations
(27)--(28) are equivalent to exact robust feasibility on all of `boxSet gBar Ψ`. -/
theorem exists_boxRobustDualConstraint_iff_exact_of_sign
    {gBar p : EuclideanSpace ℝ (Fin 2)} {Ψ γdMin : ℝ} (hΨ : 0 ≤ Ψ)
    (hg0 : 0 ≤ gBar 0) (hg1 : 0 ≤ gBar 1) (hγ : 0 < γdMin) (hp1 : p 1 ≤ 0) :
    (∃ y : Fin 4 → ℝ, BoxRobustDualConstraint gBar p Ψ γdMin y) ↔
      ∀ g ∈ boxSet gBar Ψ, γdMin ≤ ⟪p, g⟫_ℝ := by
  constructor
  · intro hy g hg
    have hlt := box_radius_lt_of_exists_robustDualConstraint hΨ hg0 hg1 hγ hp1 hy
    have hall := (exists_boxRobustDualConstraint_iff_forall_nonneg hΨ hg0 hg1).mp hy
    have hg0_pos : 0 < g 0 := by
      rw [mem_boxSet_iff_abs_le] at hg; linarith [(abs_le.mp hg.1).1]
    by_cases hg1_nonneg : 0 ≤ g 1
    · exact hall g hg hg0_pos.le hg1_nonneg
    · have hg1_neg : g 1 < 0 := lt_of_not_ge hg1_nonneg
      let g' : EuclideanSpace ℝ (Fin 2) := !₂[g 0, 0]
      have hg'_mem : g' ∈ boxSet gBar Ψ := by
        rw [mem_boxSet_iff_abs_le] at hg ⊢
        have habs1 : |0 - gBar 1| ≤ |g 1 - gBar 1| := by
          rw [zero_sub, abs_neg, abs_of_nonneg hg1, abs_of_neg (by linarith)]; linarith
        exact ⟨hg.1, habs1.trans hg.2⟩
      have hpg' := hall g' hg'_mem (by simpa [g'] using hg0_pos.le) (by simp [g'])
      rw [inner_eq_two] at hpg' ⊢
      simp only [g', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero] at hpg'
      linarith [mul_nonneg_of_nonpos_of_nonpos hp1 hg1_neg.le]
  · intro h
    exact (exists_boxRobustDualConstraint_iff_forall_nonneg hΨ hg0 hg1).mpr
      fun g hg _ _ ↦ h g hg

/-- Counterexample showing that without physical nonnegativity/sign assumptions, Equations
(27)--(28) can be feasible while the unconstrained primal robust inequality fails on `boxSet`. -/
theorem exists_boxRobustDualConstraint_unconstrained_counterexample :
    ∃ (gBar p : EuclideanSpace ℝ (Fin 2)) (Ψ γdMin : ℝ),
      0 ≤ Ψ ∧ 0 < γdMin ∧ (∃ y : Fin 4 → ℝ, BoxRobustDualConstraint gBar p Ψ γdMin y) ∧
      ∃ g ∈ boxSet gBar Ψ, ⟪p, g⟫_ℝ < γdMin := by
  let gBar : EuclideanSpace ℝ (Fin 2) := !₂[-10, 0]
  let p : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let y : Fin 4 → ℝ := ![1, 0, 0, 0]
  refine ⟨gBar, p, 1, 1, zero_le_one, zero_lt_one, ⟨y, ?_⟩, gBar, by simp, ?_⟩
  · refine ⟨fun i ↦ by fin_cases i <;> simp [y], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [y, p]
    · simp only [boxDualObj_apply, boxMatrix_mulVec, gBar, y, dotProduct, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · rw [inner_eq_two]; norm_num [p, gBar]

/-- Box robust counterpart certificate for `ChanceAllocationFeasible`. -/
theorem chanceAllocationFeasible_of_box {P : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsFiniteMeasure P] {prm : D2DNetworkParams} {gBar : EuclideanSpace ℝ (Fin 2)}
    {Ψ pc pd : ℝ} {y : Fin 4 → ℝ}
    (hσ : 0 < prm.σ2) (hγd : 0 < prm.γdMin) (hΨ : 0 ≤ Ψ) (hg0 : 0 ≤ gBar 0) (hg1 : 0 ≤ gBar 1)
    (hP : 1 - prm.ε ≤ P.real (boxSet gBar Ψ))
    (hc : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd)
    (hpc0 : 0 ≤ pc) (hpcMax : pc ≤ prm.pcMax) (hpd0 : 0 ≤ pd) (hpdMax : pd ≤ prm.pdMax)
    (hg_nonneg : ∀ g ∈ boxSet gBar Ψ, 0 ≤ g 1)
    (hy : BoxRobustDualConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd) Ψ prm.γdMin y) :
    ChanceAllocationFeasible P prm pc pd := by
  have hp1 : powerVec prm.σ2 prm.γdMin pc pd 1 ≤ 0 := by
    rw [powerVec_one]; exact neg_nonpos.mpr (div_nonneg (mul_nonneg hpc0 hγd.le) hσ.le)
  exact chanceAllocationFeasible_of_hpr hσ hP hc hpc0 hpcMax hpd0 hpdMax hg_nonneg
    ((exists_boxRobustDualConstraint_iff_exact_of_sign hΨ hg0 hg1 hγd hp1).mp ⟨y, hy⟩)

end BoxModel

/-! ### 4. Geometric Hierarchy and Non-Vacuity Witness -/

section HierarchyAndWitness

theorem ellipsoidScore_le_polytopeScore_sq (gBar g : EuclideanSpace ℝ (Fin 2)) :
    ellipsoidScore gBar g ≤ (polytopeScore gBar g) ^ 2 := by
  rw [ellipsoidScore_eq_sq_add_sq, polytopeScore_apply]
  have h0 : 0 ≤ |g 0 - gBar 0| := abs_nonneg _
  have h1 : 0 ≤ |g 1 - gBar 1| := abs_nonneg _
  have hsq0 : (g 0 - gBar 0) ^ 2 = |g 0 - gBar 0| ^ 2 := (sq_abs _).symm
  have hsq1 : (g 1 - gBar 1) ^ 2 = |g 1 - gBar 1| ^ 2 := (sq_abs _).symm
  nlinarith

theorem boxScore_sq_le_ellipsoidScore (gBar g : EuclideanSpace ℝ (Fin 2)) :
    (boxScore gBar g) ^ 2 ≤ ellipsoidScore gBar g := by
  rw [boxScore_apply, ellipsoidScore_eq_sq_add_sq]
  have hsq0 : |g 0 - gBar 0| ^ 2 = (g 0 - gBar 0) ^ 2 := sq_abs _
  have hsq1 : |g 1 - gBar 1| ^ 2 = (g 1 - gBar 1) ^ 2 := sq_abs _
  rcases le_total |g 0 - gBar 0| |g 1 - gBar 1| with h | h
  · rw [max_eq_right h, hsq1]; linarith [sq_nonneg (g 0 - gBar 0)]
  · rw [max_eq_left h, hsq0]; linarith [sq_nonneg (g 1 - gBar 1)]

theorem boxScore_le_polytopeScore (gBar g : EuclideanSpace ℝ (Fin 2)) :
    boxScore gBar g ≤ polytopeScore gBar g := by
  rw [boxScore_apply, polytopeScore_apply, max_le_iff]
  exact ⟨le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left (abs_nonneg _)⟩

/-- `ℓ₁ ⊆ ℓ₂` inclusion: `polytopeSet gBar r ⊆ ellipsoidSet gBar (r ^ 2)` for all `r`
(in particular `0 ≤ r`). -/
theorem polytopeSet_subset_ellipsoidSet_sq (gBar : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    polytopeSet gBar r ⊆ ellipsoidSet gBar (r ^ 2) := fun g hg ↦
  (ellipsoidScore_le_polytopeScore_sq gBar g).trans
    (pow_le_pow_left₀ (polytopeScore_nonneg gBar g) hg 2)

/-- `ℓ₂ ⊆ ℓ_∞` inclusion: `ellipsoidSet gBar (r ^ 2) ⊆ boxSet gBar r` for `0 ≤ r`. -/
theorem ellipsoidSet_sq_subset_boxSet (gBar : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    ellipsoidSet gBar (r ^ 2) ⊆ boxSet gBar r := fun g hg ↦
  (sq_le_sq₀ (boxScore_nonneg gBar g) hr).mp ((boxScore_sq_le_ellipsoidScore gBar g).trans hg)

/-- `ℓ₁ ⊆ ℓ_∞` inclusion: `polytopeSet gBar r ⊆ boxSet gBar r` for all `r`. -/
theorem polytopeSet_subset_boxSet (gBar : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    polytopeSet gBar r ⊆ boxSet gBar r :=
  fun g hg ↦ (boxScore_le_polytopeScore gBar g).trans hg

/-- Concrete non-vacuity witness inhabiting `PolytopeRobustDualConstraint`,
`EllipsoidRobustConstraint`, `ProperCone.secondOrderCone` membership, `BoxRobustDualConstraint`,
the inclusion chain `polytopeSet ⊆ ellipsoidSet ⊆ boxSet`, and `ChanceAllocationFeasible` with
nontrivial outage. -/
theorem exists_nondegenerate_symmetric_robust_witness :
    ∃ (prm : D2DNetworkParams) (P : Measure (EuclideanSpace ℝ (Fin 2)))
      (gBar : EuclideanSpace ℝ (Fin 2)) (Γ Λ Ψ pc pd : ℝ) (x y : Fin 4 → ℝ),
      IsProbabilityMeasure P ∧ IsValidParams prm ∧
        0 < pc ∧ 0 < pd ∧ 0 < prm.gdB ∧ 0 < Γ ∧ 0 < Λ ∧ 0 < Ψ ∧
        (polytopeSet gBar Γ).Nonempty ∧
        polytopeSet gBar Γ ⊆ ellipsoidSet gBar Λ ∧ ellipsoidSet gBar Λ ⊆ boxSet gBar Ψ ∧
        1 - prm.ε ≤ P.real (polytopeSet gBar Γ) ∧
        1 - prm.ε ≤ P.real (ellipsoidSet gBar Λ) ∧
        1 - prm.ε ≤ P.real (boxSet gBar Ψ) ∧
        PolytopeRobustDualConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd) Γ prm.γdMin x ∧
        EllipsoidRobustConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd)
          (Real.sqrt Λ) prm.γdMin ∧
        WithLp.toLp 2
          (⟪powerVec prm.σ2 prm.γdMin pc pd, gBar⟫_ℝ - prm.γdMin,
            Real.sqrt Λ • powerVec prm.σ2 prm.γdMin pc pd) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ∧
        BoxRobustDualConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd) Ψ prm.γdMin y ∧
        ChanceAllocationFeasible P prm pc pd ∧
        P.real {g | prm.γdMin ≤ d2dSinr prm.σ2 pc pd g} < 1 := by
  let prm : D2DNetworkParams := ⟨1, 1, 2, 1 / 2, 1, 1, 4, 4, 1 / 4⟩
  let ξ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![!₂[4, 1], !₂[17 / 4, 1], !₂[4, 5 / 4], !₂[1 / 4, 2]]
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (EuclideanSpace ℝ (Fin 2)))
  let gBar : EuclideanSpace ℝ (Fin 2) := !₂[4, 1]
  let Γ : ℝ := 1 / 2; let Λ : ℝ := 1 / 4; let Ψ : ℝ := 1 / 2
  let pc : ℝ := 2; let pd : ℝ := 2
  let x : Fin 4 → ℝ := ![0, 0, 2, 0]; let y : Fin 4 → ℝ := ![0, 2, 2, 0]
  have hprm : IsValidParams prm := by simp [prm]; norm_num
  have hsub1 : polytopeSet gBar Γ ⊆ ellipsoidSet gBar Λ := by
    rw [show Λ = Γ ^ 2 by norm_num [Γ, Λ]]; exact polytopeSet_subset_ellipsoidSet_sq gBar Γ
  have hsub2 : ellipsoidSet gBar Λ ⊆ boxSet gBar Ψ := by
    rw [show Λ = Ψ ^ 2 by norm_num [Ψ, Λ]]
    exact ellipsoidSet_sq_subset_boxSet gBar (by norm_num [Ψ])
  have h0_mem : ξ 0 ∈ polytopeSet gBar Γ := by
    rw [mem_polytopeSet_iff, polytopeScore_apply]; simp [ξ, gBar, Γ]
  have h1_mem : ξ 1 ∈ polytopeSet gBar Γ := by
    rw [mem_polytopeSet_iff, polytopeScore_apply]
    simp only [ξ, gBar, Γ, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  have h2_mem : ξ 2 ∈ polytopeSet gBar Γ := by
    rw [mem_polytopeSet_iff, polytopeScore_apply]
    simp only [ξ, gBar, Γ, Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  have h3_nbox : ξ 3 ∉ boxSet gBar Ψ := by
    rw [mem_boxSet_iff_abs_le]; intro h; have h0 := h.1
    simp only [ξ, gBar, Ψ, Matrix.cons_val_zero] at h0; norm_num at h0
  have hP_poly : P.real (polytopeSet gBar Γ) = 3 / 4 := by
    rw [Measure.real, TauCeti.Probability.empiricalFiniteMeasure_apply
        (measurableSet_polytopeSet gBar Γ), Fintype.card_fin, Fin.sum_univ_four,
      Set.indicator_of_mem h0_mem, Set.indicator_of_mem h1_mem, Set.indicator_of_mem h2_mem,
      Set.indicator_of_notMem (fun h ↦ h3_nbox (hsub2 (hsub1 h)))]
    simp; norm_num
  have hP_poly_ge : 1 - prm.ε ≤ P.real (polytopeSet gBar Γ) := by rw [hP_poly]; norm_num [prm]
  have hp_eq : powerVec prm.σ2 prm.γdMin pc pd = !₂[2, -2] := by
    ext i; fin_cases i <;> simp [powerVec_zero, powerVec_one, prm, pc, pd]
  have hx_ok : PolytopeRobustDualConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd) Γ
      prm.γdMin x := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [x], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [x, hp_eq]
    · rw [polytopeDualObj_apply, neg_dotProduct, dotProduct, Fin.sum_univ_four]
      simp only [Pi.add_apply, polytopeMatrix_mulVec, gBar, Γ, x, prm, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      norm_num
  have hy_ok : BoxRobustDualConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd) Ψ
      prm.γdMin y := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [y], fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [y, hp_eq]
    · rw [boxDualObj_apply, neg_dotProduct, dotProduct, Fin.sum_univ_four]
      simp only [Pi.add_apply, boxMatrix_mulVec, gBar, Ψ, y, prm, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      norm_num
  have hbox_g1 : ∀ g ∈ boxSet gBar Ψ, 0 ≤ g 1 := fun g hg ↦ by
    have h1 := (abs_le.mp ((mem_boxSet_iff_abs_le.mp hg).2)).1
    have hgBar1 : gBar 1 = 1 := by simp [gBar]
    rw [hgBar1] at h1; dsimp [Ψ] at h1; linarith
  have hpoly_g1 : ∀ g ∈ polytopeSet gBar Γ, 0 ≤ g 1 := fun g hg ↦ hbox_g1 g (hsub2 (hsub1 hg))
  have hc : prm.γcMin ≤ cellularSinr prm.σ2 prm.gc prm.gdB pc pd := by
    rw [cellularSinr_def]; dsimp [prm, pc, pd]; norm_num
  have hfeas : ChanceAllocationFeasible P prm pc pd :=
    chanceAllocationFeasible_of_polytope hprm.σ2_pos hprm.γdMin_pos (by norm_num [Γ])
      (by simp [gBar]) (by simp [gBar]) hP_poly_ge hc (by norm_num [pc])
      (by norm_num [pc, prm]) (by norm_num [pd]) (by norm_num [pd, prm]) hpoly_g1 hx_ok
  have hell_ok : EllipsoidRobustConstraint gBar (powerVec prm.σ2 prm.γdMin pc pd)
      (Real.sqrt Λ) prm.γdMin := by
    have hsqrt : Real.sqrt Λ = 1 / 2 := by
      rw [show Λ = (1 / 2 : ℝ) ^ 2 by norm_num [Λ], Real.sqrt_sq (by norm_num)]
    rw [ellipsoidRobustConstraint_iff, hsqrt, hp_eq, inner_eq_two]
    have hnorm : ‖(!₂[2, -2] : EuclideanSpace ℝ (Fin 2))‖ ≤ 3 :=
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
        (by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num)
    simp only [gBar, prm, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hsoc_ok :=
    (ellipsoidRobustConstraint_iff_mem_secondOrderCone (Real.sqrt_nonneg Λ)).mp hell_ok
  have hsinr_meas : MeasurableSet {g | prm.γdMin ≤ d2dSinr prm.σ2 pc pd g} :=
    measurableSet_le measurable_const (measurable_d2dSinr prm.σ2 pc pd)
  have h3_not_sinr : ξ 3 ∉ {g | prm.γdMin ≤ d2dSinr prm.σ2 pc pd g} := by
    simp only [Set.mem_ofPred_eq, d2dSinr_def, prm, pc, pd, ξ]; norm_num
  have hsinr_lt_one : P.real {g | prm.γdMin ≤ d2dSinr prm.σ2 pc pd g} < 1 := by
    have hpoly_lin : ∀ g ∈ polytopeSet gBar Γ,
        prm.γdMin ≤ ⟪powerVec prm.σ2 prm.γdMin pc pd, g⟫_ℝ :=
      (exists_polytopeRobustDualConstraint_iff_exact_of_sign (by norm_num [Γ])
        (by simp [gBar]) (by simp [gBar]) hprm.γdMin_pos
        (by rw [hp_eq]; norm_num)).mp ⟨x, hx_ok⟩
    have hsub_sinr := hpr_subset_d2dSinr_of_pos_denom hprm.σ2_pos
      (fun g hg ↦ add_pos_of_pos_of_nonneg hprm.σ2_pos
        (mul_nonneg (by norm_num [pc]) (hpoly_g1 g hg)))
      hpoly_lin
    rw [Measure.real, TauCeti.Probability.empiricalFiniteMeasure_apply hsinr_meas,
      Fintype.card_fin, Fin.sum_univ_four, Set.indicator_of_mem (hsub_sinr h0_mem),
      Set.indicator_of_mem (hsub_sinr h1_mem), Set.indicator_of_mem (hsub_sinr h2_mem),
      Set.indicator_of_notMem h3_not_sinr]
    simp; norm_num
  exact ⟨prm, P, gBar, Γ, Λ, Ψ, pc, pd, x, y, inferInstance, hprm, by norm_num [pc],
    by norm_num [pd], by norm_num [prm], by norm_num [Γ], by norm_num [Λ], by norm_num [Ψ],
    ⟨ξ 0, h0_mem⟩, hsub1, hsub2, hP_poly_ge, hP_poly_ge.trans (measureReal_mono hsub1),
    (hP_poly_ge.trans (measureReal_mono hsub1)).trans (measureReal_mono hsub2),
    hx_ok, hell_ok, hsoc_ok, hy_ok, hfeas, hsinr_lt_one⟩

end HierarchyAndWitness

end Papers.arxiv_2105_08324

end
