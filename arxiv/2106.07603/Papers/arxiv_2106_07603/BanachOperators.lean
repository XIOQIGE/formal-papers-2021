module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente F. Candela, "On the Adimensional
   Scale Invariant Steffensen (ASIS) Method", arXiv:2106.07603 (arXiv:2106.07603v1),
   https://arxiv.org/abs/2106.07603. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Papers.arxiv_2106_07603.MajorantSequences
public import Papers.arxiv_2106_07603.ScaleInvariance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Banach-Space Operator Inversion, Semilocal Newton Convergence, and Divided Differences

Formalization under standard Lean axioms of continuous linear operator inversion, the Banach
perturbation lemma, Newton's method in general real Banach spaces, semilocal Kantorovich-type
convergence theorems and root-uniqueness radii, adimensional convergence orders for Newton's
method, and Banach-space divided differences (including the integral divided difference) from
Sections 3, 4, and 5.2 of Vicente F. Candela, *On the Adimensional Scale Invariant Steffensen
(ASIS) Method* (`arXiv:2106.07603`).

## Main declarations

- Operator inversion & Banach perturbation: `IsInvertibleCLM`, `clmInv`, `clmInv_coe_equiv`,
  `clmInv_eq_of_comp_eq_id`, `comp_clmInv`, `clmInv_comp`, `isInvertibleCLM_of_norm_sub_lt`,
  `norm_clmInv_le_of_norm_sub_lt`.
- Mean-value Lipschitz & quadratic Taylor bounds: `norm_fderiv_sub_le_of_convex`,
  `norm_fderiv_sub_le_of_norm_fderiv_le`, `norm_sub_fderiv_le_of_convex`,
  `norm_sub_fderiv_le_of_norm_fderiv_le`.
- Banach Newton method & semilocal convergence: `banachNewtonStep`, `banachNewtonIter`,
  `banachNewtonStep_equiv`, `banachNewtonIter_equiv`, `banachNewtonStep_eq_scalarNewtonStep`,
  `newton_kantorovich_bounds`, `newton_kantorovich_global`, `newton_kantorovich_unique_ball`,
  `newton_kantorovich_existsUnique_ball_of_lt_half`,
  `newton_kantorovich_unique_closedBall_of_eq_half`, `hasAQOrderAtLeast_banachNewtonIter_two`,
  `hasAROrderAtLeast_banachNewtonIter_two`, `hasAQOrderAtLeast_banachNewtonIter_one_of_eq_half`,
  `hasAROrderAtLeast_banachNewtonIter_one_of_eq_half`, `newton_kantorovich_local`.
- Banach divided differences: `IsDividedDiff`, `integralDividedDiff`, `integralDividedDiff_self`,
  `integralDividedDiff_symm`, `integralDividedDiff_apply`, `isDividedDiff_integralDividedDiff`,
  `norm_integralDividedDiff_sub_le`, `norm_integralDividedDiff_sub_fderiv_le`,
  `norm_integralDividedDiff_sub_fderiv_le_mul`,
  `integralDividedDiff_apply_one_eq_scalarDividedDiff`.

## Source correspondence

- `dimitstefarx.tex`: `\label{newton}` (§3, lines 306--315);
  `\label{q}` and adimensional order corollaries (§4, lines 385--435); Definition 5 and integral
  divided difference (§5.2, lines 619--630).

## Formalization Notes

1. §3 (`\label{newton}`, lines 306--315): without requiring the neighborhood $U$ to contain the
   closed ball $\overline{\mathcal{B}}(x_0, s^* \eta)$, the first Newton step can exit $U$ and
   enter a periodic cycle (`exists_local_kantorovich_unbounded_domain_counterexample`; repaired in
   `newton_kantorovich_local`).
2. §4 (`\label{q}`, lines 406--409): at $0 < a < 1/2$, the closed ball
   $\overline{\mathcal{B}}(x_0, s^{**} \eta)$ contains two distinct roots of `adimQuad a`, while
   at $a = 1/2$, the open ball $\mathcal{B}(x_0, s^{**} \eta)$ contains zero roots because the
   double root lies on its boundary (`adimQuad_two_roots_in_closedBall_of_lt_half`,
   `adimQuad_half_no_root_in_open_ball`; sharp uniqueness in `newton_kantorovich_unique_ball`,
   `newton_kantorovich_existsUnique_ball_of_lt_half`, and
   `newton_kantorovich_unique_closedBall_of_eq_half`).
3. §5.2 (lines 619--625): in dimension $\ge 2$, the algebraic interpolation condition
   $H(x - y) = F(x) - F(y)$ alone does not constrain $H$ on the complement of $\mathbb{R}(x - y)$
   (`exists_isDividedDiff_norm_sub_gt_and_not_invertible`), whereas `integralDividedDiff`
   satisfies the sharp $(K_2 / 2)$-bound (`norm_integralDividedDiff_sub_fderiv_le`).
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology BigOperators

namespace Papers.arxiv_2106_07603

/-! ### 1. Continuous Linear Operator Inversion and Banach Perturbation Lemma -/

section OperatorInversion

variable {E V W : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Continuous linear invertibility of `A : E →L[ℝ] V` via a `ContinuousLinearEquiv`. -/
def IsInvertibleCLM (A : E →L[ℝ] V) : Prop := ∃ e : E ≃L[ℝ] V, (e : E →L[ℝ] V) = A

theorem isInvertibleCLM_def (A : E →L[ℝ] V) :
    IsInvertibleCLM A = (∃ e : E ≃L[ℝ] V, (e : E →L[ℝ] V) = A) := rfl

@[grind =]
theorem isInvertibleCLM_iff {A : E →L[ℝ] V} :
    IsInvertibleCLM A ↔ ∃ e : E ≃L[ℝ] V, (e : E →L[ℝ] V) = A := Iff.rfl

/-- Totalized inverse continuous linear operator: returns `e.symm` when `A` is invertible as
`e : E ≃L[ℝ] V`, and `0` otherwise. -/
noncomputable def clmInv (A : E →L[ℝ] V) : V →L[ℝ] E := by
  classical exact if h : IsInvertibleCLM A then (h.choose.symm : V →L[ℝ] E) else 0

theorem clmInv_def (A : E →L[ℝ] V) :
    clmInv A = (by
      classical exact if h : IsInvertibleCLM A then (h.choose.symm : V →L[ℝ] E) else 0) := rfl

@[simp]
theorem isInvertibleCLM_coe_equiv (e : E ≃L[ℝ] V) : IsInvertibleCLM (e : E →L[ℝ] V) := ⟨e, rfl⟩

@[simp]
theorem isInvertibleCLM_id : IsInvertibleCLM (ContinuousLinearMap.id ℝ E) :=
  ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩

@[simp, grind =]
theorem clmInv_coe_equiv (e : E ≃L[ℝ] V) : clmInv (e : E →L[ℝ] V) = (e.symm : V →L[ℝ] E) := by
  classical
  rw [clmInv_def]; split_ifs with h
  · rw [ContinuousLinearEquiv.coe_inj.mp h.choose_spec]
  · exact absurd ⟨e, rfl⟩ h

@[simp]
theorem clmInv_of_not_isInvertibleCLM {A : E →L[ℝ] V} (h : ¬ IsInvertibleCLM A) : clmInv A = 0 := by
  classical rw [clmInv_def]; exact dite_eq_right h

@[simp]
theorem clmInv_id : clmInv (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E :=
  clmInv_coe_equiv (ContinuousLinearEquiv.refl ℝ E)

@[simp]
theorem clmInv_zero : clmInv (0 : E →L[ℝ] V) = 0 := by
  by_cases h : IsInvertibleCLM (0 : E →L[ℝ] V)
  · rcases h with ⟨e, he⟩
    ext v
    have hv : v = 0 := by
      calc v = (e : E →L[ℝ] V) (e.symm v) := (e.apply_symm_apply v).symm
        _ = 0 := by rw [he]; simp
    rw [hv, map_zero, zero_apply]
  · exact clmInv_of_not_isInvertibleCLM h

/-- Construct `IsInvertibleCLM A` and identify `clmInv A = B` from two-sided composition
inverses. -/
theorem clmInv_eq_of_comp_eq_id {A : E →L[ℝ] V} {B : V →L[ℝ] E}
    (hAB : A.comp B = ContinuousLinearMap.id ℝ V)
    (hBA : B.comp A = ContinuousLinearMap.id ℝ E) :
    IsInvertibleCLM A ∧ clmInv A = B := by
  let e : E ≃L[ℝ] V :=
    ContinuousLinearEquiv.equivOfInverse A B
      (fun x ↦ congrArg (fun L : E →L[ℝ] E ↦ L x) hBA)
      (fun y ↦ congrArg (fun L : V →L[ℝ] V ↦ L y) hAB)
  have heA : (e : E →L[ℝ] V) = A := rfl
  refine ⟨⟨e, heA⟩, ?_⟩
  rw [← heA, clmInv_coe_equiv]; rfl

/-- Right-inverse composition identity `A ∘L clmInv A = id` for invertible `A`. -/
theorem comp_clmInv {A : E →L[ℝ] V} (hA : IsInvertibleCLM A) :
    A.comp (clmInv A) = ContinuousLinearMap.id ℝ V := by
  rcases hA with ⟨e, rfl⟩; rw [clmInv_coe_equiv]; exact e.coe_comp_coe_symm

/-- Left-inverse composition identity `clmInv A ∘L A = id` for invertible `A`. -/
theorem clmInv_comp {A : E →L[ℝ] V} (hA : IsInvertibleCLM A) :
    (clmInv A).comp A = ContinuousLinearMap.id ℝ E := by
  rcases hA with ⟨e, rfl⟩; rw [clmInv_coe_equiv]; exact e.coe_symm_comp_coe

/-- Pointwise evaluation `A (clmInv A v) = v` for invertible `A`. -/
theorem apply_clmInv_apply {A : E →L[ℝ] V} (hA : IsInvertibleCLM A) (v : V) :
    A (clmInv A v) = v := by
  simpa using congrArg (fun L : V →L[ℝ] V ↦ L v) (comp_clmInv hA)

/-- Pointwise evaluation `clmInv A (A x) = x` for invertible `A`. -/
theorem clmInv_apply_apply {A : E →L[ℝ] V} (hA : IsInvertibleCLM A) (x : E) :
    clmInv A (A x) = x := by
  simpa using congrArg (fun L : E →L[ℝ] E ↦ L x) (clmInv_comp hA)

/-- Composition closure of `IsInvertibleCLM`. -/
theorem IsInvertibleCLM.comp {B : V →L[ℝ] W} {A : E →L[ℝ] V}
    (hB : IsInvertibleCLM B) (hA : IsInvertibleCLM A) : IsInvertibleCLM (B.comp A) := by
  rcases hA with ⟨eA, rfl⟩; rcases hB with ⟨eB, rfl⟩; exact ⟨eA.trans eB, rfl⟩

/-- Reverse-order inverse formula `clmInv (B.comp A) = (clmInv A).comp (clmInv B)`. -/
theorem clmInv_comp_of_isInvertibleCLM {B : V →L[ℝ] W} {A : E →L[ℝ] V}
    (hB : IsInvertibleCLM B) (hA : IsInvertibleCLM A) :
    clmInv (B.comp A) = (clmInv A).comp (clmInv B) := by
  refine (clmInv_eq_of_comp_eq_id ?_ ?_).2
  · calc (B.comp A).comp ((clmInv A).comp (clmInv B))
        = B.comp ((A.comp (clmInv A)).comp (clmInv B)) := by ext; simp
      _ = B.comp (clmInv B) := by rw [comp_clmInv hA]; ext; simp
      _ = ContinuousLinearMap.id ℝ W := comp_clmInv hB
  · calc ((clmInv A).comp (clmInv B)).comp (B.comp A)
        = (clmInv A).comp (((clmInv B).comp B).comp A) := by ext; simp
      _ = (clmInv A).comp A := by rw [clmInv_comp hB]; ext; simp
      _ = ContinuousLinearMap.id ℝ E := clmInv_comp hA

/-- Invertibility of `clmInv A` when `A` is invertible. -/
theorem IsInvertibleCLM.clmInv {A : E →L[ℝ] V} (hA : IsInvertibleCLM A) :
    IsInvertibleCLM (clmInv A) :=
  (clmInv_eq_of_comp_eq_id (clmInv_comp hA) (comp_clmInv hA)).1

/-- Involution `clmInv (clmInv A) = A` when `A` is invertible. -/
theorem clmInv_clmInv {A : E →L[ℝ] V} (hA : IsInvertibleCLM A) : clmInv (clmInv A) = A :=
  (clmInv_eq_of_comp_eq_id (clmInv_comp hA) (comp_clmInv hA)).2

/-- Negation preserves `IsInvertibleCLM`. -/
theorem isInvertibleCLM_neg {A : E →L[ℝ] V} (hA : IsInvertibleCLM A) : IsInvertibleCLM (-A) := by
  refine (clmInv_eq_of_comp_eq_id (B := -clmInv A) ?_ ?_).1
  · ext v; simp [apply_clmInv_apply hA]
  · ext x; simp [clmInv_apply_apply hA]

@[simp]
theorem isInvertibleCLM_neg_iff {A : E →L[ℝ] V} : IsInvertibleCLM (-A) ↔ IsInvertibleCLM A :=
  ⟨fun h ↦ by simpa using isInvertibleCLM_neg h, isInvertibleCLM_neg⟩

@[simp]
theorem clmInv_neg (A : E →L[ℝ] V) : clmInv (-A) = -clmInv A := by
  by_cases hA : IsInvertibleCLM A
  · refine (clmInv_eq_of_comp_eq_id ?_ ?_).2
    · ext v; simp [apply_clmInv_apply hA]
    · ext x; simp [clmInv_apply_apply hA]
  · have hnA : ¬ IsInvertibleCLM (-A) := fun h ↦ hA (isInvertibleCLM_neg_iff.mp h)
    rw [clmInv_of_not_isInvertibleCLM hnA, clmInv_of_not_isInvertibleCLM hA, neg_zero]

/-- Nonzero scalar multiples preserve `IsInvertibleCLM`. -/
theorem isInvertibleCLM_smul {c : ℝ} (hc : c ≠ 0) {A : E →L[ℝ] V}
    (hA : IsInvertibleCLM A) : IsInvertibleCLM (c • A) := by
  refine (clmInv_eq_of_comp_eq_id (B := c⁻¹ • clmInv A) ?_ ?_).1
  · ext v; simp [apply_clmInv_apply hA, smul_smul, inv_mul_cancel₀ hc]
  · ext x; simp [clmInv_apply_apply hA, smul_smul, mul_inv_cancel₀ hc]

/-- Inverse of a scalar multiple `clmInv (c • A) = c⁻¹ • clmInv A`. -/
theorem clmInv_smul (c : ℝ) (A : E →L[ℝ] V) : clmInv (c • A) = c⁻¹ • clmInv A := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hA : IsInvertibleCLM A
    · refine (clmInv_eq_of_comp_eq_id ?_ ?_).2
      · ext v; simp [apply_clmInv_apply hA, smul_smul, inv_mul_cancel₀ hc]
      · ext x; simp [clmInv_apply_apply hA, smul_smul, mul_inv_cancel₀ hc]
    · have hncA : ¬ IsInvertibleCLM (c • A) := fun h ↦ hA <| by
        simpa [inv_smul_smul₀ hc] using isInvertibleCLM_smul (inv_ne_zero hc) h
      rw [clmInv_of_not_isInvertibleCLM hncA, clmInv_of_not_isInvertibleCLM hA, smul_zero]

/-- Scalar multiple `c • id` on `ℝ` is invertible when `c ≠ 0`. -/
theorem isInvertibleCLM_smul_id_real {c : ℝ} (hc : c ≠ 0) :
    IsInvertibleCLM (c • ContinuousLinearMap.id ℝ ℝ) :=
  isInvertibleCLM_smul hc isInvertibleCLM_id

/-- Inverse of `c • id` on `ℝ` equals `c⁻¹ • id` for all `c : ℝ` (including `c = 0`). -/
@[simp]
theorem clmInv_smul_id_real (c : ℝ) :
    clmInv (c • ContinuousLinearMap.id ℝ ℝ) = c⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
  rw [clmInv_smul, clmInv_id]

/-- Evaluating `clmInv (c • id)` at `1 : ℝ` gives `c⁻¹`. -/
theorem clmInv_smul_id_real_apply_one (c : ℝ) :
    clmInv (c • ContinuousLinearMap.id ℝ ℝ) 1 = c⁻¹ := by simp

private lemma fderiv_real_eq_smul_id (f : ℝ → ℝ) (x : ℝ) :
    fderiv ℝ f x = deriv f x • ContinuousLinearMap.id ℝ ℝ := by ext; simp [mul_comm]

/-- For `f : ℝ → ℝ` with `deriv f x ≠ 0`, `fderiv ℝ f x` is invertible as a continuous linear
map. -/
theorem isInvertibleCLM_fderiv_real {f : ℝ → ℝ} {x : ℝ} (hd : deriv f x ≠ 0) :
    IsInvertibleCLM (fderiv ℝ f x) := by
  rw [fderiv_real_eq_smul_id]; exact isInvertibleCLM_smul_id_real hd

/-- On `ℝ`, `clmInv (fderiv ℝ f x) y = y / deriv f x` unconditionally (including at
`deriv f x = 0`). -/
theorem clmInv_fderiv_real_apply (f : ℝ → ℝ) (x y : ℝ) :
    clmInv (fderiv ℝ f x) y = y / deriv f x := by
  rw [fderiv_real_eq_smul_id, clmInv_smul_id_real]; simp [div_eq_inv_mul]

end OperatorInversion

section BanachPerturbation

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Banach perturbation (Neumann series) lemma** for continuous linear operators between normed
spaces with complete domain `E`: if `A : E →L[ℝ] V` is invertible and `B : E →L[ℝ] V` satisfies
`‖clmInv A‖ * ‖B - A‖ < 1`, then `B` is invertible and
`‖clmInv B‖ ≤ ‖clmInv A‖ / (1 - ‖clmInv A‖ * ‖B - A‖)`. -/
theorem isInvertibleCLM_and_norm_clmInv_le_of_norm_sub_lt {A B : E →L[ℝ] V}
    (hA : IsInvertibleCLM A) (hbound : ‖clmInv A‖ * ‖B - A‖ < 1) :
    IsInvertibleCLM B ∧ ‖clmInv B‖ ≤ ‖clmInv A‖ / (1 - ‖clmInv A‖ * ‖B - A‖) := by
  let u : E →L[ℝ] E := (clmInv A).comp (A - B)
  have hu_norm_le : ‖u‖ ≤ ‖clmInv A‖ * ‖B - A‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (by rw [norm_sub_rev])
  have hu_lt : ‖u‖ < 1 := hu_norm_le.trans_lt hbound
  let S : E →L[ℝ] E := ∑' n : ℕ, u ^ n
  have hSu : S * (1 - u) = 1 := geom_series_mul_neg u hu_lt
  have huS : (1 - u) * S = 1 := mul_neg_geom_series u hu_lt
  have h1u : (1 : E →L[ℝ] E) - u = (clmInv A).comp B := by ext x; simp [u, clmInv_apply_apply hA]
  let C : V →L[ℝ] E := S.comp (clmInv A)
  have hCB : C.comp B = ContinuousLinearMap.id ℝ E := by
    calc C.comp B = S * ((clmInv A).comp B) := rfl
      _ = S * (1 - u) := by rw [← h1u]
      _ = ContinuousLinearMap.id ℝ E := hSu
  have hBC : B.comp C = ContinuousLinearMap.id ℝ V := by
    have h1 : (clmInv A).comp (B.comp C) = clmInv A := by
      calc (clmInv A).comp (B.comp C) = (((clmInv A).comp B) * S).comp (clmInv A) := rfl
        _ = ((1 - u) * S).comp (clmInv A) := by rw [← h1u]
        _ = (ContinuousLinearMap.id ℝ E).comp (clmInv A) := by rw [huS]; rfl
        _ = clmInv A := by ext; simp
    calc B.comp C = (A.comp (clmInv A)).comp (B.comp C) := by rw [comp_clmInv hA]; ext; simp
      _ = A.comp ((clmInv A).comp (B.comp C)) := by ext; simp
      _ = A.comp (clmInv A) := by rw [h1]
      _ = ContinuousLinearMap.id ℝ V := comp_clmInv hA
  obtain ⟨hB_inv, hclmB⟩ := clmInv_eq_of_comp_eq_id hBC hCB
  refine ⟨hB_inv, ?_⟩
  rw [hclmB]
  have hden_pos : 0 < 1 - ‖clmInv A‖ * ‖B - A‖ := sub_pos.mpr hbound
  have hS_le : ‖S‖ ≤ (1 - ‖u‖)⁻¹ := by
    have hgeom := tsum_geometric_le_of_norm_lt_one u hu_lt
    have hid : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  have hinv_le : (1 - ‖u‖)⁻¹ ≤ (1 - ‖clmInv A‖ * ‖B - A‖)⁻¹ := inv_anti₀ hden_pos (by linarith)
  calc ‖C‖ ≤ ‖S‖ * ‖clmInv A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - ‖clmInv A‖ * ‖B - A‖)⁻¹ * ‖clmInv A‖ :=
      mul_le_mul_of_nonneg_right (hS_le.trans hinv_le) (norm_nonneg _)
    _ = ‖clmInv A‖ / (1 - ‖clmInv A‖ * ‖B - A‖) := by rw [div_eq_inv_mul]

/-- Invertibility conclusion of the Banach perturbation lemma. -/
theorem isInvertibleCLM_of_norm_sub_lt {A B : E →L[ℝ] V}
    (hA : IsInvertibleCLM A) (hbound : ‖clmInv A‖ * ‖B - A‖ < 1) : IsInvertibleCLM B :=
  (isInvertibleCLM_and_norm_clmInv_le_of_norm_sub_lt hA hbound).1

/-- Inverse-norm bound of the Banach perturbation lemma. -/
theorem norm_clmInv_le_of_norm_sub_lt {A B : E →L[ℝ] V}
    (hA : IsInvertibleCLM A) (hbound : ‖clmInv A‖ * ‖B - A‖ < 1) :
    ‖clmInv B‖ ≤ ‖clmInv A‖ / (1 - ‖clmInv A‖ * ‖B - A‖) :=
  (isInvertibleCLM_and_norm_clmInv_le_of_norm_sub_lt hA hbound).2

end BanachPerturbation

/-! ### 2. Banach Mean-Value Derivative Lipschitz and Quadratic Taylor Remainder Bounds -/

section MeanValueTaylor

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On a convex set `U ⊆ E`, if `fderiv ℝ F` is differentiable at every point of `U` with
`‖fderiv ℝ (fderiv ℝ F) z‖ ≤ K₂`, then `fderiv ℝ F` is `K₂`-Lipschitz on `U`. -/
theorem norm_fderiv_sub_le_of_convex {F : E → V} {U : Set E} {K₂ : ℝ}
    (hU : Convex ℝ U) (hF' : ∀ z ∈ U, DifferentiableAt ℝ (fderiv ℝ F) z)
    (hK₂ : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ K₂) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ K₂ * ‖y - x‖ :=
  hU.norm_image_sub_le_of_norm_fderiv_le hF' hK₂ hx hy

/-- Global `K₂`-Lipschitz bound for `fderiv ℝ F` when `‖fderiv ℝ (fderiv ℝ F) z‖ ≤ K₂`. -/
theorem norm_fderiv_sub_le_of_norm_fderiv_le {F : E → V} {K₂ : ℝ}
    (hF' : Differentiable ℝ (fderiv ℝ F)) (hK₂ : ∀ z : E, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ K₂)
    (x y : E) : ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ K₂ * ‖y - x‖ :=
  norm_fderiv_sub_le_of_convex convex_univ (fun z _ ↦ hF' z) (fun z _ ↦ hK₂ z)
    (mem_univ x) (mem_univ y)

/-- **Quadratic Taylor remainder bound on a convex set**: if `F` and `fderiv ℝ F` are
differentiable at every point of a convex set `U` and `‖fderiv ℝ (fderiv ℝ F) z‖ ≤ K₂` on `U`,
then `‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ (K₂ / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ U`. -/
theorem norm_sub_fderiv_le_of_convex {F : E → V} {U : Set E} {K₂ : ℝ}
    (hU : Convex ℝ U) (hF : ∀ z ∈ U, DifferentiableAt ℝ F z)
    (hF' : ∀ z ∈ U, DifferentiableAt ℝ (fderiv ℝ F) z)
    (hK₂ : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ K₂) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ (K₂ / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
    convert hU hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t) using 1
    simp [γ, sub_smul, smul_sub]; abel
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have h1 := (hasDerivAt_id t).smul_const (y - x); rw [one_smul] at h1; exact h1.const_add x
  let g : ℝ → V := fun t ↦ F (γ t) - F x - t • fderiv ℝ F x (y - x)
  let g' : ℝ → V := fun t ↦ (fderiv ℝ F (γ t) - fderiv ℝ F x) (y - x)
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 := (hF (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ F x (y - x)) (fderiv ℝ F x (y - x)) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ F x (y - x))
    have h3 : HasDerivAt g (fderiv ℝ F (γ t) (y - x) - fderiv ℝ F x (y - x)) t :=
      (h1.sub_const (F x)).sub h2
    rwa [← sub_apply] at h3
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
  let B : ℝ → ℝ := fun t ↦ (K₂ / 2) * ‖y - x‖ ^ 2 * t ^ 2
  let B' : ℝ → ℝ := fun t ↦ K₂ * ‖y - x‖ ^ 2 * t
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
    convert (hasDerivAt_pow 2 t).const_mul ((K₂ / 2) * ‖y - x‖ ^ 2) using 1; dsimp [B']; ring
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ ≤ B' t := fun t ht ↦ by
    have hlip := norm_fderiv_sub_le_of_convex hU hF' hK₂ hx (hγ_mem t (Ico_subset_Icc_self ht))
    rw [show γ t - x = t • (y - x) by simp [γ], norm_smul, Real.norm_of_nonneg ht.1] at hlip
    calc ‖g' t‖ ≤ ‖fderiv ℝ F (γ t) - fderiv ℝ F x‖ * ‖y - x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K₂ * (t * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = B' t := by dsimp [B']; ring
  simpa [g, γ, B] using image_norm_le_of_norm_deriv_right_le_deriv_boundary hg_cont
    (fun t ht ↦ (hg_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [g, γ, B]) hB_deriv hbound (right_mem_Icc.mpr zero_le_one)

/-- Global quadratic Taylor remainder bound when `F` and `fderiv ℝ F` are differentiable on `E`
and `‖fderiv ℝ (fderiv ℝ F) z‖ ≤ K₂` everywhere. -/
theorem norm_sub_fderiv_le_of_norm_fderiv_le {F : E → V} {K₂ : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hK₂ : ∀ z : E, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ K₂) (x y : E) :
    ‖F y - F x - fderiv ℝ F x (y - x)‖ ≤ (K₂ / 2) * ‖y - x‖ ^ 2 :=
  norm_sub_fderiv_le_of_convex convex_univ (fun z _ ↦ hF z) (fun z _ ↦ hF' z)
    (fun z _ ↦ hK₂ z) (mem_univ x) (mem_univ y)

end MeanValueTaylor

/-! ### 3. Banach Newton's Method, Equivariance, and Scalar Bridge -/

section BanachNewtonBasic

variable {E E' V V' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- Single Banach-space Newton step `x - F'(x)⁻¹ (F x)` (using totalized `clmInv`). -/
noncomputable def banachNewtonStep (F : E → V) (x : E) : E := x - clmInv (fderiv ℝ F x) (F x)

theorem banachNewtonStep_def (F : E → V) (x : E) :
    banachNewtonStep F x = x - clmInv (fderiv ℝ F x) (F x) := rfl

@[simp, grind =]
theorem banachNewtonStep_apply (F : E → V) (x : E) :
    banachNewtonStep F x = x - clmInv (fderiv ℝ F x) (F x) := rfl

/-- Sequence of Banach-space Newton iterates `(banachNewtonStep F)^[n] x₀`. -/
noncomputable def banachNewtonIter (F : E → V) (x₀ : E) : ℕ → E :=
  fun n ↦ (banachNewtonStep F)^[n] x₀

theorem banachNewtonIter_def (F : E → V) (x₀ : E) :
    banachNewtonIter F x₀ = fun n ↦ (banachNewtonStep F)^[n] x₀ := rfl

@[grind =]
theorem banachNewtonIter_apply (F : E → V) (x₀ : E) (n : ℕ) :
    banachNewtonIter F x₀ n = (banachNewtonStep F)^[n] x₀ := rfl

@[simp, grind =]
theorem banachNewtonIter_zero (F : E → V) (x₀ : E) : banachNewtonIter F x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem banachNewtonIter_succ (F : E → V) (x₀ : E) (n : ℕ) :
    banachNewtonIter F x₀ (n + 1) = banachNewtonStep F (banachNewtonIter F x₀ n) :=
  Function.iterate_succ_apply' (banachNewtonStep F) n x₀

/-- Equivariance of `banachNewtonStep` under arbitrary continuous linear equivalences
`T_E : E ≃L[ℝ] E'` on the domain and `T_V : V ≃L[ℝ] V'` on the codomain. -/
theorem banachNewtonStep_equiv (T_E : E ≃L[ℝ] E') (T_V : V ≃L[ℝ] V') (F : E → V) (x : E) :
    banachNewtonStep (fun x' ↦ T_V (F (T_E.symm x'))) (T_E x) = T_E (banachNewtonStep F x) := by
  have hfderiv :
      fderiv ℝ (fun x' ↦ T_V (F (T_E.symm x'))) (T_E x) =
        (T_V : V →L[ℝ] V').comp ((fderiv ℝ F x).comp (T_E.symm : E' →L[ℝ] E)) := by
    change fderiv ℝ (T_V ∘ (F ∘ T_E.symm)) (T_E x) = _
    rw [T_V.comp_fderiv, T_E.symm.comp_right_fderiv, T_E.symm_apply_apply]
  have hclm :
      clmInv ((T_V : V →L[ℝ] V').comp ((fderiv ℝ F x).comp (T_E.symm : E' →L[ℝ] E))) =
        (T_E : E →L[ℝ] E').comp ((clmInv (fderiv ℝ F x)).comp (T_V.symm : V' →L[ℝ] V)) := by
    by_cases hA : IsInvertibleCLM (fderiv ℝ F x)
    · rw [clmInv_comp_of_isInvertibleCLM (isInvertibleCLM_coe_equiv T_V)
        (hA.comp (isInvertibleCLM_coe_equiv T_E.symm)),
        clmInv_comp_of_isInvertibleCLM hA (isInvertibleCLM_coe_equiv T_E.symm),
        clmInv_coe_equiv, clmInv_coe_equiv, ContinuousLinearEquiv.symm_symm,
        ContinuousLinearMap.comp_assoc]
    · have hn : ¬ IsInvertibleCLM
          ((T_V : V →L[ℝ] V').comp ((fderiv ℝ F x).comp (T_E.symm : E' →L[ℝ] E))) := fun h ↦ by
        have h1 :=
          ((isInvertibleCLM_coe_equiv T_V.symm).comp h).comp (isInvertibleCLM_coe_equiv T_E)
        have heq : ((T_V.symm : V' →L[ℝ] V).comp
            ((T_V : V →L[ℝ] V').comp ((fderiv ℝ F x).comp (T_E.symm : E' →L[ℝ] E)))).comp
            (T_E : E →L[ℝ] E') = fderiv ℝ F x := by ext z; simp
        rw [heq] at h1; exact hA h1
      rw [clmInv_of_not_isInvertibleCLM hn, clmInv_of_not_isInvertibleCLM hA]; ext v'; simp
  rw [banachNewtonStep_apply, banachNewtonStep_apply, hfderiv, hclm]; simp [map_sub]

/-- Equivariance of all iterates `banachNewtonIter` under domain and codomain continuous linear
equivalences `T_E : E ≃L[ℝ] E'` and `T_V : V ≃L[ℝ] V'`. -/
theorem banachNewtonIter_equiv (T_E : E ≃L[ℝ] E') (T_V : V ≃L[ℝ] V') (F : E → V) (x₀ : E)
    (n : ℕ) :
    banachNewtonIter (fun x' ↦ T_V (F (T_E.symm x'))) (T_E x₀) n =
      T_E (banachNewtonIter F x₀ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [banachNewtonIter_succ, ih, banachNewtonStep_equiv, ← banachNewtonIter_succ]

/-- Scalar bridge: on `E = V = ℝ`, `banachNewtonStep f x = scalarNewtonStep f x` unconditionally. -/
theorem banachNewtonStep_eq_scalarNewtonStep (f : ℝ → ℝ) (x : ℝ) :
    banachNewtonStep f x = scalarNewtonStep f x := by
  rw [banachNewtonStep_apply, scalarNewtonStep_apply, clmInv_fderiv_real_apply]

/-- Scalar bridge for iterates on `ℝ`: `banachNewtonIter f x₀ n = (scalarNewtonStep f)^[n] x₀`. -/
theorem banachNewtonIter_eq_iterate_scalarNewtonStep (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    banachNewtonIter f x₀ n = (scalarNewtonStep f)^[n] x₀ := by
  rw [banachNewtonIter_apply, funext (banachNewtonStep_eq_scalarNewtonStep f)]

/-- Scalar bridge to `quadNewtonIter`: on `ℝ`, `banachNewtonIter (adimQuad a) 0 n` coincides with
`quadNewtonIter a n`. -/
theorem banachNewtonIter_adimQuad_zero (a : ℝ) (n : ℕ) :
    banachNewtonIter (adimQuad a) 0 n = quadNewtonIter a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [banachNewtonIter_succ, ih, banachNewtonStep_eq_scalarNewtonStep, scalarNewtonStep_apply,
      quadNewtonIter_succ]

end BanachNewtonBasic

/-! ### 4. Semilocal Kantorovich Convergence, Uniqueness Radii, and Adimensional Orders -/

section KantorovichConvergence

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Core inductive step-and-residual majorant estimates for Newton's method on a closed ball
`Metric.closedBall x₀ (sStar (K₂ * B * η) * η)`. -/
private lemma newton_kantorovich_ball_core {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : ∀ x ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η), DifferentiableAt ℝ F x)
    (hF' : ∀ x ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η),
      DifferentiableAt ℝ (fderiv ℝ F) x)
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha₁ : K₂ * B * η ≤ 1 / 2)
    (hF'' : ∀ x ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η),
      ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η) (n : ℕ) :
    let a := K₂ * B * η
    let x := banachNewtonIter F x₀
    ‖x n - x₀‖ ≤ newtonSeqS a n * η ∧
      x n ∈ Metric.closedBall x₀ (sStar a * η) ∧
      IsInvertibleCLM (fderiv ℝ F (x n)) ∧
      ‖clmInv (fderiv ℝ F (x n))‖ ≤ newtonSeqA a n * B ∧
      ‖clmInv (fderiv ℝ F (x n)) (F (x n))‖ ≤ newtonSeqD a n * η ∧
      ‖x (n + 1) - x n‖ ≤ newtonSeqD a n * η ∧
      (1 ≤ n → ‖F (x n)‖ ≤ (newtonSeqD a n / newtonSeqA a n) * (η / B)) := by
  set a := K₂ * B * η
  have ha₀ : 0 < a := by positivity
  induction n with
  | zero =>
    have hball₀ : banachNewtonIter F x₀ 0 ∈ Metric.closedBall x₀ (sStar a * η) := by
      rw [banachNewtonIter_zero, Metric.mem_closedBall, dist_self]
      exact mul_nonneg (sStar_pos a).le hη.le
    have hstep₀ : ‖banachNewtonIter F x₀ 1 - banachNewtonIter F x₀ 0‖ ≤ newtonSeqD a 0 * η := by
      rw [banachNewtonIter_succ, banachNewtonIter_zero, banachNewtonStep_apply]
      simpa using hη₀
    exact ⟨by simp, hball₀, by simpa using hinv₀, by simpa using hB₀, by simpa using hη₀,
      hstep₀, fun h1 ↦ absurd h1 (by omega)⟩
  | succ n ih =>
    rcases ih with ⟨hdist_n, hmem_n, hinv_n, hnorm_inv_n, _, hstep_n, _⟩
    set xn := banachNewtonIter F x₀ n
    set xn1 := banachNewtonIter F x₀ (n + 1)
    have hdist_n1 : ‖xn1 - x₀‖ ≤ newtonSeqS a (n + 1) * η := by
      have htri : ‖xn1 - x₀‖ ≤ ‖xn1 - xn‖ + ‖xn - x₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (xn1 - xn) (xn - x₀)
      rw [newtonSeqS_succ]; linarith
    have hs_le : newtonSeqS a (n + 1) ≤ sStar a := by
      rw [← quadNewtonIter_eq_newtonSeqS ha₀.le ha₁ (n + 1)]
      exact quadNewtonIter_le_sStar ha₀.le ha₁ (n + 1)
    have hmem_n1 : xn1 ∈ Metric.closedBall x₀ (sStar a * η) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hdist_n1.trans (mul_le_mul_of_nonneg_right hs_le hη.le)
    have hlip : ‖fderiv ℝ F xn1 - fderiv ℝ F xn‖ ≤ K₂ * ‖xn1 - xn‖ :=
      norm_fderiv_sub_le_of_convex (convex_closedBall x₀ (sStar a * η)) hF' hF'' hmem_n hmem_n1
    have hprod_le :
        ‖clmInv (fderiv ℝ F xn)‖ * ‖fderiv ℝ F xn1 - fderiv ℝ F xn‖ ≤
          a * newtonSeqA a n * newtonSeqD a n := by
      calc ‖clmInv (fderiv ℝ F xn)‖ * ‖fderiv ℝ F xn1 - fderiv ℝ F xn‖
          ≤ (newtonSeqA a n * B) * (K₂ * (newtonSeqD a n * η)) :=
            mul_le_mul hnorm_inv_n (hlip.trans (mul_le_mul_of_nonneg_left hstep_n hK₂.le))
              (norm_nonneg _) (mul_nonneg (newtonSeqA_pos ha₀.le ha₁ n).le hB.le)
        _ = a * newtonSeqA a n * newtonSeqD a n := by dsimp [a]; ring
    have had_lt : a * newtonSeqA a n * newtonSeqD a n < 1 :=
      mul_newtonSeqA_mul_newtonSeqD_lt_one ha₀.le ha₁ n
    have hpert_lt : ‖clmInv (fderiv ℝ F xn)‖ * ‖fderiv ℝ F xn1 - fderiv ℝ F xn‖ < 1 :=
      hprod_le.trans_lt had_lt
    have hinv_n1 : IsInvertibleCLM (fderiv ℝ F xn1) :=
      isInvertibleCLM_of_norm_sub_lt hinv_n hpert_lt
    have hnorm_inv_n1 : ‖clmInv (fderiv ℝ F xn1)‖ ≤ newtonSeqA a (n + 1) * B := by
      calc ‖clmInv (fderiv ℝ F xn1)‖
          ≤ ‖clmInv (fderiv ℝ F xn)‖ /
              (1 - ‖clmInv (fderiv ℝ F xn)‖ * ‖fderiv ℝ F xn1 - fderiv ℝ F xn‖) :=
            norm_clmInv_le_of_norm_sub_lt hinv_n hpert_lt
        _ ≤ (newtonSeqA a n * B) / (1 - a * newtonSeqA a n * newtonSeqD a n) :=
            div_le_div₀ (mul_nonneg (newtonSeqA_pos ha₀.le ha₁ n).le hB.le)
              hnorm_inv_n (sub_pos.mpr had_lt) (by linarith)
        _ = newtonSeqA a (n + 1) * B := by rw [newtonSeqA_succ]; ring
    have hFxn1_eq : F xn1 = F xn1 - F xn - fderiv ℝ F xn (xn1 - xn) := by
      have hstep_eq : xn1 - xn = -clmInv (fderiv ℝ F xn) (F xn) := by
        change banachNewtonIter F x₀ (n + 1) - xn = -clmInv (fderiv ℝ F xn) (F xn)
        rw [banachNewtonIter_succ]; change banachNewtonStep F xn - xn = _
        rw [banachNewtonStep_apply]; abel
      rw [hstep_eq, map_neg, apply_clmInv_apply hinv_n]; abel
    have hFxn1_le : ‖F xn1‖ ≤ (K₂ / 2) * newtonSeqD a n ^ 2 * η ^ 2 := by
      calc ‖F xn1‖
          = ‖F xn1 - F xn - fderiv ℝ F xn (xn1 - xn)‖ := congrArg norm hFxn1_eq
        _ ≤ (K₂ / 2) * ‖xn1 - xn‖ ^ 2 :=
            norm_sub_fderiv_le_of_convex (convex_closedBall x₀ (sStar a * η))
              hF hF' hF'' hmem_n hmem_n1
        _ ≤ (K₂ / 2) * (newtonSeqD a n * η) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hstep_n 2) (by positivity)
        _ = (K₂ / 2) * newtonSeqD a n ^ 2 * η ^ 2 := by ring
    have hFxn1_div : ‖F xn1‖ ≤ (newtonSeqD a (n + 1) / newtonSeqA a (n + 1)) * (η / B) := by
      have ha_n1_ne : newtonSeqA a (n + 1) ≠ 0 := (newtonSeqA_pos ha₀.le ha₁ (n + 1)).ne'
      have h1 : (newtonSeqD a (n + 1) / newtonSeqA a (n + 1)) * (η / B) =
          (K₂ / 2) * newtonSeqD a n ^ 2 * η ^ 2 := by
        rw [newtonSeqD_succ, mul_comm (a / 2) (newtonSeqA a (n + 1)), mul_assoc,
          mul_div_cancel_left₀ _ ha_n1_ne]
        dsimp [a]; field_simp [hB.ne']
      linarith
    have hcorr_n1 : ‖clmInv (fderiv ℝ F xn1) (F xn1)‖ ≤ newtonSeqD a (n + 1) * η := by
      calc ‖clmInv (fderiv ℝ F xn1) (F xn1)‖
          ≤ ‖clmInv (fderiv ℝ F xn1)‖ * ‖F xn1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (newtonSeqA a (n + 1) * B) * ((K₂ / 2) * newtonSeqD a n ^ 2 * η ^ 2) :=
            mul_le_mul hnorm_inv_n1 hFxn1_le (norm_nonneg _)
              (mul_nonneg (newtonSeqA_pos ha₀.le ha₁ (n + 1)).le hB.le)
        _ = newtonSeqD a (n + 1) * η := by rw [newtonSeqD_succ]; dsimp [a]; ring
    have hstep_n1 : ‖banachNewtonIter F x₀ (n + 2) - xn1‖ ≤ newtonSeqD a (n + 1) * η := by
      have hsub : banachNewtonIter F x₀ (n + 2) - xn1 = -clmInv (fderiv ℝ F xn1) (F xn1) := by
        change banachNewtonIter F x₀ ((n + 1) + 1) - xn1 = _
        rw [banachNewtonIter_succ]; change banachNewtonStep F xn1 - xn1 = _
        rw [banachNewtonStep_apply]; abel
      rw [hsub, norm_neg]; exact hcorr_n1
    exact ⟨hdist_n1, hmem_n1, hinv_n1, hnorm_inv_n1, hcorr_n1, hstep_n1, fun _ ↦ hFxn1_div⟩

/-- Step-by-step majorant estimates for Banach-space Newton iterates on a closed ball
`Metric.closedBall x₀ (sStar (K₂ * B * η) * η)`. -/
theorem newton_kantorovich_bounds_closedBall {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : ∀ x ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η), DifferentiableAt ℝ F x)
    (hF' : ∀ x ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η),
      DifferentiableAt ℝ (fderiv ℝ F) x)
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha₁ : K₂ * B * η ≤ 1 / 2)
    (hF'' : ∀ x ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η),
      ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η) (n : ℕ) :
    banachNewtonIter F x₀ n ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η) ∧
      IsInvertibleCLM (fderiv ℝ F (banachNewtonIter F x₀ n)) ∧
      ‖clmInv (fderiv ℝ F (banachNewtonIter F x₀ n))‖ ≤ newtonSeqA (K₂ * B * η) n * B ∧
      ‖clmInv (fderiv ℝ F (banachNewtonIter F x₀ n)) (F (banachNewtonIter F x₀ n))‖ ≤
        newtonSeqD (K₂ * B * η) n * η ∧
      ‖banachNewtonIter F x₀ (n + 1) - banachNewtonIter F x₀ n‖ ≤
        newtonSeqD (K₂ * B * η) n * η ∧
      ‖F (banachNewtonIter F x₀ (n + 1))‖ ≤
        (newtonSeqD (K₂ * B * η) (n + 1) / newtonSeqA (K₂ * B * η) (n + 1)) * (η / B) := by
  have hcore_n := newton_kantorovich_ball_core hF hF' hinv₀ hK₂ hB hη ha₁ hF'' hB₀ hη₀ n
  have hcore_n1 := newton_kantorovich_ball_core hF hF' hinv₀ hK₂ hB hη ha₁ hF'' hB₀ hη₀ (n + 1)
  exact ⟨hcore_n.2.1, hcore_n.2.2.1, hcore_n.2.2.2.1, hcore_n.2.2.2.2.1, hcore_n.2.2.2.2.2.1,
    hcore_n1.2.2.2.2.2.2 (Nat.succ_pos n)⟩

/-- Core semilocal convergence proof on the closed ball `closedBall x₀ (sStar a * η)`. -/
private lemma newton_kantorovich_tendsto_closedBall {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : ∀ x ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η), DifferentiableAt ℝ F x)
    (hF' : ∀ x ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η),
      DifferentiableAt ℝ (fderiv ℝ F) x)
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha₁ : K₂ * B * η ≤ 1 / 2)
    (hF'' : ∀ x ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η),
      ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η) :
    ∃ xStar : E,
      Tendsto (banachNewtonIter F x₀) atTop (𝓝 xStar) ∧
      xStar ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η) ∧
      F xStar = 0 ∧
      ‖xStar - x₀‖ ≤ sStar (K₂ * B * η) * η ∧
      (∀ n : ℕ, ‖xStar - banachNewtonIter F x₀ n‖ ≤
        (sStar (K₂ * B * η) - ∑ k ∈ Finset.range n, newtonSeqD (K₂ * B * η) k) * η) := by
  set a := K₂ * B * η
  have ha₀ : 0 < a := by positivity
  have hcore := newton_kantorovich_ball_core hF hF' hinv₀ hK₂ hB hη ha₁ hF'' hB₀ hη₀
  let t : ℕ → ℝ := fun n ↦ newtonSeqS a n * η
  have hmaj : IsMajorizingSeq (banachNewtonIter F x₀) t := fun n ↦ by
    have hst : ‖banachNewtonIter F x₀ (n + 1) - banachNewtonIter F x₀ n‖ ≤ newtonSeqD a n * η :=
      (hcore n).2.2.2.2.2.1
    have ht_diff : t (n + 1) - t n = newtonSeqD a n * η := by
      dsimp [t]; rw [newtonSeqS_succ]; ring
    exact hst.trans_eq ht_diff.symm
  obtain ⟨xStar, hxStar, herr⟩ :=
    hmaj.tendsto_of_tendsto ((tendsto_newtonSeqS ha₀.le ha₁).mul_const η)
  have hxStar_mem : xStar ∈ Metric.closedBall x₀ (sStar a * η) :=
    Metric.isClosed_closedBall.mem_of_tendsto hxStar (Eventually.of_forall fun n ↦ (hcore n).2.1)
  have herr' : ∀ n : ℕ, ‖xStar - banachNewtonIter F x₀ n‖ ≤
      (sStar a - ∑ k ∈ Finset.range n, newtonSeqD a k) * η := fun n ↦ by
    rw [norm_sub_rev]
    exact (herr n).trans_eq (by dsimp [t]; rw [newtonSeqS_def]; ring)
  have hFx_tend1 : Tendsto (fun n ↦ F (banachNewtonIter F x₀ (n + 1))) atTop (𝓝 (F xStar)) :=
    ((hF xStar hxStar_mem).continuousAt.tendsto).comp (hxStar.comp (tendsto_add_atTop_nat 1))
  have hd_zero : Tendsto (newtonSeqD a) atTop (𝓝 0) :=
    (hasSum_newtonSeqD ha₀.le ha₁).summable.tendsto_atTop_zero
  have hFx_bound : ∀ n : ℕ,
      ‖F (banachNewtonIter F x₀ (n + 1))‖ ≤ (K₂ / 2) * (newtonSeqD a n * η) ^ 2 := fun n ↦ by
    have ha_n1_ne : newtonSeqA a (n + 1) ≠ 0 := (newtonSeqA_pos ha₀.le ha₁ (n + 1)).ne'
    refine ((hcore (n + 1)).2.2.2.2.2.2 (Nat.succ_pos n)).trans_eq ?_
    rw [newtonSeqD_succ, mul_comm (a / 2) (newtonSeqA a (n + 1)), mul_assoc,
      mul_div_cancel_left₀ _ ha_n1_ne]
    dsimp [a]; field_simp [hB.ne']
  have hFx_tend0 : Tendsto (fun n ↦ F (banachNewtonIter F x₀ (n + 1))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) hFx_bound
        (by simpa using (((hd_zero.mul_const η).pow 2).const_mul (K₂ / 2)))
  exact ⟨xStar, hxStar, hxStar_mem, tendsto_nhds_unique hFx_tend1 hFx_tend0,
    by simpa using herr' 0, herr'⟩

/-- Step-by-step majorant estimates for Banach-space Newton iterates under global twice
differentiability (`‖F'(x_n)⁻¹‖ ≤ a_n B`, `‖x_{n+1} - x_n‖ ≤ d_n η`, and residual bounds). -/
theorem newton_kantorovich_bounds {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha₁ : K₂ * B * η ≤ 1 / 2)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η) (n : ℕ) :
    IsInvertibleCLM (fderiv ℝ F (banachNewtonIter F x₀ n)) ∧
      ‖clmInv (fderiv ℝ F (banachNewtonIter F x₀ n))‖ ≤ newtonSeqA (K₂ * B * η) n * B ∧
      ‖clmInv (fderiv ℝ F (banachNewtonIter F x₀ n)) (F (banachNewtonIter F x₀ n))‖ ≤
        newtonSeqD (K₂ * B * η) n * η ∧
      ‖banachNewtonIter F x₀ (n + 1) - banachNewtonIter F x₀ n‖ ≤
        newtonSeqD (K₂ * B * η) n * η ∧
      ‖F (banachNewtonIter F x₀ (n + 1))‖ ≤
        (newtonSeqD (K₂ * B * η) (n + 1) / newtonSeqA (K₂ * B * η) (n + 1)) * (η / B) :=
  (newton_kantorovich_bounds_closedBall (fun x _ ↦ hF x) (fun x _ ↦ hF' x)
    hinv₀ hK₂ hB hη ha₁ (fun x _ ↦ hF'' x) hB₀ hη₀ n).2

/-- **Semilocal convergence of Newton's method in Banach spaces via the adimensional bound system**:
under `K₂ * B * η ≤ 1 / 2`, `banachNewtonIter F x₀` converges to a root `xStar` of `F` satisfying
`‖xStar - x₀‖ ≤ sStar (K₂ * B * η) * η` and the a priori error bounds
`‖xStar - x_n‖ ≤ (sStar (K₂ * B * η) - ∑_{k < n} d_k) * η`. -/
theorem newton_kantorovich_global {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha₁ : K₂ * B * η ≤ 1 / 2)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η) :
    ∃ xStar : E,
      Tendsto (banachNewtonIter F x₀) atTop (𝓝 xStar) ∧
      F xStar = 0 ∧
      ‖xStar - x₀‖ ≤ sStar (K₂ * B * η) * η ∧
      (∀ n : ℕ, ‖xStar - banachNewtonIter F x₀ n‖ ≤
        (sStar (K₂ * B * η) - ∑ k ∈ Finset.range n, newtonSeqD (K₂ * B * η) k) * η) := by
  obtain ⟨xStar, hxStar, _, hroot, hx0, herr⟩ :=
    newton_kantorovich_tendsto_closedBall (fun x _ ↦ hF x) (fun x _ ↦ hF' x)
      hinv₀ hK₂ hB hη ha₁ (fun x _ ↦ hF'' x) hB₀ hη₀
  exact ⟨xStar, hxStar, hroot, hx0, herr⟩

/-- Inductive relative-distance contraction from any root `y` (`F y = 0`) to `banachNewtonIter`. -/
private lemma norm_root_sub_banachNewtonIter_le {F : E → V} {x₀ y : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha₁ : K₂ * B * η ≤ 1 / 2)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η)
    (hy_root : F y = 0) (n : ℕ) :
    let a := K₂ * B * η
    let θ := (‖y - x₀‖ / η) / sStarStar a
    ‖y - banachNewtonIter F x₀ n‖ / η ≤ θ ^ (2 ^ n) * (sStarStar a - newtonSeqS a n) := by
  set a := K₂ * B * η
  have ha₀ : 0 < a := by positivity
  have hs_pos : 0 < sStarStar a := lt_of_lt_of_le (sStar_pos a) (sStar_le_sStarStar ha₀ ha₁)
  set θ := (‖y - x₀‖ / η) / sStarStar a
  induction n with
  | zero =>
    change ‖y - banachNewtonIter F x₀ 0‖ / η ≤ θ ^ (2 ^ 0) * (sStarStar a - newtonSeqS a 0)
    rw [banachNewtonIter_zero, pow_zero, pow_one, newtonSeqS_zero, sub_zero,
      div_mul_cancel₀ _ hs_pos.ne']
  | succ n ih =>
    rcases newton_kantorovich_bounds hF hF' hinv₀ hK₂ hB hη ha₁ hF'' hB₀ hη₀ n with
      ⟨hinv_n, hnorm_inv_n, _, _, _⟩
    set xn := banachNewtonIter F x₀ n
    have hy_step :
        y - banachNewtonIter F x₀ (n + 1) =
          -clmInv (fderiv ℝ F xn) (F y - F xn - fderiv ℝ F xn (y - xn)) := by
      have h1 : banachNewtonIter F x₀ (n + 1) = xn - clmInv (fderiv ℝ F xn) (F xn) := by
        rw [banachNewtonIter_succ]; rfl
      rw [h1, hy_root, zero_sub, map_sub, map_neg, clmInv_apply_apply hinv_n]; abel
    have hnorm_next :
        ‖y - banachNewtonIter F x₀ (n + 1)‖ / η ≤
          (a * newtonSeqA a n / 2) * (‖y - xn‖ / η) ^ 2 := by
      rw [div_le_iff₀ hη]
      calc ‖y - banachNewtonIter F x₀ (n + 1)‖
          = ‖clmInv (fderiv ℝ F xn) (F y - F xn - fderiv ℝ F xn (y - xn))‖ := by
            rw [hy_step, norm_neg]
        _ ≤ ‖clmInv (fderiv ℝ F xn)‖ * ‖F y - F xn - fderiv ℝ F xn (y - xn)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (newtonSeqA a n * B) * ((K₂ / 2) * ‖y - xn‖ ^ 2) :=
            mul_le_mul hnorm_inv_n (norm_sub_fderiv_le_of_norm_fderiv_le hF hF' hF'' xn y)
              (norm_nonneg _) (mul_nonneg (newtonSeqA_pos ha₀.le ha₁ n).le hB.le)
        _ = (a * newtonSeqA a n / 2) * (‖y - xn‖ / η) ^ 2 * η := by
            dsimp [a]; field_simp [hη.ne']
    have hsq_le :
        (‖y - xn‖ / η) ^ 2 ≤ θ ^ (2 ^ (n + 1)) * (sStarStar a - newtonSeqS a n) ^ 2 := by
      calc (‖y - xn‖ / η) ^ 2
          ≤ (θ ^ (2 ^ n) * (sStarStar a - newtonSeqS a n)) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hη.le) ih 2
        _ = θ ^ (2 ^ (n + 1)) * (sStarStar a - newtonSeqS a n) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_succ]
    calc ‖y - banachNewtonIter F x₀ (n + 1)‖ / η
        ≤ (a * newtonSeqA a n / 2) * (‖y - xn‖ / η) ^ 2 := hnorm_next
      _ ≤ (a * newtonSeqA a n / 2) * (θ ^ (2 ^ (n + 1)) * (sStarStar a - newtonSeqS a n) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_le (by have := newtonSeqA_pos ha₀.le ha₁ n; positivity)
      _ = θ ^ (2 ^ (n + 1)) * ((a * newtonSeqA a n / 2) * (sStarStar a - newtonSeqS a n) ^ 2) := by
          ring
      _ = θ ^ (2 ^ (n + 1)) * (sStarStar a - newtonSeqS a (n + 1)) := by
          rw [sStarStar_sub_newtonSeqS_succ ha₀ ha₁ n]

/-- **Root uniqueness in the open ball `Metric.ball x₀ (sStarStar (K₂ * B * η) * η)`**:
any root `y` of `F` in the open ball of radius `sStarStar (K₂ * B * η) * η` around `x₀`
coincides with the limit `xStar` of `banachNewtonIter F x₀`. -/
theorem newton_kantorovich_unique_ball {F : E → V} {x₀ xStar : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha₁ : K₂ * B * η ≤ 1 / 2)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η)
    (hxStar : Tendsto (banachNewtonIter F x₀) atTop (𝓝 xStar))
    {y : E} (hy_ball : y ∈ Metric.ball x₀ (sStarStar (K₂ * B * η) * η))
    (hy_root : F y = 0) : y = xStar := by
  set a := K₂ * B * η
  have ha₀ : 0 < a := by positivity
  have hs_pos : 0 < sStarStar a := lt_of_lt_of_le (sStar_pos a) (sStar_le_sStarStar ha₀ ha₁)
  rw [Metric.mem_ball, dist_eq_norm] at hy_ball
  set θ := (‖y - x₀‖ / η) / sStarStar a
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_lt_one : θ < 1 := by dsimp [θ]; rwa [div_lt_one hs_pos, div_lt_iff₀ hη]
  have hbound : ∀ n : ℕ,
      ‖y - banachNewtonIter F x₀ n‖ ≤ (θ ^ (2 ^ n) * (sStarStar a - newtonSeqS a n)) * η :=
    fun n ↦ (div_le_iff₀ hη).mp <|
      norm_root_sub_banachNewtonIter_le hF hF' hinv₀ hK₂ hB hη ha₁ hF'' hB₀ hη₀ hy_root n
  have hθ_tend : Tendsto (fun n : ℕ ↦ θ ^ (2 ^ n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nonneg hθ_lt_one).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hs_tend := (tendsto_const_nhds (x := sStarStar a)).sub (tendsto_newtonSeqS ha₀.le ha₁)
  have hnorm_zero : Tendsto (fun n ↦ ‖y - banachNewtonIter F x₀ n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by simpa using (hθ_tend.mul hs_tend).mul_const η)
  have hy_tend : Tendsto (banachNewtonIter F x₀) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simpa [norm_sub_rev] using hnorm_zero
  exact tendsto_nhds_unique hy_tend hxStar

/-- When `K₂ * B * η < 1 / 2`, the Newton limit `xStar` lies strictly inside the open uniqueness
ball `Metric.ball x₀ (sStarStar (K₂ * B * η) * η)`, so `F` has a unique root in that open ball. -/
theorem newton_kantorovich_existsUnique_ball_of_lt_half {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha₁ : K₂ * B * η < 1 / 2)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η) :
    ∃! y : E, y ∈ Metric.ball x₀ (sStarStar (K₂ * B * η) * η) ∧ F y = 0 := by
  set a := K₂ * B * η
  have ha₀ : 0 < a := by positivity
  obtain ⟨xStar, hxStar, hroot, hx0, _⟩ :=
    newton_kantorovich_global hF hF' hinv₀ hK₂ hB hη ha₁.le hF'' hB₀ hη₀
  have hlt_s : sStar a < sStarStar a := (sStar_lt_sStarStar_iff ha₀ ha₁.le).mpr ha₁
  have hx_ball : xStar ∈ Metric.ball x₀ (sStarStar a * η) := by
    rw [Metric.mem_ball, dist_eq_norm]; exact hx0.trans_lt (mul_lt_mul_of_pos_right hlt_s hη)
  exact ⟨xStar, ⟨hx_ball, hroot⟩, fun y ⟨hy_ball, hy_root⟩ ↦
    newton_kantorovich_unique_ball hF hF' hinv₀ hK₂ hB hη ha₁.le hF'' hB₀ hη₀
      hxStar hy_ball hy_root⟩

/-- At the double-root boundary `K₂ * B * η = 1 / 2`, root uniqueness extends to the **closed**
ball `Metric.closedBall x₀ (sStarStar (K₂ * B * η) * η)`. -/
theorem newton_kantorovich_unique_closedBall_of_eq_half {F : E → V} {x₀ xStar : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha_eq : K₂ * B * η = 1 / 2)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η)
    (hxStar : Tendsto (banachNewtonIter F x₀) atTop (𝓝 xStar))
    {y : E} (hy_ball : y ∈ Metric.closedBall x₀ (sStarStar (K₂ * B * η) * η))
    (hy_root : F y = 0) : y = xStar := by
  set a := K₂ * B * η
  have ha₀ : 0 < a := by positivity
  have ha₁ : a ≤ 1 / 2 := ha_eq.le
  have hs_pos : 0 < sStarStar a := lt_of_lt_of_le (sStar_pos a) (sStar_le_sStarStar ha₀ ha₁)
  rw [Metric.mem_closedBall, dist_eq_norm] at hy_ball
  set θ := (‖y - x₀‖ / η) / sStarStar a
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_le_one : θ ≤ 1 := by dsimp [θ]; rwa [div_le_one hs_pos, div_le_iff₀ hη]
  have hs_eq : sStarStar a = sStar a := by rw [ha_eq, sStarStar_half, sStar_half]
  have hbound : ∀ n : ℕ,
      ‖y - banachNewtonIter F x₀ n‖ ≤ (sStar a - newtonSeqS a n) * η := fun n ↦ by
    have hstep := norm_root_sub_banachNewtonIter_le hF hF' hinv₀ hK₂ hB hη ha₁ hF'' hB₀ hη₀
      hy_root n
    have hsub_nonneg : 0 ≤ sStar a - newtonSeqS a n := by
      rw [← quadNewtonIter_eq_newtonSeqS ha₀.le ha₁ n]
      exact sub_nonneg.mpr (quadNewtonIter_le_sStar ha₀.le ha₁ n)
    rw [← div_le_iff₀ hη, ← hs_eq]
    exact hstep.trans (mul_le_of_le_one_left (by rwa [hs_eq]) (pow_le_one₀ hθ_nonneg hθ_le_one))
  have hrhs_zero : Tendsto (fun n : ℕ ↦ (sStar a - newtonSeqS a n) * η) atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := sStar a)).sub (tendsto_newtonSeqS ha₀.le ha₁)
    simpa using hsub.mul_const η
  have hnorm_zero : Tendsto (fun n ↦ ‖y - banachNewtonIter F x₀ n‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs_zero
  have hy_tend : Tendsto (banachNewtonIter F x₀) atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]; simpa [norm_sub_rev] using hnorm_zero
  exact tendsto_nhds_unique hy_tend hxStar

private lemma adimQuad_fderiv_props (a : ℝ) :
    Differentiable ℝ (fderiv ℝ (adimQuad a)) ∧
      IsInvertibleCLM (fderiv ℝ (adimQuad a) 0) ∧
      (∀ x : ℝ, ‖fderiv ℝ (fderiv ℝ (adimQuad a)) x‖ = |a|) ∧
      clmInv (fderiv ℝ (adimQuad a) 0) = -ContinuousLinearMap.id ℝ ℝ := by
  have hf' : fderiv ℝ (adimQuad a) = fun z : ℝ ↦ (a * z - 1) • ContinuousLinearMap.id ℝ ℝ := by
    ext z : 1; rw [fderiv_real_eq_smul_id, deriv_adimQuad]
  have hdiff' : Differentiable ℝ (fderiv ℝ (adimQuad a)) := by
    rw [hf']
    exact (((differentiable_id.const_mul a).sub_const 1).smul_const (ContinuousLinearMap.id ℝ ℝ))
  have hinv₀ : IsInvertibleCLM (fderiv ℝ (adimQuad a) 0) :=
    isInvertibleCLM_fderiv_real (by rw [deriv_adimQuad_zero]; norm_num)
  have hclm₀ : clmInv (fderiv ℝ (adimQuad a) 0) = -ContinuousLinearMap.id ℝ ℝ := by
    rw [fderiv_real_eq_smul_id, deriv_adimQuad_zero, clmInv_smul_id_real]; ext; simp
  refine ⟨hdiff', hinv₀, fun x ↦ ?_, hclm₀⟩
  have hd : HasDerivAt (fun z : ℝ ↦ (a * z - 1) • ContinuousLinearMap.id ℝ ℝ)
      (a • ContinuousLinearMap.id ℝ ℝ) x := by
    have hd1 : HasDerivAt (fun z : ℝ ↦ a * z - 1) a x := by
      simpa using ((hasDerivAt_id x).const_mul a).sub_const 1
    exact hd1.smul_const (ContinuousLinearMap.id ℝ ℝ)
  rw [hf', ← toSpanSingleton_deriv, hd.deriv, ContinuousLinearMap.norm_toSpanSingleton,
    norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

/-- **Boundary witness 1 for uniqueness ball**: for `0 < a < 1 / 2`, `adimQuad a` on `E = V = ℝ`
with `x₀ = 0`, `B = 1`, `η = 1`, `K₂ = a` satisfies every hypothesis of `newton_kantorovich_global`,
yet the **closed** ball `Metric.closedBall 0 (sStarStar a * 1)` contains two distinct roots
`sStar a ≠ sStarStar a`. -/
theorem adimQuad_two_roots_in_closedBall_of_lt_half {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1 / 2) :
    Differentiable ℝ (adimQuad a) ∧
      Differentiable ℝ (fderiv ℝ (adimQuad a)) ∧
      IsInvertibleCLM (fderiv ℝ (adimQuad a) 0) ∧
      (∀ x : ℝ, ‖fderiv ℝ (fderiv ℝ (adimQuad a)) x‖ ≤ a) ∧
      ‖clmInv (fderiv ℝ (adimQuad a) 0)‖ ≤ 1 ∧
      ‖clmInv (fderiv ℝ (adimQuad a) 0) (adimQuad a 0)‖ ≤ 1 ∧
      sStar a ∈ Metric.closedBall (0 : ℝ) (sStarStar a * 1) ∧
      sStarStar a ∈ Metric.closedBall (0 : ℝ) (sStarStar a * 1) ∧
      adimQuad a (sStar a) = 0 ∧
      adimQuad a (sStarStar a) = 0 ∧
      sStar a ≠ sStarStar a := by
  rcases adimQuad_fderiv_props a with ⟨hdiff', hinv₀, hnorm2, hclm₀⟩
  have hs_pos : 0 < sStarStar a := lt_of_lt_of_le (sStar_pos a) (sStar_le_sStarStar ha₀ ha₁.le)
  refine ⟨differentiable_adimQuad a, hdiff', hinv₀,
    fun x ↦ by rw [hnorm2, abs_of_pos ha₀],
    by rw [hclm₀, norm_neg, ContinuousLinearMap.norm_id],
    by rw [hclm₀]; simp [adimQuad_zero], ?_, ?_,
    adimQuad_sStar ha₁.le, adimQuad_sStarStar ha₀ ha₁.le,
    ((sStar_lt_sStarStar_iff ha₀ ha₁.le).mpr ha₁).ne⟩
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (sStar_pos a).le, mul_one]
    exact sStar_le_sStarStar ha₀ ha₁.le
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg hs_pos.le, mul_one]

/-- **Boundary witness 2 for uniqueness ball**: at `a = 1 / 2`, `adimQuad (1 / 2)` on `E = V = ℝ`
with `x₀ = 0`, `B = 1`, `η = 1`, `K₂ = 1 / 2` satisfies every hypothesis of
`newton_kantorovich_global`, yet the **open** ball `Metric.ball 0 (sStarStar (1 / 2) * 1)` contains
**zero** roots because the unique double root `2` lies on the boundary of the ball. -/
theorem adimQuad_half_no_root_in_open_ball :
    Differentiable ℝ (adimQuad (1 / 2)) ∧
      Differentiable ℝ (fderiv ℝ (adimQuad (1 / 2))) ∧
      IsInvertibleCLM (fderiv ℝ (adimQuad (1 / 2)) 0) ∧
      (∀ x : ℝ, ‖fderiv ℝ (fderiv ℝ (adimQuad (1 / 2))) x‖ ≤ 1 / 2) ∧
      ‖clmInv (fderiv ℝ (adimQuad (1 / 2)) 0)‖ ≤ 1 ∧
      ‖clmInv (fderiv ℝ (adimQuad (1 / 2)) 0) (adimQuad (1 / 2) 0)‖ ≤ 1 ∧
      sStarStar (1 / 2) * 1 = 2 ∧
      (∀ y ∈ Metric.ball (0 : ℝ) (sStarStar (1 / 2) * 1), adimQuad (1 / 2) y ≠ 0) := by
  rcases adimQuad_fderiv_props (1 / 2) with ⟨hdiff', hinv₀, hnorm2, hclm₀⟩
  refine ⟨differentiable_adimQuad (1 / 2), hdiff', hinv₀,
    fun x ↦ by rw [hnorm2]; norm_num,
    by rw [hclm₀, norm_neg, ContinuousLinearMap.norm_id],
    by rw [hclm₀]; simp [adimQuad_zero], by rw [sStarStar_half, mul_one], ?_⟩
  intro y hy hroot
  rw [sStarStar_half, mul_one, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
  have hy_lt : y < 2 := (abs_lt.mp hy).2
  linarith [adimQuad_pos_of_lt_sStar (a := 1 / 2) (by norm_num) (le_refl _) (by rwa [sStar_half])]

/-- **Second adimensional Q-order of Newton's method for simple roots (`K₂ * B * η < 1 / 2`)**. -/
theorem hasAQOrderAtLeast_banachNewtonIter_two {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha₁ : K₂ * B * η < 1 / 2)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η) :
    HasAQOrderAtLeast (banachNewtonIter F x₀) 2 := by
  set a := K₂ * B * η
  have ha₀ : 0 < a := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 - 2 * a) := Real.sqrt_pos.mpr (by linarith)
  let K : ℝ := a / (2 * Real.sqrt (1 - 2 * a))
  have hd_tend : Tendsto (newtonSeqD a) atTop (𝓝 0) :=
    (hasSum_newtonSeqD ha₀.le ha₁.le).summable.tendsto_atTop_zero
  have hdQ : HasQOrderAtLeast (newtonSeqD a) 0 2 := by
    rw [hasQOrderAtLeast_iff]
    refine ⟨by norm_num, hd_tend, K, by dsimp [K]; positivity, by norm_num,
      Eventually.of_forall fun n ↦ ?_⟩
    rw [sub_zero, sub_zero, Real.norm_of_nonneg (newtonSeqD_nonneg ha₀.le ha₁.le (n + 1)),
      Real.norm_of_nonneg (newtonSeqD_nonneg ha₀.le ha₁.le n), Real.rpow_two]
    exact newtonSeqD_succ_le_quadratic ha₀ ha₁ n
  rw [hasAQOrderAtLeast_iff]
  exact ⟨newtonSeqD a, η, hη, newtonSeqD_nonneg ha₀.le ha₁.le, hdQ, fun n ↦
    (newton_kantorovich_bounds hF hF' hinv₀ hK₂ hB hη ha₁.le hF'' hB₀ hη₀ n).2.2.2.1⟩

/-- **Second adimensional R-order of Newton's method for simple roots (`K₂ * B * η < 1 / 2`)**. -/
theorem hasAROrderAtLeast_banachNewtonIter_two {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha₁ : K₂ * B * η < 1 / 2)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η) :
    HasAROrderAtLeast (banachNewtonIter F x₀) 2 :=
  (hasAQOrderAtLeast_banachNewtonIter_two hF hF' hinv₀ hK₂ hB hη ha₁ hF'' hB₀ hη₀).hasAROrderAtLeast

/-- **First adimensional Q-order of Newton's method at the boundary `K₂ * B * η = 1 / 2`**. -/
theorem hasAQOrderAtLeast_banachNewtonIter_one_of_eq_half {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha_eq : K₂ * B * η = 1 / 2)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η) :
    HasAQOrderAtLeast (banachNewtonIter F x₀) 1 := by
  have hd_tend : Tendsto (newtonSeqD (1 / 2)) atTop (𝓝 0) :=
    (hasSum_newtonSeqD (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_refl _)).summable.tendsto_atTop_zero
  have hdQ : HasQOrderAtLeast (newtonSeqD (1 / 2)) 0 1 := by
    rw [hasQOrderAtLeast_iff]
    refine ⟨le_refl 1, hd_tend, 1 / 2, by norm_num, fun _ ↦ by norm_num,
      Eventually.of_forall fun n ↦ ?_⟩
    rw [newtonSeqD_half, newtonSeqD_half, sub_zero, sub_zero, Real.rpow_one,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_succ']
  rw [hasAQOrderAtLeast_iff]
  refine ⟨newtonSeqD (1 / 2), η, hη, newtonSeqD_nonneg (by norm_num) (le_refl _), hdQ, fun n ↦ ?_⟩
  have hb := (newton_kantorovich_bounds hF hF' hinv₀ hK₂ hB hη ha_eq.le hF'' hB₀ hη₀ n).2.2.2.1
  rwa [ha_eq] at hb

/-- **First adimensional R-order of Newton's method at the boundary `K₂ * B * η = 1 / 2`**. -/
theorem hasAROrderAtLeast_banachNewtonIter_one_of_eq_half {F : E → V} {x₀ : E} {K₂ B η : ℝ}
    (hF : Differentiable ℝ F) (hF' : Differentiable ℝ (fderiv ℝ F))
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha_eq : K₂ * B * η = 1 / 2)
    (hF'' : ∀ x : E, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η) :
    HasAROrderAtLeast (banachNewtonIter F x₀) 1 :=
  (hasAQOrderAtLeast_banachNewtonIter_one_of_eq_half
    hF hF' hinv₀ hK₂ hB hη ha_eq hF'' hB₀ hη₀).hasAROrderAtLeast

/-- **Local semilocal Newton--Kantorovich theorem on an open neighborhood `U ⊆ E`**:
when `Metric.closedBall x₀ (sStar (K₂ * B * η) * η) ⊆ U` and `F` is twice differentiable on `U`
with `‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂` on `U` and `K₂ * B * η ≤ 1 / 2`, every iterate
`banachNewtonIter F x₀ n` stays inside `Metric.closedBall x₀ (sStar (K₂ * B * η) * η) ⊆ U` and
converges to a root `xStar ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η)` of `F`. -/
theorem newton_kantorovich_local {F : E → V} {U : Set E} {x₀ : E} {K₂ B η : ℝ}
    (hU_open : IsOpen U)
    (hball_sub : Metric.closedBall x₀ (sStar (K₂ * B * η) * η) ⊆ U)
    (hF : DifferentiableOn ℝ F U) (hF' : DifferentiableOn ℝ (fderiv ℝ F) U)
    (hinv₀ : IsInvertibleCLM (fderiv ℝ F x₀))
    (hK₂ : 0 < K₂) (hB : 0 < B) (hη : 0 < η) (ha₁ : K₂ * B * η ≤ 1 / 2)
    (hF'' : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂)
    (hB₀ : ‖clmInv (fderiv ℝ F x₀)‖ ≤ B)
    (hη₀ : ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η) :
    (∀ n : ℕ, banachNewtonIter F x₀ n ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η)) ∧
      (∀ n : ℕ, banachNewtonIter F x₀ n ∈ U) ∧
      ∃ xStar ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η),
        Tendsto (banachNewtonIter F x₀) atTop (𝓝 xStar) ∧
        F xStar = 0 ∧
        (∀ n : ℕ, ‖xStar - banachNewtonIter F x₀ n‖ ≤
          (sStar (K₂ * B * η) - ∑ k ∈ Finset.range n, newtonSeqD (K₂ * B * η) k) * η) := by
  have hF_ball : ∀ x ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η), DifferentiableAt ℝ F x :=
    fun x hx ↦ (hF x (hball_sub hx)).differentiableAt (hU_open.mem_nhds (hball_sub hx))
  have hF'_ball : ∀ x ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η),
      DifferentiableAt ℝ (fderiv ℝ F) x :=
    fun x hx ↦ (hF' x (hball_sub hx)).differentiableAt (hU_open.mem_nhds (hball_sub hx))
  have hF''_ball : ∀ x ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η),
      ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂ := fun x hx ↦ hF'' x (hball_sub hx)
  have hmem : ∀ n : ℕ, banachNewtonIter F x₀ n ∈ Metric.closedBall x₀ (sStar (K₂ * B * η) * η) :=
    fun n ↦ (newton_kantorovich_bounds_closedBall
      hF_ball hF'_ball hinv₀ hK₂ hB hη ha₁ hF''_ball hB₀ hη₀ n).1
  obtain ⟨xStar, hxStar, hxStar_ball, hroot, _, herr⟩ :=
    newton_kantorovich_tendsto_closedBall hF_ball hF'_ball hinv₀ hK₂ hB hη ha₁ hF''_ball hB₀ hη₀
  exact ⟨hmem, fun n ↦ hball_sub (hmem n), xStar, hxStar_ball, hxStar, hroot, herr⟩

/-- **Counterexample when the closed ball `closedBall x₀ (sStar a * η)` is not contained in `U`**:
the cubic polynomial `F(x) = -1 + x - (1 / 2) * x ^ 3` on `E = V = ℝ`, with open neighborhood
`U = Metric.ball 0 (1 / 12)`, `x₀ = 0 ∈ U`, `K₂ = 1 / 4`, `B = 1`, `η = 1`
(`K₂ * B * η = 1 / 4 ≤ 1 / 2`), satisfies all hypotheses of the local Kantorovich statement on `U`,
yet `banachNewtonIter F 0` alternates periodically `0, 1, 0, 1, ...` and never converges. -/
theorem exists_local_kantorovich_unbounded_domain_counterexample :
    ∃ (F : ℝ → ℝ) (U : Set ℝ) (x₀ K₂ B η : ℝ),
      IsOpen U ∧ x₀ ∈ U ∧
      Differentiable ℝ F ∧ Differentiable ℝ (fderiv ℝ F) ∧
      IsInvertibleCLM (fderiv ℝ F x₀) ∧
      0 < K₂ ∧ 0 < B ∧ 0 < η ∧ K₂ * B * η ≤ 1 / 2 ∧
      (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ K₂) ∧
      ‖clmInv (fderiv ℝ F x₀)‖ ≤ B ∧
      ‖clmInv (fderiv ℝ F x₀) (F x₀)‖ ≤ η ∧
      (∀ k : ℕ, banachNewtonIter F x₀ (2 * k) = 0 ∧
        banachNewtonIter F x₀ (2 * k + 1) = 1) ∧
      ¬ ∃ z : ℝ, Tendsto (banachNewtonIter F x₀) atTop (𝓝 z) := by
  let F : ℝ → ℝ := fun x ↦ -1 + x - (1 / 2 : ℝ) * x ^ 3
  let U : Set ℝ := Metric.ball (0 : ℝ) (1 / 12)
  have hF_hasDeriv : ∀ x : ℝ, HasDerivAt F (1 - (3 / 2 : ℝ) * x ^ 2) x := fun x ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ -1 + z) 1 x := by simpa using (hasDerivAt_id x).const_add (-1)
    have h2 : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 3) ((1 / 2 : ℝ) * (3 * x ^ 2)) x := by
      simpa using (hasDerivAt_pow 3 x).const_mul (1 / 2 : ℝ)
    convert h1.sub h2 using 1; ring
  have hF_deriv : ∀ x : ℝ, deriv F x = 1 - (3 / 2 : ℝ) * x ^ 2 := fun x ↦ (hF_hasDeriv x).deriv
  have hfderiv_eq : fderiv ℝ F =
      fun x : ℝ ↦ (1 - (3 / 2 : ℝ) * x ^ 2) • ContinuousLinearMap.id ℝ ℝ := by
    ext x : 1; rw [fderiv_real_eq_smul_id, hF_deriv]
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ F) := by
    rw [hfderiv_eq]
    exact ((differentiable_const 1).sub
      ((differentiable_pow 2).const_mul (3 / 2 : ℝ))).smul_const (ContinuousLinearMap.id ℝ ℝ)
  have hfderiv2 : ∀ x : ℝ,
      fderiv ℝ (fderiv ℝ F) x =
        ContinuousLinearMap.toSpanSingleton ℝ ((-3 * x) • ContinuousLinearMap.id ℝ ℝ) := fun x ↦ by
    have hd1 : HasDerivAt (fun z : ℝ ↦ 1 - (3 / 2 : ℝ) * z ^ 2) (-3 * x) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (3 / 2 : ℝ)).const_sub 1 using 1; ring
    rw [hfderiv_eq, ← toSpanSingleton_deriv, (hd1.smul_const (ContinuousLinearMap.id ℝ ℝ)).deriv]
  have hinv₀ : IsInvertibleCLM (fderiv ℝ F 0) :=
    isInvertibleCLM_fderiv_real (by rw [hF_deriv]; norm_num)
  have hclm₀ : clmInv (fderiv ℝ F 0) = ContinuousLinearMap.id ℝ ℝ := by
    rw [fderiv_real_eq_smul_id, hF_deriv, clmInv_smul_id_real]; ext; norm_num
  have hstep0 : banachNewtonStep F 0 = 1 := by
    rw [banachNewtonStep_eq_scalarNewtonStep, scalarNewtonStep_apply, hF_deriv]; dsimp [F]; norm_num
  have hstep1 : banachNewtonStep F 1 = 0 := by
    rw [banachNewtonStep_eq_scalarNewtonStep, scalarNewtonStep_apply, hF_deriv]; dsimp [F]; norm_num
  have hcycle : ∀ k : ℕ,
      banachNewtonIter F 0 (2 * k) = 0 ∧ banachNewtonIter F 0 (2 * k + 1) = 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨by simp, by simpa using hstep0⟩
    | succ k ih =>
      have heven : banachNewtonIter F 0 (2 * (k + 1)) = 0 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, banachNewtonIter_succ, ih.2, hstep1]
      exact ⟨heven, by rw [banachNewtonIter_succ, heven, hstep0]⟩
  refine ⟨F, U, 0, 1 / 4, 1, 1, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num),
    fun x ↦ (hF_hasDeriv x).differentiableAt, hfderiv_diff, hinv₀,
    by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, by rw [hclm₀, ContinuousLinearMap.norm_id],
    by rw [hclm₀]; dsimp [F]; norm_num, hcycle, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    rw [hfderiv2, ContinuousLinearMap.norm_toSpanSingleton, norm_smul,
      ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_mul,
      show |(-3 : ℝ)| = 3 by norm_num]
    linarith
  · rintro ⟨z, hz⟩
    have hz0 : Tendsto (fun k : ℕ ↦ banachNewtonIter F 0 (2 * k)) atTop (𝓝 z) :=
      hz.comp (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k by omega) tendsto_id)
    have hz1 : Tendsto (fun k : ℕ ↦ banachNewtonIter F 0 (2 * k + 1)) atTop (𝓝 z) :=
      hz.comp (tendsto_atTop_mono (fun k : ℕ ↦ show k ≤ 2 * k + 1 by omega) tendsto_id)
    simp only [(hcycle _).1, (hcycle _).2] at hz0 hz1
    have h01 : (0 : ℝ) = 1 :=
      (tendsto_nhds_unique hz0 tendsto_const_nhds).symm.trans
        (tendsto_nhds_unique hz1 tendsto_const_nhds)
    norm_num at h01

end KantorovichConvergence

/-! ### 5. Banach Divided Differences and the Integral Divided Difference Operator -/

section DividedDifferences

/-- Divided difference interpolation condition in topological real vector spaces:
a continuous linear operator `H : E →L[ℝ] V` is a divided difference of `F : E → V` with nodes
`x, y ∈ E` if `H (x - y) = F x - F y`. -/
def IsDividedDiff {E V : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (F : E → V) (x y : E) (H : E →L[ℝ] V) : Prop :=
  H (x - y) = F x - F y

theorem isDividedDiff_def {E V : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (F : E → V) (x y : E) (H : E →L[ℝ] V) :
    IsDividedDiff F x y H = (H (x - y) = F x - F y) := rfl

@[simp, grind =]
theorem isDividedDiff_iff {E V : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {F : E → V} {x y : E} {H : E →L[ℝ] V} :
    IsDividedDiff F x y H ↔ H (x - y) = F x - F y := Iff.rfl

/-- Symmetry of the divided-difference interpolation relation `IsDividedDiff F x y H`. -/
theorem isDividedDiff_symm {E V : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {F : E → V} {x y : E} {H : E →L[ℝ] V} (h : IsDividedDiff F x y H) :
    IsDividedDiff F y x H := by
  rw [isDividedDiff_iff] at h ⊢
  calc H (y - x) = -H (x - y) := by rw [← map_neg, neg_sub]
    _ = -(F x - F y) := by rw [h]
    _ = F y - F x := neg_sub (F x) (F y)

/-- At coincident nodes `x = y`, every continuous linear operator satisfies
`IsDividedDiff F x x`. -/
theorem isDividedDiff_self {E V : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (F : E → V) (x : E) (H : E →L[ℝ] V) : IsDividedDiff F x x H := by simp [IsDividedDiff]

/-- Integral divided difference operator
`integralDividedDiff F x y = ∫ θ in (0 : ℝ)..1, fderiv ℝ F (x + θ • (y - x))`. -/
noncomputable def integralDividedDiff {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E → V) (x y : E) : E →L[ℝ] V :=
  ∫ θ in (0 : ℝ)..1, fderiv ℝ F (x + θ • (y - x))

theorem integralDividedDiff_def {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E → V) (x y : E) :
    integralDividedDiff F x y = ∫ θ in (0 : ℝ)..1, fderiv ℝ F (x + θ • (y - x)) := rfl

section NormedDividedDiffBasic

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pointwise evaluation `(integralDividedDiff F x y) v = ∫ θ in 0..1, fderiv ℝ F (...) v` when
`fderiv ℝ F` is continuous. -/
theorem integralDividedDiff_apply {F : E → V} (hF' : Continuous (fderiv ℝ F)) (x y v : E) :
    (integralDividedDiff F x y) v = ∫ θ in (0 : ℝ)..1, fderiv ℝ F (x + θ • (y - x)) v := by
  have hcont : Continuous (fun θ : ℝ ↦ fderiv ℝ F (x + θ • (y - x))) :=
    hF'.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable 0 1) v

/-- Symmetry `integralDividedDiff F x y = integralDividedDiff F y x` via `θ ↦ 1 - θ`. -/
theorem integralDividedDiff_symm (F : E → V) (x y : E) :
    integralDividedDiff F x y = integralDividedDiff F y x := by
  rw [integralDividedDiff_def, integralDividedDiff_def]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ fderiv ℝ F (x + θ • (y - x))) 1 (a := 0) (b := 1)
  rw [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1; simp [sub_smul, smul_sub]; abel

/-- **Sharp Potra--Pták `(K₂ / 2)`-Lipschitz bound for `integralDividedDiff`**:
if `fderiv ℝ F` is differentiable with `‖fderiv ℝ (fderiv ℝ F) ξ‖ ≤ K₂` (`0 ≤ K₂`), then
`‖integralDividedDiff F u v - integralDividedDiff F w z‖ ≤ (K₂ / 2) * (‖u - w‖ + ‖v - z‖)`. -/
theorem norm_integralDividedDiff_sub_le {F : E → V} {K₂ : ℝ}
    (hF' : Differentiable ℝ (fderiv ℝ F)) (hK₂_nonneg : 0 ≤ K₂)
    (hK₂ : ∀ ξ : E, ‖fderiv ℝ (fderiv ℝ F) ξ‖ ≤ K₂) (u v w z : E) :
    ‖integralDividedDiff F u v - integralDividedDiff F w z‖ ≤
      (K₂ / 2) * (‖u - w‖ + ‖v - z‖) := by
  have hu_int : IntervalIntegrable (fun θ : ℝ ↦ fderiv ℝ F (u + θ • (v - u))) volume 0 1 :=
    (hF'.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 1
  have hw_int : IntervalIntegrable (fun θ : ℝ ↦ fderiv ℝ F (w + θ • (z - w))) volume 0 1 :=
    (hF'.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 1
  rw [integralDividedDiff_def, integralDividedDiff_def,
    ← intervalIntegral.integral_sub hu_int hw_int]
  let g : ℝ → ℝ := fun θ ↦ K₂ * ((1 - θ) * ‖u - w‖ + θ * ‖v - z‖)
  have hg_cont : Continuous g := by fun_prop
  have hpoint : ∀ θ ∈ Ioc (0 : ℝ) 1,
      ‖fderiv ℝ F (u + θ • (v - u)) - fderiv ℝ F (w + θ • (z - w))‖ ≤ g θ := fun θ hθ ↦ by
    have hseg : (u + θ • (v - u)) - (w + θ • (z - w)) = (1 - θ) • (u - w) + θ • (v - z) := by
      simp [sub_smul, smul_sub]; abel
    have hseg_norm :
        ‖(u + θ • (v - u)) - (w + θ • (z - w))‖ ≤ (1 - θ) * ‖u - w‖ + θ * ‖v - z‖ := by
      rw [hseg]
      exact (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2),
          Real.norm_of_nonneg hθ.1.le])
    exact (norm_fderiv_sub_le_of_norm_fderiv_le hF' hK₂ _ _).trans
      (mul_le_mul_of_nonneg_left hseg_norm hK₂_nonneg)
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (Eventually.of_forall hpoint) (hg_cont.intervalIntegrable 0 1)
  let G : ℝ → ℝ := fun θ ↦ K₂ * ((θ - θ ^ 2 / 2) * ‖u - w‖ + (θ ^ 2 / 2) * ‖v - z‖)
  have hG_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g θ) θ := fun θ _ ↦ by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) θ θ := by
      convert (hasDerivAt_pow 2 θ).div_const 2 using 1; ring
    exact ((((hasDerivAt_id θ).sub hpow).mul_const ‖u - w‖).add
      (hpow.mul_const ‖v - z‖)).const_mul K₂
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (hg_cont.intervalIntegrable 0 1)
  have hG_val : G 1 - G 0 = (K₂ / 2) * (‖u - w‖ + ‖v - z‖) := by dsimp [G]; ring
  linarith

end NormedDividedDiffBasic

section CompleteCodomainDividedDiff

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Diagonal evaluation `integralDividedDiff F x x = fderiv ℝ F x`. -/
@[simp, grind =]
theorem integralDividedDiff_self (F : E → V) (x : E) :
    integralDividedDiff F x x = fderiv ℝ F x := by
  simp [integralDividedDiff_def, intervalIntegral.integral_const]

/-- **Fundamental theorem of calculus for `integralDividedDiff`**: if `F` is differentiable with
continuous derivative `fderiv ℝ F`, then `integralDividedDiff F x y` is a genuine divided
difference of `F` with nodes `x, y`. -/
theorem isDividedDiff_integralDividedDiff {F : E → V}
    (hF : Differentiable ℝ F) (hF' : Continuous (fderiv ℝ F)) (x y : E) :
    IsDividedDiff F x y (integralDividedDiff F x y) := by
  rw [isDividedDiff_iff]
  have happ := integralDividedDiff_apply hF' x y (y - x)
  let γ : ℝ → E := fun θ ↦ x + θ • (y - x)
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (y - x) θ := fun θ ↦ by
    have h1 := (hasDerivAt_id θ).smul_const (y - x); rw [one_smul] at h1; exact h1.const_add x
  have hcomp_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ F (γ s)) (fderiv ℝ F (γ θ) (y - x)) θ :=
    fun θ _ ↦ (hF (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ_deriv θ)
  have hcont_app : Continuous (fun θ : ℝ ↦ fderiv ℝ F (γ θ) (y - x)) :=
    (ContinuousLinearMap.apply ℝ V (y - x)).continuous.comp
      (hF'.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
    (hcont_app.intervalIntegrable 0 1)
  simp only [γ, one_smul, zero_smul, add_zero, add_sub_cancel] at hftc
  calc (integralDividedDiff F x y) (x - y)
      = -(integralDividedDiff F x y) (y - x) := by rw [← map_neg, neg_sub]
    _ = -(F y - F x) := by rw [happ, hftc]
    _ = F x - F y := neg_sub (F y) (F x)

/-- **Sharp `(K₂ / 2)` derivative approximation bound for `integralDividedDiff`**:
`‖integralDividedDiff F x y - fderiv ℝ F x‖ ≤ (K₂ / 2) * ‖x - y‖`. -/
theorem norm_integralDividedDiff_sub_fderiv_le {F : E → V} {K₂ : ℝ}
    (hF' : Differentiable ℝ (fderiv ℝ F)) (hK₂_nonneg : 0 ≤ K₂)
    (hK₂ : ∀ ξ : E, ‖fderiv ℝ (fderiv ℝ F) ξ‖ ≤ K₂) (x y : E) :
    ‖integralDividedDiff F x y - fderiv ℝ F x‖ ≤ (K₂ / 2) * ‖x - y‖ := by
  have h := norm_integralDividedDiff_sub_le hF' hK₂_nonneg hK₂ x y x x
  rw [integralDividedDiff_self, sub_self, norm_zero, zero_add, norm_sub_rev y x] at h
  exact h

/-- Un-halved corollary `‖integralDividedDiff F x y - fderiv ℝ F x‖ ≤ K₂ * ‖x - y‖`. -/
theorem norm_integralDividedDiff_sub_fderiv_le_mul {F : E → V} {K₂ : ℝ}
    (hF' : Differentiable ℝ (fderiv ℝ F)) (hK₂_nonneg : 0 ≤ K₂)
    (hK₂ : ∀ ξ : E, ‖fderiv ℝ (fderiv ℝ F) ξ‖ ≤ K₂) (x y : E) :
    ‖integralDividedDiff F x y - fderiv ℝ F x‖ ≤ K₂ * ‖x - y‖ :=
  (norm_integralDividedDiff_sub_fderiv_le hF' hK₂_nonneg hK₂ x y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end CompleteCodomainDividedDiff

/-- Scalar bridge on `ℝ`: if `f` is differentiable with continuous derivative `deriv f`, then
`(integralDividedDiff f x y) 1 = scalarDividedDiff f x y`. -/
theorem integralDividedDiff_apply_one_eq_scalarDividedDiff {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Continuous (deriv f)) (x y : ℝ) :
    (integralDividedDiff f x y) 1 = scalarDividedDiff f x y := by
  by_cases hxy : x = y
  · subst hxy; simp [integralDividedDiff_self, scalarDividedDiff_self]
  · have hF'_cont : Continuous (fderiv ℝ f) := by
      rw [funext fun z ↦ fderiv_real_eq_smul_id f z]; exact hf'.smul continuous_const
    have hdiv := (isDividedDiff_iff.mp (isDividedDiff_integralDividedDiff hf hF'_cont x y))
    have hmul : (integralDividedDiff f x y) (x - y) = (x - y) * (integralDividedDiff f x y) 1 := by
      conv_lhs => rw [show x - y = (x - y) • (1 : ℝ) by simp]
      rw [map_smul, smul_eq_mul]
    rw [scalarDividedDiff_of_ne f hxy, eq_div_iff (sub_ne_zero.mpr (Ne.symm hxy))]
    linarith

/-- Scalar bridge on `ℝ` at an arbitrary displacement `v : ℝ`:
`(integralDividedDiff f x y) v = scalarDividedDiff f x y * v`. -/
theorem integralDividedDiff_real_apply {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Continuous (deriv f)) (x y v : ℝ) :
    (integralDividedDiff f x y) v = scalarDividedDiff f x y * v := by
  conv_lhs => rw [show v = v • (1 : ℝ) by simp]
  rw [map_smul, integralDividedDiff_apply_one_eq_scalarDividedDiff hf hf', smul_eq_mul, mul_comm]

/-- **Planar counterexample for unconstrained algebraic divided differences in dimension `≥ 2`**:
on `EuclideanSpace ℝ (Fin 2)` with `G y = -y` and `y₀ = !₂[1, 0]` (`‖G y₀‖ = 1`,
`fderiv ℝ G y₀ = -id`, `fderiv ℝ (fderiv ℝ G) = 0`), the rank-1 operator `H u = !₂[-u 0, 0]`
satisfies `IsDividedDiff G y₀ (y₀ + G y₀) H`, yet `H` is not invertible (`¬ IsInvertibleCLM H`)
and `‖H - fderiv ℝ G y₀‖ = 1 > a * ‖y₀ - (y₀ + G y₀)‖` for every `0 ≤ a ≤ 1 / 2`. -/
theorem exists_isDividedDiff_norm_sub_gt_and_not_invertible {a : ℝ}
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1 / 2) :
    ∃ (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (y₀ : EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      Differentiable ℝ G ∧
      Differentiable ℝ (fderiv ℝ G) ∧
      ‖G y₀‖ = 1 ∧
      fderiv ℝ G y₀ = -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (fderiv ℝ G) ξ‖ ≤ a) ∧
      IsDividedDiff G y₀ (y₀ + G y₀) H ∧
      ¬ IsInvertibleCLM H ∧
      ‖H - fderiv ℝ G y₀‖ = 1 ∧
      a * ‖y₀ - (y₀ + G y₀)‖ < ‖H - fderiv ℝ G y₀‖ := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let G : E2 → E2 := fun y ↦ -y
  let y₀ : E2 := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : E2 := EuclideanSpace.single 1 (1 : ℝ)
  let H : E2 →L[ℝ] E2 := -(EuclideanSpace.proj (0 : Fin 2)).smulRight y₀
  have hG_fderiv_eq : fderiv ℝ G = fun _ : E2 ↦ -ContinuousLinearMap.id ℝ E2 :=
    funext fun y ↦ ((hasFDerivAt_id y).neg).fderiv
  have hy₀_norm : ‖y₀‖ = 1 := by
    rw [show y₀ = PiLp.single 2 (β := fun _ : Fin 2 ↦ ℝ) 0 1 from rfl,
      PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 0 1, norm_one]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [show e₁ = PiLp.single 2 (β := fun _ : Fin 2 ↦ ℝ) 1 1 from rfl,
      PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 1 1, norm_one]
  have hy₀_0 : y₀ 0 = 1 := PiLp.single_eq_same 2 (β := fun _ : Fin 2 ↦ ℝ) 0 1
  have hy₀_1 : y₀ 1 = 0 :=
    PiLp.single_eq_of_ne 2 (β := fun _ : Fin 2 ↦ ℝ) (by decide : (1 : Fin 2) ≠ 0) 1
  have he₁_0 : e₁ 0 = 0 :=
    PiLp.single_eq_of_ne 2 (β := fun _ : Fin 2 ↦ ℝ) (by decide : (0 : Fin 2) ≠ 1) 1
  have hdiv : IsDividedDiff G y₀ (y₀ + G y₀) H := by
    rw [isDividedDiff_iff]
    have hsum : y₀ + G y₀ = 0 := add_neg_cancel y₀
    rw [hsum, sub_zero]
    have hproj : (EuclideanSpace.proj (0 : Fin 2)) y₀ = 1 := hy₀_0
    simp [H, G, hproj]
  have hH_e1 : H e₁ = 0 := by
    have hproj : (EuclideanSpace.proj (0 : Fin 2)) e₁ = 0 := he₁_0
    simp [H, hproj]
  have hnot_inv : ¬ IsInvertibleCLM H := fun hinv ↦ by
    have he1_zero : e₁ = 0 := by rw [← clmInv_apply_apply hinv e₁, hH_e1, map_zero]
    linarith [show ‖e₁‖ = 0 by rw [he1_zero, norm_zero]]
  have hdiff_op : H - fderiv ℝ G y₀ =
      ContinuousLinearMap.id ℝ E2 - (EuclideanSpace.proj (0 : Fin 2)).smulRight y₀ := by
    rw [hG_fderiv_eq]; ext u i; simp [H, sub_eq_add_neg, add_comm]
  have hdiff_norm : ‖H - fderiv ℝ G y₀‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [one_mul]
      have happ : (H - fderiv ℝ G y₀) u = EuclideanSpace.single 1 (u 1) := by
        rw [hdiff_op]
        ext i
        fin_cases i
        · change u 0 - u 0 * y₀ 0 = (EuclideanSpace.single 1 (u 1) : E2) 0
          rw [hy₀_0, PiLp.single_eq_of_ne 2 (β := fun _ : Fin 2 ↦ ℝ)
            (by decide : (0 : Fin 2) ≠ 1)]
          ring
        · change u 1 - u 0 * y₀ 1 = (EuclideanSpace.single 1 (u 1) : E2) 1
          rw [hy₀_1, PiLp.single_eq_same 2 (β := fun _ : Fin 2 ↦ ℝ) 1]; ring
      rw [happ, PiLp.norm_single 2 (fun _ : Fin 2 ↦ ℝ) 1 (u 1)]
      exact PiLp.norm_apply_le u 1
    · have happ_e1 : (H - fderiv ℝ G y₀) e₁ = e₁ := by
        rw [sub_apply, hH_e1, hG_fderiv_eq]; simp
      have hle := (H - fderiv ℝ G y₀).le_opNorm e₁
      rwa [happ_e1, he₁_norm, mul_one] at hle
  refine ⟨G, y₀, H, differentiable_id.neg, by rw [hG_fderiv_eq]; exact differentiable_const _,
    by simp [G, hy₀_norm], by rw [hG_fderiv_eq], fun ξ ↦ ?_, hdiv, hnot_inv, hdiff_norm, ?_⟩
  · rw [hG_fderiv_eq, fderiv_const_apply, norm_zero]; exact ha₀
  · rw [show y₀ - (y₀ + G y₀) = y₀ by simp [G], hy₀_norm, mul_one, hdiff_norm]; linarith

end DividedDifferences

end Papers.arxiv_2106_07603
