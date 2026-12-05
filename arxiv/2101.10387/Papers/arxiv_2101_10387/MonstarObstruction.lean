module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjeeva Balasuriya, Erik Bollt, "Globally
   optimal stretching foliations of dynamical systems reveal the organizing skeleton of
   intensive instabilities", arXiv:2101.10387 (v1), https://arxiv.org/abs/2101.10387. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.Surface.PlanarFoliation
public import Papers.arxiv_2101_10387.DynamicalExamples
public import Papers.arxiv_2101_10387.RestrictedFoliations
public import Papers.arxiv_2101_10387.Singularities

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Nonlinear Right-Handed Monstar Counterexample to Property 1

Explicit $C^\infty$ right-handed **monstar** map
$F_M(x, y) = \left(x + \frac{x^2}{2} + 2 y^2,\; y\right)$ on $\Omega = (-1, 1)^2$
(`openSquareNegOneOne`), proving:
* `0` is a right-handed nondegenerate singularity (`det D(phi, psi)(0) = 4 > 0`);
* on every small circle around `0`, both $\theta^+$ and $\theta^-$ admit three distinct radial
  directions (`exists_three_radial_directions_monstarMap`);
* an uncountable continuum of disjoint `maxRestrictedFoliation` leaves converges to `0`
  (`exists_monstar_leaf_converging_to_zero`, `disjoint_monstar_leaves`), whereas only one leaf
  of `Dynamics.planarOneProngFoliation` accumulates at `(0, 0)`
  (`planarOneProngFoliation_closure_zero_eq`);
* no homeomorphism `U ≃ₜ V` maps `maxRestrictedFoliation` leaf equivalence on
  `remainingSet U monstarMap` onto `Dynamics.planarOneProngFoliation`
  (`not_topologically_equiv_monstar_planarOneProng`).

## Main declarations

* `Papers.arxiv_2101_10387.monstarMap`,
  `Papers.arxiv_2101_10387.isRightHandedSingularity_monstarMap`,
  `Papers.arxiv_2101_10387.exists_three_radial_directions_monstarMap`,
  `Papers.arxiv_2101_10387.exists_monstar_leaf_converging_to_zero`,
  `Papers.arxiv_2101_10387.disjoint_monstar_leaves`,
  `Papers.arxiv_2101_10387.planarOneProngFoliation_closure_zero_eq`,
  `Papers.arxiv_2101_10387.not_topologically_equiv_monstar_planarOneProng`.

## Source correspondence

Disproves the universal right-handed $1$-pronged / topological-equivalence clause of Property 1
(``, lines 597--633; Appendix E, lines 1581--1633) in
`optimize_stretching_012531.tex` (`arXiv:2101.10387v1`), under
standard Lean axioms. See `Papers/arxiv_2101_10387/SingularityClassification.lean` for the sharp
linearized lemon/monstar classification and `README.md#formalization-notes` §3.

## Formalization Notes

* Property 1 (``) states that every nondegenerate right-handed
  singularity ($\det D(\phi, \psi) > 0$) is a $1$-pronged singularity topologically equivalent to
  Fig. 1(a). This fails for `monstarMap` on `openSquareNegOneOne`.
-/

public section

namespace Papers.arxiv_2101_10387

open EuclideanGeometry Filter Real Set Topology TopologicalSpace
open scoped EuclideanGeometry InnerProductSpace Real

private lemma planar_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp; ring

private lemma norm_fin_two (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ = √(u 0 ^ 2 + u 1 ^ 2) := by
  rw [← norm_sq_fin_two, Real.sqrt_sq (norm_nonneg u)]

private lemma planarPoint_eq_smul_add_smul (x y : ℝ) :
    planarPoint x y = x • planarPoint 1 0 + y • planarPoint 0 1 := by apply planar_ext <;> simp

private lemma unitDir_atan2HalfOpen_neg {y x : ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    unitDir (atan2HalfOpen (-y) (-x)) = -unitDir (atan2HalfOpen y x) := by
  have hneg : -x ≠ 0 ∨ -y ≠ 0 :=
    h.elim (fun hx ↦ Or.inl (neg_ne_zero.mpr hx)) (fun hy ↦ Or.inr (neg_ne_zero.mpr hy))
  rw [unitDir_atan2HalfOpen hneg, unitDir_atan2HalfOpen h]
  apply planar_ext <;> simp [inv_mul_eq_div]

private lemma radial_plus_iff {φ ψ α : ℝ} (hne : φ ≠ 0 ∨ ψ ≠ 0) :
    unitDir (atan2HalfOpen ψ φ) = unitDir (2 * α) ↔
      sin (2 * α) * φ - cos (2 * α) * ψ = 0 ∧ 0 < cos (2 * α) * φ + sin (2 * α) * ψ := by
  have hr2 : 0 < φ ^ 2 + ψ ^ 2 := by rcases hne with h | h <;> positivity
  have hr : 0 < √(φ ^ 2 + ψ ^ 2) := sqrt_pos.mpr hr2
  rw [unitDir_atan2HalfOpen hne]
  constructor
  · intro heq
    have h0 := congrArg (· 0) heq
    have h1 := congrArg (· 1) heq
    simp only [PiLp.smul_apply, planarPoint_apply_zero, planarPoint_apply_one, smul_eq_mul,
      unitDir_apply_zero, unitDir_apply_one, inv_mul_eq_div] at h0 h1
    set R : ℝ := √(φ ^ 2 + ψ ^ 2)
    have hφ : φ = R * cos (2 * α) :=
      ((div_eq_iff hr.ne').mp h0).trans (mul_comm _ _)
    have hψ : ψ = R * sin (2 * α) :=
      ((div_eq_iff hr.ne').mp h1).trans (mul_comm _ _)
    refine ⟨by rw [hφ, hψ]; ring, ?_⟩
    rw [hφ, hψ, show cos (2 * α) * (R * cos (2 * α)) + sin (2 * α) * (R * sin (2 * α)) =
        R * (cos (2 * α) ^ 2 + sin (2 * α) ^ 2) by ring, cos_sq_add_sin_sq, mul_one]
    exact hr
  · rintro ⟨hzero, hpos⟩
    let D : ℝ := cos (2 * α) * φ + sin (2 * α) * ψ
    have hφ : φ = D * cos (2 * α) := calc
      φ = φ * (cos (2 * α) ^ 2 + sin (2 * α) ^ 2) := by rw [cos_sq_add_sin_sq, mul_one]
      _ = D * cos (2 * α) + sin (2 * α) * (sin (2 * α) * φ - cos (2 * α) * ψ) := by
          dsimp only [D]; ring
      _ = D * cos (2 * α) := by rw [hzero, mul_zero, add_zero]
    have hψ : ψ = D * sin (2 * α) := calc
      ψ = ψ * (cos (2 * α) ^ 2 + sin (2 * α) ^ 2) := by rw [cos_sq_add_sin_sq, mul_one]
      _ = D * sin (2 * α) - cos (2 * α) * (sin (2 * α) * φ - cos (2 * α) * ψ) := by
          dsimp only [D]; ring
      _ = D * sin (2 * α) := by rw [hzero, mul_zero, sub_zero]
    have hsq : φ ^ 2 + ψ ^ 2 = D ^ 2 := by
      rw [hφ, hψ]; linear_combination D ^ 2 * cos_sq_add_sin_sq (2 * α)
    have hR : √(φ ^ 2 + ψ ^ 2) = D := by rw [hsq, sqrt_sq hpos.le]
    apply planar_ext
    · simp only [PiLp.smul_apply, planarPoint_apply_zero, smul_eq_mul, unitDir_apply_zero,
        inv_mul_eq_div, hR]
      rw [hφ, mul_div_cancel_left₀ _ hpos.ne']
    · simp only [PiLp.smul_apply, planarPoint_apply_one, smul_eq_mul, unitDir_apply_one,
        inv_mul_eq_div, hR]
      rw [hψ, mul_div_cancel_left₀ _ hpos.ne']

private lemma radial_minus_iff {φ ψ α : ℝ} (hne : φ ≠ 0 ∨ ψ ≠ 0) :
    -unitDir (atan2HalfOpen ψ φ) = unitDir (2 * α) ↔
      sin (2 * α) * φ - cos (2 * α) * ψ = 0 ∧ 0 < -(cos (2 * α) * φ + sin (2 * α) * ψ) := by
  have hneg : -φ ≠ 0 ∨ -ψ ≠ 0 :=
    hne.elim (fun h ↦ Or.inl (neg_ne_zero.mpr h)) (fun h ↦ Or.inr (neg_ne_zero.mpr h))
  rw [← unitDir_atan2HalfOpen_neg hne, radial_plus_iff hneg]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma one_half_le_cos_of_mem_Icc {α : ℝ} (hα : α ∈ Icc (-(π / 3)) (π / 3)) :
    1 / 2 ≤ cos α := by
  have h1 : cos (π / 3) ≤ cos α := by
    rcases le_or_gt 0 α with h0 | hneg
    · exact Real.strictAntiOn_cos.antitoneOn ⟨h0, by linarith [pi_pos, hα.2]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hα.2
    · rw [← cos_neg α]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith [pi_pos, hα.1]⟩
        ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by linarith [hα.1])
  simpa [cos_pi_div_three] using h1

private lemma cos_pi_add' (θ : ℝ) : cos (π + θ) = -cos θ := by rw [add_comm, cos_add_pi]

private lemma sin_pi_add' (θ : ℝ) : sin (π + θ) = -sin θ := by rw [add_comm, sin_add_pi]

private lemma monstar_radial_dot_pos {r s θ : ℝ} (hs : s ^ 2 = 1) (hr0 : 0 < r) (hr1 : r ≤ 1 / 100)
    (hθ : θ ∈ Icc (-(π / 3)) (π / 3)) :
    0 < s * (cos (2 * θ) * (r * (s * cos θ) + (r * (s * cos θ)) ^ 2 / 2 -
        8 * (r * (s * sin θ)) ^ 2) +
      sin (2 * θ) * (4 * (1 + r * (s * cos θ)) * (r * (s * sin θ)))) := by
  have hcos_ge : 1 / 2 ≤ cos θ := one_half_le_cos_of_mem_Icc hθ
  have hc2_le : cos θ ^ 2 ≤ 1 := cos_sq_le_one θ
  have hs2_le : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
  have hlin : r / 2 ≤ r * (cos θ * (7 - 6 * cos θ ^ 2)) := by
    have h7 : 1 ≤ 7 - 6 * cos θ ^ 2 := by linarith only [hc2_le]
    have hprod : 1 / 2 ≤ cos θ * (7 - 6 * cos θ ^ 2) := by nlinarith only [hcos_ge, h7]
    nlinarith only [hr0, hprod]
  have hid : s * (cos (2 * θ) * (r * (s * cos θ)) + sin (2 * θ) * (4 * (r * (s * sin θ)))) =
      r * (cos θ * (7 - 6 * cos θ ^ 2)) := calc
    s * (cos (2 * θ) * (r * (s * cos θ)) + sin (2 * θ) * (4 * (r * (s * sin θ))))
        = s ^ 2 * (cos (2 * θ) * (r * cos θ) + sin (2 * θ) * (4 * (r * sin θ))) := by ring
    _ = cos (2 * θ) * (r * cos θ) + sin (2 * θ) * (4 * (r * sin θ)) := by rw [hs, one_mul]
    _ = r * (cos θ * (7 - 6 * cos θ ^ 2)) := by
        rw [cos_two_mul', sin_two_mul]; linear_combination 7 * r * cos θ * cos_sq_add_sin_sq θ
  let Q : ℝ := cos (2 * θ) * ((r * cos θ) ^ 2 / 2 - 8 * (r * sin θ) ^ 2) +
    sin (2 * θ) * (4 * (r * cos θ) * (r * sin θ))
  have herr_Q : |Q| ≤ 13 * r ^ 2 := by
    have hc2a : |cos (2 * θ)| ≤ 1 := abs_cos_le_one _
    have hs2a : |sin (2 * θ)| ≤ 1 := abs_sin_le_one _
    have habs_mul : |(r * cos θ) ^ 2 / 2 - 8 * (r * sin θ) ^ 2| ≤ 9 * r ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith only [sq_nonneg r, sq_nonneg (cos θ),
        sq_nonneg (sin θ), hc2_le, hs2_le]
    have habs_psi : |4 * (r * cos θ) * (r * sin θ)| ≤ 4 * r ^ 2 := by
      have hcs : |cos θ * sin θ| ≤ 1 := by
        rw [abs_mul]; nlinarith only [abs_cos_le_one θ, abs_sin_le_one θ,
          abs_nonneg (cos θ), abs_nonneg (sin θ)]
      rw [abs_le] at hcs ⊢; constructor <;> nlinarith only [sq_nonneg r, hcs]
    have h1 : |cos (2 * θ) * ((r * cos θ) ^ 2 / 2 - 8 * (r * sin θ) ^ 2)| ≤ 9 * r ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hc2a habs_mul (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : |sin (2 * θ) * (4 * (r * cos θ) * (r * sin θ))| ≤ 4 * r ^ 2 := by
      rw [abs_mul]; exact (mul_le_mul hs2a habs_psi (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])
  have habs_s : |s| = 1 := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> norm_num
  have hsQ_le : |s * Q| ≤ 13 * r ^ 2 := by rwa [abs_mul, habs_s, one_mul]
  have hsplit : s * (cos (2 * θ) * (r * (s * cos θ) + (r * (s * cos θ)) ^ 2 / 2 -
        8 * (r * (s * sin θ)) ^ 2) +
      sin (2 * θ) * (4 * (1 + r * (s * cos θ)) * (r * (s * sin θ)))) =
      s * (cos (2 * θ) * (r * (s * cos θ)) + sin (2 * θ) * (4 * (r * (s * sin θ)))) +
        s * Q := by
    dsimp only [Q]; rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
  rw [hsplit, hid]
  nlinarith only [hr0, hr1, hlin, (abs_le.mp hsQ_le).1]

/-! ### Section 1: Explicit $C^\infty$ Monstar Model and Small-Circle Radial Prongs -/

section MonstarCounterexample

/-- Explicit $C^\infty$ right-handed **monstar** counterexample map
$F_M(x, y) = \left(x + \frac{x^2}{2} + 2 y^2,\; y\right)$ on $\Omega = (-1, 1)^2$. -/
noncomputable def monstarMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (p 0 + p 0 ^ 2 / 2 + 2 * p 1 ^ 2) (p 1)

/-- Definitional unfolding of `monstarMap`. -/
theorem monstarMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    monstarMap p = planarPoint (p 0 + p 0 ^ 2 / 2 + 2 * p 1 ^ 2) (p 1) := by rfl

/-- `monstarMap` is $C^2$-smooth on `ℝ²`. -/
theorem contDiff_monstarMap : ContDiff ℝ 2 monstarMap := by
  have pr0 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have pr1 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hu : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 + p 0 ^ 2 / 2 + 2 * p 1 ^ 2) :=
    (pr0.add ((pr0.pow 2).div_const 2)).add (contDiff_const.mul (pr1.pow 2))
  rw [show monstarMap = fun p ↦
      (p 0 + p 0 ^ 2 / 2 + 2 * p 1 ^ 2) • planarPoint 1 0 + p 1 • planarPoint 0 1 from
    funext fun p ↦ planarPoint_eq_smul_add_smul _ _]
  exact (hu.smul contDiff_const).add (pr1.smul contDiff_const)

private lemma partials_monstarMap (p : EuclideanSpace ℝ (Fin 2)) :
    partialUx monstarMap p = 1 + p 0 ∧ partialUy monstarMap p = 4 * p 1 ∧
      partialVx monstarMap p = 0 ∧ partialVy monstarMap p = 1 := by
  have hdiff : DifferentiableAt ℝ monstarMap p :=
    (contDiff_monstarMap.differentiable (by decide)).differentiableAt
  have hcomp : ∀ (i : Fin 2), HasFDerivAt (fun q ↦ monstarMap q i)
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (fderiv ℝ monstarMap p)) p :=
    fun i ↦ (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp
      p hdiff.hasFDerivAt
  have hpx : planarPoint (p 0) (p 1) = p := planar_ext (by simp) (by simp)
  have he0 : ∀ (i : Fin 2) {d : ℝ},
      HasDerivAt (fun x ↦ monstarMap (planarPoint x (p 1)) i) d (p 0) →
      fderiv ℝ monstarMap p (planarPoint 1 0) i = d := by
    intro i d hd
    have hline : HasDerivAt (fun x ↦ planarPoint x (p 1)) (planarPoint 1 0) (p 0) := by
      convert ((hasDerivAt_id (p 0)).smul_const (planarPoint 1 0)).add_const
        (p 1 • planarPoint 0 1) using 1
      · ext x j; fin_cases j <;> simp
      · simp
    have hp0 : HasFDerivAt (fun q ↦ monstarMap q i)
        ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
          (fderiv ℝ monstarMap p)) (planarPoint (p 0) (p 1)) := by rw [hpx]; exact hcomp i
    exact (hp0.comp_hasDerivAt (f := fun x ↦ planarPoint x (p 1)) (p 0) hline).unique hd
  have he1 : ∀ (i : Fin 2) {d : ℝ},
      HasDerivAt (fun y ↦ monstarMap (planarPoint (p 0) y) i) d (p 1) →
      fderiv ℝ monstarMap p (planarPoint 0 1) i = d := by
    intro i d hd
    have hline : HasDerivAt (fun y ↦ planarPoint (p 0) y) (planarPoint 0 1) (p 1) := by
      convert ((hasDerivAt_id (p 1)).smul_const (planarPoint 0 1)).const_add
        (p 0 • planarPoint 1 0) using 1
      · ext y j; fin_cases j <;> simp
      · simp
    have hp1 : HasFDerivAt (fun q ↦ monstarMap q i)
        ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
          (fderiv ℝ monstarMap p)) (planarPoint (p 0) (p 1)) := by rw [hpx]; exact hcomp i
    exact (hp1.comp_hasDerivAt (f := fun y ↦ planarPoint (p 0) y) (p 1) hline).unique hd
  refine ⟨he0 0 ?_, he1 0 ?_, he0 1 ?_, he1 1 ?_⟩
  · rw [show (fun x ↦ monstarMap (planarPoint x (p 1)) 0) =
        fun x ↦ x + x ^ 2 / 2 + 2 * p 1 ^ 2 by ext x; simp [monstarMap_def]]
    exact (((hasDerivAt_id (p 0)).add ((hasDerivAt_pow 2 (p 0)).div_const 2)).add_const
      (2 * p 1 ^ 2)).congr_deriv (by norm_num)
  · rw [show (fun y ↦ monstarMap (planarPoint (p 0) y) 0) =
        fun y ↦ p 0 + p 0 ^ 2 / 2 + 2 * y ^ 2 by ext y; simp [monstarMap_def]]
    exact (((hasDerivAt_pow 2 (p 1)).const_mul 2).const_add
      (p 0 + p 0 ^ 2 / 2)).congr_deriv (by norm_num; ring)
  · rw [show (fun x ↦ monstarMap (planarPoint x (p 1)) 1) = fun _ ↦ p 1 by
      ext x; simp [monstarMap_def]]
    exact hasDerivAt_const (p 0) (p 1)
  · rw [show (fun y ↦ monstarMap (planarPoint (p 0) y) 1) = id by ext y; simp [monstarMap_def]]
    exact hasDerivAt_id (p 1)

/-- Exact anisotropy invariant $\phi(x, y) = x + x^2 / 2 - 8 y^2$ of `monstarMap`. -/
theorem stretchingPhi_monstarMap (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingPhi monstarMap p = p 0 + p 0 ^ 2 / 2 - 8 * p 1 ^ 2 := by
  rcases partials_monstarMap p with ⟨hux, huy, hvx, hvy⟩
  rw [stretchingPhi_def, hux, huy, hvx, hvy]; ring

/-- Exact shear invariant $\psi(x, y) = 4 (1 + x) y$ of `monstarMap`. -/
theorem stretchingPsi_monstarMap (p : EuclideanSpace ℝ (Fin 2)) :
    stretchingPsi monstarMap p = 4 * (1 + p 0) * p 1 := by
  rcases partials_monstarMap p with ⟨hux, huy, hvx, hvy⟩
  rw [stretchingPsi_def, hux, huy, hvx, hvy]; ring

/-- The origin `0` is a **right-handed** nondegenerate singularity of `monstarMap` on
`openSquareNegOneOne`, with $\det D(\phi, \psi)(0) = 4 > 0$. -/
theorem isRightHandedSingularity_monstarMap :
    IsRightHandedSingularity openSquareNegOneOne monstarMap 0 ∧
      singularityJacobianDet monstarMap 0 = 4 := by
  have d0 : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiable
  have d1 : Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiable
  have hφ_diff : Differentiable ℝ (stretchingPhi monstarMap) := by
    rw [show stretchingPhi monstarMap =
        fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0 + (1 / 2) * p 0 ^ 2 - 8 * p 1 ^ 2 by
      ext p; rw [stretchingPhi_monstarMap]; ring]
    exact (d0.add ((d0.pow 2).const_mul (1 / 2))).sub ((d1.pow 2).const_mul 8)
  have hψ_diff : Differentiable ℝ (stretchingPsi monstarMap) := by
    rw [show stretchingPsi monstarMap =
        fun p : EuclideanSpace ℝ (Fin 2) ↦ 4 * (1 + p 0) * p 1 from
      funext stretchingPsi_monstarMap]
    exact ((d0.const_add 1).const_mul 4).mul d1
  have h0 : planarPoint (0 : ℝ) 0 = 0 := planar_ext (by simp) (by simp)
  have he0 : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) {d : ℝ}, DifferentiableAt ℝ f 0 →
      HasDerivAt (fun x ↦ f (planarPoint x 0)) d 0 → fderiv ℝ f 0 (planarPoint 1 0) = d := by
    intro f d hf hd
    have hline : HasDerivAt (fun x ↦ planarPoint x 0) (planarPoint 1 0) 0 := by
      convert (hasDerivAt_id (0 : ℝ)).smul_const (planarPoint 1 0) using 1
      · ext x i; fin_cases i <;> simp
      · simp
    have hf0 : HasFDerivAt f (fderiv ℝ f 0) (planarPoint (0 : ℝ) 0) := by
      rw [h0]; exact hf.hasFDerivAt
    exact (hf0.comp_hasDerivAt (f := fun x ↦ planarPoint x 0) (0 : ℝ) hline).unique hd
  have he1 : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) {d : ℝ}, DifferentiableAt ℝ f 0 →
      HasDerivAt (fun y ↦ f (planarPoint 0 y)) d 0 → fderiv ℝ f 0 (planarPoint 0 1) = d := by
    intro f d hf hd
    have hline : HasDerivAt (fun y ↦ planarPoint 0 y) (planarPoint 0 1) 0 := by
      convert (hasDerivAt_id (0 : ℝ)).smul_const (planarPoint 0 1) using 1
      · ext y i; fin_cases i <;> simp
      · simp
    have hf0 : HasFDerivAt f (fderiv ℝ f 0) (planarPoint (0 : ℝ) 0) := by
      rw [h0]; exact hf.hasFDerivAt
    exact (hf0.comp_hasDerivAt (f := fun y ↦ planarPoint 0 y) (0 : ℝ) hline).unique hd
  have hφx : gradPhi monstarMap 0 0 = 1 := by
    rw [gradPhi_apply_zero]; refine he0 _ (hφ_diff 0) ?_
    rw [show (fun x ↦ stretchingPhi monstarMap (planarPoint x 0)) = fun x ↦ x + x ^ 2 / 2 by
      ext x; simp [stretchingPhi_monstarMap]]
    exact ((hasDerivAt_id (0 : ℝ)).add ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2)).congr_deriv
      (by norm_num)
  have hφy : gradPhi monstarMap 0 1 = 0 := by
    rw [gradPhi_apply_one]; refine he1 _ (hφ_diff 0) ?_
    rw [show (fun y ↦ stretchingPhi monstarMap (planarPoint 0 y)) = fun y ↦ -(8 * y ^ 2) by
      ext y; simp [stretchingPhi_monstarMap]]
    exact (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 8).neg).congr_deriv (by norm_num)
  have hψx : gradPsi monstarMap 0 0 = 0 := by
    rw [gradPsi_apply_zero]; refine he0 _ (hψ_diff 0) ?_
    rw [show (fun x ↦ stretchingPsi monstarMap (planarPoint x 0)) = fun _ ↦ 0 by
      ext x; simp [stretchingPsi_monstarMap]]
    exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hψy : gradPsi monstarMap 0 1 = 4 := by
    rw [gradPsi_apply_one]; refine he1 _ (hψ_diff 0) ?_
    rw [show (fun y ↦ stretchingPsi monstarMap (planarPoint 0 y)) = fun y ↦ 4 * y by
      ext y; simp [stretchingPsi_monstarMap]]
    exact ((hasDerivAt_id (0 : ℝ)).const_mul 4).congr_deriv (by norm_num)
  have hdet : singularityJacobianDet monstarMap 0 = 4 := by
    rw [singularityJacobianDet_def, hφx, hφy, hψx, hψy]; norm_num
  have hiso : (0 : EuclideanSpace ℝ (Fin 2)) ∈ isotropicSet openSquareNegOneOne monstarMap := by
    rw [mem_isotropicSet_iff, mem_openSquareNegOneOne_iff]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      by simp [stretchingPhi_monstarMap], by simp [stretchingPsi_monstarMap]⟩
  exact ⟨(isRightHandedSingularity_iff _ _ _).mpr ⟨hiso, by linarith⟩, hdet⟩

private lemma monstar_circle_mem_remainingSet {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) (α : ℝ) :
    r • unitDir α ∈ remainingSet openSquareNegOneOne monstarMap := by
  have hx_bound : |r * cos α| ≤ r := by
    rw [abs_mul, abs_of_pos hr0]; exact mul_le_of_le_one_right hr0.le (abs_cos_le_one α)
  have hy_bound : |r * sin α| ≤ r := by
    rw [abs_mul, abs_of_pos hr0]; exact mul_le_of_le_one_right hr0.le (abs_sin_le_one α)
  have hmem : r • unitDir α ∈ openSquareNegOneOne := by
    rw [mem_openSquareNegOneOne_iff]
    simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one]
    exact ⟨⟨by linarith [(abs_le.mp hx_bound).1], by linarith [(abs_le.mp hx_bound).2]⟩,
      ⟨by linarith [(abs_le.mp hy_bound).1], by linarith [(abs_le.mp hy_bound).2]⟩⟩
  refine (mem_remainingSet_iff openSquareNegOneOne monstarMap _).mpr ⟨hmem, ?_⟩
  by_cases hc : |cos α| < 1 / 2
  · right
    have hs2 : 3 / 4 < sin α ^ 2 := by
      have : cos α ^ 2 < 1 / 4 := by nlinarith [abs_lt.mp hc]
      linarith [cos_sq_add_sin_sq α]
    have hs_ne : sin α ≠ 0 := fun h ↦ by rw [h] at hs2; norm_num at hs2
    have h1x : 1 + r * cos α ≠ 0 := by linarith [(abs_le.mp hx_bound).1]
    rw [stretchingPsi_monstarMap]; simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero,
      unitDir_apply_one]
    exact mul_ne_zero (mul_ne_zero (by norm_num) h1x) (mul_ne_zero hr0.ne' hs_ne)
  · left
    push Not at hc
    rw [stretchingPhi_monstarMap]; simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero,
      unitDir_apply_one]
    have herr : |r ^ 2 * cos α ^ 2 / 2 - 8 * (r * sin α) ^ 2| ≤ 9 * r ^ 2 := by
      have hc2 : cos α ^ 2 ≤ 1 := by linarith [cos_sq_add_sin_sq α, sq_nonneg (sin α)]
      have hs2 : sin α ^ 2 ≤ 1 := by linarith [cos_sq_add_sin_sq α, sq_nonneg (cos α)]
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg r, sq_nonneg (cos α), sq_nonneg (sin α)]
    have hmain : r / 2 ≤ |r * cos α| := by
      rw [abs_mul, abs_of_pos hr0]; nlinarith
    intro heq
    have h1 : |r * cos α| ≤ |r ^ 2 * cos α ^ 2 / 2 - 8 * (r * sin α) ^ 2| := by
      rw [show r * cos α = -(r ^ 2 * cos α ^ 2 / 2 - 8 * (r * sin α) ^ 2) by linarith, abs_neg]
    nlinarith

/-- **Nonlinear monstar small-circle obstruction**: on every sufficiently small circle
`r • unitDir α` (`0 < r ≤ 1/100`) around `0`, BOTH `thetaPlus monstarMap` and
`thetaMinus monstarMap` admit **three distinct radial directions** (disproving Property 1's claim
that every right-handed singularity is $1$-pronged). -/
theorem exists_three_radial_directions_monstarMap {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 100) :
    (∀ α : ℝ, r • unitDir α ∈ remainingSet openSquareNegOneOne monstarMap) ∧
      (∃ α₁ α₂ α₃ : ℝ, -π ≤ α₁ ∧ α₁ < α₂ ∧ α₂ < α₃ ∧ α₃ < π ∧
        unitDir (2 * thetaPlus monstarMap (r • unitDir α₁)) = unitDir (2 * α₁) ∧
        unitDir (2 * thetaPlus monstarMap (r • unitDir α₂)) = unitDir (2 * α₂) ∧
        unitDir (2 * thetaPlus monstarMap (r • unitDir α₃)) = unitDir (2 * α₃)) ∧
      (∃ β₁ β₂ β₃ : ℝ, 0 ≤ β₁ ∧ β₁ < β₂ ∧ β₂ < β₃ ∧ β₃ < 2 * π ∧
        unitDir (2 * thetaMinus monstarMap (r • unitDir β₁)) = unitDir (2 * β₁) ∧
        unitDir (2 * thetaMinus monstarMap (r • unitDir β₂)) = unitDir (2 * β₂) ∧
        unitDir (2 * thetaMinus monstarMap (r • unitDir β₃)) = unitDir (2 * β₃)) := by
  have hrem : ∀ α : ℝ, r • unitDir α ∈ remainingSet openSquareNegOneOne monstarMap :=
    monstar_circle_mem_remainingSet hr0 hr1
  have hne : ∀ α : ℝ, stretchingPhi monstarMap (r • unitDir α) ≠ 0 ∨
      stretchingPsi monstarMap (r • unitDir α) ≠ 0 :=
    fun α ↦ ((mem_remainingSet_iff openSquareNegOneOne monstarMap _).mp (hrem α)).2
  let gp : ℝ → ℝ := fun α ↦
    sin (2 * α) * stretchingPhi monstarMap (r • unitDir α) -
      cos (2 * α) * stretchingPsi monstarMap (r • unitDir α)
  have hgp_cont : Continuous gp := by
    have hφc : Continuous (fun α ↦ stretchingPhi monstarMap (r • unitDir α)) := by
      rw [show (fun α ↦ stretchingPhi monstarMap (r • unitDir α)) = fun α ↦
          r * cos α + (r * cos α) ^ 2 / 2 - 8 * (r * sin α) ^ 2 by
        ext α; simp [stretchingPhi_monstarMap]]
      exact ((continuous_const.mul continuous_cos).add
        (((continuous_const.mul continuous_cos).pow 2).div_const 2)).sub
        (continuous_const.mul ((continuous_const.mul continuous_sin).pow 2))
    have hψc : Continuous (fun α ↦ stretchingPsi monstarMap (r • unitDir α)) := by
      rw [show (fun α ↦ stretchingPsi monstarMap (r • unitDir α)) = fun α ↦
          4 * (1 + r * cos α) * (r * sin α) by ext α; simp [stretchingPsi_monstarMap]]
      exact (continuous_const.mul (continuous_const.add
        (continuous_const.mul continuous_cos))).mul (continuous_const.mul continuous_sin)
    exact ((continuous_sin.comp (continuous_const.mul continuous_id)).mul hφc).sub
      ((continuous_cos.comp (continuous_const.mul continuous_id)).mul hψc)
  have hgp_pi6 : gp (π / 6) < 0 := by
    dsimp only [gp]
    rw [stretchingPhi_monstarMap, stretchingPsi_monstarMap]
    simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one,
      show 2 * (π / 6) = π / 3 by ring, cos_pi_div_six, sin_pi_div_six, cos_pi_div_three,
      sin_pi_div_three]
    have hs3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    have hs3_3 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, hs3]
    have hval : √3 / 2 * (r * (√3 / 2) + (r * (√3 / 2)) ^ 2 / 2 - 8 * (r * (1 / 2)) ^ 2) -
        (1 / 2) * (4 * (1 + r * (√3 / 2)) * (r * (1 / 2))) =
        -(r / 4) - r ^ 2 * (21 * √3 / 16) := by
      ring_nf; rw [hs3_3, hs3]; ring
    have hs3_pos : 0 < √3 := by positivity
    rw [hval]; nlinarith
  have hgp_pi3 : 0 < gp (π / 3) := by
    dsimp only [gp]
    rw [stretchingPhi_monstarMap, stretchingPsi_monstarMap]
    simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one,
      show 2 * (π / 3) = 2 * π / 3 by ring, cos_pi_div_three, sin_pi_div_three]
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, sin_pi_sub, cos_pi_sub,
      sin_pi_div_three, cos_pi_div_three]
    have hs3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    have hs3_3 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, hs3]
    have hval : √3 / 2 * (r * (1 / 2) + (r * (1 / 2)) ^ 2 / 2 - 8 * (r * (√3 / 2)) ^ 2) -
        (-(1 / 2)) * (4 * (1 + r * (1 / 2)) * (r * (√3 / 2))) =
        r * √3 * (5 / 4 - 39 / 16 * r) := by
      ring_nf; rw [hs3_3]; ring
    rw [hval]
    have : 0 < 5 / 4 - 39 / 16 * r := by linarith
    positivity
  obtain ⟨α₃, ⟨hα₃_lo, hα₃_hi⟩, hgp_α₃⟩ :=
    intermediate_value_Icc (by linarith [pi_pos] : π / 6 ≤ π / 3) hgp_cont.continuousOn
      ⟨hgp_pi6.le, hgp_pi3.le⟩
  have hα₃_lt : π / 6 < α₃ ∧ α₃ < π / 3 :=
    ⟨lt_of_le_of_ne hα₃_lo fun h ↦ by rw [h, hgp_α₃] at hgp_pi6; exact hgp_pi6.false,
     lt_of_le_of_ne hα₃_hi fun h ↦ by rw [← h, hgp_α₃] at hgp_pi3; exact hgp_pi3.false⟩
  have hd_pos : ∀ α ∈ Icc (-(π / 3)) (π / 3),
      0 < cos (2 * α) * stretchingPhi monstarMap (r • unitDir α) +
        sin (2 * α) * stretchingPsi monstarMap (r • unitDir α) := fun α hα ↦ by
    rw [stretchingPhi_monstarMap, stretchingPsi_monstarMap]
    simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one]
    simpa using monstar_radial_dot_pos (s := 1) (by norm_num) hr0 hr1 hα
  have hgp_neg : gp (-α₃) = 0 := by
    have hφ_even : stretchingPhi monstarMap (r • unitDir (-α₃)) =
        stretchingPhi monstarMap (r • unitDir α₃) := by
      simp [stretchingPhi_monstarMap, cos_neg, sin_neg]
    have hψ_odd : stretchingPsi monstarMap (r • unitDir (-α₃)) =
        -stretchingPsi monstarMap (r • unitDir α₃) := by
      simp [stretchingPsi_monstarMap, cos_neg, sin_neg]
    dsimp only [gp] at hgp_α₃ ⊢
    rw [mul_neg, sin_neg, cos_neg, hφ_even, hψ_odd]; linarith
  have hgp_0 : gp 0 = 0 := by
    dsimp only [gp]; simp [stretchingPhi_monstarMap, stretchingPsi_monstarMap]
  have hp1 : unitDir (2 * thetaPlus monstarMap (r • unitDir (-α₃))) = unitDir (2 * -α₃) := by
    rw [thetaPlus_def, mul_div_cancel₀ _ two_ne_zero]
    exact (radial_plus_iff (hne (-α₃))).mpr ⟨hgp_neg, hd_pos (-α₃) ⟨by linarith, by linarith⟩⟩
  have hp2 : unitDir (2 * thetaPlus monstarMap (r • unitDir 0)) = unitDir (2 * 0) := by
    rw [thetaPlus_def, mul_div_cancel₀ _ two_ne_zero]
    exact (radial_plus_iff (hne 0)).mpr ⟨hgp_0, hd_pos 0 ⟨by linarith [pi_pos], by positivity⟩⟩
  have hp3 : unitDir (2 * thetaPlus monstarMap (r • unitDir α₃)) = unitDir (2 * α₃) := by
    rw [thetaPlus_def, mul_div_cancel₀ _ two_ne_zero]
    exact (radial_plus_iff (hne α₃)).mpr ⟨hgp_α₃, hd_pos α₃ ⟨by linarith, by linarith⟩⟩
  let hm : ℝ → ℝ := fun β ↦ -(sin (2 * β) * stretchingPhi monstarMap (r • unitDir (π + β)) -
      cos (2 * β) * stretchingPsi monstarMap (r • unitDir (π + β)))
  have hhm_cont : Continuous hm := by
    have hc : Continuous (fun β ↦ r * cos (π + β)) :=
      continuous_const.mul (continuous_cos.comp (continuous_const.add continuous_id))
    have hs : Continuous (fun β ↦ r * sin (π + β)) :=
      continuous_const.mul (continuous_sin.comp (continuous_const.add continuous_id))
    have hφc : Continuous (fun β ↦ stretchingPhi monstarMap (r • unitDir (π + β))) := by
      rw [show (fun β ↦ stretchingPhi monstarMap (r • unitDir (π + β))) = fun β ↦
          r * cos (π + β) + (r * cos (π + β)) ^ 2 / 2 - 8 * (r * sin (π + β)) ^ 2 by
        ext β; simp [stretchingPhi_monstarMap]]
      exact (hc.add ((hc.pow 2).div_const 2)).sub (continuous_const.mul (hs.pow 2))
    have hψc : Continuous (fun β ↦ stretchingPsi monstarMap (r • unitDir (π + β))) := by
      rw [show (fun β ↦ stretchingPsi monstarMap (r • unitDir (π + β))) = fun β ↦
          4 * (1 + r * cos (π + β)) * (r * sin (π + β)) by
        ext β; simp [stretchingPsi_monstarMap]]
      exact (continuous_const.mul (continuous_const.add hc)).mul hs
    exact (((continuous_sin.comp (continuous_const.mul continuous_id)).mul hφc).sub
      ((continuous_cos.comp (continuous_const.mul continuous_id)).mul hψc)).neg
  have hhm_pi6 : hm (π / 6) < 0 := by
    dsimp only [hm]
    rw [stretchingPhi_monstarMap, stretchingPsi_monstarMap]
    simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one,
      cos_pi_add', sin_pi_add', show 2 * (π / 6) = π / 3 by ring, cos_pi_div_six, sin_pi_div_six,
      cos_pi_div_three, sin_pi_div_three]
    have hs3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    have hs3_3 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, hs3]
    have hval : -(√3 / 2 * (r * -(√3 / 2) + (r * -(√3 / 2)) ^ 2 / 2 - 8 * (r * -(1 / 2)) ^ 2) -
        1 / 2 * (4 * (1 + r * -(√3 / 2)) * (r * -(1 / 2)))) =
        -(r / 4) + r ^ 2 * (21 * √3 / 16) := by
      ring_nf; rw [hs3_3, hs3]; ring
    have hlt2 : √3 < 2 := by nlinarith only [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sqrt_nonneg 3]
    rw [hval]; nlinarith only [hr0, hr1, hlt2, sqrt_nonneg 3]
  have hhm_pi3 : 0 < hm (π / 3) := by
    dsimp only [hm]
    rw [stretchingPhi_monstarMap, stretchingPsi_monstarMap]
    simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one,
      cos_pi_add', sin_pi_add', show 2 * (π / 3) = 2 * π / 3 by ring, cos_pi_div_three,
      sin_pi_div_three]
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, sin_pi_sub, cos_pi_sub,
      sin_pi_div_three, cos_pi_div_three]
    have hs3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    have hs3_3 : √3 ^ 3 = 3 * √3 := by rw [pow_succ, hs3]
    have hval : -(√3 / 2 * (r * -(1 / 2) + (r * -(1 / 2)) ^ 2 / 2 - 8 * (r * -(√3 / 2)) ^ 2) -
        -(1 / 2) * (4 * (1 + r * -(1 / 2)) * (r * -(√3 / 2)))) =
        r * √3 * (5 / 4 + 39 / 16 * r) := by
      ring_nf; rw [hs3_3]; ring
    rw [hval]; positivity
  obtain ⟨β₃, ⟨hβ₃_lo, hβ₃_hi⟩, hhm_β₃⟩ :=
    intermediate_value_Icc (by linarith [pi_pos] : π / 6 ≤ π / 3) hhm_cont.continuousOn
      ⟨hhm_pi6.le, hhm_pi3.le⟩
  have hβ₃_lt : π / 6 < β₃ ∧ β₃ < π / 3 :=
    ⟨lt_of_le_of_ne hβ₃_lo fun h ↦ by rw [h, hhm_β₃] at hhm_pi6; exact hhm_pi6.false,
     lt_of_le_of_ne hβ₃_hi fun h ↦ by rw [← h, hhm_β₃] at hhm_pi3; exact hhm_pi3.false⟩
  have hdm_pos : ∀ β ∈ Icc (-(π / 3)) (π / 3),
      0 < -(cos (2 * (π + β)) * stretchingPhi monstarMap (r • unitDir (π + β)) +
        sin (2 * (π + β)) * stretchingPsi monstarMap (r • unitDir (π + β))) := fun β hβ ↦ by
    rw [stretchingPhi_monstarMap, stretchingPsi_monstarMap]
    simp only [PiLp.smul_apply, smul_eq_mul, unitDir_apply_zero, unitDir_apply_one,
      cos_pi_add', sin_pi_add', show 2 * (π + β) = 2 * β + 2 * π by ring, cos_add_two_pi,
      sin_add_two_pi]
    simpa using monstar_radial_dot_pos (s := -1) (by norm_num) hr0 hr1 hβ
  have hhm_neg : hm (-β₃) = 0 := by
    have hφ_even : stretchingPhi monstarMap (r • unitDir (π + -β₃)) =
        stretchingPhi monstarMap (r • unitDir (π + β₃)) := by
      simp [stretchingPhi_monstarMap, cos_pi_add', sin_pi_add', cos_neg, sin_neg]
    have hψ_odd : stretchingPsi monstarMap (r • unitDir (π + -β₃)) =
        -stretchingPsi monstarMap (r • unitDir (π + β₃)) := by
      simp [stretchingPsi_monstarMap, cos_pi_add', sin_pi_add', cos_neg, sin_neg]
    dsimp only [hm] at hhm_β₃ ⊢
    rw [mul_neg, sin_neg, cos_neg, hφ_even, hψ_odd]; linarith
  have hhm_0 : hm 0 = 0 := by
    dsimp only [hm]; simp [stretchingPhi_monstarMap, stretchingPsi_monstarMap]
  have hcross_shift : ∀ β,
      sin (2 * (π + β)) * stretchingPhi monstarMap (r • unitDir (π + β)) -
        cos (2 * (π + β)) * stretchingPsi monstarMap (r • unitDir (π + β)) = -hm β := fun β ↦ by
    dsimp only [hm]
    rw [show 2 * (π + β) = 2 * β + 2 * π by ring, sin_add_two_pi, cos_add_two_pi]; ring
  have hm1 : unitDir (2 * thetaMinus monstarMap (r • unitDir (π + -β₃))) =
      unitDir (2 * (π + -β₃)) := by
    rw [unitDir_two_mul_thetaMinus, thetaPlus_def, mul_div_cancel₀ _ two_ne_zero]
    refine (radial_minus_iff (hne _)).mpr
      ⟨by rw [hcross_shift, hhm_neg, neg_zero], hdm_pos (-β₃) ⟨by linarith, by linarith⟩⟩
  have hm2 : unitDir (2 * thetaMinus monstarMap (r • unitDir π)) = unitDir (2 * π) := by
    rw [unitDir_two_mul_thetaMinus, thetaPlus_def, mul_div_cancel₀ _ two_ne_zero,
      show (π : ℝ) = π + 0 by ring]
    refine (radial_minus_iff (hne _)).mpr
      ⟨by rw [hcross_shift, hhm_0, neg_zero], hdm_pos 0 ⟨by linarith [pi_pos], by positivity⟩⟩
  have hm3 : unitDir (2 * thetaMinus monstarMap (r • unitDir (π + β₃))) =
      unitDir (2 * (π + β₃)) := by
    rw [unitDir_two_mul_thetaMinus, thetaPlus_def, mul_div_cancel₀ _ two_ne_zero]
    refine (radial_minus_iff (hne _)).mpr
      ⟨by rw [hcross_shift, hhm_β₃, neg_zero], hdm_pos β₃ ⟨by linarith, by linarith⟩⟩
  refine ⟨hrem, ⟨-α₃, 0, α₃, by linarith [pi_pos], by linarith, hα₃_lt.1.trans' (by positivity),
      by linarith [pi_pos], hp1, hp2, hp3⟩,
    ⟨π + -β₃, π, π + β₃, by linarith [pi_pos], by linarith, by linarith, by linarith [pi_pos],
      hm1, hm2, hm3⟩⟩

end MonstarCounterexample

/-! ### Section 2: Continuum of Disjoint Monstar Leaves and Non-Equivalence to Fig. 1(a) -/

section MonstarLeaves

private noncomputable def monstarA (x z : ℝ) : ℝ := 1 + x / 2 - 8 * x * z ^ 2

private noncomputable def monstarB (x z : ℝ) : ℝ := 4 * (1 + x) * z

private noncomputable def monstarH (x z : ℝ) : ℝ :=
  monstarB x z / (monstarA x z + √(monstarA x z ^ 2 + monstarB x z ^ 2))

private noncomputable def monstarODEVec (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarPoint (-(q 0)) (q 1 - monstarH (q 0) (q 1))

private def monstarODEOpen : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 ∈ Ioo (-1 / 10) (1 / 10) ∧ q 1 ∈ Ioo (-1 / 5) (1 / 5)}

private lemma monstarA_pos_of_mem {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ monstarODEOpen) :
    4 / 5 < monstarA (q 0) (q 1) := by
  rcases hq with ⟨⟨hx1, hx2⟩, ⟨hz1, hz2⟩⟩
  dsimp only [monstarA]
  have hz2_lt : q 1 ^ 2 < 1 / 25 := by nlinarith
  have h8 : |8 * q 0 * q 1 ^ 2| ≤ 8 * (1 / 10) * (1 / 25) := by
    have : |q 0| ≤ 1 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg (sq_nonneg (q 1))]
    nlinarith
  linarith [(abs_le.mp h8).2]

private lemma isOpen_monstarODEOpen : IsOpen monstarODEOpen :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))

private lemma contDiffOn_monstarODEVec : ContDiffOn ℝ 1 monstarODEVec monstarODEOpen := by
  have pr0 : ContDiffOn ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) monstarODEOpen :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffOn
  have pr1 : ContDiffOn ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) monstarODEOpen :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffOn
  have hA : ContDiffOn ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) ↦ monstarA (q 0) (q 1))
      monstarODEOpen :=
    (contDiffOn_const.add (pr0.div_const 2)).sub ((contDiffOn_const.mul pr0).mul (pr1.pow 2))
  have hB : ContDiffOn ℝ 1 (fun q : EuclideanSpace ℝ (Fin 2) ↦ monstarB (q 0) (q 1))
      monstarODEOpen :=
    (contDiffOn_const.mul (contDiffOn_const.add pr0)).mul pr1
  have hsq : ContDiffOn ℝ 1 (fun q ↦ √(monstarA (q 0) (q 1) ^ 2 + monstarB (q 0) (q 1) ^ 2))
      monstarODEOpen :=
    ((hA.pow 2).add (hB.pow 2)).sqrt fun q hq ↦ by
      have ha := monstarA_pos_of_mem hq; positivity
  have hden : ∀ q ∈ monstarODEOpen,
      monstarA (q 0) (q 1) + √(monstarA (q 0) (q 1) ^ 2 + monstarB (q 0) (q 1) ^ 2) ≠ 0 :=
    fun q hq ↦ by
      have ha := monstarA_pos_of_mem hq
      linarith [sqrt_nonneg (monstarA (q 0) (q 1) ^ 2 + monstarB (q 0) (q 1) ^ 2)]
  have hH : ContDiffOn ℝ 1 (fun q ↦ monstarH (q 0) (q 1)) monstarODEOpen :=
    hB.div (hA.add hsq) hden
  rw [show monstarODEVec = fun q ↦
      -(q 0) • planarPoint 1 0 + (q 1 - monstarH (q 0) (q 1)) • planarPoint 0 1 from
    funext fun q ↦ planarPoint_eq_smul_add_smul _ _]
  exact (pr0.neg.smul contDiffOn_const).add ((pr1.sub hH).smul contDiffOn_const)

private lemma monstarH_bounds {x z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 20)
    (hz1 : -1 / 5 < z) (hz2 : z < 1 / 5) :
    (0 < z → (3 / 2) * z < monstarH x z ∧ monstarH x z < 3 * z) ∧
      (z < 0 → monstarH x z < (3 / 2) * z) := by
  have hz2_lt : z ^ 2 < 1 / 25 := by nlinarith
  have hA_lo : 123 / 125 < monstarA x z := by dsimp only [monstarA]; nlinarith
  have hA_hi : monstarA x z ≤ 41 / 40 := by dsimp only [monstarA]; nlinarith [sq_nonneg z]
  have hB_sq : monstarB x z ^ 2 < 16 * (21 / 20) ^ 2 * (1 / 25) := by
    dsimp only [monstarB]
    have : (4 * (1 + x)) ^ 2 ≤ (4 * (21 / 20 : ℝ)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (4 * (1 + x))]
  have hrad_lt : √(monstarA x z ^ 2 + monstarB x z ^ 2) < 27 / 20 := by
    have hsum : monstarA x z ^ 2 + monstarB x z ^ 2 < (27 / 20 : ℝ) ^ 2 := by nlinarith
    have := sqrt_lt_sqrt (by positivity) hsum; rwa [sqrt_sq (by norm_num)] at this
  set den : ℝ := monstarA x z + √(monstarA x z ^ 2 + monstarB x z ^ 2)
  have hden_pos : 0 < den := by
    dsimp only [den]; linarith [sqrt_nonneg (monstarA x z ^ 2 + monstarB x z ^ 2)]
  have hden_lt : den < 19 / 8 := by dsimp only [den]; linarith
  have hden_gt : 19 / 10 < den := by
    have : 19 / 20 < monstarA x z := by linarith
    have hle : monstarA x z ≤ √(monstarA x z ^ 2 + monstarB x z ^ 2) := calc
      monstarA x z = √(monstarA x z ^ 2) := (sqrt_sq (by linarith : 0 ≤ monstarA x z)).symm
      _ ≤ √(monstarA x z ^ 2 + monstarB x z ^ 2) :=
          sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    dsimp only [den]; linarith
  constructor
  · intro hz
    change 3 / 2 * z < monstarB x z / den ∧ monstarB x z / den < 3 * z
    dsimp only [monstarB]
    refine ⟨(lt_div_iff₀ hden_pos).mpr ?_, (div_lt_iff₀ hden_pos).mpr ?_⟩ <;> nlinarith
  · intro hz
    change monstarB x z / den < 3 / 2 * z
    dsimp only [monstarB]
    exact (div_lt_iff₀ hden_pos).mpr (by nlinarith)

private lemma monstarH_eq_slopeHPlus {x z : ℝ} (hx : 0 < x) :
    slopeHPlus monstarMap (planarPoint x (x * z)) = monstarH x z := by
  have hφ : stretchingPhi monstarMap (planarPoint x (x * z)) = x * monstarA x z := by
    rw [stretchingPhi_monstarMap]; simp [monstarA]; ring
  have hψ : stretchingPsi monstarMap (planarPoint x (x * z)) = x * monstarB x z := by
    rw [stretchingPsi_monstarMap]; simp [monstarB]; ring
  have hsqrt : √((x * monstarA x z) ^ 2 + (x * monstarB x z) ^ 2) =
      x * √(monstarA x z ^ 2 + monstarB x z ^ 2) := by
    rw [show (x * monstarA x z) ^ 2 + (x * monstarB x z) ^ 2 =
        x ^ 2 * (monstarA x z ^ 2 + monstarB x z ^ 2) by ring, sqrt_mul (sq_nonneg x),
      sqrt_sq hx.le]
  rw [slopeHPlus_def, hφ, hψ, hsqrt, monstarH]
  rw [show x * monstarA x z + x * √(monstarA x z ^ 2 + monstarB x z ^ 2) =
      x * (monstarA x z + √(monstarA x z ^ 2 + monstarB x z ^ 2)) by ring]
  exact mul_div_mul_left _ _ hx.ne'

private lemma monstar_sin_sub_cos_mul_slopeHPlus {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : p 0 ∈ Ioo (-1 : ℝ) 1) (hp1 : 0 < p 1) :
    sin (thetaPlus monstarMap p) - cos (thetaPlus monstarMap p) * slopeHPlus monstarMap p = 0 := by
  have hψ : 0 < stretchingPsi monstarMap p := by
    rw [stretchingPsi_monstarMap]; nlinarith [hp0.1]
  have hcos : cos (thetaPlus monstarMap p) ≠ 0 := by
    rw [thetaPlus_eq_arctan hψ.ne']
    exact (cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩).ne'
  rw [slopeHPlus_eq_of_psi_ne_zero hψ.ne', ← tan_thetaPlus_eq hψ.ne', tan_eq_sin_div_cos,
    mul_div_cancel₀ _ hcos, sub_self]

/-- **Continuum of monstar leaves approaching `0`**: for every open neighborhood
`U ⊆ openSquareNegOneOne` of `0`, there exists $x_0 \in (0, 1/40)$ such that for **every**
$z_0 \in (0, 1/10)$, the `maxRestrictedFoliation U monstarMap` leaf through $(x_0, x_0 z_0)$
contains a global forward trajectory converging to `0`. -/
theorem exists_monstar_leaf_converging_to_zero
    {U : Opens (EuclideanSpace ℝ (Fin 2))} (hU0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U)
    (hUsub : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ openSquareNegOneOne) :
    ∃ x₀ ∈ Ioo (0 : ℝ) (1 / 40), ∀ z₀ ∈ Ioo (0 : ℝ) (1 / 10),
      planarPoint x₀ (x₀ * z₀) ∈ remainingSet U monstarMap ∧
      ∃ η : ℝ → EuclideanSpace ℝ (Fin 2), η 0 = planarPoint x₀ (x₀ * z₀) ∧
        (∀ t : ℝ, 0 ≤ t →
          η t ∈ remainingSet U monstarMap ∧
          η t ∈ (maxRestrictedFoliation U monstarMap
            contDiff_monstarMap.contDiffOn).leafOf (planarPoint x₀ (x₀ * z₀))) ∧
        Tendsto η atTop (nhds 0) := by
  rcases Metric.isOpen_iff.mp U.isOpen 0 hU0 with ⟨R, hR_pos, hR_ball⟩
  set r : ℝ := min R (1 / 30)
  have hr_pos : 0 < r := lt_min hR_pos (by norm_num)
  have hr_le : r ≤ 1 / 30 := min_le_right R (1 / 30)
  have hr_ball : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ U :=
    (Metric.ball_subset_ball (min_le_left R (1 / 30))).trans hR_ball
  set x₀ : ℝ := r / 2
  have hx₀_pos : 0 < x₀ := half_pos hr_pos
  have hx₀_le : x₀ ≤ 1 / 60 := by dsimp only [x₀]; linarith
  refine ⟨x₀, ⟨hx₀_pos, by linarith⟩, fun z₀ ⟨hz₀_pos, hz₀_lt⟩ ↦ ?_⟩
  let q₀ : EuclideanSpace ℝ (Fin 2) := planarPoint x₀ z₀
  have hq₀_U : q₀ ∈ monstarODEOpen := by
    simp only [monstarODEOpen, mem_ofPred_eq, q₀, planarPoint_apply_zero, planarPoint_apply_one,
      mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | q 0 ∈ Icc 0 x₀ ∧ q 1 ∈ Icc 0 z₀}
  have hK_eq : K = (fun p : ℝ × ℝ ↦ planarPoint p.1 p.2) '' (Icc 0 x₀ ×ˢ Icc 0 z₀) := by
    ext q; constructor
    · rintro ⟨h1, h2⟩; exact ⟨(q 0, q 1), ⟨h1, h2⟩, planar_ext (by simp) (by simp)⟩
    · rintro ⟨⟨a, b⟩, ⟨h1, h2⟩, rfl⟩; simpa [K] using ⟨h1, h2⟩
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact (isCompact_Icc.prod isCompact_Icc).image
      (continuous_planarPoint.comp (continuous_fst.prodMk continuous_snd))
  have hK_sub : K ⊆ monstarODEOpen := fun q ⟨hq0, hq1⟩ ↦
    ⟨⟨by linarith [hq0.1], by linarith [hq0.2]⟩, ⟨by linarith [hq1.1], by linarith [hq1.2]⟩⟩
  let pr0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let pr1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hconst_exp : ∀ {T : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)},
      γ 0 = q₀ → (∀ s ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ γ u 0) (-(γ s 0)) (Ici 0) s) →
      ∀ u ∈ Ico 0 T, γ u 0 = x₀ * exp (-u) := fun {T γ} hγ0 hd0 u hu ↦ by
    have hm : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun v ↦ γ v 0 * exp v) 0 (Ici 0) s :=
      fun s hs ↦ by convert (hd0 s hs).mul (hasDerivAt_exp s).hasDerivWithinAt using 1; ring
    have heq : γ u 0 * exp u = x₀ := by
      rcases eq_or_lt_of_le hu.1 with rfl | hpos
      · simp [hγ0, q₀]
      · have hcont : ContinuousOn (fun v ↦ γ v 0 * exp v) (Icc 0 u) := fun s hs ↦
          ((hm s ⟨hs.1, hs.2.trans_lt hu.2⟩).continuousWithinAt).mono Icc_subset_Ici_self
        have hda : ∀ s ∈ Ioo 0 u, HasDerivAt (fun v ↦ γ v 0 * exp v) 0 s := fun s hs ↦
          (hm s ⟨hs.1.le, hs.2.trans hu.2⟩).hasDerivAt (Ici_mem_nhds hs.1)
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun v ↦ γ v 0 * exp v) (fun _ ↦ 0) hpos
          hcont hda
        have h0 : γ 0 0 * exp 0 = x₀ := by simp [hγ0, q₀]
        have hsub : γ u 0 * exp u - γ 0 0 * exp 0 = 0 := by
          have := mul_eq_zero_of_left hc.symm (u - 0)
          rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr hpos.ne')] at this
        linarith
    calc γ u 0 = (γ u 0 * exp u) * exp (-u) := by rw [mul_assoc, ← exp_add, add_neg_cancel,
          exp_zero, mul_one]
      _ = x₀ * exp (-u) := by rw [heq]
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)), 0 < T → γ 0 = q₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ monstarODEOpen ∧
        HasDerivWithinAt γ (monstarODEVec (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hsol t ht
    have hdiff0 : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ γ u 0) (-(γ s 0)) (Ici 0) s :=
      fun s hs ↦ by
        rw [show -(γ s 0) = pr0 (monstarODEVec (γ s)) by simp [pr0, monstarODEVec]]
        exact pr0.hasFDerivAt.comp_hasDerivWithinAt s (hsol s hs).2
    have hdiff1 : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt (fun u ↦ γ u 1) (γ s 1 - monstarH (γ s 0) (γ s 1)) (Ici s) s :=
      fun s hs ↦ by
        rw [show γ s 1 - monstarH (γ s 0) (γ s 1) = pr1 (monstarODEVec (γ s)) by
          simp [pr1, monstarODEVec]]
        exact (pr1.hasFDerivAt.comp_hasDerivWithinAt s (hsol s hs).2).mono
          (Ici_subset_Ici.mpr hs.1)
    have hx_bounds : ∀ s ∈ Ico 0 T, 0 ≤ γ s 0 ∧ γ s 0 ≤ x₀ := fun s hs ↦ by
      rw [hconst_exp hγ0 hdiff0 s hs]
      have hle : exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
      exact ⟨by positivity, by nlinarith⟩
    have hc1 : ContinuousOn (fun u ↦ γ u 1) (Ico 0 T) := fun s hs ↦
      (pr1.hasFDerivAt.comp_hasDerivWithinAt s (hsol s hs).2).continuousWithinAt.mono
        fun w hw ↦ hw.1
    have hy_le : γ t 1 ≤ z₀ := by
      refine ODE.le_of_hasDerivWithinAt_nonpos_of_gt hc1 hdiff1 (by simp [hγ0, q₀])
        (fun s hs hgt ↦ ?_) t ht
      have hmz := (monstarH_bounds (hx_bounds s hs).1
        ((hx_bounds s hs).2.trans (hx₀_le.trans (by norm_num)))
        (hsol s hs).1.2.1 (hsol s hs).1.2.2).1 (lt_trans hz₀_pos hgt)
      linarith [hmz.1]
    have hy_ge : 0 ≤ γ t 1 := by
      have hneg := ODE.le_of_hasDerivWithinAt_nonpos_of_gt (B := (0 : ℝ)) hc1.neg
        (fun s hs ↦ (hdiff1 s hs).neg)
        (by simp only [Pi.neg_apply]; rw [hγ0]
            simp only [q₀, planarPoint_apply_one, Left.neg_nonpos_iff]; exact hz₀_pos.le)
        (fun s hs hgt ↦ ?_) t ht
      · simp only [Pi.neg_apply] at hneg; linarith
      · simp only [Pi.neg_apply] at hgt
        have hmz := (monstarH_bounds (hx_bounds s hs).1
          ((hx_bounds s hs).2.trans (hx₀_le.trans (by norm_num)))
          (hsol s hs).1.2.1 (hsol s hs).1.2.2).2 (by linarith)
        linarith
    exact ⟨hx_bounds t ht, ⟨hy_ge, hy_le⟩⟩
  obtain ⟨γ_fwd, hγ_fwd0, hγ_fwd_sol, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping
    isOpen_monstarODEOpen contDiffOn_monstarODEVec hq₀_U hK_comp hK_sub htrap
  obtain ⟨J_loc, γ_loc, hJ_open, _, h0J, hγ_loc0, hγ_loc_sol, _, huniq_Ico, _⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_monstarODEOpen contDiffOn_monstarODEVec hq₀_U
  have hfwd_loc : ∀ t ∈ Ici (0 : ℝ), t ∈ J_loc ∧ γ_fwd t = γ_loc t := fun t ht ↦ by
    obtain ⟨hsub, heq⟩ := huniq_Ico (t + 1) γ_fwd (by linarith [show 0 ≤ t from ht]) hγ_fwd0
      fun s hs ↦ ⟨(hγ_fwd_sol s hs.1).1, (hγ_fwd_sol s hs.1).2.2.hasDerivWithinAt⟩
    exact ⟨hsub ⟨ht, by linarith⟩, heq ⟨ht, by linarith⟩⟩
  have hfwd_x : ∀ t ∈ Ici (0 : ℝ), γ_fwd t 0 = x₀ * exp (-t) := fun t ht ↦
    hconst_exp (T := t + 1) hγ_fwd0
      (fun s hs ↦ by
        rw [show -(γ_fwd s 0) = pr0 (monstarODEVec (γ_fwd s)) by simp [pr0, monstarODEVec]]
        exact pr0.hasFDerivAt.comp_hasDerivWithinAt s (hγ_fwd_sol s hs.1).2.2.hasDerivWithinAt)
      t ⟨ht, by linarith⟩
  have hfwd_z_pos : ∀ t ∈ Ici (0 : ℝ), 0 < γ_fwd t 1 := fun t ht ↦ by
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | ht_pos
    · simpa [hγ_fwd0, q₀] using hz₀_pos
    · let g : ℝ → ℝ := fun u ↦ γ_fwd u 1 * exp (2 * u)
      have hd : ∀ s ∈ Ici (0 : ℝ),
          HasDerivAt g ((3 * γ_fwd s 1 - monstarH (γ_fwd s 0) (γ_fwd s 1)) * exp (2 * s)) s :=
        fun s hs ↦ by
          have hs1 : HasDerivAt (fun u ↦ γ_fwd u 1)
              (γ_fwd s 1 - monstarH (γ_fwd s 0) (γ_fwd s 1)) s := by
            rw [show γ_fwd s 1 - monstarH (γ_fwd s 0) (γ_fwd s 1) =
                pr1 (monstarODEVec (γ_fwd s)) by simp [pr1, monstarODEVec]]
            exact pr1.hasFDerivAt.comp_hasDerivAt s (hγ_fwd_sol s hs).2.2
          have hexp : HasDerivAt (fun u ↦ exp (2 * u)) (2 * exp (2 * s)) s := by
            simpa [mul_comm] using ((hasDerivAt_id s).const_mul 2).exp
          convert hs1.mul hexp using 1; ring
      have hcont : ContinuousOn g (Icc 0 t) :=
        fun s hs ↦ (hd s hs.1).continuousAt.continuousWithinAt
      have hda : ∀ s ∈ Ioo 0 t,
          HasDerivAt g ((3 * γ_fwd s 1 - monstarH (γ_fwd s 0) (γ_fwd s 1)) * exp (2 * s)) s :=
        fun s hs ↦ hd s hs.1.le
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ ht_pos hcont hda
      have hge0 : 0 ≤ (3 * γ_fwd c 1 - monstarH (γ_fwd c 0) (γ_fwd c 1)) * exp (2 * c) := by
        have hc_mem := (hγ_fwd_sol c hc.1.le).2.1
        have hH : monstarH (γ_fwd c 0) (γ_fwd c 1) ≤ 3 * γ_fwd c 1 := by
          rcases eq_or_lt_of_le hc_mem.2.1 with h0 | hz_pos
          · simp [monstarH, monstarB, ← h0]
          · exact (monstarH_bounds hc_mem.1.1 ((hc_mem.1.2.trans hx₀_le).trans (by norm_num))
              (hγ_fwd_sol c hc.1.le).1.2.1 (hγ_fwd_sol c hc.1.le).1.2.2).1 hz_pos |>.2.le
        exact mul_nonneg (by linarith) (exp_pos _).le
      have hgt0 : 0 < g t := by
        have h0 : g 0 = z₀ := by simp [g, hγ_fwd0, q₀]
        have hdiff : 0 ≤ (g t - g 0) / (t - 0) := hslope ▸ hge0
        have hmul := mul_nonneg hdiff (sub_pos.mpr ht_pos).le
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ht_pos.ne')] at hmul; linarith
      exact pos_of_mul_pos_left hgt0 (exp_pos _).le
  let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ planarPoint (γ_loc s 0) (γ_loc s 0 * γ_loc s 1)
  have hη0 : η 0 = planarPoint x₀ (x₀ * z₀) := by simp [η, hγ_loc0, q₀]
  have hη_ball : ∀ {x z : ℝ}, 0 < x → x ≤ x₀ → 0 < z → z < 1 / 10 →
      planarPoint x (x * z) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    intro x z hx_p hx_l hz_p hz_l
    rw [Metric.mem_ball, dist_zero_right, norm_fin_two, planarPoint_apply_zero,
      planarPoint_apply_one]
    have hsq : x ^ 2 + (x * z) ^ 2 < r ^ 2 := by
      have hz2 : 1 + z ^ 2 < 4 := by nlinarith
      have hx2 : x ^ 2 ≤ x₀ ^ 2 := by nlinarith
      have hx0r : 4 * x₀ ^ 2 = r ^ 2 := by dsimp only [x₀]; ring
      have h1 : x ^ 2 * (1 + z ^ 2) ≤ x₀ ^ 2 * (1 + z ^ 2) :=
        mul_le_mul_of_nonneg_right hx2 (by positivity)
      have h2 : x₀ ^ 2 * (1 + z ^ 2) < x₀ ^ 2 * 4 :=
        mul_lt_mul_of_pos_left hz2 (sq_pos_of_pos hx₀_pos)
      linarith [show x ^ 2 + (x * z) ^ 2 = x ^ 2 * (1 + z ^ 2) by ring]
    have := sqrt_lt_sqrt (by positivity) hsq; rwa [sqrt_sq hr_pos.le] at this
  have hη_rem_of : ∀ {p : EuclideanSpace ℝ (Fin 2)},
      p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r → 0 < p 1 →
      p ∈ remainingSet U monstarMap := by
    intro p hpB hp1
    have hpU : p ∈ (U : Set (EuclideanSpace ℝ (Fin 2))) := hr_ball hpB
    have hpSq := hUsub hpU
    change p ∈ openSquareNegOneOne at hpSq
    rw [mem_openSquareNegOneOne_iff] at hpSq
    refine (mem_remainingSet_iff U monstarMap p).mpr ⟨hpU, Or.inr ?_⟩
    rw [stretchingPsi_monstarMap]; nlinarith [hpSq.1.1]
  have hrem0 : planarPoint x₀ (x₀ * z₀) ∈ remainingSet U monstarMap :=
    hη_rem_of (hη_ball hx₀_pos le_rfl hz₀_pos hz₀_lt) (by simpa using mul_pos hx₀_pos hz₀_pos)
  have hcont_loc0 : ContinuousAt γ_loc 0 := (hγ_loc_sol 0 h0J).2.continuousAt
  have h0c : ContinuousAt (fun s ↦ γ_loc s 0) 0 := pr0.continuous.continuousAt.comp hcont_loc0
  have h1c : ContinuousAt (fun s ↦ γ_loc s 1) 0 := pr1.continuous.continuousAt.comp hcont_loc0
  have hcont_η0 : ContinuousAt η 0 :=
    continuous_planarPoint.continuousAt.comp (h0c.prodMk (h0c.mul h1c))
  have h0p : (0 : ℝ) < γ_loc 0 0 := by simp [hγ_loc0, q₀, hx₀_pos]
  have h0u : γ_loc 0 0 < 2 * x₀ := by simp [hγ_loc0, q₀]; linarith
  have h1p : (0 : ℝ) < γ_loc 0 1 := by simp [hγ_loc0, q₀, hz₀_pos]
  have h1u : γ_loc 0 1 < 1 / 10 := by simpa [hγ_loc0, q₀] using hz₀_lt
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ J_loc ∧ 0 < γ_loc s 0 ∧ γ_loc s 0 < 2 * x₀ ∧
      0 < γ_loc s 1 ∧ γ_loc s 1 < 1 / 10 ∧ η s ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    filter_upwards [hJ_open.mem_nhds h0J, h0c.eventually (Ioi_mem_nhds h0p),
      h0c.eventually (Iio_mem_nhds h0u), h1c.eventually (Ioi_mem_nhds h1p),
      h1c.eventually (Iio_mem_nhds h1u),
      hcont_η0.eventually (Metric.isOpen_ball.mem_nhds
        (hη0 ▸ hη_ball hx₀_pos le_rfl hz₀_pos hz₀_lt))] with s h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨hrem0, η, hη0, fun t ht ↦ ?_, ?_⟩
  · have hmem_s : ∀ s ∈ Ioo (-ε) (t + 1), s ∈ J_loc ∧ 0 < γ_loc s 0 ∧ γ_loc s 0 < 1 ∧
        0 < γ_loc s 1 ∧ η s ∈ remainingSet U monstarMap := fun s hs ↦ by
      rcases lt_or_ge s 0 with hs_neg | hs_nn
      · have hdist : dist s 0 < ε := by
          rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨hs.1, by linarith⟩
        rcases hε hdist with ⟨hJ, hx_p, hx_2, hz_p, _, hball⟩
        exact ⟨hJ, hx_p, by linarith, hz_p,
          hη_rem_of hball (by simpa [η] using mul_pos hx_p hz_p)⟩
      · obtain ⟨hJ, heq⟩ := hfwd_loc s hs_nn
        have hk := (hγ_fwd_sol s hs_nn).2.1
        have hz_p := hfwd_z_pos s hs_nn
        have hx_p : 0 < γ_fwd s 0 := by rw [hfwd_x s hs_nn]; positivity
        rw [heq] at hk hz_p hx_p
        exact ⟨hJ, hx_p, by linarith [hk.1.2], hz_p,
          hη_rem_of (hη_ball hx_p hk.1.2 hz_p (hk.2.2.trans_lt hz₀_lt))
            (by simpa [η] using mul_pos hx_p hz_p)⟩
    have hη_deriv : ∀ s ∈ Ioo (-ε) (t + 1),
        HasDerivAt η (-(γ_loc s 0) • planarPoint 1 (monstarH (γ_loc s 0) (γ_loc s 1))) s := by
      intro s hs
      have hsol := (hγ_loc_sol s (hmem_s s hs).1).2
      have hd0 : HasDerivAt (fun u ↦ γ_loc u 0) (-(γ_loc s 0)) s := by
        rw [show -(γ_loc s 0) = pr0 (monstarODEVec (γ_loc s)) by simp [pr0, monstarODEVec]]
        exact pr0.hasFDerivAt.comp_hasDerivAt s hsol
      have hd1 : HasDerivAt (fun u ↦ γ_loc u 1)
          (γ_loc s 1 - monstarH (γ_loc s 0) (γ_loc s 1)) s := by
        rw [show γ_loc s 1 - monstarH (γ_loc s 0) (γ_loc s 1) =
            pr1 (monstarODEVec (γ_loc s)) by simp [pr1, monstarODEVec]]
        exact pr1.hasFDerivAt.comp_hasDerivAt s hsol
      have hdprod : HasDerivAt (fun u ↦ γ_loc u 0 * γ_loc u 1)
          (-(γ_loc s 0) * monstarH (γ_loc s 0) (γ_loc s 1)) s := by
        convert hd0.mul hd1 using 1; ring
      have hc0 := hd0.smul_const (planarPoint 1 0)
      have hc1 := hdprod.smul_const (planarPoint 0 1)
      convert hc0.add hc1 using 1
      · ext u i; fin_cases i <;> simp [η]
      · apply planar_ext <;> simp
    have hη_c1 : ContDiffOn ℝ 1 η (Ioo (-ε) (t + 1)) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun s hs ↦ (hη_deriv s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      have hcont_γ : ContinuousOn γ_loc (Ioo (-ε) (t + 1)) := fun s hs ↦
        (hγ_loc_sol s (hmem_s s hs).1).2.continuousAt.continuousWithinAt
      have hcont_vec : ContinuousOn (fun s ↦ monstarODEVec (γ_loc s)) (Ioo (-ε) (t + 1)) :=
        contDiffOn_monstarODEVec.continuousOn.comp hcont_γ
          fun s hs ↦ (hγ_loc_sol s (hmem_s s hs).1).1
      have hcont_H : ContinuousOn (fun s ↦ monstarH (γ_loc s 0) (γ_loc s 1)) (Ioo (-ε) (t + 1)) :=
        ((pr1.continuous.comp_continuousOn hcont_γ).sub
          (pr1.continuous.comp_continuousOn hcont_vec)).congr
          fun s _ ↦ by simp [pr1, monstarODEVec]
      have hcont_d : ContinuousOn
          (fun s ↦ -(γ_loc s 0) • planarPoint 1 (monstarH (γ_loc s 0) (γ_loc s 1)))
          (Ioo (-ε) (t + 1)) :=
        (pr0.continuous.comp_continuousOn hcont_γ).neg.smul
          (continuous_planarPoint.comp_continuousOn (continuousOn_const.prodMk hcont_H))
      exact hcont_d.congr fun s hs ↦ (hη_deriv s hs).deriv
    have hη_ode : ∀ s ∈ Ioo (-ε) (t + 1),
        sin (thetaPlus monstarMap (η s)) * deriv η s 0 -
          cos (thetaPlus monstarMap (η s)) * deriv η s 1 = 0 := fun s hs ↦ by
      rcases hmem_s s hs with ⟨_, hx_p, _, hz_p, hrem_s⟩
      rw [(hη_deriv s hs).deriv]
      simp only [PiLp.smul_apply, planarPoint_apply_zero, planarPoint_apply_one, smul_eq_mul,
        mul_one]
      have hpSq := hUsub ((mem_remainingSet_iff U monstarMap _).mp hrem_s).1
      change η s ∈ openSquareNegOneOne at hpSq
      rw [mem_openSquareNegOneOne_iff] at hpSq
      have hη1 : 0 < η s 1 := by simp [η, mul_pos hx_p hz_p]
      have h0 := monstar_sin_sub_cos_mul_slopeHPlus (p := η s) hpSq.1 hη1
      have hsl : slopeHPlus monstarMap (η s) = monstarH (γ_loc s 0) (γ_loc s 1) := by
        change slopeHPlus monstarMap (planarPoint (γ_loc s 0) (γ_loc s 0 * γ_loc s 1)) = _
        exact monstarH_eq_slopeHPlus hx_p
      rw [hsl] at h0
      linear_combination -(γ_loc s 0) * h0
    have hη_ne : ∀ s ∈ Ioo (-ε) (t + 1), deriv η s ≠ 0 := fun s hs h0 ↦ by
      have h00 := congrArg (· 0) h0
      rw [(hη_deriv s hs).deriv] at h00
      simp only [PiLp.smul_apply, planarPoint_apply_zero, smul_eq_mul, mul_one] at h00
      have hz : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
      rw [hz, neg_eq_zero] at h00
      exact (hmem_s s hs).2.1.ne' h00
    have ht_Ioo : t ∈ Ioo (-ε) (t + 1) := ⟨by linarith, by linarith⟩
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-ε) (t + 1) := ⟨by linarith, by linarith⟩
    have hleaf := mem_leafOf_ofAngleField_of_ode (hF := contDiff_monstarMap.contDiffOn.of_le
        one_le_two) (θ := thetaPlus monstarMap) (fun p _ ↦ thetaPlus_mem_Ico monstarMap p)
      (contDiffOn_unitDir_two_mul_thetaPlus contDiff_monstarMap.contDiffOn) hη_c1
      (fun s hs ↦ (hmem_s s hs).2.2.2.2) hη_ne hη_ode h0_Ioo ht_Ioo
    rw [← maxRestrictedFoliation_def U monstarMap contDiff_monstarMap.contDiffOn, hη0] at hleaf
    exact ⟨(hmem_s t ht_Ioo).2.2.2.2, hleaf⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun t : ℝ ↦ 2 * x₀ * exp (-t)) atTop (nhds 0) := by
      simpa using (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (2 * x₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_fin_two]
    have heq := (hfwd_loc t ht).2
    have hx_eq : γ_loc t 0 = x₀ * exp (-t) := heq ▸ hfwd_x t ht
    have hk := (hγ_fwd_sol t ht).2.1
    rw [heq] at hk
    have hz_nonneg : 0 ≤ γ_loc t 1 := hk.2.1
    have hz_le : γ_loc t 1 ≤ 1 / 10 := hk.2.2.trans hz₀_lt.le
    have hsq : η t 0 ^ 2 + η t 1 ^ 2 ≤ (2 * x₀ * exp (-t)) ^ 2 := by
      simp only [η, planarPoint_apply_zero, planarPoint_apply_one, hx_eq]
      have hz2 : γ_loc t 1 ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (x₀ * exp (-t))]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma curve_deriv_prop_of_mem_maxLeaf {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hUsub : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ openSquareNegOneOne)
    (_hγ_c1 : ContDiffOn ℝ 1 γ (Ioo a b))
    (hγ : ∀ t ∈ Ioo a b, γ t ∈ remainingSet U monstarMap ∧ deriv γ t ≠ 0 ∧
      lineAngle (deriv γ t) = (maxRestrictedFoliation U monstarMap
        contDiff_monstarMap.contDiffOn).thetaField (γ t))
    {s : ℝ} (hs : s ∈ Ioo a b) (hy : 0 < γ s 1) :
    deriv γ s 0 ≠ 0 ∧ deriv γ s 1 = slopeHPlus monstarMap (γ s) * deriv γ s 0 ∧
      0 < slopeHPlus monstarMap (γ s) := by
  have hpSq := hUsub ((mem_remainingSet_iff U monstarMap _).mp (hγ s hs).1).1
  change γ s ∈ openSquareNegOneOne at hpSq
  rw [mem_openSquareNegOneOne_iff] at hpSq
  have hψ_pos : 0 < stretchingPsi monstarMap (γ s) := by
    rw [stretchingPsi_monstarMap]; nlinarith [hpSq.1.1]
  have hθ_eq : (maxRestrictedFoliation U monstarMap
      contDiff_monstarMap.contDiffOn).thetaField (γ s) = thetaPlus monstarMap (γ s) :=
    maxRestrictedFoliation_thetaField_of_mem contDiff_monstarMap.contDiffOn (hγ s hs).1
  have hla := (hγ s hs).2.2.trans hθ_eq
  have hsin_sub : sin (thetaPlus monstarMap (γ s)) * deriv γ s 0 -
      cos (thetaPlus monstarMap (γ s)) * deriv γ s 1 = 0 :=
    (lineAngle_eq_iff_sin_mul_sub_cos_mul_eq_zero (hγ s hs).2.1
      (thetaPlus_mem_Ico monstarMap (γ s))).mp hla
  have hcos_pos : 0 < cos (thetaPlus monstarMap (γ s)) := by
    rw [thetaPlus_eq_arctan hψ_pos.ne']
    exact cos_pos_of_mem_Ioo ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩
  have htan : sin (thetaPlus monstarMap (γ s)) =
      cos (thetaPlus monstarMap (γ s)) * slopeHPlus monstarMap (γ s) := by
    rw [slopeHPlus_eq_of_psi_ne_zero hψ_pos.ne', ← tan_thetaPlus_eq hψ_pos.ne',
      tan_eq_sin_div_cos, mul_div_cancel₀ _ hcos_pos.ne']
  have hslope_eq : deriv γ s 1 = slopeHPlus monstarMap (γ s) * deriv γ s 0 := by
    rw [htan] at hsin_sub
    have hmul : cos (thetaPlus monstarMap (γ s)) *
        (slopeHPlus monstarMap (γ s) * deriv γ s 0 - deriv γ s 1) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul).resolve_left hcos_pos.ne']
  have hx_ne : deriv γ s 0 ≠ 0 := fun h0 ↦
    (hγ s hs).2.1 (planar_ext h0 (by rw [hslope_eq, h0, mul_zero]; rfl))
  have hsl_pos : 0 < slopeHPlus monstarMap (γ s) := by
    rw [slopeHPlus_eq_of_psi_ne_zero hψ_pos.ne']
    have h1 : |stretchingPhi monstarMap (γ s)| <
        √(stretchingPhi monstarMap (γ s) ^ 2 + stretchingPsi monstarMap (γ s) ^ 2) := by
      rw [← sqrt_sq_eq_abs]
      exact sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hψ_pos))
    exact div_pos (by linarith [le_abs_self (stretchingPhi monstarMap (γ s))]) hψ_pos
  exact ⟨hx_ne, hslope_eq, hsl_pos⟩

private lemma curve_coord_hasDerivAt {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b s : ℝ}
    (hγ_c1 : ContDiffOn ℝ 1 γ (Ioo a b)) (hs : s ∈ Ioo a b) (i : Fin 2) :
    HasDerivAt (fun t ↦ γ t i) (deriv γ s i) s := by
  have hd : HasDerivAt γ (deriv γ s) s :=
    ((hγ_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
  let pr : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
  exact pr.hasFDerivAt.comp_hasDerivAt s hd

/-- **Disjointness of the monstar leaves**: for any open `U ⊆ openSquareNegOneOne`,
$x_0 \in (0, 1/40)$, $z_1 \in (0, 1/10)$, and $z_2 \ne z_1$, the points $(x_0, x_0 z_1)$ and
$(x_0, x_0 z_2)$ lie on **disjoint** leaves of `maxRestrictedFoliation U monstarMap`. -/
theorem disjoint_monstar_leaves
    {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (hUsub : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ openSquareNegOneOne)
    {x₀ z₁ z₂ : ℝ} (hx₀ : x₀ ∈ Ioo 0 (1 / 40)) (hz₁ : z₁ ∈ Ioo 0 (1 / 10))
    (hne : z₁ ≠ z₂)
    (hp₁ : planarPoint x₀ (x₀ * z₁) ∈ remainingSet U monstarMap) :
    planarPoint x₀ (x₀ * z₂) ∉
      (maxRestrictedFoliation U monstarMap contDiff_monstarMap.contDiffOn).leafOf
        (planarPoint x₀ (x₀ * z₁)) := by
  intro hmem
  set f := maxRestrictedFoliation U monstarMap contDiff_monstarMap.contDiffOn
  obtain ⟨γ, a₀, b₀, s₁, s₂, hab₀, hγ_c1, hγ_prop, hs₁, hs₂, hγ₁, hγ₂⟩ :=
    f.leafOf_subset_curve hp₁ hmem
  have hs_ne : s₁ ≠ s₂ := fun heq ↦ by
    have h1 := congrArg (· 1) (hγ₁.symm.trans (congrArg γ heq |>.trans hγ₂))
    simp only [planarPoint_apply_one] at h1
    exact hne (mul_left_cancel₀ hx₀.1.ne' h1)
  have hreparam : ∃ (μ : ℝ → EuclideanSpace ℝ (Fin 2)) (a b t₁ t₂ : ℝ),
      a < t₁ ∧ t₁ < t₂ ∧ t₂ < b ∧ ContDiffOn ℝ 1 μ (Ioo a b) ∧
        (∀ t ∈ Ioo a b, μ t ∈ remainingSet U monstarMap ∧ deriv μ t ≠ 0 ∧
          lineAngle (deriv μ t) = f.thetaField (μ t)) ∧
        μ t₁ = planarPoint x₀ (x₀ * z₁) ∧ μ t₂ = planarPoint x₀ (x₀ * z₂) := by
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · exact ⟨γ, a₀, b₀, s₁, s₂, hs₁.1, hlt, hs₂.2, hγ_c1, hγ_prop, hγ₁, hγ₂⟩
    · refine ⟨fun t ↦ γ (-t), -b₀, -a₀, -s₁, -s₂, by linarith [hs₁.2], by linarith,
        by linarith [hs₂.1], hγ_c1.comp contDiff_neg.contDiffOn fun t ht ↦
          ⟨by linarith [ht.2], by linarith [ht.1]⟩, fun t ht ↦ ?_, by simp [hγ₁], by simp [hγ₂]⟩
      have hnt : -t ∈ Ioo a₀ b₀ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hd_γ : HasDerivAt γ (deriv γ (-t)) (-t) :=
        ((hγ_c1.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hnt)).hasDerivAt
      have hd_neg : HasDerivAt (fun r ↦ γ (-r)) (-deriv γ (-t)) t := by
        rw [show -deriv γ (-t) = (-1 : ℝ) • deriv γ (-t) by simp]
        exact hd_γ.scomp t (hasDerivAt_neg t)
      rw [hd_neg.deriv, neg_ne_zero,
        show -deriv γ (-t) = (-1 : ℝ) • deriv γ (-t) by simp, lineAngle_smul (by norm_num)]
      exact hγ_prop (-t) hnt
  rcases hreparam with ⟨μ, a, b, t₁, t₂, hat₁, ht₁₂, ht₂b, hμ_c1, hμ_prop, hμ₁, hμ₂⟩
  have hIcc_sub : Icc t₁ t₂ ⊆ Ioo a b := fun t ht ↦ ⟨hat₁.trans_le ht.1, ht.2.trans_lt ht₂b⟩
  have hμ_cont : ContinuousOn μ (Ioo a b) := hμ_c1.continuousOn
  have hμd_cont : ContinuousOn (deriv μ) (Ioo a b) :=
    hμ_c1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  let A : Set ℝ := {t ∈ Icc t₁ t₂ | μ t 1 ≤ 0}
  by_cases hA : A = ∅
  · have hy_pos : ∀ t ∈ Icc t₁ t₂, 0 < μ t 1 := fun t ht ↦ by
      by_contra hle; exact Set.eq_empty_iff_forall_notMem.mp hA t ⟨ht, not_lt.mp hle⟩
    have hcont0 : ContinuousOn (fun t ↦ μ t 0) (Icc t₁ t₂) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn (hμ_cont.mono hIcc_sub)
    have hda0 : ∀ s ∈ Ioo t₁ t₂, HasDerivAt (fun t ↦ μ t 0) (deriv μ s 0) s :=
      fun s hs ↦ curve_coord_hasDerivAt hμ_c1 (hIcc_sub ⟨hs.1.le, hs.2.le⟩) 0
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ μ t 0) _ ht₁₂ hcont0 hda0
    have hx_eq : μ t₂ 0 - μ t₁ 0 = 0 := by simp [hμ₁, hμ₂]
    rw [hx_eq, zero_div] at hslope
    exact (curve_deriv_prop_of_mem_maxLeaf hUsub hμ_c1 hμ_prop (hIcc_sub ⟨hc.1.le, hc.2.le⟩)
      (hy_pos c ⟨hc.1.le, hc.2.le⟩)).1 hslope
  · have hA_ne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hA
    have hA_closed : IsClosed A :=
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp_continuousOn
        (hμ_cont.mono hIcc_sub)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set tstar : ℝ := sInf A
    have htstar_mem : tstar ∈ A := hA_closed.csInf_mem hA_ne ⟨t₁, fun _ ht ↦ ht.1.1⟩
    have htstar_gt : t₁ < tstar := lt_of_le_of_ne htstar_mem.1.1 fun heq ↦ by
      have hle : μ t₁ 1 ≤ 0 := heq ▸ htstar_mem.2
      have hpos : 0 < μ t₁ 1 := by rw [hμ₁]; simp [mul_pos hx₀.1 hz₁.1]
      linarith
    have hy_pos_Ico : ∀ t ∈ Ico t₁ tstar, 0 < μ t 1 := fun t ht ↦ by
      by_contra hle
      exact (not_le_of_gt ht.2) (csInf_le ⟨t₁, fun _ h ↦ h.1.1⟩
        ⟨⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩, not_lt.mp hle⟩)
    have hx'_ne : ∀ t ∈ Ico t₁ tstar, deriv μ t 0 ≠ 0 := fun t ht ↦
      (curve_deriv_prop_of_mem_maxLeaf hUsub hμ_c1 hμ_prop
        (hIcc_sub ⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩) (hy_pos_Ico t ht)).1
    have hderiv0_cont : ContinuousOn (fun t ↦ deriv μ t 0) (Ico t₁ tstar) :=
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn
        (hμd_cont.mono fun t ht ↦ hIcc_sub ⟨ht.1, ht.2.le.trans htstar_mem.1.2⟩)
    have hconst_sign : (∀ t ∈ Ico t₁ tstar, 0 < deriv μ t 0) ∨
        (∀ t ∈ Ico t₁ tstar, deriv μ t 0 < 0) := by
      rcases lt_trichotomy (deriv μ t₁ 0) 0 with hneg1 | hzero1 | hpos1
      · refine Or.inr fun t ht ↦ ?_
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with h0 | hpos_t
        · exact hx'_ne t ht h0.symm
        · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1
            (hderiv0_cont.mono fun w hw ↦ ⟨hw.1, hw.2.trans_lt ht.2⟩) ⟨hneg1.le, hpos_t.le⟩
          exact hx'_ne s ⟨hs.1, hs.2.trans_lt ht.2⟩ hs0
      · exact absurd hzero1 (hx'_ne t₁ ⟨le_rfl, htstar_gt⟩)
      · refine Or.inl fun t ht ↦ ?_
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with h0 | hneg_t
        · exact hx'_ne t ht h0
        · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1
            (hderiv0_cont.mono fun w hw ↦ ⟨hw.1, hw.2.trans_lt ht.2⟩) ⟨hneg_t.le, hpos1.le⟩
          exact hx'_ne s ⟨hs.1, hs.2.trans_lt ht.2⟩ hs0
    rcases hconst_sign with hpos_dx | hneg_dx
    · have hcont1 : ContinuousOn (fun t ↦ μ t 1) (Icc t₁ tstar) :=
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp_continuousOn
          (hμ_cont.mono fun t ht ↦ hIcc_sub ⟨ht.1, ht.2.trans htstar_mem.1.2⟩)
      have hda1 : ∀ s ∈ Ioo t₁ tstar, HasDerivAt (fun t ↦ μ t 1) (deriv μ s 1) s :=
        fun s hs ↦ curve_coord_hasDerivAt hμ_c1
          (hIcc_sub ⟨hs.1.le, hs.2.le.trans htstar_mem.1.2⟩) 1
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ μ t 1) _ htstar_gt hcont1 hda1
      have hc_mem : c ∈ Ico t₁ tstar := ⟨hc.1.le, hc.2⟩
      have hcp := curve_deriv_prop_of_mem_maxLeaf hUsub hμ_c1 hμ_prop
        (hIcc_sub ⟨hc_mem.1, hc_mem.2.le.trans htstar_mem.1.2⟩) (hy_pos_Ico c hc_mem)
      have hdc_pos : 0 < deriv μ c 1 := hcp.2.1 ▸ mul_pos hcp.2.2 (hpos_dx c hc_mem)
      have hgt : μ t₁ 1 < μ tstar 1 := by
        have hpos : 0 < (μ tstar 1 - μ t₁ 1) / (tstar - t₁) := hslope ▸ hdc_pos
        linarith [(div_pos_iff_of_pos_right (sub_pos.mpr htstar_gt)).mp hpos]
      have hy₁ : 0 < μ t₁ 1 := by rw [hμ₁]; simp [mul_pos hx₀.1 hz₁.1]
      linarith [htstar_mem.2]
    · have hx_lt_Ioc : ∀ t ∈ Ioc t₁ tstar, μ t 0 < x₀ := fun t ht ↦ by
        have hcont0 : ContinuousOn (fun s ↦ μ s 0) (Icc t₁ t) :=
          (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn
            (hμ_cont.mono fun s hs ↦ hIcc_sub ⟨hs.1, hs.2.trans (ht.2.trans htstar_mem.1.2)⟩)
        have hda0 : ∀ s ∈ Ioo t₁ t, HasDerivAt (fun u ↦ μ u 0) (deriv μ s 0) s :=
          fun s hs ↦ curve_coord_hasDerivAt hμ_c1
            (hIcc_sub ⟨hs.1.le, hs.2.le.trans (ht.2.trans htstar_mem.1.2)⟩) 0
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ μ s 0) _ ht.1 hcont0 hda0
        have hneg : (μ t 0 - μ t₁ 0) / (t - t₁) < 0 :=
          hslope ▸ hneg_dx c ⟨hc.1.le, hc.2.trans_le ht.2⟩
        have hsub : μ t 0 - μ t₁ 0 < 0 :=
          (div_neg_iff.mp hneg).elim (fun h ↦ absurd h.2 (by linarith [ht.1])) (fun h ↦ h.1)
        have h1 : μ t₁ 0 = x₀ := by simp [hμ₁]
        linarith
      have hx_le_Icc : ∀ t ∈ Icc t₁ tstar, μ t 0 ≤ x₀ := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · simp [hμ₁]
        · exact (hx_lt_Ioc t ⟨hgt, ht.2⟩).le
      let C : Set ℝ := {t ∈ Icc t₁ tstar | μ t 0 ≤ 0 ∨ (3 / 20) * μ t 0 ≤ μ t 1}
      have hC_empty : C = ∅ := by
        by_contra hC_ne
        have hC_nonempty : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hC_ne
        have hC_closed : IsClosed C := by
          have hc0 : ContinuousOn (fun t ↦ μ t 0) (Icc t₁ tstar) :=
            (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn
              (hμ_cont.mono fun t ht ↦ hIcc_sub ⟨ht.1, ht.2.trans htstar_mem.1.2⟩)
          have hc_diff : ContinuousOn (fun t ↦ (3 / 20 : ℝ) * μ t 0 - μ t 1) (Icc t₁ tstar) :=
            (continuousOn_const.mul hc0).sub
              ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp_continuousOn
                (hμ_cont.mono fun t ht ↦ hIcc_sub ⟨ht.1, ht.2.trans htstar_mem.1.2⟩))
          have hC_eq : C = (Icc t₁ tstar ∩ (fun t ↦ μ t 0) ⁻¹' Iic 0) ∪
              (Icc t₁ tstar ∩ (fun t ↦ (3 / 20 : ℝ) * μ t 0 - μ t 1) ⁻¹' Iic 0) := by
            ext t; simp only [C, mem_union, mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq,
              sub_nonpos]
            exact ⟨fun ⟨ht, h⟩ ↦ h.imp (fun h0 ↦ ⟨ht, h0⟩) (fun h1 ↦ ⟨ht, h1⟩),
              fun h ↦ h.elim (fun ⟨ht, h0⟩ ↦ ⟨ht, Or.inl h0⟩) (fun ⟨ht, h1⟩ ↦ ⟨ht, Or.inr h1⟩)⟩
          rw [hC_eq]
          exact (hc0.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
            (hc_diff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        set sstar : ℝ := sInf C
        have hsstar_mem : sstar ∈ C := hC_closed.csInf_mem hC_nonempty ⟨t₁, fun _ ht ↦ ht.1.1⟩
        have hsstar_gt : t₁ < sstar := lt_of_le_of_ne hsstar_mem.1.1 fun heq ↦ by
          have hmem1 : t₁ ∈ C := heq ▸ hsstar_mem
          have h10 : μ t₁ 0 = x₀ := by simp [hμ₁]
          have h11 : μ t₁ 1 = x₀ * z₁ := by simp [hμ₁]
          rcases hmem1.2 with h0 | h1
          · linarith [hx₀.1]
          · rw [h10, h11] at h1; nlinarith [hx₀.1, hz₁.2]
        have hIco_ok : ∀ t ∈ Ico t₁ sstar,
            0 < μ t 0 ∧ μ t 0 ≤ x₀ ∧ 0 < μ t 1 ∧ μ t 1 < (3 / 20) * μ t 0 := fun t ht ↦ by
          have hnot : t ∉ C := fun hmem ↦ (not_le_of_gt ht.2) (csInf_le ⟨t₁, fun _ h ↦ h.1.1⟩ hmem)
          have hcond : 0 < μ t 0 ∧ μ t 1 < (3 / 20) * μ t 0 := by
            simp only [C, mem_ofPred_eq, not_and, not_or, not_le] at hnot
            exact hnot ⟨ht.1, ht.2.le.trans hsstar_mem.1.2⟩
          exact ⟨hcond.1, hx_le_Icc t ⟨ht.1, ht.2.le.trans hsstar_mem.1.2⟩,
            hy_pos_Ico t ⟨ht.1, ht.2.trans_le hsstar_mem.1.2⟩, hcond.2⟩
        let Q : ℝ → ℝ := fun t ↦ μ t 1 / μ t 0
        have hQ_deriv : ∀ t ∈ Ico t₁ sstar,
            HasDerivAt Q ((deriv μ t 1 * μ t 0 - μ t 1 * deriv μ t 0) / μ t 0 ^ 2) t ∧
              (deriv μ t 1 * μ t 0 - μ t 1 * deriv μ t 0) / μ t 0 ^ 2 < 0 := fun t ht ↦ by
          rcases hIco_ok t ht with ⟨hx_p, hx_u, hy_p, hlin⟩
          have ht_ab := hIcc_sub ⟨ht.1, ht.2.le.trans (hsstar_mem.1.2.trans htstar_mem.1.2)⟩
          refine ⟨(curve_coord_hasDerivAt hμ_c1 ht_ab 1).div
            (curve_coord_hasDerivAt hμ_c1 ht_ab 0) hx_p.ne', ?_⟩
          have hcp := curve_deriv_prop_of_mem_maxLeaf hUsub hμ_c1 hμ_prop ht_ab hy_p
          set z : ℝ := μ t 1 / μ t 0
          have hz_pos : 0 < z := div_pos hy_p hx_p
          have hz_lt : z < 3 / 20 := (div_lt_iff₀ hx_p).mpr hlin
          have hpt : μ t = planarPoint (μ t 0) (μ t 0 * z) := by
            apply planar_ext <;> [simp; simp [z, mul_div_cancel₀ _ hx_p.ne']]
          have hsl : slopeHPlus monstarMap (μ t) = monstarH (μ t 0) z := by
            conv_lhs => rw [hpt]
            exact monstarH_eq_slopeHPlus hx_p
          have hH_gt : (3 / 2) * z < monstarH (μ t 0) z :=
            (monstarH_bounds hx_p.le (hx_u.trans (hx₀.2.le.trans (by norm_num)))
              (by linarith) (by linarith)).1 hz_pos |>.1
          have hnum : deriv μ t 1 * μ t 0 - μ t 1 * deriv μ t 0 =
              deriv μ t 0 * μ t 0 * (monstarH (μ t 0) z - z) := by
            rw [hcp.2.1, hsl]; simp only [z]; field_simp [hx_p.ne']
          rw [hnum]
          have hdx_neg : deriv μ t 0 < 0 := hneg_dx t ⟨ht.1, ht.2.trans_le hsstar_mem.1.2⟩
          have hfac : deriv μ t 0 * μ t 0 * (monstarH (μ t 0) z - z) < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hdx_neg hx_p) (by linarith)
          exact div_neg_of_neg_of_pos hfac (sq_pos_of_pos hx_p)
        have hQ_le : ∀ s ∈ Ioo t₁ sstar, μ s 1 ≤ z₁ * μ s 0 := fun s hs ↦ by
          have hcontQ : ContinuousOn Q (Icc t₁ s) := fun t ht ↦
            ((hQ_deriv t ⟨ht.1, ht.2.trans_lt hs.2⟩).1.continuousAt).continuousWithinAt
          have hdaQ : ∀ t ∈ Ioo t₁ s,
              HasDerivAt Q ((deriv μ t 1 * μ t 0 - μ t 1 * deriv μ t 0) / μ t 0 ^ 2) t :=
            fun t ht ↦ (hQ_deriv t ⟨ht.1.le, ht.2.trans hs.2⟩).1
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Q _ hs.1 hcontQ hdaQ
          have hneg := hslope ▸ (hQ_deriv c ⟨hc.1.le, hc.2.trans hs.2⟩).2
          have hltQ : Q s < Q t₁ := by
            linarith [(div_neg_iff.mp hneg).elim (fun h ↦ absurd h.2 (by linarith [hs.1]))
              (fun h ↦ h.1)]
          have hQt1 : Q t₁ = z₁ := by simp [Q, hμ₁, hx₀.1.ne']
          rw [hQt1, show Q s = μ s 1 / μ s 0 from rfl,
            div_lt_iff₀ (hIco_ok s ⟨hs.1.le, hs.2⟩).1] at hltQ
          exact hltQ.le
        have hμ_at_s : ContinuousAt μ sstar := hμ_cont.continuousAt
          (isOpen_Ioo.mem_nhds (hIcc_sub ⟨hsstar_mem.1.1, hsstar_mem.1.2.trans htstar_mem.1.2⟩))
        have hcont0_s : ContinuousWithinAt (fun t ↦ μ t 0) (Ioo t₁ sstar) sstar :=
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).continuousAt.comp hμ_at_s).continuousWithinAt
        have hcont1_s : ContinuousWithinAt (fun t ↦ μ t 1) (Ioo t₁ sstar) sstar :=
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousAt.comp hμ_at_s).continuousWithinAt
        have : (𝓝[Ioo t₁ sstar] sstar).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo hsstar_gt.ne ▸ ⟨hsstar_gt.le, le_rfl⟩)
        have hsstar_x_nn : 0 ≤ μ sstar 0 := ge_of_tendsto hcont0_s
          (eventually_nhdsWithin_of_forall fun s hs ↦ (hIco_ok s ⟨hs.1.le, hs.2⟩).1.le)
        have hsstar_y_nn : 0 ≤ μ sstar 1 := ge_of_tendsto hcont1_s
          (eventually_nhdsWithin_of_forall fun s hs ↦ (hIco_ok s ⟨hs.1.le, hs.2⟩).2.2.1.le)
        have hsstar_ratio : μ sstar 1 ≤ z₁ * μ sstar 0 :=
          le_of_tendsto_of_tendsto hcont1_s (hcont0_s.const_mul z₁)
            (eventually_nhdsWithin_of_forall fun s hs ↦ hQ_le s hs)
        have hsstar_zero_x : μ sstar 0 = 0 := by
          rcases hsstar_mem.2 with h0 | h1
          · linarith
          · have : (3 / 20 - z₁) * μ sstar 0 ≤ 0 := by linarith
            have : μ sstar 0 ≤ 0 := nonpos_of_mul_nonpos_right this (by linarith [hz₁.2])
            linarith
        have hsstar_zero_y : μ sstar 1 = 0 := by
          rw [hsstar_zero_x, mul_zero] at hsstar_ratio; linarith
        have hsstar_zero : μ sstar = 0 := planar_ext hsstar_zero_x hsstar_zero_y
        have hrem_s := (hμ_prop sstar (hIcc_sub ⟨hsstar_mem.1.1,
          hsstar_mem.1.2.trans htstar_mem.1.2⟩)).1
        rw [hsstar_zero] at hrem_s
        rcases ((mem_remainingSet_iff U monstarMap 0).mp hrem_s).2 with hφ | hψ
        · simp [stretchingPhi_monstarMap] at hφ
        · simp [stretchingPsi_monstarMap] at hψ
      have hIcc_ok : ∀ t ∈ Icc t₁ tstar, 0 < μ t 0 ∧ μ t 0 ≤ x₀ ∧ μ t 1 < (3 / 20) * μ t 0 :=
        fun t ht ↦ by
          have hnot : t ∉ C := fun hmem ↦ by rw [hC_empty] at hmem; exact hmem
          simp only [C, mem_ofPred_eq, not_and, not_or, not_le] at hnot
          exact ⟨(hnot ht).1, hx_le_Icc t ht, (hnot ht).2⟩
      let R : ℝ → ℝ := fun t ↦ μ t 1 / μ t 0 ^ 3
      have hcontR : ContinuousOn R (Icc t₁ tstar) := by
        have hc0 : ContinuousOn (fun t ↦ μ t 0) (Icc t₁ tstar) :=
          (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).comp_continuousOn
            (hμ_cont.mono fun t ht ↦ hIcc_sub ⟨ht.1, ht.2.trans htstar_mem.1.2⟩)
        have hc1 : ContinuousOn (fun t ↦ μ t 1) (Icc t₁ tstar) :=
          (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).comp_continuousOn
            (hμ_cont.mono fun t ht ↦ hIcc_sub ⟨ht.1, ht.2.trans htstar_mem.1.2⟩)
        exact hc1.div (hc0.pow 3) fun t ht ↦ pow_ne_zero 3 (hIcc_ok t ht).1.ne'
      have hR_deriv : ∀ t ∈ Ioo t₁ tstar,
          HasDerivAt R ((deriv μ t 1 * μ t 0 - 3 * μ t 1 * deriv μ t 0) / μ t 0 ^ 4) t ∧
            0 < (deriv μ t 1 * μ t 0 - 3 * μ t 1 * deriv μ t 0) / μ t 0 ^ 4 := fun t ht ↦ by
        rcases hIcc_ok t ⟨ht.1.le, ht.2.le⟩ with ⟨hx_p, hx_u, hlin⟩
        have hy_p := hy_pos_Ico t ⟨ht.1.le, ht.2⟩
        have ht_ab := hIcc_sub ⟨ht.1.le, ht.2.le.trans htstar_mem.1.2⟩
        have h1 := curve_coord_hasDerivAt hμ_c1 ht_ab 0
        have hpow : HasDerivAt (fun s ↦ μ s 0 ^ 3) (3 * μ t 0 ^ 2 * deriv μ t 0) t :=
          (((h1.mul h1).mul h1).congr_of_eventuallyEq
            (Eventually.of_forall fun s ↦ by simp only [Pi.mul_apply]; ring)).congr_deriv
            (by simp only [Pi.mul_apply]; ring)
        have hdR : HasDerivAt R ((deriv μ t 1 * μ t 0 ^ 3 - μ t 1 * (3 * μ t 0 ^ 2 * deriv μ t 0)) /
            (μ t 0 ^ 3) ^ 2) t :=
          (curve_coord_hasDerivAt hμ_c1 ht_ab 1).div hpow (pow_ne_zero 3 hx_p.ne')
        have hderiv_eq : (deriv μ t 1 * μ t 0 ^ 3 - μ t 1 * (3 * μ t 0 ^ 2 * deriv μ t 0)) /
            (μ t 0 ^ 3) ^ 2 = (deriv μ t 1 * μ t 0 - 3 * μ t 1 * deriv μ t 0) / μ t 0 ^ 4 := by
          field_simp [hx_p.ne']
        refine ⟨hderiv_eq ▸ hdR, ?_⟩
        have hcp := curve_deriv_prop_of_mem_maxLeaf hUsub hμ_c1 hμ_prop ht_ab hy_p
        set z : ℝ := μ t 1 / μ t 0
        have hz_pos : 0 < z := div_pos hy_p hx_p
        have hz_lt : z < 3 / 20 := (div_lt_iff₀ hx_p).mpr hlin
        have hpt : μ t = planarPoint (μ t 0) (μ t 0 * z) := by
          apply planar_ext <;> [simp; simp [z, mul_div_cancel₀ _ hx_p.ne']]
        have hsl : slopeHPlus monstarMap (μ t) = monstarH (μ t 0) z := by
          conv_lhs => rw [hpt]
          exact monstarH_eq_slopeHPlus hx_p
        have hH_lt : monstarH (μ t 0) z < 3 * z :=
          (monstarH_bounds hx_p.le (hx_u.trans (hx₀.2.le.trans (by norm_num)))
            (by linarith) (by linarith)).1 hz_pos |>.2
        have hnum : deriv μ t 1 * μ t 0 - 3 * μ t 1 * deriv μ t 0 =
            deriv μ t 0 * μ t 0 * (monstarH (μ t 0) z - 3 * z) := by
          rw [hcp.2.1, hsl]; simp only [z]; field_simp [hx_p.ne']
        rw [hnum]
        have hdx_neg : deriv μ t 0 < 0 := hneg_dx t ⟨ht.1.le, ht.2⟩
        have hfac : 0 < deriv μ t 0 * μ t 0 * (monstarH (μ t 0) z - 3 * z) :=
          mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hdx_neg hx_p) (by linarith)
        exact div_pos hfac (pow_pos hx_p 4)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope R _ htstar_gt hcontR
        (fun s hs ↦ (hR_deriv s hs).1)
      have hpos_slope : 0 < (R tstar - R t₁) / (tstar - t₁) := hslope ▸ (hR_deriv c hc).2
      have hR_lt : R t₁ < R tstar := by
        linarith [(div_pos_iff_of_pos_right (sub_pos.mpr htstar_gt)).mp hpos_slope]
      have hy_tstar_nn : 0 ≤ μ tstar 1 := by
        have hcont1 : ContinuousWithinAt (fun t ↦ μ t 1) (Ioo t₁ tstar) tstar :=
          ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).continuousAt.comp
            (hμ_cont.continuousAt (isOpen_Ioo.mem_nhds (hIcc_sub htstar_mem.1)))).continuousWithinAt
        have : (𝓝[Ioo t₁ tstar] tstar).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp (closure_Ioo htstar_gt.ne ▸ ⟨htstar_gt.le, le_rfl⟩)
        exact ge_of_tendsto hcont1
          (eventually_nhdsWithin_of_forall fun s hs ↦ (hy_pos_Ico s ⟨hs.1.le, hs.2⟩).le)
      have hy_tstar_0 : μ tstar 1 = 0 := le_antisymm htstar_mem.2 hy_tstar_nn
      have hR_tstar : R tstar = 0 := by simp [R, hy_tstar_0]
      have hR_t1 : 0 < R t₁ := by
        simp only [R, hμ₁, planarPoint_apply_zero, planarPoint_apply_one]
        exact div_pos (mul_pos hx₀.1 hz₁.1) (pow_pos hx₀.1 3)
      linarith

private lemma continuous_planarSpinePotential : Continuous Dynamics.planarSpinePotential := by
  rw [show Dynamics.planarSpinePotential = fun p : ℝ × ℝ ↦ √(p.1 ^ 2 + p.2 ^ 2) - p.1 from
    funext Dynamics.planarSpinePotential_def]
  exact ((continuous_fst.pow 2 |>.add (continuous_snd.pow 2)).sqrt).sub continuous_fst

/-- In the $1$-prong normal form `Dynamics.planarOneProngFoliation`, a leaf `leaf q` contains
`(0, 0)` in its closure if and only if `q ∈ leaf (0, 0)` (exactly **one** leaf accumulates at
the singularity). -/
theorem planarOneProngFoliation_closure_zero_eq (q : ℝ × ℝ) :
    ((0 : ℝ × ℝ) ∈ closure (Dynamics.planarOneProngFoliation.leaf q)) ↔
      q ∈ Dynamics.planarOneProngFoliation.leaf (0, 0) := by
  have hclosed : IsClosed (Dynamics.planarOneProngFoliation.leaf q) := by
    rw [Dynamics.planarOneProngFoliation_leaf]
    exact isClosed_singleton.preimage continuous_planarSpinePotential
  rw [hclosed.closure_eq, Dynamics.planarOneProngFoliation_leaf,
    Dynamics.planarOneProngFoliation_leaf, mem_ofPred_eq, mem_ofPred_eq, eq_comm,
    show (0 : ℝ × ℝ) = (0, 0) from rfl]

/-- **Topological non-equivalence between `monstarMap` and the $1$-prong foliation**: for
every open neighborhood `U ⊆ openSquareNegOneOne` of `0` and every open `V : Opens (ℝ × ℝ)`,
there is no homeomorphism `h : U ≃ₜ V` mapping `maxRestrictedFoliation U monstarMap` leaf
equivalence on `remainingSet U monstarMap` onto `Dynamics.planarOneProngFoliation` leaf
equivalence (disproving Property 1's topological-equivalence claim to Fig. 1(a)). -/
theorem not_topologically_equiv_monstar_planarOneProng
    {U : Opens (EuclideanSpace ℝ (Fin 2))} (hU0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ U)
    (hUsub : (U : Set (EuclideanSpace ℝ (Fin 2))) ⊆ openSquareNegOneOne)
    (V : Opens (ℝ × ℝ)) :
    ¬ ∃ h : U ≃ₜ V, ∀ p q : U,
      p.1 ∈ remainingSet U monstarMap → q.1 ∈ remainingSet U monstarMap →
        (q.1 ∈ (maxRestrictedFoliation U monstarMap
            contDiff_monstarMap.contDiffOn).leafOf p.1 ↔
          (h q : ℝ × ℝ) ∈ Dynamics.planarOneProngFoliation.leaf (h p : ℝ × ℝ)) := by
  rintro ⟨h, hleaf⟩
  obtain ⟨x₀, hx₀, htraj⟩ := exists_monstar_leaf_converging_to_zero hU0 hUsub
  have hz₁ : (1 / 40 : ℝ) ∈ Ioo (0 : ℝ) (1 / 10) := ⟨by norm_num, by norm_num⟩
  have hz₂ : (1 / 20 : ℝ) ∈ Ioo (0 : ℝ) (1 / 10) := ⟨by norm_num, by norm_num⟩
  obtain ⟨hp₁, η₁, _, hη₁_mem, hη₁_lim⟩ := htraj (1 / 40) hz₁
  obtain ⟨hp₂, η₂, _, hη₂_mem, hη₂_lim⟩ := htraj (1 / 20) hz₂
  let p₁ : EuclideanSpace ℝ (Fin 2) := planarPoint x₀ (x₀ * (1 / 40))
  let p₂ : EuclideanSpace ℝ (Fin 2) := planarPoint x₀ (x₀ * (1 / 20))
  have hp₁U : p₁ ∈ U := ((mem_remainingSet_iff U monstarMap _).mp hp₁).1
  have hp₂U : p₂ ∈ U := ((mem_remainingSet_iff U monstarMap _).mp hp₂).1
  have hpot_cont : Continuous (fun q : U ↦ Dynamics.planarSpinePotential (h q : ℝ × ℝ)) :=
    continuous_planarSpinePotential.comp (continuous_subtype_val.comp h.continuous)
  have hconst_lim : ∀ {η : ℝ → EuclideanSpace ℝ (Fin 2)} {p₀ : EuclideanSpace ℝ (Fin 2)}
      (hp₀ : p₀ ∈ remainingSet U monstarMap) (hp₀U : p₀ ∈ U),
      (∀ t : ℝ, 0 ≤ t → η t ∈ remainingSet U monstarMap ∧
        η t ∈ (maxRestrictedFoliation U monstarMap contDiff_monstarMap.contDiffOn).leafOf p₀) →
      Tendsto η atTop (nhds 0) →
      Dynamics.planarSpinePotential (h ⟨p₀, hp₀U⟩ : ℝ × ℝ) =
        Dynamics.planarSpinePotential (h ⟨0, hU0⟩ : ℝ × ℝ) := by
    intro η p₀ hp₀ hp₀U hmem hlim
    let ηU : ℝ → U := fun t ↦ if ht : 0 ≤ t then
      ⟨η t, ((mem_remainingSet_iff U monstarMap _).mp (hmem t ht).1).1⟩ else ⟨0, hU0⟩
    have hηU_lim : Tendsto ηU atTop (nhds ⟨0, hU0⟩) := by
      rw [tendsto_subtype_rng]
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simp [ηU, ht]
    have hpot_lim := (hpot_cont.tendsto ⟨0, hU0⟩).comp hηU_lim
    have hpot_const : (fun t ↦ Dynamics.planarSpinePotential (h (ηU t) : ℝ × ℝ)) =ᶠ[atTop]
        (fun _ ↦ Dynamics.planarSpinePotential (h ⟨p₀, hp₀U⟩ : ℝ × ℝ)) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      obtain ⟨hqt, hl⟩ := hmem t ht
      have hmem_leaf := (hleaf ⟨p₀, hp₀U⟩ ⟨η t, ((mem_remainingSet_iff U monstarMap _).mp hqt).1⟩
        hp₀ hqt).mp hl
      have hηt : ηU t = ⟨η t, ((mem_remainingSet_iff U monstarMap _).mp hqt).1⟩ := by simp [ηU, ht]
      simp only [hηt, Dynamics.planarOneProngFoliation_leaf, mem_ofPred_eq] at hmem_leaf ⊢
      exact hmem_leaf
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hpot_const.symm) hpot_lim
  have heq₁ := hconst_lim hp₁ hp₁U hη₁_mem hη₁_lim
  have heq₂ := hconst_lim hp₂ hp₂U hη₂_mem hη₂_lim
  have hleaf_img : (h ⟨p₂, hp₂U⟩ : ℝ × ℝ) ∈
      Dynamics.planarOneProngFoliation.leaf (h ⟨p₁, hp₁U⟩ : ℝ × ℝ) := by
    rw [Dynamics.planarOneProngFoliation_leaf, mem_ofPred_eq, heq₂, heq₁]
  have hp₂_in := (hleaf ⟨p₁, hp₁U⟩ ⟨p₂, hp₂U⟩ hp₁ hp₂).mpr hleaf_img
  exact disjoint_monstar_leaves hUsub hx₀ hz₁ (by norm_num) hp₁ hp₂_in

end MonstarLeaves

end Papers.arxiv_2101_10387

end
