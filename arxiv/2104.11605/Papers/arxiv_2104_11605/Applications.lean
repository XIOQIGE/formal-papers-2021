/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "A new look at the
   Hardy-Littlewood-Pólya inequality of majorization", arXiv:2104.11605 (arXiv:2104.11605v1),
   https://arxiv.org/abs/2104.11605, DOI: https://doi.org/10.1016/j.jmaa.2021.125211. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11605.MajorizationInequalities

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Applications of Vector Majorization: Jensen's Gap, Parallelogram Laws, and Szegő–Bellman

This module formalizes Theorems 7 and 8, Corollary 1, Remark 8, and Olkin's weighted extension
in Section 5 (`main.tex:1002–1153`) of `main.tex`
(`arXiv:2104.11605v1`) under standard Lean axioms (Theorem 10 and scalar Popoviciu recoveries live
in `Popoviciu.lean`):

1. **Directional mean-value and supermodular increment calculus**: positive-functional mean-value
   integration along segments in `C` shows that `IsIsotoneDerivOn Φ C` alone implies both the
   comparable-pair gradient bound `gateauxDeriv_le_sub_of_comparable` whenever `a ≤ b` or `b ≤ a`
   and the four-point supermodular increment inequality `four_point_increment_le` for `0 ≤ h`,
   `0 ≤ k`, while in one real dimension `ConvexOn ℝ C Φ` and `GateauxDifferentiableOn Φ C`
   automatically entail `IsIsotoneDerivOn Φ C` (`isIsotoneDerivOn_of_convexOn_real`).
2. **Contractibility of Jensen's gap and generalized parallelogram laws (`\label{thmgapJ}`, and
`main.tex:1106–1126`)**: three-point `L↓`-majorization establishes
   monotonicity of Jensen's gap on shrinking order intervals (`jensen_gap_contractible`,
   `jensen_gap_omegaConvexOn_le`), yielding the midpoint generalized parallelogram rule
   (`parallelogram_le_of_midpoint_eq`, `parallelogram_le`) and the weak-majorization parallelogram
   rule under `MonotoneOn Φ C` (`parallelogram_omegaConvexOn_le_of_sum_le`,
   `parallelogram_le_of_sum_le`, `parallelogram_le_of_nonneg_sum_le`).
3. **Szegő–Bellman inequality, statement discrepancies, and Olkin's weighted extension
   (`\label{thm_S-B}`, `main.tex:1132–1152`)**: explicit counterexamples on `ℝ` and `ℝ²` show that
   the printed `ω`-remainder in `main.tex:1143–1145` exceeds the left-hand side on `ℝ`, that no
   positive `ω`-remainder holds in dimension `d ≥ 2` due to incomparable summands, and that open
   convex domains in `ℝ²` containing `0` and `x_k` need not contain the alternating sum without
   order-interval inclusion. We then prove the sharp ordered-Banach-space Szegő–Bellman inequality
   (`szego_bellman_le`, `szego_bellman_omegaConvexOn_le`, `szego_bellman_ordConnected_le`),
   Olkin's weighted extension (`olkin_weighted_szego_bellman_le`,
   `olkin_weighted_szego_bellman_ordConnected_le`) with a joint non-vacuity witness on a proper
   order-connected box in `ℝ²` (`szego_bellman_olkin_ordConnected_euclidean2_joint_nonvacuous`),
   and the exact `E = ℝ` `ω`-convex refinement (`four_point_increment_real_omegaConvexOn_le`,
   `szego_bellman_two_real_omegaConvexOn_le`, `szegoBellmanModulusSum`,
   `szego_bellman_real_omegaConvexOn_le`, `szego_bellman_real_omegaConvexOn_of_nonneg_le`).

## Main declarations

* `gateauxDeriv_le_sub_of_comparable`, `four_point_increment_le`,
  `isIsotoneDerivOn_of_convexOn_real`
* `jensen_gap_contractible`, `jensen_gap_omegaConvexOn_le`,
  `parallelogram_le_of_midpoint_eq`, `parallelogram_le`,
  `parallelogram_omegaConvexOn_le_of_sum_le`, `parallelogram_le_of_sum_le`,
  `parallelogram_le_of_nonneg_sum_le`
* `not_szego_bellman_printed_omega_real_unrepaired`,
  `szego_bellman_zero_gap_euclidean2`,
  `not_szego_bellman_non_ordConnected_domain_unrepaired`,
  `szego_bellman_le`, `szego_bellman_omegaConvexOn_le`, `szego_bellman_ordConnected_le`,
  `olkin_weighted_szego_bellman_le`, `olkin_weighted_szego_bellman_ordConnected_le`,
  `szego_bellman_olkin_ordConnected_euclidean2_joint_nonvacuous`,
  `four_point_increment_real_omegaConvexOn_le`, `szego_bellman_two_real_omegaConvexOn_le`,
  `szegoBellmanModulusSum`, `szego_bellman_real_omegaConvexOn_le`,
  `szego_bellman_real_omegaConvexOn_of_nonneg_le`

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`, Section 5):

* `\label{thmgapJ}` (`main.tex:1008–1061`): `jensen_gap_contractible`,
  `jensen_gap_omegaConvexOn_le`.
* `\label{corpar}` (`main.tex:1065–1078`): `parallelogram_le_of_midpoint_eq`, `parallelogram_le`.
* Weak-majorization parallelogram remark (`main.tex:1106–1126`):
  `parallelogram_omegaConvexOn_le_of_sum_le`, `parallelogram_le_of_sum_le`,
  `parallelogram_le_of_nonneg_sum_le`.
* `\label{thm_S-B}` and Olkin's weighted remark (`main.tex:1132–1152`):
  `not_szego_bellman_printed_omega_real_unrepaired`,
  `szego_bellman_zero_gap_euclidean2`,
  `not_szego_bellman_non_ordConnected_domain_unrepaired`,
  `szego_bellman_le`, `szego_bellman_omegaConvexOn_le`, `szego_bellman_ordConnected_le`,
  `olkin_weighted_szego_bellman_le`, `olkin_weighted_szego_bellman_ordConnected_le`,
  `szego_bellman_olkin_ordConnected_euclidean2_joint_nonvacuous`,
  `szego_bellman_two_real_omegaConvexOn_le`, `szego_bellman_real_omegaConvexOn_le`,
  `szego_bellman_real_omegaConvexOn_of_nonneg_le`.

## Formalization notes

* **Theorem 8 (`\label{thm_S-B}`, `main.tex:1132–1148`)**:
  (1) Even on `E = F = ℝ`, `C = Set.univ`, `Φ(t) = t²`, `ω(r) = r²`, the printed remainder
  `∑_{k=1}^n ω(‖x_k - x_{k+1}‖) + ω(‖∑_{k=1}^n (-1)^{k+1} x_k‖)` (with `x_{n+1} = 0`) makes the
  right-hand side strictly exceed the left-hand side (`1 < 3` at `n = 1, x = (1)`; `0 < 1` at
  `n = 2, x = (1, 1)`; `3 < 4` at `n = 2, x = (2, 1)`, proved in
  `not_szego_bellman_printed_omega_real_unrepaired`).
  (2) On `E = ℝ²`, `Φ(u) = ‖u‖² / 2`, `ω(r) = r² / 2`, `x = ((1, 1), (0, 1))`, the unperturbed
  Szegő–Bellman gap vanishes (`Φ(0) + Φ(x_1) - Φ(x_2) - Φ(x_1 - x_2) = 0`) while
  `‖x_1 - x_2‖ = ‖x_2‖ = 1 > 0`, showing no positive `ω`-remainder holds in dimension `d ≥ 2`
  (`szego_bellman_zero_gap_euclidean2`).
  (3) An open convex set `C ⊆ ℝ²` containing `0` and an antitone nonnegative tuple `x_k ∈ C` need
  not contain the alternating sum `∑ (-1)^k x_k`
  (`not_szego_bellman_non_ordConnected_domain_unrepaired`), repaired via order-interval inclusion
  `∀ k, Set.Icc 0 (x k) ⊆ C` in `szego_bellman_le`.
-/

public section

namespace Papers.arxiv_2104_11605

open Filter Finset Function

/-! ### 1. Segment mean-value calculus, supermodular increments, and 1D isotone derivatives -/

section SegmentCalculus

private lemma le_one_of_hasDerivAt_nonneg {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g' t) :
    g 0 ≤ g 1 := by
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 1)) :=
    fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hpos : ∀ t ∈ interior (Set.Icc 0 1), 0 ≤ deriv g t := fun t ht ↦ by
    rw [(hd t (interior_subset ht)).deriv]
    exact hnn t (interior_subset ht)
  exact monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont hdiff hpos
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one

private lemma segment_add_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {a v : E} (ha : a ∈ C) (hav : a + v ∈ C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    a + t • v ∈ C := by
  have heq : a + t • v = (1 - t) • a + t • (a + v) := by module
  rw [heq]
  exact hC ha hav (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma hasDerivAt_comp_segment_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : Set E} (hC : Convex ℝ C) {Φ : E → F} (hdiff : GateauxDifferentiableOn Φ C)
    (φ : F →L[ℝ] ℝ) {a v : E} (ha : a ∈ C) (hav : a + v ∈ C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ φ (Φ (a + s • v)))
      (φ (_root_.gateauxDeriv ℝ Φ (a + t • v) v)) t := by
  have hmem : a + t • v ∈ C := segment_add_mem_of_convex hC ha hav ht
  have hda := gateauxDifferentiableOn_def Φ C |>.mp hdiff (a + t • v) hmem
  have hline : HasDerivAt (fun h : ℝ ↦ Φ ((a + t • v) + h • v))
      (_root_.gateauxDeriv ℝ Φ (a + t • v) v) 0 :=
    _root_.hasGateauxDerivAt_iff.mp hda.hasGateauxDerivAt v
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp : HasDerivAt (fun s : ℝ ↦ Φ ((a + t • v) + (s - t) • v))
      ((1 : ℝ) • _root_.gateauxDeriv ℝ Φ (a + t • v) v) t :=
    HasDerivAt.scomp_of_eq t hline hshift (sub_self t).symm
  rw [one_smul] at hcomp
  have hcongr : (fun s : ℝ ↦ Φ ((a + t • v) + (s - t) • v)) = (fun s : ℝ ↦ Φ (a + s • v)) := by
    ext s; congr 1; module
  rw [hcongr] at hcomp
  exact (ContinuousLinearMap.hasFDerivAt φ).comp_hasDerivAt t hcomp

section OrderedIncrement

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]

/-- **Comparable-pair gradient inequality**: along any order-comparable pair `a ≤ b` or `b ≤ a`
in a convex set `C`, isotonicity of the Gâteaux differential alone implies
`_root_.gateauxDeriv ℝ Φ a (b - a) ≤ Φ b - Φ a` without requiring `Φ` to be convex. -/
theorem gateauxDeriv_le_sub_of_comparable {C : Set E} (hC : Convex ℝ C)
    {Φ : E → F} (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C)
    {a b : E} (ha : a ∈ C) (hb : b ∈ C) (hcomp : a ≤ b ∨ b ≤ a) :
    _root_.gateauxDeriv ℝ Φ a (b - a) ≤ Φ b - Φ a := by
  have hab_eq : a + (b - a) = b := add_sub_cancel a b
  refine le_iff_forall_isPositiveCLM.mpr fun φ hφ ↦ ?_
  let c : ℝ := φ (_root_.gateauxDeriv ℝ Φ a (b - a))
  have hle := le_one_of_hasDerivAt_nonneg
    (g := fun s ↦ φ (Φ (a + s • (b - a))) - s * c)
    (g' := fun s ↦ φ (_root_.gateauxDeriv ℝ Φ (a + s • (b - a)) (b - a)) - c)
    (fun t ht ↦ (hasDerivAt_comp_segment_clm hC hdiff φ ha (hab_eq.symm ▸ hb) ht).sub
      ((hasDerivAt_id t).mul_const c |>.congr_deriv (one_mul c)))
    (fun t ht ↦ by
      have hpC : a + t • (b - a) ∈ C := segment_add_mem_of_convex hC ha (hab_eq.symm ▸ hb) ht
      have hdom : _root_.gateauxDeriv ℝ Φ a (b - a) ≤
          _root_.gateauxDeriv ℝ Φ (a + t • (b - a)) (b - a) := by
        rcases hcomp with hab | hba
        · have hv : 0 ≤ b - a := sub_nonneg.mpr hab
          have hap : a ≤ a + t • (b - a) := le_add_of_nonneg_right (smul_nonneg ht.1 hv)
          exact operatorConeLe_def _ _ |>.mp (isIsotoneDerivOn_def Φ C |>.mp hiso ha hpC hap) hv
        · have hv : 0 ≤ a - b := sub_nonneg.mpr hba
          have hpa : a + t • (b - a) ≤ a := by
            have heq : a + t • (b - a) = a - t • (a - b) := by module
            rw [heq]
            exact sub_le_self a (smul_nonneg ht.1 hv)
          have hrev := operatorConeLe_def _ _ |>.mp
            (isIsotoneDerivOn_def Φ C |>.mp hiso hpC ha hpa) hv
          have h1 : _root_.gateauxDeriv ℝ Φ (a + t • (b - a)) (b - a) =
              -_root_.gateauxDeriv ℝ Φ (a + t • (b - a)) (a - b) := by
            rw [← map_neg, neg_sub]
          have h2 : _root_.gateauxDeriv ℝ Φ a (b - a) =
              -_root_.gateauxDeriv ℝ Φ a (a - b) := by
            rw [← map_neg, neg_sub]
          rw [h1, h2, neg_le_neg_iff]
          exact hrev
      have hφ_le := le_iff_forall_isPositiveCLM.mp hdom φ hφ
      dsimp only [c]
      linarith)
  simp only [zero_smul, add_zero, zero_mul, sub_zero, one_smul, hab_eq, one_mul] at hle
  rw [map_sub φ (Φ b) (Φ a)]
  dsimp only [c] at hle
  linarith

omit [IsOrderedModule ℝ E] in
/-- **Four-point supermodular increment inequality**: on a convex set `C ⊆ E`, if `Φ : E → F` is
Gâteaux differentiable with isotone differential on `C`, then for every `a ∈ C` and nonnegative
increments `0 ≤ h`, `0 ≤ k` such that `a + h, a + k, a + h + k ∈ C`, one has
`Φ (a + h) + Φ (a + k) ≤ Φ (a + h + k) + Φ a`. -/
theorem four_point_increment_le {C : Set E} (hC : Convex ℝ C)
    {Φ : E → F} (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C)
    {a h k : E} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (ha : a ∈ C) (hah : a + h ∈ C) (hak : a + k ∈ C) (hahk : a + h + k ∈ C) :
    Φ (a + h) + Φ (a + k) ≤ Φ (a + h + k) + Φ a := by
  have hakh : (a + k) + h = a + h + k := by abel
  refine le_iff_forall_isPositiveCLM.mpr fun φ hφ ↦ ?_
  have hle := le_one_of_hasDerivAt_nonneg
    (g := fun s ↦ φ (Φ ((a + k) + s • h)) - φ (Φ (a + s • h)))
    (g' := fun s ↦ φ (_root_.gateauxDeriv ℝ Φ ((a + k) + s • h) h) -
      φ (_root_.gateauxDeriv ℝ Φ (a + s • h) h))
    (fun t ht ↦ (hasDerivAt_comp_segment_clm hC hdiff φ hak (hakh.symm ▸ hahk) ht).sub
      (hasDerivAt_comp_segment_clm hC hdiff φ ha hah ht))
    (fun t ht ↦ by
      have hp₁ : a + t • h ∈ C := segment_add_mem_of_convex hC ha hah ht
      have hp₂ : (a + k) + t • h ∈ C := segment_add_mem_of_convex hC hak (hakh.symm ▸ hahk) ht
      have hp_le : a + t • h ≤ (a + k) + t • h :=
        add_le_add_left (le_add_of_nonneg_right hk) (t • h)
      have hdom := operatorConeLe_def _ _ |>.mp
        (isIsotoneDerivOn_def Φ C |>.mp hiso hp₁ hp₂ hp_le) hh
      linarith [le_iff_forall_isPositiveCLM.mp hdom φ hφ])
  simp only [zero_smul, add_zero, one_smul, hakh] at hle
  rw [map_add φ (Φ (a + h)) (Φ (a + k)), map_add φ (Φ (a + h + k)) (Φ a)]
  linarith

end OrderedIncrement

/-- **Automatic isotonicity of the Gâteaux differential in one real variable**: if `Φ : ℝ → F`
is convex and Gâteaux differentiable on `C ⊆ ℝ` into an ordered real normed space `F` with closed
positive cone, then `Φ` has an isotone Gâteaux differential on `C`. -/
theorem isIsotoneDerivOn_of_convexOn_real {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]
    {C : Set ℝ} {Φ : ℝ → F} (hconv : ConvexOn ℝ C Φ) (hdiff : GateauxDifferentiableOn Φ C) :
    IsIsotoneDerivOn Φ C := by
  refine isIsotoneDerivOn_def Φ C |>.mpr fun x hx y hy hxy ↦ ?_
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact OperatorConeLe.refl _
  · refine operatorConeLe_def _ _ |>.mpr fun v hv ↦ ?_
    set d : ℝ := y - x
    have hd_pos : 0 < d := sub_pos.mpr hlt
    have h1 : _root_.gateauxDeriv ℝ Φ x d ≤ Φ y - Φ x :=
      gateauxDeriv_le_sub_of_convexOn hconv hdiff hx hy
    have h2 : _root_.gateauxDeriv ℝ Φ y (x - y) ≤ Φ x - Φ y :=
      gateauxDeriv_le_sub_of_convexOn hconv hdiff hy hx
    have h2' : Φ y - Φ x ≤ _root_.gateauxDeriv ℝ Φ y d := by
      have heq : x - y = -d := by dsimp only [d]; ring
      rw [heq, map_neg] at h2
      have hneg := neg_le_neg h2
      rwa [neg_neg, neg_sub] at hneg
    have hd_le : _root_.gateauxDeriv ℝ Φ x d ≤ _root_.gateauxDeriv ℝ Φ y d := h1.trans h2'
    have hv_eq : v = (v / d) • d := by
      rw [smul_eq_mul, div_mul_cancel₀ v hd_pos.ne']
    rw [hv_eq, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
    exact smul_le_smul_of_nonneg_left hd_le (div_nonneg hv hd_pos.le)

/-- Vector-valued finite Jensen inequality for `ConvexOn ℝ C Φ`. -/
private lemma convexOn_finset_sum_le {ι E F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module ℝ F] [IsOrderedModule ℝ F]
    {C : Set E} {Φ : E → F} (hconv : ConvexOn ℝ C Φ) {s : Finset ι}
    {w : ι → ℝ} {p : ι → E} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hp : ∀ i ∈ s, p i ∈ C) :
    ∑ i ∈ s, w i • p i ∈ C ∧ Φ (∑ i ∈ s, w i • p i) ≤ ∑ i ∈ s, w i • Φ (p i) := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp at hsum
  | insert a s ha ih =>
    rw [sum_insert ha] at hsum
    have hwa : 0 ≤ w a := hw a (mem_insert_self a s)
    have hws_nn : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ hw i (mem_insert_of_mem hi)
    have hS_nn : 0 ≤ ∑ i ∈ s, w i := sum_nonneg hws_nn
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · have hwi0 : ∀ i ∈ s, w i = 0 :=
        fun i hi ↦ (sum_eq_zero_iff_of_nonneg hws_nn).mp hS0.symm i hi
      have hwa1 : w a = 1 := by linarith
      have hsum_p : ∑ i ∈ insert a s, w i • p i = p a := by
        rw [sum_insert ha, hwa1, one_smul,
          sum_eq_zero fun i hi ↦ by rw [hwi0 i hi, zero_smul], add_zero]
      have hsum_Φ : ∑ i ∈ insert a s, w i • Φ (p i) = Φ (p a) := by
        rw [sum_insert ha, hwa1, one_smul,
          sum_eq_zero fun i hi ↦ by rw [hwi0 i hi, zero_smul], add_zero]
      rw [hsum_p, hsum_Φ]
      exact ⟨hp a (mem_insert_self a s), le_rfl⟩
    · set S : ℝ := ∑ i ∈ s, w i
      let w' : ι → ℝ := fun i ↦ S⁻¹ * w i
      have hw'_nn : ∀ i ∈ s, 0 ≤ w' i :=
        fun i hi ↦ mul_nonneg (inv_nonneg.mpr hS_pos.le) (hws_nn i hi)
      have hw'_sum : ∑ i ∈ s, w' i = 1 := by
        dsimp only [w']; rw [← mul_sum, inv_mul_cancel₀ hS_pos.ne']
      obtain ⟨hqC, hΦq⟩ := ih hw'_nn hw'_sum (fun i hi ↦ hp i (mem_insert_of_mem hi))
      have hscale_p : S • ∑ i ∈ s, w' i • p i = ∑ i ∈ s, w i • p i := by
        rw [smul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        dsimp only [w']; rw [← mul_smul, mul_inv_cancel_left₀ hS_pos.ne']
      have hscale_Φ : S • ∑ i ∈ s, w' i • Φ (p i) = ∑ i ∈ s, w i • Φ (p i) := by
        rw [smul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        dsimp only [w']; rw [← mul_smul, mul_inv_cancel_left₀ hS_pos.ne']
      rw [sum_insert ha, sum_insert ha, ← hscale_p]
      refine ⟨hconv.1 (hp a (mem_insert_self a s)) hqC hwa hS_pos.le hsum, ?_⟩
      calc Φ (w a • p a + S • ∑ i ∈ s, w' i • p i)
          ≤ w a • Φ (p a) + S • Φ (∑ i ∈ s, w' i • p i) :=
            hconv.2 (hp a (mem_insert_self a s)) hqC hwa hS_pos.le hsum
        _ ≤ w a • Φ (p a) + S • ∑ i ∈ s, w' i • Φ (p i) :=
            add_le_add_right (smul_le_smul_of_nonneg_left hΦq hS_pos.le) _
        _ = w a • Φ (p a) + ∑ i ∈ s, w i • Φ (p i) := by rw [hscale_Φ]

end SegmentCalculus

/-! ### 2. Contractibility of Jensen's gap and generalized parallelogram laws -/

section JensenGapAndParallelogram

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]

/-- **`ω`-convex refinement of Jensen-gap contractibility**: if `Φ : E → F` is `ω`-convex and
Gâteaux differentiable on `C` with isotone Gâteaux differential, and `x₁, x₂, y₁, y₂ ∈ C`,
`t ∈ (0, 1)` satisfy `y₂ ≤ x₂ ≤ (1 - t) • y₁ + t • y₂ ≤ x₁ ≤ y₁`, then the `3`-point
`L↓`-majorization relation yields the `ω`-perturbed gap bound between `[x₂, x₁]` and `[y₂, y₁]`. -/
theorem jensen_gap_omegaConvexOn_le {C : Set E} {ω : ℝ → F} {Φ : E → F}
    (hconv : OmegaConvexOn C ω Φ) (hdiff : GateauxDifferentiableOn Φ C)
    (hiso : IsIsotoneDerivOn Φ C) {x₁ x₂ y₁ y₂ : E}
    (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C) (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hyx₂ : y₂ ≤ x₂) (hx₂m : x₂ ≤ (1 - t) • y₁ + t • y₂)
    (hmx₁ : (1 - t) • y₁ + t • y₂ ≤ x₁) (hx₁y : x₁ ≤ y₁) :
    ((1 - t) • Φ x₁ + t • Φ x₂ - Φ ((1 - t) • x₁ + t • x₂)) +
        ((1 - t) • ω ‖x₁ - y₁‖ +
          ω ‖((1 - t) • y₁ + t • y₂) - ((1 - t) • x₁ + t • x₂)‖ +
          t • ω ‖x₂ - y₂‖) ≤
      (1 - t) • Φ y₁ + t • Φ y₂ - Φ ((1 - t) • y₁ + t • y₂) := by
  let mx : E := (1 - t) • x₁ + t • x₂
  let my : E := (1 - t) • y₁ + t • y₂
  have hmxC : mx ∈ C := hconv.convex hx₁ hx₂ (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  have hmyC : my ∈ C := hconv.convex hy₁ hy₂ (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  let w : Fin 3 → ℝ := ![(1 - t) / 2, 1 / 2, t / 2]
  let u : Fin 3 → E := ![x₁, my, x₂]
  let v : Fin 3 → E := ![y₁, mx, y₂]
  have hw : IsProbWeight w := isProbWeight_def w |>.mpr
    ⟨fun k ↦ by
      fin_cases k <;>
        simp only [w, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] <;>
        linarith,
     by rw [Fin.sum_univ_three]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val]; ring⟩
  have hu_anti : Antitone u := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [u, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · exact le_rfl
    · exact hmx₁
    · exact hx₂m.trans hmx₁
    · exact absurd hij (by decide)
    · exact le_rfl
    · exact hx₂m
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have htot : ∑ k : Fin 3, w k • u k = ∑ k : Fin 3, w k • v k := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [w, u, v, mx, my, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  have hmaj : LDownMajorized w u v := ldownMajorized_def w u v |>.mpr
    ⟨weakLDownMajorized_def w u v |>.mpr ⟨hw, hu_anti, fun n ↦ ?_⟩, htot⟩
  · have huC : ∀ k, u k ∈ C := fun k ↦ by fin_cases k <;> [exact hx₁; exact hmyC; exact hx₂]
    have hvC : ∀ k, v k ∈ C := fun k ↦ by fin_cases k <;> [exact hy₁; exact hmxC; exact hy₂]
    have hle := hmaj.omegaConvexOn_le huC hvC hconv hdiff hiso
    have htwo := smul_le_smul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three] at htwo
    simp only [w, u, v, mx, my, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at htwo
    have hlhs_eq :
        ((1 - t) • Φ x₁ + t • Φ x₂ - Φ ((1 - t) • x₁ + t • x₂)) +
          ((1 - t) • ω ‖x₁ - y₁‖ +
            ω ‖((1 - t) • y₁ + t • y₂) - ((1 - t) • x₁ + t • x₂)‖ +
            t • ω ‖x₂ - y₂‖) =
        (2 : ℝ) • ((((1 - t) / 2) • Φ x₁ + (1 / 2 : ℝ) • Φ ((1 - t) • y₁ + t • y₂) +
            (t / 2) • Φ x₂) +
          (((1 - t) / 2) • ω ‖x₁ - y₁‖ +
            (1 / 2 : ℝ) • ω ‖((1 - t) • y₁ + t • y₂) - ((1 - t) • x₁ + t • x₂)‖ +
            (t / 2) • ω ‖x₂ - y₂‖)) -
          (Φ ((1 - t) • y₁ + t • y₂) + Φ ((1 - t) • x₁ + t • x₂)) := by module
    have hrhs_eq :
        (1 - t) • Φ y₁ + t • Φ y₂ - Φ ((1 - t) • y₁ + t • y₂) =
        (2 : ℝ) • (((1 - t) / 2) • Φ y₁ + (1 / 2 : ℝ) • Φ ((1 - t) • x₁ + t • x₂) +
            (t / 2) • Φ y₂) -
          (Φ ((1 - t) • y₁ + t • y₂) + Φ ((1 - t) • x₁ + t • x₂)) := by module
    rw [hlhs_eq, hrhs_eq]
    exact sub_le_sub_right htwo _
  · fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [show Iic (0 : Fin 3) = {0} by decide, sum_singleton, sum_singleton]
      exact smul_le_smul_of_nonneg_left hx₁y (by simp only [w, Matrix.cons_val_zero]; linarith)
    · rw [show Iic (1 : Fin 3) = {0, 1} by decide, sum_pair (by decide), sum_pair (by decide)]
      simp only [w, u, v, mx, my, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hl : ((1 - t) / 2) • x₁ + (1 / 2 : ℝ) • ((1 - t) • y₁ + t • y₂) =
          (((1 - t) / 2) • x₁ + ((1 - t) / 2) • y₁) + (t / 2) • y₂ := by module
      have hr : ((1 - t) / 2) • y₁ + (1 / 2 : ℝ) • ((1 - t) • x₁ + t • x₂) =
          (((1 - t) / 2) • x₁ + ((1 - t) / 2) • y₁) + (t / 2) • x₂ := by module
      rw [hl, hr]
      exact add_le_add_right (smul_le_smul_of_nonneg_left hyx₂ (by linarith)) _
    · rw [show Iic (2 : Fin 3) = univ by decide, htot]

/-- **Contractibility of Jensen's gap**: if `Φ : E → F` is convex and Gâteaux differentiable on
`C ⊆ E` with isotone Gâteaux differential, and `x₁, x₂, y₁, y₂ ∈ C`, `t ∈ (0, 1)` satisfy
`y₂ ≤ x₂ ≤ (1 - t) • y₁ + t • y₂ ≤ x₁ ≤ y₁`, then Jensen's gap on `(x₁, x₂)` is nonnegative and
bounded above by Jensen's gap on `(y₁, y₂)`. -/
theorem jensen_gap_contractible {C : Set E} {Φ : E → F}
    (hconv : ConvexOn ℝ C Φ) (hdiff : GateauxDifferentiableOn Φ C)
    (hiso : IsIsotoneDerivOn Φ C) {x₁ x₂ y₁ y₂ : E}
    (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C) (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hyx₂ : y₂ ≤ x₂) (hx₂m : x₂ ≤ (1 - t) • y₁ + t • y₂)
    (hmx₁ : (1 - t) • y₁ + t • y₂ ≤ x₁) (hx₁y : x₁ ≤ y₁) :
    0 ≤ (1 - t) • Φ x₁ + t • Φ x₂ - Φ ((1 - t) • x₁ + t • x₂) ∧
      (1 - t) • Φ x₁ + t • Φ x₂ - Φ ((1 - t) • x₁ + t • x₂) ≤
        (1 - t) • Φ y₁ + t • Φ y₂ - Φ ((1 - t) • y₁ + t • y₂) := by
  have hω0 : OmegaConvexOn C (0 : ℝ → F) Φ := omegaConvexOn_zero_iff_convexOn.mpr hconv
  refine ⟨?_, ?_⟩
  · have hj := hω0.ineq hx₁ hx₂ ht0 ht1
    simp only [Pi.zero_apply, smul_zero, sub_zero] at hj
    exact sub_nonneg.mpr hj
  · simpa using jensen_gap_omegaConvexOn_le hω0 hdiff hiso hx₁ hx₂ hy₁ hy₂ ht0 ht1
      hyx₂ hx₂m hmx₁ hx₁y

/-- **Generalized parallelogram law (midpoint formulation)**: if `Φ : E → F` is convex and
Gâteaux differentiable on `C` with isotone Gâteaux differential, and `x₁, x₂, y₁, y₂ ∈ C` satisfy
`y₂ ≤ x₂ ≤ x₁ ≤ y₁` and `(1 / 2 : ℝ) • (x₁ + x₂) = (1 / 2 : ℝ) • (y₁ + y₂)`, then
`Φ x₁ + Φ x₂ ≤ Φ y₁ + Φ y₂`. -/
theorem parallelogram_le_of_midpoint_eq {C : Set E} {Φ : E → F}
    (hconv : ConvexOn ℝ C Φ) (hdiff : GateauxDifferentiableOn Φ C)
    (hiso : IsIsotoneDerivOn Φ C) {x₁ x₂ y₁ y₂ : E}
    (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C) (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C)
    (hyx₂ : y₂ ≤ x₂) (hx₂₁ : x₂ ≤ x₁) (hx₁y : x₁ ≤ y₁)
    (hmid : (1 / 2 : ℝ) • (x₁ + x₂) = (1 / 2 : ℝ) • (y₁ + y₂)) :
    Φ x₁ + Φ x₂ ≤ Φ y₁ + Φ y₂ := by
  have hmy_eq : (1 - (1 / 2 : ℝ)) • y₁ + (1 / 2 : ℝ) • y₂ = (1 / 2 : ℝ) • (y₁ + y₂) := by module
  have hmx_eq : (1 - (1 / 2 : ℝ)) • x₁ + (1 / 2 : ℝ) • x₂ = (1 / 2 : ℝ) • (x₁ + x₂) := by module
  have hx₂m : x₂ ≤ (1 - (1 / 2 : ℝ)) • y₁ + (1 / 2 : ℝ) • y₂ :=
    calc x₂ = (1 / 2 : ℝ) • (x₂ + x₂) := by module
      _ ≤ (1 / 2 : ℝ) • (x₁ + x₂) :=
          smul_le_smul_of_nonneg_left (add_le_add_left hx₂₁ x₂) (by norm_num)
      _ = (1 / 2 : ℝ) • (y₁ + y₂) := hmid
      _ = (1 - (1 / 2 : ℝ)) • y₁ + (1 / 2 : ℝ) • y₂ := hmy_eq.symm
  have hmx₁ : (1 - (1 / 2 : ℝ)) • y₁ + (1 / 2 : ℝ) • y₂ ≤ x₁ :=
    calc (1 - (1 / 2 : ℝ)) • y₁ + (1 / 2 : ℝ) • y₂
        = (1 / 2 : ℝ) • (y₁ + y₂) := hmy_eq
      _ = (1 / 2 : ℝ) • (x₁ + x₂) := hmid.symm
      _ ≤ (1 / 2 : ℝ) • (x₁ + x₁) :=
          smul_le_smul_of_nonneg_left (add_le_add_right hx₂₁ x₁) (by norm_num)
      _ = x₁ := by module
  have hgap := (jensen_gap_contractible hconv hdiff hiso hx₁ hx₂ hy₁ hy₂
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hyx₂ hx₂m hmx₁ hx₁y).2
  rw [hmx_eq, hmy_eq, hmid] at hgap
  have hhalf : (1 - (1 / 2 : ℝ)) • Φ x₁ + (1 / 2 : ℝ) • Φ x₂ ≤
      (1 - (1 / 2 : ℝ)) • Φ y₁ + (1 / 2 : ℝ) • Φ y₂ :=
    sub_le_sub_iff_right _ |>.mp hgap
  have htwo := smul_le_smul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 2)
  have hlhs : (2 : ℝ) • ((1 - (1 / 2 : ℝ)) • Φ x₁ + (1 / 2 : ℝ) • Φ x₂) = Φ x₁ + Φ x₂ := by
    module
  have hrhs : (2 : ℝ) • ((1 - (1 / 2 : ℝ)) • Φ y₁ + (1 / 2 : ℝ) • Φ y₂) = Φ y₁ + Φ y₂ := by
    module
  rwa [hlhs, hrhs] at htwo

/-- **Generalized parallelogram law (equal-sum formulation)**: under `y₂ ≤ x₂ ≤ x₁ ≤ y₁` and
`x₁ + x₂ = y₁ + y₂` in `C`, one has `Φ x₁ + Φ x₂ ≤ Φ y₁ + Φ y₂`. -/
theorem parallelogram_le {C : Set E} {Φ : E → F}
    (hconv : ConvexOn ℝ C Φ) (hdiff : GateauxDifferentiableOn Φ C)
    (hiso : IsIsotoneDerivOn Φ C) {x₁ x₂ y₁ y₂ : E}
    (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C) (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C)
    (hyx₂ : y₂ ≤ x₂) (hx₂₁ : x₂ ≤ x₁) (hx₁y : x₁ ≤ y₁) (hsum : x₁ + x₂ = y₁ + y₂) :
    Φ x₁ + Φ x₂ ≤ Φ y₁ + Φ y₂ :=
  parallelogram_le_of_midpoint_eq hconv hdiff hiso hx₁ hx₂ hy₁ hy₂ hyx₂ hx₂₁ hx₁y
    (congrArg ((1 / 2 : ℝ) • ·) hsum)

/-- **`ω`-convex weak-majorization parallelogram law**: on an open set `C ⊆ E`, if `Φ : E → F` is
monotone, `ω`-convex, and Gâteaux differentiable on `C` with isotone differential, then for
`x₁, x₂, y₁, y₂ ∈ C` satisfying `x₂ ≤ x₁ ≤ y₁` and `x₁ + x₂ ≤ y₁ + y₂`, one has
`Φ x₁ + Φ x₂ + ω ‖x₁ - y₁‖ + ω ‖x₂ - y₂‖ ≤ Φ y₁ + Φ y₂`. -/
theorem parallelogram_omegaConvexOn_le_of_sum_le {C : Set E} (hC : IsOpen C)
    {ω : ℝ → F} {Φ : E → F} (hmono : MonotoneOn Φ C) (hconv : OmegaConvexOn C ω Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C)
    {x₁ x₂ y₁ y₂ : E} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C) (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C)
    (hx₂₁ : x₂ ≤ x₁) (hx₁y : x₁ ≤ y₁) (hsum : x₁ + x₂ ≤ y₁ + y₂) :
    Φ x₁ + Φ x₂ + ω ‖x₁ - y₁‖ + ω ‖x₂ - y₂‖ ≤ Φ y₁ + Φ y₂ := by
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let x : Fin 2 → E := ![x₁, x₂]
  let y : Fin 2 → E := ![y₁, y₂]
  have hw : IsProbWeight w :=
    isProbWeight_def w |>.mpr ⟨fun _ ↦ by norm_num [w], by rw [Fin.sum_univ_two]; norm_num [w]⟩
  have hmaj : WeakLDownMajorized w x y := weakLDownMajorized_def w x y |>.mpr
    ⟨hw, fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [x, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact le_rfl
      · exact hx₂₁
      · exact absurd hij (by decide)
      · exact le_rfl,
     fun n ↦ by
      fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [show Iic (0 : Fin 2) = {0} by decide, sum_singleton, sum_singleton]
        exact smul_le_smul_of_nonneg_left hx₁y (by norm_num [w])
      · rw [show Iic (1 : Fin 2) = univ by decide, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [w, x, y, Matrix.cons_val_zero, Matrix.cons_val_one, ← smul_add]
        exact smul_le_smul_of_nonneg_left hsum (by norm_num)⟩
  have hle := hmaj.omegaConvexOn_le hC
    (fun k ↦ by fin_cases k <;> [exact hx₁; exact hx₂])
    (fun k ↦ by fin_cases k <;> [exact hy₁; exact hy₂])
    hmono hconv hdiff hiso
  have htwo := smul_le_smul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at htwo
  simp only [w, x, y, Matrix.cons_val_zero, Matrix.cons_val_one] at htwo
  have hlhs : (2 : ℝ) • (((1 / 2 : ℝ) • Φ x₁ + (1 / 2 : ℝ) • Φ x₂) +
      ((1 / 2 : ℝ) • ω ‖x₁ - y₁‖ + (1 / 2 : ℝ) • ω ‖x₂ - y₂‖)) =
      Φ x₁ + Φ x₂ + ω ‖x₁ - y₁‖ + ω ‖x₂ - y₂‖ := by module
  have hrhs : (2 : ℝ) • ((1 / 2 : ℝ) • Φ y₁ + (1 / 2 : ℝ) • Φ y₂) = Φ y₁ + Φ y₂ := by module
  rwa [hlhs, hrhs] at htwo

/-- **Weak-majorization parallelogram law**: on an open set `C ⊆ E`, if `Φ : E → F` is monotone,
convex, and Gâteaux differentiable on `C` with isotone differential, then `x₂ ≤ x₁ ≤ y₁` and
`x₁ + x₂ ≤ y₁ + y₂` in `C` imply `Φ x₁ + Φ x₂ ≤ Φ y₁ + Φ y₂`. -/
theorem parallelogram_le_of_sum_le {C : Set E} (hC : IsOpen C) {Φ : E → F}
    (hmono : MonotoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C)
    {x₁ x₂ y₁ y₂ : E} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C) (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C)
    (hx₂₁ : x₂ ≤ x₁) (hx₁y : x₁ ≤ y₁) (hsum : x₁ + x₂ ≤ y₁ + y₂) :
    Φ x₁ + Φ x₂ ≤ Φ y₁ + Φ y₂ := by
  simpa using parallelogram_omegaConvexOn_le_of_sum_le hC hmono
    (omegaConvexOn_zero_iff_convexOn.mpr hconv) hdiff hiso hx₁ hx₂ hy₁ hy₂ hx₂₁ hx₁y hsum

/-- Positive-cone specialization of `parallelogram_le_of_sum_le` when `Set.Ici (0 : E) ⊆ C` and
`x₁, x₂, y₁, y₂` lie in the nonnegative cone `E_+`. -/
theorem parallelogram_le_of_nonneg_sum_le {C : Set E} (hC : IsOpen C)
    (hcone : Set.Ici (0 : E) ⊆ C) {Φ : E → F}
    (hmono : MonotoneOn Φ C) (hconv : ConvexOn ℝ C Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C)
    {x₁ x₂ y₁ y₂ : E} (hx₂_nn : 0 ≤ x₂) (hy₂_nn : 0 ≤ y₂)
    (hx₂₁ : x₂ ≤ x₁) (hx₁y : x₁ ≤ y₁) (hsum : x₁ + x₂ ≤ y₁ + y₂) :
    Φ x₁ + Φ x₂ ≤ Φ y₁ + Φ y₂ :=
  parallelogram_le_of_sum_le hC hmono hconv hdiff hiso
    (hcone (hx₂_nn.trans hx₂₁)) (hcone hx₂_nn) (hcone ((hx₂_nn.trans hx₂₁).trans hx₁y))
    (hcone hy₂_nn) hx₂₁ hx₁y hsum

end JensenGapAndParallelogram

/-! ### 3. Szegő–Bellman inequality, statement discrepancies, and Olkin's weighted extension -/

section SzegoBellmanCounterexamples

/-- **Counterexample (1D printed `ω`-remainder)**: on `E = F = ℝ`, `C = Set.univ`, `Φ(t) = t ^ 2`,
and `ω(r) = r ^ 2`, `Φ` is smooth, `ω`-convex, and has isotone differential on `C`, yet with
`x_{n+1} := 0` the printed remainder `∑ k, ω ‖x_k - x_{k+1}‖ + ω ‖∑ (-1)^k x_k‖` makes the
right-hand side strictly exceed the left-hand side at `n = 1, x = ![1]` (`3 > 1`),
`n = 2, x = ![1, 1]` (`1 > 0`), and `n = 2, x = ![2, 1]` (`4 > 3`). -/
theorem not_szego_bellman_printed_omega_real_unrepaired :
    let C : Set ℝ := Set.univ
    let Φ : ℝ → ℝ := fun t ↦ t ^ 2
    let ω : ℝ → ℝ := fun r ↦ r ^ 2
    let sbPrinted {n : ℕ} (x : Fin n → ℝ) : Prop :=
      Φ (∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) * x k) +
        (∑ k : Fin n, ω ‖x k - (if hk : (k : ℕ) + 1 < n then x ⟨(k : ℕ) + 1, hk⟩ else 0)‖) +
        ω ‖∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) * x k‖ ≤
      (1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ)) * Φ 0 +
        ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) * Φ (x k)
    IsOpen C ∧ (0 : ℝ) ∈ C ∧ OmegaConvexOn C ω Φ ∧ GateauxDifferentiableOn Φ C ∧
      IsIsotoneDerivOn Φ C ∧
      (Antitone (![1] : Fin 1 → ℝ) ∧ (∀ k, 0 ≤ (![1] : Fin 1 → ℝ) k) ∧ ¬ sbPrinted ![1]) ∧
      (Antitone (![1, 1] : Fin 2 → ℝ) ∧ (∀ k, 0 ≤ (![1, 1] : Fin 2 → ℝ) k) ∧
        ¬ sbPrinted ![1, 1]) ∧
      (Antitone (![2, 1] : Fin 2 → ℝ) ∧ (∀ k, 0 ≤ (![2, 1] : Fin 2 → ℝ) k) ∧
        ¬ sbPrinted ![2, 1]) := by
  intro C Φ ω sbPrinted
  have hconv : OmegaConvexOn C ω Φ := omegaConvexOn_def C ω Φ |>.mpr ⟨convex_univ,
    fun u _ v _ t _ _ ↦ by
      simp only [Φ, ω, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      linarith [le_refl (((1 - t) * u + t * v) ^ 2)]⟩
  have hderiv : ∀ a : ℝ,
      _root_.HasGateauxDerivAt Φ ((2 * a) • ContinuousLinearMap.id ℝ ℝ) a := fun a ↦ by
    have hd : HasDerivAt Φ (2 * a) a := by simpa using hasDerivAt_pow 2 a
    exact (hd.hasFDerivAt.congr_fderiv (by ext; simp)).hasGateauxDerivAt
  have hdiff : GateauxDifferentiableOn Φ C :=
    gateauxDifferentiableOn_def Φ C |>.mpr fun a _ ↦ (hderiv a).gateauxDifferentiableAt
  have hiso : IsIsotoneDerivOn Φ C := isIsotoneDerivOn_of_convexOn_real
    (omegaConvexOn_zero_iff_convexOn.mp (hconv.of_zero_of_nonneg fun r _ ↦ sq_nonneg r)) hdiff
  refine ⟨isOpen_univ, Set.mem_univ 0, hconv, hdiff, hiso, ?_, ?_, ?_⟩
  · refine ⟨fun i j _ ↦ by fin_cases i; fin_cases j; norm_num,
      fun k ↦ by fin_cases k; norm_num, ?_⟩
    dsimp only [sbPrinted]
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Φ, ω, Fin.val_zero, pow_zero, one_mul, Fin.isValue, Matrix.cons_val_zero,
      Real.norm_eq_abs, sq_abs]
    norm_num
  · refine ⟨fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num,
      fun k ↦ by fin_cases k <;> norm_num, ?_⟩
    dsimp only [sbPrinted]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Φ, ω, Fin.val_zero, pow_zero, Fin.val_one, pow_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num
  · refine ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · norm_num
      · norm_num
      · exact absurd hij (by decide)
      · norm_num,
      fun k ↦ by fin_cases k <;> norm_num, ?_⟩
    dsimp only [sbPrinted]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Φ, ω, Fin.val_zero, pow_zero, Fin.val_one, pow_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    norm_num

/-- **Counterexample (zero Szegő–Bellman gap in `ℝ²`)**: on `E = EuclideanSpace ℝ (Fin 2)`,
`C = Set.univ`, `Φ(u) = (1 / 2) * ‖u‖ ^ 2`, and `ω(r) = (1 / 2) * r ^ 2`, `Φ` is uniformly convex
with modulus `ω` (`UniformlyConvexModulusOn Set.univ ω Φ`), smooth, and has isotone differential,
and `x = ![(1, 1), (0, 1)]` satisfies `x 0 ≥ x 1 ≥ 0` with `‖x 0 - x 1‖ = 1 > 0` and
`‖x 1‖ = 1 > 0`, yet `Φ 0 + Φ (x 0) - Φ (x 1) - Φ (x 0 - x 1) = 0`, ruling out any positive
`ω`-remainder in dimension `d ≥ 2`. -/
theorem szego_bellman_zero_gap_euclidean2 :
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
    let ω : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * r ^ 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1]]
    UniformlyConvexModulusOn Set.univ ω Φ ∧ GateauxDifferentiableOn Φ Set.univ ∧
      IsIsotoneDerivOn Φ Set.univ ∧ Antitone x ∧ (∀ k, 0 ≤ x k) ∧
      ‖x 0 - x 1‖ = 1 ∧ ‖x 1‖ = 1 ∧
      Φ 0 + Φ (x 0) - Φ (x 1) - Φ (x 0 - x 1) = 0 := by
  intro Φ ω x
  have hsc : StrongConvexOn Set.univ 1 Φ := by
    rw [strongConvexOn_iff_convex]
    have hzero : (fun u : EuclideanSpace ℝ (Fin 2) ↦ Φ u - (1 : ℝ) / 2 * ‖u‖ ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext u; dsimp only [Φ]; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  have hω : OmegaConvexOn Set.univ ω Φ := strongConvexOn_iff_omegaConvexOn.mp hsc
  have hunif : UniformlyConvexModulusOn Set.univ ω Φ :=
    uniformlyConvexModulusOn_def Set.univ ω Φ |>.mpr ⟨hω, by norm_num [ω], fun r hr ↦ by
      dsimp only [ω]; positivity⟩
  have hfderiv : ∀ a : EuclideanSpace ℝ (Fin 2),
      _root_.HasGateauxDerivAt Φ (innerSL ℝ a) a := fun a ↦ by
    have hd : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ a) a := by
      refine (hasFDerivAt_id a).norm_sq.congr_fderiv ?_
      ext v; simp [two_smul]
    have hd' : HasFDerivAt Φ ((1 / 2 : ℝ) • ((2 : ℝ) • innerSL ℝ a)) a :=
      hd.const_smul (1 / 2 : ℝ)
    rw [← mul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at hd'
    exact hd'.hasGateauxDerivAt
  have hdiff : GateauxDifferentiableOn Φ Set.univ :=
    gateauxDifferentiableOn_def Φ Set.univ |>.mpr fun a _ ↦ (hfderiv a).gateauxDifferentiableAt
  have hiso : IsIsotoneDerivOn Φ Set.univ :=
    isIsotoneDerivOn_def Φ Set.univ |>.mpr fun u _ v _ huv ↦ by
      rw [(hfderiv u).gateauxDeriv, (hfderiv v).gateauxDeriv]
      refine operatorConeLe_def _ _ |>.mpr fun h hh ↦ ?_
      rw [innerSL_apply_apply, innerSL_apply_apply, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      have hu0 : u.ofLp 0 ≤ v.ofLp 0 := huv 0
      have hu1 : u.ofLp 1 ≤ v.ofLp 1 := huv 1
      have hh0 : 0 ≤ h.ofLp 0 := hh 0
      have hh1 : 0 ≤ h.ofLp 1 := hh 1
      nlinarith
  have hanti : Antitone x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · intro r; fin_cases r <;> norm_num [x]
    · exact absurd hij (by decide)
    · exact le_rfl
  have hnn : ∀ k, 0 ≤ x k := fun k r ↦ by fin_cases k <;> fin_cases r <;> norm_num [x]
  have hnorm_sub : ‖x 0 - x 1‖ = 1 := by
    have hsq : ‖x 0 - x 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]
      norm_num [x]
    nlinarith [norm_nonneg (x 0 - x 1)]
  have hnorm_x1 : ‖x 1‖ = 1 := by
    have hsq : ‖x 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [x]
    nlinarith [norm_nonneg (x 1)]
  have hgap : Φ 0 + Φ (x 0) - Φ (x 1) - Φ (x 0 - x 1) = 0 := by
    simp only [Φ, norm_zero, hnorm_x1, hnorm_sub]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num [x]
  exact ⟨hunif, hdiff, hiso, hanti, hnn, hnorm_sub, hnorm_x1, hgap⟩

/-- **Counterexample (alternating sum escaping a non-order-convex open convex set in `ℝ²`)**:
`C = {u ∈ ℝ² | -1/5 < u 1 ∧ u 1 < u 0 + 1/5 ∧ u 0 < 6/5}` is open and convex, contains `0` and
the antitone nonnegative tuple `x = ![(1, 1), (1, 0), (0, 0)]`, yet the alternating sum
`x 0 - x 1 + x 2 = (0, 1)` lies outside `C`; defining `Φ` to vanish on `C` and equal `1` outside
`C` satisfies convexity, Gâteaux differentiability, and isotone differential on `C` while
violating the Szegő–Bellman inequality (`1 ≤ 0`) when order-interval containment is omitted. -/
theorem not_szego_bellman_non_ordConnected_domain_unrepaired :
    let C : Set (EuclideanSpace ℝ (Fin 2)) :=
      {u | -1 / 5 < u 1 ∧ u 1 < u 0 + 1 / 5 ∧ u 0 < 6 / 5}
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 0]]
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := Cᶜ.indicator (fun _ ↦ 1)
    IsOpen C ∧ Convex ℝ C ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ C ∧
      (∀ k, x k ∈ C) ∧ Antitone x ∧ (∀ k, 0 ≤ x k) ∧
      (∑ k : Fin 3, (-1 : ℝ) ^ (k : ℕ) • x k) ∉ C ∧
      ConvexOn ℝ C Φ ∧ GateauxDifferentiableOn Φ C ∧ IsIsotoneDerivOn Φ C ∧
      ¬ (Φ (∑ k : Fin 3, (-1 : ℝ) ^ (k : ℕ) • x k) ≤
          (1 - ∑ k : Fin 3, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
            ∑ k : Fin 3, (-1 : ℝ) ^ (k : ℕ) • Φ (x k)) := by
  intro C x Φ
  have hC_open : IsOpen C := by
    have h1 : IsOpen {u : EuclideanSpace ℝ (Fin 2) | -1 / 5 < u 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have h2 : IsOpen {u : EuclideanSpace ℝ (Fin 2) | u 1 < u 0 + 1 / 5} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.add continuous_const)
    have h3 : IsOpen {u : EuclideanSpace ℝ (Fin 2) | u 0 < 6 / 5} :=
      isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const
    exact h1.inter (h2.inter h3)
  have hC_conv : Convex ℝ C := fun u hu v hv a b ha hb hab ↦ by
    obtain ⟨hu1, hu2, hu3⟩ := hu
    obtain ⟨hv1, hv2, hv3⟩ := hv
    have hlt : ∀ x₁ x₂ t : ℝ, x₁ < t → x₂ < t → a * x₁ + b * x₂ < t := fun x₁ x₂ t h₁ h₂ ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · obtain rfl : b = 1 := by linarith
        linarith
      · have hax : a * x₁ < a * t := mul_lt_mul_of_pos_left h₁ ha'
        have hbx : b * x₂ ≤ b * t := mul_le_mul_of_nonneg_left h₂.le hb
        linarith [show a * t + b * t = t by rw [← add_mul, hab, one_mul]]
    change -1 / 5 < (a • u + b • v).ofLp 1 ∧
      (a • u + b • v).ofLp 1 < (a • u + b • v).ofLp 0 + 1 / 5 ∧
      (a • u + b • v).ofLp 0 < 6 / 5
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 := hlt (-u.ofLp 1) (-v.ofLp 1) (1 / 5) (by linarith) (by linarith)
    have h2 := hlt (u.ofLp 1 - u.ofLp 0) (v.ofLp 1 - v.ofLp 0) (1 / 5) (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, hlt (u.ofLp 0) (v.ofLp 0) (6 / 5) hu3 hv3⟩
  have h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C := by
    change -1 / 5 < (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 < (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 + 1 / 5 ∧
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 < 6 / 5
    simp only [PiLp.zero_apply]
    norm_num
  have hxC : ∀ k, x k ∈ C := fun k ↦ by
    fin_cases k <;> norm_num [C, x]
  have hanti : Antitone x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      [exact le_rfl; intro r; intro r; exact absurd hij (by decide); exact le_rfl; intro r;
       exact absurd hij (by decide); exact absurd hij (by decide); exact le_rfl] <;>
      fin_cases r <;> norm_num [x]
  have hnn : ∀ k, 0 ≤ x k := fun k r ↦ by
    fin_cases k <;> fin_cases r <;> norm_num [x]
  have hsum_val : ∑ k : Fin 3, (-1 : ℝ) ^ (k : ℕ) • x k = WithLp.toLp 2 ![0, 1] := by
    ext r
    rw [Fin.sum_univ_three]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fin_cases r <;> norm_num [x]
  have hsum_not_mem : (∑ k : Fin 3, (-1 : ℝ) ^ (k : ℕ) • x k) ∉ C := by
    rw [hsum_val]
    intro hmem
    have h2 : (1 : ℝ) < 0 + 1 / 5 := hmem.2.1
    norm_num at h2
  have hΦ_zero_on : ∀ u ∈ C, Φ u = 0 := fun u hu ↦
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hu) _
  have hconv : ConvexOn ℝ C Φ :=
    ⟨hC_conv, fun u hu v hv a b ha hb hab ↦ by
      rw [hΦ_zero_on u hu, hΦ_zero_on v hv, hΦ_zero_on _ (hC_conv hu hv ha hb hab)]
      simp⟩
  have hderiv : ∀ a ∈ C, _root_.HasGateauxDerivAt Φ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) a :=
    fun a ha ↦ by
      have hfd : HasFDerivAt Φ (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) a := by
        refine (hasFDerivAt_const (0 : ℝ) a).congr_of_eventuallyEq ?_
        filter_upwards [hC_open.mem_nhds ha] with u hu
        exact hΦ_zero_on u hu
      exact hfd.hasGateauxDerivAt
  have hdiff : GateauxDifferentiableOn Φ C :=
    gateauxDifferentiableOn_def Φ C |>.mpr fun a ha ↦ (hderiv a ha).gateauxDifferentiableAt
  have hiso : IsIsotoneDerivOn Φ C :=
    isIsotoneDerivOn_def Φ C |>.mpr fun a ha b hb _ ↦ by
      rw [(hderiv a ha).gateauxDeriv, (hderiv b hb).gateauxDeriv]
      exact OperatorConeLe.refl 0
  refine ⟨hC_open, hC_conv, h0C, hxC, hanti, hnn, hsum_not_mem, hconv, hdiff, hiso, ?_⟩
  have hΦ_out : Φ (∑ k : Fin 3, (-1 : ℝ) ^ (k : ℕ) • x k) = 1 :=
    Set.indicator_of_mem hsum_not_mem _
  rw [hΦ_out, hΦ_zero_on 0 h0C, Fin.sum_univ_three, Fin.sum_univ_three]
  rw [hΦ_zero_on (x 0) (hxC 0), hΦ_zero_on (x 1) (hxC 1), hΦ_zero_on (x 2) (hxC 2)]
  norm_num

end SzegoBellmanCounterexamples

section SzegoBellmanAndOlkin

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]

omit [IsOrderedModule ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F] in
private lemma altSum_bounds : ∀ {n : ℕ} (x : Fin n → E), Antitone x → (∀ k, 0 ≤ x k) →
    (0 ≤ ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • x k) ∧
      (∀ (hn : 0 < n), ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • x k ≤ x ⟨0, hn⟩)
  | 0, _, _, _ => ⟨by simp, fun hn ↦ absurd hn (lt_irrefl 0)⟩
  | n + 1, x, hanti, hnn => by
    let tail : Fin n → E := fun k ↦ x k.succ
    have htail_anti : Antitone tail := fun i j hij ↦ hanti (Fin.succ_le_succ_iff.mpr hij)
    have htail_nn : ∀ k, 0 ≤ tail k := fun k ↦ hnn k.succ
    obtain ⟨htail_ge, htail_le⟩ := altSum_bounds tail htail_anti htail_nn
    have hsplit : ∑ k : Fin (n + 1), ((-1 : ℝ) ^ (k : ℕ)) • x k =
        x 0 - ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • tail k := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg, mul_one,
        neg_smul, sum_neg_distrib, sub_eq_add_neg, tail]
    rw [hsplit]
    refine ⟨?_, fun _ ↦ sub_le_self (x 0) htail_ge⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hnn 0]
    · exact sub_nonneg.mpr ((htail_le hn).trans (hanti (Fin.zero_le _)))

omit [IsOrderedModule ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F] in
private lemma altSum_mem_of_Icc {C : Set E} (h0 : (0 : E) ∈ C) {n : ℕ} {x : Fin n → E}
    (hanti : Antitone x) (hnn : ∀ k, 0 ≤ x k) (hIcc : ∀ k : Fin n, Set.Icc (0 : E) (x k) ⊆ C) :
    ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • x k ∈ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h0
  · obtain ⟨hge, hle⟩ := altSum_bounds x hanti hnn
    exact hIcc ⟨0, hn⟩ ⟨hge, hle hn⟩

omit [IsOrderedModule ℝ E] in
/-- **Repaired ordered-Banach-space Szegő–Bellman inequality**: on a convex set `C ⊆ E` with
`0 ∈ C`, if `Φ : E → F` is Gâteaux differentiable on `C` with isotone Gâteaux differential, and
`x : Fin n → E` is antitone and nonnegative with `Set.Icc 0 (x k) ⊆ C` for every `k`, then
`Φ (∑ k, (-1)^k • x k) ≤ (1 - ∑ k, (-1)^k) • Φ 0 + ∑ k, (-1)^k • Φ (x k)`. -/
theorem szego_bellman_le {C : Set E} (hC : Convex ℝ C) (h0 : (0 : E) ∈ C)
    {Φ : E → F} (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∀ {n : ℕ} {x : Fin n → E}, Antitone x → (∀ k, 0 ≤ x k) →
      (∀ k : Fin n, Set.Icc (0 : E) (x k) ⊆ C) →
      Φ (∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • x k) ≤
        (1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
          ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • Φ (x k)
  | 0, _, _, _, _ => by simp
  | 1, _, _, _, _ => by simp
  | n + 2, x, hanti, hnn, hIcc => by
    let tail : Fin n → E := fun k ↦ x k.succ.succ
    have htail_anti : Antitone tail := fun i j hij ↦
      hanti (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr hij))
    have htail_nn : ∀ k, 0 ≤ tail k := fun k ↦ hnn k.succ.succ
    have htail_Icc : ∀ k, Set.Icc (0 : E) (tail k) ⊆ C := fun k ↦ hIcc k.succ.succ
    have ih := szego_bellman_le hC h0 hdiff hiso htail_anti htail_nn htail_Icc
    set s : E := ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • tail k
    obtain ⟨hs_nn, hs_le⟩ := altSum_bounds tail htail_anti htail_nn
    have hs_le_x1 : s ≤ x 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa [s] using hnn 1
      · exact (hs_le hn).trans (hanti (by simp [Fin.le_def]))
    have hs_le_x0 : s ≤ x 0 := hs_le_x1.trans (hanti (Fin.zero_le 1))
    have hsum_eq : ∑ k : Fin (n + 2), ((-1 : ℝ) ^ (k : ℕ)) • x k = x 0 - x 1 + s := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.succ_zero_eq_one, Fin.val_one,
        Fin.val_succ, pow_succ, mul_neg, mul_one, neg_neg, neg_smul, tail, s]
      abel
    have hsign_eq : ∑ k : Fin (n + 2), (-1 : ℝ) ^ (k : ℕ) =
        ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.succ_zero_eq_one, Fin.val_one,
        Fin.val_succ, pow_succ, mul_neg, mul_one, neg_neg]
      ring
    have hΦ_eq : ∑ k : Fin (n + 2), ((-1 : ℝ) ^ (k : ℕ)) • Φ (x k) =
        Φ (x 0) - Φ (x 1) + ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • Φ (tail k) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.succ_zero_eq_one, Fin.val_one,
        Fin.val_succ, pow_succ, mul_neg, mul_one, neg_neg, neg_smul, tail]
      abel
    have haC : s ∈ C := hIcc 0 ⟨hs_nn, hs_le_x0⟩
    have hh_nn : 0 ≤ x 0 - x 1 := sub_nonneg.mpr (hanti (Fin.zero_le 1))
    have hk_nn : 0 ≤ x 1 - s := sub_nonneg.mpr hs_le_x1
    have hs_h_eq : s + (x 0 - x 1) = x 0 - x 1 + s := add_comm _ _
    have hs_k_eq : s + (x 1 - s) = x 1 := add_sub_cancel _ _
    have hs_hk_eq : s + (x 0 - x 1) + (x 1 - s) = x 0 := by abel
    have hahC : s + (x 0 - x 1) ∈ C :=
      hIcc 0 ⟨add_nonneg hs_nn hh_nn, by
        have hle : s + (x 0 - x 1) ≤ x 1 + (x 0 - x 1) := add_le_add_left hs_le_x1 _
        rwa [add_sub_cancel] at hle⟩
    have hakC : s + (x 1 - s) ∈ C := by
      rw [hs_k_eq]; exact hIcc 1 ⟨hnn 1, le_rfl⟩
    have hahkC : s + (x 0 - x 1) + (x 1 - s) ∈ C := by
      rw [hs_hk_eq]; exact hIcc 0 ⟨hnn 0, le_rfl⟩
    have h4 := four_point_increment_le hC hdiff hiso hh_nn hk_nn haC hahC hakC hahkC
    rw [hs_hk_eq, hs_h_eq, hs_k_eq] at h4
    rw [hsum_eq, hsign_eq, hΦ_eq]
    calc Φ (x 0 - x 1 + s)
        = (Φ (x 0 - x 1 + s) + Φ (x 1)) - Φ (x 1) := (add_sub_cancel_right _ _).symm
      _ ≤ (Φ (x 0) + Φ s) - Φ (x 1) := sub_le_sub_right h4 _
      _ = Φ (x 0) - Φ (x 1) + Φ s := by abel
      _ ≤ Φ (x 0) - Φ (x 1) +
            ((1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
              ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • Φ (tail k)) := add_le_add_right ih _
      _ = (1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
            (Φ (x 0) - Φ (x 1) + ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • Φ (tail k)) := by abel

omit [IsOrderedModule ℝ E] in
/-- Convenience wrapper of `szego_bellman_le` taking `OmegaConvexOn C ω Φ` directly (using only
`hconv.convex`). -/
theorem szego_bellman_omegaConvexOn_le {C : Set E} (h0 : (0 : E) ∈ C)
    {ω : ℝ → F} {Φ : E → F} (hconv : OmegaConvexOn C ω Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C)
    {n : ℕ} {x : Fin n → E} (hanti : Antitone x) (hnn : ∀ k, 0 ≤ x k)
    (hIcc : ∀ k : Fin n, Set.Icc (0 : E) (x k) ⊆ C) :
    Φ (∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • x k) ≤
      (1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
        ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • Φ (x k) :=
  szego_bellman_le hconv.convex h0 hdiff hiso hanti hnn hIcc

omit [IsOrderedModule ℝ E] in
/-- Order-connected domain specialization of `szego_bellman_le` (covering any real interval, any
box containing `0`, the nonnegative cone, or `Set.univ`). -/
theorem szego_bellman_ordConnected_le {C : Set E} (hC : Convex ℝ C) (hord : C.OrdConnected)
    (h0 : (0 : E) ∈ C) {Φ : E → F} (hdiff : GateauxDifferentiableOn Φ C)
    (hiso : IsIsotoneDerivOn Φ C) {n : ℕ} {x : Fin n → E} (hanti : Antitone x)
    (hnn : ∀ k, 0 ≤ x k) (hxC : ∀ k, x k ∈ C) :
    Φ (∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • x k) ≤
      (1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
        ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • Φ (x k) :=
  szego_bellman_le hC h0 hdiff hiso hanti hnn fun k ↦ hord.out h0 (hxC k)

private lemma olkin_abel_sum {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (a : Fin n → V) :
    let wExt : Fin (n + 1) → ℝ := fun j ↦ if hj : (j : ℕ) < n then w ⟨j, hj⟩ else 0
    let c : Fin (n + 1) → ℝ := fun j ↦
      if h : (j : ℕ) = 0 then 1 - w ⟨0, hn⟩
      else w ⟨j - 1, by omega⟩ - wExt j
    ∑ j : Fin (n + 1),
        c j • ∑ k : Fin j.val, a ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩ =
      ∑ k : Fin n, w k • a k := by
  intro wExt c
  have hrewrite : ∀ j : Fin (n + 1),
      c j • ∑ k : Fin j.val, a ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩ =
        ∑ k : Fin n, (if (k : ℕ) < (j : ℕ) then c j else 0) • a k := fun j ↦ by
    let emb : Fin j.val ↪ Fin n :=
      ⟨fun k : Fin j.val ↦ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩,
        fun a₁ a₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hflt : (univ.filter fun k : Fin n ↦ (k : ℕ) < (j : ℕ)) = univ.map emb := by
      ext k
      simp only [mem_filter, Finset.mem_map, mem_univ, true_and, emb]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨m, hm⟩ ↦ hm ▸ m.isLt⟩
    calc c j • ∑ k : Fin j.val, a (emb k)
        = ∑ k : Fin j.val, c j • a (emb k) := smul_sum
      _ = ∑ k ∈ univ.map emb, c j • a k := (sum_map univ emb fun k ↦ c j • a k).symm
      _ = ∑ k ∈ univ.filter (fun k : Fin n ↦ (k : ℕ) < (j : ℕ)), c j • a k := by rw [← hflt]
      _ = ∑ k : Fin n, if (k : ℕ) < (j : ℕ) then c j • a k else 0 := sum_filter _ _
      _ = ∑ k : Fin n, (if (k : ℕ) < (j : ℕ) then c j else 0) • a k := by
          simp_rw [ite_smul, zero_smul]
  simp_rw [hrewrite]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_smul]
  congr 1
  have hstep : ∀ d (hd : k.val + d ≤ n),
      ∑ j : Fin (n + 1), (if k.val < j.val ∧ j.val ≤ k.val + d then c j else 0) =
        w k - wExt ⟨k.val + d, Nat.lt_succ_of_le hd⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      have h0 : ∑ j : Fin (n + 1),
          (if k.val < j.val ∧ j.val ≤ k.val + 0 then c j else 0) = 0 :=
        sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
      rw [h0]
      have heq : wExt ⟨k.val + 0, by omega⟩ = w k := by
        simp [wExt, k.isLt]
      rw [heq, sub_self]
    | succ d ih =>
      intro hd
      let jTop : Fin (n + 1) := ⟨k.val + d + 1, by omega⟩
      have hsplit : ∀ j : Fin (n + 1),
          (if k.val < j.val ∧ j.val ≤ k.val + (d + 1) then c j else 0) =
            (if k.val < j.val ∧ j.val ≤ k.val + d then c j else 0) +
              if j = jTop then c j else 0 := fun j ↦ by
        by_cases hj : j = jTop
        · subst hj; simp [jTop]
        · have hjne : j.val ≠ k.val + d + 1 := fun h ↦ hj (Fin.ext h)
          simp only [hj, ↓reduceIte, add_zero]
          by_cases hcond : k.val < j.val ∧ j.val ≤ k.val + d
          · have hcond' : k.val < j.val ∧ j.val ≤ k.val + (d + 1) := ⟨hcond.1, by omega⟩
            simp [hcond, hcond']
          · have hcond' : ¬ (k.val < j.val ∧ j.val ≤ k.val + (d + 1)) := by omega
            simp [hcond, hcond']
      simp_rw [hsplit]
      rw [sum_add_distrib, ih (Nat.le_of_succ_le hd), sum_ite_eq' univ jTop]
      simp only [mem_univ, ↓reduceIte]
      have hcTop : c jTop = w ⟨k.val + d, by omega⟩ -
          wExt ⟨k.val + (d + 1), by omega⟩ := by
        simp only [c, jTop, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
        rfl
      have hkd_lt : k.val + d < n := by omega
      have hprev : wExt ⟨k.val + d, by omega⟩ = w ⟨k.val + d, hkd_lt⟩ := by
        simp [wExt, hkd_lt]
      rw [hcTop, hprev]; ring
  have hfull := hstep (n - k.val) (by omega)
  have hadd : k.val + (n - k.val) = n := by omega
  have hlast : wExt ⟨k.val + (n - k.val), by omega⟩ = 0 := by
    simp [wExt, hadd]
  rw [hlast, sub_zero] at hfull
  rw [← hfull]
  refine sum_congr rfl fun j _ ↦ ?_
  have hjle : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  simp [hadd, hjle]

omit [IsOrderedModule ℝ E] in
/-- **Olkin's weighted Szegő–Bellman inequality in ordered Banach spaces**: under convexity of
`Φ : E → F` on `C` (`0 ∈ C`), Gâteaux differentiability, and `IsIsotoneDerivOn Φ C`, if
`x : Fin n → E` is antitone and nonnegative with `Set.Icc 0 (x k) ⊆ C` and `w : Fin n → ℝ` is
antitone with `0 ≤ w k ≤ 1`, then
`Φ (∑ k, ((-1)^k * w k) • x k) ≤ (1 - ∑ k, (-1)^k * w k) • Φ 0 + ∑ k, ((-1)^k * w k) • Φ (x k)`.
-/
theorem olkin_weighted_szego_bellman_le {C : Set E} (h0 : (0 : E) ∈ C)
    {Φ : E → F} (hconv : ConvexOn ℝ C Φ) (hdiff : GateauxDifferentiableOn Φ C)
    (hiso : IsIsotoneDerivOn Φ C) {n : ℕ} {x : Fin n → E} (hanti : Antitone x)
    (hnn : ∀ k, 0 ≤ x k) (hIcc : ∀ k : Fin n, Set.Icc (0 : E) (x k) ⊆ C)
    {w : Fin n → ℝ} (hw_anti : Antitone w) (hw_nn : ∀ k, 0 ≤ w k) (hw_le : ∀ k, w k ≤ 1) :
    Φ (∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ) * w k) • x k) ≤
      (1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) * w k) • Φ 0 +
        ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ) * w k) • Φ (x k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · let wExt : Fin (n + 1) → ℝ := fun j ↦ if hj : (j : ℕ) < n then w ⟨j, hj⟩ else 0
    let c : Fin (n + 1) → ℝ := fun j ↦
      if h : (j : ℕ) = 0 then 1 - w ⟨0, hn⟩
      else w ⟨j - 1, by omega⟩ - wExt j
    let p : Fin (n + 1) → E := fun j ↦
      ∑ k : Fin j.val, ((-1 : ℝ) ^ (k : ℕ)) •
        x ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩
    have hc_nn : ∀ j : Fin (n + 1), 0 ≤ c j := fun j ↦ by
      dsimp only [c]
      split_ifs with hj
      · exact sub_nonneg.mpr (hw_le ⟨0, hn⟩)
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with hjn | hjlt
        · simp only [wExt, hjn, lt_irrefl, ↓reduceDIte, sub_zero]
          exact hw_nn _
        · simp only [wExt, hjlt, ↓reduceDIte]
          exact sub_nonneg.mpr (hw_anti (Fin.le_def.mpr (Nat.pred_le _)))
    have hc_sum : ∑ j : Fin (n + 1), c j = 1 := by
      have htel : ∑ i : Fin n, c i.succ = w ⟨0, hn⟩ := by
        have hstep : ∀ m (hm : m ≤ n),
            ∑ i : Fin m, (w ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ -
              wExt ⟨i.val + 1, by omega⟩) =
            if 0 < m then w ⟨0, hn⟩ - wExt ⟨m, Nat.lt_succ_of_le hm⟩ else 0 := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih (Nat.le_of_succ_le hm)]
            rcases Nat.eq_zero_or_pos m with rfl | hm0
            · simp
            · simp only [hm0, Nat.succ_pos m, ↓reduceIte]
              have hm_lt : m < n := Nat.lt_of_succ_le hm
              have hExt : wExt ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ = w ⟨m, hm_lt⟩ := by
                simp [wExt, hm_lt]
              rw [hExt]; ring
        have hfin := hstep n le_rfl
        simp only [hn, ↓reduceIte] at hfin
        have hlast : wExt ⟨n, Nat.lt_succ_self n⟩ = 0 := by simp [wExt]
        rw [hlast, sub_zero] at hfin
        rw [← hfin]
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [c, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel]
        congr 2
      rw [Fin.sum_univ_succ, htel]
      simp only [c, Fin.val_zero, ↓reduceDIte]
      ring
    have hpC : ∀ j : Fin (n + 1), p j ∈ C := fun j ↦
      altSum_mem_of_Icc h0
        (fun a b hab ↦ hanti (Fin.le_def.mpr hab))
        (fun k ↦ hnn _)
        (fun k ↦ hIcc _)
    have hjensen := convexOn_finset_sum_le hconv (fun j _ ↦ hc_nn j) hc_sum (fun j _ ↦ hpC j)
    have hsum_p : ∑ j : Fin (n + 1), c j • p j =
        ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ) * w k) • x k := by
      have h1 := olkin_abel_sum hn w (fun k : Fin n ↦ ((-1 : ℝ) ^ (k : ℕ)) • x k)
      refine h1.trans (sum_congr rfl fun k _ ↦ ?_)
      rw [← mul_smul, mul_comm]
    have hsb_j : ∀ j : Fin (n + 1),
        Φ (p j) ≤ (1 - ∑ k : Fin j.val, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
          ∑ k : Fin j.val, ((-1 : ℝ) ^ (k : ℕ)) •
            Φ (x ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩) :=
      fun j ↦ szego_bellman_le hconv.1 h0 hdiff hiso
        (fun a b hab ↦ hanti (Fin.le_def.mpr hab))
        (fun k ↦ hnn _)
        (fun k ↦ hIcc _)
    have hsum_bound : ∑ j : Fin (n + 1), c j • Φ (p j) ≤
        ∑ j : Fin (n + 1), c j •
          ((1 - ∑ k : Fin j.val, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
            ∑ k : Fin j.val, ((-1 : ℝ) ^ (k : ℕ)) •
              Φ (x ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩)) :=
      sum_le_sum fun j _ ↦ smul_le_smul_of_nonneg_left (hsb_j j) (hc_nn j)
    have hrhs_eq : ∑ j : Fin (n + 1), c j •
          ((1 - ∑ k : Fin j.val, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
            ∑ k : Fin j.val, ((-1 : ℝ) ^ (k : ℕ)) •
              Φ (x ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ j.isLt)⟩)) =
        (1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) * w k) • Φ 0 +
          ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ) * w k) • Φ (x k) := by
      simp_rw [smul_add, sum_add_distrib]
      congr 1
      · simp_rw [← mul_smul, ← sum_smul]
        congr 1
        have hsign_abel := olkin_abel_sum hn w (fun k : Fin n ↦ (-1 : ℝ) ^ (k : ℕ))
        simp_rw [smul_eq_mul] at hsign_abel
        have hsub : ∑ j : Fin (n + 1), c j * (1 - ∑ k : Fin j.val, (-1 : ℝ) ^ (k : ℕ)) =
            ∑ j : Fin (n + 1), c j -
              ∑ j : Fin (n + 1), c j * ∑ k : Fin j.val, (-1 : ℝ) ^ (k : ℕ) := by
          rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ ↦ by ring
        rw [hsub, hc_sum, hsign_abel]
        congr 1
        refine sum_congr rfl fun k _ ↦ mul_comm _ _
      · have hΦ_abel := olkin_abel_sum hn w (fun k : Fin n ↦ ((-1 : ℝ) ^ (k : ℕ)) • Φ (x k))
        refine hΦ_abel.trans (sum_congr rfl fun k _ ↦ ?_)
        rw [← mul_smul, mul_comm]
    rw [← hsum_p]
    exact hjensen.2.trans (hsum_bound.trans_eq hrhs_eq)

omit [IsOrderedModule ℝ E] in
/-- **Order-connected domain form of Olkin's weighted Szegő–Bellman inequality**: when
`C ⊆ E` is order-connected (`C.OrdConnected`, e.g., an open box or order interval) with
`0 ∈ C` and `∀ k, x k ∈ C`, the order-interval hypotheses `Set.Icc 0 (x k) ⊆ C` hold
automatically. -/
theorem olkin_weighted_szego_bellman_ordConnected_le {C : Set E} (h0 : (0 : E) ∈ C)
    (hord : C.OrdConnected) {Φ : E → F} (hconv : ConvexOn ℝ C Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C)
    {n : ℕ} {x : Fin n → E} (hanti : Antitone x) (hnn : ∀ k, 0 ≤ x k) (hxC : ∀ k, x k ∈ C)
    {w : Fin n → ℝ} (hw_anti : Antitone w) (hw_nn : ∀ k, 0 ≤ w k) (hw_le : ∀ k, w k ≤ 1) :
    Φ (∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ) * w k) • x k) ≤
      (1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) * w k) • Φ 0 +
        ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ) * w k) • Φ (x k) :=
  olkin_weighted_szego_bellman_le h0 hconv hdiff hiso hanti hnn
    (fun k ↦ hord.out h0 (hxC k)) hw_anti hw_nn hw_le

/-- **Joint non-vacuity witness on a proper order-connected box in `EuclideanSpace ℝ (Fin 2)`**:
simultaneously instantiates all hypotheses of `szego_bellman_ordConnected_le` and
`olkin_weighted_szego_bellman_ordConnected_le` on `C = (-1, 3) × (-1, 3)` (`C ≠ Set.univ`),
`Φ(z) = (1 / 2) * ‖z‖ ^ 2`, `x = ![(2, 1), (1, 0)]`, and `w = ![1, 1 / 2]`, with strict
inequality in both bounds (`1 < 2` and `13 / 8 < 9 / 4`). -/
theorem szego_bellman_olkin_ordConnected_euclidean2_joint_nonvacuous :
    let C : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | -1 < z 0 ∧ z 0 < 3 ∧ -1 < z 1 ∧ z 1 < 3}
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 0]]
    let w : Fin 2 → ℝ := ![1, 1 / 2]
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ C ∧ C ≠ Set.univ ∧ IsOpen C ∧ Convex ℝ C ∧
      C.OrdConnected ∧ ConvexOn ℝ C Φ ∧ GateauxDifferentiableOn Φ C ∧
      IsIsotoneDerivOn Φ C ∧ Antitone x ∧ (∀ k, 0 ≤ x k) ∧ (∀ k, x k ∈ C) ∧
      Antitone w ∧ (∀ k, 0 ≤ w k) ∧ (∀ k, w k ≤ 1) ∧
      Φ (∑ k : Fin 2, ((-1 : ℝ) ^ (k : ℕ)) • x k) <
        (1 - ∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
          ∑ k : Fin 2, ((-1 : ℝ) ^ (k : ℕ)) • Φ (x k) ∧
      Φ (∑ k : Fin 2, ((-1 : ℝ) ^ (k : ℕ) * w k) • x k) <
        (1 - ∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) * w k) • Φ 0 +
          ∑ k : Fin 2, ((-1 : ℝ) ^ (k : ℕ) * w k) • Φ (x k) := by
  intro C Φ x w
  have h0C : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C := by
    change -1 < (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 < 3 ∧
      -1 < (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 ∧
      (0 : EuclideanSpace ℝ (Fin 2)).ofLp 1 < 3
    simp only [PiLp.zero_apply]; norm_num
  have hC_ne : C ≠ Set.univ := fun hEq ↦
    lt_irrefl 3 ((hEq ▸ Set.mem_univ (WithLp.toLp 2 ![3, 0])).2.1)
  have hC_open : IsOpen C := by
    have hp := fun i : Fin 2 ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (isOpen_lt continuous_const (hp 0)).inter ((isOpen_lt (hp 0) continuous_const).inter
      ((isOpen_lt continuous_const (hp 1)).inter (isOpen_lt (hp 1) continuous_const)))
  have hC_conv : Convex ℝ C := fun u hu v hv a b ha hb hab ↦ by
    have hlt : ∀ x₁ x₂ t : ℝ, x₁ < t → x₂ < t → a * x₁ + b * x₂ < t := fun x₁ x₂ t h₁ h₂ ↦ by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · obtain rfl : b = 1 := by linarith
        linarith
      · linarith [mul_lt_mul_of_pos_left h₁ ha', mul_le_mul_of_nonneg_left h₂.le hb,
          show a * t + b * t = t by rw [← add_mul, hab, one_mul]]
    change -1 < (a • u + b • v).ofLp 0 ∧ (a • u + b • v).ofLp 0 < 3 ∧
      -1 < (a • u + b • v).ofLp 1 ∧ (a • u + b • v).ofLp 1 < 3
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by linarith [hlt (-u.ofLp 0) (-v.ofLp 0) 1 (by linarith [hu.1]) (by linarith [hv.1])],
      hlt (u.ofLp 0) (v.ofLp 0) 3 hu.2.1 hv.2.1,
      by linarith [hlt (-u.ofLp 1) (-v.ofLp 1) 1 (by linarith [hu.2.2.1]) (by linarith [hv.2.2.1])],
      hlt (u.ofLp 1) (v.ofLp 1) 3 hu.2.2.2 hv.2.2.2⟩
  have hC_ord : C.OrdConnected := ⟨fun u hu v hv z hz ↦
    ⟨lt_of_lt_of_le hu.1 (hz.1 0), lt_of_le_of_lt (hz.2 0) hv.2.1,
     lt_of_lt_of_le hu.2.2.1 (hz.1 1), lt_of_le_of_lt (hz.2 1) hv.2.2.2⟩⟩
  obtain ⟨hunif, hdiff_univ, hiso_univ, -⟩ := szego_bellman_zero_gap_euclidean2
  have hconv : ConvexOn ℝ C Φ := omegaConvexOn_zero_iff_convexOn.mp
    ((hunif.omegaConvexOn.subset (Set.subset_univ C) hC_conv).of_zero_of_nonneg
      fun r _ ↦ by positivity)
  have hdiff : GateauxDifferentiableOn Φ C := hdiff_univ.mono (Set.subset_univ C)
  have hiso : IsIsotoneDerivOn Φ C := hiso_univ.mono (Set.subset_univ C)
  have hanti : Antitone x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · intro r; fin_cases r <;> norm_num [x]
    · exact absurd hij (by decide)
    · exact le_rfl
  have hnn : ∀ k, 0 ≤ x k := fun k r ↦ by fin_cases k <;> fin_cases r <;> norm_num [x]
  have hxC : ∀ k, x k ∈ C := fun k ↦ by
    fin_cases k
    · change -1 < (x 0).ofLp 0 ∧ (x 0).ofLp 0 < 3 ∧ -1 < (x 0).ofLp 1 ∧ (x 0).ofLp 1 < 3
      norm_num [x]
    · change -1 < (x 1).ofLp 0 ∧ (x 1).ofLp 0 < 3 ∧ -1 < (x 1).ofLp 1 ∧ (x 1).ofLp 1 < 3
      norm_num [x]
  have hw_anti : Antitone w := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact absurd hij (by decide) | norm_num [w]
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by fin_cases k <;> norm_num [w]
  have hw_le : ∀ k, w k ≤ 1 := fun k ↦ by fin_cases k <;> norm_num [w]
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦ_x0 : Φ (x 0) = 5 / 2 := by
    dsimp only [Φ]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x]
  have hΦ_x1 : Φ (x 1) = 1 / 2 := by
    dsimp only [Φ]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [x]
  have hsb_lt : Φ (∑ k : Fin 2, ((-1 : ℝ) ^ (k : ℕ)) • x k) <
      (1 - ∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
        ∑ k : Fin 2, ((-1 : ℝ) ^ (k : ℕ)) • Φ (x k) := by
    have hsum : ∑ k : Fin 2, ((-1 : ℝ) ^ (k : ℕ)) • x k = WithLp.toLp 2 ![1, 1] := by
      ext r; rw [Fin.sum_univ_two]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases r <;> norm_num [x]
    have hΦ_sum : Φ (WithLp.toLp 2 ![1, 1]) = 1 := by
      dsimp only [Φ]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hsum, hΦ_sum, Fin.sum_univ_two, Fin.sum_univ_two, hΦ0, hΦ_x0, hΦ_x1]
    norm_num
  have holkin_lt : Φ (∑ k : Fin 2, ((-1 : ℝ) ^ (k : ℕ) * w k) • x k) <
      (1 - ∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) * w k) • Φ 0 +
        ∑ k : Fin 2, ((-1 : ℝ) ^ (k : ℕ) * w k) • Φ (x k) := by
    have hsum : ∑ k : Fin 2, ((-1 : ℝ) ^ (k : ℕ) * w k) • x k = WithLp.toLp 2 ![3 / 2, 1] := by
      ext r; rw [Fin.sum_univ_two]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases r <;> norm_num [x, w]
    have hΦ_sum : Φ (WithLp.toLp 2 ![3 / 2, 1]) = 13 / 8 := by
      dsimp only [Φ]; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hsum, hΦ_sum, Fin.sum_univ_two, Fin.sum_univ_two, hΦ0, hΦ_x0, hΦ_x1]
    norm_num [w]
  exact ⟨h0C, hC_ne, hC_open, hC_conv, hC_ord, hconv, hdiff, hiso, hanti, hnn, hxC,
    hw_anti, hw_nn, hw_le, hsb_lt, holkin_lt⟩

end SzegoBellmanAndOlkin

section ScalarOmegaSzegoBellman

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]

/-- **1D `ω`-convex four-point increment inequality**: for `Φ : ℝ → F` that is `ω`-convex and
Gâteaux differentiable on a convex interval `C ⊆ ℝ` with isotone differential, and `a ∈ C` with
`0 ≤ h`, `0 ≤ k` and `a + h, a + k, a + h + k ∈ C`, the 2-point `L↓`-majorization
`![a + max h k, a + min h k] ≺_{L↓} ![a + h + k, a]` yields
`Φ (a + h) + Φ (a + k) + (2 : ℝ) • ω (min h k) ≤ Φ (a + h + k) + Φ a`. -/
theorem four_point_increment_real_omegaConvexOn_le {C : Set ℝ} {ω : ℝ → F} {Φ : ℝ → F}
    (hconv : OmegaConvexOn C ω Φ) (hdiff : GateauxDifferentiableOn Φ C)
    (hiso : IsIsotoneDerivOn Φ C) {a h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (ha : a ∈ C) (hah : a + h ∈ C) (hak : a + k ∈ C) (hahk : a + h + k ∈ C) :
    Φ (a + h) + Φ (a + k) + (2 : ℝ) • ω (min h k) ≤ Φ (a + h + k) + Φ a := by
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let u : Fin 2 → ℝ := ![a + max h k, a + min h k]
  let v : Fin 2 → ℝ := ![a + h + k, a]
  have hw : IsProbWeight w :=
    isProbWeight_def w |>.mpr ⟨fun _ ↦ by norm_num [w], by rw [Fin.sum_univ_two]; norm_num [w]⟩
  have hsum_max_min : max h k + min h k = h + k := max_add_min h k
  have hmin_nn : 0 ≤ min h k := le_min hh hk
  have hmaj : LDownMajorized w u v := ldownMajorized_def w u v |>.mpr
    ⟨weakLDownMajorized_def w u v |>.mpr
      ⟨hw, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          simp only [u, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact le_rfl
        · linarith [min_le_max (a := h) (b := k)]
        · exact absurd hij (by decide)
        · exact le_rfl,
       fun n ↦ by
        fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one]
        · rw [show Iic (0 : Fin 2) = {0} by decide, sum_singleton, sum_singleton]
          simp only [w, u, v, Matrix.cons_val_zero, smul_eq_mul]
          linarith [hmin_nn, hsum_max_min]
        · rw [show Iic (1 : Fin 2) = univ by decide, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [w, u, v, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
          linarith⟩,
     by
       rw [Fin.sum_univ_two, Fin.sum_univ_two]
       simp only [w, u, v, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
       linarith⟩
  have huC : ∀ r : Fin 2, u r ∈ C := fun r ↦ by
    fin_cases r <;> dsimp only [u]
    · rcases max_choice h k with hmax | hmax <;> rw [hmax] <;> [exact hah; exact hak]
    · rcases min_choice h k with hmin | hmin <;> rw [hmin] <;> [exact hah; exact hak]
  have hvC : ∀ r : Fin 2, v r ∈ C := fun r ↦ by fin_cases r <;> [exact hahk; exact ha]
  have hle := hmaj.omegaConvexOn_le huC hvC hconv hdiff hiso
  have htwo := smul_le_smul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at htwo
  simp only [w, u, v, Matrix.cons_val_zero, Matrix.cons_val_one] at htwo
  have hΦ_swap : Φ (a + max h k) + Φ (a + min h k) = Φ (a + h) + Φ (a + k) := by
    rcases le_total h k with hle_hk | hle_kh
    · rw [max_eq_right hle_hk, min_eq_left hle_hk, add_comm]
    · rw [max_eq_left hle_kh, min_eq_right hle_kh]
  have hnorm0 : ‖(a + max h k) - (a + h + k)‖ = min h k := by
    rw [Real.norm_eq_abs, show (a + max h k) - (a + h + k) = -min h k by linarith, abs_neg,
      abs_of_nonneg hmin_nn]
  have hnorm1 : ‖(a + min h k) - a‖ = min h k := by
    rw [Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hmin_nn]
  rw [hnorm0, hnorm1] at htwo
  have hlhs_eq :
      (2 : ℝ) • (((1 / 2 : ℝ) • Φ (a + max h k) + (1 / 2 : ℝ) • Φ (a + min h k)) +
        ((1 / 2 : ℝ) • ω (min h k) + (1 / 2 : ℝ) • ω (min h k))) =
      Φ (a + h) + Φ (a + k) + (2 : ℝ) • ω (min h k) := by
    calc (2 : ℝ) • (((1 / 2 : ℝ) • Φ (a + max h k) + (1 / 2 : ℝ) • Φ (a + min h k)) +
            ((1 / 2 : ℝ) • ω (min h k) + (1 / 2 : ℝ) • ω (min h k)))
        = (Φ (a + max h k) + Φ (a + min h k)) + (2 : ℝ) • ω (min h k) := by module
      _ = Φ (a + h) + Φ (a + k) + (2 : ℝ) • ω (min h k) := by rw [hΦ_swap]
  have hrhs_eq : (2 : ℝ) • ((1 / 2 : ℝ) • Φ (a + h + k) + (1 / 2 : ℝ) • Φ a) =
      Φ (a + h + k) + Φ a := by module
  rwa [hlhs_eq, hrhs_eq] at htwo

/-- Two-term `E = ℝ` `ω`-convex Szegő–Bellman inequality: for `x₀ ≥ x₁ ≥ 0` in `C ⊆ ℝ`,
`Φ (x₀ - x₁) + (2 : ℝ) • ω (min (x₀ - x₁) x₁) ≤ Φ 0 + Φ x₀ - Φ x₁`. -/
theorem szego_bellman_two_real_omegaConvexOn_le {C : Set ℝ} {ω : ℝ → F} {Φ : ℝ → F}
    (hconv : OmegaConvexOn C ω Φ) (hdiff : GateauxDifferentiableOn Φ C)
    (hiso : IsIsotoneDerivOn Φ C) {x₀ x₁ : ℝ}
    (h0 : (0 : ℝ) ∈ C) (hx₀ : x₀ ∈ C) (hx₁ : x₁ ∈ C) (hdiff_mem : x₀ - x₁ ∈ C)
    (hx₁_nn : 0 ≤ x₁) (hx₁₀ : x₁ ≤ x₀) :
    Φ (x₀ - x₁) + (2 : ℝ) • ω (min (x₀ - x₁) x₁) ≤ Φ 0 + Φ x₀ - Φ x₁ := by
  have h4 := four_point_increment_real_omegaConvexOn_le hconv hdiff hiso
    (sub_nonneg.mpr hx₁₀) hx₁_nn h0
    (by simpa using hdiff_mem) (by simpa using hx₁) (by simpa using hx₀)
  simp only [zero_add, sub_add_cancel] at h4
  calc Φ (x₀ - x₁) + (2 : ℝ) • ω (min (x₀ - x₁) x₁)
      = (Φ (x₀ - x₁) + Φ x₁ + (2 : ℝ) • ω (min (x₀ - x₁) x₁)) - Φ x₁ := by abel
    _ ≤ (Φ x₀ + Φ 0) - Φ x₁ := sub_le_sub_right h4 _
    _ = Φ 0 + Φ x₀ - Φ x₁ := by abel

/-- Recursive exact `ω`-modulus remainder for the scalar (`E = ℝ`) Szegő–Bellman inequality on
antitone nonnegative tuples `x : Fin n → ℝ`. -/
def szegoBellmanModulusSum (ω : ℝ → F) : ∀ {n : ℕ}, (Fin n → ℝ) → F
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, x =>
    let tail : Fin n → ℝ := fun k ↦ x k.succ.succ
    let s : ℝ := ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) * tail k
    (2 : ℝ) • ω (min (x 0 - x 1) (x 1 - s)) + szegoBellmanModulusSum ω tail

omit [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F] in
@[simp]
theorem szegoBellmanModulusSum_zero (ω : ℝ → F) (x : Fin 0 → ℝ) :
    szegoBellmanModulusSum ω x = 0 := by rw [szegoBellmanModulusSum]

omit [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F] in
@[simp]
theorem szegoBellmanModulusSum_one (ω : ℝ → F) (x : Fin 1 → ℝ) :
    szegoBellmanModulusSum ω x = 0 := by rw [szegoBellmanModulusSum]

omit [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F] in
theorem szegoBellmanModulusSum_add_two (ω : ℝ → F) {n : ℕ} (x : Fin (n + 2) → ℝ) :
    szegoBellmanModulusSum ω x =
      (2 : ℝ) • ω (min (x 0 - x 1) (x 1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) * x k.succ.succ)) +
        szegoBellmanModulusSum ω (fun k : Fin n ↦ x k.succ.succ) := by
  rw [szegoBellmanModulusSum]

/-- **Exact `E = ℝ` `ω`-convex Szegő–Bellman inequality**: for any `ω`-convex Gâteaux
differentiable map `Φ : ℝ → F` with isotone differential on a convex interval `C ⊆ ℝ` containing
`0` and an antitone nonnegative tuple `x : Fin n → ℝ`, one has
`Φ (∑ k, (-1)^k * x k) + szegoBellmanModulusSum ω x ≤
  (1 - ∑ k, (-1)^k) • Φ 0 + ∑ k, (-1)^k • Φ (x k)`. -/
theorem szego_bellman_real_omegaConvexOn_le {C : Set ℝ} (h0 : (0 : ℝ) ∈ C)
    {ω : ℝ → F} {Φ : ℝ → F} (hconv : OmegaConvexOn C ω Φ)
    (hdiff : GateauxDifferentiableOn Φ C) (hiso : IsIsotoneDerivOn Φ C) :
    ∀ {n : ℕ} {x : Fin n → ℝ}, Antitone x → (∀ k, 0 ≤ x k) → (∀ k, x k ∈ C) →
      Φ (∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) * x k) + szegoBellmanModulusSum ω x ≤
        (1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
          ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • Φ (x k)
  | 0, _, _, _, _ => by simp
  | 1, _, _, _, _ => by simp
  | n + 2, x, hanti, hnn, hxC => by
    let tail : Fin n → ℝ := fun k ↦ x k.succ.succ
    have htail_anti : Antitone tail := fun i j hij ↦
      hanti (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr hij))
    have htail_nn : ∀ k, 0 ≤ tail k := fun k ↦ hnn k.succ.succ
    have htailC : ∀ k, tail k ∈ C := fun k ↦ hxC k.succ.succ
    have ih := szego_bellman_real_omegaConvexOn_le h0 hconv hdiff hiso htail_anti htail_nn htailC
    set s : ℝ := ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) * tail k
    obtain ⟨hs_nn, hs_le⟩ := altSum_bounds tail htail_anti htail_nn
    simp only [smul_eq_mul] at hs_nn hs_le
    have hs_le_x1 : s ≤ x 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa [s] using hnn 1
      · exact (hs_le hn).trans (hanti (by simp [Fin.le_def]))
    have hs_le_x0 : s ≤ x 0 := hs_le_x1.trans (hanti (Fin.zero_le 1))
    have hIcc0 : Set.Icc (0 : ℝ) (x 0) ⊆ C := hconv.convex.ordConnected.out h0 (hxC 0)
    have hsum_eq : ∑ k : Fin (n + 2), (-1 : ℝ) ^ (k : ℕ) * x k = x 0 - x 1 + s := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succ_zero_eq_one, Fin.val_one,
        Fin.val_succ, pow_succ, mul_neg, mul_one, neg_neg, neg_mul, tail, s]
      ring
    have hsign_eq : ∑ k : Fin (n + 2), (-1 : ℝ) ^ (k : ℕ) =
        ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Fin.succ_zero_eq_one, Fin.val_one,
        Fin.val_succ, pow_succ, mul_neg, mul_one, neg_neg]
      ring
    have hΦ_eq : ∑ k : Fin (n + 2), ((-1 : ℝ) ^ (k : ℕ)) • Φ (x k) =
        Φ (x 0) - Φ (x 1) + ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • Φ (tail k) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.succ_zero_eq_one, Fin.val_one,
        Fin.val_succ, pow_succ, mul_neg, mul_one, neg_neg, neg_smul, tail]
      abel
    have hsC : s ∈ C := hIcc0 ⟨hs_nn, hs_le_x0⟩
    have hh_nn : 0 ≤ x 0 - x 1 := sub_nonneg.mpr (hanti (Fin.zero_le 1))
    have hk_nn : 0 ≤ x 1 - s := sub_nonneg.mpr hs_le_x1
    have hs_hC : s + (x 0 - x 1) ∈ C :=
      hIcc0 ⟨by linarith, by linarith⟩
    have h4 := four_point_increment_real_omegaConvexOn_le hconv hdiff hiso hh_nn hk_nn hsC hs_hC
      (by simpa using hxC 1) (by convert hxC 0 using 1; ring)
    have h4' : Φ (x 0 - x 1 + s) + (2 : ℝ) • ω (min (x 0 - x 1) (x 1 - s)) ≤
        Φ (x 0) - Φ (x 1) + Φ s := by
      have h1 : s + (x 0 - x 1) = x 0 - x 1 + s := by ring
      have h2 : s + (x 1 - s) = x 1 := by ring
      have h3 : s + (x 0 - x 1) + (x 1 - s) = x 0 := by ring
      rw [h3, h1, h2] at h4
      calc Φ (x 0 - x 1 + s) + (2 : ℝ) • ω (min (x 0 - x 1) (x 1 - s))
          = (Φ (x 0 - x 1 + s) + Φ (x 1) + (2 : ℝ) • ω (min (x 0 - x 1) (x 1 - s))) - Φ (x 1) :=
            by abel
        _ ≤ (Φ (x 0) + Φ s) - Φ (x 1) := sub_le_sub_right h4 _
        _ = Φ (x 0) - Φ (x 1) + Φ s := by abel
    rw [hsum_eq, hsign_eq, hΦ_eq, szegoBellmanModulusSum_add_two]
    calc Φ (x 0 - x 1 + s) +
          ((2 : ℝ) • ω (min (x 0 - x 1) (x 1 - s)) + szegoBellmanModulusSum ω tail)
        = (Φ (x 0 - x 1 + s) + (2 : ℝ) • ω (min (x 0 - x 1) (x 1 - s))) +
            szegoBellmanModulusSum ω tail := by abel
      _ ≤ (Φ (x 0) - Φ (x 1) + Φ s) + szegoBellmanModulusSum ω tail := add_le_add_left h4' _
      _ = Φ (x 0) - Φ (x 1) + (Φ s + szegoBellmanModulusSum ω tail) := by abel
      _ ≤ Φ (x 0) - Φ (x 1) +
            ((1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
              ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • Φ (tail k)) := add_le_add_right ih _
      _ = (1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
            (Φ (x 0) - Φ (x 1) + ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • Φ (tail k)) := by abel

/-- **Automatic-isotonicity scalar (`E = ℝ`) `ω`-convex Szegő–Bellman inequality**: when `ω ≥ 0`
on `[0, ∞)`, `IsIsotoneDerivOn Φ C` follows automatically from `OmegaConvexOn C ω Φ` and
`GateauxDifferentiableOn Φ C`. -/
theorem szego_bellman_real_omegaConvexOn_of_nonneg_le {C : Set ℝ} (h0 : (0 : ℝ) ∈ C)
    {ω : ℝ → F} (hω : ∀ r : ℝ, 0 ≤ r → 0 ≤ ω r) {Φ : ℝ → F}
    (hconv : OmegaConvexOn C ω Φ) (hdiff : GateauxDifferentiableOn Φ C)
    {n : ℕ} {x : Fin n → ℝ} (hanti : Antitone x) (hnn : ∀ k, 0 ≤ x k) (hxC : ∀ k, x k ∈ C) :
    Φ (∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ) * x k) + szegoBellmanModulusSum ω x ≤
      (1 - ∑ k : Fin n, (-1 : ℝ) ^ (k : ℕ)) • Φ 0 +
        ∑ k : Fin n, ((-1 : ℝ) ^ (k : ℕ)) • Φ (x k) :=
  szego_bellman_real_omegaConvexOn_le h0 hconv hdiff
    (isIsotoneDerivOn_of_convexOn_real
      (omegaConvexOn_zero_iff_convexOn.mp (hconv.of_zero_of_nonneg hω)) hdiff)
    hanti hnn hxC

end ScalarOmegaSzegoBellman

end Papers.arxiv_2104_11605

end
