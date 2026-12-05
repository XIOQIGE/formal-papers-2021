module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Zhu, "On the Polyhedrality of the
   Chvatal-Gomory Closure", arXiv:2106.00295v1, https://arxiv.org/abs/2106.00295. Original paper
   copyright (c) 2021 Haoran Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2106_00295.Prelim

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Module
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Recession.Basic

/-!
# Cutting-Plane Closure Duality, Lineality Direct Sums, and Extreme Ray Characterizations

Closed conical hulls, the extended Farkas lemma, valid inequality and finite-generation
characterizations for general cutting-plane closures, orthogonal lineality decompositions, strict
supporting hyperplanes for pointed cones, Klee's extreme point theorem for closed convex hulls,
extreme-ray dichotomy via positive rays and conical convergence, and Krein–Milman generation of
closed pointed cones in Lean with standard axioms for `arXiv:2106.00295v1`.

## Main declarations

- `closedConeHull`: topological closure of the pointed cone hull
  $\mathrm{cl}\,\mathrm{cone}(\Omega)$ as a `PointedCone`.
- `extended_farkas`: extended Farkas characterization of linear inequality consequences of a
  consistent arbitrary linear inequality system.
- `isValidInequality_cutClosure_iff`, `isCutFinitelyGenerated_of_finset_hull_eq`,
  `isCutFinitelyGenerated_iff_exists_finset_hull_eq`: valid inequalities and finite generation of
  $\mathscr{I}(\Omega)$ via $\mathrm{cl}\,\mathrm{cone}(\Omega)$.
- `cone_direct_sum_lineality`, `closedConeHull_image_starProjection_orthogonal`,
  `closedConeHull_eq_proj_perp_direct_sum`: orthogonal lineality direct-sum decomposition of cones
  and closed conical hulls.
- `exists_strict_supporting_hyperplane_of_isPointedCone`,
  `extremePoints_closure_convexHull_subset`,
  `isExtremeRay_closedConeHull_or_conicallyConverges`,
  `closedConeHull_le_of_extremeRays_subset`: strict supporting hyperplanes, Klee's extreme-point
  theorem, extreme-ray characterization for $\mathrm{cl}\,\mathrm{cone}(\Omega)$, and Krein–Milman
  generation of closed pointed cones by their extreme rays.

## Source correspondence

Corresponds to `CGclosure_arxiv.tex` (`arXiv:2106.00295v1`),
Section 2 (Proposition 1, Corollary 2, Lemmas 3–5), Appendix A (Lemma 15 and proofs of
Proposition 1 and Corollary 2), and Appendix B (Lemmas 16–17 and proof of Lemma 5).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2106_00295

/-! ### 1. Closed conical hull -/

/-- The closed conical hull $\mathrm{cl}\,\mathrm{cone}(\Omega)$ of `Ω ⊆ EuclideanSpace ℝ (Fin m)`
as a `PointedCone`. -/
def closedConeHull {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    PointedCone ℝ (EuclideanSpace ℝ (Fin m)) where
  carrier := closure (PointedCone.hull ℝ Ω : Set (EuclideanSpace ℝ (Fin m)))
  zero_mem' := by exact subset_closure (PointedCone.hull ℝ Ω).zero_mem
  add_mem' {x y} hx hy := by
    exact map_mem_closure₂ continuous_add hx hy fun _ ha _ hb ↦
      (PointedCone.hull ℝ Ω).add_mem ha hb
  smul_mem' c {x} hx := by
    refine map_mem_closure (continuous_const_smul c.1) hx fun a ha ↦ ?_
    exact PointedCone.smul_mem (PointedCone.hull ℝ Ω) c.2 ha

/-- Definitional carrier characterization of `closedConeHull`. -/
lemma closedConeHull_def {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    (closedConeHull Ω : Set (EuclideanSpace ℝ (Fin m))) =
      closure (PointedCone.hull ℝ Ω : Set (EuclideanSpace ℝ (Fin m))) := rfl

/-- The carrier of `closedConeHull Ω` is `closure (PointedCone.hull ℝ Ω)`. -/
@[simp] lemma coe_closedConeHull {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    (closedConeHull Ω : Set (EuclideanSpace ℝ (Fin m))) =
      closure (PointedCone.hull ℝ Ω : Set (EuclideanSpace ℝ (Fin m))) := rfl

/-- Membership characterization for `closedConeHull`. -/
@[simp, grind =] lemma mem_closedConeHull_iff {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ closedConeHull Ω ↔
      x ∈ closure (PointedCone.hull ℝ Ω : Set (EuclideanSpace ℝ (Fin m))) := Iff.rfl

/-- `closedConeHull Ω` is topologically closed. -/
theorem isClosed_closedConeHull {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    IsClosed (closedConeHull Ω : Set (EuclideanSpace ℝ (Fin m))) :=
  isClosed_closure

/-- `PointedCone.hull ℝ Ω` is contained in `closedConeHull Ω`. -/
lemma hull_le_closedConeHull {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    PointedCone.hull ℝ Ω ≤ closedConeHull Ω :=
  subset_closure

/-- Every generator in `Ω` belongs to `closedConeHull Ω`. -/
lemma subset_closedConeHull {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    Ω ⊆ (closedConeHull Ω : Set (EuclideanSpace ℝ (Fin m))) :=
  fun _ hw ↦ hull_le_closedConeHull Ω (PointedCone.subset_hull hw)

/-- `closedConeHull` is monotone with respect to set inclusion. -/
lemma closedConeHull_mono {m : ℕ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin m))} (h : Ω₁ ⊆ Ω₂) :
    closedConeHull Ω₁ ≤ closedConeHull Ω₂ :=
  closure_mono (Submodule.span_mono h)

/-- A closed pointed cone `C` contains `closedConeHull Ω` iff it contains `Ω`. -/
lemma closedConeHull_le_iff {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin m))}
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin m))}
    (hC : IsClosed (C : Set (EuclideanSpace ℝ (Fin m)))) :
    closedConeHull Ω ≤ C ↔ Ω ⊆ (C : Set (EuclideanSpace ℝ (Fin m))) := by
  refine ⟨fun h _ hw ↦ h (subset_closedConeHull Ω hw), fun h ↦ ?_⟩
  exact closure_minimal (Submodule.span_le.mpr h) hC

/-- Removing `0` from `Ω` leaves `closedConeHull Ω` unchanged. -/
@[simp] lemma closedConeHull_sdiff_zero {m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    closedConeHull (Ω \ {0}) = closedConeHull Ω := by
  ext x; simp [mem_closedConeHull_iff]

/-- The closed conical hull of the empty set is `⊥`. -/
@[simp] lemma closedConeHull_empty {m : ℕ} :
    closedConeHull (∅ : Set (EuclideanSpace ℝ (Fin m))) = ⊥ := by
  ext x; simp [mem_closedConeHull_iff]

/-! ### 2. Extended Farkas lemma and cutting-plane closure duality -/

private lemma dual_eq_inner_right {m : ℕ} (f : StrongDual ℝ (EuclideanSpace ℝ (Fin m))) :
    ∃ z : EuclideanSpace ℝ (Fin m), ∀ x : EuclideanSpace ℝ (Fin m), f x = ⟪x, z⟫_ℝ := by
  let z : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun j : Fin m ↦ f (WithLp.toLp 2 (Pi.single j 1))
  refine ⟨z, fun x ↦ ?_⟩
  have hx : x = ∑ j : Fin m, x.ofLp j • WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]; simp [z, mul_comm]

/-- **Extended Farkas' lemma**: for a consistent linear inequality system
`{b_sys t ≤ ⟪a_sys t, x⟫_ℝ | t : T}`, an inequality `b ≤ ⟪a, x⟫_ℝ` holds for every feasible `x`
if and only if `liftCut a b` belongs to the closure of the conical hull generated by
`{liftCut (a_sys t) (b_sys t) | t : T} ∪ {liftCut 0 (-1)}`. -/
theorem extended_farkas {n : ℕ} {T : Type*}
    (a_sys : T → EuclideanSpace ℝ (Fin n)) (b_sys : T → ℝ)
    (hcons : ∃ x : EuclideanSpace ℝ (Fin n), ∀ t, b_sys t ≤ ⟪a_sys t, x⟫_ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    (∀ x : EuclideanSpace ℝ (Fin n), (∀ t, b_sys t ≤ ⟪a_sys t, x⟫_ℝ) → b ≤ ⟪a, x⟫_ℝ) ↔
      liftCut a b ∈ closure (PointedCone.hull ℝ
        ((Set.range fun t ↦ liftCut (a_sys t) (b_sys t)) ∪ {liftCut 0 (-1)}) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    (Set.range fun t ↦ liftCut (a_sys t) (b_sys t)) ∪ {liftCut 0 (-1)}
  let K : PointedCone ℝ (EuclideanSpace ℝ (Fin (n + 1))) := closedConeHull S
  change (∀ x : EuclideanSpace ℝ (Fin n), (∀ t, b_sys t ≤ ⟪a_sys t, x⟫_ℝ) → b ≤ ⟪a, x⟫_ℝ) ↔
    liftCut a b ∈ (K : Set (EuclideanSpace ℝ (Fin (n + 1))))
  constructor
  · intro himp
    by_contra hnot
    obtain ⟨f, u, hfK, hfab⟩ :=
      geometric_hahn_banach_closed_point K.convex (isClosed_closedConeHull S) hnot
    have hu_pos : 0 < u := by simpa using hfK 0 K.zero_mem
    have hf_nonpos : ∀ w ∈ K, f w ≤ 0 := by
      intro w hw
      by_contra hpos'
      have hpos : 0 < f w := lt_of_not_ge hpos'
      have hc_nn : 0 ≤ u / f w := div_nonneg hu_pos.le hpos.le
      have hmem : (u / f w) • w ∈ K := K.smul_mem hc_nn hw
      have hlt := hfK ((u / f w) • w) hmem
      rw [f.map_smul, smul_eq_mul, div_mul_cancel₀ u hpos.ne'] at hlt
      exact lt_irrefl u hlt
    have hfab_pos : 0 < f (liftCut a b) := hu_pos.trans hfab
    obtain ⟨z, hz⟩ := dual_eq_inner_right f
    let y : EuclideanSpace ℝ (Fin n) := cutNormal z
    let γ : ℝ := cutBound z
    have hz_eq : z = liftCut y γ := (liftCut_cutNormal_cutBound z).symm
    have heval (α : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
        f (liftCut α β) = ⟪α, y⟫_ℝ + β * γ := by
      rw [hz, hz_eq, inner_liftCut_liftCut]
    have hγ_nn : 0 ≤ γ := by
      have hm : liftCut 0 (-1) ∈ K := subset_closedConeHull S (Or.inr rfl)
      have hle := hf_nonpos _ hm
      rw [heval, inner_zero_left] at hle; linarith
    have hsys_le (t : T) : ⟪a_sys t, y⟫_ℝ + b_sys t * γ ≤ 0 := by
      have hm : liftCut (a_sys t) (b_sys t) ∈ K :=
        subset_closedConeHull S (Or.inl ⟨t, rfl⟩)
      simpa [heval] using hf_nonpos _ hm
    rw [heval] at hfab_pos
    rcases eq_or_lt_of_le hγ_nn with hγ0 | hγ_pos
    · have hγ_eq0 : γ = 0 := hγ0.symm
      have hay_pos : 0 < ⟪a, y⟫_ℝ := by linarith [hfab_pos, show b * γ = 0 by rw [hγ_eq0, mul_zero]]
      obtain ⟨x₀, hx₀⟩ := hcons
      let M : ℝ := max 0 ((⟪a, x₀⟫_ℝ - b + 1) / ⟪a, y⟫_ℝ)
      have hM_nn : 0 ≤ M := le_max_left _ _
      have hM_ge : (⟪a, x₀⟫_ℝ - b + 1) / ⟪a, y⟫_ℝ ≤ M := le_max_right _ _
      have hfeas : ∀ t, b_sys t ≤ ⟪a_sys t, x₀ - M • y⟫_ℝ := by
        intro t
        have ht0 : ⟪a_sys t, y⟫_ℝ ≤ 0 := by
          linarith [hsys_le t, show b_sys t * γ = 0 by rw [hγ_eq0, mul_zero]]
        rw [inner_sub_right, real_inner_smul_right]
        have hmul : M * ⟪a_sys t, y⟫_ℝ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM_nn ht0
        linarith [hx₀ t]
      have hviol : ⟪a, x₀ - M • y⟫_ℝ < b := by
        rw [inner_sub_right, real_inner_smul_right]
        have hmul : ⟪a, x₀⟫_ℝ - b + 1 ≤ M * ⟪a, y⟫_ℝ := (div_le_iff₀ hay_pos).mp hM_ge
        linarith
      exact hviol.not_ge (himp (x₀ - M • y) hfeas)
    · let x : EuclideanSpace ℝ (Fin n) := (-γ⁻¹) • y
      have hγ_inv_pos : 0 < γ⁻¹ := inv_pos.mpr hγ_pos
      have hfeas : ∀ t, b_sys t ≤ ⟪a_sys t, x⟫_ℝ := by
        intro t
        dsimp only [x]
        rw [real_inner_smul_right]
        have ht := mul_le_mul_of_nonneg_left (hsys_le t) hγ_inv_pos.le
        rw [mul_zero, mul_add, ← mul_assoc, mul_comm γ⁻¹ (b_sys t), mul_assoc,
          inv_mul_cancel₀ hγ_pos.ne', mul_one] at ht
        linarith
      have hviol : ⟪a, x⟫_ℝ < b := by
        dsimp only [x]
        rw [real_inner_smul_right]
        have ht := mul_lt_mul_of_pos_left hfab_pos hγ_inv_pos
        rw [mul_zero, mul_add, ← mul_assoc, mul_comm γ⁻¹ b, mul_assoc,
          inv_mul_cancel₀ hγ_pos.ne', mul_one] at ht
        linarith
      exact hviol.not_ge (himp x hfeas)
  · intro hmem x hx
    let Hx : PointedCone ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
      { carrier := {w | 0 ≤ ⟪w, liftCut x (-1)⟫_ℝ}
        zero_mem' := by simp
        add_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
          change 0 ≤ ⟪w₁ + w₂, liftCut x (-1)⟫_ℝ
          rw [inner_add_left]; exact add_nonneg hw₁ hw₂
        smul_mem' := fun c {w} hw ↦ by
          change 0 ≤ ⟪c.1 • w, liftCut x (-1)⟫_ℝ
          rw [real_inner_smul_left]; exact mul_nonneg c.2 hw }
    have hHx_closed : IsClosed (Hx : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      isClosed_le continuous_const (continuous_id.inner continuous_const)
    have hK_le : K ≤ Hx := (closedConeHull_le_iff hHx_closed).mpr (by
      rintro w (⟨t, rfl⟩ | rfl)
      · change 0 ≤ ⟪liftCut (a_sys t) (b_sys t), liftCut x (-1)⟫_ℝ
        rw [inner_liftCut_liftCut]; linarith [hx t]
      · change 0 ≤ ⟪liftCut 0 (-1), liftCut x (-1)⟫_ℝ
        rw [inner_liftCut_liftCut, inner_zero_left]; norm_num)
    have hab : 0 ≤ ⟪liftCut a b, liftCut x (-1)⟫_ℝ := hK_le hmem
    rw [inner_liftCut_liftCut] at hab; linarith

private def validCutCone {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    PointedCone ℝ (EuclideanSpace ℝ (Fin (n + 1))) where
  carrier := {w | ⟪cutNormal w, x⟫_ℝ ≤ cutBound w}
  zero_mem' := by simp
  add_mem' {w₁ w₂} hw₁ hw₂ := by
    change ⟪cutNormal (w₁ + w₂), x⟫_ℝ ≤ cutBound (w₁ + w₂)
    rw [cutNormal_add, inner_add_left, cutBound_add]
    exact add_le_add hw₁ hw₂
  smul_mem' c {w} hw := by
    change ⟪cutNormal (c.1 • w), x⟫_ℝ ≤ cutBound (c.1 • w)
    rw [cutNormal_smul, real_inner_smul_left, cutBound_smul]
    exact mul_le_mul_of_nonneg_left hw c.2

private lemma isClosed_validCutCone {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (validCutCone x : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  isClosed_le ((cutNormalCLM n).continuous.inner continuous_const) (cutBoundCLM n).continuous

private def negPointedCone {m : ℕ} (C : PointedCone ℝ (EuclideanSpace ℝ (Fin m))) :
    PointedCone ℝ (EuclideanSpace ℝ (Fin m)) where
  carrier := {u | -u ∈ C}
  zero_mem' := by simp
  add_mem' {u₁ u₂} hu₁ hu₂ := by
    change -(u₁ + u₂) ∈ C
    rw [neg_add, add_comm]
    exact C.add_mem hu₂ hu₁
  smul_mem' c {u} hu := by
    change -(c.1 • u) ∈ C
    rw [← smul_neg]
    exact PointedCone.smul_mem C c.2 hu

private lemma neg_mem_closedConeHull_neg_iff {m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (w : EuclideanSpace ℝ (Fin m)) :
    -w ∈ closedConeHull (-Ω) ↔ w ∈ closedConeHull Ω := by
  constructor
  · intro hw
    have hclosed : IsClosed
        (negPointedCone (closedConeHull Ω) : Set (EuclideanSpace ℝ (Fin m))) :=
      (isClosed_closedConeHull Ω).preimage continuous_neg
    have hle : closedConeHull (-Ω) ≤ negPointedCone (closedConeHull Ω) :=
      (closedConeHull_le_iff hclosed).mpr fun u hu ↦ subset_closedConeHull Ω (Set.mem_neg.mp hu)
    simpa [negPointedCone] using hle hw
  · intro hw
    have hclosed : IsClosed
        (negPointedCone (closedConeHull (-Ω)) : Set (EuclideanSpace ℝ (Fin m))) :=
      (isClosed_closedConeHull (-Ω)).preimage continuous_neg
    have hle : closedConeHull Ω ≤ negPointedCone (closedConeHull (-Ω)) :=
      (closedConeHull_le_iff hclosed).mpr fun u hu ↦
        subset_closedConeHull (-Ω) (Set.neg_mem_neg.mpr hu)
    exact hle hw

/-- `cutClosure` is invariant under replacing `Ω` by `PointedCone.hull ℝ Ω`. -/
lemma cutClosure_hull {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    cutClosure (PointedCone.hull ℝ Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) = cutClosure Ω := by
  refine Subset.antisymm (cutClosure_anti PointedCone.subset_hull) (fun x hx ↦ ?_)
  rw [mem_cutClosure_iff] at hx ⊢
  have hle : PointedCone.hull ℝ Ω ≤ validCutCone x := Submodule.span_le.mpr hx
  exact fun w hw ↦ hle hw

/-- `cutClosure` is invariant under replacing `Ω` by `closedConeHull Ω`. -/
lemma cutClosure_closedConeHull {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    cutClosure (closedConeHull Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) = cutClosure Ω := by
  refine Subset.antisymm (cutClosure_anti (subset_closedConeHull Ω)) (fun x hx ↦ ?_)
  rw [mem_cutClosure_iff] at hx ⊢
  have hle : closedConeHull Ω ≤ validCutCone x :=
    (closedConeHull_le_iff (isClosed_validCutCone x)).mpr hx
  exact fun w hw ↦ hle hw

/-- **Valid inequalities of a cutting-plane closure**: when `trivialCut n ∈ Ω` and
`cutClosure Ω` is nonempty, `⟪α, x⟫_ℝ ≤ β` is valid for `cutClosure Ω` if and only if
`liftCut α β ∈ closedConeHull Ω`. -/
theorem isValidInequality_cutClosure_iff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (htriv : trivialCut n ∈ Ω) (hne : (cutClosure Ω).Nonempty)
    (α : EuclideanSpace ℝ (Fin n)) (β : ℝ) :
    IsValidInequality (cutClosure Ω) α β ↔ liftCut α β ∈ closedConeHull Ω := by
  let a_sys : Ω → EuclideanSpace ℝ (Fin n) := fun w ↦ -cutNormal w.1
  let b_sys : Ω → ℝ := fun w ↦ -cutBound w.1
  have hmem_iff (x : EuclideanSpace ℝ (Fin n)) :
      (∀ t : Ω, b_sys t ≤ ⟪a_sys t, x⟫_ℝ) ↔ x ∈ cutClosure Ω := by
    rw [mem_cutClosure_iff]
    refine ⟨fun h w hw ↦ ?_, fun h ⟨w, hw⟩ ↦ ?_⟩
    · have ht := h ⟨w, hw⟩; dsimp only [a_sys, b_sys] at ht
      rw [inner_neg_left] at ht; linarith
    · have ht := h w hw; dsimp only [a_sys, b_sys]
      rw [inner_neg_left]; linarith
  have hcons : ∃ x : EuclideanSpace ℝ (Fin n), ∀ t : Ω, b_sys t ≤ ⟪a_sys t, x⟫_ℝ := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨x₀, (hmem_iff x₀).mpr hx₀⟩
  have hval_iff :
      IsValidInequality (cutClosure Ω) α β ↔
        ∀ x : EuclideanSpace ℝ (Fin n), (∀ t : Ω, b_sys t ≤ ⟪a_sys t, x⟫_ℝ) → -β ≤ ⟪-α, x⟫_ℝ := by
    rw [isValidInequality_def]
    refine forall_congr' fun x ↦ ?_
    rw [hmem_iff x, inner_neg_left]
    exact imp_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hval_iff, extended_farkas a_sys b_sys hcons (-α) (-β)]
  have hS_eq : ((Set.range fun t : Ω ↦ liftCut (a_sys t) (b_sys t)) ∪ {liftCut 0 (-1)}) = -Ω := by
    ext u
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_neg, a_sys, b_sys]
    constructor
    · rintro (⟨⟨w, hw⟩, rfl⟩ | rfl)
      · rw [liftCut_neg, liftCut_cutNormal_cutBound, neg_neg]; exact hw
      · rw [show -(liftCut (0 : EuclideanSpace ℝ (Fin n)) (-1)) = trivialCut n by
          rw [← liftCut_neg, neg_zero, neg_neg, trivialCut_def]]
        exact htriv
    · intro hu
      refine Or.inl ⟨⟨-u, hu⟩, ?_⟩
      rw [liftCut_neg, liftCut_cutNormal_cutBound, neg_neg]
  rw [hS_eq, liftCut_neg, ← mem_closedConeHull_iff, neg_mem_closedConeHull_neg_iff]

/-- **Unconditional finite generation from finite cone generators**: if a finite subset `F ⊆ Ω`
generates `closedConeHull Ω` as a pointed cone, then `IsCutFinitelyGenerated Ω` holds even without
assuming `(cutClosure Ω).Nonempty` or `trivialCut n ∈ Ω`. -/
theorem isCutFinitelyGenerated_of_finset_hull_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {F : Finset (EuclideanSpace ℝ (Fin (n + 1)))}
    (hF : (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω)
    (hhull : (PointedCone.hull ℝ (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (closedConeHull Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsCutFinitelyGenerated Ω := by
  refine ⟨F, hF, ?_⟩
  have h1 := (cutClosure_hull (F : Set (EuclideanSpace ℝ (Fin (n + 1))))).symm
  rw [hhull, cutClosure_closedConeHull] at h1
  exact h1

/-- **Finite-generation criterion for cutting-plane closures**: when `trivialCut n ∈ Ω` and
`cutClosure Ω` is nonempty, `cutClosure Ω` is finitely generated if and only if some finite subset
`F ⊆ Ω` satisfies `PointedCone.hull ℝ F = closedConeHull Ω`. -/
theorem isCutFinitelyGenerated_iff_exists_finset_hull_eq {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (htriv : trivialCut n ∈ Ω) (hne : (cutClosure Ω).Nonempty) :
    IsCutFinitelyGenerated Ω ↔
      ∃ F : Finset (EuclideanSpace ℝ (Fin (n + 1))),
        (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω ∧
        (PointedCone.hull ℝ (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) =
          (closedConeHull Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  classical
  refine ⟨?_, fun ⟨F, hF, hhull⟩ ↦ isCutFinitelyGenerated_of_finset_hull_eq hF hhull⟩
  rintro ⟨F₀, hF₀_sub, hF₀_eq⟩
  let F : Finset (EuclideanSpace ℝ (Fin (n + 1))) := insert (trivialCut n) F₀
  have hF_sub : (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Ω := by
    rw [Finset.coe_insert]
    exact Set.insert_subset htriv hF₀_sub
  have hF_triv : trivialCut n ∈ (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  have hF_cut : cutClosure (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) = cutClosure Ω := by
    refine Subset.antisymm ?_ (cutClosure_anti hF_sub)
    rw [← hF₀_eq]
    exact cutClosure_anti (Finset.coe_subset.mpr (Finset.subset_insert _ _))
  have hF_ne : (cutClosure (F : Set (EuclideanSpace ℝ (Fin (n + 1))))).Nonempty :=
    hF_cut.symm ▸ hne
  have hpoly : IsPolyhedralCone
      (PointedCone.hull ℝ (F : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    Submodule.fg_span F.finite_toSet
  have hF_closed_eq :
      (PointedCone.hull ℝ (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        (closedConeHull (F : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
          Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [coe_closedConeHull, hpoly.isClosed.closure_eq]
  refine ⟨F, hF_sub, ?_⟩
  rw [hF_closed_eq]
  ext w
  rw [SetLike.mem_coe, SetLike.mem_coe, ← liftCut_cutNormal_cutBound w,
    ← isValidInequality_cutClosure_iff hF_triv hF_ne, hF_cut,
    isValidInequality_cutClosure_iff htriv hne]

/-! ### 3. Orthogonal lineality direct-sum decompositions -/

/-- **Orthogonal lineality decomposition of a cone**: for any pointed cone `K` in
`EuclideanSpace ℝ (Fin m)`, the orthogonal slice `K ⊓ (coneLinealitySubspace K)ᗮ` is pointed and
`K` decomposes as the direct sum `(K ⊓ (coneLinealitySubspace K)ᗮ) ⊕ coneLinealitySubspace K`. -/
theorem cone_direct_sum_lineality {m : ℕ}
    (K : PointedCone ℝ (EuclideanSpace ℝ (Fin m))) :
    IsPointedCone (K ⊓ (coneLinealitySubspace K)ᗮ.restrictScalars (Nonneg ℝ)) ∧
      (K : Set (EuclideanSpace ℝ (Fin m))) =
        ((K ⊓ (coneLinealitySubspace K)ᗮ.restrictScalars (Nonneg ℝ) :
          PointedCone ℝ (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m))) +
          (coneLinealitySubspace K : Set (EuclideanSpace ℝ (Fin m))) ∧
      ((K ⊓ (coneLinealitySubspace K)ᗮ.restrictScalars (Nonneg ℝ) :
        PointedCone ℝ (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m))) ∩
        (coneLinealitySubspace K : Set (EuclideanSpace ℝ (Fin m))) = {0} := by
  let L := coneLinealitySubspace K
  have hdisj : ∀ z : EuclideanSpace ℝ (Fin m), z ∈ Lᗮ → z ∈ L → z = 0 := fun z hzp hzL ↦ by
    have h0 : ⟪z, z⟫_ℝ = 0 := (Submodule.mem_orthogonal' L z).mp hzp z hzL
    exact inner_self_eq_zero.mp h0
  refine ⟨?_, ?_, ?_⟩
  · rw [isPointedCone_def, Submodule.eq_bot_iff]
    intro z hz
    rw [mem_coneLinealitySubspace_iff] at hz
    exact hdisj z hz.1.2 (mem_coneLinealitySubspace_iff.mpr ⟨hz.1.1, hz.2.1⟩)
  · ext x
    constructor
    · intro hx
      let p := Lᗮ.starProjection x
      let ℓ := L.starProjection x
      have hℓL : ℓ ∈ L := Submodule.starProjection_apply_mem L x
      have hp_orth : p ∈ Lᗮ := Submodule.starProjection_apply_mem Lᗮ x
      have hp_eq : p = x - ℓ := Submodule.starProjection_orthogonal_val x
      have hpK : p ∈ K := by
        rw [hp_eq, sub_eq_add_neg]
        exact K.add_mem hx (mem_coneLinealitySubspace_iff.mp hℓL).2
      exact Set.mem_add.mpr ⟨p, ⟨hpK, hp_orth⟩, ℓ, hℓL, by rw [hp_eq]; abel⟩
    · rintro ⟨p, hp, ℓ, hℓ, rfl⟩
      exact K.add_mem hp.1 (mem_coneLinealitySubspace_iff.mp hℓ).1
  · ext z
    simp only [Set.mem_inter_iff, Submodule.coe_inf, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨_, hzp⟩, hzL⟩ ↦ hdisj z hzp hzL, ?_⟩
    rintro rfl
    exact ⟨⟨K.zero_mem, Lᗮ.zero_mem⟩, L.zero_mem⟩

/-- The closed conical hull of the orthogonal projection of `Ω` onto
`(coneLinealitySubspace (closedConeHull Ω))ᗮ` coincides with
`closedConeHull Ω ⊓ (coneLinealitySubspace (closedConeHull Ω))ᗮ`. -/
theorem closedConeHull_image_starProjection_orthogonal {m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    let L := coneLinealitySubspace (closedConeHull Ω)
    closedConeHull (Lᗮ.starProjection '' Ω) =
      closedConeHull Ω ⊓ Lᗮ.restrictScalars (Nonneg ℝ) := by
  intro L
  apply le_antisymm
  · have hclosed : IsClosed
        ((closedConeHull Ω ⊓ Lᗮ.restrictScalars (Nonneg ℝ) :
          PointedCone ℝ (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m))) :=
      (isClosed_closedConeHull Ω).inter (Submodule.isClosed_of_finiteDimensional Lᗮ)
    rw [closedConeHull_le_iff hclosed]
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, Submodule.starProjection_apply_mem Lᗮ w⟩
    rw [Submodule.starProjection_orthogonal_val, sub_eq_add_neg]
    have hℓ : L.starProjection w ∈ L := Submodule.starProjection_apply_mem L w
    exact (closedConeHull Ω).add_mem (subset_closedConeHull Ω hw)
      (mem_coneLinealitySubspace_iff.mp hℓ).2
  · intro x hx
    rcases hx with ⟨hxK, hx_orth⟩
    have hx_proj : Lᗮ.starProjection x = x :=
      Submodule.eq_starProjection_of_mem_orthogonal hx_orth (by simp)
    have himg_hull : Lᗮ.starProjection ''
        (PointedCone.hull ℝ Ω : Set (EuclideanSpace ℝ (Fin m))) =
        (PointedCone.hull ℝ (Lᗮ.starProjection '' Ω) : Set (EuclideanSpace ℝ (Fin m))) := by
      have hm := Submodule.map_span
        (Lᗮ.starProjection.toLinearMap.restrictScalars (Nonneg ℝ)) Ω
      exact congrArg SetLike.coe hm
    have hx_mem : Lᗮ.starProjection x ∈
        Lᗮ.starProjection '' closure (PointedCone.hull ℝ Ω : Set (EuclideanSpace ℝ (Fin m))) :=
      ⟨x, hxK, rfl⟩
    rw [mem_closedConeHull_iff, ← hx_proj, ← himg_hull]
    exact image_closure_subset_closure_image Lᗮ.starProjection.continuous hx_mem

/-- **Closed conical hull orthogonal direct-sum decomposition**: for any
`Ω ⊆ EuclideanSpace ℝ (Fin m)` with `L = coneLinealitySubspace (closedConeHull Ω)`, the projected
closed conical hull `closedConeHull (Lᗮ.starProjection '' Ω)` is pointed and
`closedConeHull Ω = closedConeHull (Lᗮ.starProjection '' Ω) ⊕ L`. -/
theorem closedConeHull_eq_proj_perp_direct_sum {m : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    let L := coneLinealitySubspace (closedConeHull Ω)
    IsPointedCone (closedConeHull (Lᗮ.starProjection '' Ω)) ∧
      (closedConeHull Ω : Set (EuclideanSpace ℝ (Fin m))) =
        (closedConeHull (Lᗮ.starProjection '' Ω) : Set (EuclideanSpace ℝ (Fin m))) +
          (L : Set (EuclideanSpace ℝ (Fin m))) ∧
      (closedConeHull (Lᗮ.starProjection '' Ω) : Set (EuclideanSpace ℝ (Fin m))) ∩
        (L : Set (EuclideanSpace ℝ (Fin m))) = {0} := by
  intro L
  have heq := closedConeHull_image_starProjection_orthogonal Ω
  dsimp only at heq
  rw [heq]
  exact cone_direct_sum_lineality (closedConeHull Ω)

/-! ### 4. Supporting hyperplanes, Klee's theorem, extreme rays, and Krein–Milman generation -/

/-- **Supporting hyperplane theorem for closed pointed cones**: if `K` is a closed pointed cone in
`EuclideanSpace ℝ (Fin m)`, there exists `h` such that `0 < ⟪h, x⟫_ℝ` for all nonzero `x ∈ K`. -/
theorem exists_strict_supporting_hyperplane_of_isPointedCone {m : ℕ}
    {K : PointedCone ℝ (EuclideanSpace ℝ (Fin m))}
    (hclosed : IsClosed (K : Set (EuclideanSpace ℝ (Fin m)))) (hpt : IsPointedCone K) :
    ∃ h : EuclideanSpace ℝ (Fin m), ∀ x ∈ K, x ≠ 0 → 0 < ⟪h, x⟫_ℝ := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin m)) :=
    (K : Set (EuclideanSpace ℝ (Fin m))) ∩ Metric.sphere 0 1
  have hS_compact : IsCompact S := (isCompact_sphere 0 1).inter_left hclosed
  have hB_compact : IsCompact (convexHull ℝ S) := hS_compact.convexHull
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin m)) ∉ convexHull ℝ S := by
    intro h0
    obtain ⟨ι, _, z, w, hzS, _, hw_pos, hw_sum, hsum0⟩ :=
      eq_pos_convex_span_of_mem_convexHull h0
    have hne_ι : Nonempty ι := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      simp at hw_sum
    obtain ⟨i₀⟩ := hne_ι
    have hz_mem (i : ι) : z i ∈ K ∧ ‖z i‖ = 1 := by
      have hi := hzS (Set.mem_range_self i)
      exact ⟨hi.1, by simpa using hi.2⟩
    have hsplit : w i₀ • z i₀ + ∑ i ∈ Finset.univ.erase i₀, w i • z i = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun i ↦ w i • z i) (Finset.mem_univ i₀), hsum0]
    have herase_K : ∑ i ∈ Finset.univ.erase i₀, w i • z i ∈ K :=
      K.sum_mem fun i _ ↦ K.smul_mem (hw_pos i).le (hz_mem i).1
    have hneg_K : -z i₀ ∈ K := by
      have heq : -z i₀ = (w i₀)⁻¹ • ∑ i ∈ Finset.univ.erase i₀, w i • z i := by
        have h1 : w i₀ • (-z i₀) = ∑ i ∈ Finset.univ.erase i₀, w i • z i := by
          rw [smul_neg]; exact neg_eq_iff_add_eq_zero.mpr hsplit
        rw [← h1, inv_smul_smul₀ (hw_pos i₀).ne']
      rw [heq]
      exact K.smul_mem (inv_nonneg.mpr (hw_pos i₀).le) herase_K
    have hz0 : z i₀ = 0 := by
      have hlin : z i₀ ∈ coneLinealitySubspace K :=
        mem_coneLinealitySubspace_iff.mpr ⟨(hz_mem i₀).1, hneg_K⟩
      rw [hpt] at hlin; exact hlin
    have hnorm := (hz_mem i₀).2
    rw [hz0, norm_zero] at hnorm; norm_num at hnorm
  obtain ⟨f, u, hf0, hfB⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ S) hB_compact.isClosed h0_not_mem
  have hu_pos : 0 < u := by simpa using hf0
  obtain ⟨h, hh⟩ := dual_eq_inner_right f
  refine ⟨h, fun x hxK hx0 ↦ ?_⟩
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let y : EuclideanSpace ℝ (Fin m) := ‖x‖⁻¹ • x
  have hyS : y ∈ S := by
    refine ⟨K.smul_mem (inv_nonneg.mpr hnorm_pos.le) hxK, ?_⟩
    simp [y, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have hfy_pos : 0 < f y := hu_pos.trans (hfB y (subset_convexHull ℝ S hyS))
  rw [hh y, real_inner_comm] at hfy_pos
  dsimp only [y] at hfy_pos
  rw [real_inner_smul_right] at hfy_pos
  exact pos_of_mul_pos_right hfy_pos (inv_nonneg.mpr hnorm_pos.le)

private lemma caratheodory_fin_succ {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))}
    {s₀ : EuclideanSpace ℝ (Fin m)} (hs₀ : s₀ ∈ S)
    {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ convexHull ℝ S) :
    ∃ (lam : Fin (m + 1) → ℝ) (pt : Fin (m + 1) → EuclideanSpace ℝ (Fin m)),
      (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧ (∀ j, pt j ∈ S) ∧
        y = ∑ j, lam j • pt j := by
  classical
  obtain ⟨ι, _, z, w, hzS, hz_ind, hw_pos, hw_sum, rfl⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  have hcard : Fintype.card ι ≤ Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_fin]
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by
      simp [finrank_euclideanSpace]
    exact hz_ind.card_le_finrank_succ.trans
      (Nat.add_le_add_right ((Submodule.finrank_le _).trans_eq hfr) 1)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨Function.extend g w 0, Function.extend g z (fun _ ↦ s₀),
    fun j ↦ ?_, ?_, fun j ↦ ?_, ?_⟩
  · by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact (hw_pos i).le
    · rw [Function.extend_apply' _ _ _ hj]; simp
  · rw [← hw_sum]
    exact (Fintype.sum_of_injective g g.injective w (Function.extend g w 0)
      (fun j hj ↦ Function.extend_apply' w (0 : Fin (m + 1) → ℝ) j hj)
      fun i ↦ (g.injective.extend_apply w 0 i).symm).symm
  · by_cases hj : ∃ i, g i = j
    · obtain ⟨i, rfl⟩ := hj; rw [g.injective.extend_apply]; exact hzS (Set.mem_range_self i)
    · rw [Function.extend_apply' _ _ _ hj]; exact hs₀
  · exact Fintype.sum_of_injective g g.injective (fun i ↦ w i • z i)
      (fun j ↦ Function.extend g w 0 j • Function.extend g z (fun _ ↦ s₀) j)
      (fun j hj ↦ by simp [Function.extend_apply' w (0 : Fin (m + 1) → ℝ) j hj])
      fun i ↦ by simp [g.injective.extend_apply]

private lemma tendsto_finset_sum_nhds {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {l : Filter α} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : E)))
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Klee's extreme-point theorem**: for any nonempty closed subset `S` of
`EuclideanSpace ℝ (Fin m)`, every extreme point of `closure (convexHull ℝ S)` belongs to `S`. -/
theorem extremePoints_closure_convexHull_subset {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))}
    (hne : S.Nonempty) (hclosed : IsClosed S) :
    (closure (convexHull ℝ S)).extremePoints ℝ ⊆ S := by
  classical
  obtain ⟨s₀, hs₀⟩ := hne
  let C : Set (EuclideanSpace ℝ (Fin m)) := closure (convexHull ℝ S)
  have hC_conv : Convex ℝ C := (convex_convexHull ℝ S).closure
  have hC_closed : IsClosed C := isClosed_closure
  intro x hx
  by_contra hxS
  have hxC : x ∈ C := extremePoints_subset hx
  have hline_free : ∀ v : EuclideanSpace ℝ (Fin m),
      v ∈ Set.recessionCone ℝ C → -v ∈ Set.recessionCone ℝ C → v = 0 := by
    intro v hv hnv
    have h1 : x + v ∈ C := by simpa using Set.mem_recessionCone.mp hv x hxC 1 zero_le_one
    have h2 : x - v ∈ C := by
      simpa [sub_eq_add_neg] using Set.mem_recessionCone.mp hnv x hxC 1 zero_le_one
    have hseg : x ∈ openSegment ℝ (x + v) (x - v) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have heq := (mem_extremePoints_iff_left.mp hx).2 (x + v) h1 (x - v) h2 hseg
    simpa using congrArg (fun z ↦ z - x) heq
  obtain ⟨y₀, hy₀_mem, hy₀_tend⟩ := mem_closure_iff_seq_limit.mp hxC
  choose lam₀ pt₀ hlam₀_nn hlam₀_sum hpt₀_S hy₀_eq using
    fun k ↦ caratheodory_fin_succ hs₀ (hy₀_mem k)
  let boxIcc : Set (Fin (m + 1) → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  let boxBall : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin m)) :=
    Set.univ.pi fun _ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
  have hcomp₁ : IsCompact ((boxIcc ×ˢ boxIcc) ×ˢ boxBall) :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1)
  let r₀ : ℕ → Fin (m + 1) → ℝ := fun k j ↦
    ‖pt₀ k j - x‖ / (1 + ‖pt₀ k j - x‖)
  let dir₀ : ℕ → Fin (m + 1) → EuclideanSpace ℝ (Fin m) := fun k j ↦
    (1 + ‖pt₀ k j - x‖)⁻¹ • (pt₀ k j - x)
  let seq₁ : ℕ → ((Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) ×
      (Fin (m + 1) → EuclideanSpace ℝ (Fin m)) :=
    fun k ↦ ((lam₀ k, r₀ k), dir₀ k)
  have hseq₁ : ∀ k, seq₁ k ∈ (boxIcc ×ˢ boxIcc) ×ˢ boxBall := fun k ↦ by
    refine ⟨⟨fun j _ ↦ ⟨hlam₀_nn k j, ?_⟩, fun j _ ↦ ?_⟩, fun j _ ↦ ?_⟩
    · rw [← hlam₀_sum k]
      exact Finset.single_le_sum (fun i _ ↦ hlam₀_nn k i) (Finset.mem_univ j)
    · have hn : 0 ≤ ‖pt₀ k j - x‖ := norm_nonneg _
      have hd : 0 < 1 + ‖pt₀ k j - x‖ := by linarith
      exact ⟨div_nonneg hn hd.le, (div_le_one hd).mpr (by linarith)⟩
    · have hn : 0 ≤ ‖pt₀ k j - x‖ := norm_nonneg _
      have hd : 0 < 1 + ‖pt₀ k j - x‖ := by linarith
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [dir₀]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_eq_div]
      exact (div_le_one hd).mpr (by linarith)
  obtain ⟨⟨⟨lam_lim, r_lim⟩, dir_lim⟩, hlim_mem, φ, hφ_mono, hφ_tend⟩ :=
    hcomp₁.isSeqCompact (x := seq₁) hseq₁
  let y := fun k ↦ y₀ (φ k)
  let lam := fun k ↦ lam₀ (φ k)
  let pt := fun k ↦ pt₀ (φ k)
  have hy_tend : Tendsto y atTop (𝓝 x) := hy₀_tend.comp hφ_mono.tendsto_atTop
  have hlam_vec : Tendsto lam atTop (𝓝 lam_lim) :=
    ((continuous_fst.comp continuous_fst).tendsto ((lam_lim, r_lim), dir_lim)).comp hφ_tend
  have hr_vec : Tendsto (fun k ↦ r₀ (φ k)) atTop (𝓝 r_lim) :=
    ((continuous_snd.comp continuous_fst).tendsto ((lam_lim, r_lim), dir_lim)).comp hφ_tend
  have hdir_vec : Tendsto (fun k ↦ dir₀ (φ k)) atTop (𝓝 dir_lim) :=
    (continuous_snd.tendsto ((lam_lim, r_lim), dir_lim)).comp hφ_tend
  have hlam_tend (j : Fin (m + 1)) : Tendsto (fun k ↦ lam k j) atTop (𝓝 (lam_lim j)) :=
    ((continuous_apply j).tendsto lam_lim).comp hlam_vec
  have hr_tend (j : Fin (m + 1)) : Tendsto (fun k ↦ r₀ (φ k) j) atTop (𝓝 (r_lim j)) :=
    ((continuous_apply j).tendsto r_lim).comp hr_vec
  have hdir_tend (j : Fin (m + 1)) : Tendsto (fun k ↦ dir₀ (φ k) j) atTop (𝓝 (dir_lim j)) :=
    ((continuous_apply j).tendsto dir_lim).comp hdir_vec
  have hlam_lim_nn (j : Fin (m + 1)) : 0 ≤ lam_lim j := (hlim_mem.1.1 j trivial).1
  have hlam_lim_le (j : Fin (m + 1)) : lam_lim j ≤ 1 := (hlim_mem.1.1 j trivial).2
  have hlam_lim_sum : ∑ j : Fin (m + 1), lam_lim j = 1 := by
    have ht : Tendsto (fun k ↦ ∑ j : Fin (m + 1), lam k j) atTop
        (𝓝 (∑ j : Fin (m + 1), lam_lim j)) :=
      tendsto_finset_sum_nhds _ fun j _ ↦ hlam_tend j
    have hc : Tendsto (fun k ↦ ∑ j : Fin (m + 1), lam k j) atTop (𝓝 1) := by
      dsimp only [lam]; simp_rw [hlam₀_sum]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht hc
  have hr_lim_le (j : Fin (m + 1)) : r_lim j ≤ 1 := (hlim_mem.1.2 j trivial).2
  have hinv_eq (k : ℕ) (j : Fin (m + 1)) :
      (1 + ‖pt k j - x‖)⁻¹ = 1 - r₀ (φ k) j := by
    have hd : 1 + ‖pt k j - x‖ ≠ 0 := by linarith [norm_nonneg (pt k j - x)]
    dsimp only [r₀, pt]; field_simp [hd]; ring
  let s_lim : Fin (m + 1) → EuclideanSpace ℝ (Fin m) := fun j ↦
    x + (1 - r_lim j)⁻¹ • dir_lim j
  have hpt_bdd {j : Fin (m + 1)} (hj : r_lim j < 1) :
      Tendsto (fun k ↦ pt k j) atTop (𝓝 (s_lim j)) ∧ s_lim j ∈ S := by
    have h1r : 1 - r_lim j ≠ 0 := sub_ne_zero.mpr hj.ne'
    have hscale : Tendsto (fun k ↦ 1 + ‖pt k j - x‖) atTop (𝓝 ((1 - r_lim j)⁻¹)) := by
      have hsub : Tendsto (fun k ↦ 1 - r₀ (φ k) j) atTop (𝓝 (1 - r_lim j)) :=
        tendsto_const_nhds.sub (hr_tend j)
      have hinv := hsub.inv₀ h1r
      refine hinv.congr fun k ↦ ?_
      rw [← hinv_eq k j, inv_inv]
    have hu : Tendsto (fun k ↦ pt k j - x) atTop (𝓝 ((1 - r_lim j)⁻¹ • dir_lim j)) := by
      refine (hscale.smul (hdir_tend j)).congr fun k ↦ ?_
      have hd : 1 + ‖pt k j - x‖ ≠ 0 := by linarith [norm_nonneg (pt k j - x)]
      dsimp only [dir₀, pt]; rw [smul_inv_smul₀ hd]
    have hpt_lim : Tendsto (fun k ↦ pt k j) atTop (𝓝 (s_lim j)) := by
      exact ((tendsto_const_nhds (x := x)).add hu).congr fun k ↦ add_sub_cancel x (pt k j)
    exact ⟨hpt_lim, hclosed.mem_of_tendsto hpt_lim (Eventually.of_forall fun k ↦ hpt₀_S (φ k) j)⟩
  have hpt_unbdd {j : Fin (m + 1)} (hj : ¬ r_lim j < 1) :
      Tendsto (fun k ↦ ‖pt k j - x‖) atTop atTop := by
    have hr1 : r_lim j = 1 := le_antisymm (hr_lim_le j) (not_lt.mp hj)
    have hinv0 : Tendsto (fun k ↦ (1 + ‖pt k j - x‖)⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hsub : Tendsto (fun k ↦ 1 - r₀ (φ k) j) atTop (𝓝 (1 - r_lim j)) :=
          tendsto_const_nhds.sub (hr_tend j)
        rw [hr1, sub_self] at hsub
        exact hsub.congr fun k ↦ (hinv_eq k j).symm
      · refine Eventually.of_forall fun k ↦ inv_pos.mpr ?_
        linarith [norm_nonneg (pt k j - x)]
    have h1norm : Tendsto (fun k ↦ 1 + ‖pt k j - x‖) atTop atTop :=
      (tendsto_inv_nhdsGT_zero.comp hinv0).congr fun _ ↦ inv_inv _
    exact (tendsto_atTop_add_const_left atTop (-1) h1norm).congr fun _ ↦ by ring
  let B_set : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ r_lim j < 1
  let U_set : Finset (Fin (m + 1)) := Finset.univ.filter fun j ↦ ¬ r_lim j < 1
  by_cases hcase : ∃ j₀ ∈ B_set, 0 < lam_lim j₀
  · obtain ⟨j₀, hj₀B, hj₀_pos⟩ := hcase
    have hj₀_lt1 : r_lim j₀ < 1 := (Finset.mem_filter.mp hj₀B).2
    obtain ⟨hpt_j₀_tend, hs_j₀_S⟩ := hpt_bdd hj₀_lt1
    let α : ℝ := lam_lim j₀ / 4
    have hα_pos : 0 < α := by dsimp only [α]; linarith
    have hα_lt1 : α < 1 := by dsimp only [α]; linarith [hlam_lim_le j₀]
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
    let w : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ (1 - α)⁻¹ • (y k - α • pt k j₀)
    let w_star : EuclideanSpace ℝ (Fin m) := (1 - α)⁻¹ • (x - α • s_lim j₀)
    have hw_tend : Tendsto w atTop (𝓝 w_star) :=
      (hy_tend.sub (hpt_j₀_tend.const_smul α)).const_smul (1 - α)⁻¹
    have hw_ev_C : ∀ᶠ k in atTop, w k ∈ C := by
      have hev_lam : ∀ᶠ k in atTop, α < lam k j₀ :=
        (hlam_tend j₀).eventually (lt_mem_nhds (by dsimp only [α]; linarith))
      filter_upwards [hev_lam] with k hk_α
      apply subset_closure
      let wt : Fin (m + 1) → ℝ := fun j ↦
        (1 - α)⁻¹ * (if j = j₀ then lam k j - α else lam k j)
      have hwt_nn (j : Fin (m + 1)) : 0 ≤ wt j := by
        dsimp only [wt]; apply mul_nonneg (inv_nonneg.mpr h1α_pos.le)
        split_ifs with hjj
        · subst hjj; linarith
        · exact hlam₀_nn (φ k) j
      have hwt_sum : ∑ j : Fin (m + 1), wt j = 1 := by
        have hsum_inner : ∑ j : Fin (m + 1), (if j = j₀ then lam k j - α else lam k j) =
            1 - α := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
          simp only [ ↓reduceIte]
          have her : ∑ j ∈ Finset.univ.erase j₀,
              (if j = j₀ then lam k j - α else lam k j) =
              ∑ j ∈ Finset.univ.erase j₀, lam k j :=
            Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
          rw [her]
          have htot := hlam₀_sum (φ k)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at htot
          change lam k j₀ + ∑ j ∈ Finset.univ.erase j₀, lam k j = 1 at htot
          linarith
        dsimp only [wt]; rw [← Finset.mul_sum, hsum_inner, inv_mul_cancel₀ h1α_pos.ne']
      have hw_eq : w k = ∑ j : Fin (m + 1), wt j • pt k j := by
        dsimp only [w, y, lam, pt]
        rw [hy₀_eq (φ k), ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ (fun j ↦ wt j • pt₀ (φ k) j) (Finset.mem_univ j₀)]
        have her : ∑ j ∈ Finset.univ.erase j₀, wt j • pt₀ (φ k) j =
            (1 - α)⁻¹ • ∑ j ∈ Finset.univ.erase j₀, lam₀ (φ k) j • pt₀ (φ k) j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne_j : j ≠ j₀ := Finset.ne_of_mem_erase hj
          dsimp only [wt, lam]
          simp only [hne_j, ↓reduceIte, mul_smul]
        have hj0_eq : wt j₀ • pt₀ (φ k) j₀ =
            (1 - α)⁻¹ • ((lam₀ (φ k) j₀ - α) • pt₀ (φ k) j₀) := by
          dsimp only [wt, lam]; simp only [↓reduceIte, mul_smul]
        rw [her, hj0_eq, ← smul_add]; congr 1; module
      rw [hw_eq]
      exact (convex_convexHull ℝ S).sum_mem (fun j _ ↦ hwt_nn j) hwt_sum
        fun j _ ↦ subset_convexHull ℝ S (hpt₀_S (φ k) j)
    have hw_star_C : w_star ∈ C := hC_closed.mem_of_tendsto hw_tend hw_ev_C
    have hs_j₀_C : s_lim j₀ ∈ C := subset_closure (subset_convexHull ℝ S hs_j₀_S)
    have hseg : x ∈ openSegment ℝ (s_lim j₀) w_star := by
      refine ⟨α, 1 - α, hα_pos, h1α_pos, by ring, ?_⟩
      dsimp only [w_star]
      rw [smul_inv_smul₀ h1α_pos.ne']; module
    have heq := (mem_extremePoints_iff_left.mp hx).2 (s_lim j₀) hs_j₀_C w_star hw_star_C hseg
    exact hxS (heq ▸ hs_j₀_S)
  · push Not at hcase
    have hB_zero (j : Fin (m + 1)) (hj : j ∈ B_set) : lam_lim j = 0 :=
      le_antisymm (hcase j hj) (hlam_lim_nn j)
    have hU_sum_lam : ∑ j ∈ U_set, lam_lim j = 1 := by
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (m + 1) ↦ r_lim j < 1) lam_lim
      have hB0 : ∑ j ∈ B_set, lam_lim j = 0 := Finset.sum_eq_zero hB_zero
      change ∑ j ∈ B_set, lam_lim j + ∑ j ∈ U_set, lam_lim j = ∑ j, lam_lim j at hpart
      rw [hB0, zero_add, hlam_lim_sum] at hpart
      exact hpart
    obtain ⟨j₁, hj₁U, hj₁_pos⟩ : ∃ j₁ ∈ U_set, 0 < lam_lim j₁ := by
      by_contra hall0
      push Not at hall0
      have h0 : ∑ j ∈ U_set, lam_lim j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ le_antisymm (hall0 j hj) (hlam_lim_nn j)
      linarith
    have htot_diff : Tendsto (fun k ↦ ∑ j : Fin (m + 1), lam k j • (pt k j - x))
        atTop (𝓝 0) := by
      have heq : (fun k ↦ ∑ j : Fin (m + 1), lam k j • (pt k j - x)) = fun k ↦ y k - x := by
        ext k
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        dsimp only [y, lam, pt]
        rw [hy₀_eq (φ k), hlam₀_sum (φ k), one_smul]
      rw [heq]
      have hsub := hy_tend.sub (tendsto_const_nhds (x := x))
      rwa [sub_self] at hsub
    have hB_diff : Tendsto (fun k ↦ ∑ j ∈ B_set, lam k j • (pt k j - x)) atTop (𝓝 0) := by
      have hterm (j : Fin (m + 1)) (hj : j ∈ B_set) :
          Tendsto (fun k ↦ lam k j • (pt k j - x)) atTop (𝓝 0) := by
        have h1 := hlam_tend j
        rw [hB_zero j hj] at h1
        have h2 := (hpt_bdd (Finset.mem_filter.mp hj).2).1.sub (tendsto_const_nhds (x := x))
        simpa using h1.smul h2
      simpa using tendsto_finset_sum_nhds B_set hterm
    have hU_diff : Tendsto (fun k ↦ ∑ j ∈ U_set, lam k j • (pt k j - x)) atTop (𝓝 0) := by
      have hsub := htot_diff.sub hB_diff
      rw [sub_zero] at hsub
      refine hsub.congr fun k ↦ ?_
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (m + 1) ↦ r_lim j < 1) (fun j ↦ lam k j • (pt k j - x))
      change ∑ j ∈ B_set, _ + ∑ j ∈ U_set, _ = ∑ j, _ at hpart
      rw [← hpart]; abel
    let M : ℕ → ℝ := fun k ↦ ∑ j ∈ U_set, lam k j * ‖pt k j - x‖
    have hM_atTop : Tendsto M atTop atTop := by
      have hj₁_norm := hpt_unbdd (Finset.mem_filter.mp hj₁U).2
      have hscaled : Tendsto (fun k ↦ (lam_lim j₁ / 2) * ‖pt k j₁ - x‖) atTop atTop :=
        hj₁_norm.const_mul_atTop (by linarith)
      refine tendsto_atTop_mono' atTop ?_ hscaled
      filter_upwards [(hlam_tend j₁).eventually (lt_mem_nhds (by linarith : lam_lim j₁ / 2 < _))]
        with k hk
      calc (lam_lim j₁ / 2) * ‖pt k j₁ - x‖
          ≤ lam k j₁ * ‖pt k j₁ - x‖ :=
            mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
        _ ≤ M k := by
            dsimp only [M, lam, pt]
            exact Finset.single_le_sum
              (fun j _ ↦ mul_nonneg (hlam₀_nn (φ k) j) (norm_nonneg (pt₀ (φ k) j - x))) hj₁U
    let v_seq : ℕ → Fin (m + 1) → EuclideanSpace ℝ (Fin m) := fun k j ↦
      if j ∈ U_set ∧ 0 < M k then (lam k j / M k) • (pt k j - x) else 0
    have hv_ball : ∀ k, v_seq k ∈ boxBall := fun k j _ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [v_seq]
      split_ifs with hMk
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hlam₀_nn (φ k) j) hMk.2.le),
          div_mul_eq_mul_div, div_le_one hMk.2]
        dsimp only [M, lam, pt]
        exact Finset.single_le_sum
          (fun i _ ↦ mul_nonneg (hlam₀_nn (φ k) i) (norm_nonneg (pt₀ (φ k) i - x))) hMk.1
      · simp
    obtain ⟨v_lim, _, ψ, hψ_mono, hψ_tend⟩ :=
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1).isSeqCompact (x := v_seq) hv_ball
    have hv_tend (j : Fin (m + 1)) : Tendsto (fun k ↦ v_seq (ψ k) j) atTop (𝓝 (v_lim j)) :=
      ((continuous_apply j).tendsto v_lim).comp hψ_tend
    have hMψ_pos : ∀ᶠ k in atTop, 0 < M (ψ k) :=
      (hM_atTop.comp hψ_mono.tendsto_atTop).eventually (eventually_gt_atTop 0)
    have hnorm_sum_one : ∑ j ∈ U_set, ‖v_lim j‖ = 1 := by
      have ht : Tendsto (fun k ↦ ∑ j ∈ U_set, ‖v_seq (ψ k) j‖) atTop
          (𝓝 (∑ j ∈ U_set, ‖v_lim j‖)) :=
        tendsto_finset_sum_nhds U_set fun j _ ↦ (hv_tend j).norm
      have hc : Tendsto (fun k ↦ ∑ j ∈ U_set, ‖v_seq (ψ k) j‖) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hMψ_pos] with k hk
        have heq : ∑ j ∈ U_set, ‖v_seq (ψ k) j‖ =
            ∑ j ∈ U_set, (lam (ψ k) j * ‖pt (ψ k) j - x‖) / M (ψ k) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          dsimp only [v_seq]
          simp only [hj, hk, and_self, ↓reduceIte, norm_smul]
          dsimp only [lam]
          rw [Real.norm_of_nonneg (div_nonneg (hlam₀_nn (φ (ψ k)) j) hk.le), div_mul_eq_mul_div]
        rw [heq, ← Finset.sum_div, div_self hk.ne']
      exact tendsto_nhds_unique ht hc
    have hv_sum_zero : ∑ j ∈ U_set, v_lim j = 0 := by
      have ht : Tendsto (fun k ↦ ∑ j ∈ U_set, v_seq (ψ k) j) atTop
          (𝓝 (∑ j ∈ U_set, v_lim j)) :=
        tendsto_finset_sum_nhds U_set fun j _ ↦ hv_tend j
      have hM_inv0 : Tendsto (fun k ↦ (M (ψ k))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hM_atTop.comp hψ_mono.tendsto_atTop)
      have hU_sub : Tendsto (fun k ↦ ∑ j ∈ U_set, lam (ψ k) j • (pt (ψ k) j - x))
          atTop (𝓝 0) := hU_diff.comp hψ_mono.tendsto_atTop
      have hc : Tendsto (fun k ↦ ∑ j ∈ U_set, v_seq (ψ k) j) atTop (𝓝 0) := by
        have hsmul : Tendsto
            (fun k ↦ (M (ψ k))⁻¹ • ∑ j ∈ U_set, lam (ψ k) j • (pt (ψ k) j - x))
            atTop (𝓝 ((0 : ℝ) • (0 : EuclideanSpace ℝ (Fin m)))) :=
          hM_inv0.smul hU_sub
        rw [zero_smul] at hsmul
        refine hsmul.congr' ?_
        filter_upwards [hMψ_pos] with k hk
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        dsimp only [v_seq]
        simp only [hj, hk, and_self, ↓reduceIte, smul_smul, inv_mul_eq_div]
      exact tendsto_nhds_unique ht hc
    have hv_rec (j : Fin (m + 1)) (hj : j ∈ U_set) : v_lim j ∈ Set.recessionCone ℝ C := by
      let α_k : ℕ → ℝ := fun k ↦ lam (ψ k) j / M (ψ k)
      have hpt_norm_atTop : Tendsto (fun k ↦ ‖pt (ψ k) j - x‖) atTop atTop :=
        (hpt_unbdd (Finset.mem_filter.mp hj).2).comp hψ_mono.tendsto_atTop
      have hα_tend0 : Tendsto α_k atTop (𝓝 0) := by
        have hdiv : Tendsto (fun k ↦ ‖v_seq (ψ k) j‖ / ‖pt (ψ k) j - x‖) atTop (𝓝 0) :=
          (hv_tend j).norm.div_atTop hpt_norm_atTop
        refine hdiv.congr' ?_
        filter_upwards [hMψ_pos, hpt_norm_atTop.eventually (eventually_gt_atTop 0)]
          with k hkM hkn
        dsimp only [v_seq, α_k]
        simp only [hj, hkM, and_self, ↓reduceIte, norm_smul]
        dsimp only [lam]
        rw [Real.norm_of_nonneg (div_nonneg (hlam₀_nn (φ (ψ k)) j) hkM.le),
          mul_div_cancel_right₀ _ hkn.ne']
      rw [Set.mem_recessionCone]
      intro z hzC t ht
      have htα_tend0 : Tendsto (fun k ↦ t * α_k k) atTop (𝓝 0) := by
        simpa using hα_tend0.const_mul t
      have hcomb_tend : Tendsto
          (fun k ↦ (1 - t * α_k k) • z + (t * α_k k) • x + t • v_seq (ψ k) j)
          atTop (𝓝 (z + t • v_lim j)) := by
        have h1 : Tendsto (fun k ↦ (1 - t * α_k k) • z) atTop (𝓝 ((1 - (0 : ℝ)) • z)) :=
          (tendsto_const_nhds.sub htα_tend0).smul_const z
        have h2 : Tendsto (fun k ↦ (t * α_k k) • x) atTop (𝓝 ((0 : ℝ) • x)) :=
          htα_tend0.smul_const x
        have h3 : Tendsto (fun k ↦ t • v_seq (ψ k) j) atTop (𝓝 (t • v_lim j)) :=
          (hv_tend j).const_smul t
        simpa using (h1.add h2).add h3
      refine hC_closed.mem_of_tendsto hcomb_tend ?_
      filter_upwards [hMψ_pos, htα_tend0.eventually (Iio_mem_nhds zero_lt_one)]
        with k hkM hlt1
      have hα_nn : 0 ≤ α_k k := div_nonneg (hlam₀_nn (φ (ψ k)) j) hkM.le
      have htα_nn : 0 ≤ t * α_k k := mul_nonneg ht hα_nn
      have h1tα_nn : 0 ≤ 1 - t * α_k k := sub_nonneg.mpr (le_of_lt hlt1)
      have hpt_C : pt (ψ k) j ∈ C :=
        subset_closure (subset_convexHull ℝ S (hpt₀_S (φ (ψ k)) j))
      have heq : (1 - t * α_k k) • z + (t * α_k k) • x + t • v_seq (ψ k) j =
          (1 - t * α_k k) • z + (t * α_k k) • pt (ψ k) j := by
        dsimp only [v_seq, α_k]
        simp only [hj, hkM, and_self, ↓reduceIte, smul_smul]; module
      rw [heq]
      exact hC_conv hzC hpt_C h1tα_nn htα_nn (by ring)
    obtain ⟨j₂, hj₂U, hj₂_nz⟩ : ∃ j₂ ∈ U_set, v_lim j₂ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have h0 : ∑ j ∈ U_set, ‖v_lim j‖ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [hall0 j hj]
      linarith
    have hneg_rec : -v_lim j₂ ∈ Set.recessionCone ℝ C := by
      have hsplit : v_lim j₂ + ∑ j ∈ U_set.erase j₂, v_lim j = 0 := by
        rw [Finset.add_sum_erase _ _ hj₂U, hv_sum_zero]
      have hneg_eq : -v_lim j₂ = ∑ j ∈ U_set.erase j₂, v_lim j :=
        neg_eq_iff_add_eq_zero.mpr hsplit
      rw [hneg_eq]
      exact (Set.recessionCone ℝ C).sum_mem fun j hj ↦ hv_rec j (Finset.mem_of_mem_erase hj)
    exact hj₂_nz (hline_free (v_lim j₂) (hv_rec j₂ hj₂U) hneg_rec)

private lemma closure_convexHull_closure_eq {m : ℕ} (S : Set (EuclideanSpace ℝ (Fin m))) :
    closure (convexHull ℝ (closure S)) = closure (convexHull ℝ S) := by
  refine Subset.antisymm ?_ (closure_mono (convexHull_mono subset_closure))
  have hsub : closure S ⊆ closure (convexHull ℝ S) := closure_mono (subset_convexHull ℝ S)
  exact closure_minimal (convexHull_min hsub (convex_convexHull ℝ S).closure) isClosed_closure

private lemma exists_injective_tendsto_of_mem_closure_not_mem {m : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)}
    (hx_cl : x ∈ closure S) (hx_not : x ∉ S) :
    ∃ u : ℕ → EuclideanSpace ℝ (Fin m),
      Function.Injective u ∧ (∀ i, u i ∈ S) ∧ Tendsto u atTop (𝓝 x) := by
  have hstep : ∀ ε : ℝ, 0 < ε → ∃ z ∈ S, 0 < dist z x ∧ dist z x < ε := fun ε hε ↦ by
    obtain ⟨z, hzS, hz_lt⟩ := Metric.mem_closure_iff.mp hx_cl ε hε
    have hz_ne : z ≠ x := fun h ↦ hx_not (h ▸ hzS)
    exact ⟨z, hzS, dist_pos.mpr hz_ne, by rwa [dist_comm]⟩
  let step : {z : EuclideanSpace ℝ (Fin m) // z ∈ S} → ℕ →
      {z : EuclideanSpace ℝ (Fin m) // z ∈ S} := fun z i ↦
    have hpos : 0 < min (dist z.1 x) (((i + 2 : ℕ) : ℝ)⁻¹) :=
      lt_min (dist_pos.mpr fun h ↦ hx_not (h ▸ z.2)) (inv_pos.mpr (by positivity))
    ⟨(hstep _ hpos).choose, (hstep _ hpos).choose_spec.1⟩
  obtain ⟨z₀, hz₀S, _, hz₀_lt⟩ := hstep 1 zero_lt_one
  let recSeq : ℕ → {z : EuclideanSpace ℝ (Fin m) // z ∈ S} :=
    Nat.rec ⟨z₀, hz₀S⟩ (fun i z ↦ step z i)
  let u : ℕ → EuclideanSpace ℝ (Fin m) := fun i ↦ (recSeq i).1
  have hu_step (i : ℕ) :
      dist (u (i + 1)) x < min (dist (u i) x) (((i + 2 : ℕ) : ℝ)⁻¹) := by
    have hpos : 0 < min (dist (recSeq i).1 x) (((i + 2 : ℕ) : ℝ)⁻¹) :=
      lt_min (dist_pos.mpr fun h ↦ hx_not (h ▸ (recSeq i).2)) (inv_pos.mpr (by positivity))
    exact (hstep _ hpos).choose_spec.2.2
  have hanti : StrictAnti (fun i ↦ dist (u i) x) :=
    strictAnti_nat_of_succ_lt fun i ↦ (hu_step i).trans_le (min_le_left _ _)
  have hu_inj : Function.Injective u := fun i j hij ↦
    hanti.injective (congrArg (fun z ↦ dist z x) hij)
  have hu_tend : Tendsto u atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ)⁻¹))
      (fun _ ↦ dist_nonneg) (fun i ↦ ?_) ?_
    · cases i with
      | zero =>
        rw [show (((0 + 1 : ℕ) : ℝ)⁻¹) = 1 by norm_num]
        exact hz₀_lt.le
      | succ k => exact ((hu_step k).trans_le (min_le_right _ _)).le
    · exact tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact ⟨u, hu_inj, fun i ↦ (recSeq i).2, hu_tend⟩

private lemma isExtremeRay_closedConeHull_aux {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hne : Ω.Nonempty)
    (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∉ Ω)
    (hpt : IsPointedCone (closedConeHull Ω))
    {r : EuclideanSpace ℝ (Fin m)} (hr : IsExtremeRay (closedConeHull Ω) r) :
    r ∈ posRayHull Ω ∨
      ∃ seq : ℕ → EuclideanSpace ℝ (Fin m),
        Function.Injective seq ∧ Pairwise (fun i j ↦ ¬ SameRayPos (seq i) (seq j)) ∧
          (∀ i, seq i ∈ Ω) ∧ ConicallyConverges seq r := by
  let K := closedConeHull Ω
  obtain ⟨h, hh⟩ := exists_strict_supporting_hyperplane_of_isPointedCone
    (isClosed_closedConeHull Ω) hpt
  have hω_pos : ∀ w ∈ Ω, 0 < ⟪h, w⟫_ℝ := fun w hw ↦
    hh w (subset_closedConeHull Ω hw) (fun hw0 ↦ h0 (hw0 ▸ hw))
  let normMap : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun w ↦ (⟪h, w⟫_ℝ)⁻¹ • w
  let Ω' : Set (EuclideanSpace ℝ (Fin m)) := normMap '' Ω
  let Slice : Set (EuclideanSpace ℝ (Fin m)) :=
    {x : EuclideanSpace ℝ (Fin m) | ⟪h, x⟫_ℝ = 1} ∩ (K : Set (EuclideanSpace ℝ (Fin m)))
  have hΩ'_sub_slice : Ω' ⊆ Slice := by
    rintro _ ⟨w, hw, rfl⟩
    have hpos := hω_pos w hw
    refine ⟨?_, K.smul_mem (inv_nonneg.mpr hpos.le) (subset_closedConeHull Ω hw)⟩
    dsimp only [normMap]
    rw [Set.mem_ofPred_eq, real_inner_smul_right, inv_mul_cancel₀ hpos.ne']
  have hSlice_closed : IsClosed Slice :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter
      (isClosed_closedConeHull Ω)
  have hSlice_conv : Convex ℝ Slice :=
    ((convex_singleton 1).linear_preimage (innerSL ℝ h).toLinearMap).inter K.convex
  have hhull_slice_sub :
      {x : EuclideanSpace ℝ (Fin m) | ⟪h, x⟫_ℝ = 1} ∩
        (PointedCone.hull ℝ Ω : Set (EuclideanSpace ℝ (Fin m))) ⊆ convexHull ℝ Ω' := by
    rintro β ⟨hβ1, hβ_hull⟩
    rw [Set.mem_ofPred_eq] at hβ1
    obtain ⟨c, hc_supp, hc_nn, rfl⟩ := PointedCone.mem_hull_set.mp hβ_hull
    have hsum1 : ∑ w ∈ c.support, c w * ⟪h, w⟫_ℝ = 1 := by
      rw [← hβ1, Finsupp.sum, inner_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [real_inner_smul_right]
    have hrew : c.sum (fun w t ↦ t • w) =
        ∑ w ∈ c.support, (c w * ⟪h, w⟫_ℝ) • normMap w := by
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hpos := hω_pos w (hc_supp hw)
      dsimp only [normMap]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    rw [hrew]
    exact (convex_convexHull ℝ Ω').sum_mem
      (fun w hw ↦ mul_nonneg (hc_nn w) (hω_pos w (hc_supp hw)).le) hsum1
      (fun w hw ↦ subset_convexHull ℝ Ω' ⟨w, hc_supp hw, rfl⟩)
  have hSlice_eq : Slice = closure (convexHull ℝ Ω') := by
    refine Subset.antisymm ?_
      (closure_minimal (convexHull_min hΩ'_sub_slice hSlice_conv) hSlice_closed)
    rintro α_star ⟨hα1, hα_cl⟩
    rw [Set.mem_ofPred_eq] at hα1
    obtain ⟨α_seq, hα_hull, hα_tend⟩ := mem_closure_iff_seq_limit.mp hα_cl
    have hinner_tend : Tendsto (fun i ↦ ⟪h, α_seq i⟫_ℝ) atTop (𝓝 1) := by
      rw [← hα1]; exact (continuous_const.inner continuous_id).tendsto _ |>.comp hα_tend
    let β_seq : ℕ → EuclideanSpace ℝ (Fin m) := fun i ↦ (⟪h, α_seq i⟫_ℝ)⁻¹ • α_seq i
    have hβ_tend : Tendsto β_seq atTop (𝓝 α_star) := by
      simpa using (hinner_tend.inv₀ one_ne_zero).smul hα_tend
    refine mem_closure_of_tendsto hβ_tend ?_
    filter_upwards [hinner_tend.eventually (lt_mem_nhds zero_lt_one)] with i hi_pos
    apply hhull_slice_sub
    refine ⟨?_, PointedCone.smul_mem _ (inv_nonneg.mpr hi_pos.le) (hα_hull i)⟩
    dsimp only [β_seq]
    rw [Set.mem_ofPred_eq, real_inner_smul_right, inv_mul_cancel₀ hi_pos.ne']
  have hrK : r ∈ K := hr.2.le (PointedCone.subset_hull rfl)
  have hr_pos : 0 < ⟪h, r⟫_ℝ := hh r hrK hr.1
  let r₀ : EuclideanSpace ℝ (Fin m) := (⟪h, r⟫_ℝ)⁻¹ • r
  have hr_eq : r = ⟪h, r⟫_ℝ • r₀ := by
    dsimp only [r₀]; rw [smul_inv_smul₀ hr_pos.ne']
  have hr₀_ext_ray : IsExtremeRay K r₀ := hr.smul_pos (inv_pos.mpr hr_pos)
  have hr₀_slice : r₀ ∈ Slice := by
    refine ⟨?_, K.smul_mem (inv_nonneg.mpr hr_pos.le) hrK⟩
    dsimp only [r₀]
    rw [Set.mem_ofPred_eq, real_inner_smul_right, inv_mul_cancel₀ hr_pos.ne']
  have hr₀_ext_pt : r₀ ∈ Slice.extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨hr₀_slice, fun x hx y hy hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, _, hab_eq⟩ := hseg
    have hx_ray : x ∈ ℝ ∙₊ r₀ :=
      hr₀_ext_ray.2.mem_of_smul_add_smul_mem_left hx.2 hy.2 ha hb
        (hab_eq.symm ▸ PointedCone.subset_hull rfl)
    obtain ⟨t, _, htr₀⟩ := PointedCone.mem_hull_singleton.mp hx_ray
    have ht1 : t = 1 := by
      have h1 := congrArg (⟪h, ·⟫_ℝ) htr₀
      rw [real_inner_smul_right, hr₀_slice.1, hx.1, mul_one] at h1
      exact h1
    rw [← htr₀, ht1, one_smul]
  have hr₀_cl_Ω' : r₀ ∈ closure Ω' := by
    have hcl_ne : (closure Ω').Nonempty := (hne.image normMap).closure
    rw [hSlice_eq, ← closure_convexHull_closure_eq Ω'] at hr₀_ext_pt
    exact extremePoints_closure_convexHull_subset hcl_ne isClosed_closure hr₀_ext_pt
  by_cases hr₀_mem : r₀ ∈ Ω'
  · obtain ⟨w, hw, hw_eq⟩ := hr₀_mem
    left
    refine ⟨⟪h, r⟫_ℝ * (⟪h, w⟫_ℝ)⁻¹, w,
      mul_nonneg hr_pos.le (inv_nonneg.mpr (hω_pos w hw).le), hw, ?_⟩
    calc r = ⟪h, r⟫_ℝ • r₀ := hr_eq
      _ = ⟪h, r⟫_ℝ • normMap w := by rw [hw_eq]
      _ = (⟪h, r⟫_ℝ * (⟪h, w⟫_ℝ)⁻¹) • w := by dsimp only [normMap]; rw [smul_smul]
  · right
    obtain ⟨u, hu_inj, hu_mem, hu_tend⟩ :=
      exists_injective_tendsto_of_mem_closure_not_mem hr₀_cl_Ω' hr₀_mem
    choose seq hseq_Ω hseq_norm using fun i ↦ hu_mem i
    have hseq_inj : Function.Injective seq := fun i j hij ↦
      hu_inj (by rw [← hseq_norm i, ← hseq_norm j, hij])
    have hseq_pwise : Pairwise (fun i j ↦ ¬ SameRayPos (seq i) (seq j)) := by
      rintro i j hij ⟨t, ht_pos, hseq_eq⟩
      apply hij
      apply hu_inj
      rw [← hseq_norm i, ← hseq_norm j, hseq_eq]
      dsimp only [normMap]
      rw [real_inner_smul_right, mul_inv_rev, smul_smul, mul_assoc,
        inv_mul_cancel₀ ht_pos.ne', mul_one]
    let l : ℕ → ℝ := fun i ↦ ⟪h, r⟫_ℝ * (⟪h, seq i⟫_ℝ)⁻¹
    have hl_pos (i : ℕ) : 0 < l i :=
      mul_pos hr_pos (inv_pos.mpr (hω_pos (seq i) (hseq_Ω i)))
    have hl_tend : Tendsto (fun i ↦ l i • seq i) atTop (𝓝 r) := by
      have hlim : Tendsto (fun i ↦ ⟪h, r⟫_ℝ • u i) atTop (𝓝 r) := by
        simpa [← hr_eq] using hu_tend.const_smul ⟪h, r⟫_ℝ
      refine hlim.congr fun i ↦ ?_
      dsimp only [l]
      rw [← hseq_norm i]; dsimp only [normMap]; rw [smul_smul]
    exact ⟨seq, hseq_inj, hseq_pwise, hseq_Ω, hr.1, l, hl_pos, hl_tend⟩

/-- **Characterization of extreme rays of a pointed closed conical hull**: if `0 ∉ Ω` and
`closedConeHull Ω` is pointed, then every extreme ray `r` of `closedConeHull Ω` either belongs to
`posRayHull Ω` or is the conical limit of an injective sequence of pairwise distinct rays
(`¬ SameRayPos`) in `Ω`. -/
theorem isExtremeRay_closedConeHull_or_conicallyConverges {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∉ Ω)
    (hpt : IsPointedCone (closedConeHull Ω))
    {r : EuclideanSpace ℝ (Fin m)} (hr : IsExtremeRay (closedConeHull Ω) r) :
    r ∈ posRayHull Ω ∨
      ∃ seq : ℕ → EuclideanSpace ℝ (Fin m),
        Function.Injective seq ∧ Pairwise (fun i j ↦ ¬ SameRayPos (seq i) (seq j)) ∧
          (∀ i, seq i ∈ Ω) ∧ ConicallyConverges seq r := by
  have hne : Ω.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    subst hempty
    have hr0 : r ∈ closedConeHull (∅ : Set (EuclideanSpace ℝ (Fin m))) :=
      hr.2.le (PointedCone.subset_hull rfl)
    rw [closedConeHull_empty, Submodule.mem_bot] at hr0
    exact hr.1 hr0
  exact isExtremeRay_closedConeHull_aux hne h0 hpt hr

/-- **Extreme-ray characterization for lifted cut families**: when `trivialCut n ∈ Ω`, `0 ∉ Ω`,
and `closedConeHull Ω` is pointed, every extreme ray `r` of `closedConeHull Ω` either belongs to
`posRayHull Ω` or is the conical limit of an injective sequence of pairwise distinct rays
(`¬ SameRayPos`) in `Ω`. -/
theorem isExtremeRay_closedConeHull_or_conicallyConverges_of_trivialCut {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (htriv : trivialCut n ∈ Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∉ Ω)
    (hpt : IsPointedCone (closedConeHull Ω))
    {r : EuclideanSpace ℝ (Fin (n + 1))} (hr : IsExtremeRay (closedConeHull Ω) r) :
    r ∈ posRayHull Ω ∨
      ∃ seq : ℕ → EuclideanSpace ℝ (Fin (n + 1)),
        Function.Injective seq ∧ Pairwise (fun i j ↦ ¬ SameRayPos (seq i) (seq j)) ∧
          (∀ i, seq i ∈ Ω) ∧ ConicallyConverges seq r :=
  isExtremeRay_closedConeHull_aux ⟨trivialCut n, htriv⟩ h0 hpt hr

/-- **Extreme-ray characterization without `0 ∉ Ω`**: for any `Ω ⊆ EuclideanSpace ℝ (Fin m)` with
`closedConeHull Ω` pointed, every extreme ray `r` of `closedConeHull Ω` either lies in
`posRayHull Ω` or is the conical limit of an injective sequence of pairwise distinct nonzero rays
(`¬ SameRayPos`) in `Ω`. -/
theorem isExtremeRay_closedConeHull_or_conicallyConverges' {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin m))}
    (hpt : IsPointedCone (closedConeHull Ω))
    {r : EuclideanSpace ℝ (Fin m)} (hr : IsExtremeRay (closedConeHull Ω) r) :
    r ∈ posRayHull Ω ∨
      ∃ seq : ℕ → EuclideanSpace ℝ (Fin m),
        Function.Injective seq ∧ Pairwise (fun i j ↦ ¬ SameRayPos (seq i) (seq j)) ∧
          (∀ i, seq i ∈ Ω ∧ seq i ≠ 0) ∧ ConicallyConverges seq r := by
  have hpt' : IsPointedCone (closedConeHull (Ω \ {0})) := by
    rwa [closedConeHull_sdiff_zero]
  have hr' : IsExtremeRay (closedConeHull (Ω \ {0})) r := by
    rwa [closedConeHull_sdiff_zero]
  have h0' : (0 : EuclideanSpace ℝ (Fin m)) ∉ Ω \ {0} := fun h ↦ h.2 rfl
  rcases isExtremeRay_closedConeHull_or_conicallyConverges h0' hpt' hr' with
    ⟨t, s, ht, hs, rfl⟩ | ⟨seq, hinj, hpwise, hmem, hconv⟩
  · exact Or.inl ⟨t, s, ht, hs.1, rfl⟩
  · exact Or.inr ⟨seq, hinj, hpwise, fun i ↦ ⟨(hmem i).1, (hmem i).2⟩, hconv⟩

/-- **Krein–Milman pointed-cone generation**: if `C` is a closed pointed cone in
`EuclideanSpace ℝ (Fin m)` and `D` is any closed pointed cone containing every extreme ray of `C`,
then `C ≤ D`. -/
theorem closedConeHull_le_of_extremeRays_subset {m : ℕ}
    {C D : PointedCone ℝ (EuclideanSpace ℝ (Fin m))}
    (hC_closed : IsClosed (C : Set (EuclideanSpace ℝ (Fin m))))
    (hC_pt : IsPointedCone C)
    (hD_closed : IsClosed (D : Set (EuclideanSpace ℝ (Fin m))))
    (hext : ∀ r : EuclideanSpace ℝ (Fin m), IsExtremeRay C r → r ∈ D) :
    C ≤ D := by
  obtain ⟨h, hh⟩ := exists_strict_supporting_hyperplane_of_isPointedCone hC_closed hC_pt
  let B : Set (EuclideanSpace ℝ (Fin m)) :=
    {x : EuclideanSpace ℝ (Fin m) | ⟪h, x⟫_ℝ = 1} ∩ (C : Set (EuclideanSpace ℝ (Fin m)))
  have hB_closed : IsClosed B :=
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const).inter hC_closed
  have hB_conv : Convex ℝ B :=
    ((convex_singleton 1).linear_preimage (innerSL ℝ h).toLinearMap).inter C.convex
  have hB_compact : IsCompact B := by
    let S₁ : Set (EuclideanSpace ℝ (Fin m)) :=
      (C : Set (EuclideanSpace ℝ (Fin m))) ∩ Metric.sphere 0 1
    rcases S₁.eq_empty_or_nonempty with hS₁_empty | hS₁_ne
    · have hB_empty : B = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx1, hxC⟩
        rw [Set.mem_ofPred_eq] at hx1
        have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hm : ‖x‖⁻¹ • x ∈ S₁ :=
          ⟨C.smul_mem (inv_nonneg.mpr hpos.le) hxC,
            by simp [norm_smul, inv_mul_cancel₀ hpos.ne']⟩
        rw [hS₁_empty] at hm; exact hm
      rw [hB_empty]; exact isCompact_empty
    · have hS₁_compact : IsCompact S₁ := (isCompact_sphere 0 1).inter_left hC_closed
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
        hS₁_compact.exists_isMinOn hS₁_ne (innerSL ℝ h).continuous.continuousOn
      have hu₀_ne : u₀ ≠ 0 := by
        rintro rfl
        have hn : ‖(0 : EuclideanSpace ℝ (Fin m))‖ = 1 := by simpa using hu₀_mem.2
        norm_num at hn
      have hc_pos : 0 < ⟪h, u₀⟫_ℝ := hh u₀ hu₀_mem.1 hu₀_ne
      have hB_sub : B ⊆ Metric.closedBall 0 (⟪h, u₀⟫_ℝ)⁻¹ := by
        rintro x ⟨hx1, hxC⟩
        rw [Set.mem_ofPred_eq] at hx1
        have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hm : ‖x‖⁻¹ • x ∈ S₁ :=
          ⟨C.smul_mem (inv_nonneg.mpr hpos.le) hxC,
            by simp [norm_smul, inv_mul_cancel₀ hpos.ne']⟩
        have hle : ⟪h, u₀⟫_ℝ ≤ ⟪h, ‖x‖⁻¹ • x⟫_ℝ := hu₀_min hm
        rw [real_inner_smul_right, hx1, mul_one] at hle
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (le_inv_comm₀ hc_pos hpos).mp hle
      exact Metric.isCompact_of_isClosed_isBounded hB_closed
        (Metric.isBounded_closedBall.subset hB_sub)
  have hB_ext_sub : B.extremePoints ℝ ⊆ (D : Set (EuclideanSpace ℝ (Fin m))) := by
    intro e he
    have heB : e ∈ B := extremePoints_subset he
    have he1 : ⟪h, e⟫_ℝ = 1 := heB.1
    have he0 : e ≠ 0 := by rintro rfl; simp at he1
    apply hext e
    refine ⟨he0, PointedCone.IsFaceOf.of_mem_of_add_mem_left
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heB.2)) fun {x y} hxC hyC hxy ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; exact (ℝ ∙₊ e).zero_mem
    by_cases hy0 : y = 0
    · subst hy0; simpa using hxy
    have hx_pos : 0 < ⟪h, x⟫_ℝ := hh x hxC hx0
    have hy_pos : 0 < ⟪h, y⟫_ℝ := hh y hyC hy0
    obtain ⟨t, _, hte⟩ := PointedCone.mem_hull_singleton.mp hxy
    have ht_eq : t = ⟪h, x⟫_ℝ + ⟪h, y⟫_ℝ := by
      have h1 := congrArg (⟪h, ·⟫_ℝ) hte
      rw [real_inner_smul_right, he1, mul_one, inner_add_right] at h1
      exact h1
    have ht_pos : 0 < t := by linarith
    let x' : EuclideanSpace ℝ (Fin m) := (⟪h, x⟫_ℝ)⁻¹ • x
    let y' : EuclideanSpace ℝ (Fin m) := (⟪h, y⟫_ℝ)⁻¹ • y
    have hx'B : x' ∈ B := ⟨by
      dsimp only [x']
      rw [Set.mem_ofPred_eq, real_inner_smul_right, inv_mul_cancel₀ hx_pos.ne'],
      C.smul_mem (inv_nonneg.mpr hx_pos.le) hxC⟩
    have hy'B : y' ∈ B := ⟨by
      dsimp only [y']
      rw [Set.mem_ofPred_eq, real_inner_smul_right, inv_mul_cancel₀ hy_pos.ne'],
      C.smul_mem (inv_nonneg.mpr hy_pos.le) hyC⟩
    have hseg : e ∈ openSegment ℝ x' y' := by
      refine ⟨⟪h, x⟫_ℝ / t, ⟪h, y⟫_ℝ / t, div_pos hx_pos ht_pos, div_pos hy_pos ht_pos, ?_, ?_⟩
      · rw [← add_div, ← ht_eq, div_self ht_pos.ne']
      · dsimp only [x', y']
        rw [smul_smul, smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hx_pos.ne', one_div,
          div_mul_eq_mul_div, mul_inv_cancel₀ hy_pos.ne', one_div, ← smul_add, ← hte,
          inv_smul_smul₀ ht_pos.ne']
    have hx'_eq : x' = e := (mem_extremePoints_iff_left.mp he).2 x' hx'B y' hy'B hseg
    refine PointedCone.mem_hull_singleton.mpr ⟨⟪h, x⟫_ℝ, hx_pos.le, ?_⟩
    rw [← hx'_eq]; dsimp only [x']; rw [smul_inv_smul₀ hx_pos.ne']
  have hB_sub_D : B ⊆ (D : Set (EuclideanSpace ℝ (Fin m))) := by
    rw [← closure_convexHull_extremePoints hB_compact hB_conv]
    exact closure_minimal (convexHull_min hB_ext_sub D.convex) hD_closed
  intro x hxC
  by_cases hx0 : x = 0
  · subst hx0; exact D.zero_mem
  · have hx_pos : 0 < ⟪h, x⟫_ℝ := hh x hxC hx0
    have hx_slice : (⟪h, x⟫_ℝ)⁻¹ • x ∈ B := ⟨by
      rw [Set.mem_ofPred_eq, real_inner_smul_right, inv_mul_cancel₀ hx_pos.ne'],
      C.smul_mem (inv_nonneg.mpr hx_pos.le) hxC⟩
    have hm := D.smul_mem hx_pos.le (hB_sub_D hx_slice)
    rwa [smul_inv_smul₀ hx_pos.ne'] at hm

/-- Every closed pointed cone in `EuclideanSpace ℝ (Fin m)` equals the closed conical hull of its
extreme rays. -/
theorem eq_closedConeHull_extremeRays {m : ℕ}
    {C : PointedCone ℝ (EuclideanSpace ℝ (Fin m))}
    (hC_closed : IsClosed (C : Set (EuclideanSpace ℝ (Fin m))))
    (hC_pt : IsPointedCone C) :
    closedConeHull {r | IsExtremeRay C r} = C := by
  refine le_antisymm ?_
    (closedConeHull_le_of_extremeRays_subset hC_closed hC_pt
      (isClosed_closedConeHull _) fun _ hr ↦ subset_closedConeHull _ hr)
  rw [closedConeHull_le_iff hC_closed]
  exact fun r hr ↦ hr.2.le (PointedCone.subset_hull rfl)

end Papers.arxiv_2106_00295
