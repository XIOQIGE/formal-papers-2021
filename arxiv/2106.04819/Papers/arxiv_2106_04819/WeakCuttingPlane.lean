module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreenivas Gollapudi, Guru Guruganesh,
   Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, Jon Schneider, "Contextual
   Recommendations and Low-Regret Cutting-Plane Algorithms", arXiv:2106.04819 (v1),
   https://arxiv.org/abs/2106.04819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ApproximateGrunbaum
public import PaperLib.Geometry.Convex.CurvatureCentroid
public import PaperLib.Geometry.Convex.CurvaturePathDiscretization
public import PaperLib.Geometry.Convex.DifferenceBody
public import Papers.arxiv_2106_04819.CuttingPlaneGeometry
public import Papers.arxiv_2106_04819.Defs
public import Papers.arxiv_2106_04819.JohnEllipsoidRegret
public import Papers.arxiv_2106_04819.ShiftedCentroidRegret

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Curvature Path Discretization and Weak Cutting-Plane Regret (`thm:weak-cutting-plane`)

This module formalizes the John-position arc-length bound (`lem:pathlen`), the finite directional
discretization of the curvature path (`lem:curve-discretization`), and the `O(d^5 log^2 d)`
expected cutting-plane regret bound against any adaptive weak separation oracle
(`thm:weak-cutting-plane`, `list-contextual-selection.tex:31-109`) from Sreenivas Gollapudi,
Guru Guruganesh, Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, and Jon Schneider,
*Contextual Recommendations and Low-Regret Cutting-Plane Algorithms* (`arXiv:2106.04819v1`).

## Main declarations

- `Papers.arxiv_2106_04819.curvaturePath_john_length_bound`: John-position variation bound
  `≤ 4 * d ^ 3` along `Convex.curvaturePath K` (`lem:pathlen`).
- `Papers.arxiv_2106_04819.curvaturePath_discretization_interior`,
  `Papers.arxiv_2106_04819.curvaturePath_discretization`,
  `Papers.arxiv_2106_04819.curvaturePath_discretization_compact_convex`: finite directional
  discretizations of `Convex.curvaturePath K` (`lem:curve-discretization`).
- `Papers.arxiv_2106_04819.WeakCuttingPlaneSampleSpace`,
  `Papers.arxiv_2106_04819.curvaturePathDiscretizationInteriorSet`,
  `Papers.arxiv_2106_04819.curvaturePathCandidate`,
  `Papers.arxiv_2106_04819.weakCuttingPlaneRule`: randomized curvature-path cutting-plane
  algorithm and its trajectory invariants.
- `Papers.arxiv_2106_04819.weak_cutting_plane_regret`,
  `Papers.arxiv_2106_04819.weak_cutting_plane_regret_log_sq`: `O(d^5 log^2 d)` expected
  cutting-plane regret against adaptive weak separation oracles (`thm:weak-cutting-plane`).

## Source correspondence

- `list-contextual-selection.tex`:
  - `lem:pathlen` (`list-contextual-selection.tex:31-33`): `curvaturePath_john_length_bound`.
  - `lem:curve-discretization` (`list-contextual-selection.tex:51-54`):
    `curvaturePath_discretization_interior`, `curvaturePath_discretization`,
    `curvaturePath_discretization_compact_convex`.
  - `thm:weak-cutting-plane` (`list-contextual-selection.tex:82-109`):
    `WeakCuttingPlaneSampleSpace`, `curvaturePathDiscretizationInteriorSet`,
    `curvaturePathCandidate`, `weakCuttingPlaneRule`, `weak_cutting_plane_regret`,
    `weak_cutting_plane_regret_log_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_04819

open MeasureTheory Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace Topology

/-! ### 1. Curvature path variation and directional discretization (`lem:pathlen`,
    `lem:curve-discretization`) -/

section Discretization

/-- John-position variation bound for the curvature path (`lem:pathlen`,
`list-contextual-selection.tex:31-33`): for any full-dimensional convex body `K`, linear
equivalence `A`, and `q` satisfying `A '' K ⊆ q +ᵥ ((d : ℝ) • unitBall d)`, the variation of
`r ↦ A (Convex.curvaturePath K r)` over any nondecreasing partition `0 ≤ r 0 ≤ ... ≤ r m` is at
most `4 * d ^ 3`. -/
theorem curvaturePath_john_length_bound {d : ℕ} (_hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex.IsConvexBody K)
    {q : EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hK_sub : A '' K ⊆ q +ᵥ ((d : ℝ) • unitBall d))
    {m : ℕ} {r : Fin (m + 1) → ℝ} (hr0 : 0 ≤ r 0) (hr_mono : Monotone r) :
    ∑ j : Fin m,
      ‖A (Convex.curvaturePath K (r j.succ)) -
        A (Convex.curvaturePath K (r j.castSucc))‖ ≤ 4 * (d : ℝ) ^ 3 := by
  rw [smul_unitBall_eq_closedBall (Nat.cast_nonneg d)] at hK_sub
  have hK_sub' : A '' K ⊆ q +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
    simpa only [finrank_euclideanSpace_fin] using hK_sub
  simpa only [finrank_euclideanSpace_fin] using
    Convex.curvaturePath_john_variation_le hK hK_sub' hr0 hr_mono

/-- Interior directional discretization of the curvature path (`lem:curve-discretization`,
`list-contextual-selection.tex:51-54`): for any convex body `K` (`1 ≤ d`) and parameter `1 ≤ k`,
there exists a finite set `D ⊆ interior K` of cardinality at most `k + 1` approximating every
point `Convex.curvaturePath K r` (`r ≥ 0`) within `(4 * d ^ 3 / k) * Convex.width K u` along
every unit vector `u ∈ unitSphere d`. -/
theorem curvaturePath_discretization_interior {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex.IsConvexBody K)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : Finset (EuclideanSpace ℝ (Fin d)),
      D.card ≤ k + 1 ∧ (D : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K ∧
      ∀ r : ℝ, 0 ≤ r → ∃ p ∈ D, ∀ u : EuclideanSpace ℝ (Fin d), u ∈ unitSphere d →
        |⟪Convex.curvaturePath K r - p, u⟫_ℝ| ≤
          (4 * (d : ℝ) ^ 3 / (k : ℝ)) * Convex.width K u := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin hd
  obtain ⟨q, A, _, hq_sub, hK_sub⟩ := johns_theorem hd hK
  rw [unitBall_def] at hq_sub
  rw [smul_unitBall_eq_closedBall (Nat.cast_nonneg d)] at hK_sub
  have hK_sub' : A '' K ⊆ q +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) := by
    simpa only [finrank_euclideanSpace_fin] using hK_sub
  obtain ⟨D, hcard, hsub, happrox⟩ :=
    Convex.exists_curvaturePath_discretization_interior hK hq_sub hK_sub' hk
  refine ⟨D, hcard, hsub, fun r hr ↦ ?_⟩
  obtain ⟨p, hpD, hp⟩ := happrox r hr
  refine ⟨p, hpD, fun u hu ↦ ?_⟩
  simpa only [finrank_euclideanSpace_fin, Convex.width_def] using
    hp u (mem_unitSphere_iff.mp hu)

/-- Directional discretization of the curvature path inside `K` (`lem:curve-discretization`,
`list-contextual-selection.tex:51-54`). -/
theorem curvaturePath_discretization {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex.IsConvexBody K)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : Finset (EuclideanSpace ℝ (Fin d)),
      D.card ≤ k + 1 ∧ (D : Set (EuclideanSpace ℝ (Fin d))) ⊆ K ∧
      ∀ r : ℝ, 0 ≤ r → ∃ p ∈ D, ∀ u : EuclideanSpace ℝ (Fin d), u ∈ unitSphere d →
        |⟪Convex.curvaturePath K r - p, u⟫_ℝ| ≤
          (4 * (d : ℝ) ^ 3 / (k : ℝ)) * Convex.width K u := by
  obtain ⟨D, hcard, hsub, happrox⟩ := curvaturePath_discretization_interior hd hK hk
  exact ⟨D, hcard, hsub.trans interior_subset, happrox⟩

/-- General compact-convex directional discretization of the curvature path at positive radii
`r > 0` (`lem:curve-discretization`, `list-contextual-selection.tex:51-54`). -/
theorem curvaturePath_discretization_compact_convex {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hKc : Convex ℝ K) (hKcp : IsCompact K)
    (hKne : K.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    ∃ D : Finset (EuclideanSpace ℝ (Fin d)),
      D.card ≤ k + 1 ∧ (D : Set (EuclideanSpace ℝ (Fin d))) ⊆ K ∧
      ∀ r : ℝ, 0 < r → ∃ p ∈ D, ∀ u : EuclideanSpace ℝ (Fin d), u ∈ unitSphere d →
        |⟪Convex.curvaturePath K r - p, u⟫_ℝ| ≤
          (4 * (d : ℝ) ^ 3 / (k : ℝ)) * Convex.width K u := by
  obtain ⟨D, hcard, hsub, happrox⟩ :=
    Convex.exists_curvaturePath_discretization_of_compact_convex hKc hKcp hKne hk
  refine ⟨D, hcard, hsub, fun r hr ↦ ?_⟩
  obtain ⟨p, hpD, hp⟩ := happrox r hr
  refine ⟨p, hpD, fun u hu ↦ ?_⟩
  simpa only [finrank_euclideanSpace_fin, Convex.width_def] using
    hp u (mem_unitSphere_iff.mp hu)

end Discretization

/-! ### 2. Weak cutting-plane algorithm and trajectory invariants -/

section WeakAlgorithm

/-- Sample space `Fin T → Fin (192 * d ^ 4 + 1)` of uniform candidate selections across rounds. -/
abbrev WeakCuttingPlaneSampleSpace (d T : ℕ) : Type := Fin T → Fin (192 * d ^ 4 + 1)

/-- Canonical interior discretization `D ⊆ interior K` of cardinality `≤ 192 * d ^ 4 + 1`
approximating the curvature path within `width K u / (48 * d)`. -/
noncomputable def curvaturePathDiscretizationInteriorSet (d : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d))) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : 1 ≤ d ∧ Convex.IsConvexBody K then
    Classical.choose (curvaturePath_discretization_interior h.1 h.2
      (show 1 ≤ 192 * d ^ 4 by have h1 : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d h.1; omega))
  else {0}

/-- `curvaturePathDiscretizationInteriorSet d K` is always nonempty. -/
theorem curvaturePathDiscretizationInteriorSet_nonempty (d : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    (curvaturePathDiscretizationInteriorSet d K).Nonempty := by
  classical
  dsimp only [curvaturePathDiscretizationInteriorSet]
  split_ifs with h
  · have hk : 1 ≤ 192 * d ^ 4 := by have h1 : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d h.1; omega
    obtain ⟨p, hp, _⟩ := (Classical.choose_spec
      (curvaturePath_discretization_interior h.1 h.2 hk)).2.2 0 le_rfl
    exact ⟨p, hp⟩
  · exact Finset.singleton_nonempty 0

/-- `curvaturePathDiscretizationInteriorSet d K` has cardinality at most `192 * d ^ 4 + 1`. -/
theorem card_curvaturePathDiscretizationInteriorSet_le (d : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d))) :
    (curvaturePathDiscretizationInteriorSet d K).card ≤ 192 * d ^ 4 + 1 := by
  classical
  dsimp only [curvaturePathDiscretizationInteriorSet]
  split_ifs with h
  · have hk : 1 ≤ 192 * d ^ 4 := by have h1 : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d h.1; omega
    exact (Classical.choose_spec (curvaturePath_discretization_interior h.1 h.2 hk)).1
  · simp

/-- When `1 ≤ d` and `Convex.IsConvexBody K`, every point of
`curvaturePathDiscretizationInteriorSet d K` lies in `interior K`. -/
theorem curvaturePathDiscretizationInteriorSet_subset_interior {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex.IsConvexBody K) :
    (curvaturePathDiscretizationInteriorSet d K : Set (EuclideanSpace ℝ (Fin d))) ⊆
      interior K := by
  classical
  have h : 1 ≤ d ∧ Convex.IsConvexBody K := ⟨hd, hK⟩
  have hk : 1 ≤ 192 * d ^ 4 := by have h1 : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d hd; omega
  dsimp only [curvaturePathDiscretizationInteriorSet]
  rw [dite_eq_left h]
  exact (Classical.choose_spec (curvaturePath_discretization_interior h.1 h.2 hk)).2.1

/-- Approximation guarantee for `curvaturePathDiscretizationInteriorSet d K`: for every `r ≥ 0`,
some point in the discretization lies within `Convex.width K u / (48 * d)` of
`Convex.curvaturePath K r` along every unit vector `u ∈ unitSphere d`. -/
theorem curvaturePathDiscretizationInteriorSet_approx {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex.IsConvexBody K)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ p ∈ curvaturePathDiscretizationInteriorSet d K,
      ∀ u : EuclideanSpace ℝ (Fin d), u ∈ unitSphere d →
        |⟪Convex.curvaturePath K r - p, u⟫_ℝ| ≤ Convex.width K u / (48 * (d : ℝ)) := by
  classical
  have h : 1 ≤ d ∧ Convex.IsConvexBody K := ⟨hd, hK⟩
  have hk : 1 ≤ 192 * d ^ 4 := by have h1 : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d hd; omega
  dsimp only [curvaturePathDiscretizationInteriorSet]
  rw [dite_eq_left h]
  obtain ⟨p, hpD, hp⟩ := (Classical.choose_spec
    (curvaturePath_discretization_interior h.1 h.2 hk)).2.2 r hr
  refine ⟨p, hpD, fun u hu ↦ ?_⟩
  have hle := hp u hu
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcoef : 4 * (d : ℝ) ^ 3 / ((192 * d ^ 4 : ℕ) : ℝ) = 1 / (48 * (d : ℝ)) := by
    push_cast; field_simp [hd_ne]; ring
  rw [hcoef, one_div_mul_eq_div] at hle
  exact hle

/-- Surjective candidate map from `Fin (192 * d ^ 4 + 1)` onto
`curvaturePathDiscretizationInteriorSet d K`. -/
noncomputable def curvaturePathCandidate (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    (c : Fin (192 * d ^ 4 + 1)) : EuclideanSpace ℝ (Fin d) := by
  classical
  let D := curvaturePathDiscretizationInteriorSet d K
  have hpos : 0 < D.card :=
    Finset.card_pos.mpr (curvaturePathDiscretizationInteriorSet_nonempty d K)
  exact ((Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
    ⟨c.1 % D.card, Nat.mod_lt c.1 hpos⟩).1

/-- Every image point of `curvaturePathCandidate d K` belongs to
`curvaturePathDiscretizationInteriorSet d K`. -/
theorem curvaturePathCandidate_mem_discretization (d : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin d))) (c : Fin (192 * d ^ 4 + 1)) :
    curvaturePathCandidate d K c ∈ curvaturePathDiscretizationInteriorSet d K := by
  classical
  dsimp only [curvaturePathCandidate]
  exact Subtype.coe_prop _

/-- When `1 ≤ d` and `Convex.IsConvexBody K`, every `curvaturePathCandidate d K c` lies in
`interior K`. -/
theorem curvaturePathCandidate_mem_interior {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex.IsConvexBody K)
    (c : Fin (192 * d ^ 4 + 1)) :
    curvaturePathCandidate d K c ∈ interior K :=
  curvaturePathDiscretizationInteriorSet_subset_interior hd hK
    (curvaturePathCandidate_mem_discretization d K c)

/-- Surjectivity of `curvaturePathCandidate d K` onto
`curvaturePathDiscretizationInteriorSet d K`. -/
theorem curvaturePathCandidate_surj (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ curvaturePathDiscretizationInteriorSet d K) :
    ∃ c : Fin (192 * d ^ 4 + 1), curvaturePathCandidate d K c = p := by
  classical
  let D := curvaturePathDiscretizationInteriorSet d K
  have hcard : D.card ≤ 192 * d ^ 4 + 1 := card_curvaturePathDiscretizationInteriorSet_le d K
  have hpos : 0 < D.card :=
    Finset.card_pos.mpr (curvaturePathDiscretizationInteriorSet_nonempty d K)
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe D)
  let i : Fin D.card := e ⟨p, hp⟩
  refine ⟨⟨i.1, lt_of_lt_of_le i.2 hcard⟩, ?_⟩
  dsimp only [curvaturePathCandidate]
  have hidx : (⟨i.1 % D.card, Nat.mod_lt i.1 hpos⟩ : Fin D.card) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.2)
  have heq : e.symm ⟨i.1 % D.card, Nat.mod_lt i.1 hpos⟩ = ⟨p, hp⟩ := by
    rw [hidx]; exact e.symm_apply_apply ⟨p, hp⟩
  exact congrArg Subtype.val heq

/-- Randomized cutting-plane query rule choosing candidate `ω ⟨hist.length, h⟩` from
`curvaturePathDiscretizationInteriorSet d (historyKnowledgeSet hist)`. -/
noncomputable def weakCuttingPlaneRule (d T : ℕ) (ω : WeakCuttingPlaneSampleSpace d T)
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  @dite _ (hist.length < T ∧ Convex.IsConvexBody (historyKnowledgeSet hist))
    (Classical.propDecidable _)
    (fun h ↦ curvaturePathCandidate d (historyKnowledgeSet hist) (ω ⟨hist.length, h.1⟩))
    (fun _ ↦ 0)

theorem weakCuttingPlaneRule_def (d T : ℕ) (ω : WeakCuttingPlaneSampleSpace d T)
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    weakCuttingPlaneRule d T ω hist =
      @dite _ (hist.length < T ∧ Convex.IsConvexBody (historyKnowledgeSet hist))
        (Classical.propDecidable _)
        (fun h ↦ curvaturePathCandidate d (historyKnowledgeSet hist) (ω ⟨hist.length, h.1⟩))
        (fun _ ↦ 0) := by
  rfl

/-- Evaluation of `weakCuttingPlaneRule` when `hist.length < T` and
`Convex.IsConvexBody (historyKnowledgeSet hist)`. -/
theorem weakCuttingPlaneRule_eq_candidate {d T : ℕ} (ω : WeakCuttingPlaneSampleSpace d T)
    {hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (ht : hist.length < T) (hK : Convex.IsConvexBody (historyKnowledgeSet hist)) :
    weakCuttingPlaneRule d T ω hist =
      curvaturePathCandidate d (historyKnowledgeSet hist) (ω ⟨hist.length, ht⟩) := by
  rw [weakCuttingPlaneRule_def, dite_eq_left ⟨ht, hK⟩]

/-- Intersecting a full-dimensional convex body `K` with a closed halfspace passing through an
interior point `p ∈ interior K` along a unit normal `v ∈ unitSphere d` preserves
`Convex.IsConvexBody`. -/
theorem isConvexBody_inter_halfspaceCut_of_mem_interior {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex.IsConvexBody K)
    {p v : EuclideanSpace ℝ (Fin d)} (hp : p ∈ interior K) (hv : v ∈ unitSphere d) :
    Convex.IsConvexBody (K ∩ halfspaceCut p v) := by
  refine ⟨hK.convex.inter (convex_halfspaceCut p v),
    hK.isCompact.inter_right (isClosed_halfspaceCut p v), ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hv_norm : ‖v‖ = 1 := mem_unitSphere_iff.mp hv
  let q : EuclideanSpace ℝ (Fin d) := p + (ε / 2) • v
  have hε2 : 0 < ε / 2 := half_pos hε
  refine ⟨q, mem_interior.mpr ⟨Metric.ball q (ε / 2), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hε2⟩⟩
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  refine ⟨interior_subset (hball ?_), ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hqp : ‖q - p‖ = ε / 2 := by
      dsimp only [q]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε2.le, hv_norm, mul_one]
    calc ‖x - p‖ = ‖(x - q) + (q - p)‖ := by congr 1; abel
      _ ≤ ‖x - q‖ + ‖q - p‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hx hqp.le
      _ = ε := add_halves ε
  · rw [mem_halfspaceCut_iff]
    have hsplit : x - p = (x - q) + (ε / 2) • v := by dsimp only [q]; abel
    have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
    have habs : |⟪x - q, v⟫_ℝ| < ε / 2 :=
      (abs_real_inner_le_norm _ _).trans_lt (by simpa [hv_norm] using hx)
    rw [hsplit, inner_add_left, real_inner_smul_left, hvv, mul_one]
    linarith [(abs_lt.mp habs).1]

/-- Trajectory invariants for `weakCuttingPlaneRule d T` against any adaptive weak separation
oracle (`∀ hist, u hist ∈ unitSphere d`). -/
theorem weakCuttingPlaneRule_trajectory_properties {d T : ℕ} (hd : 1 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    (u : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hu : ∀ hist, u hist ∈ unitSphere d)
    (ω : WeakCuttingPlaneSampleSpace d T) {t : ℕ} (ht : t ≤ T) :
    let oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun hist p ↦ weakOracleResponse wStar (u hist) p
    let H := cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle t
    let K := historyKnowledgeSet H
    H.length = t ∧ Convex.IsConvexBody K ∧ wStar ∈ K ∧ K ⊆ unitBall d := by
  intro oracle
  induction t with
  | zero =>
    dsimp only
    rw [cuttingPlaneHistory_zero, historyKnowledgeSet_nil]
    exact ⟨rfl, isConvexBody_unitBall d, hwStar, Subset.rfl⟩
  | succ t ih =>
    obtain ⟨hlen, hbody, hw, hsub⟩ := ih (Nat.le_of_lt ht)
    have hlt : t < T := ht
    let H_t := cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle t
    let K_t := historyKnowledgeSet H_t
    let p_t := weakCuttingPlaneRule d T ω H_t
    let v_t := oracle H_t p_t
    have hlen' : H_t.length < T := hlen.symm ▸ hlt
    have hp_eq : p_t = curvaturePathCandidate d K_t (ω ⟨H_t.length, hlen'⟩) :=
      weakCuttingPlaneRule_eq_candidate ω hlen' hbody
    have hp_int : p_t ∈ interior K_t := hp_eq ▸ curvaturePathCandidate_mem_interior hd hbody _
    have hv_sph : v_t ∈ unitSphere d := weakOracleResponse_mem_sphere (hu H_t)
    have hv_in : 0 ≤ ⟪wStar - p_t, v_t⟫_ℝ := weakOracleResponse_nonneg_inner wStar (u H_t) p_t
    have hH_succ : cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle (t + 1) =
        H_t ++ [(p_t, v_t)] := cuttingPlaneHistory_succ _ _ t
    have hK_succ : historyKnowledgeSet (H_t ++ [(p_t, v_t)]) = K_t ∩ halfspaceCut p_t v_t :=
      historyKnowledgeSet_append_singleton H_t p_t v_t
    dsimp only
    rw [hH_succ, hK_succ]
    refine ⟨?_, isConvexBody_inter_halfspaceCut_of_mem_interior hbody hp_int hv_sph,
      ⟨hw, mem_halfspaceCut_iff.mpr hv_in⟩, inter_subset_left.trans hsub⟩
    dsimp only [H_t]
    rw [List.length_append, List.length_singleton, hlen]

/-- At every round `t < T`, the query point chosen by `weakCuttingPlaneRule d T ω` lies in the
interior of the current knowledge set (and hence in `unitBall d`). -/
theorem weakCuttingPlaneRule_query_mem_interior {d T : ℕ} (hd : 1 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    (u : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hu : ∀ hist, u hist ∈ unitSphere d)
    (ω : WeakCuttingPlaneSampleSpace d T) {t : ℕ} (ht : t < T) :
    let oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun hist p ↦ weakOracleResponse wStar (u hist) p
    cuttingPlaneQuery (weakCuttingPlaneRule d T ω) oracle t ∈
      interior (historyKnowledgeSet
        (cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle t)) := by
  intro oracle
  obtain ⟨hlen, hbody, _, _⟩ := weakCuttingPlaneRule_trajectory_properties hd hwStar u hu ω ht.le
  rw [cuttingPlaneQuery_def, weakCuttingPlaneRule_eq_candidate ω (hlen.symm ▸ ht) hbody]
  exact curvaturePathCandidate_mem_interior hd hbody _

end WeakAlgorithm

/-! ### 3. `O(d^5 log^2 d)` expected regret against weak separation oracles
    (`thm:weak-cutting-plane`) -/

section WeakRegret

private lemma cuttingPlaneHistory_length {d : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (s : ℕ) : (cuttingPlaneHistory alg oracle s).length = s := by
  induction s with
  | zero => simp
  | succ s ih => rw [cuttingPlaneHistory_succ, List.length_append, ih]; simp

private lemma cuttingPlaneHistory_weakRule_update_eq {d T : ℕ}
    (oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : WeakCuttingPlaneSampleSpace d T) {t : ℕ} (ht : t < T)
    (c' : Fin (192 * d ^ 4 + 1)) {s : ℕ} (hs : s ≤ t) :
    cuttingPlaneHistory (weakCuttingPlaneRule d T (Function.update ω ⟨t, ht⟩ c')) oracle s =
      cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs_lt : s < t := hs
    have hprev := ih hs_lt.le
    rw [cuttingPlaneHistory_succ, cuttingPlaneHistory_succ, hprev]
    have hlen : (cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle s).length = s :=
      cuttingPlaneHistory_length _ _ s
    have hrule : weakCuttingPlaneRule d T (Function.update ω ⟨t, ht⟩ c')
        (cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle s) =
        weakCuttingPlaneRule d T ω
          (cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle s) := by
      rw [weakCuttingPlaneRule_def, weakCuttingPlaneRule_def]
      split_ifs with hcond
      · have hne : (⟨(cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle s).length,
            hcond.1⟩ : Fin T) ≠ ⟨t, ht⟩ := by
          intro heq
          have hv : (⟨(cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle s).length,
              hcond.1⟩ : Fin T).val = (⟨t, ht⟩ : Fin T).val := congrArg Fin.val heq
          dsimp only at hv
          omega
        rw [Function.update_of_ne hne]
      · rfl
    rw [hrule]

private lemma near_centroid_volume_reduction_weak_oracle {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex.IsConvexBody K)
    (wStar : EuclideanSpace ℝ (Fin d)) {u p : EuclideanSpace ℝ (Fin d)} (hu : u ∈ unitSphere d)
    {r : ℝ} (hr : 0 < r) (hr_le : r ≤ Convex.width K u / (48 * (d : ℝ)))
    (hp_approx : |⟪Convex.curvaturePath K r - p, u⟫_ℝ| ≤ Convex.width K u / (48 * (d : ℝ))) :
    volume.real ((K ∩ halfspaceCut p (weakOracleResponse wStar u p)) + r • unitBall d) ≤
      (9 / 10 : ℝ) * volume.real (K + r • unitBall d) := by
  set v := weakOracleResponse wStar u p
  have hv_cases : v = u ∨ v = -u := by
    dsimp only [v]; rw [weakOracleResponse_def]; split_ifs <;> [left; right] <;> rfl
  have hv_sph : v ∈ unitSphere d := weakOracleResponse_mem_sphere hu
  have hw_eq : Convex.width K v = Convex.width K u := by
    rcases hv_cases with hvu | hvu <;> rw [hvu]
    exact Convex.width_neg_right K u
  have hw_nn : 0 ≤ Convex.width K v :=
    (hK.width_pos_of_norm_eq_one (mem_unitSphere_iff.mp hv_sph)).le
  have he3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hden_le : 16 * Real.exp 1 * (d : ℝ) ≤ 48 * (d : ℝ) := by
    have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith
  have hden_pos : (0 : ℝ) < 16 * Real.exp 1 * (d : ℝ) := by positivity
  have hr_le' : r ≤ Convex.width K v / (16 * Real.exp 1 * (d : ℝ)) := by
    rw [hw_eq]
    exact hr_le.trans (div_le_div_of_nonneg_left (hw_eq ▸ hw_nn) hden_pos hden_le)
  let c : EuclideanSpace ℝ (Fin d) := Convex.centroid (K + r • unitBall d)
  have hc_eq : c = Convex.curvaturePath K r := by
    dsimp only [c]; rw [Convex.curvaturePath_def, unitBall_def]
  let b : ℝ := ⟪c - p, v⟫_ℝ
  have hb_abs : |b| = |⟪Convex.curvaturePath K r - p, u⟫_ℝ| := by
    dsimp only [b]; rw [hc_eq]
    rcases hv_cases with hvu | hvu <;> rw [hvu]
    rw [inner_neg_right, abs_neg]
  have hb_le' : |b| ≤ Convex.width K v / (16 * Real.exp 1 * (d : ℝ)) := by
    rw [hb_abs, hw_eq]
    exact hp_approx.trans (div_le_div_of_nonneg_left (hw_eq ▸ hw_nn) hden_pos hden_le)
  have hset_eq : K ∩ halfspaceCut p v = K ∩ {x | -b ≤ ⟪v, x - c⟫_ℝ} := by
    ext x
    simp only [mem_inter_iff, mem_halfspaceCut_iff, mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    have hident : ⟪v, x - c⟫_ℝ + b = ⟪x - p, v⟫_ℝ := by
      dsimp only [b]
      rw [real_inner_comm (x - c) v, ← inner_add_left, show (x - c) + (c - p) = x - p by abel]
    constructor <;> intro h <;> linarith
  rw [hset_eq]
  exact near_centroid_volume_reduction hd hK hv_sph b hr.le hr_le' hb_le'

private lemma width_pos_and_le_two {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex.IsConvexBody K) (hK_sub : K ⊆ unitBall d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ unitSphere d) :
    0 < Convex.width K u ∧ Convex.width K u ≤ 2 := by
  have hu_norm : ‖u‖ = 1 := mem_unitSphere_iff.mp hu
  refine ⟨hK.width_pos_of_norm_eq_one hu_norm, ?_⟩
  rw [Convex.width_def]
  have habs : ∀ x ∈ K, |⟪u, x⟫_ℝ| ≤ 1 := fun x hx ↦ by
    have hx1 : ‖x‖ ≤ 1 := mem_unitBall_iff.mp (hK_sub hx)
    calc |⟪u, x⟫_ℝ| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm u x
      _ = ‖x‖ := by rw [hu_norm, one_mul]
      _ ≤ 1 := hx1
  have hsup : sSup ((fun x ↦ ⟪u, x⟫_ℝ) '' K) ≤ 1 :=
    csSup_le (hK.nonempty.image _) fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ (abs_le.mp (habs x hx)).2
  have hinf : (-1 : ℝ) ≤ sInf ((fun x ↦ ⟪u, x⟫_ℝ) '' K) :=
    le_csInf (hK.nonempty.image _) fun _ ⟨x, hx, hxeq⟩ ↦ hxeq ▸ (abs_le.mp (habs x hx)).1
  linarith

private lemma inner_le_width_weak {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : Convex.IsConvexBody K) {wStar u p : EuclideanSpace ℝ (Fin d)}
    (hwK : wStar ∈ K) (hpK : p ∈ K) :
    ⟪wStar - p, weakOracleResponse wStar u p⟫_ℝ ≤ Convex.width K u := by
  set v := weakOracleResponse wStar u p
  have hv_cases : v = u ∨ v = -u := by
    dsimp only [v]; rw [weakOracleResponse_def]; split_ifs <;> [left; right] <;> rfl
  have hw_eq : Convex.width K v = Convex.width K u := by
    rcases hv_cases with hvu | hvu <;> rw [hvu]
    exact Convex.width_neg_right K u
  rw [← hw_eq, inner_sub_left, real_inner_comm v wStar, real_inner_comm v p]
  exact Convex.inner_sub_inner_le_width hK.isBounded hwK hpK v

private lemma bucket_cover (M : ℕ) {x : ℝ} (hx1 : x < 1) :
    (∃ i ∈ Finset.range M, (1 / 2 : ℝ) ^ (i + 1) ≤ x ∧ x < (1 / 2 : ℝ) ^ i) ∨
      x < (1 / 2 : ℝ) ^ M := by
  induction M with
  | zero => exact Or.inr (by simpa using hx1)
  | succ M ih =>
    rcases ih with ⟨i, hi, hlo, hhi⟩ | hlt
    · exact Or.inl ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), hlo, hhi⟩
    · rcases le_or_gt ((1 / 2 : ℝ) ^ (M + 1)) x with hle | hgt
      · exact Or.inl ⟨M, Finset.mem_range.mpr (Nat.lt_succ_self M), hle, hlt⟩
      · exact Or.inr hgt

private lemma potential_telescoping_bound {d T : ℕ} {K : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d)} (hK0 : K 0 = unitBall d)
    (hK_anti : ∀ t < T, K (t + 1) ⊆ K t) (hK_body : ∀ t ≤ T, Convex.IsConvexBody (K t))
    (hwStar : wStar ∈ K T) (i : ℕ) :
    let r : ℝ := (1 / 2 : ℝ) ^ (i + 1)
    let Φ : ℕ → ℝ := fun t ↦ volume.real (K t + r • unitBall d)
    (∀ t ≤ T, 0 < Φ t) ∧
    (∀ t < T, Φ (t + 1) ≤ Φ t) ∧
    ∑ t ∈ Finset.range T, (Real.log (Φ t) - Real.log (Φ (t + 1))) ≤
      (d : ℝ) * ((i : ℝ) + 2) * Real.log 2 := by
  intro r Φ
  have hr_pos : 0 < r := by positivity
  have hr_le_one : r ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hbody_add : ∀ t ≤ T, Convex.IsConvexBody (K t + r • unitBall d) := fun t ht ↦
    (hK_body t ht).add ((isConvexBody_unitBall d).smul hr_pos.ne')
  have hΦ_pos : ∀ t ≤ T, 0 < Φ t := fun t ht ↦ (hbody_add t ht).volumeReal_pos
  have hΦ_mono : ∀ t < T, Φ (t + 1) ≤ Φ t := fun t ht ↦
    ENNReal.toReal_mono (hbody_add t ht.le).volume_ne_top
      (measure_mono (add_subset_add_right (hK_anti t ht)))
  refine ⟨hΦ_pos, hΦ_mono, ?_⟩
  rw [Finset.sum_range_sub' (fun t ↦ Real.log (Φ t)) T]
  have hΦ0_pos : 0 < Φ 0 := hΦ_pos 0 (Nat.zero_le T)
  have hΦT_pos : 0 < Φ T := hΦ_pos T le_rfl
  have hvol_B_pos : 0 < volume.real (unitBall d) := (isConvexBody_unitBall d).volumeReal_pos
  have hΦ_low : r ^ d * volume.real (unitBall d) ≤ Φ T := by
    have hsub : wStar +ᵥ (r • unitBall d) ⊆ K T + r • unitBall d := by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨wStar, hwStar, z, hz, by simp⟩
    have hle := ENNReal.toReal_mono (hbody_add T le_rfl).volume_ne_top (measure_mono hsub)
    rw [← measureReal_def, ← measureReal_def, measureReal_def, measure_vadd, ← measureReal_def,
      Convex.volumeReal_smul_nonneg hr_pos.le, finrank_euclideanSpace_fin] at hle
    exact hle
  have hΦ_high : Φ 0 ≤ (2 : ℝ) ^ d * volume.real (unitBall d) := by
    have hsub : K 0 + r • unitBall d ⊆ (2 : ℝ) • unitBall d := by
      rw [hK0, smul_unitBall_eq_closedBall (by norm_num : (0 : ℝ) ≤ 2)]
      rintro _ ⟨x, hx, _, ⟨z, hz, rfl⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hx1 : ‖x‖ ≤ 1 := mem_unitBall_iff.mp hx
      have hz1 : ‖z‖ ≤ 1 := mem_unitBall_iff.mp hz
      have hnorm : ‖x + r • z‖ ≤ ‖x‖ + r * ‖z‖ :=
        (norm_add_le x (r • z)).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hr_pos.le])
      nlinarith
    have hcomp2 : IsCompact ((2 : ℝ) • unitBall d) := (isCompact_unitBall d).smul (2 : ℝ)
    have hle := ENNReal.toReal_mono (hcomp2.measure_lt_top (μ := volume)).ne (measure_mono hsub)
    rw [← measureReal_def, ← measureReal_def,
      Convex.volumeReal_smul_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      finrank_euclideanSpace_fin] at hle
    exact hle
  have hdiv_le : Φ 0 / Φ T ≤ (2 : ℝ) ^ (d * (i + 2)) := by
    rw [div_le_iff₀ hΦT_pos]
    have h2r : (2 : ℝ) ^ d = (2 : ℝ) ^ (d * (i + 2)) * r ^ d := by
      have hexp : d * (i + 1) + d = d * (i + 2) := by ring
      dsimp [r]
      rw [one_div, ← pow_mul, mul_comm (i + 1) d, inv_pow, ← hexp, pow_add, mul_assoc,
        mul_comm ((2 : ℝ) ^ d) ((2 : ℝ) ^ (d * (i + 1)))⁻¹,
        ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    calc Φ 0 ≤ (2 : ℝ) ^ d * volume.real (unitBall d) := hΦ_high
      _ = (2 : ℝ) ^ (d * (i + 2)) * (r ^ d * volume.real (unitBall d)) := by rw [h2r]; ring
      _ ≤ (2 : ℝ) ^ (d * (i + 2)) * Φ T := mul_le_mul_of_nonneg_left hΦ_low (by positivity)
  have hlog_le : Real.log (Φ 0 / Φ T) ≤ Real.log ((2 : ℝ) ^ (d * (i + 2))) :=
    Real.log_le_log (div_pos hΦ0_pos hΦT_pos) hdiv_le
  rw [Real.log_div hΦ0_pos.ne' hΦT_pos.ne', Real.log_pow] at hlog_le
  simpa [Nat.cast_mul, Nat.cast_add, mul_assoc] using hlog_le

private lemma sum_two_mul_add_two_range (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 : ℝ) * ((i : ℝ) + 2) = (n : ℝ) * ((n : ℝ) + 3) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_half_pow_le_two (k : ℕ) : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h]; linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ k by positivity]

private lemma sum_add_two_mul_half_pow_le_six (k : ℕ) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j ≤ 6 := by
  have h : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j =
      6 - ((m : ℝ) + 4) * (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => simp; norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  cases k with
  | zero => simp
  | succ m => rw [h m]; linarith [show (0 : ℝ) ≤ ((m : ℝ) + 4) * (1 / 2 : ℝ) ^ m by positivity]

private lemma log_ten_ninths_ge_one_tenth : (1 / 10 : ℝ) ≤ Real.log (10 / 9) := by
  have h := Real.add_one_le_exp (-(1 / 10 : ℝ))
  have h910 : -(1 / 10 : ℝ) + 1 = 9 / 10 := by norm_num
  rw [h910, Real.exp_neg] at h
  have hexp : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h
    norm_num at h
    exact h
  exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp

private lemma ico_tail_sum_bound {d L M : ℕ} (hdL : (d : ℝ) ≤ (2 : ℝ) ^ L / 2 ^ 5) :
    48 * (d : ℝ) * ∑ i ∈ Finset.Ico L M, ((i : ℝ) + 2) * (1 / 2 : ℝ) ^ i ≤
      3 * (L : ℝ) + 9 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hdecomp : ∑ j ∈ Finset.range (M - L), (((L + j : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ (L + j) =
      (1 / 2 : ℝ) ^ L * ((L : ℝ) * ∑ j ∈ Finset.range (M - L), (1 / 2 : ℝ) ^ j +
        ∑ j ∈ Finset.range (M - L), ((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; rw [pow_add]; ring
  rw [hdecomp]
  have h1 := sum_half_pow_le_two (M - L)
  have h2 := sum_add_two_mul_half_pow_le_six (M - L)
  have hinner : (L : ℝ) * ∑ j ∈ Finset.range (M - L), (1 / 2 : ℝ) ^ j +
      ∑ j ∈ Finset.range (M - L), ((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j ≤ 2 * (L : ℝ) + 6 := by
    nlinarith [show (0 : ℝ) ≤ L from Nat.cast_nonneg L]
  have hscale : 48 * (d : ℝ) * (1 / 2 : ℝ) ^ L ≤ 3 / 2 := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    calc 48 * (d : ℝ) / (2 : ℝ) ^ L ≤ 48 * ((2 : ℝ) ^ L / 2 ^ 5) / (2 : ℝ) ^ L := by gcongr
      _ = 3 / 2 := by field_simp [hpow_pos.ne']; norm_num
  have hmul : 48 * (d : ℝ) * ((1 / 2 : ℝ) ^ L * ((L : ℝ) *
      ∑ j ∈ Finset.range (M - L), (1 / 2 : ℝ) ^ j +
      ∑ j ∈ Finset.range (M - L), ((j : ℝ) + 2) * (1 / 2 : ℝ) ^ j)) ≤
      (3 / 2 : ℝ) * (2 * (L : ℝ) + 6) := by
    calc 48 * (d : ℝ) * ((1 / 2 : ℝ) ^ L * _)
        = (48 * (d : ℝ) * (1 / 2 : ℝ) ^ L) * _ := by ring
      _ ≤ (3 / 2 : ℝ) * (2 * (L : ℝ) + 6) :=
          mul_le_mul hscale hinner (by positivity) (by norm_num)
  linarith

private lemma lprime_poly_le_log_sq {d : ℕ} (hd : 1 ≤ d) :
    let L := Nat.log 2 d + 6
    (L : ℝ) * ((L : ℝ) + 3) + (3 * (L : ℝ) + 9) ≤ 170 * (Real.log ((d : ℝ) + 1)) ^ 2 := by
  intro L
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have hL : (L : ℝ) = 6 := by simp [L]
    rw [hL]; norm_num; nlinarith
  · have h3_le : (3 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ d + 1)
    have h1_lt_log : 1 < Real.log ((d : ℝ) + 1) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr (Real.exp_one_lt_three.trans_le h3_le)
    have hpow_le : (2 : ℝ) ^ (Nat.log 2 d) ≤ (d : ℝ) + 1 := by
      have hnat : 2 ^ Nat.log 2 d ≤ d := Nat.pow_log_le_self 2 (by omega)
      have hr : (2 : ℝ) ^ Nat.log 2 d ≤ (d : ℝ) := by exact_mod_cast hnat
      linarith
    have hlog_pow : (Nat.log 2 d : ℝ) * Real.log 2 ≤ Real.log ((d : ℝ) + 1) := by
      have h := Real.log_le_log (by positivity) hpow_le
      rwa [Real.log_pow] at h
    have hlogd_le : (Nat.log 2 d : ℝ) ≤ (3 / 2 : ℝ) * Real.log ((d : ℝ) + 1) := by
      have hnn : (0 : ℝ) ≤ Nat.log 2 d := Nat.cast_nonneg _
      nlinarith
    have hL_eq : (L : ℝ) = (Nat.log 2 d : ℝ) + 6 := by push_cast [L]; rfl
    have hL_le : (L : ℝ) ≤ (15 / 2 : ℝ) * Real.log ((d : ℝ) + 1) := by linarith
    have hL3_le : (L : ℝ) + 3 ≤ (21 / 2 : ℝ) * Real.log ((d : ℝ) + 1) := by linarith
    nlinarith

private noncomputable def weakInBucket {d T : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d))
    (u : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (i t : ℕ) (ω : WeakCuttingPlaneSampleSpace d T) : Prop :=
  let oracle := fun hist p ↦ weakOracleResponse wStar (u hist) p
  let H := cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle t
  let x := Convex.width (historyKnowledgeSet H) (u H) / (48 * (d : ℝ))
  (1 / 2 : ℝ) ^ (i + 1) ≤ x ∧ x < (1 / 2 : ℝ) ^ i

private lemma weakCuttingPlane_pointwise_bound {d T : ℕ} (hd : 1 ≤ d) (hT_pos : 1 ≤ T)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    (u : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hu : ∀ hist, u hist ∈ unitSphere d)
    (ω : WeakCuttingPlaneSampleSpace d T) {t : ℕ} (ht : t < T)
    [∀ i, Decidable (weakInBucket wStar u i t ω)] :
    let oracle := fun hist p ↦ weakOracleResponse wStar (u hist) p
    let p := cuttingPlaneQuery (weakCuttingPlaneRule d T ω) oracle t
    let v := cuttingPlaneResponse (weakCuttingPlaneRule d T ω) oracle t
    let M := max (Nat.log 2 d + 6) (Nat.clog 2 (96 * d * T))
    ⟪wStar - p, v⟫_ℝ ≤ (T : ℝ)⁻¹ +
      ∑ i ∈ Finset.range M,
        if weakInBucket wStar u i t ω then min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) else 0 := by
  intro oracle p v M
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hT_Rpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  let H := cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle t
  let K := historyKnowledgeSet H
  let w := Convex.width K (u H)
  have htraj := weakCuttingPlaneRule_trajectory_properties hd hwStar u hu ω ht.le
  obtain ⟨_, hw_le2⟩ := width_pos_and_le_two htraj.2.1 htraj.2.2.2 (hu H)
  have hloss_le : ⟪wStar - p, v⟫_ℝ ≤ w := by
    have hp_mem : p ∈ K :=
      interior_subset (weakCuttingPlaneRule_query_mem_interior hd hwStar u hu ω ht)
    dsimp only [v, w]; rw [cuttingPlaneResponse_def]
    exact inner_le_width_weak htraj.2.1 htraj.2.2.1 hp_mem
  have h48_pos : (0 : ℝ) < 48 * (d : ℝ) := by positivity
  have hx_lt1 : w / (48 * (d : ℝ)) < 1 := by
    rw [div_lt_one h48_pos]
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    calc w ≤ 2 := hw_le2
      _ < 48 * 1 := by norm_num
      _ ≤ 48 * (d : ℝ) := by linarith
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range M,
      if weakInBucket wStar u i t ω then min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) else 0 :=
    Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  rcases bucket_cover M hx_lt1 with ⟨i, hiM, hi_lo, hi_hi⟩ | htail
  · have hb_loss : ⟪wStar - p, v⟫_ℝ ≤ min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) := by
      refine le_min (hloss_le.trans hw_le2) ?_
      have hw_i : w ≤ 48 * (d : ℝ) * (1 / 2 : ℝ) ^ i := by
        linarith [(div_lt_iff₀ h48_pos).mp hi_hi]
      exact hloss_le.trans hw_i
    have hBin : weakInBucket wStar u i t ω := ⟨hi_lo, hi_hi⟩
    have hsingle := Finset.single_le_sum (f := fun j ↦
      if weakInBucket wStar u j t ω then min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ j) else 0)
      (fun j _ ↦ by split_ifs <;> positivity) hiM
    simp only [hBin, ↓reduceIte] at hsingle
    linarith [inv_nonneg.mpr hT_Rpos.le]
  · have hM_pow : (96 * d * T : ℝ) ≤ (2 : ℝ) ^ M := by
      have hnat : 96 * d * T ≤ 2 ^ M :=
        (Nat.le_pow_clog (by omega : 1 < 2) (96 * d * T)).trans
          (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      exact_mod_cast hnat
    have htail_w : w ≤ (T : ℝ)⁻¹ := by
      have h1 : w ≤ 48 * (d : ℝ) * (1 / 2 : ℝ) ^ M := by
        linarith [(div_lt_iff₀ h48_pos).mp htail]
      have h2 : (1 / 2 : ℝ) ^ M ≤ (96 * (d : ℝ) * (T : ℝ))⁻¹ := by
        rw [one_div, inv_pow, inv_le_inv₀ (by positivity) (by positivity)]
        linarith
      calc w ≤ 48 * (d : ℝ) * (1 / 2 : ℝ) ^ M := h1
        _ ≤ 48 * (d : ℝ) * (96 * (d : ℝ) * (T : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left h2 h48_pos.le
        _ = (2 * (T : ℝ))⁻¹ := by field_simp [hd_pos.ne', hT_Rpos.ne']; ring
        _ ≤ (T : ℝ)⁻¹ := by rw [inv_le_inv₀ (by positivity) hT_Rpos]; linarith
    linarith

private lemma sum_update_add_eq {T m : ℕ} (f : (Fin T → Fin (m + 1)) → ℝ)
    (j : Fin T) (c : Fin (m + 1)) :
    ∑ ω : Fin T → Fin (m + 1), f (Function.update ω j (ω j + c)) =
      ∑ ω : Fin T → Fin (m + 1), f ω := by
  refine Fintype.sum_bijective (fun ω : Fin T → Fin (m + 1) ↦ Function.update ω j (ω j + c))
    ⟨fun ω₁ ω₂ heq ↦ ?_, fun ω' ↦ ⟨Function.update ω' j (ω' j - c), ?_⟩⟩ _ _ (fun _ ↦ rfl)
  · funext s; by_cases hs : s = j
    · have h1 := congrFun heq j; dsimp only at h1
      rw [Function.update_self, Function.update_self] at h1
      rw [hs]; exact add_right_cancel h1
    · have h1 := congrFun heq s; dsimp only at h1
      rwa [Function.update_of_ne hs, Function.update_of_ne hs] at h1
  · funext s; by_cases hs : s = j
    · subst hs; simp [sub_add_cancel]
    · simp [Function.update_of_ne hs]

private lemma weakCuttingPlane_bucket_prob_bound {d : ℕ} (T : ℕ) (hd : 1 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    (u : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hu : ∀ hist, u hist ∈ unitSphere d) (i : ℕ)
    [∀ (t : ℕ) (ω : WeakCuttingPlaneSampleSpace d T), Decidable (weakInBucket wStar u i t ω)] :
    (Fintype.card (WeakCuttingPlaneSampleSpace d T) : ℝ)⁻¹ *
        ∑ t ∈ Finset.range T, ∑ ω : WeakCuttingPlaneSampleSpace d T,
          (if weakInBucket wStar u i t ω then (1 : ℝ) else 0) ≤
      (((192 * d ^ 4 + 1 : ℕ) : ℝ) * (d : ℝ) * Real.log 2 / Real.log (10 / 9)) *
        ((i : ℝ) + 2) := by
  let Ω := WeakCuttingPlaneSampleSpace d T
  let N : ℕ := 192 * d ^ 4 + 1
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  let oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun hist p ↦ weakOracleResponse wStar (u hist) p
  let H : Ω → ℕ → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    fun ω t ↦ cuttingPlaneHistory (weakCuttingPlaneRule d T ω) oracle t
  let K : Ω → ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun ω t ↦ historyKnowledgeSet (H ω t)
  let p : Ω → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun ω t ↦ cuttingPlaneQuery (weakCuttingPlaneRule d T ω) oracle t
  let v : Ω → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun ω t ↦ cuttingPlaneResponse (weakCuttingPlaneRule d T ω) oracle t
  have htraj : ∀ ω (t : ℕ), t ≤ T →
      (H ω t).length = t ∧ Convex.IsConvexBody (K ω t) ∧ wStar ∈ K ω t ∧ K ω t ⊆ unitBall d :=
    fun ω t ht ↦ weakCuttingPlaneRule_trajectory_properties hd hwStar u hu ω ht
  let r : ℝ := (1 / 2 : ℝ) ^ (i + 1)
  let Φ : ℕ → Ω → ℝ := fun t ω ↦ volume.real (K ω t + r • unitBall d)
  let Δ : ℕ → Ω → ℝ := fun t ω ↦ Real.log (Φ t ω) - Real.log (Φ (t + 1) ω)
  have hpot : ∀ ω : Ω, (∀ t ≤ T, 0 < Φ t ω) ∧ (∀ t < T, Φ (t + 1) ω ≤ Φ t ω) ∧
      ∑ t ∈ Finset.range T, Δ t ω ≤ (d : ℝ) * ((i : ℝ) + 2) * Real.log 2 := fun ω ↦
    potential_telescoping_bound
      (by dsimp [K, H]; rw [cuttingPlaneHistory_zero, historyKnowledgeSet_nil])
      (fun t ht ↦ by
        dsimp [K, H]
        rw [cuttingPlaneHistory_succ, historyKnowledgeSet_append_singleton]
        exact inter_subset_left)
      (fun t ht ↦ (htraj ω t ht).2.1) (htraj ω T le_rfl).2.2.1 i
  have hΔ_nn : ∀ t < T, ∀ ω : Ω, 0 ≤ Δ t ω := fun t ht ω ↦
    sub_nonneg.mpr (Real.log_le_log ((hpot ω).1 (t + 1) ht) ((hpot ω).2.1 t ht))
  have hround_step : ∀ t (ht : t < T) (ω : Ω),
      (if weakInBucket wStar u i t ω then Real.log (10 / 9) else 0) ≤
        ∑ c : Fin N, Δ t (Function.update ω ⟨t, ht⟩ (ω ⟨t, ht⟩ + c)) := by
    intro t ht ω
    split_ifs with hB
    · have hr_pos : 0 < r := by positivity
      obtain ⟨p_star, hp_star_D, hp_approx⟩ :=
        curvaturePathDiscretizationInteriorSet_approx hd (htraj ω t ht.le).2.1 hr_pos.le
      obtain ⟨c₀, hc₀⟩ := curvaturePathCandidate_surj d (K ω t) hp_star_D
      let c_star : Fin N := c₀ - ω ⟨t, ht⟩
      let ω' : Ω := Function.update ω ⟨t, ht⟩ (ω ⟨t, ht⟩ + c_star)
      have hH_eq : H ω' t = H ω t := cuttingPlaneHistory_weakRule_update_eq oracle ω ht _ le_rfl
      have hK_eq : K ω' t = K ω t := by dsimp only [K]; rw [hH_eq]
      have hp'_eq : p ω' t = p_star := by
        dsimp only [p]
        rw [cuttingPlaneQuery_def]
        change weakCuttingPlaneRule d T ω' (H ω' t) = p_star
        rw [hH_eq, weakCuttingPlaneRule_eq_candidate ω' ((htraj ω t ht.le).1.symm ▸ ht)
            (htraj ω t ht.le).2.1]
        have hidx : (⟨(H ω t).length, ((htraj ω t ht.le).1.symm ▸ ht : (H ω t).length < T)⟩ :
            Fin T) = ⟨t, ht⟩ := Fin.ext (htraj ω t ht.le).1
        have hupd : ω' ⟨(H ω t).length, (htraj ω t ht.le).1.symm ▸ ht⟩ = c₀ := by
          rw [hidx]; dsimp only [ω', c_star]; simp
        rw [hupd]; exact hc₀
      have hv'_eq : v ω' t = weakOracleResponse wStar (u (H ω t)) p_star := by
        dsimp only [v]
        rw [cuttingPlaneResponse_def]
        change oracle (H ω' t) (p ω' t) = _
        rw [hH_eq, hp'_eq]
      have hK'_succ : K ω' (t + 1) = K ω t ∩ halfspaceCut p_star (v ω' t) := by
        dsimp only [K, H]
        rw [cuttingPlaneHistory_succ,
          ← cuttingPlaneQuery_def (weakCuttingPlaneRule d T ω') oracle t,
          ← cuttingPlaneResponse_def (weakCuttingPlaneRule d T ω') oracle t]
        change historyKnowledgeSet (H ω' t ++ [(p ω' t, v ω' t)]) = _
        rw [hH_eq, hp'_eq, historyKnowledgeSet_append_singleton]
      have hred := near_centroid_volume_reduction_weak_oracle hd (htraj ω t ht.le).2.1 wStar
        (hu (H ω t)) hr_pos hB.1 (hp_approx (u (H ω t)) (hu (H ω t)))
      have hΦ_red : Φ (t + 1) ω' ≤ (9 / 10 : ℝ) * Φ t ω' := by
        dsimp only [Φ]; rw [hK'_succ, hK_eq, hv'_eq]; exact hred
      have hΦ'_pos : 0 < Φ (t + 1) ω' := (hpot ω').1 (t + 1) ht
      have hΦt'_pos : 0 < Φ t ω' := (hpot ω').1 t ht.le
      have hdiv : (10 / 9 : ℝ) ≤ Φ t ω' / Φ (t + 1) ω' := by
        rw [le_div_iff₀ hΦ'_pos]; linarith
      have hlog_step : Real.log (10 / 9) ≤ Δ t ω' := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 10 / 9) hdiv
        rwa [Real.log_div hΦt'_pos.ne' hΦ'_pos.ne'] at h
      exact hlog_step.trans (Finset.single_le_sum (f := fun c : Fin N ↦
        Δ t (Function.update ω ⟨t, ht⟩ (ω ⟨t, ht⟩ + c)))
        (fun c _ ↦ hΔ_nn t ht _) (Finset.mem_univ c_star))
    · exact Finset.sum_nonneg fun c _ ↦ hΔ_nn t ht _
  have hsum_t : ∀ t ∈ Finset.range T,
      Real.log (10 / 9) * ∑ ω : Ω, (if weakInBucket wStar u i t ω then (1 : ℝ) else 0) ≤
        (N : ℝ) * ∑ ω : Ω, Δ t ω := fun t ht' ↦ by
    have ht : t < T := Finset.mem_range.mp ht'
    have h1 : Real.log (10 / 9) *
        ∑ ω : Ω, (if weakInBucket wStar u i t ω then (1 : ℝ) else 0) =
        ∑ ω : Ω, (if weakInBucket wStar u i t ω then Real.log (10 / 9) else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> ring
    have h2 : ∑ ω : Ω, (if weakInBucket wStar u i t ω then Real.log (10 / 9) else 0) ≤
        ∑ ω : Ω, ∑ c : Fin N, Δ t (Function.update ω ⟨t, ht⟩ (ω ⟨t, ht⟩ + c)) :=
      Finset.sum_le_sum fun ω _ ↦ hround_step t ht ω
    have h3 : ∑ ω : Ω, ∑ c : Fin N, Δ t (Function.update ω ⟨t, ht⟩ (ω ⟨t, ht⟩ + c)) =
        (N : ℝ) * ∑ ω : Ω, Δ t ω := by
      rw [Finset.sum_comm]
      have hconst : ∀ c : Fin N,
          ∑ ω : Ω, Δ t (Function.update ω ⟨t, ht⟩ (ω ⟨t, ht⟩ + c)) = ∑ ω : Ω, Δ t ω :=
        fun c ↦ sum_update_add_eq (fun ω ↦ Δ t ω) ⟨t, ht⟩ c
      simp_rw [hconst]; simp [N]
    linarith
  have hsum_T : Real.log (10 / 9) * ∑ t ∈ Finset.range T, ∑ ω : Ω,
      (if weakInBucket wStar u i t ω then (1 : ℝ) else 0) ≤
      (N : ℝ) * (Fintype.card Ω : ℝ) * ((d : ℝ) * ((i : ℝ) + 2) * Real.log 2) := by
    calc Real.log (10 / 9) * ∑ t ∈ Finset.range T, ∑ ω : Ω,
            (if weakInBucket wStar u i t ω then (1 : ℝ) else 0)
        = ∑ t ∈ Finset.range T,
            Real.log (10 / 9) * ∑ ω : Ω, (if weakInBucket wStar u i t ω then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ t ∈ Finset.range T, (N : ℝ) * ∑ ω : Ω, Δ t ω := Finset.sum_le_sum hsum_t
      _ = (N : ℝ) * ∑ ω : Ω, ∑ t ∈ Finset.range T, Δ t ω := by
            rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (N : ℝ) * ∑ _ω : Ω, ((d : ℝ) * ((i : ℝ) + 2) * Real.log 2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ω _ ↦ (hpot ω).2.2) (Nat.cast_nonneg N)
      _ = (N : ℝ) * (Fintype.card Ω : ℝ) * ((d : ℝ) * ((i : ℝ) + 2) * Real.log 2) := by
            simp; ring
  have hlog109_pos : 0 < Real.log (10 / 9 : ℝ) := Real.log_pos (by norm_num)
  rw [← le_div_iff₀' hlog109_pos] at hsum_T
  calc (Fintype.card Ω : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ ω : Ω,
          (if weakInBucket wStar u i t ω then (1 : ℝ) else 0)
      ≤ (Fintype.card Ω : ℝ)⁻¹ *
          (((N : ℝ) * (Fintype.card Ω : ℝ) * ((d : ℝ) * ((i : ℝ) + 2) * Real.log 2)) /
            Real.log (10 / 9)) :=
          mul_le_mul_of_nonneg_left hsum_T (inv_nonneg.mpr hcard_pos.le)
    _ = ((N : ℝ) * (d : ℝ) * Real.log 2 / Real.log (10 / 9)) * ((i : ℝ) + 2) := by
          field_simp [hcard_pos.ne']

private lemma weakCuttingPlane_factor_le {d : ℕ} (hd : 1 ≤ d) :
    ((192 * d ^ 4 + 1 : ℕ) : ℝ) * (d : ℝ) * Real.log 2 / Real.log (10 / 9) ≤
      1351 * (d : ℝ) ^ 5 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd4 : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hd)
  have hN_le : ((192 * d ^ 4 + 1 : ℕ) : ℝ) ≤ 193 * (d : ℝ) ^ 4 := by
    have : ((192 * d ^ 4 + 1 : ℕ) : ℝ) = 192 * (d : ℝ) ^ 4 + 1 := by push_cast; rfl
    linarith
  have hlog2_le : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hnum : ((192 * d ^ 4 + 1 : ℕ) : ℝ) * (d : ℝ) * Real.log 2 ≤ 1351 / 10 * (d : ℝ) ^ 5 := by
    have h1 : ((192 * d ^ 4 + 1 : ℕ) : ℝ) * (d : ℝ) ≤ 193 * (d : ℝ) ^ 5 := by
      have h := mul_le_mul_of_nonneg_right hN_le hd_pos.le
      linarith [show 193 * (d : ℝ) ^ 4 * (d : ℝ) = 193 * (d : ℝ) ^ 5 by ring]
    calc ((192 * d ^ 4 + 1 : ℕ) : ℝ) * (d : ℝ) * Real.log 2
        ≤ (193 * (d : ℝ) ^ 5) * (7 / 10) :=
          mul_le_mul h1 hlog2_le (Real.log_nonneg (by norm_num)) (by positivity)
      _ = 1351 / 10 * (d : ℝ) ^ 5 := by ring
  calc ((192 * d ^ 4 + 1 : ℕ) : ℝ) * (d : ℝ) * Real.log 2 / Real.log (10 / 9)
      ≤ (1351 / 10 * (d : ℝ) ^ 5) / Real.log (10 / 9) :=
        div_le_div_of_nonneg_right hnum (Real.log_pos (by norm_num)).le
    _ ≤ (1351 / 10 * (d : ℝ) ^ 5) / (1 / 10) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) log_ten_ninths_ge_one_tenth
    _ = 1351 * (d : ℝ) ^ 5 := by ring

private lemma weakCuttingPlane_weighted_bucket_sum_le (d M : ℕ) (hd : 1 ≤ d)
    (hLM : Nat.log 2 d + 6 ≤ M) :
    ∑ i ∈ Finset.range M, min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) * ((i : ℝ) + 2) ≤
      170 * (Real.log ((d : ℝ) + 1)) ^ 2 := by
  let L : ℕ := Nat.log 2 d + 6
  rw [← Finset.sum_range_add_sum_Ico _ hLM]
  have hhead : ∑ i ∈ Finset.range L, min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) * ((i : ℝ) + 2) ≤
      (L : ℝ) * ((L : ℝ) + 3) := by
    rw [← sum_two_mul_add_two_range L]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have htail : ∑ i ∈ Finset.Ico L M, min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) * ((i : ℝ) + 2) ≤
      3 * (L : ℝ) + 9 := by
    have hdL : (d : ℝ) ≤ (2 : ℝ) ^ L / 2 ^ 5 := by
      have hnat : d * 2 ^ 5 ≤ 2 ^ L := by
        have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) d
        calc d * 2 ^ 5 ≤ 2 ^ (Nat.log 2 d + 1) * 2 ^ 5 := Nat.mul_le_mul_right _ hlt.le
          _ = 2 ^ L := by rw [← pow_add]
      have hr : (d : ℝ) * 2 ^ 5 ≤ (2 : ℝ) ^ L := by exact_mod_cast hnat
      linarith
    calc ∑ i ∈ Finset.Ico L M, min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) * ((i : ℝ) + 2)
        ≤ ∑ i ∈ Finset.Ico L M, (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) * ((i : ℝ) + 2) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 48 * (d : ℝ) * ∑ i ∈ Finset.Ico L M, ((i : ℝ) + 2) * (1 / 2 : ℝ) ^ i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ 3 * (L : ℝ) + 9 := ico_tail_sum_bound hdL
  exact (add_le_add hhead htail).trans (lprime_poly_le_log_sq hd)

/-- Expected cutting-plane regret bound against any adaptive weak separation oracle
(`thm:weak-cutting-plane`, `list-contextual-selection.tex:82-109`): for any dimension `1 ≤ d`,
horizon `T`, hidden point `wStar ∈ unitBall d`, and adaptive weak oracle directions
`u : List _ → EuclideanSpace ℝ (Fin d)` (`∀ hist, u hist ∈ unitSphere d`), the randomized
algorithm `weakCuttingPlaneRule d T` incurs expected cutting-plane regret at most
`250000 * (d : ℝ) ^ 5 * (Real.log ((d : ℝ) + 1)) ^ 2`. -/
theorem weak_cutting_plane_regret {d T : ℕ} (hd : 1 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    (u : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hu : ∀ hist, u hist ∈ unitSphere d) :
    expectedCuttingPlaneRegretUniform wStar (weakCuttingPlaneRule d T)
      (fun hist p ↦ weakOracleResponse wStar (u hist) p) T ≤
      250000 * (d : ℝ) ^ 5 * (Real.log ((d : ℝ) + 1)) ^ 2 := by
  classical
  have hlog_ge : (0.693 : ℝ) < Real.log ((d : ℝ) + 1) := by
    have h2_le : (2 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ d + 1)
    exact lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) h2_le)
  by_cases hT : T = 0
  · subst hT
    rw [expectedCuttingPlaneRegretUniform_def, uniformExpectation_def]
    simp only [cuttingPlaneRegret_def, Finset.range_zero, Finset.sum_empty,
      Finset.sum_const_zero, mul_zero]
    positivity
  have hT_pos : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr hT
  have hT_Rpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  let oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun hist p ↦ weakOracleResponse wStar (u hist) p
  let Ω := WeakCuttingPlaneSampleSpace d T
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  let M : ℕ := max (Nat.log 2 d + 6) (Nat.clog 2 (96 * d * T))
  let p_bucket : ℕ → ℝ := fun i ↦
    (Fintype.card Ω : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ ω : Ω,
      (if weakInBucket wStar u i t ω then (1 : ℝ) else 0)
  have hexp_le : expectedCuttingPlaneRegretUniform wStar (weakCuttingPlaneRule d T) oracle T ≤
      1 + ∑ i ∈ Finset.range M, min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) * p_bucket i := by
    rw [expectedCuttingPlaneRegretUniform_def, uniformExpectation_def]
    have hω_sum : ∀ ω : Ω, cuttingPlaneRegret wStar
        (cuttingPlaneQuery (weakCuttingPlaneRule d T ω) oracle)
        (cuttingPlaneResponse (weakCuttingPlaneRule d T ω) oracle) T ≤
        1 + ∑ i ∈ Finset.range M, min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) *
          ∑ t ∈ Finset.range T, (if weakInBucket wStar u i t ω then (1 : ℝ) else 0) := fun ω ↦ by
      rw [cuttingPlaneRegret_def]
      calc ∑ t ∈ Finset.range T, ⟪wStar - cuttingPlaneQuery (weakCuttingPlaneRule d T ω) oracle t,
              cuttingPlaneResponse (weakCuttingPlaneRule d T ω) oracle t⟫_ℝ
          ≤ ∑ t ∈ Finset.range T, ((T : ℝ)⁻¹ + ∑ i ∈ Finset.range M,
              if weakInBucket wStar u i t ω then
                min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i)
              else 0) :=
            Finset.sum_le_sum fun t ht ↦
              weakCuttingPlane_pointwise_bound hd hT_pos hwStar u hu ω (Finset.mem_range.mp ht)
        _ = (T : ℝ) * (T : ℝ)⁻¹ + ∑ i ∈ Finset.range M, ∑ t ∈ Finset.range T,
              (if weakInBucket wStar u i t ω then
                min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i)
              else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Finset.sum_comm]
        _ = 1 + ∑ i ∈ Finset.range M, min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) *
              ∑ t ∈ Finset.range T, (if weakInBucket wStar u i t ω then (1 : ℝ) else 0) := by
            rw [mul_inv_cancel₀ hT_Rpos.ne']; congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
            split_ifs <;> ring
    have hsum_Ω : (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, cuttingPlaneRegret wStar
          (cuttingPlaneQuery (weakCuttingPlaneRule d T ω) oracle)
          (cuttingPlaneResponse (weakCuttingPlaneRule d T ω) oracle) T ≤
        (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, (1 + ∑ i ∈ Finset.range M,
          min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) *
            ∑ t ∈ Finset.range T, (if weakInBucket wStar u i t ω then (1 : ℝ) else 0)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hω_sum ω)
        (inv_nonneg.mpr hcard_pos.le)
    refine hsum_Ω.trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
      ← mul_assoc, inv_mul_cancel₀ hcard_pos.ne', one_mul, Finset.sum_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    dsimp only [p_bucket]; ring
  let K_fac : ℝ :=
    ((192 * d ^ 4 + 1 : ℕ) : ℝ) * (d : ℝ) * Real.log 2 / Real.log (10 / 9)
  have hsum_i : ∑ i ∈ Finset.range M, min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) * p_bucket i ≤
      1351 * (d : ℝ) ^ 5 * (170 * (Real.log ((d : ℝ) + 1)) ^ 2) := by
    have h1 : ∑ i ∈ Finset.range M, min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) * p_bucket i ≤
        K_fac * ∑ i ∈ Finset.range M,
          min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i) * ((i : ℝ) + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hb := mul_le_mul_of_nonneg_left
        (weakCuttingPlane_bucket_prob_bound T hd hwStar u hu i)
        (le_min (by norm_num) (by positivity) : 0 ≤ min 2 (48 * (d : ℝ) * (1 / 2 : ℝ) ^ i))
      linarith
    have h2 := mul_le_mul (weakCuttingPlane_factor_le hd)
      (weakCuttingPlane_weighted_bucket_sum_le d M hd (le_max_left _ _))
      (Finset.sum_nonneg fun i _ ↦ by positivity) (by positivity)
    exact h1.trans h2
  have hd5 : (1 : ℝ) ≤ (d : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast hd)
  have hlog_sq : (0.48 : ℝ) ≤ (Real.log ((d : ℝ) + 1)) ^ 2 := by nlinarith
  have hone_le : 1 ≤ 3 * (d : ℝ) ^ 5 * (Real.log ((d : ℝ) + 1)) ^ 2 := by nlinarith
  linarith

/-- Corollary of `weak_cutting_plane_regret` for `2 ≤ d` expressed in terms of
`(Real.log (d : ℝ)) ^ 2`. -/
theorem weak_cutting_plane_regret_log_sq {d T : ℕ} (hd : 2 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    (u : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (hu : ∀ hist, u hist ∈ unitSphere d) :
    expectedCuttingPlaneRegretUniform wStar (weakCuttingPlaneRule d T)
      (fun hist p ↦ weakOracleResponse wStar (u hist) p) T ≤
      1000000 * (d : ℝ) ^ 5 * (Real.log (d : ℝ)) ^ 2 := by
  have h1 : expectedCuttingPlaneRegretUniform wStar (weakCuttingPlaneRule d T)
      (fun hist p ↦ weakOracleResponse wStar (u hist) p) T ≤
      250000 * (d : ℝ) ^ 5 * (Real.log ((d : ℝ) + 1)) ^ 2 :=
    weak_cutting_plane_regret (by omega) hwStar u hu
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog_pos : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hle_sq : (d : ℝ) + 1 ≤ (d : ℝ) ^ 2 := by nlinarith
  have hlog_le : Real.log ((d : ℝ) + 1) ≤ 2 * Real.log (d : ℝ) := by
    have hlog := Real.log_le_log (by linarith) hle_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at hlog
  have hsq_le : (Real.log ((d : ℝ) + 1)) ^ 2 ≤ 4 * (Real.log (d : ℝ)) ^ 2 := by
    have hpow := pow_le_pow_left₀ hlog_pos hlog_le 2
    linarith
  have hd5_nn : (0 : ℝ) ≤ (d : ℝ) ^ 5 := by positivity
  nlinarith

end WeakRegret

end Papers.arxiv_2106_04819
