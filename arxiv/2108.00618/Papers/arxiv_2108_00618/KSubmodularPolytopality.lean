module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip D. Jevtić, Rade T. Živaljević, "Bier
   spheres of extremal volume and generalized permutohedra", arXiv:2108.00618,
   https://arxiv.org/abs/2108.00618. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00618.WallCrossing
public import PaperLib.Geometry.Convex.Polytope.BoundaryComplex
public import PaperLib.Combinatorics.Polytope.GeneralizedPermutahedron.Basic

import TauCeti.Analysis.Convex.Extreme

/-!
# $K$-Submodular Functions, Polytopality, and Threshold Bier Spheres

Formalization of Section 4, Part 2 (Definition 17, Theorem 18,
and Corollary 19, lines 611–668) of `arXiv:2108.00618v1`
(`bier_fans-3.tex`) under standard Lean axioms.

## Source correspondence

Source file: `bier_fans-3.tex` (`arXiv:2108.00618v1`).
- Definition 17, Theorem 18 (`bier_fans-3.tex:611-637`):
  `vertVal`, `IsKSubmodular`, `satisfiesWallCrossing_bierFan_iff_isKSubmodular`,
  `exists_normalFan_bierFan_iff_exists_isKSubmodular`, `normalFanPolytopeEquivKSubmodular`,
  `zero_mem_interior_iff_pos_of_normalFan_bierFan`, `exists_polar_realization_of_isKSubmodular`,
  `isPolytopalSphere_bierSphereAbstract_of_isKSubmodular`.
- Threshold Corollary 19 (`bier_fans-3.tex:640-665`):
  `isGeneralizedPermutahedron_subtype_image_of_normalFan_bierFan`, `thresholdComplex`,
  `alexanderDual_thresholdComplex`, `exists_thresholdComplex_eq_generic`, `thresholdWeight`,
  `isKSubmodular_thresholdWeight`, `isPolytopalSphere_bierSphereAbstract_thresholdComplex`,
  `exists_generalizedPermutahedron_polar_thresholdComplex`.

## Formalization Notes

- In Eq. (23) (`bier_fans-3.tex:614`), the paper printed `j ∉ X` instead of `j ∉ Y`
  (`j ∈ (X ∪ {c₁, c₂})ᶜ`), which double-counts `c̄₁, c̄₂`. `IsKSubmodular` uses `j ∉ Y`.
- In Theorem 18 (`bier_fans-3.tex:619-620`), `normalFanPolytopeEquivKSubmodular` gives the exact
  bijection with polytopes having normal fan `bierFan hK` (since `f` need not be strictly
  positive; `zero_mem_interior_iff_pos_of_normalFan_bierFan` characterizes `0 ∈ interior`),
  complemented by `exists_polar_realization_of_isKSubmodular` via positive shift.
- In Eq. (26) (`bier_fans-3.tex:660`), the paper printed `ν μ_L(Y) > (1 - ν) μ_L(Yᶜ)`
  with coefficients swapped; the true inequality matching Eq. (22) is
  `(1 - ν) μ_L(Y) > ν μ_L(Yᶜ)` (with `μ_L(Y) ≠ ν`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_00618

open Finset Function Set Sum
open scoped Pointwise RealInnerProductSpace

/-! ### 1. $K$-submodular functions and Theorem 18 -/

section KSubmodular

/-- Totalized vertex evaluation extending `f : bierVertices K → ℝ` by `0` outside
`bierVertices K`. -/
noncomputable def vertVal {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (f : bierVertices K → ℝ) (v : Fin n ⊕ Fin n) : ℝ :=
  if hv : v ∈ bierVertices K then f ⟨v, hv⟩ else 0

theorem vertVal_def {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (f : bierVertices K → ℝ)
    (v : Fin n ⊕ Fin n) :
    vertVal f v = if hv : v ∈ bierVertices K then f ⟨v, hv⟩ else 0 := by rfl

@[simp]
theorem vertVal_coe {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (f : bierVertices K → ℝ)
    (v : bierVertices K) : vertVal f v.1 = f v := by
  simp [vertVal, v.2]

theorem vertVal_of_mem {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (f : bierVertices K → ℝ)
    {v : Fin n ⊕ Fin n} (hv : v ∈ bierVertices K) : vertVal f v = f ⟨v, hv⟩ := by
  simp [vertVal, hv]

@[simp]
theorem vertVal_of_notMem {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (f : bierVertices K → ℝ) {v : Fin n ⊕ Fin n} (hv : v ∉ bierVertices K) :
    vertVal f v = 0 := by
  simp [vertVal, hv]

/-- **Definition 17** (`bier_fans-3.tex:611-617`): `f : bierVertices K → ℝ` is **$K$-submodular**
(a $K$-wall-crossing function) if it satisfies the $\Lambda$-, repaired $V$-
(`j ∈ (X ∪ {c₁, c₂})ᶜ`), and $X$-wall inequalities. -/
def IsKSubmodular {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (f : bierVertices K → ℝ) : Prop :=
  (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsLambdaConfig K X c₁ c₂ →
    vertVal f (.inl c₁) + vertVal f (.inl c₂) + ∑ i ∈ X, vertVal f (.inl i) >
      ∑ j ∈ (X ∪ {c₁, c₂})ᶜ, vertVal f (.inr j)) ∧
  (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsVConfig K X c₁ c₂ →
    vertVal f (.inr c₁) + vertVal f (.inr c₂) +
        ∑ j ∈ (X ∪ {c₁, c₂})ᶜ, vertVal f (.inr j) >
      ∑ i ∈ X, vertVal f (.inl i)) ∧
  (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsXConfig K X c₁ c₂ →
    vertVal f (.inl c₂) + vertVal f (.inr c₂) > 0)

theorem isKSubmodular_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (f : bierVertices K → ℝ) :
    IsKSubmodular K f =
      ((∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsLambdaConfig K X c₁ c₂ →
          vertVal f (.inl c₁) + vertVal f (.inl c₂) + ∑ i ∈ X, vertVal f (.inl i) >
            ∑ j ∈ (X ∪ {c₁, c₂})ᶜ, vertVal f (.inr j)) ∧
        (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsVConfig K X c₁ c₂ →
          vertVal f (.inr c₁) + vertVal f (.inr c₂) +
              ∑ j ∈ (X ∪ {c₁, c₂})ᶜ, vertVal f (.inr j) >
            ∑ i ∈ X, vertVal f (.inl i)) ∧
        (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsXConfig K X c₁ c₂ →
          vertVal f (.inl c₂) + vertVal f (.inr c₂) > 0)) := by rfl

@[simp]
theorem isKSubmodular_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {f : bierVertices K → ℝ} :
    IsKSubmodular K f ↔
      (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsLambdaConfig K X c₁ c₂ →
        vertVal f (.inl c₁) + vertVal f (.inl c₂) + ∑ i ∈ X, vertVal f (.inl i) >
          ∑ j ∈ (X ∪ {c₁, c₂})ᶜ, vertVal f (.inr j)) ∧
      (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsVConfig K X c₁ c₂ →
        vertVal f (.inr c₁) + vertVal f (.inr c₂) +
            ∑ j ∈ (X ∪ {c₁, c₂})ᶜ, vertVal f (.inr j) >
          ∑ i ∈ X, vertVal f (.inl i)) ∧
      (∀ ⦃X : Finset (Fin n)⦄ ⦃c₁ c₂ : Fin n⦄, IsXConfig K X c₁ c₂ →
        vertVal f (.inl c₂) + vertVal f (.inr c₂) > 0) := by rfl

private lemma sum_wall_mul_f {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (f : bierVertices K → ℝ) (a b : ℝ) (S T : Finset (Fin n))
    (hS : ∀ i ∈ S, Sum.inl i ∈ bierVertices K) (hT : ∀ j ∈ T, Sum.inr j ∈ bierVertices K) :
    (∑ t : bierVertices K,
      Sum.elim (fun i ↦ if i ∈ S then a else 0) (fun j ↦ if j ∈ T then b else 0) t.1 * f t) =
      a * (∑ i ∈ S, vertVal f (.inl i)) + b * (∑ j ∈ T, vertVal f (.inr j)) := by
  have heq : (∑ t : bierVertices K,
      Sum.elim (fun i ↦ if i ∈ S then a else 0) (fun j ↦ if j ∈ T then b else 0) t.1 * f t) =
      ∑ t : bierVertices K, Sum.elim (fun i ↦ if i ∈ S then a * vertVal f (.inl i) else 0)
        (fun j ↦ if j ∈ T then b * vertVal f (.inr j) else 0) t.1 :=
    Finset.sum_congr rfl fun t _ ↦ by rcases ht : t.1 with i | j <;> simp [← vertVal_coe f t, ht]
  rw [heq, sum_bierVertices_elim _ _ S T hS hT, Finset.mul_sum, Finset.mul_sum]

private lemma sum_wall_lambda {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} (hL : IsLambdaConfig K X c₁ c₂)
    (f : bierVertices K → ℝ) :
    (∑ t : bierVertices K,
      Sum.elim (fun i ↦ if i ∈ X then (1 : ℝ) else 0)
        (fun j ↦ if j ∈ (X ∪ {c₁, c₂})ᶜ then (-1 : ℝ) else 0) t.1 * f t) =
      (∑ i ∈ X, vertVal f (.inl i)) - ∑ j ∈ (X ∪ {c₁, c₂})ᶜ, vertVal f (.inr j) := by
  have hLf := (isLambdaConfig_iff.mp hL)
  simpa [one_mul, neg_one_mul, sub_eq_add_neg] using sum_wall_mul_f f 1 (-1) X (X ∪ {c₁, c₂})ᶜ
    (fun i hi ↦ mem_bierVertices_inl_of_ideal hLf.2.2.2.1 hi) (fun j hj ↦
      mem_bierVertices_inr_of_notMem_subset ⟨c₁, by simp⟩ hLf.2.2.2.2.2.2 (Finset.mem_compl.mp hj))

private lemma sum_wall_v {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} (hV : IsVConfig K X c₁ c₂) (f : bierVertices K → ℝ) :
    (∑ t : bierVertices K,
      Sum.elim (fun i ↦ if i ∈ X then (-1 : ℝ) else 0)
        (fun j ↦ if j ∈ (X ∪ {c₁, c₂})ᶜ then (1 : ℝ) else 0) t.1 * f t) =
      -(∑ i ∈ X, vertVal f (.inl i)) + ∑ j ∈ (X ∪ {c₁, c₂})ᶜ, vertVal f (.inr j) := by
  have hVf := (isVConfig_iff.mp hV)
  simpa [one_mul, neg_one_mul] using sum_wall_mul_f f (-1) 1 X (X ∪ {c₁, c₂})ᶜ
    (fun i hi ↦ mem_bierVertices_inl_of_ideal hVf.2.2.2.1 hi) (fun j hj ↦
      mem_bierVertices_inr_of_notMem_subset ⟨c₁, by simp⟩ hVf.2.2.2.2.2.2 (Finset.mem_compl.mp hj))

private lemma wallCrossing_of_unit_rel {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {f : bierVertices K → ℝ}
    {σ₁ σ₂ : PointedCone ℝ (ConvexBody.zeroSumSubspace n)} {r s : bierVertices K}
    (hadj : (bierFan hK).AreAdjacentChambers bierRayGen σ₁ σ₂ r s)
    {γ₀ : bierVertices K → ℝ}
    (hγ₀ : ∀ t, (bierRayGen t ∉ σ₁ ∨ bierRayGen t ∉ σ₂) → γ₀ t = 0)
    (hsum₀ : (1 : ℝ) • bierRayGen r + (1 : ℝ) • bierRayGen s + ∑ t, γ₀ t • bierRayGen t = 0)
    (hineq₀ : 0 < 1 * f r + 1 * f s + ∑ t, γ₀ t * f t)
    {α β : ℝ} {γ : bierVertices K → ℝ} (hα : 0 < α)
    (hγ : ∀ t, (bierRayGen t ∉ σ₁ ∨ bierRayGen t ∉ σ₂) → γ t = 0)
    (hsum : α • bierRayGen r + β • bierRayGen s + ∑ t, γ t • bierRayGen t = 0) :
    0 < α * f r + β * f s + ∑ t, γ t * f t := by
  have ⟨_, hβeq, hγeq⟩ := Convex.PolyhedralFan.wall_dependence_unique_scale
    (isSimplicial_bierFan hK) (hasRayGenerators_bierFan hK) hadj (α := 1) (β := 1)
    one_ne_zero hγ₀ hγ hsum₀ hsum
  simp only [div_one, mul_one] at hβeq hγeq
  have hsg : ∑ t, γ t * f t = α * ∑ t, γ₀ t * f t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by rw [hγeq t]; ring
  rw [show α * f r + β * f s + ∑ t, γ t * f t = α * (1 * f r + 1 * f s + ∑ t, γ₀ t * f t) by
    rw [hβeq, hsg]; ring]
  exact mul_pos hα hineq₀

/-- **Theorem 18 (wall-crossing vs. $K$-submodularity, `bier_fans-3.tex:620-636`)**: a height
vector `f : bierVertices K → ℝ` satisfies the wall-crossing condition for `bierFan hK` iff `f`
is $K$-submodular. -/
theorem satisfiesWallCrossing_bierFan_iff_isKSubmodular {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (f : bierVertices K → ℝ) :
    (bierFan hK).SatisfiesWallCrossing bierRayGen f ↔ IsKSubmodular K f := by
  rw [Convex.PolyhedralFan.satisfiesWallCrossing_iff]; constructor
  · intro hWC; refine ⟨fun X c₁ c₂ hL ↦ ?_, fun X c₁ c₂ hV ↦ ?_, fun X c₁ c₂ hX ↦ ?_⟩
    · obtain ⟨hc₁, hc₂, hadj, hγ, hsum⟩ :=
        areAdjacentChambers_and_wallRelation_of_isLambdaConfig hK hL
      have hpos := hWC hadj 1 1 _ zero_lt_one zero_lt_one hγ hsum
      rw [one_mul, one_mul, sum_wall_lambda hL f,
        ← vertVal_coe f ⟨.inl c₁, hc₁⟩, ← vertVal_coe f ⟨.inl c₂, hc₂⟩] at hpos; linarith
    · obtain ⟨hc₂, hc₁, hadj, hγ, hsum⟩ :=
        areAdjacentChambers_and_wallRelation_of_isVConfig hK hV
      have hpos := hWC hadj 1 1 _ zero_lt_one zero_lt_one hγ hsum
      rw [one_mul, one_mul, sum_wall_v hV f,
        ← vertVal_coe f ⟨.inr c₂, hc₂⟩, ← vertVal_coe f ⟨.inr c₁, hc₁⟩] at hpos; linarith
    · obtain ⟨hc₂L, hc₂R, hadj, hsum⟩ := areAdjacentChambers_and_wallRelation_of_isXConfig hK hX
      have hpos := hWC hadj 1 1 (fun _ ↦ 0) zero_lt_one zero_lt_one (fun _ _ ↦ rfl) hsum
      simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero] at hpos
      rw [vertVal_of_mem f hc₂L, vertVal_of_mem f hc₂R]; exact hpos
  · intro hKsub σ₁ σ₂ r s hadj α β γ hα _ hγ hsum
    rcases (areAdjacentChambers_bierFan_iff hK).mp hadj with
      ⟨X, c₁, c₂, hL, rfl, rfl, hr, hs⟩ | ⟨X, c₁, c₂, hV, rfl, rfl, hr, hs⟩ |
      ⟨X, c₁, c₂, hX, rfl, rfl, hr, hs⟩ | ⟨X, c₁, c₂, hX, rfl, rfl, hs, hr⟩
    · obtain ⟨hc₁, hc₂, _, hγ₀, hsum₀⟩ :=
        areAdjacentChambers_and_wallRelation_of_isLambdaConfig hK hL
      obtain ⟨rfl, rfl⟩ : r = ⟨.inl c₁, hc₁⟩ ∧ s = ⟨.inl c₂, hc₂⟩ :=
        ⟨Subtype.ext hr, Subtype.ext hs⟩
      exact wallCrossing_of_unit_rel hK hadj hγ₀ hsum₀ (by
        rw [one_mul, one_mul, sum_wall_lambda hL f,
          ← vertVal_coe f ⟨.inl c₁, hc₁⟩, ← vertVal_coe f ⟨.inl c₂, hc₂⟩]
        linarith [hKsub.1 hL]) hα hγ hsum
    · obtain ⟨hc₂, hc₁, _, hγ₀, hsum₀⟩ :=
        areAdjacentChambers_and_wallRelation_of_isVConfig hK hV
      obtain ⟨rfl, rfl⟩ : r = ⟨.inr c₂, hc₂⟩ ∧ s = ⟨.inr c₁, hc₁⟩ :=
        ⟨Subtype.ext hr, Subtype.ext hs⟩
      exact wallCrossing_of_unit_rel hK hadj hγ₀ hsum₀ (by
        rw [one_mul, one_mul, sum_wall_v hV f,
          ← vertVal_coe f ⟨.inr c₂, hc₂⟩, ← vertVal_coe f ⟨.inr c₁, hc₁⟩]
        linarith [hKsub.2.1 hV]) hα hγ hsum
    · obtain ⟨hc₂L, hc₂R, _, hsum₀⟩ := areAdjacentChambers_and_wallRelation_of_isXConfig hK hX
      obtain ⟨rfl, rfl⟩ : r = ⟨.inl c₂, hc₂L⟩ ∧ s = ⟨.inr c₂, hc₂R⟩ :=
        ⟨Subtype.ext hr, Subtype.ext hs⟩
      exact wallCrossing_of_unit_rel hK hadj (fun _ _ ↦ rfl) hsum₀ (by
        simp [← vertVal_coe f ⟨.inl c₂, hc₂L⟩, ← vertVal_coe f ⟨.inr c₂, hc₂R⟩, hKsub.2.2 hX])
        hα hγ hsum
    · obtain ⟨hc₂L, hc₂R, _, hsum₀⟩ := areAdjacentChambers_and_wallRelation_of_isXConfig hK hX
      obtain ⟨rfl, rfl⟩ : r = ⟨.inr c₂, hc₂R⟩ ∧ s = ⟨.inl c₂, hc₂L⟩ :=
        ⟨Subtype.ext hr, Subtype.ext hs⟩
      have hsum₀' := (add_comm ((1 : ℝ) • bierRayGen ⟨.inl c₂, hc₂L⟩)
        ((1 : ℝ) • bierRayGen ⟨.inr c₂, hc₂R⟩)) ▸ hsum₀
      exact wallCrossing_of_unit_rel hK hadj (fun _ _ ↦ rfl) hsum₀' (by
        simp only [one_mul, zero_mul, Finset.sum_const_zero, add_zero,
          ← vertVal_coe f ⟨.inr c₂, hc₂R⟩, ← vertVal_coe f ⟨.inl c₂, hc₂L⟩]
        rw [add_comm]; exact hKsub.2.2 hX) hα hγ hsum

private lemma facetPolyhedron_sSup_eq_of_normalFan_eq {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {P : Set (ConvexBody.zeroSumSubspace n)} (hP : Convex.IsPolytope P)
    (hInt : (interior P).Nonempty) (hNF : hP.normalFan hInt = bierFan hK) :
    Convex.PolyhedralFan.facetPolyhedron (bierRayGen (K := K))
      (fun v ↦ sSup ((fun x ↦ ⟪bierRayGen v, x⟫) '' P)) = P := by
  let f : bierVertices K → ℝ := fun v ↦ sSup ((fun x ↦ ⟪bierRayGen v, x⟫) '' P)
  have hbdd (v : bierVertices K) : BddAbove ((fun x ↦ ⟪bierRayGen v, x⟫) '' P) :=
    (hP.isCompact.image (continuous_const.inner continuous_id)).bddAbove
  refine Set.Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦
    Convex.PolyhedralFan.mem_facetPolyhedron_iff.mpr fun v ↦ le_csSup (hbdd v) ⟨x, hx, rfl⟩
  obtain ⟨u, c, hfac, hP_eq⟩ := hP.eq_iInter_facet_halfspace hInt
  rw [hP_eq]; refine Set.mem_iInter.mpr fun F ↦ ?_
  have hσ_mem : Convex.normalPointedCone P F.1 F.2.isFace.subset ∈ (bierFan hK).cones :=
    hNF ▸ Convex.IsPolytope.mem_normalFan_cones.mpr ⟨F.1, F.2.isFace, F.2.nonempty, rfl⟩
  obtain ⟨d, hd_nn, hd_out, hd_sum⟩ := (hasRayGenerators_bierFan hK).exists_nonneg_sum_eq hσ_mem
    (Convex.mem_normalPointedCone_iff.mpr (hfac F).2.1)
  obtain ⟨y₀, hy₀⟩ := F.2.nonempty; have hy₀P : y₀ ∈ P := F.2.isFace.subset hy₀
  have hval (v : bierVertices K) (hv : bierRayGen v ∈ Convex.normalCone P F.1) :
      f v = ⟪bierRayGen v, y₀⟫ := le_antisymm
    (csSup_le (Set.Nonempty.image _ ⟨y₀, hy₀P⟩) <| by
      rintro _ ⟨z, hz, rfl⟩; dsimp only
      rw [real_inner_comm z (bierRayGen v), real_inner_comm y₀ (bierRayGen v)]
      exact (hv hy₀).2 z hz) (le_csSup (hbdd v) ⟨y₀, hy₀P, rfl⟩)
  rw [Set.mem_ofPred_eq, real_inner_comm (u F) x, ← (hfac F).2.2.2 y₀ hy₀,
    real_inner_comm (u F) y₀, ← hd_sum, sum_inner, sum_inner]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_left]
  by_cases hv : bierRayGen v ∈ Convex.normalPointedCone P F.1 F.2.isFace.subset
  · rw [← hval v (Convex.mem_normalPointedCone_iff.mp hv)]
    exact mul_le_mul_of_nonneg_left (Convex.PolyhedralFan.mem_facetPolyhedron_iff.mp hx v) (hd_nn v)
  · rw [hd_out v hv, zero_mul, zero_mul]

/-- **Theorem 18 (polytopality characterization, `bier_fans-3.tex:619-620`)**: `bierFan hK` is
the normal fan of a full-dimensional convex polytope in `ConvexBody.zeroSumSubspace n` iff `K`
admits a $K$-submodular function. -/
theorem exists_normalFan_bierFan_iff_exists_isKSubmodular {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K) :
    (∃ (P : Set (ConvexBody.zeroSumSubspace n)) (hP : Convex.IsPolytope P)
        (hInt : (interior P).Nonempty), hP.normalFan hInt = bierFan hK) ↔
      ∃ f : bierVertices K → ℝ, IsKSubmodular K f := by
  constructor
  · rintro ⟨P, hP, hInt, hNF⟩
    let f : bierVertices K → ℝ := fun v ↦ sSup ((fun x ↦ ⟪bierRayGen v, x⟫) '' P)
    refine ⟨f, (satisfiesWallCrossing_bierFan_iff_isKSubmodular hK f).mp
      ((prop_wall_crossing (isComplete_bierFan hK) (isSimplicial_bierFan hK)
        (hasRayGenerators_bierFan hK) f).mp ?_)⟩
    rw [facetPolyhedron_sSup_eq_of_normalFan_eq hK hP hInt hNF]; exact ⟨hP, hInt, hNF⟩
  · rintro ⟨f, hf⟩
    obtain ⟨hP, hInt, hNF⟩ := (prop_wall_crossing (isComplete_bierFan hK)
      (isSimplicial_bierFan hK) (hasRayGenerators_bierFan hK) f).mpr
      ((satisfiesWallCrossing_bierFan_iff_isKSubmodular hK f).mpr hf)
    exact ⟨_, hP, hInt, hNF⟩

/-- **Theorem 18 (explicit bijection, `bier_fans-3.tex:619-620`)**: full-dimensional convex
polytopes in `ConvexBody.zeroSumSubspace n` with normal fan `bierFan hK` correspond bijectively to
$K$-submodular functions `f : bierVertices K → ℝ`. -/
noncomputable def normalFanPolytopeEquivKSubmodular {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K) :
    {P : Set (ConvexBody.zeroSumSubspace n) // ∃ (hP : Convex.IsPolytope P)
      (hInt : (interior P).Nonempty), hP.normalFan hInt = bierFan hK} ≃
      {f : bierVertices K → ℝ // IsKSubmodular K f} where
  toFun P :=
    let hP := P.2.choose; let hInt := P.2.choose_spec.choose
    let hNF := P.2.choose_spec.choose_spec
    let f : bierVertices K → ℝ := fun v ↦ sSup ((fun x ↦ ⟪bierRayGen v, x⟫) '' P.1)
    ⟨f, (satisfiesWallCrossing_bierFan_iff_isKSubmodular hK f).mp
      ((prop_wall_crossing (isComplete_bierFan hK) (isSimplicial_bierFan hK)
        (hasRayGenerators_bierFan hK) f).mp
        (by rw [facetPolyhedron_sSup_eq_of_normalFan_eq hK hP hInt hNF]; exact ⟨hP, hInt, hNF⟩))⟩
  invFun f :=
    let h := (prop_wall_crossing (isComplete_bierFan hK) (isSimplicial_bierFan hK)
      (hasRayGenerators_bierFan hK) f.1).mpr
      ((satisfiesWallCrossing_bierFan_iff_isKSubmodular hK f.1).mpr f.2)
    ⟨Convex.PolyhedralFan.facetPolyhedron bierRayGen f.1, h.choose, h.choose_spec⟩
  left_inv P := Subtype.ext <| facetPolyhedron_sSup_eq_of_normalFan_eq hK P.2.choose
    P.2.choose_spec.choose P.2.choose_spec.choose_spec
  right_inv f := Subtype.ext <| funext fun v ↦
    (Convex.PolyhedralFan.supportFun_eq_of_satisfiesWallCrossing (isComplete_bierFan hK)
      (isSimplicial_bierFan hK) (hasRayGenerators_bierFan hK)
      ((satisfiesWallCrossing_bierFan_iff_isKSubmodular hK f.1).mpr f.2) v).2

/-- Support-function value of `normalFanPolytopeEquivKSubmodular`. -/
@[simp] theorem normalFanPolytopeEquivKSubmodular_apply {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (P : {P : Set (ConvexBody.zeroSumSubspace n) // ∃ (hP : Convex.IsPolytope P)
      (hInt : (interior P).Nonempty), hP.normalFan hInt = bierFan hK}) (v : bierVertices K) :
    (normalFanPolytopeEquivKSubmodular hK P).1 v =
      sSup ((fun x ↦ ⟪bierRayGen v, x⟫) '' P.1) := by
  rfl

/-- Inverse `facetPolyhedron` of `normalFanPolytopeEquivKSubmodular`. -/
@[simp] theorem normalFanPolytopeEquivKSubmodular_symm_apply {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (f : {f : bierVertices K → ℝ // IsKSubmodular K f}) :
    ((normalFanPolytopeEquivKSubmodular hK).symm f).1 =
      Convex.PolyhedralFan.facetPolyhedron bierRayGen f.1 := by
  rfl

/-- A full-dimensional polytope `P` with normal fan `bierFan hK` contains `0` in its interior
iff its support values `(normalFanPolytopeEquivKSubmodular hK P).1 v` are strictly positive. -/
theorem zero_mem_interior_iff_pos_of_normalFan_bierFan {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (P : {P : Set (ConvexBody.zeroSumSubspace n) // ∃ (hP : Convex.IsPolytope P)
      (hInt : (interior P).Nonempty), hP.normalFan hInt = bierFan hK}) :
    (0 : ConvexBody.zeroSumSubspace n) ∈ interior P.1 ↔
      ∀ v : bierVertices K, 0 < (normalFanPolytopeEquivKSubmodular hK P).1 v := by
  have hPeq := facetPolyhedron_sSup_eq_of_normalFan_eq hK P.2.choose P.2.choose_spec.choose
    P.2.choose_spec.choose_spec
  conv_lhs => rw [← hPeq]
  exact Convex.PolyhedralFan.zero_mem_interior_facetPolyhedron_iff
    (hasRayGenerators_bierFan hK).ne_zero _

private lemma vectorSpan_pointedCone_eq_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : PointedCone ℝ E) : vectorSpan ℝ (C : Set E) = Submodule.span ℝ (C : Set E) :=
  le_antisymm
    (by rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
        exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb))
    (Submodule.span_le.mpr fun z hz ↦ by simpa using vsub_mem_vectorSpan ℝ hz C.zero_mem)

private lemma isPolytope_image_linearMap {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) {P : Set E} (hP : Convex.IsPolytope P) :
    Convex.IsPolytope (f '' P) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  exact ⟨S.image f, by rw [Finset.coe_image]; exact (f.image_convexHull (S : Set _)).symm⟩

private lemma isFace_image_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (φ : E ≃ₗᵢ[ℝ] F) {K S : Set E} (hS : Convex.IsFace K S) :
    Convex.IsFace (φ '' K) (φ '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simpa using Convex.isFace_empty (φ '' K)
  · obtain ⟨u, rfl⟩ := (Convex.isFace_iff_exists_supportFaceSet hSne).mp hS
    have himg : φ '' Convex.supportFaceSet K u = Convex.supportFaceSet (φ '' K) (φ u) := by
      rw [Convex.supportFaceSet_image_linearIsometryEquiv, φ.symm_apply_apply]
    exact himg ▸ Convex.isFace_supportFaceSet (φ '' K) (φ u)

private lemma finrank_vectorSpan_of_interior_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hInt : (interior S).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ S) = Module.finrank ℝ E := by
  rw [← direction_affineSpan, eq_top_iff.mpr ((isOpen_interior.affineSpan_eq_top hInt).symm.le
    |>.trans (affineSpan_mono ℝ interior_subset)), AffineSubspace.direction_top, finrank_top]

/-- Polar polytopal realization extracted from any $K$-submodular function `f` (`2 ≤ n`): builds
a polytope `Q₀ ⊆ ConvexBody.zeroSumSubspace n` (`0 ∈ interior Q₀`,
`hQ₀.normalFan _ = bierFan hK`), an isometric equivalence `e` to
`EuclideanSpace ℝ (Fin (n - 2 + 1))`, and its polar simplicial polytope `P = (e '' Q₀)°` whose
boundary complex equals `bierSphereAbstract K`. -/
theorem exists_polar_realization_of_isKSubmodular {n : ℕ} (hn : 2 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {f : bierVertices K → ℝ} (hf : IsKSubmodular K f) :
    ∃ (Q₀ : Set (ConvexBody.zeroSumSubspace n)) (hQ₀ : Convex.IsPolytope Q₀)
      (h0Q₀ : (0 : ConvexBody.zeroSumSubspace n) ∈ interior Q₀)
      (e : ConvexBody.zeroSumSubspace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 2 + 1)))
      (P : Set (EuclideanSpace ℝ (Fin (n - 2 + 1))))
      (hPs : Convex.IsSimplicialPolytope P) (hintP : (interior P).Nonempty)
      (p : bierVertices K → EuclideanSpace ℝ (Fin (n - 2 + 1)))
      (hp_inj : Function.Injective p) (hp_range : Set.range p = P.extremePoints ℝ),
      hQ₀.normalFan ⟨0, h0Q₀⟩ = bierFan hK ∧
      P = InnerProductSpace.oneSidedPolar (e '' Q₀) ∧
      bierSphereAbstract K = Convex.boundaryComplex P p hPs.isPolytope hintP hp_inj hp_range := by
  classical
  obtain ⟨x₀, hWC', hh'_pos⟩ := prop_wall_crossing_pos_shift (isComplete_bierFan hK)
    (isSimplicial_bierFan hK) (hasRayGenerators_bierFan hK)
    ((satisfiesWallCrossing_bierFan_iff_isKSubmodular hK f).mpr hf)
  let h' : bierVertices K → ℝ := fun v ↦ f v - ⟪bierRayGen v, x₀⟫
  let Q₀ : Set (ConvexBody.zeroSumSubspace n) :=
    Convex.PolyhedralFan.facetPolyhedron bierRayGen h'
  obtain ⟨hQ₀, _, hNFQ₀⟩ := (prop_wall_crossing (isComplete_bierFan hK)
    (isSimplicial_bierFan hK) (hasRayGenerators_bierFan hK) h').mpr hWC'
  have h0Q₀ : (0 : ConvexBody.zeroSumSubspace n) ∈ interior Q₀ :=
    (Convex.PolyhedralFan.zero_mem_interior_facetPolyhedron_iff
      (hasRayGenerators_bierFan hK).ne_zero h').mpr hh'_pos
  have hNFQ₀' : hQ₀.normalFan ⟨0, h0Q₀⟩ = bierFan hK := by convert hNFQ₀
  have hdim : Module.finrank ℝ (ConvexBody.zeroSumSubspace n) = n - 2 + 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [ConvexBody.finrank_zeroSumSubspace]; omega
  let e : ConvexBody.zeroSumSubspace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 2 + 1)) :=
    ((stdOrthonormalBasis ℝ (ConvexBody.zeroSumSubspace n)).reindex (finCongr hdim)).repr
  let Q' := e '' Q₀
  have hQ' : Convex.IsPolytope Q' := isPolytope_image_linearMap e.toLinearMap hQ₀
  have h0Q' : (0 : EuclideanSpace ℝ (Fin (n - 2 + 1))) ∈ interior Q' := by
    rw [show Q' = e.toHomeomorph '' Q₀ from rfl, ← e.toHomeomorph.image_interior]
    exact ⟨0, h0Q₀, map_zero e⟩
  let P := InnerProductSpace.oneSidedPolar Q'
  obtain ⟨hP_poly, h0P, hPQ'⟩ := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hQ' h0Q'
  let p : bierVertices K → EuclideanSpace ℝ (Fin (n - 2 + 1)) :=
    fun v ↦ (h' v)⁻¹ • e (bierRayGen v)
  have hpe (v : bierVertices K) (z : ConvexBody.zeroSumSubspace n) :
      ⟪p v, e z⟫ = (h' v)⁻¹ * ⟪bierRayGen v, z⟫ := by
    simp [p, real_inner_smul_left, e.inner_map_map]
  have hpP (v : bierVertices K) : p v ∈ P := by
    rw [InnerProductSpace.mem_oneSidedPolar]; rintro _ ⟨z, hz, rfl⟩
    rw [real_inner_comm, hpe, inv_mul_le_iff₀ (hh'_pos v), mul_one]
    exact Convex.PolyhedralFan.mem_facetPolyhedron_iff.mp hz v
  have hQ₀_img : e.symm '' Q' = Q₀ := by dsimp [Q']; rw [Set.image_image]; simp
  have hface_e {F : Set (ConvexBody.zeroSumSubspace n)} (hF : Convex.IsFace Q₀ F) :=
    isFace_image_linearIsometryEquiv e hF
  have hface_esymm {F' : Set (EuclideanSpace ℝ (Fin (n - 2 + 1)))} (hF' : Convex.IsFace Q' F') :
      Convex.IsFace Q₀ (e.symm '' F') := hQ₀_img ▸ isFace_image_linearIsometryEquiv e.symm hF'
  have hdd_Q' {F : Set (ConvexBody.zeroSumSubspace n)} (hF : Convex.IsFace Q₀ F) :=
    Convex.dualFace_dualFace_of_zero_mem_interior hQ' h0Q' (hface_e hF)
  have hdd_P {G' : Set (EuclideanSpace ℝ (Fin (n - 2 + 1)))} (hG' : Convex.IsFace P G') :
      Convex.dualFace P (Convex.dualFace Q' G') = G' := by
    simpa [hPQ'] using Convex.dualFace_dualFace_of_zero_mem_interior hP_poly h0P hG'
  have hmem_e_df {S : Set (ConvexBody.zeroSumSubspace n)} (hSQ : S ⊆ Q₀) {v : bierVertices K}
      (hv : bierRayGen v ∈ Convex.normalCone Q₀ S) : p v ∈ Convex.dualFace P (e '' S) := by
    refine ⟨hpP v, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hze⟩ := (Convex.PolyhedralFan.supportFun_eq_of_satisfiesWallCrossing
      (isComplete_bierFan hK) (isSimplicial_bierFan hK) (hasRayGenerators_bierFan hK) hWC' v).1
    have hle := (Convex.mem_normalCone_iff_forall hSQ).mp hv x hx z hz
    rw [real_inner_comm (bierRayGen v) z, real_inner_comm (bierRayGen v) x, hze] at hle
    rw [real_inner_comm, hpe, le_antisymm (Convex.PolyhedralFan.mem_facetPolyhedron_iff.mp
      (hSQ hx) v) hle, inv_mul_cancel₀ (hh'_pos v).ne']
  have hmem_df {F : Set (ConvexBody.zeroSumSubspace n)} (hF : Convex.IsFace Q₀ F)
      {τ : BierExtendedFace K}
      (hnc : Convex.normalPointedCone Q₀ F hF.subset = bierCone τ) (v : bierVertices K) :
      p v ∈ Convex.dualFace P (e '' F) ↔ v.1 ∈ τ.toFinset := by
    rw [← bierRayGen_mem_bierCone_iff hK]; refine ⟨fun hpv ↦ ?_, fun hv ↦ ?_⟩
    · refine hnc ▸ Convex.mem_normalPointedCone_iff.mpr
        ((Convex.mem_normalCone_iff_forall hF.subset).mpr fun x hxF y hyQ₀ ↦ ?_)
      have heqx : ⟪bierRayGen v, x⟫ = h' v := by
        have h1 := hpv.2 (e x) ⟨x, hxF, rfl⟩
        rw [real_inner_comm, hpe, inv_mul_eq_one₀ (hh'_pos v).ne'] at h1; exact h1.symm
      rw [real_inner_comm (bierRayGen v) y, real_inner_comm (bierRayGen v) x, heqx]
      exact Convex.PolyhedralFan.mem_facetPolyhedron_iff.mp hyQ₀ v
    · exact hmem_e_df hF.subset (Convex.mem_normalPointedCone_iff.mp (hnc ▸ hv))
  have hp_ext (v : bierVertices K) : p v ∈ P.extremePoints ℝ ∧
      ∃ (G : Set (ConvexBody.zeroSumSubspace n)) (hG : Convex.IsFacet Q₀ G),
        Convex.normalPointedCone Q₀ G hG.isFace.subset = PointedCone.hull ℝ {bierRayGen v} ∧
        Convex.dualFace P (e '' G) = {p v} := by
    obtain ⟨G, hGf, hGne, hGeq⟩ := Convex.IsPolytope.mem_normalFan_cones.mp
      (hNFQ₀'.symm ▸ (hasRayGenerators_bierFan hK).ray_mem_cones v)
    have hs := hQ₀.finrank_vectorSpan_normalCone hGf hGne
    rw [← Convex.coe_normalPointedCone Q₀ G hGf.subset, ← hGeq, vectorSpan_pointedCone_eq_span,
      Submodule.span_span_of_tower, finrank_span_singleton
        ((hasRayGenerators_bierFan hK).ne_zero v)] at hs
    have hdimQ₀ := finrank_vectorSpan_of_interior_nonempty ⟨0, h0Q₀⟩
    have hG_fac : Convex.IsFacet Q₀ G :=
      Convex.isFacet_iff_finrank_vectorSpan.mpr ⟨hGf, hGne, by omega⟩
    obtain ⟨w, hw, hw_eq⟩ := Convex.exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet
      hQ' h0Q' ((Convex.isFacet_image_linearIsometryEquiv e Q₀ G).mpr hG_fac)
    have hpw : p v = w := Set.mem_singleton_iff.mp (hw_eq ▸ hmem_e_df hGf.subset
      (Convex.mem_normalPointedCone_iff.mp (hGeq ▸ PointedCone.subset_hull rfl)))
    exact ⟨hpw ▸ hw, G, hG_fac, hGeq.symm, hpw ▸ hw_eq⟩
  have hp_inj : Function.Injective p := fun v₁ v₂ h12 ↦ by
    obtain ⟨_, G₁, hG₁, hnc₁, hdf₁⟩ := hp_ext v₁; obtain ⟨_, G₂, hG₂, hnc₂, hdf₂⟩ := hp_ext v₂
    have hGe : G₁ = G₂ := Set.image_injective.mpr e.injective <| by
      rw [← hdd_Q' hG₁.isFace, ← hdd_Q' hG₂.isFace, hdf₁, hdf₂, h12]
    exact (hasRayGenerators_bierFan hK).injective_hull (hnc₁.symm.trans (hGe ▸ hnc₂))
  have hp_range : Set.range p = P.extremePoints ℝ := by
    refine Set.Subset.antisymm (by rintro _ ⟨v, rfl⟩; exact (hp_ext v).1) fun w hw ↦ ?_
    have hdw_fac : Convex.IsFacet Q' (Convex.dualFace Q' {w}) := by
      simpa [hPQ'] using Convex.isFacet_dualFace_singleton_of_mem_extremePoints hP_poly h0P hw
    let G := e.symm '' Convex.dualFace Q' {w}
    have hG_fac : Convex.IsFacet Q₀ G := by
      simpa [G, Q', Set.image_image] using
        (Convex.isFacet_image_linearIsometryEquiv e.symm Q' (Convex.dualFace Q' {w})).mpr hdw_fac
    have hGe : e '' G = Convex.dualFace Q' {w} := by simp [G, Set.image_image]
    obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hQ₀.existsUnique_unit_normal_of_isFacet ⟨0, h0Q₀⟩ hG_fac
    have hnc_mem : Convex.normalPointedCone Q₀ G hG_fac.isFace.subset ∈ (bierFan hK).cones :=
      hNFQ₀' ▸ Convex.IsPolytope.mem_normalFan_cones.mpr ⟨G, hG_fac.isFace, hG_fac.nonempty, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v : bierVertices K, bierRayGen v ∈ Convex.normalCone Q₀ G := by
      by_contra! hnone
      have hh := (hasRayGenerators_bierFan hK).cone_eq_hull hnc_mem
      rw [Set.image_eq_empty.mpr (Set.eq_empty_of_forall_notMem hnone)] at hh
      have hbot : Convex.normalCone Q₀ G = {0} := by
        simp [← Convex.coe_normalPointedCone Q₀ G hG_fac.isFace.subset, hh]
      have hu0 : u = 0 := Set.mem_singleton_iff.mp (hbot ▸ hu_mem); simp [hu0] at hu_norm
    have hdw : Convex.dualFace P (e '' G) = {w} := by
      rw [hGe]; exact hdd_P ((hP_poly.isFace_iff_isExtreme (convex_singleton w)).mpr
        (isExtreme_singleton.mpr hw))
    exact ⟨v, Set.mem_singleton_iff.mp (hdw ▸ hmem_e_df hG_fac.isFace.subset hv)⟩
  have hintP : (interior P).Nonempty := ⟨0, h0P⟩
  have hPs : Convex.IsSimplicialPolytope P := by
    rw [Convex.isSimplicialPolytope_iff_ncard_extremePoints]; refine ⟨hP_poly, fun G' hG' ↦ ?_⟩
    obtain ⟨q', hq', hq'_eq⟩ := by
      simpa [hPQ'] using
        Convex.exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP_poly h0P hG'
    let q := e.symm q'
    have hq_face : Convex.IsFace Q₀ {q} := by
      simpa [q] using hface_esymm ((hQ'.isFace_iff_isExtreme (convex_singleton q')).mpr
        (isExtreme_singleton.mpr hq'))
    obtain ⟨τ, hτ⟩ := (mem_bierFan_cones hK).mp (hNFQ₀' ▸
      Convex.IsPolytope.mem_normalFan_cones.mpr ⟨{q}, hq_face, Set.singleton_nonempty q, rfl⟩)
    have hτ_ch : (bierFan hK).IsChamber (bierCone τ) := by
      have hs := hQ₀.finrank_vectorSpan_normalCone hq_face (Set.singleton_nonempty q)
      rw [vectorSpan_singleton, finrank_bot, add_zero, ← Convex.coe_normalPointedCone Q₀ {q}
        (Convex.isFace_iff.mp hq_face).subset, ← hτ, vectorSpan_pointedCone_eq_span] at hs
      exact (Convex.PolyhedralFan.isChamber_iff).mpr ⟨(mem_bierFan_cones hK).mpr ⟨τ, rfl⟩, hs⟩
    have hG'_eq : G' = Convex.dualFace P (e '' {q}) := by
      rw [show e '' {q} = {q'} by simp [q], ← hq'_eq, hdd_P hG'.isFace]
    have hG'_ext : G'.extremePoints ℝ = p '' {v : bierVertices K | v.1 ∈ τ.toFinset} := by
      ext y; rw [hG'.isFace.extremePoints_eq, ← hp_range]
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨v, hvy⟩, hy⟩ ↦ ⟨v, (hmem_df hq_face hτ.symm v).mp (hG'_eq ▸ hvy ▸ hy), hvy⟩,
        fun ⟨v, hv, hvy⟩ ↦ ⟨⟨v, hvy⟩, hvy ▸ hG'_eq.symm ▸ (hmem_df hq_face hτ.symm v).mpr hv⟩⟩
    have himg_set : Subtype.val '' {v : bierVertices K | v.1 ∈ τ.toFinset} =
        (τ.toFinset : Set (Fin n ⊕ Fin n)) := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Subtype.exists]
      exact ⟨fun ⟨_, _, hx, rfl⟩ ↦ hx,
        fun hx ↦ ⟨x, mem_bierVertices_of_mem_toFinset τ hx, hx, rfl⟩⟩
    rw [hG'_ext, Set.ncard_image_of_injective _ hp_inj, ← Set.ncard_image_of_injective
      {v : bierVertices K | v.1 ∈ τ.toFinset} Subtype.val_injective, himg_set,
      Set.ncard_coe_finset]
    have hdimG' := hG'.finrank_vectorSpan
    rw [finrank_vectorSpan_of_interior_nonempty hintP, finrank_euclideanSpace_fin] at hdimG'
    have := (isChamber_bierCone_iff hK τ).mp hτ_ch; have := toFinset_card_add_rest_card τ; omega
  refine ⟨Q₀, hQ₀, h0Q₀, e, P, hPs, hintP, p, hp_inj, hp_range, hNFQ₀', rfl,
    SetLike.ext fun σ ↦ ?_⟩
  rw [mem_bierSphereAbstract_iff, Convex.mem_boundaryComplex_iff]; constructor
  · intro hσ
    have hσne : σ.Nonempty := Finset.map_nonempty.mp ((bierSphere K).isRelLowerSet_faces hσ).1
    let τ := (bierSphereOrderIsoExtendedFace K ⟨σ.map (Embedding.subtype _), hσ⟩).1
    have hτ_fin : τ.toFinset = σ.map (Embedding.subtype _) := by
      rw [BierExtendedFace.toFinset_def]; ext x; cases x <;> simp [τ]
    obtain ⟨F, hF, hFne, hF_eq⟩ := Convex.IsPolytope.mem_normalFan_cones.mp
      (hNFQ₀' ▸ (mem_bierFan_cones hK).mpr ⟨τ, rfl⟩)
    refine ⟨hσne, Convex.dualFace P (e '' F), Convex.isFace_dualFace_of_isPolytope hQ'
      (hface_e hF), fun heq ↦ ?_, fun _ ⟨v, hv, hvy⟩ ↦
        hvy ▸ (hmem_df hF hF_eq.symm v).mpr (hτ_fin ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩)⟩
    have hinv := hdd_Q' hF
    rw [show Convex.dualFace P (e '' F) = P from heq] at hinv
    have hdp : Convex.dualFace Q' P = ∅ := by
      ext z; simp only [Convex.mem_dualFace_iff, Set.mem_empty_iff_false, iff_false, not_and,
        not_forall]; exact fun _ ↦ ⟨0, interior_subset h0P, by simp⟩
    obtain ⟨y, hy⟩ := hFne; exact Set.notMem_empty (e y) (hdp ▸ hinv ▸ ⟨y, hy, rfl⟩)
  · rintro ⟨hσne, G', hG', hG'_neP, hsub⟩
    let F' := Convex.dualFace Q' G'
    have hF'_face : Convex.IsFace Q' F' := by
      simpa [hPQ'] using Convex.isFace_dualFace_of_isPolytope hP_poly hG'
    have hF'_ne : F'.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hinv := hdd_P hG'; change Convex.dualFace P F' = G' at hinv
      rw [hemp, Convex.dualFace_empty] at hinv; exact hG'_neP hinv.symm
    let F := e.symm '' F'; have hF_face : Convex.IsFace Q₀ F := hface_esymm hF'_face
    obtain ⟨τ, hτ⟩ := (mem_bierFan_cones hK).mp (hNFQ₀' ▸
      Convex.IsPolytope.mem_normalFan_cones.mpr ⟨F, hF_face, hF'_ne.image _, rfl⟩)
    have hG'_eq : G' = Convex.dualFace P (e '' F) := by
      simpa [F, Set.image_image] using (hdd_P hG').symm
    have hsub_τ : σ.map (Embedding.subtype _) ⊆ τ.toFinset := fun _ hx ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      exact (hmem_df hF_face hτ.symm v).mp (hG'_eq ▸ hsub ⟨v, hv, rfl⟩)
    have hτ_ne : τ ≠ ⊥ := fun hbot ↦ by
      obtain ⟨v, hv⟩ := hσne
      simpa [hbot, BierExtendedFace.toFinset_def] using hsub_τ (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
    exact ((bierSphere K).isRelLowerSet_faces (τ.toFinset_mem_bierSphere_iff.mpr hτ_ne)).2
      hsub_τ hσne.map

/-- **Theorem 18 (polytopal sphere realization, `bier_fans-3.tex:619-620`)**: if `2 ≤ n`,
`K` is proper, and `K` admits a $K$-submodular function `f`, then `bierSphereAbstract K` is a
polytopal `(n - 2)`-sphere. -/
theorem isPolytopalSphere_bierSphereAbstract_of_isKSubmodular {n : ℕ} (hn : 2 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {f : bierVertices K → ℝ} (hf : IsKSubmodular K f) :
    (bierSphereAbstract K).IsPolytopalSphere (n - 2) := by
  obtain ⟨_, _, _, _, P, hPs, hintP, p, hp_inj, hp_range, _, _, hbc⟩ :=
    exists_polar_realization_of_isKSubmodular hn hK hf
  exact ⟨P, hPs, hintP, p, hp_inj, hp_range, hbc⟩

end KSubmodular

/-! ### 2. Generalized permutahedra and threshold complexes (Corollary 19) -/

section ThresholdAndGeneralizedPermutahedron

open PaperLib

/-- Any full-dimensional polytope `Q₀ ⊆ ConvexBody.zeroSumSubspace n` whose normal fan is
`bierFan hK` embeds via `(ConvexBody.zeroSumSubspace n).subtype` into `EuclideanSpace ℝ (Fin n)`
as a generalized permutahedron. -/
theorem isGeneralizedPermutahedron_subtype_image_of_normalFan_bierFan {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {Q₀ : Set (ConvexBody.zeroSumSubspace n)} (hQ₀ : Convex.IsPolytope Q₀)
    (hInt : (interior Q₀).Nonempty) (hNF : hQ₀.normalFan hInt = bierFan hK) :
    GeneralizedPermutahedron.IsGeneralizedPermutahedron
      ((ConvexBody.zeroSumSubspace n).subtype '' Q₀) := by
  classical
  let Q : Set (EuclideanSpace ℝ (Fin n)) := (ConvexBody.zeroSumSubspace n).subtype '' Q₀
  obtain ⟨hn, _⟩ := isProperComplex_iff.mp hK; have hn0 : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨x₀, hx₀⟩ := hInt
  refine ⟨isPolytope_image_linearMap (ConvexBody.zeroSumSubspace n).subtype hQ₀,
    ⟨x₀.1, x₀, interior_subset hx₀, rfl⟩, fun σ ↦ ?_⟩
  let π : Equiv.Perm (Fin n) := (finCongr (Fintype.card_fin n)).symm.trans σ
  obtain ⟨τ, ⟨_, hle⟩, -⟩ := existsUnique_facet_braidPermCone_le_bierCone hK π
  obtain ⟨F, hF, ⟨w₀, hw₀F⟩, hF_eq⟩ := Convex.IsPolytope.mem_normalFan_cones.mp
    (hNF ▸ ((mem_bierFan_cones hK).mpr ⟨τ, rfl⟩))
  have hw₀Q₀ : w₀ ∈ Q₀ := hF.subset hw₀F
  refine ⟨w₀.1, ⟨w₀, hw₀Q₀, rfl⟩, fun y hy ↦ ?_⟩
  let c : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, y j
  let z₀ : EuclideanSpace ℝ (Fin n) := y - c • GeneralizedPermutahedron.allOnes (Fin n)
  have hz₀_mem : z₀ ∈ ConvexBody.zeroSumSubspace n := by
    rw [ConvexBody.mem_zeroSumSubspace]
    simp only [z₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      GeneralizedPermutahedron.allOnes_apply, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]
    field_simp [hn0]; ring
  let z : ConvexBody.zeroSumSubspace n := ⟨z₀, hz₀_mem⟩
  have hz_perm : z ∈ braidPermCone π := by
    rw [mem_braidPermCone_iff]; intro a b hab
    have hmon := GeneralizedPermutahedron.mem_weylChamber_iff.mp hy
      (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hab) :
        (finCongr (Fintype.card_fin n)).symm a ≤ (finCongr (Fintype.card_fin n)).symm b)
    dsimp only [Function.comp_apply] at hmon
    simp only [z, z₀, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      GeneralizedPermutahedron.allOnes_apply, mul_one, π, Equiv.trans_apply]
    linarith
  have hz_nc : z ∈ Convex.normalCone Q₀ {w₀} := Convex.normalCone_antitone Q₀
    (Set.singleton_subset_iff.mpr hw₀F) (Convex.mem_normalPointedCone_iff.mp (hF_eq ▸ hle hz_perm))
  have hsub : ({w₀.1} : Set (EuclideanSpace ℝ (Fin n))) ⊆ Q :=
    Set.singleton_subset_iff.mpr ⟨w₀, hw₀Q₀, rfl⟩
  rw [Convex.mem_normalCone_iff_forall hsub]
  rintro _ rfl _ ⟨x, hxQ₀, rfl⟩
  have hle_z := (Convex.mem_normalCone_iff_forall (Set.singleton_subset_iff.mpr hw₀Q₀)).mp
    hz_nc w₀ rfl x hxQ₀
  have hinner (u : ConvexBody.zeroSumSubspace n) : ⟪u.1, y⟫ = ⟪u, z⟫ := by
    rw [show y = z.1 + c • GeneralizedPermutahedron.allOnes (Fin n) by simp [z, z₀],
      inner_add_right, real_inner_smul_right, GeneralizedPermutahedron.inner_allOnes_right,
      ConvexBody.mem_zeroSumSubspace.mp u.2, mul_zero, add_zero]; rfl
  rw [Submodule.coe_subtype, hinner x, hinner w₀]; exact hle_z

/-- Threshold complex `T_{μ_L < ν} = {I ⊆ Fin n | I.Nonempty ∧ ∑ i ∈ I, L i < ν}` for
nonnegative weights `L : Fin n → ℝ`. -/
def thresholdComplex {n : ℕ} (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (nu : ℝ) :
    PreAbstractSimplicialComplex (Fin n) where
  faces := {S : Finset (Fin n) | S.Nonempty ∧ ∑ i ∈ S, L i < nu}
  isRelLowerSet_faces := fun {_} ⟨hS, hlt⟩ ↦ ⟨hS, fun _ hsub hne ↦
    ⟨hne, (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hL i).trans_lt hlt⟩⟩

theorem thresholdComplex_def {n : ℕ} (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (nu : ℝ) :
    (thresholdComplex L hL nu).faces =
      {S : Finset (Fin n) | S.Nonempty ∧ ∑ i ∈ S, L i < nu} := by rfl

@[simp]
theorem mem_thresholdComplex_iff {n : ℕ} {L : Fin n → ℝ} {hL : ∀ i, 0 ≤ L i} {nu : ℝ}
    {S : Finset (Fin n)} :
    S ∈ thresholdComplex L hL nu ↔ S.Nonempty ∧ ∑ i ∈ S, L i < nu := by rfl

theorem coe_mem_faceIdeal_thresholdComplex_iff {n : ℕ} {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i)
    {nu : ℝ} (hnu : 0 < nu) {S : Finset (Fin n)} :
    (S : Set (Fin n)) ∈ (thresholdComplex L hL nu).faceIdeal ↔ ∑ i ∈ S, L i < nu := by
  rw [PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff, mem_thresholdComplex_iff]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hnu
  · simp [hne, hne.ne_empty]

theorem isProperComplex_thresholdComplex {n : ℕ} (hn : 1 ≤ n) {L : Fin n → ℝ}
    (hL : ∀ i, 0 ≤ L i) (hsum : ∑ i, L i = 1) {nu : ℝ} (hnu1 : nu ≤ 1) :
    IsProperComplex (thresholdComplex L hL nu) := by
  rw [isProperComplex_iff, mem_thresholdComplex_iff, not_and]
  exact ⟨hn, fun _ hlt ↦ by linarith⟩

/-- For generic threshold `nu > 0` (`∑ i ∈ I, L i ≠ nu` for all `I`) with `∑ i, L i = 1`, the
Alexander dual of `thresholdComplex L hL nu` equals `thresholdComplex L hL (1 - nu)`. -/
theorem alexanderDual_thresholdComplex {n : ℕ} {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i)
    (hsum : ∑ i, L i = 1) {nu : ℝ} (hnu : 0 < nu)
    (hgen : ∀ I : Finset (Fin n), ∑ i ∈ I, L i ≠ nu) :
    (thresholdComplex L hL nu).alexanderDual = thresholdComplex L hL (1 - nu) := by
  refine SetLike.ext fun S ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_alexanderDual_compl_iff, mem_thresholdComplex_iff,
    mem_thresholdComplex_iff, not_and, not_lt]
  have hcomp : ∑ i ∈ Sᶜ, L i = 1 - ∑ i ∈ S, L i := by
    have := Finset.sum_add_sum_compl S L; linarith
  refine and_congr_right fun _ ↦ ⟨fun ⟨hne, hle⟩ ↦ ?_, fun hlt ↦ ⟨fun hu ↦ ?_, fun _ ↦ ?_⟩⟩
  · have hge := hle (Finset.nonempty_iff_ne_empty.mpr fun hc ↦
      hne (by rw [← compl_compl S, hc, Finset.compl_empty]))
    have hlt : nu < ∑ i ∈ Sᶜ, L i := lt_of_le_of_ne hge (hgen Sᶜ).symm
    linarith
  · subst hu; linarith
  · linarith

/-- Any threshold complex with `0 < nu ≤ 1` coincides with a generic threshold complex for some
`nu' ∈ (0, 1)` avoiding all subset sums `∑ i ∈ I, L i`. -/
theorem exists_thresholdComplex_eq_generic {n : ℕ} {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i)
    {nu : ℝ} (hnu0 : 0 < nu) (hnu1 : nu ≤ 1) :
    ∃ nu' : ℝ, 0 < nu' ∧ nu' < 1 ∧ (∀ I : Finset (Fin n), ∑ i ∈ I, L i ≠ nu') ∧
      thresholdComplex L hL nu = thresholdComplex L hL nu' := by
  classical
  let s : Finset (Finset (Fin n)) := Finset.univ.filter fun I ↦ ∑ i ∈ I, L i < nu
  have h0s : ∅ ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hnu0⟩
  let vals := s.image fun I ↦ ∑ i ∈ I, L i
  have hvals : vals.Nonempty := ⟨∑ i ∈ ∅, L i, Finset.mem_image_of_mem _ h0s⟩
  let M : ℝ := vals.max' hvals
  have hM_nn : 0 ≤ M := Finset.le_max' vals 0 (Finset.mem_image.mpr ⟨∅, h0s, Finset.sum_empty⟩)
  have hM_lt : M < nu := (Finset.max'_lt_iff vals hvals).mpr fun _ hv ↦ by
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hv; exact (Finset.mem_filter.mp hI).2
  have hmem_le (I : Finset (Fin n)) (hlt : ∑ i ∈ I, L i < nu) : ∑ i ∈ I, L i ≤ M :=
    Finset.le_max' vals _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
  refine ⟨(M + nu) / 2, by linarith, by linarith, fun I hEq ↦ ?_, SetLike.ext fun S ↦ ?_⟩
  · by_cases hlt : ∑ i ∈ I, L i < nu <;> [have := hmem_le I hlt; skip] <;> linarith
  · exact and_congr_right fun _ ↦ ⟨fun hlt ↦ by linarith [hmem_le S hlt], fun hlt ↦ by linarith⟩

/-- Threshold weight vector `f(i) = (1 - ν) Lᵢ`, `f(j̄) = ν Lⱼ`
(Eq. (25), `bier_fans-3.tex:656`). -/
def thresholdWeight {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (L : Fin n → ℝ)
    (nu : ℝ) (v : bierVertices K) : ℝ :=
  Sum.elim (fun i ↦ (1 - nu) * L i) (fun j ↦ nu * L j) v.1

theorem thresholdWeight_def {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (L : Fin n → ℝ)
    (nu : ℝ) (v : bierVertices K) :
    thresholdWeight L nu v = Sum.elim (fun i ↦ (1 - nu) * L i) (fun j ↦ nu * L j) v.1 := by
  rfl

@[simp]
theorem thresholdWeight_apply_inl {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (L : Fin n → ℝ) (nu : ℝ) {i : Fin n} (hi : Sum.inl i ∈ bierVertices K) :
    thresholdWeight L nu ⟨.inl i, hi⟩ = (1 - nu) * L i := by rfl

@[simp]
theorem thresholdWeight_apply_inr {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (L : Fin n → ℝ) (nu : ℝ) {j : Fin n} (hj : Sum.inr j ∈ bierVertices K) :
    thresholdWeight L nu ⟨.inr j, hj⟩ = nu * L j := by rfl

/-- For strictly positive `L` with `∑ L = 1` and generic `ν > 0`, `thresholdWeight L ν` is
$K$-submodular for `K = thresholdComplex L _ ν`. -/
theorem isKSubmodular_thresholdWeight {n : ℕ} {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (hsum : ∑ i, L i = 1) {nu : ℝ} (hnu0 : 0 < nu)
    (hgen : ∀ I : Finset (Fin n), ∑ i ∈ I, L i ≠ nu) :
    IsKSubmodular (thresholdComplex L (fun i ↦ (hL i).le) nu) (thresholdWeight L nu) := by
  let K := thresholdComplex L (fun i ↦ (hL i).le) nu
  have hinl (S : Finset (Fin n)) (hS : (S : Set (Fin n)) ∈ K.faceIdeal) (i : Fin n) (hi : i ∈ S) :
      vertVal (thresholdWeight L nu) (.inl i) = (1 - nu) * L i :=
    vertVal_of_mem _ (mem_bierVertices_inl_of_ideal hS hi)
  have hinr (Y : Finset (Fin n)) (hYne : Y.Nonempty) (hY : Y ∉ K) (j : Fin n) (hj : j ∉ Y) :
      vertVal (thresholdWeight L nu) (.inr j) = nu * L j :=
    vertVal_of_mem _ (mem_bierVertices_inr_of_notMem_subset hYne hY hj)
  refine ⟨fun X c₁ c₂ hLcfg ↦ ?_, fun X c₁ c₂ hVcfg ↦ ?_, fun X c₁ c₂ hXcfg ↦ ?_⟩
  · rw [isLambdaConfig_iff] at hLcfg
    let Y := X ∪ {c₁, c₂}; have hYne : Y.Nonempty := ⟨c₁, by simp [Y]⟩
    have hc₁ := hinl _ (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr
      (.inr hLcfg.2.2.2.2.1)) c₁ (Finset.mem_insert_self _ _)
    have hc₂ := hinl _ (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr
      (.inr hLcfg.2.2.2.2.2.1)) c₂ (Finset.mem_insert_self _ _)
    have hsX : ∑ i ∈ X, vertVal (thresholdWeight L nu) (.inl i) = ∑ i ∈ X, (1 - nu) * L i :=
      Finset.sum_congr rfl fun i hi ↦ hinl X hLcfg.2.2.2.1 i hi
    have hsYc : ∑ j ∈ Yᶜ, vertVal (thresholdWeight L nu) (.inr j) = ∑ j ∈ Yᶜ, nu * L j :=
      Finset.sum_congr rfl fun j hj ↦ hinr Y hYne hLcfg.2.2.2.2.2.2 j (Finset.mem_compl.mp hj)
    have hSY := sum_partition_four L X hLcfg.1 hLcfg.2.1 hLcfg.2.2.1
    have h1 : ∑ i ∈ Y, L i = L c₁ + L c₂ + ∑ i ∈ X, L i := by
      rw [Finset.sum_union (Finset.disjoint_insert_right.mpr
        ⟨hLcfg.2.1, Finset.disjoint_singleton_right.mpr hLcfg.2.2.1⟩),
        Finset.sum_pair hLcfg.1]; ring
    have hge : nu ≤ ∑ i ∈ Y, L i := by
      by_contra! hlt; exact hLcfg.2.2.2.2.2.2 ((mem_thresholdComplex_iff).mpr ⟨hYne, hlt⟩)
    have hmuY : nu < L c₁ + L c₂ + ∑ i ∈ X, L i := h1 ▸ lt_of_le_of_ne hge (hgen Y).symm
    have hYc : ∑ j ∈ Yᶜ, L j = 1 - (L c₁ + L c₂ + ∑ i ∈ X, L i) := by linarith
    rw [hc₁, hc₂, hsX, hsYc, ← Finset.mul_sum, ← Finset.mul_sum, hYc]; nlinarith
  · rw [isVConfig_iff] at hVcfg
    let Y := X ∪ {c₁, c₂}; have hYne : Y.Nonempty := ⟨c₁, by simp [Y]⟩
    have hc₁ := hinr _ (Finset.insert_nonempty _ _) hVcfg.2.2.2.2.2.1 c₁
      (fun h ↦ (Finset.mem_insert.mp h).elim hVcfg.1 hVcfg.2.1)
    have hc₂ := hinr _ (Finset.insert_nonempty _ _) hVcfg.2.2.2.2.1 c₂
      (fun h ↦ (Finset.mem_insert.mp h).elim hVcfg.1.symm hVcfg.2.2.1)
    have hsX : ∑ i ∈ X, vertVal (thresholdWeight L nu) (.inl i) = ∑ i ∈ X, (1 - nu) * L i :=
      Finset.sum_congr rfl fun i hi ↦ hinl X hVcfg.2.2.2.1 i hi
    have hsYc : ∑ j ∈ Yᶜ, vertVal (thresholdWeight L nu) (.inr j) = ∑ j ∈ Yᶜ, nu * L j :=
      Finset.sum_congr rfl fun j hj ↦ hinr Y hYne hVcfg.2.2.2.2.2.2 j (Finset.mem_compl.mp hj)
    have hSY := sum_partition_four L X hVcfg.1 hVcfg.2.1 hVcfg.2.2.1
    have hmuX : ∑ i ∈ X, L i < nu :=
      (coe_mem_faceIdeal_thresholdComplex_iff (fun i ↦ (hL i).le) hnu0).mp hVcfg.2.2.2.1
    have hYc : L c₁ + L c₂ + ∑ j ∈ Yᶜ, L j = 1 - ∑ i ∈ X, L i := by linarith
    rw [hc₁, hc₂, hsX, hsYc, ← Finset.mul_sum, ← Finset.mul_sum,
      show nu * L c₁ + nu * L c₂ + nu * ∑ j ∈ Yᶜ, L j =
        nu * (L c₁ + L c₂ + ∑ j ∈ Yᶜ, L j) by ring, hYc]; nlinarith
  · rw [isXConfig_iff] at hXcfg
    have hc₂L := hinl _ (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr
      (.inr hXcfg.2.2.2.2.1)) c₂ (Finset.mem_insert_self _ _)
    have hc₂R := hinr _ (Finset.insert_nonempty _ _) hXcfg.2.2.2.2.2.1 c₂
      (fun h ↦ (Finset.mem_insert.mp h).elim hXcfg.1.symm hXcfg.2.2.1)
    rw [hc₂L, hc₂R]; linarith [hL c₂]

/-- **Corollary 19 (polytopality of threshold Bier spheres, `bier_fans-3.tex:650`)**: for `2 ≤ n`,
strictly positive weights `L`, and `0 < ν ≤ 1`, `bierSphereAbstract (thresholdComplex L _ ν)`
is a polytopal `(n - 2)`-sphere. -/
theorem isPolytopalSphere_bierSphereAbstract_thresholdComplex {n : ℕ} (hn : 2 ≤ n)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i) (hsum : ∑ i, L i = 1)
    {nu : ℝ} (hnu0 : 0 < nu) (hnu1 : nu ≤ 1) :
    (bierSphereAbstract (thresholdComplex L (fun i ↦ (hL i).le) nu)).IsPolytopalSphere (n - 2) := by
  obtain ⟨nu', hnu0', hnu1', hgen, hKeq⟩ :=
    exists_thresholdComplex_eq_generic (fun i ↦ (hL i).le) hnu0 hnu1
  rw [hKeq]
  exact isPolytopalSphere_bierSphereAbstract_of_isKSubmodular hn
    (isProperComplex_thresholdComplex (by omega) (fun i ↦ (hL i).le) hsum hnu1'.le)
    (isKSubmodular_thresholdWeight hL hsum hnu0' hgen)

/-- **Corollary 19 (generalized permutohedron polar realization, `bier_fans-3.tex:650-665`)**:
the Bier sphere of any threshold complex (`2 ≤ n`) is the boundary complex of a simplicial
polytope `P` realized as the polar dual `(e '' Q₀)°` of a generalized permutohedron
`(ConvexBody.zeroSumSubspace n).subtype '' Q₀`. -/
theorem exists_generalizedPermutahedron_polar_thresholdComplex {n : ℕ} (hn : 2 ≤ n)
    {L : Fin n → ℝ} (hL : ∀ i, 0 < L i) (hsum : ∑ i, L i = 1)
    {nu : ℝ} (hnu0 : 0 < nu) (hnu1 : nu ≤ 1) :
    let K := thresholdComplex L (fun i ↦ (hL i).le) nu
    ∃ (Q₀ : Set (ConvexBody.zeroSumSubspace n)) (_ : Convex.IsPolytope Q₀)
      (_ : (0 : ConvexBody.zeroSumSubspace n) ∈ interior Q₀)
      (e : ConvexBody.zeroSumSubspace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 2 + 1)))
      (P : Set (EuclideanSpace ℝ (Fin (n - 2 + 1))))
      (hPs : Convex.IsSimplicialPolytope P) (hintP : (interior P).Nonempty)
      (p : bierVertices K → EuclideanSpace ℝ (Fin (n - 2 + 1)))
      (hp_inj : Function.Injective p) (hp_range : Set.range p = P.extremePoints ℝ),
      GeneralizedPermutahedron.IsGeneralizedPermutahedron
        ((ConvexBody.zeroSumSubspace n).subtype '' Q₀) ∧
      P = InnerProductSpace.oneSidedPolar (e '' Q₀) ∧
      bierSphereAbstract K = Convex.boundaryComplex P p hPs.isPolytope hintP hp_inj hp_range := by
  dsimp only
  obtain ⟨nu', hnu0', hnu1', hgen, hKeq⟩ :=
    exists_thresholdComplex_eq_generic (fun i ↦ (hL i).le) hnu0 hnu1
  rw [hKeq]
  have hK' := isProperComplex_thresholdComplex (by omega) (fun i ↦ (hL i).le) hsum hnu1'.le
  obtain ⟨Q₀, hQ₀, h0Q₀, e, P, hPs, hintP, p, hp_inj, hp_range, hNF, hP_eq, hbc⟩ :=
    exists_polar_realization_of_isKSubmodular hn hK'
      (isKSubmodular_thresholdWeight hL hsum hnu0' hgen)
  exact ⟨Q₀, hQ₀, h0Q₀, e, P, hPs, hintP, p, hp_inj, hp_range,
    isGeneralizedPermutahedron_subtype_image_of_normalFan_bierFan hK' hQ₀ ⟨0, h0Q₀⟩ hNF, hP_eq, hbc⟩

end ThresholdAndGeneralizedPermutahedron

end Papers.arxiv_2108_00618
