module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Löhne, Fangyuan Zhao, Lizhen Shao,
   "On the approximation error for approximating convex bodies using multiobjective
   optimization", arXiv:2103.06613, https://arxiv.org/abs/2103.06613, DOI:
   https://doi.org/10.23952/asvao.3.2021.3.08. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Exposed
public import Papers.arxiv_2103_06613.ProblemSetup

import Mathlib.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Geometric Duality Theorem (`thm:duality`)

Formalization of Heyde's Geometric Duality Theorem (`` in §2 of
Löhne–Zhao–Shao, `arXiv:2103.06613`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), establishing an inclusion-reversing bijection via `dualityMap` (`Ψ`) and
`invDualityMap` (`Ψ⁻¹`) between nonempty `K`-maximal exposed faces of the geometric dual lower
image `D = mocpLowerImage S` and nonempty weakly minimal exposed faces of the primal upper image
`P = upperImage S`.

## Main declarations

- `Papers.arxiv_2103_06613.IsWeaklyMinimalExposedFace`
- `Papers.arxiv_2103_06613.isWeaklyMinimalExposedFace_iff_weaklyMinimal`
- `Papers.arxiv_2103_06613.IsKMaximalExposedFace`
- `Papers.arxiv_2103_06613.dualityMap_mem_weaklyMinimalExposedFace`
- `Papers.arxiv_2103_06613.invDualityMap_mem_kMaximalExposedFace`
- `Papers.arxiv_2103_06613.invDualityMap_dualityMap`
- `Papers.arxiv_2103_06613.dualityMap_invDualityMap`
- `Papers.arxiv_2103_06613.dualityMap_subset_iff_superset`
- `Papers.arxiv_2103_06613.thm_duality`

## Source correspondence

- `main.tex` §2 (``, Heyde 2013).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_06613

open Set
open scoped BigOperators Pointwise RealInnerProductSpace

/-! ### Weakly minimal and K-maximal exposed faces -/

section ExposedFaces

/-- A nonempty exposed face `F` of `P ⊆ ℝ^{q+1}` is weakly minimal if none of its points lie
in `interior P`. -/
def IsWeaklyMinimalExposedFace (q : ℕ) (P F : Set (EuclideanSpace ℝ (Fin (q + 1)))) : Prop :=
  F.Nonempty ∧ IsExposed ℝ P F ∧ ∀ y ∈ F, y ∉ interior P

/-- Definitional equality for `IsWeaklyMinimalExposedFace`. -/
theorem isWeaklyMinimalExposedFace_def (q : ℕ) (P F : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    IsWeaklyMinimalExposedFace q P F =
      (F.Nonempty ∧ IsExposed ℝ P F ∧ ∀ y ∈ F, y ∉ interior P) := by rfl

/-- Characterization of `IsWeaklyMinimalExposedFace`. -/
@[simp, grind =]
theorem isWeaklyMinimalExposedFace_iff {q : ℕ}
    {P F : Set (EuclideanSpace ℝ (Fin (q + 1)))} :
    IsWeaklyMinimalExposedFace q P F ↔
      F.Nonempty ∧ IsExposed ℝ P F ∧ ∀ y ∈ F, y ∉ interior P := by rfl

/-- A point `y` lies outside `interior (upperImage S)` iff no point `z ∈ upperImage S` is
strictly below `y` in every coordinate. -/
theorem not_mem_interior_upperImage_iff {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} {y : EuclideanSpace ℝ (Fin (q + 1))} :
    y ∉ interior (upperImage S) ↔ ∀ z ∈ upperImage S, ∃ i, y i ≤ z i := by
  constructor
  · intro hy z hz
    by_contra hlt
    push Not at hlt
    let U : Set (EuclideanSpace ℝ (Fin (q + 1))) := {w | ∀ i, z i < w i}
    have hU_open : IsOpen U := by
      have hU_eq : U = ⋂ i : Fin (q + 1), {w : EuclideanSpace ℝ (Fin (q + 1)) | z i < w i} := by
        ext w; simp [U]
      rw [hU_eq]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
    have hU_sub : U ⊆ upperImage S := by
      intro w hw
      rw [mem_upperImage_iff] at hz ⊢
      obtain ⟨s, hs, hsz⟩ := hz
      exact ⟨s, hs, fun i ↦ (hsz i).trans (hw i).le⟩
    exact hy (interior_maximal hU_sub hU_open hlt)
  · intro hmin hy
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    have hnorm_pos : 0 < ‖allOnes (q + 1)‖ := by
      rw [norm_pos_iff]
      intro h0
      have h1 :
          allOnes (q + 1) (Fin.last q) = (0 : EuclideanSpace ℝ (Fin (q + 1))) (Fin.last q) :=
        congrArg (fun v ↦ v (Fin.last q)) h0
      simp at h1
    let δ : ℝ := ε / (2 * ‖allOnes (q + 1)‖)
    have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
    let z : EuclideanSpace ℝ (Fin (q + 1)) := y - δ • allOnes (q + 1)
    have hz_ball : z ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hz_sub : z - y = -(δ • allOnes (q + 1)) := by
        dsimp [z]
        abel
      rw [hz_sub, norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      have hmul : δ * ‖allOnes (q + 1)‖ = ε / 2 := by
        dsimp [δ]
        field_simp [hnorm_pos.ne']
      linarith
    have hzP : z ∈ upperImage S := interior_subset (hball hz_ball)
    obtain ⟨i, hi⟩ := hmin z hzP
    have hzi : z i = y i - δ := by simp [z]
    linarith

/-- For an upper image `P = upperImage S`, `y ∈ P` is outside `interior P` iff `y` is weakly
minimal in `P`. -/
theorem mem_upperImage_not_mem_interior_iff {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} {y : EuclideanSpace ℝ (Fin (q + 1))} :
    y ∈ upperImage S ∧ y ∉ interior (upperImage S) ↔
      y ∈ upperImage S ∧ ∀ z ∈ upperImage S, ∃ i, y i ≤ z i := by
  simp [not_mem_interior_upperImage_iff]

/-- Weakly minimal exposed faces of `upperImage S` coincide with nonempty exposed faces whose
points are weakly minimal in `upperImage S`. -/
theorem isWeaklyMinimalExposedFace_iff_weaklyMinimal {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} {F : Set (EuclideanSpace ℝ (Fin (q + 1)))} :
    IsWeaklyMinimalExposedFace q (upperImage S) F ↔
      F.Nonempty ∧ IsExposed ℝ (upperImage S) F ∧
        ∀ y ∈ F, ∀ z ∈ upperImage S, ∃ i, y i ≤ z i := by
  simp [not_mem_interior_upperImage_iff]

/-- A nonempty exposed face `FStar` of `D ⊆ ℝ^{q+1}` is `K`-maximal if no point of `FStar`
can be strictly increased in the last coordinate while remaining in `D`. -/
def IsKMaximalExposedFace (q : ℕ) (D FStar : Set (EuclideanSpace ℝ (Fin (q + 1)))) : Prop :=
  FStar.Nonempty ∧ IsExposed ℝ D FStar ∧
    ∀ yStar ∈ FStar, ∀ r : ℝ, 0 < r → yStar + EuclideanSpace.single (Fin.last q) r ∉ D

/-- Definitional equality for `IsKMaximalExposedFace`. -/
theorem isKMaximalExposedFace_def (q : ℕ) (D FStar : Set (EuclideanSpace ℝ (Fin (q + 1)))) :
    IsKMaximalExposedFace q D FStar =
      (FStar.Nonempty ∧ IsExposed ℝ D FStar ∧
        ∀ yStar ∈ FStar, ∀ r : ℝ, 0 < r → yStar + EuclideanSpace.single (Fin.last q) r ∉ D) := by
  rfl

/-- Characterization of `IsKMaximalExposedFace`. -/
@[simp, grind =]
theorem isKMaximalExposedFace_iff {q : ℕ}
    {D FStar : Set (EuclideanSpace ℝ (Fin (q + 1)))} :
    IsKMaximalExposedFace q D FStar ↔
      FStar.Nonempty ∧ IsExposed ℝ D FStar ∧
        ∀ yStar ∈ FStar, ∀ r : ℝ, 0 < r → yStar + EuclideanSpace.single (Fin.last q) r ∉ D := by
  rfl

end ExposedFaces

/-! ### Helper lemmas for geometric duality -/

section Helpers

private lemma apply_eq_sum_single {d : ℕ} (l : StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    l z = ∑ i : Fin d, z i * l (EuclideanSpace.single i (1 : ℝ)) := by
  have hdecomp : z = ∑ i : Fin d, z i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [hdecomp, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [map_smul, smul_eq_mul]

private lemma sub_single_last_mem_mocpLowerImage {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hSne : S.Nonempty) (hScomp : IsCompact S)
    {z : EuclideanSpace ℝ (Fin (q + 1))} (hz : z ∈ mocpLowerImage S) {r : ℝ} (hr : 0 ≤ r) :
    z - EuclideanSpace.single (Fin.last q) r ∈ mocpLowerImage S := by
  obtain ⟨hzT, hcoupl⟩ := (mem_mocpLowerImage_iff hSne hScomp).mp hz
  have hdw : dualWeight q (z - EuclideanSpace.single (Fin.last q) r) = dualWeight q z := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [dualWeight_apply_last, PiLp.sub_apply, Fin.castSucc_ne_last]
    · simp [dualWeight_apply_castSucc, PiLp.sub_apply, Fin.castSucc_ne_last]
  refine (mem_mocpLowerImage_iff hSne hScomp).mpr ⟨mem_dualFeasibleRegion_iff.mpr fun i ↦ ?_,
    fun s hs ↦ ?_⟩
  · rw [hdw]
    exact (mem_dualFeasibleRegion_iff.mp hzT) i
  · rw [coupling_sub_single_last_right]
    exact add_nonneg (hcoupl s hs) hr

private lemma coupling_right_affineMap {q : ℕ} (z : EuclideanSpace ℝ (Fin (q + 1))) :
    ∃ g : EuclideanSpace ℝ (Fin (q + 1)) →ᵃ[ℝ] ℝ,
      ∀ yStar, g yStar = coupling q z yStar := by
  refine ⟨{
    toFun := fun yStar ↦ coupling q z yStar
    linear := -(couplingRightDual q z).toLinearMap
    map_vadd' := fun p v ↦ by
      simp only [vadd_eq_add, coupling_eq_sub_couplingRightDual, map_add,
        LinearMap.neg_apply, ContinuousLinearMap.coe_coe]
      ring }, fun _ ↦ rfl⟩

private lemma coupling_left_affineMap {q : ℕ} (yStar : EuclideanSpace ℝ (Fin (q + 1))) :
    ∃ g : EuclideanSpace ℝ (Fin (q + 1)) →ᵃ[ℝ] ℝ,
      ∀ z, g z = coupling q z yStar := by
  refine ⟨{
    toFun := fun z ↦ coupling q z yStar
    linear := (innerSL ℝ (dualWeight q yStar)).toLinearMap
    map_vadd' := fun p v ↦ by
      simp only [vadd_eq_add, coupling_def, inner_add_right,
        ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      ring }, fun _ ↦ rfl⟩

private lemma exists_primal_exposing_kMaximalExposedFace {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hSne : S.Nonempty) (hScomp : IsCompact S)
    {FStar : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hFStar : IsKMaximalExposedFace q (mocpLowerImage S) FStar) :
    ∃ y : EuclideanSpace ℝ (Fin (q + 1)),
      (∀ z ∈ mocpLowerImage S, 0 ≤ coupling q y z) ∧
        FStar = invDualityMap q (mocpLowerImage S) {y} := by
  let E := EuclideanSpace ℝ (Fin (q + 1))
  let D := mocpLowerImage S
  obtain ⟨hF_ne, hF_exp, hF_kmax⟩ := isKMaximalExposedFace_iff.mp hFStar
  obtain ⟨l, hF_eq⟩ := hF_exp hF_ne
  obtain ⟨z₀, hz₀⟩ := hF_ne
  rw [hF_eq] at hz₀
  have hz₀D : z₀ ∈ D := hz₀.1
  have hz₀_max : ∀ w ∈ D, l w ≤ l z₀ := hz₀.2
  let eLast : E := EuclideanSpace.single (Fin.last q) (1 : ℝ)
  have hsub_mem : z₀ - eLast ∈ D :=
    sub_single_last_mem_mocpLowerImage hSne hScomp hz₀D zero_le_one
  have hl_eLast_nn : 0 ≤ l eLast := by
    have hle := hz₀_max (z₀ - eLast) hsub_mem
    rw [map_sub] at hle
    linarith
  have hl_eLast_pos : 0 < l eLast := by
    refine lt_of_le_of_ne hl_eLast_nn fun h0 ↦ ?_
    have hsubF : z₀ - eLast ∈ FStar := by
      rw [hF_eq]
      refine ⟨hsub_mem, fun w hw ↦ ?_⟩
      rw [map_sub, ← h0, sub_zero]
      exact hz₀_max w hw
    have hnot := hF_kmax (z₀ - eLast) hsubF 1 zero_lt_one
    have hadd_eq : z₀ - eLast + EuclideanSpace.single (Fin.last q) (1 : ℝ) = z₀ :=
      sub_add_cancel z₀ eLast
    rw [hadd_eq] at hnot
    exact hnot hz₀D
  let c : ℝ := l eLast
  let a : ℝ := l z₀ / c
  let y : E := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
    (fun i : Fin q ↦ a - l (EuclideanSpace.single i.castSucc (1 : ℝ)) / c) a)
  have hy_last : y (Fin.last q) = a := by simp [y, Fin.snoc_last]
  have hy_cast : ∀ i : Fin q,
      y i.castSucc = a - l (EuclideanSpace.single i.castSucc (1 : ℝ)) / c := by
    intro i; simp [y, Fin.snoc_castSucc]
  have hcoupl_eq : ∀ z : E, coupling q y z = (l z₀ - l z) / c := by
    intro z
    have hlz : l z =
        (∑ i : Fin q, z i.castSucc * l (EuclideanSpace.single i.castSucc (1 : ℝ))) +
          z (Fin.last q) * c := by
      rw [apply_eq_sum_single l z, Fin.sum_univ_castSucc]
    rw [coupling_eq_sum, hy_last]
    have hsum1 : ∑ i : Fin q, y i.castSucc * z i.castSucc =
        a * (∑ i : Fin q, z i.castSucc) -
          (∑ i : Fin q, z i.castSucc * l (EuclideanSpace.single i.castSucc (1 : ℝ))) / c := by
      have hterm : ∀ i : Fin q, y i.castSucc * z i.castSucc =
          a * z i.castSucc -
            z i.castSucc * l (EuclideanSpace.single i.castSucc (1 : ℝ)) / c := fun i ↦ by
        rw [hy_cast i]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have hrhs : (l z₀ - l z) / c =
        l z₀ / c -
          (∑ i : Fin q, z i.castSucc * l (EuclideanSpace.single i.castSucc (1 : ℝ))) / c -
          z (Fin.last q) := by
      rw [hlz, sub_div, add_div, mul_div_cancel_right₀ _ hl_eLast_pos.ne']
      ring
    rw [hsum1, hrhs]
    dsimp [a]
    ring
  refine ⟨y, fun z hz ↦ ?_, ?_⟩
  · rw [hcoupl_eq z]
    exact div_nonneg (sub_nonneg.mpr (hz₀_max z hz)) hl_eLast_pos.le
  · ext z
    rw [mem_invDualityMap_iff, hF_eq]
    simp only [Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hzD, hmax⟩
      refine ⟨hzD, ?_⟩
      rw [hcoupl_eq z]
      have hle1 := hmax z₀ hz₀D
      have hle2 := hz₀_max z hzD
      rw [le_antisymm hle2 hle1, sub_self, zero_div]
    · rintro ⟨hzD, h0⟩
      refine ⟨hzD, fun w hw ↦ ?_⟩
      rw [hcoupl_eq z, div_eq_zero_iff] at h0
      rcases h0 with hsub | hc0
      · have hle : l z₀ = l z := sub_eq_zero.mp hsub
        rw [← hle]
        exact hz₀_max w hw
      · exact False.elim (hl_eLast_pos.ne' hc0)

private lemma exists_dual_exposing_weaklyMinimalExposedFace {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hSne : S.Nonempty) (hScomp : IsCompact S)
    {F : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hF : IsWeaklyMinimalExposedFace q (upperImage S) F) :
    ∃ yStar ∈ mocpLowerImage S, F = dualityMap q (upperImage S) {yStar} := by
  let E := EuclideanSpace ℝ (Fin (q + 1))
  let P := upperImage S
  obtain ⟨hF_ne, hF_exp, hF_wmin⟩ := isWeaklyMinimalExposedFace_iff.mp hF
  obtain ⟨l, hF_eq⟩ := hF_exp hF_ne
  obtain ⟨y₀, hy₀⟩ := hF_ne
  rw [hF_eq] at hy₀
  have hy₀P : y₀ ∈ P := hy₀.1
  have hy₀_max : ∀ w ∈ P, l w ≤ l y₀ := hy₀.2
  have hl_coord : ∀ i : Fin (q + 1), 0 ≤ -l (EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    have hmem : y₀ + EuclideanSpace.single i (1 : ℝ) ∈ P := by
      dsimp [P]
      rw [← upperImage_add_nonnegOrthant S]
      refine Set.mem_add.mpr ⟨y₀, hy₀P, EuclideanSpace.single i (1 : ℝ), ?_, rfl⟩
      rw [mem_nonnegOrthant_iff]
      intro j
      simp
      split_ifs <;> norm_num
    have hle := hy₀_max _ hmem
    rw [map_add] at hle
    linarith
  let W : ℝ := ∑ i : Fin (q + 1), -l (EuclideanSpace.single i (1 : ℝ))
  have hW_pos : 0 < W := by
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ hl_coord i
    refine lt_of_le_of_ne hW_nn fun hW0 ↦ ?_
    have hcoord0 : ∀ i : Fin (q + 1), l (EuclideanSpace.single i (1 : ℝ)) = 0 := fun i ↦ by
      have hneg := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hl_coord j)).mp
        hW0.symm i (Finset.mem_univ i)
      linarith
    have hl0 : ∀ z : E, l z = 0 := fun z ↦ by
      rw [apply_eq_sum_single l z]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hcoord0 i]
    have hPF : P ⊆ F := by
      intro w hw
      rw [hF_eq]
      exact ⟨hw, fun u _ ↦ by simp [hl0]⟩
    obtain ⟨p, hp_int⟩ := nonempty_interior_upperImage hSne
    exact hF_wmin p (hPF (interior_subset hp_int)) hp_int
  let a : ℝ := l y₀
  let yStar : E := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
    (fun i : Fin q ↦ (-l (EuclideanSpace.single i.castSucc (1 : ℝ))) / W) ((-a) / W))
  have hdw_cast : ∀ i : Fin q,
      dualWeight q yStar i.castSucc = (-l (EuclideanSpace.single i.castSucc (1 : ℝ))) / W := by
    intro i
    rw [dualWeight_apply_castSucc]
    simp [yStar, Fin.snoc_castSucc]
  have hdw_last : dualWeight q yStar (Fin.last q) =
      (-l (EuclideanSpace.single (Fin.last q) (1 : ℝ))) / W := by
    rw [dualWeight_apply_last]
    have hsum_cast : ∑ i : Fin q, yStar i.castSucc =
        (∑ i : Fin q, -l (EuclideanSpace.single i.castSucc (1 : ℝ))) / W := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [yStar, Fin.snoc_castSucc]
    have hW_eq : W = (∑ i : Fin q, -l (EuclideanSpace.single i.castSucc (1 : ℝ))) +
        (-l (EuclideanSpace.single (Fin.last q) (1 : ℝ))) := by
      dsimp [W]
      exact Fin.sum_univ_castSucc _
    rw [hsum_cast, one_sub_div hW_pos.ne', hW_eq]
    ring
  have hyStar_T : yStar ∈ dualFeasibleRegion q := by
    rw [mem_dualFeasibleRegion_iff]
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hdw_last]; exact div_nonneg (hl_coord (Fin.last q)) hW_pos.le
    · rw [hdw_cast j]; exact div_nonneg (hl_coord j.castSucc) hW_pos.le
  have hcoupl_eq : ∀ z : E, coupling q z yStar = (a - l z) / W := by
    intro z
    rw [coupling_def]
    have hlast : yStar (Fin.last q) = (-a) / W := by simp [yStar, Fin.snoc_last]
    have hlz : l z = ∑ i : Fin (q + 1), z i * l (EuclideanSpace.single i (1 : ℝ)) :=
      apply_eq_sum_single l z
    have hinner : ⟪dualWeight q yStar, z⟫ = (-l z) / W := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc, hlz, Fin.sum_univ_castSucc, neg_add, add_div,
        ← Finset.sum_neg_distrib, Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial, hdw_cast i]
        ring
      · simp only [RCLike.inner_apply, conj_trivial, hdw_last]
        ring
    rw [hinner, hlast]
    ring
  have hyStar_D : yStar ∈ mocpLowerImage S := by
    refine (mem_mocpLowerImage_iff hSne hScomp).mpr ⟨hyStar_T, fun s hs ↦ ?_⟩
    rw [hcoupl_eq s]
    exact div_nonneg (sub_nonneg.mpr (hy₀_max s (subset_upperImage S hs))) hW_pos.le
  refine ⟨yStar, hyStar_D, ?_⟩
  ext z
  rw [mem_dualityMap_iff, hF_eq]
  simp only [Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hzP, hmax⟩
    refine ⟨hzP, ?_⟩
    rw [hcoupl_eq z]
    have hle1 := hmax y₀ hy₀P
    have hle2 := hy₀_max z hzP
    have ha : a = l z := le_antisymm hle1 hle2
    rw [ha, sub_self, zero_div]
  · rintro ⟨hzP, h0⟩
    refine ⟨hzP, fun w hw ↦ ?_⟩
    rw [hcoupl_eq z, div_eq_zero_iff] at h0
    rcases h0 with hsub | hW0
    · have ha : a = l z := sub_eq_zero.mp hsub
      rw [← ha]
      exact hy₀_max w hw
    · exact False.elim (hW_pos.ne' hW0)

end Helpers

/-! ### Geometric Duality Theorem (`thm:duality`, Heyde 2013) -/

section DualityTheorem

/-- Under `dualityMap`, every `K`-maximal exposed face of `mocpLowerImage S` maps to a weakly
minimal exposed face of `upperImage S`. -/
theorem dualityMap_mem_weaklyMinimalExposedFace {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hSne : S.Nonempty) (hScomp : IsCompact S)
    (hPconv : Convex ℝ (upperImage S))
    {FStar : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hFStar : IsKMaximalExposedFace q (mocpLowerImage S) FStar) :
    IsWeaklyMinimalExposedFace q (upperImage S) (dualityMap q (upperImage S) FStar) := by
  let E := EuclideanSpace ℝ (Fin (q + 1))
  let P := upperImage S
  let D := mocpLowerImage S
  obtain ⟨y, hy_nn, hFStar_eq⟩ := exists_primal_exposing_kMaximalExposedFace hSne hScomp hFStar
  have hyP : y ∈ P := (mem_upperImage_iff_forall_mem_lowerImage hSne hScomp hPconv).mpr hy_nn
  have hy_mem : y ∈ dualityMap q P FStar := by
    rw [mem_dualityMap_iff]
    refine ⟨hyP, fun z hz ↦ ?_⟩
    rw [hFStar_eq, mem_invDualityMap_iff] at hz
    exact hz.2 y (Set.mem_singleton y)
  have hF_ne : FStar.Nonempty := (isKMaximalExposedFace_iff.mp hFStar).1
  have hF_exp : IsExposed ℝ D FStar := (isKMaximalExposedFace_iff.mp hFStar).2.1
  have hF_conv : Convex ℝ FStar := hF_exp.convex (convex_mocpLowerImage hSne hScomp)
  obtain ⟨yStar₀, hyStar₀⟩ := Set.Nonempty.intrinsicInterior hF_conv hF_ne
  have hyStar₀_F : yStar₀ ∈ FStar := intrinsicInterior_subset hyStar₀
  have hyStar₀_D : yStar₀ ∈ D := hF_exp.subset hyStar₀_F
  have hPsi_eq : dualityMap q P FStar =
      (-innerSL ℝ (dualWeight q yStar₀)).toExposed P := by
    ext z
    rw [mem_dualityMap_iff]
    constructor
    · rintro ⟨hzP, hcoupl⟩
      refine ⟨hzP, fun w hw ↦ ?_⟩
      have h0 := hcoupl yStar₀ hyStar₀_F
      have hw0 := weak_duality_upperImage_lowerImage hSne hScomp hw hyStar₀_D
      simp only [neg_apply, innerSL_apply_apply, neg_le_neg_iff]
      rw [coupling_def] at h0 hw0
      linarith
    · rintro ⟨hzP, hexp⟩
      have hcoupl0 : coupling q z yStar₀ = 0 := by
        have hle := hexp y hyP
        simp only [neg_apply, innerSL_apply_apply, neg_le_neg_iff] at hle
        have hcy : coupling q y yStar₀ = 0 := (mem_dualityMap_iff.mp hy_mem).2 yStar₀ hyStar₀_F
        have hcz : 0 ≤ coupling q z yStar₀ :=
          weak_duality_upperImage_lowerImage hSne hScomp hzP hyStar₀_D
        rw [coupling_def] at hcy hcz ⊢
        linarith
      refine ⟨hzP, fun tStar htStar ↦ ?_⟩
      obtain ⟨g, hg⟩ := coupling_right_affineMap z
      have hg_nn : ∀ t ∈ FStar, 0 ≤ g t := fun t ht ↦ by
        rw [hg t]
        exact weak_duality_upperImage_lowerImage hSne hScomp hzP (hF_exp.subset ht)
      have hg0 : g yStar₀ = 0 := by rw [hg yStar₀, hcoupl0]
      rw [← hg tStar]
      exact TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn hyStar₀ hg0 htStar
  refine isWeaklyMinimalExposedFace_iff.mpr ⟨⟨y, hy_mem⟩, ?_, fun z hz hz_int ↦ ?_⟩
  · rw [hPsi_eq]
    exact ContinuousLinearMap.toExposed.isExposed
  · have hcoupl0 : coupling q z yStar₀ = 0 := (mem_dualityMap_iff.mp hz).2 yStar₀ hyStar₀_F
    have hw_ne0 : dualWeight q yStar₀ ≠ 0 := by
      intro h0
      have hsum := sum_dualWeight q yStar₀
      rw [h0] at hsum
      simp at hsum
    have hnorm_pos : 0 < ‖dualWeight q yStar₀‖ := norm_pos_iff.mpr hw_ne0
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz_int
    let δ : ℝ := ε / (2 * ‖dualWeight q yStar₀‖)
    have hδ_pos : 0 < δ := div_pos hε_pos (by positivity)
    let z' : E := z - δ • dualWeight q yStar₀
    have hz'_ball : z' ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - z = -(δ • dualWeight q yStar₀) := by
        dsimp [z']
        abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le]
      have hmul : δ * ‖dualWeight q yStar₀‖ = ε / 2 := by
        dsimp [δ]
        field_simp [hnorm_pos.ne']
      linarith
    have hz'P : z' ∈ P := interior_subset (hball hz'_ball)
    have hz'_nn : 0 ≤ coupling q z' yStar₀ :=
      weak_duality_upperImage_lowerImage hSne hScomp hz'P hyStar₀_D
    have hz'_eq : coupling q z' yStar₀ = coupling q z yStar₀ - δ * ‖dualWeight q yStar₀‖ ^ 2 := by
      simp only [z', coupling_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rw [hz'_eq, hcoupl0, zero_sub] at hz'_nn
    nlinarith [sq_pos_of_pos hnorm_pos]

/-- Under `invDualityMap`, every weakly minimal exposed face of `upperImage S` maps to a
`K`-maximal exposed face of `mocpLowerImage S`. -/
theorem invDualityMap_mem_kMaximalExposedFace {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hSne : S.Nonempty) (hScomp : IsCompact S)
    (hPconv : Convex ℝ (upperImage S))
    {F : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hF : IsWeaklyMinimalExposedFace q (upperImage S) F) :
    IsKMaximalExposedFace q (mocpLowerImage S) (invDualityMap q (mocpLowerImage S) F) := by
  let P := upperImage S
  let D := mocpLowerImage S
  obtain ⟨yStar, hyStar_D, hF_eq⟩ :=
    exists_dual_exposing_weaklyMinimalExposedFace hSne hScomp hF
  have hyStar_mem : yStar ∈ invDualityMap q D F := by
    rw [mem_invDualityMap_iff]
    refine ⟨hyStar_D, fun z hz ↦ ?_⟩
    rw [hF_eq, mem_dualityMap_iff] at hz
    exact hz.2 yStar (Set.mem_singleton yStar)
  have hF_ne : F.Nonempty := (isWeaklyMinimalExposedFace_iff.mp hF).1
  have hF_exp : IsExposed ℝ P F := (isWeaklyMinimalExposedFace_iff.mp hF).2.1
  have hF_conv : Convex ℝ F := hF_exp.convex hPconv
  obtain ⟨z₀, hz₀⟩ := Set.Nonempty.intrinsicInterior hF_conv hF_ne
  have hz₀_F : z₀ ∈ F := intrinsicInterior_subset hz₀
  have hz₀_P : z₀ ∈ P := hF_exp.subset hz₀_F
  have hInv_eq : invDualityMap q D F = (couplingRightDual q z₀).toExposed D := by
    ext wStar
    rw [mem_invDualityMap_iff]
    constructor
    · rintro ⟨hwD, hcoupl⟩
      refine ⟨hwD, fun tStar htStar ↦ ?_⟩
      have h0 : coupling q z₀ wStar = 0 := hcoupl z₀ hz₀_F
      have ht0 : 0 ≤ coupling q z₀ tStar :=
        weak_duality_upperImage_lowerImage hSne hScomp hz₀_P htStar
      rw [coupling_eq_sub_couplingRightDual] at h0 ht0
      linarith
    · rintro ⟨hwD, hexp⟩
      have hcoupl0 : coupling q z₀ wStar = 0 := by
        have hle := hexp yStar hyStar_D
        have hcy : coupling q z₀ yStar = 0 := (mem_invDualityMap_iff.mp hyStar_mem).2 z₀ hz₀_F
        have hcw : 0 ≤ coupling q z₀ wStar :=
          weak_duality_upperImage_lowerImage hSne hScomp hz₀_P hwD
        rw [coupling_eq_sub_couplingRightDual] at hcy hcw ⊢
        linarith
      refine ⟨hwD, fun z hz ↦ ?_⟩
      obtain ⟨g, hg⟩ := coupling_left_affineMap wStar
      have hg_nn : ∀ y ∈ F, 0 ≤ g y := fun y hy ↦ by
        rw [hg y]
        exact weak_duality_upperImage_lowerImage hSne hScomp (hF_exp.subset hy) hwD
      have hg0 : g z₀ = 0 := by rw [hg z₀, hcoupl0]
      rw [← hg z]
      exact TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn hz₀ hg0 hz
  refine isKMaximalExposedFace_iff.mpr ⟨⟨yStar, hyStar_mem⟩, ?_, fun wStar hwStar r hr hmemD ↦ ?_⟩
  · rw [hInv_eq]
    exact ContinuousLinearMap.toExposed.isExposed
  · have hcoupl0 : coupling q z₀ wStar = 0 := (mem_invDualityMap_iff.mp hwStar).2 z₀ hz₀_F
    have hnn := weak_duality_upperImage_lowerImage hSne hScomp hz₀_P hmemD
    rw [coupling_add_single_last_right, hcoupl0] at hnn
    linarith

/-- `invDualityMap` is a left inverse to `dualityMap` on `K`-maximal exposed faces of
`mocpLowerImage S`. -/
theorem invDualityMap_dualityMap {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hSne : S.Nonempty) (hScomp : IsCompact S)
    (hPconv : Convex ℝ (upperImage S))
    {FStar : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hFStar : IsKMaximalExposedFace q (mocpLowerImage S) FStar) :
    invDualityMap q (mocpLowerImage S) (dualityMap q (upperImage S) FStar) = FStar := by
  let P := upperImage S
  let D := mocpLowerImage S
  obtain ⟨y, hy_nn, hFStar_eq⟩ := exists_primal_exposing_kMaximalExposedFace hSne hScomp hFStar
  have hyP : y ∈ P := (mem_upperImage_iff_forall_mem_lowerImage hSne hScomp hPconv).mpr hy_nn
  have hy_mem : y ∈ dualityMap q P FStar := by
    rw [mem_dualityMap_iff]
    refine ⟨hyP, fun z hz ↦ ?_⟩
    rw [hFStar_eq, mem_invDualityMap_iff] at hz
    exact hz.2 y (Set.mem_singleton y)
  have hF_exp : IsExposed ℝ D FStar := (isKMaximalExposedFace_iff.mp hFStar).2.1
  apply Set.Subset.antisymm
  · conv_rhs => rw [hFStar_eq]
    exact invDualityMap_antitone D (Set.singleton_subset_iff.mpr hy_mem)
  · intro z hz
    rw [mem_invDualityMap_iff]
    refine ⟨hF_exp.subset hz, fun w hw ↦ ?_⟩
    exact (mem_dualityMap_iff.mp hw).2 z hz

/-- `dualityMap` is a left inverse to `invDualityMap` on weakly minimal exposed faces of
`upperImage S`. -/
theorem dualityMap_invDualityMap {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hSne : S.Nonempty) (hScomp : IsCompact S)
    {F : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (hF : IsWeaklyMinimalExposedFace q (upperImage S) F) :
    dualityMap q (upperImage S) (invDualityMap q (mocpLowerImage S) F) = F := by
  let P := upperImage S
  let D := mocpLowerImage S
  obtain ⟨yStar, hyStar_D, hF_eq⟩ :=
    exists_dual_exposing_weaklyMinimalExposedFace hSne hScomp hF
  have hyStar_mem : yStar ∈ invDualityMap q D F := by
    rw [mem_invDualityMap_iff]
    refine ⟨hyStar_D, fun z hz ↦ ?_⟩
    rw [hF_eq, mem_dualityMap_iff] at hz
    exact hz.2 yStar (Set.mem_singleton yStar)
  have hF_exp : IsExposed ℝ P F := (isWeaklyMinimalExposedFace_iff.mp hF).2.1
  apply Set.Subset.antisymm
  · conv_rhs => rw [hF_eq]
    exact dualityMap_antitone P (Set.singleton_subset_iff.mpr hyStar_mem)
  · intro z hz
    rw [mem_dualityMap_iff]
    refine ⟨hF_exp.subset hz, fun wStar hwStar ↦ ?_⟩
    exact (mem_invDualityMap_iff.mp hwStar).2 z hz

/-- `dualityMap` reverses set inclusion on `K`-maximal exposed faces of `mocpLowerImage S`. -/
theorem dualityMap_subset_iff_superset {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hSne : S.Nonempty) (hScomp : IsCompact S)
    (hPconv : Convex ℝ (upperImage S))
    {FStar₁ FStar₂ : Set (EuclideanSpace ℝ (Fin (q + 1)))}
    (h₁ : IsKMaximalExposedFace q (mocpLowerImage S) FStar₁)
    (h₂ : IsKMaximalExposedFace q (mocpLowerImage S) FStar₂) :
    FStar₁ ⊆ FStar₂ ↔
      dualityMap q (upperImage S) FStar₂ ⊆ dualityMap q (upperImage S) FStar₁ := by
  constructor
  · exact dualityMap_antitone (upperImage S)
  · intro hsub
    have hinv := invDualityMap_antitone (mocpLowerImage S) hsub
    rwa [invDualityMap_dualityMap hSne hScomp hPconv h₁,
      invDualityMap_dualityMap hSne hScomp hPconv h₂] at hinv

/-- Heyde's Geometric Duality Theorem (`thm:duality`): `dualityMap` and `invDualityMap` form an
inclusion-reversing bijection between the nonempty `K`-maximal exposed faces of
`mocpLowerImage S` and the nonempty weakly minimal exposed faces of `upperImage S`. -/
theorem thm_duality {q : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (q + 1)))} (hSne : S.Nonempty) (hScomp : IsCompact S)
    (hPconv : Convex ℝ (upperImage S)) :
    Set.BijOn (dualityMap q (upperImage S))
        {FStar | IsKMaximalExposedFace q (mocpLowerImage S) FStar}
        {F | IsWeaklyMinimalExposedFace q (upperImage S) F} ∧
      Set.BijOn (invDualityMap q (mocpLowerImage S))
        {F | IsWeaklyMinimalExposedFace q (upperImage S) F}
        {FStar | IsKMaximalExposedFace q (mocpLowerImage S) FStar} ∧
      (∀ FStar, IsKMaximalExposedFace q (mocpLowerImage S) FStar →
        invDualityMap q (mocpLowerImage S) (dualityMap q (upperImage S) FStar) = FStar) ∧
      (∀ F, IsWeaklyMinimalExposedFace q (upperImage S) F →
        dualityMap q (upperImage S) (invDualityMap q (mocpLowerImage S) F) = F) ∧
      (∀ FStar₁ FStar₂,
        IsKMaximalExposedFace q (mocpLowerImage S) FStar₁ →
        IsKMaximalExposedFace q (mocpLowerImage S) FStar₂ →
        (FStar₁ ⊆ FStar₂ ↔
          dualityMap q (upperImage S) FStar₂ ⊆ dualityMap q (upperImage S) FStar₁)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun FStar hFStar ↦
        dualityMap_mem_weaklyMinimalExposedFace hSne hScomp hPconv hFStar,
      fun FStar₁ h₁ FStar₂ h₂ heq ↦ ?_,
      fun F hF ↦ ⟨invDualityMap q (mocpLowerImage S) F,
        invDualityMap_mem_kMaximalExposedFace hSne hScomp hPconv hF,
        dualityMap_invDualityMap hSne hScomp hF⟩⟩
    have hinv := congrArg (invDualityMap q (mocpLowerImage S)) heq
    rwa [invDualityMap_dualityMap hSne hScomp hPconv h₁,
      invDualityMap_dualityMap hSne hScomp hPconv h₂] at hinv
  · refine ⟨fun F hF ↦ invDualityMap_mem_kMaximalExposedFace hSne hScomp hPconv hF,
      fun F₁ h₁ F₂ h₂ heq ↦ ?_,
      fun FStar hFStar ↦ ⟨dualityMap q (upperImage S) FStar,
        dualityMap_mem_weaklyMinimalExposedFace hSne hScomp hPconv hFStar,
        invDualityMap_dualityMap hSne hScomp hPconv hFStar⟩⟩
    have hd := congrArg (dualityMap q (upperImage S)) heq
    rwa [dualityMap_invDualityMap hSne hScomp h₁,
      dualityMap_invDualityMap hSne hScomp h₂] at hd
  · exact fun _ hFStar ↦ invDualityMap_dualityMap hSne hScomp hPconv hFStar
  · exact fun _ hF ↦ dualityMap_invDualityMap hSne hScomp hF
  · exact fun _ _ h₁ h₂ ↦ dualityMap_subset_iff_superset hSne hScomp hPconv h₁ h₂

end DualityTheorem

end Papers.arxiv_2103_06613
