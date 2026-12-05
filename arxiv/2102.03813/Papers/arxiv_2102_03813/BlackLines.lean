module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikramaditya Sahu, "A characterization of
   the planes meeting a hyperbolic quadric of $\PG(3,q)$ in a conic", arXiv:2102.03813,
   https://arxiv.org/abs/2102.03813. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03813.PointPlaneCounting
import Mathlib.Tactic.Linarith

/-!
# Structure of Black Lines and Tangent Planes in $\mathrm{PG}(3, q)$

Complete formalization of Section 3 (`Black lines`, `main.tex` L208–240) of `arXiv:2102.03813v1`
(*A characterization of the planes meeting a hyperbolic quadric of $\mathrm{PG}(3,q)$ in a conic*,
Bikramaditya Sahu), proved under standard Lean axioms.

Given a nonempty family `𝒮` of projective planes in $\mathrm{PG}(3, q)$ (`Module.finrank F V = 4`,
`q = Nat.card F`) satisfying `(P1)` and `(P2)`, we prove:
- every tangent plane `π ∈ tangentPlanes 𝒮` meets `blackPoints 𝒮` in the union of two distinct
  intersecting black lines;
- every black point lies on at most two black lines; and
- every black point lies on precisely two black lines.

## Main declarations

- `Papers.arxiv_2102_03813.mem_blackLines_of_three_le_ncard_inter`:
  any projective line meeting `blackPoints 𝒮` in at least `3` points is a black line.
- `Papers.arxiv_2102_03813.ncard_planesThroughLine_tangentPlanes_of_mem_blackLines`,
  `Papers.arxiv_2102_03813.mem_tangentPlanes_of_mem_blackLines_le`:
  every black line is contained in `q + 1` tangent planes, i.e., every plane through a black
  line is tangent.
- `Papers.arxiv_2102_03813.tangentPlane_inter_blackPoints_eq_union_blackLines`,
  `Papers.arxiv_2102_03813.exists_other_blackLine_in_tangentPlane`,
  `Papers.arxiv_2102_03813.three_blackLines_le_tangentPlane_eq`:
  decomposition of `π ∩ blackPoints 𝒮` into two intersecting black lines for any tangent plane `π`,
  completion of a given black line in `π` to such a pair, and impossibility of three distinct
  black lines in a tangent plane.
- `Papers.arxiv_2102_03813.blackLines_through_blackPoint_three_eq`,
  `Papers.arxiv_2102_03813.ncard_blackLines_through_blackPoint_le_two`:
  at most two black lines pass through any black point.
- `Papers.arxiv_2102_03813.exists_second_blackLine_through_blackPoint`,
  `Papers.arxiv_2102_03813.exists_two_blackLines_through_blackPoint`,
  `Papers.arxiv_2102_03813.ncard_blackLines_through_blackPoint_eq_two`:
  every black point lies on precisely two distinct black lines.

## Source correspondence

- `main.tex` (`arXiv:2102.03813v1`), Section 3:
  - Lemma 3.1 (``, L211–219):
    `tangentPlane_inter_blackPoints_eq_union_blackLines`,
    `exists_other_blackLine_in_tangentPlane`, `three_blackLines_le_tangentPlane_eq`.
  - Lemma 3.2 (``, L221–231):
    `blackLines_through_blackPoint_three_eq`, `ncard_blackLines_through_blackPoint_le_two`.
  - Lemma 3.3 (``, L233–239):
    `exists_second_blackLine_through_blackPoint`, `exists_two_blackLines_through_blackPoint`,
    `ncard_blackLines_through_blackPoint_eq_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_03813

open Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### 1. Incidence helpers for lines and planes -/

section Helpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private theorem eq_sup_of_lines_ne_le {π l m : Projectivization.Subspace F V}
    (hπ : Module.finrank F π.submodule = 3)
    (hl : Module.finrank F l.submodule = 2) (hm : Module.finrank F m.submodule = 2)
    (hne : l ≠ m) (hlπ : l ≤ π) (hmπ : m ≤ π) :
    l ⊔ m = π := by
  have : Module.Finite F π.submodule := Module.finite_of_finrank_eq_succ hπ
  have hinter : ((l : Set (ℙ F V)) ∩ m).Nonempty :=
    nonempty_inter_of_lines_le_plane hπ hl hm hlπ hmπ
  have hsup3 : Module.finrank F (l ⊔ m).submodule = 3 :=
    finrank_sup_of_lines_ne_inter_nonempty hl hm hne hinter
  have hle : (l ⊔ m).submodule ≤ π.submodule :=
    Projectivization.Subspace.submodule.monotone (sup_le hlπ hmπ)
  exact Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq hle (hsup3.trans hπ.symm))

end Helpers

section FiniteHelpers

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private theorem eq_or_eq_of_line_subset_union_lines (hV : Module.finrank F V = 4)
    {l a b : Projectivization.Subspace F V}
    (hl : Module.finrank F l.submodule = 2)
    (ha : Module.finrank F a.submodule = 2) (hb : Module.finrank F b.submodule = 2)
    (hsub : (l : Set (ℙ F V)) ⊆ (a : Set (ℙ F V)) ∪ b) :
    l = a ∨ l = b := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  by_contra! hne
  rcases hne with ⟨hla, hlb⟩
  have hcov : (l : Set (ℙ F V)) = ((l : Set (ℙ F V)) ∩ a) ∪ ((l : Set (ℙ F V)) ∩ b) := by
    ext p
    simp only [SetLike.mem_coe, Set.mem_union, Set.mem_inter_iff]
    exact ⟨fun hp ↦ (hsub hp).elim (fun hpa ↦ Or.inl ⟨hp, hpa⟩) (fun hpb ↦ Or.inr ⟨hp, hpb⟩),
      fun h ↦ h.elim And.left And.left⟩
  have ha1 : ((l : Set (ℙ F V)) ∩ a).ncard ≤ 1 :=
    (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun hx hy ↦
      subsingleton_inter_of_lines_ne hl ha hla hx hy
  have hb1 : ((l : Set (ℙ F V)) ∩ b).ncard ≤ 1 :=
    (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun hx hy ↦
      subsingleton_inter_of_lines_ne hl hb hlb hx hy
  have hle2 : (l : Set (ℙ F V)).ncard ≤ 2 := by
    rw [hcov]
    calc (((l : Set (ℙ F V)) ∩ a) ∪ ((l : Set (ℙ F V)) ∩ b)).ncard
      _ ≤ ((l : Set (ℙ F V)) ∩ a).ncard + ((l : Set (ℙ F V)) ∩ b).ncard :=
          Set.ncard_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add ha1 hb1
      _ = 2 := rfl
  have hl_card := ncard_line_points hV hl
  have hq : 2 ≤ Nat.card F := two_le_card_field
  omega

private theorem union_blackLines_eq_inter_tangentPlane (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮)
    {π l m : Projectivization.Subspace F V} (hπ : π ∈ tangentPlanes 𝒮)
    (hl : l ∈ blackLines 𝒮) (hm : m ∈ blackLines 𝒮)
    (hlπ : l ≤ π) (hmπ : m ≤ π) (hne : l ≠ m)
    (hinter : ((l : Set (ℙ F V)) ∩ m).Nonempty) :
    (π : Set (ℙ F V)) ∩ blackPoints 𝒮 = (l : Set (ℙ F V)) ∪ m := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hsub : (l : Set (ℙ F V)) ∪ m ⊆ (π : Set (ℙ F V)) ∩ blackPoints 𝒮 := by
    rintro p (hpl | hpm)
    · exact ⟨hlπ hpl, (mem_blackLines_iff.mp hl).2 hpl⟩
    · exact ⟨hmπ hpm, (mem_blackLines_iff.mp hm).2 hpm⟩
  have hcard : ((l : Set (ℙ F V)) ∪ m).ncard = ((π : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard := by
    rw [ncard_union_lines_of_ne_inter_nonempty hV (mem_blackLines_iff.mp hl).1
      (mem_blackLines_iff.mp hm).1 hne hinter,
      ncard_inter_blackPoints_tangentPlane hV h𝒮_planes h𝒮_ne hP1 hπ]
  exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard]) (Set.toFinite _)).symm

end FiniteHelpers

/-! ### 2. Black lines and tangent planes through a black line -/

section BlackLinePlanes

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- Under `(P1)` and `(P2)`, any projective line `l` (`finrank = 2`) in $\mathrm{PG}(3, q)$
containing at least `3` black points is a black line. -/
theorem mem_blackLines_of_three_le_ncard_inter (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮)
    {l : Projectivization.Subspace F V} (hl : Module.finrank F l.submodule = 2)
    (h3 : 3 ≤ ((l : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard) :
    l ∈ blackLines 𝒮 := by
  have hmem := ncard_line_inter_blackPoints_mem hV h𝒮_planes h𝒮_ne hP1 hP2 hl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hcard : ((l : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard = Nat.card F + 1 := by
    rcases hmem with h | h | h | h
    · omega
    · omega
    · omega
    · exact h
  exact (mem_blackLines_iff_ncard_inter hV hl).mpr hcard

/-- Every black line `l ∈ blackLines 𝒮` lies on `Nat.card F + 1` tangent planes. -/
theorem ncard_planesThroughLine_tangentPlanes_of_mem_blackLines (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮)
    {l : Projectivization.Subspace F V} (hl : l ∈ blackLines 𝒮) :
    (planesThroughLine (tangentPlanes 𝒮) l).ncard = Nat.card F + 1 := by
  have hl2 : Module.finrank F l.submodule = 2 := (mem_blackLines_iff.mp hl).1
  rw [ncard_tangentPlanes_through_line_eq_ncard_blackPoints hV h𝒮_planes h𝒮_ne hP1 hl2,
    (mem_blackLines_iff_ncard_inter hV hl2).mp hl]

/-- Every projective plane in $\mathrm{PG}(3, q)$ containing a black line is a tangent plane. -/
theorem mem_tangentPlanes_of_mem_blackLines_le (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮)
    {l π : Projectivization.Subspace F V} (hl : l ∈ blackLines 𝒮)
    (hπ : π ∈ planes F V) (hlπ : l ≤ π) :
    π ∈ tangentPlanes 𝒮 := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hl2 : Module.finrank F l.submodule = 2 := (mem_blackLines_iff.mp hl).1
  have hsub : planesThroughLine (tangentPlanes 𝒮) l ⊆ {σ ∈ planes F V | l ≤ σ} := by
    intro σ hσ
    rcases mem_planesThroughLine_iff.mp hσ with ⟨hσT, hlσ⟩
    exact ⟨mem_planes_iff.mpr (mem_tangentPlanes_iff.mp hσT).1, hlσ⟩
  have hcard : {σ ∈ planes F V | l ≤ σ}.ncard ≤
      (planesThroughLine (tangentPlanes 𝒮) l).ncard := by
    rw [ncard_all_planes_through_line hV hl2,
      ncard_planesThroughLine_tangentPlanes_of_mem_blackLines hV h𝒮_planes h𝒮_ne hP1 hl]
  have heq : planesThroughLine (tangentPlanes 𝒮) l = {σ ∈ planes F V | l ≤ σ} :=
    Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _)
  have hmem : π ∈ planesThroughLine (tangentPlanes 𝒮) l := by
    rw [heq]
    exact ⟨hπ, hlπ⟩
  exact (mem_planesThroughLine_iff.mp hmem).1

end BlackLinePlanes

/-! ### 3. Tangent plane decomposition into two intersecting black lines -/

section TangentPlaneBlackLines

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private theorem mem_blackLines_of_three_points (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮)
    {m : Projectivization.Subspace F V} (hm : Module.finrank F m.submodule = 2)
    {a b c : ℙ F V} (ha : a ∈ m ∧ a ∈ blackPoints 𝒮) (hb : b ∈ m ∧ b ∈ blackPoints 𝒮)
    (hc : c ∈ m ∧ c ∈ blackPoints 𝒮) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    m ∈ blackLines 𝒮 := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hsub : ({a, b, c} : Set (ℙ F V)) ⊆ (m : Set (ℙ F V)) ∩ blackPoints 𝒮 := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hnot1 : a ∉ ({b, c} : Set (ℙ F V)) := by simp [hab, hac]
  have hcard3 : ({a, b, c} : Set (ℙ F V)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem hnot1, Set.ncard_pair hbc]
  exact mem_blackLines_of_three_le_ncard_inter hV h𝒮_planes h𝒮_ne hP1 hP2 hm
    (hcard3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _))

private theorem exists_first_blackLine_in_tangentPlane (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮)
    {π : Projectivization.Subspace F V} (hπ : π ∈ tangentPlanes 𝒮) :
    ∃ l ∈ blackLines 𝒮, l ≤ π := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hπ3 : Module.finrank F π.submodule = 3 := (mem_tangentPlanes_iff.mp hπ).1
  set Bπ : Set (ℙ F V) := (π : Set (ℙ F V)) ∩ blackPoints 𝒮
  have hBπ_card : Bπ.ncard = 2 * Nat.card F + 1 :=
    ncard_inter_blackPoints_tangentPlane hV h𝒮_planes h𝒮_ne hP1 hπ
  have hnot_arc : ¬ IsPlanarArc Bπ := by
    intro harc
    have hle := IsPlanarArc.ncard_le_card_add_two_of_subset hπ3 Set.inter_subset_left harc
    have hq : 2 ≤ Nat.card F := two_le_card_field
    change Bπ.ncard ≤ Nat.card F + 2 at hle
    omega
  rw [isPlanarArc_iff_forall_line_three_eq] at hnot_arc
  push Not at hnot_arc
  obtain ⟨l, hl2, p₁, p₂, p₃, hp₁, hp₂, hp₃, hp₁₂, hp₁₃, hp₂₃⟩ := hnot_arc
  have hlπ : l ≤ π := by
    rw [eq_joinLine_of_mem_linePencil ⟨hp₁.1, hl2⟩ hp₂.1 hp₁₂.symm]
    exact joinLine_le_iff.mpr ⟨hp₁.2.1, hp₂.2.1⟩
  exact ⟨l, mem_blackLines_of_three_points hV h𝒮_planes h𝒮_ne hP1 hP2 hl2
    ⟨hp₁.1, hp₁.2.2⟩ ⟨hp₂.1, hp₂.2.2⟩ ⟨hp₃.1, hp₃.2.2⟩ hp₁₂ hp₁₃ hp₂₃, hlπ⟩

/-- Given a tangent plane `π ∈ tangentPlanes 𝒮` and a black line `l ≤ π`, there is a second
black line `m ≤ π` (`m ≠ l`) meeting `l` such that `π ∩ blackPoints 𝒮 = l ∪ m`. -/
theorem exists_other_blackLine_in_tangentPlane (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮)
    {π l : Projectivization.Subspace F V} (hπ : π ∈ tangentPlanes 𝒮)
    (hl : l ∈ blackLines 𝒮) (hlπ : l ≤ π) :
    ∃ m : Projectivization.Subspace F V,
      m ∈ blackLines 𝒮 ∧ m ≤ π ∧ m ≠ l ∧
        ((l : Set (ℙ F V)) ∩ m).Nonempty ∧
        (π : Set (ℙ F V)) ∩ blackPoints 𝒮 = (l : Set (ℙ F V)) ∪ m := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hπ3 : Module.finrank F π.submodule = 3 := (mem_tangentPlanes_iff.mp hπ).1
  have hl2 : Module.finrank F l.submodule = 2 := (mem_blackLines_iff.mp hl).1
  have hq : 2 ≤ Nat.card F := two_le_card_field
  set Bπ : Set (ℙ F V) := (π : Set (ℙ F V)) ∩ blackPoints 𝒮
  have hBπ_card : Bπ.ncard = 2 * Nat.card F + 1 :=
    ncard_inter_blackPoints_tangentPlane hV h𝒮_planes h𝒮_ne hP1 hπ
  have hl_sub : (l : Set (ℙ F V)) ⊆ Bπ := fun p hp ↦ ⟨hlπ hp, (mem_blackLines_iff.mp hl).2 hp⟩
  obtain ⟨x, hxl⟩ : (l : Set (ℙ F V)).Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by rw [ncard_line_points hV hl2]; omega)
  have hxB : x ∈ blackPoints 𝒮 := (mem_blackLines_iff.mp hl).2 hxl
  set D : Set (ℙ F V) := Bπ \ (l : Set (ℙ F V))
  have hD_card : D.ncard = Nat.card F := by
    rw [Set.ncard_sdiff hl_sub (Set.toFinite _), hBπ_card, ncard_line_points hV hl2]
    omega
  set Px : Set (Projectivization.Subspace F V) := {L ∈ linePencil x | L ≤ π ∧ L ≠ l}
  by_cases hcase : ∃ m ∈ Px, ∃ y ∈ D, ∃ z ∈ D, y ≠ z ∧ y ∈ m ∧ z ∈ m
  · obtain ⟨m, hmPx, y, hyD, z, hzD, hyz, hym, hzm⟩ := hcase
    rcases hmPx with ⟨⟨hxm, hm2⟩, hmπ, hml⟩
    have hm_black : m ∈ blackLines 𝒮 :=
      mem_blackLines_of_three_points hV h𝒮_planes h𝒮_ne hP1 hP2 hm2
        ⟨hxm, hxB⟩ ⟨hym, hyD.1.2⟩ ⟨hzm, hzD.1.2⟩
        (fun h ↦ hyD.2 (h ▸ hxl)) (fun h ↦ hzD.2 (h ▸ hxl)) hyz
    have hinter : ((l : Set (ℙ F V)) ∩ m).Nonempty := ⟨x, hxl, hxm⟩
    exact ⟨m, hm_black, hmπ, hml, hinter,
      union_blackLines_eq_inter_tangentPlane hV h𝒮_planes h𝒮_ne hP1 hπ hl hm_black hlπ hmπ
        hml.symm hinter⟩
  · push Not at hcase
    obtain ⟨y, hyD⟩ : D.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    have hDy_pos : 0 < (D \ {y}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem hyD, hD_card]
      omega
    obtain ⟨z, hzDy⟩ := (Set.ncard_pos (Set.toFinite _)).mp hDy_pos
    have hzD : z ∈ D := hzDy.1
    have hyz : y ≠ z := fun h ↦ hzDy.2 (Set.mem_singleton_iff.mpr h.symm)
    have hxy : x ≠ y := fun h ↦ hyD.2 (h ▸ hxl)
    have hLxy : joinLine x y ∈ Px :=
      ⟨joinLine_mem_linePencil hxy.symm, joinLine_le_iff.mpr ⟨hlπ hxl, hyD.1.1⟩,
        fun h ↦ hyD.2 (h ▸ mem_joinLine_right x y)⟩
    have hxz : z ∉ joinLine x y :=
      hcase (joinLine x y) hLxy y hyD z hzD hyz (mem_joinLine_right x y)
    let m : Projectivization.Subspace F V := joinLine y z
    have hm2 : Module.finrank F m.submodule = 2 :=
      finrank_submodule_joinLine_eq_two_iff.mpr hyz
    have hmπ : m ≤ π := joinLine_le_iff.mpr ⟨hyD.1.1, hzD.1.1⟩
    have hxm : x ∉ m := fun hx_mem ↦
      hxz ((eq_joinLine_of_mem_linePencil ⟨hx_mem, hm2⟩ (mem_joinLine_left y z) hxy.symm).symm ▸
        mem_joinLine_right y z)
    obtain ⟨w, hwl, hwm⟩ := nonempty_inter_of_lines_le_plane hπ3 hl2 hm2 hlπ hmπ
    have hm_black : m ∈ blackLines 𝒮 :=
      mem_blackLines_of_three_points hV h𝒮_planes h𝒮_ne hP1 hP2 hm2
        ⟨hwm, (mem_blackLines_iff.mp hl).2 hwl⟩ ⟨mem_joinLine_left y z, hyD.1.2⟩
        ⟨mem_joinLine_right y z, hzD.1.2⟩
        (fun h ↦ hyD.2 (h ▸ hwl)) (fun h ↦ hzD.2 (h ▸ hwl)) hyz
    have hml : m ≠ l := fun h ↦ hxm (h ▸ hxl)
    have hinter : ((l : Set (ℙ F V)) ∩ m).Nonempty := ⟨w, hwl, hwm⟩
    exact ⟨m, hm_black, hmπ, hml, hinter,
      union_blackLines_eq_inter_tangentPlane hV h𝒮_planes h𝒮_ne hP1 hπ hl hm_black hlπ hmπ
        hml.symm hinter⟩

/-- For every tangent plane `π ∈ tangentPlanes 𝒮`, the intersection `π ∩ blackPoints 𝒮` is the
union of two distinct intersecting black lines contained in `π`. -/
theorem tangentPlane_inter_blackPoints_eq_union_blackLines (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮)
    {π : Projectivization.Subspace F V} (hπ : π ∈ tangentPlanes 𝒮) :
    ∃ l m : Projectivization.Subspace F V,
      l ∈ blackLines 𝒮 ∧ m ∈ blackLines 𝒮 ∧ l ≤ π ∧ m ≤ π ∧ l ≠ m ∧
        ((l : Set (ℙ F V)) ∩ m).Nonempty ∧
        (π : Set (ℙ F V)) ∩ blackPoints 𝒮 = (l : Set (ℙ F V)) ∪ m := by
  obtain ⟨l, hl, hlπ⟩ :=
    exists_first_blackLine_in_tangentPlane hV h𝒮_planes h𝒮_ne hP1 hP2 hπ
  obtain ⟨m, hm, hmπ, hml, hinter, hunion⟩ :=
    exists_other_blackLine_in_tangentPlane hV h𝒮_planes h𝒮_ne hP1 hP2 hπ hl hlπ
  exact ⟨l, m, hl, hm, hlπ, hmπ, hml.symm, hinter, hunion⟩

/-- No tangent plane contains three pairwise distinct black lines. -/
theorem three_blackLines_le_tangentPlane_eq (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮)
    {π l₁ l₂ l₃ : Projectivization.Subspace F V} (hπ : π ∈ tangentPlanes 𝒮)
    (hl₁ : l₁ ∈ blackLines 𝒮) (hl₂ : l₂ ∈ blackLines 𝒮) (hl₃ : l₃ ∈ blackLines 𝒮)
    (h₁π : l₁ ≤ π) (h₂π : l₂ ≤ π) (h₃π : l₃ ≤ π) :
    l₁ = l₂ ∨ l₁ = l₃ ∨ l₂ = l₃ := by
  obtain ⟨a, b, ha, hb, _, _, _, _, hunion⟩ :=
    tangentPlane_inter_blackPoints_eq_union_blackLines hV h𝒮_planes h𝒮_ne hP1 hP2 hπ
  have ha2 : Module.finrank F a.submodule = 2 := (mem_blackLines_iff.mp ha).1
  have hb2 : Module.finrank F b.submodule = 2 := (mem_blackLines_iff.mp hb).1
  have hsub : ∀ {l : Projectivization.Subspace F V},
      l ∈ blackLines 𝒮 → l ≤ π → l = a ∨ l = b := by
    intro l hl hlπ
    refine eq_or_eq_of_line_subset_union_lines hV (mem_blackLines_iff.mp hl).1 ha2 hb2 ?_
    rw [← hunion]
    exact fun p hp ↦ ⟨hlπ hp, (mem_blackLines_iff.mp hl).2 hp⟩
  rcases hsub hl₁ h₁π with rfl | rfl <;>
    rcases hsub hl₂ h₂π with rfl | rfl <;>
    rcases hsub hl₃ h₃π with rfl | rfl <;>
    tauto

/-- Every black point lies on at least one black line. -/
theorem exists_blackLine_containing_blackPoint (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮)
    {x : ℙ F V} (hx : x ∈ blackPoints 𝒮) :
    ∃ l ∈ blackLines 𝒮, x ∈ l := by
  obtain ⟨π, hπ, hxπ⟩ := exists_tangentPlane_containing_blackPoint hV h𝒮_planes h𝒮_ne hP1 hx
  obtain ⟨l, m, hl, hm, _, _, _, _, hunion⟩ :=
    tangentPlane_inter_blackPoints_eq_union_blackLines hV h𝒮_planes h𝒮_ne hP1 hP2 hπ
  have hx_mem : x ∈ (l : Set (ℙ F V)) ∪ m := by
    rw [← hunion]
    exact ⟨hxπ, hx⟩
  rcases hx_mem with hxl | hxm
  · exact ⟨l, hl, hxl⟩
  · exact ⟨m, hm, hxm⟩

end TangentPlaneBlackLines

/-! ### 4. Number of black lines through a black point -/

section BlackLinesThroughBlackPoint

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

private theorem inter_planesThroughLine_tangentPlanes_eq_singleton (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮)
    {x : ℙ F V} {l m : Projectivization.Subspace F V}
    (hl : l ∈ blackLines 𝒮) (hm : m ∈ blackLines 𝒮)
    (hxl : x ∈ l) (hxm : x ∈ m) (hne : l ≠ m) :
    planesThroughLine (tangentPlanes 𝒮) l ∩ planesThroughLine (tangentPlanes 𝒮) m =
      {l ⊔ m} := by
  have hl2 : Module.finrank F l.submodule = 2 := (mem_blackLines_iff.mp hl).1
  have hm2 : Module.finrank F m.submodule = 2 := (mem_blackLines_iff.mp hm).1
  have hsup3 : Module.finrank F (l ⊔ m).submodule = 3 :=
    finrank_sup_of_lines_ne_inter_nonempty hl2 hm2 hne ⟨x, hxl, hxm⟩
  have hsup_tan : l ⊔ m ∈ tangentPlanes 𝒮 :=
    mem_tangentPlanes_of_mem_blackLines_le hV h𝒮_planes h𝒮_ne hP1 hl
      (mem_planes_iff.mpr hsup3) le_sup_left
  ext π
  simp only [Set.mem_inter_iff, mem_planesThroughLine_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨hπT, hlπ⟩, ⟨_, hmπ⟩⟩ ↦ ?_, ?_⟩
  · exact (eq_sup_of_lines_ne_le (mem_tangentPlanes_iff.mp hπT).1 hl2 hm2 hne hlπ hmπ).symm
  · rintro rfl
    exact ⟨⟨hsup_tan, le_sup_left⟩, ⟨hsup_tan, le_sup_right⟩⟩

private theorem not_three_distinct_blackLines_through_blackPoint (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮)
    {x : ℙ F V} (hx : x ∈ blackPoints 𝒮)
    {l m k : Projectivization.Subspace F V}
    (hl : l ∈ blackLines 𝒮) (hm : m ∈ blackLines 𝒮) (hk : k ∈ blackLines 𝒮)
    (hxl : x ∈ l) (hxm : x ∈ m) (hxk : x ∈ k)
    (hlm : l ≠ m) (hlk : l ≠ k) (hmk : m ≠ k) :
    False := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hq : 2 ≤ Nat.card F := two_le_card_field
  set Tl := planesThroughLine (tangentPlanes 𝒮) l
  set Tm := planesThroughLine (tangentPlanes 𝒮) m
  set Tk := planesThroughLine (tangentPlanes 𝒮) k
  set Tx := planesThroughPoint (tangentPlanes 𝒮) x
  have hTl_card : Tl.ncard = Nat.card F + 1 :=
    ncard_planesThroughLine_tangentPlanes_of_mem_blackLines hV h𝒮_planes h𝒮_ne hP1 hl
  have hTm_card : Tm.ncard = Nat.card F + 1 :=
    ncard_planesThroughLine_tangentPlanes_of_mem_blackLines hV h𝒮_planes h𝒮_ne hP1 hm
  have hTk_card : Tk.ncard = Nat.card F + 1 :=
    ncard_planesThroughLine_tangentPlanes_of_mem_blackLines hV h𝒮_planes h𝒮_ne hP1 hk
  have hTx_card : Tx.ncard = 2 * Nat.card F + 1 :=
    ncard_planesThroughPoint_tangentPlanes_of_black hV h𝒮_planes hx
  have hinter_lm : Tl ∩ Tm = {l ⊔ m} :=
    inter_planesThroughLine_tangentPlanes_eq_singleton hV h𝒮_planes h𝒮_ne hP1 hl hm hxl hxm hlm
  have hunion_card : (Tl ∪ Tm).ncard = 2 * Nat.card F + 1 := by
    have h := Set.ncard_union_add_ncard_inter Tl Tm (Set.toFinite _) (Set.toFinite _)
    rw [hTl_card, hTm_card, hinter_lm, Set.ncard_singleton] at h
    omega
  have hsub_Tx : Tl ∪ Tm ⊆ Tx := by
    rintro π (hπ | hπ)
    · rcases mem_planesThroughLine_iff.mp hπ with ⟨hπT, hlπ⟩
      exact mem_planesThroughPoint_iff.mpr ⟨hπT, hlπ hxl⟩
    · rcases mem_planesThroughLine_iff.mp hπ with ⟨hπT, hmπ⟩
      exact mem_planesThroughPoint_iff.mpr ⟨hπT, hmπ hxm⟩
  have heq_Tx : Tl ∪ Tm = Tx :=
    Set.eq_of_subset_of_ncard_le hsub_Tx (by rw [hunion_card, hTx_card]) (Set.toFinite _)
  have hTk_sub : Tk ⊆ Tl ∪ Tm := by
    rw [heq_Tx]
    intro π hπ
    rcases mem_planesThroughLine_iff.mp hπ with ⟨hπT, hkπ⟩
    exact mem_planesThroughPoint_iff.mpr ⟨hπT, hkπ hxk⟩
  have hinter_kl : Tk ∩ Tl = {k ⊔ l} :=
    inter_planesThroughLine_tangentPlanes_eq_singleton hV h𝒮_planes h𝒮_ne hP1 hk hl hxk hxl
      hlk.symm
  have hinter_km : Tk ∩ Tm = {k ⊔ m} :=
    inter_planesThroughLine_tangentPlanes_eq_singleton hV h𝒮_planes h𝒮_ne hP1 hk hm hxk hxm
      hmk.symm
  have hTk_cov : Tk ⊆ ({k ⊔ l, k ⊔ m} : Set (Projectivization.Subspace F V)) := by
    intro π hπ
    rcases hTk_sub hπ with hπl | hπm
    · have : π ∈ Tk ∩ Tl := ⟨hπ, hπl⟩
      rw [hinter_kl, Set.mem_singleton_iff] at this
      exact Or.inl this
    · have : π ∈ Tk ∩ Tm := ⟨hπ, hπm⟩
      rw [hinter_km, Set.mem_singleton_iff] at this
      exact Or.inr (Set.mem_singleton_iff.mpr this)
  have hTk_le2 : Tk.ncard ≤ 2 := by
    calc Tk.ncard
      _ ≤ ({k ⊔ l, k ⊔ m} : Set (Projectivization.Subspace F V)).ncard :=
          Set.ncard_le_ncard hTk_cov (Set.toFinite _)
      _ ≤ 2 := Set.ncard_insert_le _ _ |>.trans (by simp)
  omega

/-- No three pairwise distinct black lines pass through the same point. -/
theorem blackLines_through_blackPoint_three_eq (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮)
    {x : ℙ F V} {l m k : Projectivization.Subspace F V}
    (hl : l ∈ blackLines 𝒮) (hm : m ∈ blackLines 𝒮) (hk : k ∈ blackLines 𝒮)
    (hxl : x ∈ l) (hxm : x ∈ m) (hxk : x ∈ k) :
    l = m ∨ l = k ∨ m = k := by
  by_contra! hne
  exact not_three_distinct_blackLines_through_blackPoint hV h𝒮_planes h𝒮_ne hP1
    ((mem_blackLines_iff.mp hl).2 hxl) hl hm hk hxl hxm hxk hne.1 hne.2.1 hne.2.2

/-- Every black point `x ∈ blackPoints 𝒮` lies on at most two black lines. -/
theorem ncard_blackLines_through_blackPoint_le_two (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮)
    {x : ℙ F V} (hx : x ∈ blackPoints 𝒮) :
    {l ∈ blackLines 𝒮 | x ∈ l}.ncard ≤ 2 := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  set S : Set (Projectivization.Subspace F V) := {l ∈ blackLines 𝒮 | x ∈ l}
  by_contra! hgt
  have hS_pos : 0 < S.ncard := by omega
  obtain ⟨l, hl⟩ := (Set.ncard_pos (Set.toFinite S)).mp hS_pos
  have hSl_card : (S \ {l}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hl
  have hSl_pos : 0 < (S \ {l}).ncard := by omega
  obtain ⟨m, hm⟩ := (Set.ncard_pos (Set.toFinite _)).mp hSl_pos
  have hSlm_card : ((S \ {l}) \ {m}).ncard = (S \ {l}).ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem hm
  have hSlm_pos : 0 < ((S \ {l}) \ {m}).ncard := by omega
  obtain ⟨k, hk⟩ := (Set.ncard_pos (Set.toFinite _)).mp hSlm_pos
  have hlm : l ≠ m := fun h ↦ hm.2 (Set.mem_singleton_iff.mpr h.symm)
  have hlk : l ≠ k := fun h ↦ hk.1.2 (Set.mem_singleton_iff.mpr h.symm)
  have hmk : m ≠ k := fun h ↦ hk.2 (Set.mem_singleton_iff.mpr h.symm)
  exact not_three_distinct_blackLines_through_blackPoint hV h𝒮_planes h𝒮_ne hP1 hx
    hl.1 hm.1.1 hk.1.1.1 hl.2 hm.1.2 hk.1.1.2 hlm hlk hmk

/-- Given a black line `l` and a point `x ∈ l`, there is a unique second black line `l' ≠ l`
through `x`, and `{m ∈ blackLines 𝒮 | x ∈ m} = {l, l'}`. -/
theorem exists_second_blackLine_through_blackPoint (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮)
    {x : ℙ F V} {l : Projectivization.Subspace F V}
    (hl : l ∈ blackLines 𝒮) (hxl : x ∈ l) :
    ∃ l' : Projectivization.Subspace F V,
      l' ≠ l ∧ {m ∈ blackLines 𝒮 | x ∈ m} = {l, l'} := by
  have ⟨_, _⟩ := finite_ambient_and_subspace hV
  have hl2 : Module.finrank F l.submodule = 2 := (mem_blackLines_iff.mp hl).1
  have hx : x ∈ blackPoints 𝒮 := (mem_blackLines_iff.mp hl).2 hxl
  set Tl : Set (Projectivization.Subspace F V) := planesThroughLine (tangentPlanes 𝒮) l
  have hTl_card : Tl.ncard = Nat.card F + 1 :=
    ncard_planesThroughLine_tangentPlanes_of_mem_blackLines hV h𝒮_planes h𝒮_ne hP1 hl
  have h_ex : ∀ π : Tl, ∃ m : Projectivization.Subspace F V,
      m ∈ blackLines 𝒮 ∧ m ≤ π.1 ∧ m ≠ l ∧ ((l : Set (ℙ F V)) ∩ m).Nonempty := by
    intro π
    rcases mem_planesThroughLine_iff.mp π.2 with ⟨hπT, hlπ⟩
    obtain ⟨m, hm, hmπ, hml, hinter, _⟩ :=
      exists_other_blackLine_in_tangentPlane hV h𝒮_planes h𝒮_ne hP1 hP2 hπT hl hlπ
    exact ⟨m, hm, hmπ, hml, hinter⟩
  let otherLine : Tl → Projectivization.Subspace F V := fun π ↦ (h_ex π).choose
  let interPt : Tl → ℙ F V := fun π ↦ (h_ex π).choose_spec.2.2.2.choose
  have hinj : Function.Injective interPt := by
    intro π₁ π₂ hp_eq
    have hp₁ := (h_ex π₁).choose_spec.2.2.2.choose_spec
    have hp₂ := (h_ex π₂).choose_spec.2.2.2.choose_spec
    have hp₂' : interPt π₁ ∈ otherLine π₂ := by
      rw [hp_eq]
      exact hp₂.2
    have h_or := blackLines_through_blackPoint_three_eq hV h𝒮_planes h𝒮_ne hP1
      hl (h_ex π₁).choose_spec.1 (h_ex π₂).choose_spec.1
      hp₁.1 hp₁.2 hp₂'
    have h12 : otherLine π₁ = otherLine π₂ := by
      rcases h_or with h | h | h
      · exact absurd h.symm (h_ex π₁).choose_spec.2.2.1
      · exact absurd h.symm (h_ex π₂).choose_spec.2.2.1
      · exact h
    have hπ₁_eq : l ⊔ otherLine π₁ = π₁.1 :=
      eq_sup_of_lines_ne_le
        (mem_tangentPlanes_iff.mp (mem_planesThroughLine_iff.mp π₁.2).1).1
        hl2 (mem_blackLines_iff.mp (h_ex π₁).choose_spec.1).1
        (h_ex π₁).choose_spec.2.2.1.symm
        (mem_planesThroughLine_iff.mp π₁.2).2 (h_ex π₁).choose_spec.2.1
    have hπ₂_eq : l ⊔ otherLine π₂ = π₂.1 :=
      eq_sup_of_lines_ne_le
        (mem_tangentPlanes_iff.mp (mem_planesThroughLine_iff.mp π₂.2).1).1
        hl2 (mem_blackLines_iff.mp (h_ex π₂).choose_spec.1).1
        (h_ex π₂).choose_spec.2.2.1.symm
        (mem_planesThroughLine_iff.mp π₂.2).2 (h_ex π₂).choose_spec.2.1
    exact Subtype.ext (hπ₁_eq.symm.trans (by rw [h12, hπ₂_eq]))
  have hrange_sub : Set.range interPt ⊆ (l : Set (ℙ F V)) := by
    rintro _ ⟨π, rfl⟩
    exact (h_ex π).choose_spec.2.2.2.choose_spec.1
  have hrange_card : (Set.range interPt).ncard = Nat.card F + 1 := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_coe_set_eq, hTl_card]
  have hrange_eq : Set.range interPt = (l : Set (ℙ F V)) :=
    Set.eq_of_subset_of_ncard_le hrange_sub
      (by rw [hrange_card, ncard_line_points hV hl2]) (Set.toFinite _)
  have hx_range : x ∈ Set.range interPt := by
    rw [hrange_eq]
    exact hxl
  obtain ⟨π, hπ_eq⟩ := hx_range
  let l' : Projectivization.Subspace F V := otherLine π
  have hl'_ne : l' ≠ l := (h_ex π).choose_spec.2.2.1
  have hl'_black : l' ∈ blackLines 𝒮 := (h_ex π).choose_spec.1
  have hxl' : x ∈ l' := hπ_eq ▸ (h_ex π).choose_spec.2.2.2.choose_spec.2
  have hpair_sub : ({l, l'} : Set (Projectivization.Subspace F V)) ⊆
      {m ∈ blackLines 𝒮 | x ∈ m} := by
    intro m hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with rfl | rfl
    · exact ⟨hl, hxl⟩
    · exact ⟨hl'_black, hxl'⟩
  have hle2 : {m ∈ blackLines 𝒮 | x ∈ m}.ncard ≤
      ({l, l'} : Set (Projectivization.Subspace F V)).ncard := by
    rw [Set.ncard_pair hl'_ne.symm]
    exact ncard_blackLines_through_blackPoint_le_two hV h𝒮_planes h𝒮_ne hP1 hx
  exact ⟨l', hl'_ne, (Set.eq_of_subset_of_ncard_le hpair_sub hle2 (Set.toFinite _)).symm⟩

/-- Every black point `x ∈ blackPoints 𝒮` lies on two distinct black lines `l₁ ≠ l₂` that
exhaust `{l ∈ blackLines 𝒮 | x ∈ l}`. -/
theorem exists_two_blackLines_through_blackPoint (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮)
    {x : ℙ F V} (hx : x ∈ blackPoints 𝒮) :
    ∃ l₁ l₂ : Projectivization.Subspace F V,
      l₁ ≠ l₂ ∧ {l ∈ blackLines 𝒮 | x ∈ l} = {l₁, l₂} := by
  obtain ⟨l₁, hl₁, hxl₁⟩ :=
    exists_blackLine_containing_blackPoint hV h𝒮_planes h𝒮_ne hP1 hP2 hx
  obtain ⟨l₂, hl₂_ne, heq⟩ :=
    exists_second_blackLine_through_blackPoint hV h𝒮_planes h𝒮_ne hP1 hP2 hl₁ hxl₁
  exact ⟨l₁, l₂, hl₂_ne.symm, heq⟩

/-- Every black point `x ∈ blackPoints 𝒮` is contained in precisely `2` black lines. -/
theorem ncard_blackLines_through_blackPoint_eq_two (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} (h𝒮_planes : 𝒮 ⊆ planes F V)
    (h𝒮_ne : 𝒮.Nonempty) (hP1 : PointPlaneProperty 𝒮) (hP2 : LinePlaneProperty 𝒮)
    {x : ℙ F V} (hx : x ∈ blackPoints 𝒮) :
    {l ∈ blackLines 𝒮 | x ∈ l}.ncard = 2 := by
  obtain ⟨l₁, l₂, hne, heq⟩ :=
    exists_two_blackLines_through_blackPoint hV h𝒮_planes h𝒮_ne hP1 hP2 hx
  rw [heq, Set.ncard_pair hne]

end BlackLinesThroughBlackPoint

end Papers.arxiv_2102_03813
