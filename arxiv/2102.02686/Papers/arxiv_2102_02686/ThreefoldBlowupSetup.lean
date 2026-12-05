module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-yu Cheng, "Variation of Stratifications
   From Toric GIT", arXiv:2102.02686, https://arxiv.org/abs/2102.02686. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Toric.StarSubdivision
public import PaperLib.Geometry.Toric.PlanarFan
public import PaperLib.Geometry.Toric.SimplicialCone
public import Papers.arxiv_2102_02686.SemiChambersAndVariations
public import Papers.arxiv_2102_02686.SimplicialPicard
public import Papers.arxiv_2102_02686.SurfaceVSITExamples
public import TauCeti.Geometry.Toric.Algebraic.Fan.ProjectiveSpace.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.StarSubdivision
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 7.2 Setup: Fan, Rays, Maximal Cones, Primitive Collections, and Ample Cone of `Bl₂(ℙ³)`

This module sets up the fan, combinatorial data, Picard group, projectivity, and ample cone of
`Bl₂(ℙ³)` (Section 7.2, lines 2470–2473, and `Wall_chamber_BlP3_at_two_points.png`) of Chi-yu
Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`), continuing into
`ThreefoldBlowupNonconvex.lean`.

## Main declarations

- **Fan construction & combinatorics**: `bl2P3Rays`, `p3Fan`, `bl2P3Cone1`, `bl2P3Cone2`,
  `bl2P3Fan1`, `bl2P3Fan`, `isRegular_bl2P3Fan`, `isSimplicial_bl2P3Fan`, `isComplete_bl2P3Fan`,
  `bl2P3RayEquiv`, `bl2P3Ray`, `bl2P3Fan_rayGenerator`, `bl2P3MaxTuple`, `bl2P3MaxList`,
  `bl2P3MaxCone`, `bl2P3ConeNormal`, `bl2P3MaxCone_mem_cones`, `bl2P3_maximal_cones_iff`,
  `bl2P3PrimList6`, `bl2P3_isPrimitiveCollection_iff`, `bl2P3UnstableList6`,
  `bl2P3_mem_unstableStateFinset_iff`.
- **Picard group, projectivity, and ample cone**: `bl2P3MaxCone0`, `bl2P3Divisor`,
  `bl2P3Divisor_offCone`, `bl2P3Divisor_surjective`, `bl2P3Divisor_injective`,
  `bl2P3_finrank_picardReal`, `picardRealFunctional_bl2P3Divisor`, `isProjectiveToricFan_bl2P3Fan`,
  `bl2P3_mem_ampleCone_iff`.

## Source correspondence

`main.tex` (`arXiv:2102.02686v1`):
- Section 7.2 (`\label{blow_up_2_pts}`, lines 2470–2473) and `Wall_chamber_BlP3_at_two_points.png`.

## Formalization notes

None.
-/

public section

open Set TauCeti TauCeti.Toric
open scoped Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Fan Construction, Rays, Maximal Cones, Primitive Collections, and Unstable States -/

section Bl2P3FanSetup

private def dot3 (u v : Fin 3 → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private lemma isPrim3 (k : Fin 3) (s : ℤ) (hs : s = 1 ∨ s = -1) {v : Fin 3 → ℤ}
    (hv : v k = s) : IsPrimitive v := by
  rcases hs with rfl | rfl
  · exact isPrimitive_def.2 ⟨LinearMap.proj k, hv⟩
  · exact isPrimitive_def.2 ⟨-LinearMap.proj k, by simp [hv]⟩

/-- The six primitive ray generators of `Bl₂(ℙ³)`:
`(1,0,0), (0,1,0), (0,0,1), (-1,-1,-1), (1,1,1), (0,0,-1)`. -/
@[expose] def bl2P3Rays : Fin 6 → (Fin 3 → ℤ) :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, -1, -1], ![1, 1, 1], ![0, 0, -1]]

@[simp, grind =] theorem bl2P3Rays_zero : bl2P3Rays 0 = ![1, 0, 0] := rfl
@[simp, grind =] theorem bl2P3Rays_one : bl2P3Rays 1 = ![0, 1, 0] := rfl
@[simp, grind =] theorem bl2P3Rays_two : bl2P3Rays 2 = ![0, 0, 1] := rfl
@[simp, grind =] theorem bl2P3Rays_three : bl2P3Rays 3 = ![-1, -1, -1] := rfl
@[simp, grind =] theorem bl2P3Rays_four : bl2P3Rays 4 = ![1, 1, 1] := rfl
@[simp, grind =] theorem bl2P3Rays_five : bl2P3Rays 5 = ![0, 0, -1] := rfl

private lemma p3_basis_li :
    LinearIndependent ℝ (fun j : Fin 3 ↦ intCastVec (d := 3) (Pi.basisFun ℤ (Fin 3) j)) :=
  (isIntegralLattice_intCastVec 3).linearIndependent_basis (Pi.basisFun ℤ (Fin 3))

/-- The canonical complete regular fan of `ℙ³` in `ℝ³`. -/
noncomputable abbrev p3Fan : Fan (intCastVec (d := 3)) :=
  Fan.projectiveSpace (Pi.basisFun ℤ (Fin 3)) (isIntegralLattice_intCastVec 3)

theorem p3Fan_def :
    p3Fan = Fan.projectiveSpace (Pi.basisFun ℤ (Fin 3)) (isIntegralLattice_intCastVec 3) := rfl

theorem isRegular_p3Fan : p3Fan.IsRegular :=
  Fan.isRegular_projectiveSpace (Pi.basisFun ℤ (Fin 3)) (isIntegralLattice_intCastVec 3)

private lemma compl_sing_ne_univ (k : Option (Fin 3)) :
    ({k}ᶜ : Set (Option (Fin 3))) ≠ Set.univ := by
  intro h; have := Set.eq_univ_iff_forall.mp h k; simp at this

/-- First torus-fixed blowup center `Cone(e₀, e₁, e₂)` of `ℙ³`. -/
noncomputable abbrev bl2P3Cone1 : PointedCone ℝ (Fin 3 → ℝ) :=
  projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3)) ({none}ᶜ)

/-- Second torus-fixed blowup center `Cone(e₀, e₁, -e₀-e₁-e₂)` of `ℙ³`. -/
noncomputable abbrev bl2P3Cone2 : PointedCone ℝ (Fin 3 → ℝ) :=
  projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3)) ({some 2}ᶜ)

theorem bl2P3Cone1_mem_p3Fan : bl2P3Cone1 ∈ p3Fan.cones :=
  (Fan.mem_projectiveSpace_cones _ _).mpr ⟨{none}ᶜ, compl_sing_ne_univ none, rfl⟩

theorem bl2P3Cone2_mem_p3Fan : bl2P3Cone2 ∈ p3Fan.cones :=
  (Fan.mem_projectiveSpace_cones _ _).mpr ⟨{some 2}ᶜ, compl_sing_ne_univ (some 2), rfl⟩

private lemma bl2P3Cone1_not_le_cone2 : ¬ bl2P3Cone1 ≤ bl2P3Cone2 := by
  rw [projectiveSpaceCone_le_iff _ p3_basis_li (compl_sing_ne_univ none)]
  intro h; have h2 : some (2 : Fin 3) ∈ ({some 2}ᶜ : Set (Option (Fin 3))) := h (by simp)
  simp at h2

private lemma p3Gen_eq (k : Option (Fin 3)) :
    projectiveSpaceGenerator (Pi.basisFun ℤ (Fin 3)) k =
      match k with
      | some 0 => bl2P3Rays 0 | some 1 => bl2P3Rays 1 | some 2 => bl2P3Rays 2
      | none => bl2P3Rays 3 := by
  rcases k with _ | j
  · rw [projectiveSpaceGenerator_none]; ext c
    fin_cases c <;> simp [Fin.sum_univ_three, bl2P3Rays]
  · rw [projectiveSpaceGenerator_some]; fin_cases j <;> ext c <;> fin_cases c <;> simp [bl2P3Rays]

private lemma p3Cone_ne_bot_of_mem {S : Set (Option (Fin 3))} (h0 : some (0 : Fin 3) ∈ S) :
    projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3)) S ≠ ⊥ := by
  intro h
  have hm : intCastVec (d := 3) (bl2P3Rays 0) ∈ (⊥ : PointedCone ℝ (Fin 3 → ℝ)) := by
    rw [← h, projectiveSpaceCone_def]
    exact PointedCone.subset_hull ⟨_, ⟨some 0, h0, rfl⟩, by rw [p3Gen_eq]⟩
  have hz : bl2P3Rays 0 = 0 := intCastVec_inj.mp (by simp at hm)
  exact absurd (congrFun hz 0) (by decide)

/-- The intermediate fan `Bl₁(ℙ³)` obtained by blowing up `bl2P3Cone1`. -/
noncomputable abbrev bl2P3Fan1 : Fan (intCastVec (d := 3)) :=
  p3Fan.starSubdivisionAlong isRegular_p3Fan bl2P3Cone1_mem_p3Fan

theorem isRegular_bl2P3Fan1 : bl2P3Fan1.IsRegular :=
  Fan.isRegular_starSubdivisionAlong _ _ _

theorem bl2P3Cone2_mem_bl2P3Fan1 : bl2P3Cone2 ∈ bl2P3Fan1.cones :=
  Fan.mem_starSubdivisionAlong_cones_of_not_le _ _ _ bl2P3Cone2_mem_p3Fan
    bl2P3Cone1_not_le_cone2

/-- The smooth complete fan of `Bl₂(ℙ³)` obtained by two successive star subdivisions of `ℙ³`. -/
noncomputable abbrev bl2P3Fan : Fan (intCastVec (d := 3)) :=
  bl2P3Fan1.starSubdivisionAlong isRegular_bl2P3Fan1 bl2P3Cone2_mem_bl2P3Fan1

theorem isRegular_bl2P3Fan : bl2P3Fan.IsRegular :=
  Fan.isRegular_starSubdivisionAlong _ _ _

theorem isSimplicial_bl2P3Fan : bl2P3Fan.IsSimplicial :=
  isRegular_bl2P3Fan.isSimplicial

theorem isComplete_bl2P3Fan : bl2P3Fan.IsComplete := by
  have hsub1 : bl2P3Fan1.IsSubdivision p3Fan :=
    p3Fan.starSubdivisionAlong_isSubdivision _ _ (p3Cone_ne_bot_of_mem (by simp))
  have hsub2 : bl2P3Fan.IsSubdivision bl2P3Fan1 :=
    bl2P3Fan1.starSubdivisionAlong_isSubdivision _ _ (p3Cone_ne_bot_of_mem (by simp))
  exact (hsub2.trans hsub1).isComplete_iff.mpr (Fan.isComplete_projectiveSpace _ _)

private lemma sing_ne_univ (k : Option (Fin 3)) : ({k} : Set (Option (Fin 3))) ≠ Set.univ := by
  intro h
  rcases k with _ | j
  · have := Set.eq_univ_iff_forall.mp h (some 0); simp at this
  · have := Set.eq_univ_iff_forall.mp h none; simp at this

private noncomputable def p3Ray (k : Option (Fin 3)) : p3Fan.Ray :=
  ⟨⟨projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3)) {k},
    (Fan.mem_projectiveSpace_cones _ _).mpr ⟨{k}, sing_ne_univ k, rfl⟩⟩, by
    have hcone : projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3)) {k} =
        PointedCone.hull ℝ
          {intCastVec (d := 3) (projectiveSpaceGenerator (Pi.basisFun ℤ (Fin 3)) k)} := by
      simp [projectiveSpaceCone_def]
    have hnz : intCastVec (d := 3) (projectiveSpaceGenerator (Pi.basisFun ℤ (Fin 3)) k) ≠ 0 :=
      (linearIndepOn_projectiveSpaceGenerator (Pi.basisFun ℤ (Fin 3)) p3_basis_li
        (sing_ne_univ k)).ne_zero (Set.mem_singleton k)
    change Module.finrank ℝ (Submodule.span ℝ
      ((projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3)) {k} :
        PointedCone ℝ (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) = 1
    rw [hcone]; exact PointedCone.finrank_span_coe_hull_singleton hnz⟩

private lemma p3Ray_toCone (k : Option (Fin 3)) :
    (p3Ray k).toCone.1 = projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3)) {k} :=
  rfl

private lemma p3Ray_surjective : Function.Surjective p3Ray := by
  intro ρ
  obtain ⟨S, hS, hS_eq⟩ := (Fan.mem_projectiveSpace_cones _ _).mp ρ.toCone.2
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hbot : ρ.toCone.1 = ⊥ := by rw [← hS_eq, hemp, projectiveSpaceCone_empty]
    have hfin := ρ.finrank_span; rw [hbot] at hfin
    have h0 : Module.finrank ℝ (Submodule.span ℝ
        ((⊥ : PointedCone ℝ (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) = 0 := by simp
    omega
  obtain ⟨k, hk⟩ := hSne
  suffices hSk : S = {k} from
    ⟨k, Subtype.ext (Subtype.ext (by rw [p3Ray_toCone, ← hSk, hS_eq]))⟩
  ext m; refine ⟨fun hm ↦ ?_, fun hm ↦ (Set.mem_singleton_iff.mp hm) ▸ hk⟩
  by_contra hmk
  have hne : m ≠ k := fun h ↦ hmk (h ▸ rfl)
  have hli := (linearIndepOn_projectiveSpaceGenerator (Pi.basisFun ℤ (Fin 3)) p3_basis_li hS).mono
    (show ({k, m} : Set (Option (Fin 3))) ⊆ S from
      Set.insert_subset_iff.mpr ⟨hk, Set.singleton_subset_iff.mpr hm⟩)
  have hsub : Submodule.span ℝ (Set.range fun x : ({k, m} : Set (Option (Fin 3))) ↦
      intCastVec (d := 3) (projectiveSpaceGenerator (Pi.basisFun ℤ (Fin 3)) x.1)) ≤
      Submodule.span ℝ (ρ.toCone.1 : Set (Fin 3 → ℝ)) := by
    rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
    apply Submodule.subset_span
    rw [← hS_eq, projectiveSpaceCone_def]
    have hxS : x.1 ∈ S := by
      rcases x.2 with hxk | hxm
      · rw [hxk]; exact hk
      · rw [Set.mem_singleton_iff.mp hxm]; exact hm
    exact PointedCone.subset_hull ⟨_, ⟨x.1, hxS, rfl⟩, rfl⟩
  let e : ({k, m} : Set (Option (Fin 3))) ≃ Fin 2 :=
    { toFun := fun x ↦ if x.1 = k then 0 else 1
      invFun := ![⟨k, Set.mem_insert k _⟩, ⟨m, Set.mem_insert_of_mem k rfl⟩]
      left_inv := fun x ↦ by
        rcases x.2 with hxk | hxm
        · ext; simp [hxk]
        · have hx : x.1 = m := Set.mem_singleton_iff.mp hxm
          ext; simp [hx, hne]
      right_inv := fun j ↦ by fin_cases j <;> simp [hne] }
  have hcard : Fintype.card ({k, m} : Set (Option (Fin 3))) = 2 := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hle2 := Submodule.finrank_mono hsub
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range fun x : ({k, m} : Set (Option (Fin 3))) ↦
      intCastVec (d := 3) (projectiveSpaceGenerator (Pi.basisFun ℤ (Fin 3)) x.1))) = 2 := by
    rw [finrank_span_eq_card hli, hcard]
  have h1 := ρ.finrank_span; omega

private noncomputable def p3RayEquiv : Option (Fin 3) ≃ p3Fan.Ray :=
  Equiv.ofBijective p3Ray
    ⟨fun k₁ k₂ h ↦ by
      have hc := congrArg (fun r : p3Fan.Ray ↦ r.toCone.1) h
      simp only [p3Ray_toCone, projectiveSpaceCone_inj _ p3_basis_li (sing_ne_univ k₁)
        (sing_ne_univ k₂)] at hc
      exact Set.singleton_eq_singleton_iff.mp hc,
     p3Ray_surjective⟩

private lemma p3Fan_rayGenerator (k : Option (Fin 3)) :
    p3Fan.rayGenerator (p3Ray k) = projectiveSpaceGenerator (Pi.basisFun ℤ (Fin 3)) k := by
  rw [p3Fan.rayGenerator_def]; symm
  refine IsPrimitiveGenerator.eq_primitiveGenerator (i := intCastVec (d := 3))
    (σ := (p3Ray k).toCone.1) (ρ := (p3Ray k).toToricRay p3Fan (p3Ray k).toCone le_rfl)
    (isPrimitiveGenerator_iff.2 ⟨?_, ?_⟩) p3Fan.lattice (p3Fan.isToricCone (p3Ray k).toCone.2)
  · change intCastVec (d := 3) (projectiveSpaceGenerator (Pi.basisFun ℤ (Fin 3)) k) ∈
      ((p3Ray k).toToricRay p3Fan (p3Ray k).toCone le_rfl).toPointedCone
    rw [Fan.Ray.toPointedCone_toToricRay, p3Ray_toCone, projectiveSpaceCone_def]
    exact PointedCone.subset_hull ⟨_, ⟨k, Set.mem_singleton k, rfl⟩, rfl⟩
  · rw [p3Gen_eq]; rcases k with _ | j
    · exact isPrim3 0 (-1) (Or.inr rfl) rfl
    · fin_cases j
      · exact isPrim3 0 1 (Or.inl rfl) rfl
      · exact isPrim3 1 1 (Or.inl rfl) rfl
      · exact isPrim3 2 1 (Or.inl rfl) rfl

private lemma p3Ray_le_cone1_iff (k : Option (Fin 3)) :
    (p3Ray k).toCone.1 ≤ bl2P3Cone1 ↔ k ≠ none := by
  rw [p3Ray_toCone, projectiveSpaceCone_le_iff _ p3_basis_li (sing_ne_univ k)]
  simp [eq_comm]

private lemma p3Ray_le_cone2_iff (k : Option (Fin 3)) :
    (p3Ray k).toCone.1 ≤ bl2P3Cone2 ↔ k ≠ some 2 := by
  rw [p3Ray_toCone, projectiveSpaceCone_le_iff _ p3_basis_li (sing_ne_univ k)]
  simp [eq_comm]

private lemma card_cone1_ge_two :
    2 ≤ Nat.card {r : p3Fan.Ray // r.toCone ≤ ⟨bl2P3Cone1, bl2P3Cone1_mem_p3Fan⟩} := by
  classical
  let _ := Fintype.ofFinite p3Fan.Ray
  have h1 : 1 < Fintype.card {r : p3Fan.Ray // r.toCone ≤ ⟨bl2P3Cone1, bl2P3Cone1_mem_p3Fan⟩} := by
    refine Fintype.one_lt_card_iff.mpr
      ⟨⟨p3Ray (some 0), (p3Ray_le_cone1_iff _).mpr (by simp)⟩,
       ⟨p3Ray (some 1), (p3Ray_le_cone1_iff _).mpr (by simp)⟩, fun h ↦ ?_⟩
    have := p3RayEquiv.injective (congrArg Subtype.val h); simp at this
  rw [Nat.card_eq_fintype_card]; exact h1

private noncomputable abbrev bl2P3Emb1 : p3Fan.Ray ↪ bl2P3Fan1.Ray :=
  p3Fan.oldRayEmbedding isRegular_p3Fan bl2P3Cone1_mem_p3Fan card_cone1_ge_two

private noncomputable abbrev bl2P3RayEquiv1 : Option (Option (Fin 3)) ≃ bl2P3Fan1.Ray :=
  p3RayEquiv.optionCongr.trans
    (p3Fan.starSubdivisionRayEquiv isRegular_p3Fan bl2P3Cone1_mem_p3Fan card_cone1_ge_two)

private noncomputable def bl2P3Cone2Ray (b : Fin 3) :
    {r : bl2P3Fan1.Ray // r.toCone ≤ ⟨bl2P3Cone2, bl2P3Cone2_mem_bl2P3Fan1⟩} :=
  let kb : Option (Fin 3) := match b with | 0 => some 0 | 1 => some 1 | 2 => none
  ⟨bl2P3Emb1 (p3Ray kb), by
    change (bl2P3Emb1 (p3Ray kb)).toCone.1 ≤ bl2P3Cone2
    rw [Fan.toCone_oldRayEmbedding, p3Ray_le_cone2_iff]; fin_cases b <;> simp [kb]⟩

private lemma bl2P3Cone2Ray_inj : Function.Injective bl2P3Cone2Ray := fun a b h ↦ by
  have hk := p3RayEquiv.injective (bl2P3Emb1.injective (congrArg Subtype.val h))
  fin_cases a <;> fin_cases b <;> simp_all

private lemma bl2P3Ray1_surj_cone2 {r : bl2P3Fan1.Ray}
    (hr : r.toCone ≤ ⟨bl2P3Cone2, bl2P3Cone2_mem_bl2P3Fan1⟩) :
    ∃ k : Option (Fin 3), k ≠ some 2 ∧ r = bl2P3Emb1 (p3Ray k) := by
  have hsub1 : bl2P3Fan1.IsSubdivision p3Fan :=
    p3Fan.starSubdivisionAlong_isSubdivision _ _ (p3Cone_ne_bot_of_mem (by simp))
  obtain ⟨x, hx⟩ := bl2P3RayEquiv1.surjective r
  rcases x with _ | k
  · exfalso
    have hrx : r = p3Fan.starSubdivisionAlongRay isRegular_p3Fan bl2P3Cone1_mem_p3Fan
        (p3Fan.ne_bot_of_two_le_card_rays bl2P3Cone1_mem_p3Fan card_cone1_ge_two) := by
      rw [← hx]; exact Fan.starSubdivisionRayEquiv_none _ _ _ _
    have hle : (p3Fan.starSubdivisionAlongRay isRegular_p3Fan bl2P3Cone1_mem_p3Fan _).toCone ≤
        ⟨bl2P3Cone2, bl2P3Cone2_mem_bl2P3Fan1⟩ := hrx ▸ hr
    rw [p3Fan.starSubdivisionAlongRay_le_iff_le_leastCone,
      hsub1.leastCone_eq_self bl2P3Cone2_mem_bl2P3Fan1 bl2P3Cone2_mem_p3Fan] at hle
    exact bl2P3Cone1_not_le_cone2 hle
  · have hre : r = bl2P3Emb1 (p3Ray k) := by
      rw [← hx]; exact Fan.starSubdivisionRayEquiv_some _ _ _ _ (p3Ray k)
    have hle : (bl2P3Emb1 (p3Ray k)).toCone.1 ≤ bl2P3Cone2 := hre ▸ hr
    rw [Fan.toCone_oldRayEmbedding, p3Ray_le_cone2_iff] at hle
    exact ⟨k, hle, hre⟩

private lemma bl2P3Cone2Ray_surj (r : {r : bl2P3Fan1.Ray // r.toCone ≤
    ⟨bl2P3Cone2, bl2P3Cone2_mem_bl2P3Fan1⟩}) : ∃ b : Fin 3, bl2P3Cone2Ray b = r := by
  obtain ⟨k, hkne, hre⟩ := bl2P3Ray1_surj_cone2 r.2
  rcases k with _ | j
  · exact ⟨2, Subtype.ext hre.symm⟩
  · fin_cases j
    · exact ⟨0, Subtype.ext hre.symm⟩
    · exact ⟨1, Subtype.ext hre.symm⟩
    · exact absurd rfl hkne

private lemma bl2P3Cone2Ray_gen (b : Fin 3) :
    bl2P3Fan1.rayGenerator (bl2P3Cone2Ray b).1 = bl2P3Rays (![0, 1, 3] b) := by
  change bl2P3Fan1.rayGenerator (bl2P3Emb1 _) = _
  rw [Fan.rayGenerator_oldRayEmbedding, p3Fan_rayGenerator, p3Gen_eq]; fin_cases b <;> rfl

private lemma card_cone2_ge_two :
    2 ≤ Nat.card {r : bl2P3Fan1.Ray // r.toCone ≤ ⟨bl2P3Cone2, bl2P3Cone2_mem_bl2P3Fan1⟩} := by
  classical
  let _ := Fintype.ofFinite bl2P3Fan1.Ray
  have h1 : 1 < Fintype.card
      {r : bl2P3Fan1.Ray // r.toCone ≤ ⟨bl2P3Cone2, bl2P3Cone2_mem_bl2P3Fan1⟩} :=
    Fintype.one_lt_card_iff.mpr ⟨bl2P3Cone2Ray 0, bl2P3Cone2Ray 1,
      fun h ↦ by have := bl2P3Cone2Ray_inj h; simp at this⟩
  rw [Nat.card_eq_fintype_card]; exact h1

private def fin6ToOpt : Fin 6 ≃ Option (Option (Option (Fin 3))) where
  toFun
    | 0 => some (some (some 0)) | 1 => some (some (some 1)) | 2 => some (some (some 2))
    | 3 => some (some none) | 4 => some none | 5 => none
  invFun
    | some (some (some 0)) => 0 | some (some (some 1)) => 1 | some (some (some 2)) => 2
    | some (some none) => 3 | some none => 4 | none => 5
  left_inv k := by fin_cases k <;> rfl
  right_inv x := by
    rcases x with _ | (_ | (_ | j))
    exacts [rfl, rfl, rfl, by fin_cases j <;> rfl]

/-- Canonical bijection `Fin 6 ≃ bl2P3Fan.Ray` indexing the six rays of `Bl₂(ℙ³)`. -/
noncomputable def bl2P3RayEquiv : Fin 6 ≃ bl2P3Fan.Ray :=
  fin6ToOpt.trans (bl2P3RayEquiv1.optionCongr.trans
    (bl2P3Fan1.starSubdivisionRayEquiv isRegular_bl2P3Fan1 bl2P3Cone2_mem_bl2P3Fan1
      card_cone2_ge_two))

/-- The `k`-th ray of `bl2P3Fan`. -/
noncomputable def bl2P3Ray (k : Fin 6) : bl2P3Fan.Ray := bl2P3RayEquiv k

theorem bl2P3Ray_def (k : Fin 6) : bl2P3Ray k = bl2P3RayEquiv k := by delta bl2P3Ray; rfl

theorem bl2P3Ray_injective : Function.Injective bl2P3Ray := bl2P3RayEquiv.injective

theorem bl2P3_sum_ray {M : Type*} [AddCommMonoid M] (f : bl2P3Fan.Ray → M) :
    ∑ ρ : bl2P3Fan.Ray, f ρ = ∑ k : Fin 6, f (bl2P3Ray k) :=
  (bl2P3RayEquiv.sum_comp f).symm

private lemma barycenter_bl2P3Cone1 :
    p3Fan.barycenterVector bl2P3Cone1_mem_p3Fan = bl2P3Rays 4 := by
  classical
  let _ := Fintype.ofFinite p3Fan.Ray
  rw [Fan.barycenterVector_eq_sum_rayGenerator]
  let f : Fin 3 → {r : p3Fan.Ray // r.toCone ≤ ⟨bl2P3Cone1, bl2P3Cone1_mem_p3Fan⟩} :=
    fun j ↦ ⟨p3Ray (some j), (p3Ray_le_cone1_iff _).mpr (by simp)⟩
  have hf : Function.Bijective f :=
    ⟨fun a b h ↦ Option.some.inj (p3RayEquiv.injective (congrArg Subtype.val h)),
     fun ⟨r, hr⟩ ↦ by
      obtain ⟨k, hk⟩ := p3RayEquiv.surjective r
      have hr' : (p3Ray k).toCone.1 ≤ bl2P3Cone1 := by
        change (p3RayEquiv k).toCone.1 ≤ bl2P3Cone1; rw [hk]; exact hr
      rw [p3Ray_le_cone1_iff] at hr'
      rcases k with _ | j
      · exact absurd rfl hr'
      · exact ⟨j, Subtype.ext hk⟩⟩
  trans ∑ j : Fin 3, p3Fan.rayGenerator (f j).1
  · convert ((Equiv.ofBijective f hf).sum_comp fun ρ ↦ p3Fan.rayGenerator ρ.1).symm; rfl
  simp only [f, p3Fan_rayGenerator, p3Gen_eq, Fin.sum_univ_three]
  ext c; fin_cases c <;> decide

private lemma barycenter_bl2P3Cone2 :
    bl2P3Fan1.barycenterVector bl2P3Cone2_mem_bl2P3Fan1 = bl2P3Rays 5 := by
  classical
  let _ := Fintype.ofFinite bl2P3Fan1.Ray
  rw [Fan.barycenterVector_eq_sum_rayGenerator]
  trans ∑ j : Fin 3, bl2P3Fan1.rayGenerator (bl2P3Cone2Ray j).1
  · convert ((Equiv.ofBijective bl2P3Cone2Ray ⟨bl2P3Cone2Ray_inj, bl2P3Cone2Ray_surj⟩).sum_comp
      fun ρ ↦ bl2P3Fan1.rayGenerator ρ.1).symm; rfl
  simp only [bl2P3Cone2Ray_gen, Fin.sum_univ_three]
  ext c; fin_cases c <;> decide

@[simp, grind =] theorem bl2P3Fan_rayGenerator (k : Fin 6) :
    bl2P3Fan.rayGenerator (bl2P3Ray k) = bl2P3Rays k := by
  have hemb2 (r : bl2P3Fan1.Ray) :
      bl2P3Fan.rayGenerator (bl2P3Fan1.oldRayEmbedding isRegular_bl2P3Fan1
        bl2P3Cone2_mem_bl2P3Fan1 card_cone2_ge_two r) = bl2P3Fan1.rayGenerator r :=
    Fan.rayGenerator_oldRayEmbedding _ _ _ _ r
  have hemb1 (r : p3Fan.Ray) :
      bl2P3Fan1.rayGenerator (bl2P3Emb1 r) = p3Fan.rayGenerator r :=
    Fan.rayGenerator_oldRayEmbedding _ _ _ _ r
  have h03 (j : Option (Fin 3)) :
      bl2P3Fan.rayGenerator (bl2P3Fan1.oldRayEmbedding isRegular_bl2P3Fan1
        bl2P3Cone2_mem_bl2P3Fan1 card_cone2_ge_two (bl2P3Emb1 (p3Ray j))) =
        projectiveSpaceGenerator (Pi.basisFun ℤ (Fin 3)) j := by
    rw [hemb2, hemb1, p3Fan_rayGenerator]
  have h1_step (k : Fin 6) (j : Option (Fin 3)) (hk : fin6ToOpt k = some (some j)) :
      bl2P3Ray k = bl2P3Fan1.oldRayEmbedding isRegular_bl2P3Fan1 bl2P3Cone2_mem_bl2P3Fan1
        card_cone2_ge_two (bl2P3Emb1 (p3Ray j)) := by
    rw [bl2P3Ray_def, bl2P3RayEquiv, Equiv.trans_apply, Equiv.trans_apply, hk,
      Equiv.optionCongr_apply, Option.map_some, Fan.starSubdivisionRayEquiv_some,
      bl2P3RayEquiv1, Equiv.trans_apply, Equiv.optionCongr_apply, Option.map_some,
      Fan.starSubdivisionRayEquiv_some]; rfl
  fin_cases k
  · change bl2P3Fan.rayGenerator (bl2P3Ray 0) = bl2P3Rays 0
    rw [h1_step 0 (some 0) rfl]; exact (h03 (some 0)).trans (p3Gen_eq _)
  · change bl2P3Fan.rayGenerator (bl2P3Ray 1) = bl2P3Rays 1
    rw [h1_step 1 (some 1) rfl]; exact (h03 (some 1)).trans (p3Gen_eq _)
  · change bl2P3Fan.rayGenerator (bl2P3Ray 2) = bl2P3Rays 2
    rw [h1_step 2 (some 2) rfl]; exact (h03 (some 2)).trans (p3Gen_eq _)
  · change bl2P3Fan.rayGenerator (bl2P3Ray 3) = bl2P3Rays 3
    rw [h1_step 3 none rfl]; exact (h03 none).trans (p3Gen_eq _)
  · change bl2P3Fan.rayGenerator (bl2P3Ray 4) = bl2P3Rays 4
    rw [bl2P3Ray_def, bl2P3RayEquiv, Equiv.trans_apply, Equiv.trans_apply,
      show fin6ToOpt 4 = some none from rfl, Equiv.optionCongr_apply, Option.map_some,
      Fan.starSubdivisionRayEquiv_some, bl2P3RayEquiv1, Equiv.trans_apply,
      Equiv.optionCongr_apply, Option.map_none, Fan.starSubdivisionRayEquiv_none, hemb2,
      Fan.rayGenerator_starSubdivisionAlongRay, barycenter_bl2P3Cone1]
  · change bl2P3Fan.rayGenerator (bl2P3Ray 5) = bl2P3Rays 5
    rw [bl2P3Ray_def, bl2P3RayEquiv, Equiv.trans_apply, Equiv.trans_apply,
      show fin6ToOpt 5 = none from rfl, Equiv.optionCongr_apply, Option.map_none,
      Fan.starSubdivisionRayEquiv_none, Fan.rayGenerator_starSubdivisionAlongRay,
      barycenter_bl2P3Cone2]

private lemma bl2P3Ray_toCone_eq (k : Fin 6) :
    (bl2P3Ray k).toCone.1 = PointedCone.hull ℝ {intCastVec (d := 3) (bl2P3Rays k)} := by
  rw [← bl2P3Fan_rayGenerator k]
  have h : (bl2P3Ray k).toCone.1 =
      PointedCone.hull ℝ (intCastVec (d := 3) '' Set.range
        (primitiveGenerator bl2P3Fan.lattice (bl2P3Fan.isToricCone (bl2P3Ray k).toCone.2))) :=
    ((bl2P3Fan.isToricCone (bl2P3Ray k).toCone.2).hull_primitiveGenerator bl2P3Fan.lattice).symm
  rw [h]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    have hr := (bl2P3Fan.rayEquiv (bl2P3Ray k).toCone).apply_symm_apply r
    let ρ := (bl2P3Fan.rayEquiv (bl2P3Ray k).toCone).symm r
    have hρ1 : ρ.1 = bl2P3Ray k := by
      have hle : ρ.1.toCone ≤ (bl2P3Ray k).toCone := ρ.2
      have htr := ToricRay.eq_of_toPointedCone_le
        (bl2P3Fan.isToricCone (bl2P3Ray k).toCone.2).salient
        (ν := ρ.1.toToricRay bl2P3Fan (bl2P3Ray k).toCone hle)
        (ρ := (bl2P3Ray k).toToricRay bl2P3Fan (bl2P3Ray k).toCone le_rfl)
        (by rw [Fan.Ray.toPointedCone_toToricRay, Fan.Ray.toPointedCone_toToricRay]; exact hle)
      exact Subtype.ext (Subtype.ext (by
        simpa only [Fan.Ray.toPointedCone_toToricRay] using congrArg ToricRay.toPointedCone htr))
    have hpg : primitiveGenerator bl2P3Fan.lattice
        (bl2P3Fan.isToricCone (bl2P3Ray k).toCone.2) r = bl2P3Fan.rayGenerator (bl2P3Ray k) := by
      rw [← hr, Fan.rayEquiv_apply, Fan.primitiveGenerator_toToricRay, hρ1]
    rw [hpg]
  · intro hx; rw [hx]
    refine ⟨bl2P3Fan.rayGenerator (bl2P3Ray k),
      ⟨(bl2P3Ray k).toToricRay bl2P3Fan (bl2P3Ray k).toCone le_rfl, ?_⟩, rfl⟩
    rw [Fan.primitiveGenerator_toToricRay]

/-- Ray-index triples for the eight maximal cones of `bl2P3Fan`. -/
@[expose] def bl2P3MaxTuple : Fin 8 → Fin 3 → Fin 6 :=
  ![![1, 2, 4], ![0, 2, 4], ![0, 1, 4], ![1, 3, 5],
    ![0, 3, 5], ![0, 1, 5], ![0, 2, 3], ![1, 2, 3]]

/-- Ray-index `Finset (Fin 6)` for each of the eight maximal cones of `bl2P3Fan`. -/
@[expose] def bl2P3MaxList (m : Fin 8) : Finset (Fin 6) :=
  {bl2P3MaxTuple m 0, bl2P3MaxTuple m 1, bl2P3MaxTuple m 2}

private lemma mem_bl2P3MaxList_iff (m : Fin 8) (k : Fin 6) :
    k ∈ bl2P3MaxList m ↔ ∃ a : Fin 3, bl2P3MaxTuple m a = k := by
  simp only [bl2P3MaxList, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
    fun ⟨a, ha⟩ ↦ by subst ha; fin_cases a <;> simp⟩

/-- The `m`-th maximal 3D cone of `bl2P3Fan`. -/
@[expose] noncomputable def bl2P3MaxCone (m : Fin 8) : PointedCone ℝ (Fin 3 → ℝ) :=
  PointedCone.hull ℝ (Set.range fun a : Fin 3 ↦ intCastVec (d := 3) (bl2P3Rays (bl2P3MaxTuple m a)))

/-- Dual integral normal vectors `n_{m, a}` to the three rays of `bl2P3MaxCone m`. -/
@[expose] def bl2P3ConeNormal : Fin 8 → Fin 3 → Fin 3 → ℤ :=
  ![ ![ ![-1, 1, 0], ![-1, 0, 1], ![1, 0, 0] ],
     ![ ![1, -1, 0], ![0, -1, 1], ![0, 1, 0] ],
     ![ ![1, 0, -1], ![0, 1, -1], ![0, 0, 1] ],
     ![ ![-1, 1, 0], ![-1, 0, 0], ![1, 0, -1] ],
     ![ ![1, -1, 0], ![0, -1, 0], ![0, 1, -1] ],
     ![ ![1, 0, 0], ![0, 1, 0], ![0, 0, -1] ],
     ![ ![1, -1, 0], ![0, -1, 1], ![0, -1, 0] ],
     ![ ![-1, 1, 0], ![-1, 0, 1], ![-1, 0, 0] ] ]

private lemma bl2P3ConeNormal_dual :
    ∀ (m : Fin 8) (a b : Fin 3),
      dot3 (bl2P3ConeNormal m a) (bl2P3Rays (bl2P3MaxTuple m b)) = if a = b then 1 else 0 := by
  decide

private lemma bl2P3ConeNormal_sep :
    ∀ (m : Fin 8) (k : Fin 6), k ∉ bl2P3MaxList m →
      ∃ a : Fin 3, dot3 (bl2P3ConeNormal m a) (bl2P3Rays k) < 0 := by
  decide

private lemma bl2P3MaxTuple_inj (m : Fin 8) : Function.Injective (bl2P3MaxTuple m) := by
  have h : ∀ m : Fin 8, ∀ a b : Fin 3, bl2P3MaxTuple m a = bl2P3MaxTuple m b → a = b := by
    decide
  exact h m

private lemma bl2P3_ray_le_maxCone_iff (k : Fin 6) (m : Fin 8) :
    (bl2P3Ray k).toCone.1 ≤ bl2P3MaxCone m ↔ k ∈ bl2P3MaxList m := by
  refine ⟨fun hle ↦ ?_, fun hk ↦ ?_⟩
  · by_contra hnot
    obtain ⟨a, ha⟩ := bl2P3ConeNormal_sep m k hnot
    let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ (bl2P3ConeNormal m a 0 : ℝ) * x 0 +
          (bl2P3ConeNormal m a 1 : ℝ) * x 1 + (bl2P3ConeNormal m a 2 : ℝ) * x 2
        map_add' := fun _ _ ↦ by simp; ring
        map_smul' := fun _ _ ↦ by simp; ring }
    have hnonneg : ∀ y ∈ bl2P3MaxCone m, 0 ≤ f y := by
      intro y hy
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; linarith)
        (fun c _ _ h₁ ↦ by
          change 0 ≤ f ((c : ℝ) • _)
          rw [map_smul, smul_eq_mul]; exact mul_nonneg c.2 h₁) hy
      rintro _ ⟨b, rfl⟩
      have hd := bl2P3ConeNormal_dual m a b
      have hreal : f (intCastVec (d := 3) (bl2P3Rays (bl2P3MaxTuple m b))) =
          ((dot3 (bl2P3ConeNormal m a) (bl2P3Rays (bl2P3MaxTuple m b)) : ℤ) : ℝ) := by
        simp [f, dot3]
      rw [hreal, hd]; split_ifs <;> norm_num
    have hmem : intCastVec (d := 3) (bl2P3Rays k) ∈ bl2P3MaxCone m := by
      apply hle; rw [bl2P3Ray_toCone_eq]; exact PointedCone.subset_hull (Set.mem_singleton _)
    have hfk := hnonneg _ hmem
    have hneg : f (intCastVec (d := 3) (bl2P3Rays k)) =
        ((dot3 (bl2P3ConeNormal m a) (bl2P3Rays k) : ℤ) : ℝ) := by simp [f, dot3]
    have hlt : ((dot3 (bl2P3ConeNormal m a) (bl2P3Rays k) : ℤ) : ℝ) < 0 := by exact_mod_cast ha
    linarith
  · obtain ⟨a, rfl⟩ := (mem_bl2P3MaxList_iff m k).mp hk
    rw [bl2P3Ray_toCone_eq, bl2P3MaxCone]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨a, rfl⟩)

private lemma bl2P3MaxCone_eq_p3_6 :
    bl2P3MaxCone 6 =
      projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3)) {some 1}ᶜ := by
  rw [bl2P3MaxCone, projectiveSpaceCone_def]; congr 1; ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl⟩; fin_cases a
    · exact ⟨_, ⟨some 0, by simp, rfl⟩, by rw [p3Gen_eq]; rfl⟩
    · exact ⟨_, ⟨some 2, by simp, rfl⟩, by rw [p3Gen_eq]; rfl⟩
    · exact ⟨_, ⟨none, by simp, rfl⟩, by rw [p3Gen_eq]; rfl⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    rcases k with _ | j
    · exact ⟨2, by rw [p3Gen_eq]; rfl⟩
    · fin_cases j
      · exact ⟨0, by rw [p3Gen_eq]; rfl⟩
      · exact absurd rfl hk
      · exact ⟨1, by rw [p3Gen_eq]; rfl⟩

private lemma bl2P3MaxCone_eq_p3_7 :
    bl2P3MaxCone 7 =
      projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3)) {some 0}ᶜ := by
  rw [bl2P3MaxCone, projectiveSpaceCone_def]; congr 1; ext x
  simp only [Set.mem_range, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl⟩; fin_cases a
    · exact ⟨_, ⟨some 1, by simp, rfl⟩, by rw [p3Gen_eq]; rfl⟩
    · exact ⟨_, ⟨some 2, by simp, rfl⟩, by rw [p3Gen_eq]; rfl⟩
    · exact ⟨_, ⟨none, by simp, rfl⟩, by rw [p3Gen_eq]; rfl⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    rcases k with _ | j
    · exact ⟨2, by rw [p3Gen_eq]; rfl⟩
    · fin_cases j
      · exact absurd rfl hk
      · exact ⟨0, by rw [p3Gen_eq]; rfl⟩
      · exact ⟨1, by rw [p3Gen_eq]; rfl⟩

private lemma starSubdivisionCone_bl2P3Cone1_eq (a : Fin 3) :
    let σ₁ := bl2P3Cone1
    let hσ₁ := bl2P3Cone1_mem_p3Fan
    let hτ := p3Fan.isToricCone hσ₁
    let A := ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ₁) hτ.fg
    let r₀ := p3Fan.rayEquiv ⟨σ₁, hσ₁⟩ ⟨p3Ray (some a), (p3Ray_le_cone1_iff _).mpr (by simp)⟩
    starSubdivisionCone p3Fan.lattice A hτ {some r₀}ᶜ = bl2P3MaxCone (Fin.castAdd 5 a) := by
  intro σ₁ hσ₁ hτ A r₀
  rw [starSubdivisionCone_def, bl2P3MaxCone]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range]
  have hgen (ρ : ToricRay σ₁) :
      primitiveGenerator p3Fan.lattice hτ ρ =
        p3Fan.rayGenerator ((p3Fan.rayEquiv ⟨σ₁, hσ₁⟩).symm ρ).1 := by
    conv_lhs => rw [← (p3Fan.rayEquiv ⟨σ₁, hσ₁⟩).apply_symm_apply ρ]
    rw [Fan.rayEquiv_apply, Fan.primitiveGenerator_toToricRay]
  have hbar : starSubdivisionGenerator p3Fan.lattice A hτ none = bl2P3Rays 4 := by
    rw [starSubdivisionGenerator_none, ← barycenter_bl2P3Cone1, Fan.barycenterVector_def]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    rcases k with _ | ρ
    · rw [hbar]; exact ⟨2, by fin_cases a <;> rfl⟩
    · have hne : ρ ≠ r₀ := fun h ↦ hk (congrArg some h)
      let p := (p3Fan.rayEquiv ⟨σ₁, hσ₁⟩).symm ρ
      obtain ⟨j, hj⟩ := p3RayEquiv.surjective p.1
      have hj' : (p3Ray j).toCone.1 ≤ σ₁ := by
        change (p3RayEquiv j).toCone.1 ≤ σ₁; rw [hj]; exact p.2
      rw [p3Ray_le_cone1_iff] at hj'
      rcases j with _ | b
      · exact absurd rfl hj'
      · have hba : b ≠ a := fun h ↦ hne <| by
          apply (p3Fan.rayEquiv ⟨σ₁, hσ₁⟩).symm.injective
          apply Subtype.ext; dsimp only [r₀, p]
          rw [Equiv.symm_apply_apply, ← hj, h]; rfl
        have hpg : starSubdivisionGenerator p3Fan.lattice A hτ (some ρ) =
            bl2P3Rays (Fin.castAdd 3 b) := by
          rw [starSubdivisionGenerator_some, hgen ρ]
          change p3Fan.rayGenerator p.1 = _
          rw [← hj]; change p3Fan.rayGenerator (p3Ray (some b)) = _
          rw [p3Fan_rayGenerator, p3Gen_eq]; fin_cases b <;> rfl
        rw [hpg]
        fin_cases a <;> fin_cases b <;> first
          | exact absurd rfl hba | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    have h4 : bl2P3Rays 4 = starSubdivisionGenerator p3Fan.lattice A hτ none := hbar.symm
    have hs (b : Fin 3) (hba : b ≠ a) :
        ∃ y ∈ ({some r₀}ᶜ : Set (Option (ToricRay σ₁))),
          starSubdivisionGenerator p3Fan.lattice A hτ y = bl2P3Rays (Fin.castAdd 3 b) := by
      let rb := p3Fan.rayEquiv ⟨σ₁, hσ₁⟩ ⟨p3Ray (some b), (p3Ray_le_cone1_iff _).mpr (by simp)⟩
      refine ⟨some rb, fun h ↦ hba ?_, ?_⟩
      · have heq := congrArg (p3Fan.rayEquiv ⟨σ₁, hσ₁⟩).symm (Option.some.inj h)
        dsimp only [rb, r₀] at heq
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at heq
        exact Option.some.inj (p3RayEquiv.injective (congrArg Subtype.val heq))
      · rw [starSubdivisionGenerator_some, hgen rb]
        simp only [rb, Equiv.symm_apply_apply, p3Fan_rayGenerator, p3Gen_eq]
        fin_cases b <;> rfl
    fin_cases a <;> fin_cases i <;>
      first
        | exact ⟨_, ⟨none, by simp, h4.symm⟩, rfl⟩
        | (obtain ⟨y, hy, hy_eq⟩ := hs 0 (by decide); exact ⟨_, ⟨y, hy, hy_eq⟩, rfl⟩)
        | (obtain ⟨y, hy, hy_eq⟩ := hs 1 (by decide); exact ⟨_, ⟨y, hy, hy_eq⟩, rfl⟩)
        | (obtain ⟨y, hy, hy_eq⟩ := hs 2 (by decide); exact ⟨_, ⟨y, hy, hy_eq⟩, rfl⟩)

private lemma starSubdivisionCone_bl2P3Cone2_eq (a : Fin 3) :
    let σ₂ := bl2P3Cone2
    let hσ₂ := bl2P3Cone2_mem_bl2P3Fan1
    let hτ := bl2P3Fan1.isToricCone hσ₂
    let A := ToricRay.faceFinset (PointedCone.IsFaceOf.refl σ₂) hτ.fg
    let r₀ := bl2P3Fan1.rayEquiv ⟨σ₂, hσ₂⟩ (bl2P3Cone2Ray a)
    starSubdivisionCone bl2P3Fan1.lattice A hτ {some r₀}ᶜ =
      bl2P3MaxCone ⟨3 + a.1, by omega⟩ := by
  intro σ₂ hσ₂ hτ A r₀
  rw [starSubdivisionCone_def, bl2P3MaxCone]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range]
  have hgen (ρ : ToricRay σ₂) :
      primitiveGenerator bl2P3Fan1.lattice hτ ρ =
        bl2P3Fan1.rayGenerator ((bl2P3Fan1.rayEquiv ⟨σ₂, hσ₂⟩).symm ρ).1 := by
    conv_lhs => rw [← (bl2P3Fan1.rayEquiv ⟨σ₂, hσ₂⟩).apply_symm_apply ρ]
    rw [Fan.rayEquiv_apply, Fan.primitiveGenerator_toToricRay]
  have hbar : starSubdivisionGenerator bl2P3Fan1.lattice A hτ none = bl2P3Rays 5 := by
    rw [starSubdivisionGenerator_none, ← barycenter_bl2P3Cone2, Fan.barycenterVector_def]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    rcases k with _ | ρ
    · rw [hbar]; exact ⟨2, by fin_cases a <;> rfl⟩
    · have hne : ρ ≠ r₀ := fun h ↦ hk (congrArg some h)
      let p := (bl2P3Fan1.rayEquiv ⟨σ₂, hσ₂⟩).symm ρ
      obtain ⟨b, hbp⟩ := bl2P3Cone2Ray_surj p
      have hba : b ≠ a := fun h ↦ hne <| by
        apply (bl2P3Fan1.rayEquiv ⟨σ₂, hσ₂⟩).symm.injective
        change p = (bl2P3Fan1.rayEquiv ⟨σ₂, hσ₂⟩).symm r₀
        rw [← hbp, Equiv.symm_apply_apply, h]
      have hpg : starSubdivisionGenerator bl2P3Fan1.lattice A hτ (some ρ) =
          bl2P3Rays (![0, 1, 3] b) := by
        rw [starSubdivisionGenerator_some, hgen ρ]
        change bl2P3Fan1.rayGenerator p.1 = _
        rw [← hbp]; exact bl2P3Cone2Ray_gen b
      rw [hpg]
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl hba | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩
  · rintro ⟨i, rfl⟩
    have h5 : bl2P3Rays 5 = starSubdivisionGenerator bl2P3Fan1.lattice A hτ none := hbar.symm
    have hs (b : Fin 3) (hba : b ≠ a) :
        ∃ y ∈ ({some r₀}ᶜ : Set (Option (ToricRay σ₂))),
          starSubdivisionGenerator bl2P3Fan1.lattice A hτ y = bl2P3Rays (![0, 1, 3] b) := by
      let rb := bl2P3Fan1.rayEquiv ⟨σ₂, hσ₂⟩ (bl2P3Cone2Ray b)
      refine ⟨some rb, fun h ↦ hba ?_, ?_⟩
      · have heq := congrArg (bl2P3Fan1.rayEquiv ⟨σ₂, hσ₂⟩).symm (Option.some.inj h)
        dsimp only [rb, r₀] at heq; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at heq
        exact bl2P3Cone2Ray_inj heq
      · rw [starSubdivisionGenerator_some, hgen rb]
        simp only [rb, Equiv.symm_apply_apply]; exact bl2P3Cone2Ray_gen b
    fin_cases a <;> fin_cases i <;>
      first
        | exact ⟨_, ⟨none, by simp, h5.symm⟩, rfl⟩
        | (obtain ⟨y, hy, hy_eq⟩ := hs 0 (by decide); exact ⟨_, ⟨y, hy, hy_eq⟩, rfl⟩)
        | (obtain ⟨y, hy, hy_eq⟩ := hs 1 (by decide); exact ⟨_, ⟨y, hy, hy_eq⟩, rfl⟩)
        | (obtain ⟨y, hy, hy_eq⟩ := hs 2 (by decide); exact ⟨_, ⟨y, hy, hy_eq⟩, rfl⟩)

private lemma bl2P3MaxCone_mem_fan1 (m : Fin 8) (hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 6 ∨ m = 7) :
    bl2P3MaxCone m ∈ bl2P3Fan1.cones := by
  have mk1 (a : Fin 3) : bl2P3MaxCone (Fin.castAdd 5 a) ∈ bl2P3Fan1.cones := by
    rw [← starSubdivisionCone_bl2P3Cone1_eq a]
    refine (Fan.mem_starSubdivisionAlong_cones _ _ _).mpr
      (Or.inr ⟨bl2P3Cone1, bl2P3Cone1_mem_p3Fan, le_rfl,
        (Fan.mem_starSubdivision_cones _ _ _).mpr ?_⟩)
    let r₀ := p3Fan.rayEquiv ⟨bl2P3Cone1, bl2P3Cone1_mem_p3Fan⟩
      ⟨p3Ray (some a), (p3Ray_le_cone1_iff _).mpr (by simp)⟩
    exact ⟨{some r₀}ᶜ, ⟨r₀, (ToricRay.mem_faceFinset _ _).mpr r₀.1.isFaceOf.le, by simp⟩, rfl⟩
  have mkp3 (j : Fin 3) : projectiveSpaceCone (Pi.basisFun ℤ (Fin 3))
      (intCastVec (d := 3)) {some j}ᶜ ∈ bl2P3Fan1.cones := by
    refine Fan.mem_starSubdivisionAlong_cones_of_not_le _ _ _
      ((Fan.mem_projectiveSpace_cones _ _).mpr ⟨{some j}ᶜ, compl_sing_ne_univ (some j), rfl⟩) ?_
    rw [projectiveSpaceCone_le_iff _ p3_basis_li (compl_sing_ne_univ none)]
    intro h; have := h (by simp : some j ∈ ({none}ᶜ : Set (Option (Fin 3)))); simp at this
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact mk1 0
  · exact mk1 1
  · exact mk1 2
  · rw [bl2P3MaxCone_eq_p3_6]; exact mkp3 1
  · rw [bl2P3MaxCone_eq_p3_7]; exact mkp3 0

private lemma bl2P3Cone2_not_le_maxCone (m : Fin 8)
    (hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 6 ∨ m = 7) : ¬ bl2P3Cone2 ≤ bl2P3MaxCone m := by
  have hmem (k : Option (Fin 3)) (hk : k ∈ ({some 2}ᶜ : Set (Option (Fin 3)))) :
      intCastVec (d := 3) (projectiveSpaceGenerator (Pi.basisFun ℤ (Fin 3)) k) ∈ bl2P3Cone2 := by
    dsimp only [bl2P3Cone2]; rw [projectiveSpaceCone_def]
    exact PointedCone.subset_hull ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  intro hle
  have hnot (j : Fin 6) (hj : j ∉ bl2P3MaxList m) :
      intCastVec (d := 3) (bl2P3Rays j) ∉ bl2P3MaxCone m := fun hm' ↦ by
    have h1 : (bl2P3Ray j).toCone.1 ≤ bl2P3MaxCone m := by
      rw [bl2P3Ray_toCone_eq, Submodule.span_singleton_le_iff_mem]; exact hm'
    exact hj ((bl2P3_ray_le_maxCone_iff j m).mp h1)
  have hmem_ray (k : Option (Fin 3)) (j : Fin 6)
      (hk : k ∈ ({some 2}ᶜ : Set (Option (Fin 3))))
      (hgen : projectiveSpaceGenerator (Pi.basisFun ℤ (Fin 3)) k = bl2P3Rays j) :
      intCastVec (d := 3) (bl2P3Rays j) ∈ bl2P3MaxCone m := by
    rw [← hgen]; exact hle (hmem k hk)
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact hnot 3 (by decide) (hmem_ray none 3 (by simp) (p3Gen_eq none))
      | exact hnot 1 (by decide) (hmem_ray (some 1) 1 (by simp) (p3Gen_eq (some 1)))
      | exact hnot 0 (by decide) (hmem_ray (some 0) 0 (by simp) (p3Gen_eq (some 0)))

/-- Every `bl2P3MaxCone m` (`m : Fin 8`) is a cone of `bl2P3Fan`. -/
theorem bl2P3MaxCone_mem_cones (m : Fin 8) : bl2P3MaxCone m ∈ bl2P3Fan.cones := by
  by_cases hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 6 ∨ m = 7
  · exact Fan.mem_starSubdivisionAlong_cones_of_not_le _ _ _
      (bl2P3MaxCone_mem_fan1 m hm) (bl2P3Cone2_not_le_maxCone m hm)
  · have hm' : m = 3 ∨ m = 4 ∨ m = 5 := by fin_cases m <;> simp_all
    have mk2 (a : Fin 3) : bl2P3MaxCone ⟨3 + a.1, by omega⟩ ∈ bl2P3Fan.cones := by
      rw [← starSubdivisionCone_bl2P3Cone2_eq a]
      refine (Fan.mem_starSubdivisionAlong_cones _ _ _).mpr
        (Or.inr ⟨bl2P3Cone2, bl2P3Cone2_mem_bl2P3Fan1, le_rfl,
          (Fan.mem_starSubdivision_cones _ _ _).mpr ?_⟩)
      let r₀ := bl2P3Fan1.rayEquiv ⟨bl2P3Cone2, bl2P3Cone2_mem_bl2P3Fan1⟩ (bl2P3Cone2Ray a)
      exact ⟨{some r₀}ᶜ, ⟨r₀, (ToricRay.mem_faceFinset _ _).mpr r₀.1.isFaceOf.le, by simp⟩, rfl⟩
    rcases hm' with rfl | rfl | rfl
    exacts [mk2 0, mk2 1, mk2 2]

private lemma exists_le_maxCone_of_mem_cones {C : PointedCone ℝ (Fin 3 → ℝ)}
    (hC : C ∈ bl2P3Fan.cones) : ∃ m : Fin 8, C ≤ bl2P3MaxCone m := by
  rcases (Fan.mem_starSubdivisionAlong_cones _ _ _).mp hC with
    ⟨hC1, hnot2⟩ | ⟨τ, hτ, h2τ, hCstar⟩
  · rcases (Fan.mem_starSubdivisionAlong_cones _ _ _).mp hC1 with
      ⟨hC0, hnot1⟩ | ⟨τ, hτ, h1τ, hCstar⟩
    · obtain ⟨S, hS, rfl⟩ := (Fan.mem_projectiveSpace_cones _ _).mp hC0
      rw [projectiveSpaceCone_le_iff _ p3_basis_li (compl_sing_ne_univ none)] at hnot1
      rw [projectiveSpaceCone_le_iff _ p3_basis_li (compl_sing_ne_univ (some 2))] at hnot2
      by_cases h0 : some (0 : Fin 3) ∈ S
      · by_cases h1 : some (1 : Fin 3) ∈ S
        · have h2 : some (2 : Fin 3) ∉ S := fun h2' ↦ hnot1 fun k hk ↦ by
            rcases k with _ | j
            · simp at hk
            · fin_cases j <;> assumption
          have hn : (none : Option (Fin 3)) ∉ S := fun hn' ↦ hnot2 fun k hk ↦ by
            rcases k with _ | j
            · exact hn'
            · fin_cases j
              · exact h0
              · exact h1
              · simp at hk
          refine ⟨2, ?_⟩
          have hsub : projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3)) S ≤
              projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3))
                {some 0, some 1} := projectiveSpaceCone_mono _ fun k hk ↦ by
            rcases k with _ | j
            · exact absurd hk hn
            · fin_cases j
              · simp
              · simp
              · exact absurd hk h2
          refine hsub.trans ?_
          rw [projectiveSpaceCone_def, bl2P3MaxCone, Submodule.span_le]
          rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          apply PointedCone.subset_hull
          rcases Finset.mem_insert.mp (by simpa using hk : k ∈ ({some 0, some 1} : Finset _)) with
            rfl | hk'
          · exact ⟨0, by rw [p3Gen_eq]; rfl⟩
          · rw [Finset.mem_singleton.mp hk']; exact ⟨1, by rw [p3Gen_eq]; rfl⟩
        · refine ⟨6, ?_⟩; rw [bl2P3MaxCone_eq_p3_6]
          exact projectiveSpaceCone_mono _ fun k hk ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact fun h ↦ h1 (h ▸ hk)
      · refine ⟨7, ?_⟩; rw [bl2P3MaxCone_eq_p3_7]
        exact projectiveSpaceCone_mono _ fun k hk ↦ by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact fun h ↦ h0 (h ▸ hk)
    · obtain ⟨S, hS, hS_eq⟩ := (Fan.mem_projectiveSpace_cones _ _).mp hτ
      have h1S : bl2P3Cone1 ≤ projectiveSpaceCone (Pi.basisFun ℤ (Fin 3))
          (intCastVec (d := 3)) S := hS_eq ▸ h1τ
      rw [projectiveSpaceCone_le_iff _ p3_basis_li (compl_sing_ne_univ none)] at h1S
      have hτ_eq : τ = bl2P3Cone1 := by
        rw [← hS_eq, projectiveSpaceCone_inj _ p3_basis_li hS (compl_sing_ne_univ none)]
        ext k; refine ⟨fun hk ↦ ?_, fun hk ↦ h1S hk⟩
        intro hkn; subst hkn; apply hS; ext m
        rcases m with _ | j
        · exact iff_true_intro hk
        · exact iff_true_intro (h1S (by simp))
      clear hS_eq hS h1S; subst hτ_eq
      obtain ⟨S', ⟨ρ, hρA, hρS⟩, rfl⟩ := (Fan.mem_starSubdivision_cones _ _ _).mp hCstar
      let p := (p3Fan.rayEquiv ⟨bl2P3Cone1, bl2P3Cone1_mem_p3Fan⟩).symm ρ
      obtain ⟨k, hk⟩ := p3RayEquiv.surjective p.1
      have hk' : (p3Ray k).toCone.1 ≤ bl2P3Cone1 := by
        change (p3RayEquiv k).toCone.1 ≤ bl2P3Cone1; rw [hk]; exact p.2
      rw [p3Ray_le_cone1_iff] at hk'
      rcases k with _ | a
      · exact absurd rfl hk'
      · have hρ_eq : ρ = p3Fan.rayEquiv ⟨bl2P3Cone1, bl2P3Cone1_mem_p3Fan⟩
            ⟨p3Ray (some a), (p3Ray_le_cone1_iff _).mpr (by simp)⟩ := by
          apply (p3Fan.rayEquiv ⟨bl2P3Cone1, bl2P3Cone1_mem_p3Fan⟩).symm.injective
          apply Subtype.ext; rw [Equiv.symm_apply_apply]; exact hk.symm
        refine ⟨Fin.castAdd 5 a, ?_⟩
        rw [← starSubdivisionCone_bl2P3Cone1_eq a, ← hρ_eq]
        exact starSubdivisionCone_mono _ _ _ (Set.subset_compl_singleton_iff.mpr hρS)
  · obtain ⟨σ, hσ, hτσ⟩ := p3Fan.exists_cone_le_of_mem_starSubdivisionAlong_cones _ _ hτ
    obtain ⟨S, hS, rfl⟩ := (Fan.mem_projectiveSpace_cones _ _).mp hσ
    have h2σ : bl2P3Cone2 ≤ projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3)) S :=
      h2τ.trans hτσ
    rw [projectiveSpaceCone_le_iff _ p3_basis_li (compl_sing_ne_univ (some 2))] at h2σ
    have hσ_eq : projectiveSpaceCone (Pi.basisFun ℤ (Fin 3)) (intCastVec (d := 3)) S =
        bl2P3Cone2 := by
      rw [projectiveSpaceCone_inj _ p3_basis_li hS (compl_sing_ne_univ (some 2))]
      ext k; refine ⟨fun hk ↦ ?_, fun hk ↦ h2σ hk⟩
      intro hk2; subst hk2; apply hS; ext m
      rcases m with _ | j
      · exact iff_true_intro (h2σ (by simp))
      · by_cases hj : j = 2
        · subst hj; exact iff_true_intro hk
        · exact iff_true_intro (h2σ (by simp [hj]))
    have hτ_eq : τ = bl2P3Cone2 := le_antisymm (hσ_eq ▸ hτσ) h2τ
    clear hσ_eq hτσ h2σ hS hσ; subst hτ_eq
    obtain ⟨S', ⟨ρ, hρA, hρS⟩, rfl⟩ := (Fan.mem_starSubdivision_cones _ _ _).mp hCstar
    let p := (bl2P3Fan1.rayEquiv ⟨bl2P3Cone2, bl2P3Cone2_mem_bl2P3Fan1⟩).symm ρ
    obtain ⟨a, ha⟩ := bl2P3Cone2Ray_surj p
    have hρ_eq : ρ = bl2P3Fan1.rayEquiv ⟨bl2P3Cone2, bl2P3Cone2_mem_bl2P3Fan1⟩
        (bl2P3Cone2Ray a) := by
      apply (bl2P3Fan1.rayEquiv ⟨bl2P3Cone2, bl2P3Cone2_mem_bl2P3Fan1⟩).symm.injective
      rw [Equiv.symm_apply_apply]; exact ha.symm
    refine ⟨⟨3 + a.1, by omega⟩, ?_⟩
    rw [← starSubdivisionCone_bl2P3Cone2_eq a, ← hρ_eq]
    exact starSubdivisionCone_mono _ _ _ (Set.subset_compl_singleton_iff.mpr hρS)

private lemma bl2P3MaxCone_inj {m₁ m₂ : Fin 8} (h : bl2P3MaxCone m₁ ≤ bl2P3MaxCone m₂) :
    m₁ = m₂ := by
  have hlist : bl2P3MaxList m₁ ⊆ bl2P3MaxList m₂ := fun k hk ↦
    (bl2P3_ray_le_maxCone_iff k m₂).mp (((bl2P3_ray_le_maxCone_iff k m₁).mpr hk).trans h)
  have hd : ∀ a b : Fin 8, bl2P3MaxList a ⊆ bl2P3MaxList b → a = b := by decide
  exact hd m₁ m₂ hlist

/-- Characterization of the eight maximal cones of `bl2P3Fan`. -/
theorem bl2P3_maximal_cones_iff (σ : PointedCone ℝ (Fin 3 → ℝ)) :
    Maximal (· ∈ bl2P3Fan.cones) σ ↔ ∃ m : Fin 8, σ = bl2P3MaxCone m := by
  refine ⟨fun hσ ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ ⟨bl2P3MaxCone_mem_cones m, fun τ hτ hle ↦ ?_⟩⟩
  · obtain ⟨m, hm⟩ := exists_le_maxCone_of_mem_cones hσ.prop
    exact ⟨m, (hσ.eq_of_ge (bl2P3MaxCone_mem_cones m) hm).symm⟩
  · obtain ⟨m', hm'⟩ := exists_le_maxCone_of_mem_cones hτ
    have heq := bl2P3MaxCone_inj (hle.trans hm')
    rw [← heq] at hm'; exact hm'

/-- The five primitive collections of `Bl₂(ℙ³)`:
`{2,5}`, `{3,4}`, `{4,5}`, `{0,1,2}`, `{0,1,3}`. -/
@[expose] def bl2P3PrimList6 : Finset (Finset (Fin 6)) :=
  { {2, 5}, {3, 4}, {4, 5}, {0, 1, 2}, {0, 1, 3} }

private lemma bl2P3_image_symm_cancel (C : Finset (Fin 6)) :
    (C.image bl2P3Ray).image bl2P3RayEquiv.symm = C := by
  refine Finset.ext fun k ↦ ?_; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨j, hj, hjρ⟩, hjk⟩ ↦ by
    rwa [← hjk, ← hjρ, bl2P3Ray_def, bl2P3RayEquiv.symm_apply_apply],
    fun hk ↦ ⟨bl2P3Ray k, ⟨k, hk, rfl⟩, by rw [bl2P3Ray_def, bl2P3RayEquiv.symm_apply_apply]⟩⟩

private lemma bl2P3_symm_image_cancel (C : Finset bl2P3Fan.Ray) :
    (C.image bl2P3RayEquiv.symm).image bl2P3Ray = C := by
  refine Finset.ext fun ρ ↦ ?_; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨ρ', hρ', hk⟩, hρ⟩ ↦ by
    rwa [← hρ, bl2P3Ray_def, ← hk, bl2P3RayEquiv.apply_symm_apply],
    fun hρ ↦ ⟨bl2P3RayEquiv.symm ρ, ⟨ρ, hρ, rfl⟩,
      by rw [bl2P3Ray_def, bl2P3RayEquiv.apply_symm_apply]⟩⟩

/-- Exact classification of primitive collections of `bl2P3Fan` over `Finset (Fin 6)`. -/
theorem bl2P3_isPrimitiveCollection_image_iff (C : Finset (Fin 6)) :
    bl2P3Fan.IsPrimitiveCollection (C.image bl2P3Ray) ↔ C ∈ bl2P3PrimList6 := by
  have hcone (S : Finset (Fin 6)) :
      (∃ σ ∈ bl2P3Fan.cones, ∀ ρ ∈ S.image bl2P3Ray, ρ.toCone.1 ≤ σ) ↔
        ∃ m : Fin 8, S ⊆ bl2P3MaxList m := by
    constructor
    · rintro ⟨σ, hσ, hS⟩; obtain ⟨m, hm⟩ := exists_le_maxCone_of_mem_cones hσ
      exact ⟨m, fun k hk ↦ (bl2P3_ray_le_maxCone_iff k m).mp
        ((hS _ (Finset.mem_image_of_mem bl2P3Ray hk)).trans hm)⟩
    · rintro ⟨m, hm⟩
      exact ⟨bl2P3MaxCone m, bl2P3MaxCone_mem_cones m, fun ρ hρ ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρ
        exact (bl2P3_ray_le_maxCone_iff k m).mpr (hm hk)⟩
  have himg_ssub (Q : Finset bl2P3Fan.Ray) (hQ : Q ⊂ C.image bl2P3Ray) :
      ∃ Q' ⊂ C, Q'.image bl2P3Ray = Q :=
    ⟨Q.image bl2P3RayEquiv.symm, bl2P3_image_symm_cancel C ▸
      (Finset.image_ssubset_image bl2P3RayEquiv.symm.injective).mpr hQ,
      bl2P3_symm_image_cancel Q⟩
  rw [bl2P3Fan.isPrimitiveCollection_def]
  have hprim : ∀ S : Finset (Fin 6),
      ((¬ ∃ m : Fin 8, S ⊆ bl2P3MaxList m) ∧
        (∀ Q ⊂ S, ∃ m : Fin 8, Q ⊆ bl2P3MaxList m)) ↔ S ∈ bl2P3PrimList6 := by decide
  rw [← hprim C, hcone C]
  refine and_congr_right fun _ ↦ ⟨fun h Q hQ ↦ ?_, fun h Q hQ ↦ ?_⟩
  · exact (hcone Q).mp (h (Q.image bl2P3Ray)
      ((Finset.image_ssubset_image bl2P3Ray_injective).mpr hQ))
  · obtain ⟨Q', hQ'C, rfl⟩ := himg_ssub Q hQ
    exact (hcone Q').mpr (h Q' hQ'C)

/-- Exact classification of primitive collections of `bl2P3Fan`. -/
theorem bl2P3_isPrimitiveCollection_iff (C : Finset bl2P3Fan.Ray) :
    bl2P3Fan.IsPrimitiveCollection C ↔ C.image bl2P3RayEquiv.symm ∈ bl2P3PrimList6 := by
  conv_lhs => rw [← bl2P3_symm_image_cancel C]
  exact bl2P3_isPrimitiveCollection_image_iff (C.image bl2P3RayEquiv.symm)

/-- Boolean membership predicate characterizing unstable ray subsets of `Bl₂(ℙ³)`. -/
@[expose] def bl2P3IsUnstableMask6 (b₀ b₁ b₂ b₃ b₄ b₅ : Bool) : Bool :=
  (!b₂ && !b₅) || (!b₃ && !b₄) || (!b₄ && !b₅) ||
    (!b₀ && !b₁ && !b₂) || (!b₀ && !b₁ && !b₃)

/-- The 37 unstable states `𝓛(Bl₂(ℙ³))` over `Fin 6`. -/
@[expose] def bl2P3UnstableList6 : Finset (Finset (Fin 6)) :=
  Finset.univ.filter fun S ↦ ∃ C ∈ bl2P3PrimList6, Disjoint S C

private lemma isUnstableMask6_iff (S : Finset (Fin 6)) :
    (∃ C ∈ bl2P3PrimList6, Disjoint S C) ↔
      bl2P3IsUnstableMask6 (0 ∈ S) (1 ∈ S) (2 ∈ S) (3 ∈ S) (4 ∈ S) (5 ∈ S) = true := by
  simp only [bl2P3PrimList6, Finset.mem_insert, Finset.mem_singleton, bl2P3IsUnstableMask6]
  cases h0 : decide ((0 : Fin 6) ∈ S) <;> cases h1 : decide ((1 : Fin 6) ∈ S) <;>
    cases h2 : decide ((2 : Fin 6) ∈ S) <;> cases h3 : decide ((3 : Fin 6) ∈ S) <;>
    cases h4 : decide ((4 : Fin 6) ∈ S) <;> cases h5 : decide ((5 : Fin 6) ∈ S) <;>
    simp_all

theorem bl2P3_mem_unstableList6_iff (S : Finset (Fin 6)) :
    S ∈ bl2P3UnstableList6 ↔
      bl2P3IsUnstableMask6 (0 ∈ S) (1 ∈ S) (2 ∈ S) (3 ∈ S) (4 ∈ S) (5 ∈ S) = true := by
  rw [bl2P3UnstableList6, Finset.mem_filter, and_iff_right (Finset.mem_univ _), isUnstableMask6_iff]

theorem bl2P3UnstableList6_card : bl2P3UnstableList6.card = 37 := by decide

/-- Exact characterization of `unstableStateFinset bl2P3Fan`. -/
theorem bl2P3_mem_unstableStateFinset_iff (S : Finset bl2P3Fan.Ray) :
    S ∈ unstableStateFinset bl2P3Fan ↔ S.image bl2P3RayEquiv.symm ∈ bl2P3UnstableList6 := by
  rw [mem_unstableStateFinset_iff, bl2P3UnstableList6, Finset.mem_filter,
    and_iff_right (Finset.mem_univ _)]
  constructor
  · rintro ⟨C, hC, hdisj⟩
    refine ⟨C.image bl2P3RayEquiv.symm, (bl2P3_isPrimitiveCollection_iff C).mp hC, ?_⟩
    rw [Finset.disjoint_left]; intro k hkS hkC
    obtain ⟨ρ₁, hρ₁, h1⟩ := Finset.mem_image.mp hkS
    obtain ⟨ρ₂, hρ₂, h2⟩ := Finset.mem_image.mp hkC
    exact Finset.disjoint_left.mp hdisj hρ₁
      ((bl2P3RayEquiv.symm.injective (h1.trans h2.symm)) ▸ hρ₂)
  · rintro ⟨B, hB, hdisj⟩
    refine ⟨B.image bl2P3Ray, (bl2P3_isPrimitiveCollection_image_iff B).mpr hB, ?_⟩
    rw [Finset.disjoint_left]; intro ρ hρS hρB
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hρB
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_image.mpr
        ⟨bl2P3Ray k, hρS, by rw [bl2P3Ray_def, bl2P3RayEquiv.symm_apply_apply]⟩) hk

theorem bl2P3_mem_unstableStateFinset_image_iff (S : Finset (Fin 6)) :
    S.image bl2P3Ray ∈ unstableStateFinset bl2P3Fan ↔ S ∈ bl2P3UnstableList6 := by
  rw [bl2P3_mem_unstableStateFinset_iff, bl2P3_image_symm_cancel]

end Bl2P3FanSetup

/-! ### 2. Picard Group, Projectivity, and Ample Cone -/

section Bl2P3PicardAndAmpleCone

private lemma bl2P3_ray_intRelation (m : Fin 8) (j : Fin 6) :
    dot3 (bl2P3ConeNormal m 0) (bl2P3Rays j) • bl2P3Rays (bl2P3MaxTuple m 0) +
    dot3 (bl2P3ConeNormal m 1) (bl2P3Rays j) • bl2P3Rays (bl2P3MaxTuple m 1) +
    dot3 (bl2P3ConeNormal m 2) (bl2P3Rays j) • bl2P3Rays (bl2P3MaxTuple m 2) =
      bl2P3Rays j := by
  have hd : ∀ (m : Fin 8) (j : Fin 6) (c : Fin 3),
      dot3 (bl2P3ConeNormal m 0) (bl2P3Rays j) * bl2P3Rays (bl2P3MaxTuple m 0) c +
      dot3 (bl2P3ConeNormal m 1) (bl2P3Rays j) * bl2P3Rays (bl2P3MaxTuple m 1) c +
      dot3 (bl2P3ConeNormal m 2) (bl2P3Rays j) * bl2P3Rays (bl2P3MaxTuple m 2) c =
        bl2P3Rays j c := by decide
  ext c; simpa using hd m j c

private lemma bl2P3_ratRelation (m : Fin 8) (j : Fin 6) :
    ((dot3 (bl2P3ConeNormal m 0) (bl2P3Rays j) : ℤ) : ℚ) •
        ((1 : ℚ) ⊗ₜ[ℤ] bl2P3Fan.rayGenerator (bl2P3Ray (bl2P3MaxTuple m 0))) +
      ((dot3 (bl2P3ConeNormal m 1) (bl2P3Rays j) : ℤ) : ℚ) •
        ((1 : ℚ) ⊗ₜ[ℤ] bl2P3Fan.rayGenerator (bl2P3Ray (bl2P3MaxTuple m 1))) +
      ((dot3 (bl2P3ConeNormal m 2) (bl2P3Rays j) : ℤ) : ℚ) •
        ((1 : ℚ) ⊗ₜ[ℤ] bl2P3Fan.rayGenerator (bl2P3Ray (bl2P3MaxTuple m 2))) =
      (1 : ℚ) ⊗ₜ[ℤ] bl2P3Fan.rayGenerator (bl2P3Ray j) := by
  rw [bl2P3Fan_rayGenerator, bl2P3Fan_rayGenerator, bl2P3Fan_rayGenerator, bl2P3Fan_rayGenerator]
  have hztmul (z : ℤ) (v : Fin 3 → ℤ) :
      ((z : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] v)) = (1 : ℚ) ⊗ₜ[ℤ] (z • v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
      zsmul_eq_mul, mul_one]
  rw [hztmul, hztmul, hztmul, ← TensorProduct.tmul_add, ← TensorProduct.tmul_add,
    bl2P3_ray_intRelation m j]

private noncomputable def bl2P3RatCoeff :
    PointedCone ℝ (Fin 3 → ℝ) → bl2P3Fan.Ray → bl2P3Fan.Ray → ℚ := by
  classical
  exact fun σ ρ' ρ ↦
    if hσ : ∃ m : Fin 8, σ = bl2P3MaxCone m then
      let m := hσ.choose; let j := bl2P3RayEquiv.symm ρ'; let i := bl2P3RayEquiv.symm ρ
      if i = bl2P3MaxTuple m 0 then (dot3 (bl2P3ConeNormal m 0) (bl2P3Rays j) : ℚ)
      else if i = bl2P3MaxTuple m 1 then (dot3 (bl2P3ConeNormal m 1) (bl2P3Rays j) : ℚ)
      else if i = bl2P3MaxTuple m 2 then (dot3 (bl2P3ConeNormal m 2) (bl2P3Rays j) : ℚ)
      else 0
    else 0

private theorem bl2P3RatCoeff_apply (m : Fin 8) (j i : Fin 6) :
    bl2P3RatCoeff (bl2P3MaxCone m) (bl2P3Ray j) (bl2P3Ray i) =
      if i = bl2P3MaxTuple m 0 then (dot3 (bl2P3ConeNormal m 0) (bl2P3Rays j) : ℚ)
      else if i = bl2P3MaxTuple m 1 then (dot3 (bl2P3ConeNormal m 1) (bl2P3Rays j) : ℚ)
      else if i = bl2P3MaxTuple m 2 then (dot3 (bl2P3ConeNormal m 2) (bl2P3Rays j) : ℚ)
      else 0 := by
  classical
  have hex : ∃ m' : Fin 8, bl2P3MaxCone m = bl2P3MaxCone m' := ⟨m, rfl⟩
  simp [bl2P3RatCoeff, hex, bl2P3MaxCone_inj hex.choose_spec.symm.le, bl2P3Ray_def]

private theorem bl2P3RatCoeff_supp :
    ∀ σ, Maximal (· ∈ bl2P3Fan.cones) σ → ∀ ρ', ¬ ρ'.toCone.1 ≤ σ →
      ∀ ρ, ¬ ρ.toCone.1 ≤ σ → bl2P3RatCoeff σ ρ' ρ = 0 := by
  intro σ hσ ρ' _ ρ hρ; obtain ⟨m, rfl⟩ := (bl2P3_maximal_cones_iff σ).mp hσ
  rw [← bl2P3RayEquiv.apply_symm_apply ρ', ← bl2P3RayEquiv.apply_symm_apply ρ]
  change bl2P3RatCoeff (bl2P3MaxCone m) (bl2P3Ray _) (bl2P3Ray _) = 0
  rw [bl2P3RatCoeff_apply]
  have hnot (a : Fin 3) : bl2P3RayEquiv.symm ρ ≠ bl2P3MaxTuple m a := fun he ↦ hρ <| by
    rw [← bl2P3RayEquiv.apply_symm_apply ρ, he]
    exact (bl2P3_ray_le_maxCone_iff (bl2P3MaxTuple m a) m).mpr
      ((mem_bl2P3MaxList_iff m _).mpr ⟨a, rfl⟩)
  simp [hnot 0, hnot 1, hnot 2]

private theorem bl2P3RatCoeff_sum {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (m : Fin 8) (j : Fin 6) (f : bl2P3Fan.Ray → M) :
    ∑ ρ : bl2P3Fan.Ray, bl2P3RatCoeff (bl2P3MaxCone m) (bl2P3Ray j) ρ • f ρ =
      (dot3 (bl2P3ConeNormal m 0) (bl2P3Rays j) : ℚ) • f (bl2P3Ray (bl2P3MaxTuple m 0)) +
      (dot3 (bl2P3ConeNormal m 1) (bl2P3Rays j) : ℚ) • f (bl2P3Ray (bl2P3MaxTuple m 1)) +
      (dot3 (bl2P3ConeNormal m 2) (bl2P3Rays j) : ℚ) • f (bl2P3Ray (bl2P3MaxTuple m 2)) := by
  have h01 : bl2P3MaxTuple m 0 ≠ bl2P3MaxTuple m 1 := fun h ↦ by
    have := bl2P3MaxTuple_inj m h; simp at this
  have h02 : bl2P3MaxTuple m 0 ≠ bl2P3MaxTuple m 2 := fun h ↦ by
    have := bl2P3MaxTuple_inj m h; simp at this
  have h12 : bl2P3MaxTuple m 1 ≠ bl2P3MaxTuple m 2 := fun h ↦ by
    have := bl2P3MaxTuple_inj m h; simp at this
  rw [bl2P3_sum_ray, ← Finset.sum_subset (Finset.subset_univ (bl2P3MaxList m))]
  · rw [bl2P3MaxList, Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp only [bl2P3RatCoeff_apply, ↓reduceIte, h01.symm, h02.symm, h12.symm]
    rw [add_assoc]
  · intro i _ hi
    simp only [mem_bl2P3MaxList_iff, not_exists] at hi
    rw [bl2P3RatCoeff_apply]; simp [Ne.symm (hi 0), Ne.symm (hi 1), Ne.symm (hi 2)]

private theorem bl2P3RatCoeff_rel :
    ∀ σ, Maximal (· ∈ bl2P3Fan.cones) σ → ∀ ρ', ¬ ρ'.toCone.1 ≤ σ →
      ∑ ρ : bl2P3Fan.Ray, bl2P3RatCoeff σ ρ' ρ • ((1 : ℚ) ⊗ₜ[ℤ] bl2P3Fan.rayGenerator ρ) =
        (1 : ℚ) ⊗ₜ[ℤ] bl2P3Fan.rayGenerator ρ' := by
  intro σ hσ ρ' _; obtain ⟨m, rfl⟩ := (bl2P3_maximal_cones_iff σ).mp hσ
  rw [← bl2P3RayEquiv.apply_symm_apply ρ']
  change ∑ ρ : bl2P3Fan.Ray, bl2P3RatCoeff (bl2P3MaxCone m) (bl2P3Ray _) ρ • _ = _
  rw [bl2P3RatCoeff_sum]; exact bl2P3_ratRelation m (bl2P3RayEquiv.symm ρ')

/-- `bl2P3Fan` is a projective toric fan (`3D₁ + 2D₄ + 2D₅` is ample). -/
theorem isProjectiveToricFan_bl2P3Fan : IsProjectiveToricFan bl2P3Fan := by
  let D : bl2P3Fan.Ray →₀ ℤ :=
    3 • bl2P3Fan.primeDivisor (bl2P3Ray 1) +
    2 • bl2P3Fan.primeDivisor (bl2P3Ray 4) +
    2 • bl2P3Fan.primeDivisor (bl2P3Ray 5)
  obtain ⟨ψ, hψ⟩ := bl2P3Fan.divisorOfSupportFunction_surjective isRegular_bl2P3Fan D
  rw [isProjectiveToricFan_iff]
  refine ⟨isComplete_bl2P3Fan, bl2P3Fan.toToricPicardGroup ψ, ?_⟩
  rw [isAmplePicardClass_toToricPicardGroup, ← isAmpleCartierDivisor_divisorOfSupportFunction, hψ,
    isAmpleCartierDivisor_iff_forall_ratRelation isComplete_bl2P3Fan ⟨ψ, hψ⟩
      bl2P3RatCoeff bl2P3RatCoeff_supp bl2P3RatCoeff_rel]
  have hD (i : Fin 6) : (D (bl2P3Ray i) : ℚ) = ((![0, 3, 0, 0, 2, 2] i : ℤ) : ℚ) := by
    have hz : D (bl2P3Ray i) = ![0, 3, 0, 0, 2, 2] i := by
      simp only [D, Finsupp.add_apply, Finsupp.smul_apply, Fan.primeDivisor_def,
        Finsupp.single_apply, bl2P3Ray_injective.eq_iff]
      fin_cases i <;> decide
    exact_mod_cast hz
  have hz : ∀ m : Fin 8, ∀ j : Fin 6, j ∉ bl2P3MaxList m →
      dot3 (bl2P3ConeNormal m 0) (bl2P3Rays j) *
          (![0, 3, 0, 0, 2, 2] (bl2P3MaxTuple m 0) : ℤ) +
        dot3 (bl2P3ConeNormal m 1) (bl2P3Rays j) *
          (![0, 3, 0, 0, 2, 2] (bl2P3MaxTuple m 1) : ℤ) +
        dot3 (bl2P3ConeNormal m 2) (bl2P3Rays j) *
          (![0, 3, 0, 0, 2, 2] (bl2P3MaxTuple m 2) : ℤ) <
        (![0, 3, 0, 0, 2, 2] j : ℤ) := by decide
  intro σ hσ ρ' hρ'; obtain ⟨m, rfl⟩ := (bl2P3_maximal_cones_iff σ).mp hσ
  have hj : bl2P3RayEquiv.symm ρ' ∉ bl2P3MaxList m := by
    rw [← bl2P3_ray_le_maxCone_iff]; simpa [bl2P3Ray_def] using hρ'
  have hsum := bl2P3RatCoeff_sum m (bl2P3RayEquiv.symm ρ') (fun ρ ↦ (D ρ : ℚ))
  simp only [smul_eq_mul] at hsum
  rw [← bl2P3RayEquiv.apply_symm_apply ρ']
  change ∑ ρ : bl2P3Fan.Ray, (bl2P3RatCoeff (bl2P3MaxCone m)
      (bl2P3Ray (bl2P3RayEquiv.symm ρ')) ρ : ℚ) * (D ρ : ℚ) <
    (D (bl2P3Ray (bl2P3RayEquiv.symm ρ')) : ℚ)
  rw [hsum, hD (bl2P3MaxTuple m 0), hD (bl2P3MaxTuple m 1), hD (bl2P3MaxTuple m 2),
    hD (bl2P3RayEquiv.symm ρ')]
  exact_mod_cast hz m (bl2P3RayEquiv.symm ρ') hj

/-- Reference smooth maximal cone `bl2P3MaxCone 6` with rays `{0, 2, 3}` (`(1,0,0), (0,0,1),
(-1,-1,-1)`). -/
@[expose] noncomputable def bl2P3MaxCone0 : PointedCone ℝ (Fin 3 → ℝ) := bl2P3MaxCone 6

theorem bl2P3MaxCone0_mem : bl2P3MaxCone0 ∈ bl2P3Fan.cones := bl2P3MaxCone_mem_cones 6

theorem bl2P3MaxCone0_span : Submodule.span ℝ (bl2P3MaxCone0 : Set (Fin 3 → ℝ)) = ⊤ :=
  isComplete_span_eq_top_of_maximal isComplete_bl2P3Fan
    ((bl2P3_maximal_cones_iff _).mpr ⟨6, rfl⟩)

/-- Real Picard class `a₁ D₁ + a₄ D₄ + a₅ D₅ ∈ Pic(X_Σ)_ℝ` in the basis `{D₁, D₄, D₅}` off
`bl2P3MaxCone0`. -/
noncomputable def bl2P3Divisor (a₁ a₄ a₅ : ℝ) : PicardReal bl2P3Fan :=
  a₁ • picardToReal bl2P3Fan (picardPrimeDivisorOfIsRegular isRegular_bl2P3Fan (bl2P3Ray 1)) +
  a₄ • picardToReal bl2P3Fan (picardPrimeDivisorOfIsRegular isRegular_bl2P3Fan (bl2P3Ray 4)) +
  a₅ • picardToReal bl2P3Fan (picardPrimeDivisorOfIsRegular isRegular_bl2P3Fan (bl2P3Ray 5))

@[simp, grind =] theorem bl2P3Divisor_add (a₁ a₄ a₅ b₁ b₄ b₅ : ℝ) :
    bl2P3Divisor a₁ a₄ a₅ + bl2P3Divisor b₁ b₄ b₅ =
      bl2P3Divisor (a₁ + b₁) (a₄ + b₄) (a₅ + b₅) := by
  simp only [bl2P3Divisor, add_smul]; abel

@[simp, grind =] theorem bl2P3Divisor_smul (c a₁ a₄ a₅ : ℝ) :
    c • bl2P3Divisor a₁ a₄ a₅ = bl2P3Divisor (c * a₁) (c * a₄) (c * a₅) := by
  simp only [bl2P3Divisor, smul_add, smul_smul]

private lemma bl2P3_not_le_maxCone0 {k : Fin 6} (h0 : k ≠ 0) (h2 : k ≠ 2) (h3 : k ≠ 3) :
    ¬ (bl2P3Ray k).toCone.1 ≤ bl2P3MaxCone0 := by
  rw [bl2P3MaxCone0, bl2P3_ray_le_maxCone_iff]
  fin_cases k <;> first
    | exact absurd rfl h0 | exact absurd rfl h2 | exact absurd rfl h3 | decide

private lemma bl2P3_offCone_cases (ρ : {r : bl2P3Fan.Ray // ¬ r.toCone.1 ≤ bl2P3MaxCone0}) :
    ρ.1 = bl2P3Ray 1 ∨ ρ.1 = bl2P3Ray 4 ∨ ρ.1 = bl2P3Ray 5 := by
  obtain ⟨k, hk⟩ := bl2P3RayEquiv.surjective ρ.1
  have hle : ¬ (bl2P3Ray k).toCone.1 ≤ bl2P3MaxCone0 := by
    rw [bl2P3Ray_def, hk]; exact ρ.2
  rw [bl2P3MaxCone0, bl2P3_ray_le_maxCone_iff] at hle
  fin_cases k <;> first
    | exact absurd (by decide) hle | exact Or.inl (hk.symm.trans (bl2P3Ray_def _).symm)
    | exact Or.inr (Or.inl (hk.symm.trans (bl2P3Ray_def _).symm))
    | exact Or.inr (Or.inr (hk.symm.trans (bl2P3Ray_def _).symm))

private lemma bl2P3_picardOffConeMap_primeDivisor (j : Fin 6)
    (hj : ¬ (bl2P3Ray j).toCone.1 ≤ bl2P3MaxCone0) :
    picardOffConeMap bl2P3Fan bl2P3MaxCone0_mem bl2P3MaxCone0_span
      (picardPrimeDivisorOfIsRegular isRegular_bl2P3Fan (bl2P3Ray j)) =
      Pi.single ⟨bl2P3Ray j, hj⟩ (1 : ℤ) := by
  let D : picardConeZeroSubgroup bl2P3Fan bl2P3MaxCone0 :=
    ⟨bl2P3Fan.primeDivisor (bl2P3Ray j), (mem_picardConeZeroSubgroup_iff bl2P3Fan _ _).mpr
      ⟨let ⟨ψ, hψ⟩ := bl2P3Fan.divisorOfSupportFunction_surjective isRegular_bl2P3Fan
          (bl2P3Fan.primeDivisor (bl2P3Ray j)); ⟨ψ, hψ⟩,
       fun ν hν ↦ by simp [Fan.primeDivisor_def, show bl2P3Ray j ≠ ν from fun h ↦ hj (h ▸ hν)]⟩⟩
  have hp_eq : picardPrimeDivisorOfIsRegular isRegular_bl2P3Fan (bl2P3Ray j) =
      picardSublatticeEquiv bl2P3MaxCone0_mem bl2P3MaxCone0_span D := by
    apply bl2P3Fan.picardToClassGroupHom_injective
    rw [picardToClassGroupHom_picardPrimeDivisorOfIsRegular]
    have hval := DFunLike.congr_fun
      (exact_principalCartierRangeHom_cartierRangeToPicardHom bl2P3Fan).2
      ⟨D.1, ((mem_picardConeZeroSubgroup_iff bl2P3Fan bl2P3MaxCone0 D.1).mp D.2).1⟩
    simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype] at hval
    simpa [D] using hval.symm
  rw [hp_eq]; ext ν
  rw [picardOffConeMap_apply,
    (picardSublatticeEquiv bl2P3MaxCone0_mem bl2P3MaxCone0_span).symm_apply_apply]
  by_cases heq : ν = ⟨bl2P3Ray j, hj⟩
  · subst heq; simp [D, Fan.primeDivisor_def]
  · simp [D, Fan.primeDivisor_def, show bl2P3Ray j ≠ ν.1 from fun h ↦ heq (Subtype.ext h.symm), heq]

theorem bl2P3Divisor_offCone (a₁ a₄ a₅ : ℝ) (k : Fin 6)
    (hk : ¬ (bl2P3Ray k).toCone.1 ≤ bl2P3MaxCone0) :
    picardOffConeRealMap bl2P3Fan bl2P3MaxCone0_mem bl2P3MaxCone0_span
      (bl2P3Divisor a₁ a₄ a₅) ⟨bl2P3Ray k, hk⟩ = ![0, a₁, 0, 0, a₄, a₅] k := by
  have h1 := bl2P3_picardOffConeMap_primeDivisor 1
    (bl2P3_not_le_maxCone0 (by decide) (by decide) (by decide))
  have h4 := bl2P3_picardOffConeMap_primeDivisor 4
    (bl2P3_not_le_maxCone0 (by decide) (by decide) (by decide))
  have h5 := bl2P3_picardOffConeMap_primeDivisor 5
    (bl2P3_not_le_maxCone0 (by decide) (by decide) (by decide))
  simp only [bl2P3Divisor, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    picardToReal_apply, picardOffConeRealMap_tmul, one_mul, h1, h4, h5]
  fin_cases k <;> first
    | exact absurd (by rw [bl2P3MaxCone0, bl2P3_ray_le_maxCone_iff]; decide) hk
    | simp [bl2P3Ray_injective.eq_iff]

/-- Every `D : PicardReal bl2P3Fan` is uniquely of the form `bl2P3Divisor a₁ a₄ a₅`. -/
theorem bl2P3Divisor_surjective :
    Function.Surjective fun p : ℝ × ℝ × ℝ ↦ bl2P3Divisor p.1 p.2.1 p.2.2 := by
  intro D
  let φ := picardOffConeRealMap bl2P3Fan bl2P3MaxCone0_mem bl2P3MaxCone0_span D
  refine ⟨⟨φ ⟨bl2P3Ray 1, bl2P3_not_le_maxCone0 (by decide) (by decide) (by decide)⟩,
      φ ⟨bl2P3Ray 4, bl2P3_not_le_maxCone0 (by decide) (by decide) (by decide)⟩,
      φ ⟨bl2P3Ray 5, bl2P3_not_le_maxCone0 (by decide) (by decide) (by decide)⟩⟩, ?_⟩
  apply (picardOffConeRealMap_injective bl2P3Fan bl2P3MaxCone0_mem bl2P3MaxCone0_span)
  ext ν; rcases bl2P3_offCone_cases ν with h | h | h
  · rw [show ν = ⟨bl2P3Ray 1, _⟩ from Subtype.ext h, bl2P3Divisor_offCone]; rfl
  · rw [show ν = ⟨bl2P3Ray 4, _⟩ from Subtype.ext h, bl2P3Divisor_offCone]; rfl
  · rw [show ν = ⟨bl2P3Ray 5, _⟩ from Subtype.ext h, bl2P3Divisor_offCone]; rfl

theorem bl2P3Divisor_injective :
    Function.Injective fun p : ℝ × ℝ × ℝ ↦ bl2P3Divisor p.1 p.2.1 p.2.2 := by
  intro ⟨a₁, a₄, a₅⟩ ⟨b₁, b₄, b₅⟩ hab
  have hc (k : Fin 6) (hk : ¬ (bl2P3Ray k).toCone.1 ≤ bl2P3MaxCone0) :
      ![0, a₁, 0, 0, a₄, a₅] k = ![0, b₁, 0, 0, b₄, b₅] k := by
    have h := congrArg (fun D ↦ picardOffConeRealMap bl2P3Fan bl2P3MaxCone0_mem
      bl2P3MaxCone0_span D ⟨bl2P3Ray k, hk⟩) hab
    simpa [bl2P3Divisor_offCone] using h
  exact Prod.ext
    (by simpa using hc 1 (bl2P3_not_le_maxCone0 (by decide) (by decide) (by decide)))
    (Prod.ext (by simpa using hc 4 (bl2P3_not_le_maxCone0 (by decide) (by decide) (by decide)))
      (by simpa using hc 5 (bl2P3_not_le_maxCone0 (by decide) (by decide) (by decide))))

/-- `Pic(Bl₂(ℙ³))_ℝ` has dimension `3` with basis `{D₁, D₄, D₅}`. -/
theorem bl2P3_finrank_picardReal : Module.finrank ℝ (PicardReal bl2P3Fan) = 3 := by
  let _ := Fintype.ofFinite {r : bl2P3Fan.Ray // ¬ r.toCone.1 ≤ bl2P3MaxCone0}
  let b := (TensorProduct.isBaseChange ℤ bl2P3Fan.ToricPicardGroup ℝ).basis
    (picardBasisOfIsRegular isRegular_bl2P3Fan bl2P3MaxCone0_mem bl2P3MaxCone0_span)
  rw [Module.finrank_eq_card_basis b]
  let f : {r : bl2P3Fan.Ray // ¬ r.toCone.1 ≤ bl2P3MaxCone0} ≃ Fin 3 :=
    { toFun := fun r ↦ if r.1 = bl2P3Ray 1 then 0 else if r.1 = bl2P3Ray 4 then 1 else 2
      invFun := ![⟨bl2P3Ray 1, bl2P3_not_le_maxCone0 (by decide) (by decide) (by decide)⟩,
        ⟨bl2P3Ray 4, bl2P3_not_le_maxCone0 (by decide) (by decide) (by decide)⟩,
        ⟨bl2P3Ray 5, bl2P3_not_le_maxCone0 (by decide) (by decide) (by decide)⟩]
      left_inv := fun r ↦ by
        rcases bl2P3_offCone_cases r with h | h | h <;> ext <;> simp [h, bl2P3Ray_injective.eq_iff]
      right_inv := fun k ↦ by fin_cases k <;> simp [bl2P3Ray_injective.eq_iff] }
  rw [Fintype.card_congr f, Fintype.card_fin]

theorem picardRealFunctional_bl2P3Divisor (a₁ a₄ a₅ : ℝ)
    (w : OneParamEuclidean bl2P3Fan) :
    picardRealFunctional bl2P3Fan (bl2P3Divisor a₁ a₄ a₅) w =
      a₁ * w.1.ofLp (bl2P3Ray 1) + a₄ * w.1.ofLp (bl2P3Ray 4) + a₅ * w.1.ofLp (bl2P3Ray 5) := by
  have hp (k : Fin 6) : picardRealFunctional bl2P3Fan
      (picardToReal bl2P3Fan (picardPrimeDivisorOfIsRegular isRegular_bl2P3Fan (bl2P3Ray k))) w =
      w.1.ofLp (bl2P3Ray k) := by
    rw [picardRealFunctional_apply, picardToReal_apply, picardToClassReal_tmul,
      picardToClassGroupHom_picardPrimeDivisorOfIsRegular, ← Fan.coxRayWeight_apply,
      classRealFunctional_coxRayWeight_apply]
  simp only [bl2P3Divisor, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hp]

/-- Exact ampleness criterion for `Bl₂(ℙ³)`: `a₁ D₁ + a₄ D₄ + a₅ D₅ ∈ ampleCone bl2P3Fan` iff
`0 < a₄ ∧ 0 < a₅ ∧ a₄ < a₁ ∧ a₅ < a₁ ∧ a₁ < a₄ + a₅`. -/
theorem bl2P3_mem_ampleCone_iff (a₁ a₄ a₅ : ℝ) :
    bl2P3Divisor a₁ a₄ a₅ ∈ ampleCone bl2P3Fan ↔
      0 < a₄ ∧ 0 < a₅ ∧ a₄ < a₁ ∧ a₅ < a₁ ∧ a₁ < a₄ + a₅ := by
  let a : bl2P3Fan.Ray → ℝ := fun ρ ↦ ![0, a₁, 0, 0, a₄, a₅] (bl2P3RayEquiv.symm ρ)
  have ha0 : ∀ ρ : bl2P3Fan.Ray, ρ.toCone.1 ≤ bl2P3MaxCone0 → a ρ = 0 := by
    intro ρ hρ; obtain ⟨k, rfl⟩ := bl2P3RayEquiv.surjective ρ
    have hρ' : (bl2P3Ray k).toCone.1 ≤ bl2P3MaxCone0 := hρ
    rw [bl2P3MaxCone0, bl2P3_ray_le_maxCone_iff] at hρ'
    change ![0, a₁, 0, 0, a₄, a₅] (bl2P3RayEquiv.symm (bl2P3RayEquiv k)) = 0
    rw [bl2P3RayEquiv.symm_apply_apply]
    fin_cases k <;> first | rfl | exact absurd hρ' (by decide)
  have harep : ∀ (ρ : bl2P3Fan.Ray) (hρ : ¬ ρ.toCone.1 ≤ bl2P3MaxCone0),
      picardOffConeRealMap bl2P3Fan bl2P3MaxCone0_mem bl2P3MaxCone0_span
        (bl2P3Divisor a₁ a₄ a₅) ⟨ρ, hρ⟩ = a ρ := by
    intro ρ hρ; obtain ⟨k, rfl⟩ := bl2P3RayEquiv.surjective ρ
    change picardOffConeRealMap bl2P3Fan bl2P3MaxCone0_mem bl2P3MaxCone0_span
      (bl2P3Divisor a₁ a₄ a₅) ⟨bl2P3Ray k, hρ⟩ = ![0, a₁, 0, 0, a₄, a₅] _
    rw [bl2P3Divisor_offCone a₁ a₄ a₅ k hρ]; simp [bl2P3RayEquiv.symm_apply_apply]
  rw [mem_ampleCone_iff_forall_ratRelation isProjectiveToricFan_bl2P3Fan bl2P3MaxCone0_mem
    bl2P3MaxCone0_span bl2P3RatCoeff bl2P3RatCoeff_supp bl2P3RatCoeff_rel _ a ha0 harep]
  have ha_ray (k : Fin 6) : a (bl2P3Ray k) = ![0, a₁, 0, 0, a₄, a₅] k := by
    dsimp only [a]; rw [bl2P3Ray_def, bl2P3RayEquiv.symm_apply_apply]
  have hsum (m : Fin 8) (j : Fin 6) :
      ∑ ρ : bl2P3Fan.Ray, (bl2P3RatCoeff (bl2P3MaxCone m) (bl2P3Ray j) ρ : ℝ) * a ρ =
        (dot3 (bl2P3ConeNormal m 0) (bl2P3Rays j) : ℝ) * a (bl2P3Ray (bl2P3MaxTuple m 0)) +
        (dot3 (bl2P3ConeNormal m 1) (bl2P3Rays j) : ℝ) * a (bl2P3Ray (bl2P3MaxTuple m 1)) +
        (dot3 (bl2P3ConeNormal m 2) (bl2P3Rays j) : ℝ) * a (bl2P3Ray (bl2P3MaxTuple m 2)) := by
    simpa [Rat.smul_def] using bl2P3RatCoeff_sum m j a
  have hmax (m : Fin 8) : Maximal (· ∈ bl2P3Fan.cones) (bl2P3MaxCone m) :=
    (bl2P3_maximal_cones_iff _).mpr ⟨m, rfl⟩
  constructor
  · intro H
    have hle (m : Fin 8) (j : Fin 6) (hj : j ∉ bl2P3MaxList m) := H (bl2P3MaxCone m) (hmax m)
      (bl2P3Ray j) (by rw [bl2P3_ray_le_maxCone_iff]; exact hj)
    have h_a4 := hle 0 3 (by decide); have h_a5 := hle 0 5 (by decide)
    have h_14 := hle 0 0 (by decide); have h_15 := hle 3 0 (by decide)
    have h_145 := hle 2 5 (by decide)
    rw [hsum, ha_ray, ha_ray, ha_ray, ha_ray] at h_a4 h_a5 h_14 h_15 h_145
    norm_num [dot3, bl2P3ConeNormal, bl2P3Rays, bl2P3MaxTuple] at h_a4 h_a5 h_14 h_15 h_145
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · intro ⟨h4, h5, h41, h51, h145⟩ σ hσ ρ' hρ'
    obtain ⟨m, rfl⟩ := (bl2P3_maximal_cones_iff σ).mp hσ
    have hj : bl2P3RayEquiv.symm ρ' ∉ bl2P3MaxList m := by
      rw [← bl2P3_ray_le_maxCone_iff]; simpa [bl2P3Ray_def] using hρ'
    rw [← bl2P3RayEquiv.apply_symm_apply ρ']
    change ∑ ρ : bl2P3Fan.Ray, (bl2P3RatCoeff (bl2P3MaxCone m) (bl2P3Ray _) ρ : ℝ) * a ρ <
      a (bl2P3Ray _)
    rw [hsum, ha_ray, ha_ray, ha_ray, ha_ray]
    generalize bl2P3RayEquiv.symm ρ' = j at hj
    fin_cases m <;> fin_cases j <;>
      first
        | exact absurd (by decide) hj
        | (dsimp only [dot3, bl2P3ConeNormal, bl2P3Rays, bl2P3MaxTuple]; norm_num; linarith)

end Bl2P3PicardAndAmpleCone

end Papers.arxiv_2102_02686
