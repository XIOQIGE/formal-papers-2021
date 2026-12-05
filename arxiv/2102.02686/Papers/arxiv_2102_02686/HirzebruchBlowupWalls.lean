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

public import Papers.arxiv_2102_02686.HirzebruchBlowupExamples
public import Papers.arxiv_2102_02686.PrimitiveRelations
public import Papers.arxiv_2102_02686.SemiChambersAndVariations
public import Papers.arxiv_2102_02686.SurfaceVSITExamples

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 7.1 Walls, Stratifications, and Counterexamples: Blow-up of `F₁` at a Point

This module formalizes under standard Lean axioms Sections 7.1.3–7.1.7 (`Bl₁(F₁)`, lines
2294–2469, together with the stratification diagrams `strat_w_0,03_{-,,+}.png` and the 2D wall
slices `redundant_type_II_wall.png` and `parts_type_II_wall_redundant.png`) of Chi-yu Cheng,
*Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`), continuing
`HirzebruchBlowupExamples.lean`.

## Main declarations

- **§7.1.3 Piecewise worst cocharacters (all 21 `S ∈ 𝓛`, 15 cases)**:
  `bl1F1_worstCochar_empty`, `bl1F1_worstCochar_0`, `bl1F1_worstCochar_1`,
  `bl1F1_worstCochar_2_group`, `bl1F1_worstCochar_3`, `bl1F1_worstCochar_4`,
  `bl1F1_worstCochar_34_group`, `bl1F1_worstCochar_23_group`, `bl1F1_worstCochar_02_group`,
  `bl1F1_worstCochar_01_group`, `bl1F1_worstCochar_14`, `bl1F1_worstCochar_03`,
  `bl1F1_worstCochar_04`, `bl1F1_worstCochar_13`.
- **§7.1.4 Complete classification of type-one walls**:
  `bl1F1Wall4_1`, `bl1F1Wall0_34`, `bl1F1WallEmpty_4`, `bl1F1WallEmpty_1`,
  `isTypeOneWall_bl1F1Fan_iff`.
- **§7.1.5 Mixed type-one and type-two wall `W_{0,03} = Z_{01,02}` (`strat_w_0,03_{-,,+}.png`)**:
  `bl1F1W0_03`, `bl1F1Z01_02`, `bl1F1W0_03_pos`, `bl1F1W0_03_neg`, `bl1F1W0_03_eq_Z01_02`,
  `isTypeOneWall_bl1F1W0_03`, `isTypeTwoWall_bl1F1Z01_02`, `bl1F1_W0_03_strata_behavior`,
  `bl1F1DMinus`, `bl1F1DZero`, `bl1F1DPlus`, `bl1F1DMinus_strata`, `bl1F1DZero_strata`,
  `bl1F1DPlus_strata`, `bl1F1_W0_03_variations`.
- **§7.1.6 Redundant type-two walls & Claim 7.1 (`redundant_type_II_wall.png`,
  `parts_type_II_wall_redundant.png`)**:
  `bl1F1_not_on_any_wall`, `bl1F1Z3_24`, `isTypeTwoWall_bl1F1Z3_24`, `bl1F1_Z3_24_redundant`,
  `bl1F1Z1_4`, `isTypeTwoWall_bl1F1Z1_4`, `Bl1F1Region1`, `Bl1F1Region2`,
  `bl1F1_Z1_4_redundant`, `bl1F1_claim_7_1`.
- **§7.1.7 Primitive-relation counterexample**:
  `bl1F1C03`, `primitiveRelation_bl1F1C03`, `rAmplePrimCollectionWorstCochar_bl1F1C03`,
  `closure_rAmpleStratum_bl1F1C03`, `bl1F1C03_not_pos_mul_primitiveRelation`,
  `bl1F1C03_worstCochar_depends_on_divisor`.

## Source correspondence

`main.tex` §7.1.3–§7.1.7 (lines 2294–2469):
`\label{type_one_wall_list_blow-up_Hirz}`, `\label{A wall can be of type one and type two}`,
`\label{Wall and semi-chamber decomposition is finer than SIT-equivalence classes}`,
`\label{claim}`, `\label{Counter example to primitive relations}`.

## Formalization notes

1. **Defining linear form of `Z_{01,02}` (`main.tex` line 2384)**: prints `-a₂ + 2a₃ - a₄ = 0`
   after canceling `a₂/3` from `-1/3*a₂^2 + 2/3*a₂*a₃ - 2/3*a₂*a₄ = 0` (line 2383); the true
   factor is `-a₂ + 2a₃ - 2a₄ = 0` (`bl1F1W0_03_eq_Z01_02`).
2. **Subspace sum for `Z_{1,4}` (`main.tex` line 2407)**: prints `W₁ + W₂ = Γ(G)_ℝ` instead of
   `W₁ + W₄ = Γ(G)_ℝ` (`bl1F1_W1_sup_W4_eq_top`).
-/

public section

open AlgebraicGeometry Set Topology TauCeti TauCeti.Toric
open scoped Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Integer Projection Table, Unstable-State Bridge, and Wall/Equivalence Helpers -/

section Helpers

/-- Three-component integer row vector for `Bl₁(𝔽₁)` projection tables. -/
@[expose] def f1Vec3 (x₀ x₁ x₂ : ℤ) : Fin 3 → ℤ
  | 0 => x₀ | 1 => x₁ | 2 => x₂

/-- Five-row integer matrix for `Bl₁(𝔽₁)` projection tables. -/
@[expose] def f1Mat5 (r₀ r₁ r₂ r₃ r₄ : Fin 3 → ℤ) : Fin 5 → Fin 3 → ℤ
  | 0 => r₀ | 1 => r₁ | 2 => r₂ | 3 => r₃ | 4 => r₄

/-- `60`-scaled integer projection table indexed by membership booleans on `Fin 5`. -/
@[expose] def f1C60 : Bool → Bool → Bool → Bool → Bool → Fin 5 → Fin 3 → ℤ
  | false, false, false, false, false => f1Mat5 (f1Vec3 (-15) (-20) (-5)) (f1Vec3 (-15) 0 15)
      (f1Vec3 (-45) 0 (-15)) (f1Vec3 0 (-40) 20) (f1Vec3 (-15) 20 (-25))
  | true, false, false, false, false => f1Mat5 (f1Vec3 0 0 0) (f1Vec3 (-24) (-12) 12)
      (f1Vec3 (-36) 12 (-12)) (f1Vec3 12 (-24) 24) (f1Vec3 (-12) 24 (-24))
  | false, true, false, false, false => f1Mat5 (f1Vec3 (-20) (-20) 0) (f1Vec3 0 0 0)
      (f1Vec3 (-40) 0 (-20)) (f1Vec3 0 (-40) 20) (f1Vec3 (-20) 20 (-20))
  | false, false, true, false, false => f1Mat5 (f1Vec3 0 (-20) 0) (f1Vec3 0 0 20)
      (f1Vec3 0 0 0) (f1Vec3 0 (-40) 20) (f1Vec3 0 20 (-20))
  | false, false, false, true, false => f1Mat5 (f1Vec3 (-15) 0 (-15)) (f1Vec3 (-15) 0 15)
      (f1Vec3 (-45) 0 (-15)) (f1Vec3 0 0 0) (f1Vec3 (-15) 0 (-15))
  | false, false, false, false, true => f1Mat5 (f1Vec3 (-12) (-24) 0) (f1Vec3 (-24) 12 0)
      (f1Vec3 (-36) (-12) 0) (f1Vec3 (-12) (-24) 0) (f1Vec3 0 0 0)
  | false, true, false, false, true => f1Mat5 (f1Vec3 (-20) (-20) 0) (f1Vec3 0 0 0)
      (f1Vec3 (-20) (-20) 0) (f1Vec3 (-20) (-20) 0) (f1Vec3 0 0 0)
  | true, true, false, false, false => f1Mat5 (f1Vec3 0 0 0) (f1Vec3 0 0 0)
      (f1Vec3 (-20) 20 (-20)) (f1Vec3 20 (-20) 20) (f1Vec3 (-20) 20 (-20))
  | false, true, true, false, false => f1Mat5 (f1Vec3 0 (-20) 10) (f1Vec3 0 0 0)
      (f1Vec3 0 0 0) (f1Vec3 0 (-40) 20) (f1Vec3 0 20 (-10))
  | false, true, false, true, false => f1Mat5 (f1Vec3 (-20) 0 (-10)) (f1Vec3 0 0 0)
      (f1Vec3 (-40) 0 (-20)) (f1Vec3 0 0 0) (f1Vec3 (-20) 0 (-10))
  | false, false, true, true, false => f1Mat5 (f1Vec3 0 0 (-10)) (f1Vec3 0 0 20)
      (f1Vec3 0 0 0) (f1Vec3 0 0 0) (f1Vec3 0 0 (-10))
  | true, false, false, true, false => f1Mat5 (f1Vec3 0 0 0) (f1Vec3 (-30) 0 0)
      (f1Vec3 (-30) 0 0) (f1Vec3 0 0 0) (f1Vec3 0 0 0)
  | true, false, false, false, true => f1Mat5 (f1Vec3 0 0 0) (f1Vec3 (-30) 0 0)
      (f1Vec3 (-30) 0 0) (f1Vec3 0 0 0) (f1Vec3 0 0 0)
  | false, false, false, true, true => f1Mat5 (f1Vec3 0 0 0) (f1Vec3 (-30) 0 0)
      (f1Vec3 (-30) 0 0) (f1Vec3 0 0 0) (f1Vec3 0 0 0)
  | true, false, false, true, true => f1Mat5 (f1Vec3 0 0 0) (f1Vec3 (-30) 0 0)
      (f1Vec3 (-30) 0 0) (f1Vec3 0 0 0) (f1Vec3 0 0 0)
  | false, false, true, false, true => f1Mat5 (f1Vec3 0 (-20) 0) (f1Vec3 0 20 0)
      (f1Vec3 0 0 0) (f1Vec3 0 (-20) 0) (f1Vec3 0 0 0)
  | true, false, true, false, false => f1Mat5 (f1Vec3 0 0 0) (f1Vec3 0 (-20) 20)
      (f1Vec3 0 0 0) (f1Vec3 0 (-20) 20) (f1Vec3 0 20 (-20))
  | _, _, _, _, _ => fun _ _ ↦ 0

/-- `60`-scaled integer projection entry for `Z ⊆ Fin 5`, ray `k`, and divisor coordinate `j`. -/
@[expose] def f1C60Z (Z : Finset (Fin 5)) (k : Fin 5) (j : Fin 3) : ℤ :=
  f1C60 (0 ∈ Z) (1 ∈ Z) (2 ∈ Z) (3 ∈ Z) (4 ∈ Z) k j

/-- `60`-scaled integer evaluation of `-Proj_{W_Z} χ_D^*` at integer divisor `(a₂, a₃, a₄)`. -/
@[expose] def f1Eval60 (Z : Finset (Fin 5)) (a₂ a₃ a₄ : ℤ) (k : Fin 5) : ℤ :=
  f1C60Z Z k 0 * a₂ + f1C60Z Z k 1 * a₃ + f1C60Z Z k 2 * a₄

/-- `3600`-scaled integer squared norm of `-Proj_{W_Z} χ_D^*` at integer divisor `(a₂, a₃, a₄)`. -/
@[expose] def f1EvalQ (Z : Finset (Fin 5)) (a₂ a₃ a₄ : ℤ) : ℤ :=
  ∑ k : Fin 5, (f1Eval60 Z a₂ a₃ a₄ k) ^ 2

/-- Canonical maximal ray-vanishing representative of the state subspace `W_Z` in `Fin 5`. -/
@[expose] def f1Norm (Z : Finset (Fin 5)) : Finset (Fin 5) :=
  if Z ∈ ({ {0, 3}, {0, 4}, {3, 4}, {0, 3, 4} } : Finset (Finset (Fin 5))) then {0, 3, 4}
  else if Z ∈ ({ {1, 2, 4}, {1, 2, 3}, {0, 2, 4}, {0, 1, 3} } : Finset (Finset (Fin 5))) then
    {0, 1, 2, 3, 4}
  else Z

private def f1PrimList5 : Finset (Finset (Fin 5)) :=
  {{0, 3}, {0, 4}, {1, 2}, {1, 3}, {2, 4}}

/-- Explicit finite list of all `21` unstable ray-index subsets of `Fin 5` for `Bl₁(𝔽₁)`. -/
@[expose] def f1UnstableList5 : Finset (Finset (Fin 5)) :=
  {∅, {1}, {2}, {1, 2}, {4}, {1, 4}, {2, 4}, {1, 2, 4}, {3}, {1, 3}, {2, 3}, {1, 2, 3},
    {0}, {0, 3}, {0, 4}, {3, 4}, {0, 3, 4}, {0, 2}, {0, 2, 4}, {0, 1}, {0, 1, 3}}

private def f1Edge (m : Fin 5) : Finset (Fin 5) :=
  match m with | 0 => {0, 1} | 1 => {1, 4} | 2 => {3, 4} | 3 => {2, 3} | 4 => {0, 2}

private lemma bl1F1Ray_apply (k : Fin 5) : bl1F1Ray k = bl1F1RayEquiv k := rfl

private lemma bl1F1MaxCone_apply (k : Fin 5) :
    bl1F1MaxCone k = planarCyclicMaxCone bl1F1CyclicRays k := rfl

/-- Image-inverse cancellation for `bl1F1Ray` and `bl1F1RayEquiv.symm`. -/
theorem image_ray_symm (S' : Finset bl1F1Fan.Ray) :
    (S'.image bl1F1RayEquiv.symm).image bl1F1Ray = S' := by
  ext ν; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ h ▸ by rwa [bl1F1Ray_apply, Equiv.apply_symm_apply],
    fun h ↦ ⟨bl1F1RayEquiv.symm ν, ⟨ν, h, rfl⟩, bl1F1RayEquiv.apply_symm_apply ν⟩⟩

private lemma bl1F1_ray_le_maxCone_imp (k m : Fin 5)
    (hle : (bl1F1Ray k).toCone.1 ≤ bl1F1MaxCone m) : k ∈ f1Edge m := by
  have hmem : intCastVec (bl1F1CyclicRays (Equiv.swap (2 : Fin 5) 4 k)) ∈
      planarCyclicMaxCone bl1F1CyclicRays m := hle <| by
    rw [show bl1F1Ray k = planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1F1
        (Equiv.swap (2 : Fin 5) 4 k) from rfl, toCone_planarCyclicFanRayEquiv]
    exact PointedCone.subset_hull (Set.mem_singleton _)
  have hdisj : Equiv.swap (2 : Fin 5) 4 k = m ∨
      Equiv.swap (2 : Fin 5) 4 k = cyclicNext m := by
    by_contra h; push Not at h
    exact isCyclicPlanarFanRays_bl1F1.notMem_cone_of_ne h.1 h.2 hmem
  fin_cases k <;> fin_cases m <;>
    simp_all [f1Edge, Equiv.swap_apply_def, cyclicNext_val, Fin.ext_iff]

private lemma isPrim_pair_bl1F1 {a b : Fin 5} (hab : a ≠ b)
    (hnot : ∀ m : Fin 5, ¬ ({a, b} ⊆ f1Edge m)) :
    bl1F1Fan.IsPrimitiveCollection ({bl1F1Ray a, bl1F1Ray b} : Finset bl1F1Fan.Ray) := by
  rw [bl1F1Fan.isPrimitiveCollection_def]
  refine ⟨?_, fun Q hQ ↦ ?_⟩
  · rintro ⟨τ, hτ, hall⟩
    obtain ⟨m, hm⟩ := (mem_planarCyclicFan_cones isCyclicPlanarFanRays_bl1F1).mp hτ
    have ha := bl1F1_ray_le_maxCone_imp a m
      ((hall _ (Finset.mem_insert_self _ _)).trans hm.le)
    have hb := bl1F1_ray_le_maxCone_imp b m
      ((hall _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).trans hm.le)
    exact hnot m (Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩)
  · have _ : Nonempty bl1F1Fan.Ray := ⟨bl1F1Ray 0⟩
    have hcard : Q.card ≤ 1 := by
      have := Finset.card_lt_card hQ
      rw [Finset.card_pair (bl1F1Ray_injective.ne hab)] at this; omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨ρ, hQρ⟩
    rcases Finset.subset_singleton_iff.mp hQρ with rfl | rfl
    · exact ⟨⊥, bl1F1Fan.bot_mem bl1F1MaxCone0_mem, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    · exact ⟨ρ.toCone.1, ρ.toCone.2, fun ω hω ↦ (Finset.mem_singleton.mp hω ▸ le_rfl)⟩

private lemma isPrimitiveCollection_bl1F1_of_mem {P : Finset (Fin 5)} (hP : P ∈ f1PrimList5) :
    bl1F1Fan.IsPrimitiveCollection (P.image bl1F1Ray) := by
  simp only [f1PrimList5, Finset.mem_insert, Finset.mem_singleton] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.image_insert,
    Finset.image_singleton] <;> exact isPrim_pair_bl1F1 (by decide) (by decide)

/-- Equivalence between `bl1F1UnstableList5` and `f1UnstableList5`. -/
theorem mem_bl1F1UnstableList5_iff {Z : Finset (Fin 5)} :
    Z ∈ bl1F1UnstableList5 ↔ Z ∈ f1UnstableList5 := by
  rw [← bl1F1_mem_unstableStateFinset_image_iff, mem_unstableStateFinset_iff]
  constructor
  · rintro ⟨C, hC, hdisj⟩
    let C₅ := C.image bl1F1RayEquiv.symm
    have hdisj₅ : Disjoint Z C₅ := by
      rw [Finset.disjoint_left] at hdisj ⊢
      intro k hkZ hkC
      have hk_img : bl1F1Ray k ∈ C := by
        obtain ⟨ρ, hρ, hρk⟩ := Finset.mem_image.mp hkC
        rwa [← hρk, show bl1F1Ray (bl1F1RayEquiv.symm ρ) = bl1F1RayEquiv (bl1F1RayEquiv.symm ρ)
          from rfl, Equiv.apply_symm_apply]
      exact hdisj (Finset.mem_image_of_mem _ hkZ) hk_img
    have hnot : ∀ m : Fin 5, ¬ C₅ ⊆ f1Edge m := fun m hm ↦
      ((bl1F1Fan.isPrimitiveCollection_def C).mp hC).1
        ⟨bl1F1MaxCone m, planarCyclicMaxCone_mem_planarCyclicFan isCyclicPlanarFanRays_bl1F1 m,
          fun ρ hρ ↦ by
            have hk := hm (Finset.mem_image_of_mem _ hρ)
            have hmem : Equiv.swap (2 : Fin 5) 4 (bl1F1RayEquiv.symm ρ) = m ∨
                Equiv.swap (2 : Fin 5) 4 (bl1F1RayEquiv.symm ρ) = cyclicNext m := by
              generalize bl1F1RayEquiv.symm ρ = k at hk
              fin_cases k <;> fin_cases m <;>
                simp_all [f1Edge, Equiv.swap_apply_def, cyclicNext_val, Fin.ext_iff]
            have hle : (bl1F1Ray (bl1F1RayEquiv.symm ρ)).toCone.1 ≤ bl1F1MaxCone m := by
              rw [show bl1F1Ray (bl1F1RayEquiv.symm ρ) =
                planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1F1
                  (Equiv.swap 2 4 (bl1F1RayEquiv.symm ρ)) from rfl,
                toCone_planarCyclicFanRayEquiv, bl1F1MaxCone_apply, planarCyclicMaxCone_def]
              rcases hmem with h | h <;> rw [h] <;> exact Submodule.span_mono (by simp)
            rwa [bl1F1Ray_apply, Equiv.apply_symm_apply] at hle⟩
    exact (by decide : ∀ A B : Finset (Fin 5), (∀ m : Fin 5, ¬ B ⊆ f1Edge m) →
      Disjoint A B → A ∈ f1UnstableList5) Z C₅ hnot hdisj₅
  · intro hZ
    obtain ⟨P, hP, hdisj⟩ := (by decide : ∀ A ∈ f1UnstableList5, ∃ P ∈ f1PrimList5, Disjoint A P)
      Z hZ
    exact ⟨P.image bl1F1Ray, isPrimitiveCollection_bl1F1_of_mem hP,
      (Finset.disjoint_image bl1F1Ray_injective).mpr hdisj⟩

private lemma f1UnstableList5_cases {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5) :
    Z = ∅ ∨ Z = {0} ∨ Z = {1} ∨ Z = {2} ∨ Z = {3} ∨ Z = {4} ∨
    Z = {1, 4} ∨ Z = {0, 1} ∨ Z = {1, 2} ∨ Z = {1, 3} ∨ Z = {2, 3} ∨
    Z = {2, 4} ∨ Z = {0, 2} ∨
    Z ∈ ({ {0, 3}, {0, 4}, {3, 4}, {0, 3, 4} } : Finset (Finset (Fin 5))) ∨
    Z ∈ ({ {1, 2, 4}, {1, 2, 3}, {0, 2, 4}, {0, 1, 3} } : Finset (Finset (Fin 5))) := by
  simp only [f1UnstableList5, Finset.mem_insert, Finset.mem_singleton] at hZ ⊢
  rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Coordinate formula for `bl1F1ProjVec Z a₂ a₃ a₄` in terms of `f1C60Z`. -/
theorem bl1F1ProjVec_coord {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5)
    (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray k) =
      (f1C60Z Z k 0 : ℝ) / 60 * a₂ + (f1C60Z Z k 1 : ℝ) / 60 * a₃ +
        (f1C60Z Z k 2 : ℝ) / 60 * a₄ := by
  rw [← bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ) a₂ a₃ a₄]
  rcases f1UnstableList5_cases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | h034 | hbot
  · rw [Finset.image_empty, bl1F1_neg_orthProj_empty]
    fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3] <;> ring
  · rw [bl1F1_neg_orthProj_0]; fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3] <;> ring
  · rw [bl1F1_neg_orthProj_1]; fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3] <;> ring
  · rw [bl1F1_neg_orthProj_2]; fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; ring
  · rw [bl1F1_neg_orthProj_3]; fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3] <;> ring
  · rw [bl1F1_neg_orthProj_4]; fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3] <;> ring
  · rw [bl1F1_neg_orthProj_14]; fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3] <;> ring
  · rw [bl1F1_neg_orthProj_01]; fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3] <;> ring
  · rw [bl1F1_neg_orthProj_12]; fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; ring
  · rw [bl1F1_neg_orthProj_13]; fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3] <;> ring
  · rw [bl1F1_neg_orthProj_23]; fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]
  · rw [bl1F1_neg_orthProj_24]; fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]
  · rw [bl1F1_neg_orthProj_02]; fin_cases k <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; ring
  · rw [bl1F1_neg_orthProj_034 _ h034]
    have h0 : f1C60Z Z k 0 = (if k = 1 ∨ k = 2 then -30 else 0) ∧
        f1C60Z Z k 1 = 0 ∧ f1C60Z Z k 2 = 0 :=
      (by decide : ∀ T ∈ ({ {0, 3}, {0, 4}, {3, 4}, {0, 3, 4} } : Finset (Finset (Fin 5))),
        ∀ j : Fin 5, f1C60Z T j 0 = (if j = 1 ∨ j = 2 then -30 else 0) ∧
          f1C60Z T j 1 = 0 ∧ f1C60Z T j 2 = 0) Z h034 k
    rw [h0.1, h0.2.1, h0.2.2]; fin_cases k <;> norm_num
  · rw [bl1F1_toricStateSubspace_eq_bot _ hbot, orthProj_bot, neg_zero]
    have h0 : f1C60Z Z k 0 = 0 ∧ f1C60Z Z k 1 = 0 ∧ f1C60Z Z k 2 = 0 :=
      (by decide : ∀ T ∈ ({ {1, 2, 4}, {1, 2, 3}, {0, 2, 4}, {0, 1, 3} } : Finset (Finset (Fin 5))),
        ∀ j : Fin 5, f1C60Z T j 0 = 0 ∧ f1C60Z T j 1 = 0 ∧ f1C60Z T j 2 = 0) Z hbot k
    rw [h0.1, h0.2.1, h0.2.2]; simp

/-- Integer-divisor coordinate formula for `bl1F1ProjVec Z a₂ a₃ a₄`. -/
theorem bl1F1ProjVec_coord_int {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5)
    (a₂ a₃ a₄ : ℤ) (k : Fin 5) :
    (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray k) = (f1Eval60 Z a₂ a₃ a₄ k : ℝ) / 60 := by
  rw [bl1F1ProjVec_coord hZ]
  simp only [f1Eval60, Int.cast_add, Int.cast_mul]; ring

/-- `3600`-scaled squared norm identity for `bl1F1ProjVec` at integer divisors. -/
theorem norm_sq_bl1F1ProjVec_int {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5)
    (a₂ a₃ a₄ : ℤ) :
    3600 * ‖bl1F1ProjVec Z a₂ a₃ a₄‖ ^ 2 = (f1EvalQ Z a₂ a₃ a₄ : ℝ) := by
  rw [oneParamEuclidean_norm_sq_eq_sum, bl1F1_sum_ray]
  simp_rw [bl1F1ProjVec_coord_int hZ, div_pow, ← Finset.sum_div, f1EvalQ, Int.cast_sum,
    Int.cast_pow]
  norm_num; ring

/-- Strict norm comparison of `bl1F1ProjVec` reduced to integer inequality on `f1EvalQ`. -/
theorem norm_bl1F1ProjVec_lt_iff_int {Z₁ Z₂ : Finset (Fin 5)}
    (hZ₁ : Z₁ ∈ f1UnstableList5) (hZ₂ : Z₂ ∈ f1UnstableList5) (a₂ a₃ a₄ : ℤ) :
    ‖bl1F1ProjVec Z₁ a₂ a₃ a₄‖ < ‖bl1F1ProjVec Z₂ a₂ a₃ a₄‖ ↔
      f1EvalQ Z₁ a₂ a₃ a₄ < f1EvalQ Z₂ a₂ a₃ a₄ := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 3600), norm_sq_bl1F1ProjVec_int hZ₁,
    norm_sq_bl1F1ProjVec_int hZ₂, Int.cast_lt]

/-- Norm equality of `bl1F1ProjVec` reduced to integer equality on `f1EvalQ`. -/
theorem norm_bl1F1ProjVec_eq_iff_int {Z₁ Z₂ : Finset (Fin 5)}
    (hZ₁ : Z₁ ∈ f1UnstableList5) (hZ₂ : Z₂ ∈ f1UnstableList5) (a₂ a₃ a₄ : ℤ) :
    ‖bl1F1ProjVec Z₁ a₂ a₃ a₄‖ = ‖bl1F1ProjVec Z₂ a₂ a₃ a₄‖ ↔
      f1EvalQ Z₁ a₂ a₃ a₄ = f1EvalQ Z₂ a₂ a₃ a₄ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← mul_right_inj' (by norm_num : (3600 : ℝ) ≠ 0), norm_sq_bl1F1ProjVec_int hZ₁,
    norm_sq_bl1F1ProjVec_int hZ₂, Int.cast_inj]

private lemma norm_neg_orthProj_le_of_le {W₁ W₂ : Submodule ℝ (OneParamEuclidean bl1F1Fan)}
    (hle : W₂ ≤ W₁) (x : OneParamEuclidean bl1F1Fan) : ‖-orthProj W₂ x‖ ≤ ‖-orthProj W₁ x‖ := by
  rw [norm_neg, norm_neg, ← orthProj_of_le hle x]
  exact norm_orthProj_le W₂ (orthProj W₁ x)

private lemma f1Subspace_eq_norm {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5) :
    toricStateSubspace bl1F1Fan (Z.image bl1F1Ray) =
      toricStateSubspace bl1F1Fan ((f1Norm Z).image bl1F1Ray) := by
  have hbot : toricStateSubspace bl1F1Fan
      (({0, 1, 2, 3, 4} : Finset (Fin 5)).image bl1F1Ray) = ⊥ := by
    rw [eq_bot_iff]; intro w hw
    rw [← bl1F1_toricStateSubspace_eq_bot {1, 2, 4} (by decide)]
    exact toricStateSubspace_antitone (Finset.image_subset_image (by decide)) hw
  by_cases h1 : Z ∈ ({ {0, 3}, {0, 4}, {3, 4}, {0, 3, 4} } : Finset (Finset (Fin 5)))
  · have hn : f1Norm Z = {0, 3, 4} := by simp [f1Norm, h1]
    rw [hn]
    rcases (by decide : ∀ T ∈ ({ {0, 3}, {0, 4}, {3, 4}, {0, 3, 4} } : Finset (Finset (Fin 5))),
        T = {0, 3} ∨ T = {0, 4} ∨ T = {3, 4} ∨ T = {0, 3, 4}) Z h1 with
      rfl | rfl | rfl | rfl
    · exact bl1F1_toricStateSubspace_034_eq.1
    · exact bl1F1_toricStateSubspace_034_eq.2.1
    · exact bl1F1_toricStateSubspace_034_eq.2.2
    · rfl
  · by_cases h2 : Z ∈ ({ {1, 2, 4}, {1, 2, 3}, {0, 2, 4}, {0, 1, 3} } : Finset (Finset (Fin 5)))
    · have hn : f1Norm Z = {0, 1, 2, 3, 4} := by simp [f1Norm, h1, h2]
      rw [hn, bl1F1_toricStateSubspace_eq_bot Z h2, hbot]
    · have hn : f1Norm Z = Z := by simp [f1Norm, h1, h2]
      rw [hn]

private lemma bl1F1_subspace_le_of_f1Norm {Z₁ Z₂ : Finset (Fin 5)}
    (hZ₁ : Z₁ ∈ f1UnstableList5) (hZ₂ : Z₂ ∈ f1UnstableList5) (hsub : f1Norm Z₂ ⊆ f1Norm Z₁) :
    toricStateSubspace bl1F1Fan (Z₁.image bl1F1Ray) ≤
      toricStateSubspace bl1F1Fan (Z₂.image bl1F1Ray) := by
  rw [f1Subspace_eq_norm hZ₁, f1Subspace_eq_norm hZ₂]
  exact toricStateSubspace_antitone (Finset.image_subset_image hsub)

private lemma bl1F1_proj_norm_le_of_subset {Z₁ Z₂ : Finset (Fin 5)}
    (hZ₁ : Z₁ ∈ f1UnstableList5) (hZ₂ : Z₂ ∈ f1UnstableList5) (hsub : Z₁ ⊆ Z₂) (a₂ a₃ a₄ : ℝ) :
    ‖bl1F1ProjVec Z₂ a₂ a₃ a₄‖ ≤ ‖bl1F1ProjVec Z₁ a₂ a₃ a₄‖ := by
  rw [← bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ₂),
    ← bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ₁)]
  exact norm_neg_orthProj_le_of_le (toricStateSubspace_antitone (Finset.image_subset_image hsub)) _

private lemma bl1F1_proj_norm_le_of_f1Norm {Z₁ Z₂ : Finset (Fin 5)}
    (hZ₁ : Z₁ ∈ f1UnstableList5) (hZ₂ : Z₂ ∈ f1UnstableList5) (hsub : f1Norm Z₁ ⊆ f1Norm Z₂)
    (a₂ a₃ a₄ : ℝ) :
    ‖bl1F1ProjVec Z₂ a₂ a₃ a₄‖ ≤ ‖bl1F1ProjVec Z₁ a₂ a₃ a₄‖ := by
  rw [← bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ₂),
    ← bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ₁)]
  exact norm_neg_orthProj_le_of_le (bl1F1_subspace_le_of_f1Norm hZ₂ hZ₁ hsub) _

private lemma bl1F1_finrank_insert_add_one {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5)
    (k : Fin 5) (a₂ a₃ a₄ : ℝ)
    (hne : (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray k) ≠ 0) :
    Module.finrank ℝ (toricStateSubspace bl1F1Fan (insert (bl1F1Ray k) (Z.image bl1F1Ray))) + 1 =
      Module.finrank ℝ (toricStateSubspace bl1F1Fan (Z.image bl1F1Ray)) := by
  rw [finrank_toricStateSubspace_insert_add_one_iff]
  refine lt_of_le_of_ne (toricStateSubspace_antitone (Finset.subset_insert _ _)) fun heq ↦ hne ?_
  have hv : bl1F1ProjVec Z a₂ a₃ a₄ ∈
      toricStateSubspace bl1F1Fan (insert (bl1F1Ray k) (Z.image bl1F1Ray)) := by
    rw [heq, ← bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ)]
    exact Submodule.neg_mem _ (orthProj_mem _ _)
  exact mem_toricStateSubspace_iff.mp hv (bl1F1Ray k) (Finset.mem_insert_self _ _)

/-- General sufficiency criterion showing that an integer divisor `bl1F1Divisor a₂ a₃ a₄` lies
in a semi-chamber when all nonzero type-one functionals and incomparable type-two quadratic
forms evaluate nonzero at `(a₂, a₃, a₄)`. -/
theorem bl1F1_not_on_any_wall (a₂ a₃ a₄ : ℤ)
    (hamp : (a₃ : ℝ) < a₂ + a₄ ∧ (a₄ : ℝ) < a₃ ∧ (0 : ℝ) < a₄)
    (ht1 : ∀ Z ∈ bl1F1UnstableList5, ∀ k : Fin 5,
      (∃ b₂ b₃ b₄ : ℝ, (bl1F1ProjVec Z b₂ b₃ b₄).1.ofLp (bl1F1Ray k) ≠ 0) →
      (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray k) ≠ 0)
    (ht2 : ∀ Z₁ ∈ bl1F1UnstableList5, ∀ Z₂ ∈ bl1F1UnstableList5,
      ¬ toricStateSubspace bl1F1Fan (Z₁.image bl1F1Ray) ≤
          toricStateSubspace bl1F1Fan (Z₂.image bl1F1Ray) →
      ¬ toricStateSubspace bl1F1Fan (Z₂.image bl1F1Ray) ≤
          toricStateSubspace bl1F1Fan (Z₁.image bl1F1Ray) →
      ‖bl1F1ProjVec Z₁ a₂ a₃ a₄‖ ≠ ‖bl1F1ProjVec Z₂ a₂ a₃ a₄‖) :
    ∃ S, IsSemiChamber bl1F1Fan S ∧ bl1F1Divisor (a₂ : ℝ) (a₃ : ℝ) (a₄ : ℝ) ∈ S := by
  let D := bl1F1Divisor (a₂ : ℝ) (a₃ : ℝ) (a₄ : ℝ)
  have hDamp : D ∈ ampleCone bl1F1Fan := (bl1F1_mem_ampleCone_iff _ _ _).mpr hamp
  have hnot : ¬ ∃ H : Set (PicardReal bl1F1Fan), IsWall bl1F1Fan H ∧ D ∈ H := by
    rintro ⟨H, hH, hDH⟩
    rw [isWall_def, isTypeOneWall_def, isTypeTwoWall_def] at hH
    rcases hH with ⟨_, hss, Z', ρ, hZ', _, _, rfl⟩ | ⟨_, _, Z₁', Z₂', hZ₁', hZ₂', h12, h21, rfl⟩
    · obtain ⟨Z, hZ, rfl⟩ : ∃ Z ∈ bl1F1UnstableList5, Z.image bl1F1Ray = Z' :=
        ⟨Z'.image bl1F1RayEquiv.symm, (bl1F1_mem_unstableStateFinset_iff Z').mp hZ',
          image_ray_symm Z'⟩
      obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ
      by_cases hzero : ∀ b₂ b₃ b₄ : ℝ, (bl1F1ProjVec Z b₂ b₃ b₄).1.ofLp (bl1F1Ray k) = 0
      · apply hss.ne
        rw [toricProjEqualLocus_insert_eq_ker_inter_ampleCone]
        have hker : LinearMap.ker (wallTypeOneFunctional bl1F1Fan (Z.image bl1F1Ray)
            (bl1F1Ray k)) = ⊤ := by
          rw [eq_top_iff]; intro D' _; rw [LinearMap.mem_ker, wallTypeOneFunctional_apply]
          obtain ⟨⟨b₂, b₃, b₄⟩, rfl⟩ := bl1F1Divisor_surjective D'
          have hcoord := hzero b₂ b₃ b₄
          rw [← bl1F1_neg_orthProj_eq_projVec hZ] at hcoord
          have hneg : (-orthProj (toricStateSubspace bl1F1Fan (Z.image bl1F1Ray))
              (picardRieszDual bl1F1Fan (bl1F1Divisor b₂ b₃ b₄))).1.ofLp (bl1F1Ray k) =
              -(orthProj (toricStateSubspace bl1F1Fan (Z.image bl1F1Ray))
                (picardRieszDual bl1F1Fan (bl1F1Divisor b₂ b₃ b₄))).1.ofLp (bl1F1Ray k) := rfl
          linarith
        change ↑(LinearMap.ker (wallTypeOneFunctional bl1F1Fan (Z.image bl1F1Ray)
          (bl1F1Ray k))) ∩ ampleCone bl1F1Fan = ampleCone bl1F1Fan
        rw [hker, Submodule.top_coe, Set.univ_inter]
      · push Not at hzero
        have hval := ht1 Z hZ k hzero
        rw [toricProjEqualLocus_insert_eq_ker_inter_ampleCone, Set.mem_inter_iff, SetLike.mem_coe,
          LinearMap.mem_ker, wallTypeOneFunctional_apply] at hDH
        rw [← bl1F1_neg_orthProj_eq_projVec hZ] at hval
        have hneg : (-orthProj (toricStateSubspace bl1F1Fan (Z.image bl1F1Ray))
            (picardRieszDual bl1F1Fan D)).1.ofLp (bl1F1Ray k) =
            -(orthProj (toricStateSubspace bl1F1Fan (Z.image bl1F1Ray))
              (picardRieszDual bl1F1Fan D)).1.ofLp (bl1F1Ray k) := rfl
        have h0 : (orthProj (toricStateSubspace bl1F1Fan (Z.image bl1F1Ray))
            (picardRieszDual bl1F1Fan D)).1.ofLp (bl1F1Ray k) = 0 := hDH.1
        exact hval (by rw [hneg, h0, neg_zero])
    · obtain ⟨Z₁, hZ₁, rfl⟩ : ∃ Z₁ ∈ bl1F1UnstableList5, Z₁.image bl1F1Ray = Z₁' :=
        ⟨Z₁'.image bl1F1RayEquiv.symm, (bl1F1_mem_unstableStateFinset_iff Z₁').mp hZ₁',
          image_ray_symm Z₁'⟩
      obtain ⟨Z₂, hZ₂, rfl⟩ : ∃ Z₂ ∈ bl1F1UnstableList5, Z₂.image bl1F1Ray = Z₂' :=
        ⟨Z₂'.image bl1F1RayEquiv.symm, (bl1F1_mem_unstableStateFinset_iff Z₂').mp hZ₂',
          image_ray_symm Z₂'⟩
      have hneq := ht2 Z₁ hZ₁ Z₂ hZ₂ h12 h21
      rw [mem_toricProjNormEqualLocus_iff] at hDH
      rw [← bl1F1_neg_orthProj_eq_projVec hZ₁, ← bl1F1_neg_orthProj_eq_projVec hZ₂,
        norm_neg, norm_neg] at hneq
      exact hneq hDH.2
  rcases (ampleCone_eq_sUnion_walls_union_semiChambers bl1F1Fan).subset hDamp with
    ⟨H, hH, hDH⟩ | ⟨S, hS, hDS⟩
  · exact (hnot ⟨H, hH, hDH⟩).elim
  · exact ⟨S, hS, hDS⟩

/-- Integer criterion certifying that an ample divisor `bl1F1Divisor a₂ a₃ a₄` lies off every wall,
hence inside a semi-chamber of `bl1F1Fan`. -/
theorem bl1F1_not_on_any_wall_int (a₂ a₃ a₄ : ℤ)
    (hamp : (a₃ : ℝ) < a₂ + a₄ ∧ (a₄ : ℝ) < a₃ ∧ (0 : ℝ) < a₄)
    (ht1 : ∀ Z ∈ f1UnstableList5, ∀ k : Fin 5,
      (f1C60Z Z k 0 ≠ 0 ∨ f1C60Z Z k 1 ≠ 0 ∨ f1C60Z Z k 2 ≠ 0) → f1Eval60 Z a₂ a₃ a₄ k ≠ 0)
    (ht2 : ∀ Z₁ ∈ f1UnstableList5, ∀ Z₂ ∈ f1UnstableList5,
      ¬ f1Norm Z₂ ⊆ f1Norm Z₁ → ¬ f1Norm Z₁ ⊆ f1Norm Z₂ →
      f1EvalQ Z₁ a₂ a₃ a₄ ≠ f1EvalQ Z₂ a₂ a₃ a₄) :
    ∃ S, IsSemiChamber bl1F1Fan S ∧ bl1F1Divisor (a₂ : ℝ) (a₃ : ℝ) (a₄ : ℝ) ∈ S := by
  refine bl1F1_not_on_any_wall a₂ a₃ a₄ hamp (fun Z hZ k ⟨b₂, b₃, b₄, hb⟩ ↦ ?_)
    (fun Z₁ hZ₁ Z₂ hZ₂ h12 h21 heq ↦ ?_)
  · have hZ' := mem_bl1F1UnstableList5_iff.mp hZ
    have hne_c : f1C60Z Z k 0 ≠ 0 ∨ f1C60Z Z k 1 ≠ 0 ∨ f1C60Z Z k 2 ≠ 0 := by
      by_contra h0; push Not at h0
      rw [bl1F1ProjVec_coord hZ' b₂ b₃ b₄ k, h0.1, h0.2.1, h0.2.2] at hb
      simp at hb
    rw [bl1F1ProjVec_coord_int hZ' a₂ a₃ a₄ k]
    intro h0
    exact ht1 Z hZ' k hne_c (Int.cast_injective (α := ℝ) (by rw [Int.cast_zero]; linarith))
  · have hZ₁' := mem_bl1F1UnstableList5_iff.mp hZ₁
    have hZ₂' := mem_bl1F1UnstableList5_iff.mp hZ₂
    have hsub1 : ¬ f1Norm Z₂ ⊆ f1Norm Z₁ := fun h ↦ h12 (bl1F1_subspace_le_of_f1Norm hZ₁' hZ₂' h)
    have hsub2 : ¬ f1Norm Z₁ ⊆ f1Norm Z₂ := fun h ↦ h21 (bl1F1_subspace_le_of_f1Norm hZ₂' hZ₁' h)
    exact ht2 Z₁ hZ₁' Z₂ hZ₂' hsub1 hsub2 ((norm_bl1F1ProjVec_eq_iff_int hZ₁' hZ₂' a₂ a₃ a₄).mp heq)

private lemma bl1F1ProjVec_inj_of_eval60 {m : ℕ} {a₂ a₃ a₄ : ℤ}
    {reps : Fin m → Finset (Fin 5)} (hreps : ∀ k : Fin m, reps k ∈ f1UnstableList5)
    (hinj_int : ∀ j k : Fin m, j ≠ k → ∃ r : Fin 5,
      f1Eval60 (reps j) a₂ a₃ a₄ r ≠ f1Eval60 (reps k) a₂ a₃ a₄ r) :
    Function.Injective (fun k ↦ bl1F1ProjVec (reps k) a₂ a₃ a₄) := by
  intro j k hjk
  by_contra hne
  obtain ⟨r, hr⟩ := hinj_int j k hne
  have hcoord := congrArg (fun v : OneParamEuclidean bl1F1Fan ↦ v.1.ofLp (bl1F1Ray r)) hjk
  rw [bl1F1ProjVec_coord_int (hreps j), bl1F1ProjVec_coord_int (hreps k)] at hcoord
  exact hr (Int.cast_injective (α := ℝ) (by linarith))

private noncomputable def bl1F1_finEquiv_of_bucket {m : ℕ} {a₂ a₃ a₄ : ℤ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (reps : Fin m → Finset (Fin 5)) (hreps : ∀ k : Fin m, reps k ∈ f1UnstableList5)
    (bucket : Finset (Fin 5) → Fin m) (hbk_rep : ∀ k : Fin m, bucket (reps k) = k)
    (hw : ∀ (S : Finset (Fin 5)) (hS : S.image bl1F1Ray ∈ unstableStateFinset bl1F1Fan),
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
        (bl1F1Divisor a₂ a₃ a₄) hD hS = bl1F1ProjVec (reps (bucket S)) a₂ a₃ a₄)
    (hinj_int : ∀ j k : Fin m, j ≠ k → ∃ r : Fin 5,
      f1Eval60 (reps j) a₂ a₃ a₄ r ≠ f1Eval60 (reps k) a₂ a₃ a₄ r) :
    Fin m ≃ rAmpleFinset bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD :=
  rAmpleFinsetEquivFin isProjectiveToricFan_bl1F1Fan hD
    (fun k ↦ bl1F1ProjVec (reps k) a₂ a₃ a₄) (bl1F1ProjVec_inj_of_eval60 hreps hinj_int)
    (fun k ↦ mem_rAmpleFinset_iff.mpr ⟨(reps k).image bl1F1Ray,
      (bl1F1_mem_unstableStateFinset_image_iff _).mpr (mem_bl1F1UnstableList5_iff.mpr (hreps k)),
      by rw [hw, hbk_rep k]⟩)
    (fun v hv ↦ by
      obtain ⟨S', hS', rfl⟩ := mem_rAmpleFinset_iff.mp hv
      let S := S'.image bl1F1RayEquiv.symm
      have hS_eq : S.image bl1F1Ray = S' := image_ray_symm S'
      have hS : S.image bl1F1Ray ∈ unstableStateFinset bl1F1Fan := hS_eq ▸ hS'
      refine ⟨bucket S, ?_⟩
      rw [← hw S hS]; congr 1)

private lemma bl1F1_mem_rAmpleStratum_of_bucket {m : ℕ} {a₂ a₃ a₄ : ℤ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (reps : Fin m → Finset (Fin 5)) (hreps : ∀ k : Fin m, reps k ∈ f1UnstableList5)
    (bucket : Finset (Fin 5) → Fin m)
    (hw : ∀ (S : Finset (Fin 5)) (hS : S.image bl1F1Ray ∈ unstableStateFinset bl1F1Fan),
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
        (bl1F1Divisor a₂ a₃ a₄) hD hS = bl1F1ProjVec (reps (bucket S)) a₂ a₃ a₄)
    (hinj_int : ∀ j k : Fin m, j ≠ k → ∃ r : Fin 5,
      f1Eval60 (reps j) a₂ a₃ a₄ r ≠ f1Eval60 (reps k) a₂ a₃ a₄ r)
    (k : Fin m) (x : bl1F1Fan.Ray → ℂ) :
    x ∈ rAmpleStratum bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD
        (bl1F1ProjVec (reps k) a₂ a₃ a₄) ↔
      ∃ S ∈ f1UnstableList5, pointState x = S.image bl1F1Ray ∧ bucket S = k := by
  have hinj := bl1F1ProjVec_inj_of_eval60 hreps hinj_int
  rw [mem_rAmpleStratum_iff]
  constructor
  · rintro ⟨hx, hwc⟩
    let S := (pointState x).image bl1F1RayEquiv.symm
    have hS_eq : S.image bl1F1Ray = pointState x := image_ray_symm (pointState x)
    have hS_mem : S.image bl1F1Ray ∈ unstableStateFinset bl1F1Fan :=
      hS_eq ▸ mem_coxIrrelevantLocus_iff_pointState_mem.mp hx
    have h1 := rAmpleWorstCochar_eq_rAmpleStateWorstCochar isProjectiveToricFan_bl1F1Fan hD hx
      hS_mem hS_eq.symm
    rw [hw S hS_mem] at h1
    exact ⟨S, mem_bl1F1UnstableList5_iff.mp ((bl1F1_mem_unstableStateFinset_image_iff S).mp hS_mem),
      hS_eq.symm, hinj (h1.symm.trans hwc)⟩
  · rintro ⟨S, hS, hps, rfl⟩
    have hS_mem : S.image bl1F1Ray ∈ unstableStateFinset bl1F1Fan :=
      (bl1F1_mem_unstableStateFinset_image_iff S).mpr (mem_bl1F1UnstableList5_iff.mpr hS)
    have hx : x ∈ coxIrrelevantLocus bl1F1Fan :=
      mem_coxIrrelevantLocus_iff_pointState_mem.mpr (hps ▸ hS_mem)
    exact ⟨hx, (rAmpleWorstCochar_eq_rAmpleStateWorstCochar isProjectiveToricFan_bl1F1Fan hD hx
      hS_mem hps).trans (hw S hS_mem)⟩

/-- Integer bucket criterion certifying `AreRampleSITEquivalent` between two ample divisors on
`bl1F1Fan`. -/
theorem bl1F1_areRampleSITEquivalent_of_bucket {m : ℕ} {a₂ a₃ a₄ b₂ b₃ b₄ : ℤ}
    (hD₁ : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (hD₂ : bl1F1Divisor b₂ b₃ b₄ ∈ ampleCone bl1F1Fan)
    (reps : Fin m → Finset (Fin 5)) (hreps : ∀ k : Fin m, reps k ∈ f1UnstableList5)
    (bucket : Finset (Fin 5) → Fin m) (hbk_rep : ∀ k : Fin m, bucket (reps k) = k)
    (hw₁ : ∀ (S : Finset (Fin 5)) (hS : S.image bl1F1Ray ∈ unstableStateFinset bl1F1Fan),
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
        (bl1F1Divisor a₂ a₃ a₄) hD₁ hS = bl1F1ProjVec (reps (bucket S)) a₂ a₃ a₄)
    (hw₂ : ∀ (S : Finset (Fin 5)) (hS : S.image bl1F1Ray ∈ unstableStateFinset bl1F1Fan),
      rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan
        (bl1F1Divisor b₂ b₃ b₄) hD₂ hS = bl1F1ProjVec (reps (bucket S)) b₂ b₃ b₄)
    (hinj₁ : ∀ j k : Fin m, j ≠ k → ∃ r : Fin 5,
      f1Eval60 (reps j) a₂ a₃ a₄ r ≠ f1Eval60 (reps k) a₂ a₃ a₄ r)
    (hinj₂ : ∀ j k : Fin m, j ≠ k → ∃ r : Fin 5,
      f1Eval60 (reps j) b₂ b₃ b₄ r ≠ f1Eval60 (reps k) b₂ b₃ b₄ r)
    (hord : ∀ j k : Fin m,
      f1EvalQ (reps j) b₂ b₃ b₄ < f1EvalQ (reps k) b₂ b₃ b₄ ↔
        f1EvalQ (reps j) a₂ a₃ a₄ < f1EvalQ (reps k) a₂ a₃ a₄) :
    AreRampleSITEquivalent bl1F1Fan isProjectiveToricFan_bl1F1Fan hD₁ hD₂ :=
  areRampleSITEquivalent_of_fin isProjectiveToricFan_bl1F1Fan hD₁ hD₂
    (fun k ↦ bl1F1ProjVec (reps k) a₂ a₃ a₄) (fun k ↦ bl1F1ProjVec (reps k) b₂ b₃ b₄)
    (bl1F1_finEquiv_of_bucket hD₁ reps hreps bucket hbk_rep hw₁ hinj₁)
    (bl1F1_finEquiv_of_bucket hD₂ reps hreps bucket hbk_rep hw₂ hinj₂)
    (fun _ ↦ coe_rAmpleFinsetEquivFin _ _ _ _ _ _ _)
    (fun _ ↦ coe_rAmpleFinsetEquivFin _ _ _ _ _ _ _)
    (fun k ↦ by
      ext x
      rw [bl1F1_mem_rAmpleStratum_of_bucket hD₁ reps hreps bucket hw₁ hinj₁,
        bl1F1_mem_rAmpleStratum_of_bucket hD₂ reps hreps bucket hw₂ hinj₂])
    (fun j k ↦ by
      rw [norm_bl1F1ProjVec_lt_iff_int (hreps j) (hreps k),
        norm_bl1F1ProjVec_lt_iff_int (hreps j) (hreps k), hord])

end Helpers

/-! ### 2. Piecewise Worst Cocharacters for All 21 Unstable States (§7.1.3) -/

section PiecewiseWorstCocharacters

private lemma bl1F1_worstCochar_helper {a₂ a₃ a₄ : ℝ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    {S : Finset bl1F1Fan.Ray} (hS : S ∈ unstableStateFinset bl1F1Fan)
    {Z₀ : Finset (Fin 5)} (hZ₀ : Z₀ ∈ f1UnstableList5)
    {Z₀' : Finset (Fin 5)} (_hZ₀' : Z₀' ∈ f1UnstableList5) (hZ₀'S : Z₀'.image bl1F1Ray ⊆ S)
    (hW_eq : toricStateSubspace bl1F1Fan (Z₀'.image bl1F1Ray) =
      toricStateSubspace bl1F1Fan (Z₀.image bl1F1Ray))
    (hcone : ∀ k : Fin 5, bl1F1Ray k ∈ S → 0 ≤ (bl1F1ProjVec Z₀ a₂ a₃ a₄).1.ofLp (bl1F1Ray k))
    (hmax : ∀ Z' : Finset (Fin 5), Z' ∈ f1UnstableList5 → Z'.image bl1F1Ray ⊆ S →
      (∀ k : Fin 5, bl1F1Ray k ∈ S → 0 ≤ (bl1F1ProjVec Z' a₂ a₃ a₄).1.ofLp (bl1F1Ray k)) →
      ‖bl1F1ProjVec Z' a₂ a₃ a₄‖ ≤ ‖bl1F1ProjVec Z₀ a₂ a₃ a₄‖) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      bl1F1ProjVec Z₀ a₂ a₃ a₄ := by
  refine eq_rAmpleStateWorstCochar_of_candidate isProjectiveToricFan_bl1F1Fan hD hS ?_ ?_
  · rw [mem_toricCandidateFinset_iff]
    refine ⟨Z₀'.image bl1F1Ray, hZ₀'S, ?_, mem_toricStateCone_iff.mpr fun ρ hρ ↦ ?_⟩
    · rw [hW_eq, bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ₀)]
    · obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ; exact hcone k hρ
  · intro v' hv'; rw [mem_toricCandidateFinset_iff] at hv'
    obtain ⟨Z_r, hZ_rS, rfl, hZ_r_cone⟩ := hv'
    let Z' := Z_r.image bl1F1RayEquiv.symm
    have hZ'_eq : Z'.image bl1F1Ray = Z_r := image_ray_symm Z_r
    have hZ'_mem : Z' ∈ f1UnstableList5 := mem_bl1F1UnstableList5_iff.mp <|
      (bl1F1_mem_unstableStateFinset_image_iff Z').mp (hZ'_eq ▸ unstableStateFinset_mono hZ_rS hS)
    rw [← hZ'_eq,
      bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ'_mem)] at hZ_r_cone ⊢
    exact hmax Z' hZ'_mem (hZ'_eq ▸ hZ_rS) fun k hk ↦
      (mem_toricStateCone_iff.mp hZ_r_cone) (bl1F1Ray k) hk

private lemma bl1F1_sub_fin5_of_image_sub {Z' S₅ : Finset (Fin 5)}
    {T : Finset bl1F1Fan.Ray} (hT : T ⊆ S₅.image bl1F1Ray)
    (hZ'T : Z'.image bl1F1Ray ⊆ T) : Z' ⊆ S₅ := fun k hk ↦ by
  obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp (hT (hZ'T (Finset.mem_image_of_mem _ hk)))
  rwa [← bl1F1Ray_injective hm_eq]

private lemma f1Proj_coord_decomp {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5)
    (a₂ a₃ a₄ : ℝ) (k : Fin 5) :
    60 * (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray k) =
      ((f1C60Z Z k 1 + f1C60Z Z k 2 : ℤ) : ℝ) * a₄ +
      ((f1C60Z Z k 0 + f1C60Z Z k 1 : ℤ) : ℝ) * (a₃ - a₄) +
      (f1C60Z Z k 0 : ℝ) * (a₂ + a₄ - a₃) := by
  rw [bl1F1ProjVec_coord hZ]; push_cast; ring

private lemma f1_coord_nonneg_of_pos {a₂ a₃ a₄ : ℝ}
    (ha : a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄)
    {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5) (k : Fin 5)
    (h : 0 ≤ f1C60Z Z k 1 + f1C60Z Z k 2 ∧ 0 ≤ f1C60Z Z k 0 + f1C60Z Z k 1 ∧
      0 ≤ f1C60Z Z k 0) :
    0 ≤ (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray k) := by
  have hd := f1Proj_coord_decomp hZ a₂ a₃ a₄ k
  have h1 : (0 : ℝ) ≤ (f1C60Z Z k 1 + f1C60Z Z k 2 : ℤ) := by exact_mod_cast h.1
  have h2 : (0 : ℝ) ≤ (f1C60Z Z k 0 + f1C60Z Z k 1 : ℤ) := by exact_mod_cast h.2.1
  have h3 : (0 : ℝ) ≤ (f1C60Z Z k 0 : ℤ) := by exact_mod_cast h.2.2
  nlinarith

private lemma f1_coord_neg_of_neg {a₂ a₃ a₄ : ℝ}
    (ha : a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄)
    {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5) (k : Fin 5)
    (hne : f1C60Z Z k 0 ≠ 0 ∨ f1C60Z Z k 1 ≠ 0 ∨ f1C60Z Z k 2 ≠ 0)
    (h : f1C60Z Z k 1 + f1C60Z Z k 2 ≤ 0 ∧ f1C60Z Z k 0 + f1C60Z Z k 1 ≤ 0 ∧
      f1C60Z Z k 0 ≤ 0) :
    (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray k) < 0 := by
  have hd := f1Proj_coord_decomp hZ a₂ a₃ a₄ k
  have hne' : f1C60Z Z k 1 + f1C60Z Z k 2 ≠ 0 ∨ f1C60Z Z k 0 + f1C60Z Z k 1 ≠ 0 ∨
      f1C60Z Z k 0 ≠ 0 := by omega
  have h1 : ((f1C60Z Z k 1 + f1C60Z Z k 2 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h.1
  have h2 : ((f1C60Z Z k 0 + f1C60Z Z k 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h.2.1
  have h3 : ((f1C60Z Z k 0 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h.2.2
  have ha1 : 0 < a₄ := ha.2.2
  have ha2 : 0 < a₃ - a₄ := by linarith
  have ha3 : 0 < a₂ + a₄ - a₃ := by linarith
  rcases hne' with hn | hn | hn
  · have hlt : ((f1C60Z Z k 1 + f1C60Z Z k 2 : ℤ) : ℝ) < 0 :=
      by exact_mod_cast lt_of_le_of_ne h.1 hn
    nlinarith
  · have hlt : ((f1C60Z Z k 0 + f1C60Z Z k 1 : ℤ) : ℝ) < 0 :=
      by exact_mod_cast lt_of_le_of_ne h.2.1 hn
    nlinarith
  · have hlt : ((f1C60Z Z k 0 : ℤ) : ℝ) < 0 :=
      by exact_mod_cast lt_of_le_of_ne h.2.2 hn
    nlinarith

private lemma bl1F1_worstCochar_uncond {a₂ a₃ a₄ : ℝ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    {S : Finset bl1F1Fan.Ray} (hS : S ∈ unstableStateFinset bl1F1Fan)
    (S₅ Z₀ : Finset (Fin 5)) (hSeq : S₅.image bl1F1Ray = S)
    (hZ₀ : Z₀ ∈ f1UnstableList5) (hZ₀S : Z₀ ⊆ S₅)
    (hpos : ∀ k ∈ S₅, 0 ≤ f1C60Z Z₀ k 1 + f1C60Z Z₀ k 2 ∧
      0 ≤ f1C60Z Z₀ k 0 + f1C60Z Z₀ k 1 ∧ 0 ≤ f1C60Z Z₀ k 0)
    (hdom : ∀ Z' ∈ f1UnstableList5, Z' ⊆ S₅ → f1Norm Z₀ ⊆ f1Norm Z' ∨
      ∃ k ∈ S₅, (f1C60Z Z' k 0 ≠ 0 ∨ f1C60Z Z' k 1 ≠ 0 ∨ f1C60Z Z' k 2 ≠ 0) ∧
        f1C60Z Z' k 1 + f1C60Z Z' k 2 ≤ 0 ∧ f1C60Z Z' k 0 + f1C60Z Z' k 1 ≤ 0 ∧
        f1C60Z Z' k 0 ≤ 0) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      bl1F1ProjVec Z₀ a₂ a₃ a₄ := by
  have ha := (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mp hD
  refine bl1F1_worstCochar_helper hD hS hZ₀ hZ₀ (hSeq ▸ Finset.image_subset_image hZ₀S) rfl
    (fun k hk ↦ ?_) fun Z' hZ' hZ'S hcone ↦ ?_
  · rw [← hSeq, Finset.mem_image] at hk
    obtain ⟨m, hm, hmk⟩ := hk; obtain rfl := bl1F1Ray_injective hmk
    exact f1_coord_nonneg_of_pos ha hZ₀ m (hpos m hm)
  · have hsub : Z' ⊆ S₅ := bl1F1_sub_fin5_of_image_sub (hSeq ▸ le_rfl) hZ'S
    rcases hdom Z' hZ' hsub with hnorm | ⟨k, hk, hne, hle⟩
    · exact bl1F1_proj_norm_le_of_f1Norm hZ₀ hZ' hnorm a₂ a₃ a₄
    · exfalso
      have h0 := hcone k (hSeq ▸ Finset.mem_image_of_mem _ hk)
      exact (f1_coord_neg_of_neg ha hZ' k hne hle).not_ge h0

private lemma bl1F1_worstCochar_cond {a₂ a₃ a₄ : ℝ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    {S : Finset bl1F1Fan.Ray} (hS : S ∈ unstableStateFinset bl1F1Fan)
    (S₅ Z_hi Z_lo : Finset (Fin 5)) (hSeq : S₅.image bl1F1Ray = S)
    (hZhi : Z_hi ∈ f1UnstableList5) (hZlo : Z_lo ∈ f1UnstableList5)
    (hhiS : Z_hi ⊆ S₅) (hloS : Z_lo ⊆ S₅)
    (k_hi : Fin 5) (hk_hi : k_hi ∈ S₅) (L : ℝ)
    (hL : (bl1F1ProjVec Z_hi a₂ a₃ a₄).1.ofLp (bl1F1Ray k_hi) = L)
    (hpos_hi : ∀ k ∈ S₅, k ≠ k_hi → 0 ≤ f1C60Z Z_hi k 1 + f1C60Z Z_hi k 2 ∧
      0 ≤ f1C60Z Z_hi k 0 + f1C60Z Z_hi k 1 ∧ 0 ≤ f1C60Z Z_hi k 0)
    (hpos_lo : ∀ k ∈ S₅, 0 ≤ f1C60Z Z_lo k 1 + f1C60Z Z_lo k 2 ∧
      0 ≤ f1C60Z Z_lo k 0 + f1C60Z Z_lo k 1 ∧ 0 ≤ f1C60Z Z_lo k 0)
    (hdom_hi : ∀ Z' ∈ f1UnstableList5, Z' ⊆ S₅ → f1Norm Z_hi ⊆ f1Norm Z' ∨
      ∃ k ∈ S₅, (f1C60Z Z' k 0 ≠ 0 ∨ f1C60Z Z' k 1 ≠ 0 ∨ f1C60Z Z' k 2 ≠ 0) ∧
        f1C60Z Z' k 1 + f1C60Z Z' k 2 ≤ 0 ∧ f1C60Z Z' k 0 + f1C60Z Z' k 1 ≤ 0 ∧
        f1C60Z Z' k 0 ≤ 0)
    (hdom_lo : ∀ Z' ∈ f1UnstableList5, Z' ⊆ S₅ → Z' = Z_hi ∨ f1Norm Z_lo ⊆ f1Norm Z' ∨
      ∃ k ∈ S₅, (f1C60Z Z' k 0 ≠ 0 ∨ f1C60Z Z' k 1 ≠ 0 ∨ f1C60Z Z' k 2 ≠ 0) ∧
        f1C60Z Z' k 1 + f1C60Z Z' k 2 ≤ 0 ∧ f1C60Z Z' k 0 + f1C60Z Z' k 1 ≤ 0 ∧
        f1C60Z Z' k 0 ≤ 0) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      if 0 ≤ L then bl1F1ProjVec Z_hi a₂ a₃ a₄ else bl1F1ProjVec Z_lo a₂ a₃ a₄ := by
  have ha := (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mp hD
  by_cases hcond : 0 ≤ L
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim]
    refine bl1F1_worstCochar_helper hD hS hZhi hZhi (hSeq ▸ Finset.image_subset_image hhiS) rfl
      (fun k hk ↦ ?_) fun Z' hZ' hZ'S hcone ↦ ?_
    · rw [← hSeq, Finset.mem_image] at hk
      obtain ⟨m, hm, hmk⟩ := hk; obtain rfl := bl1F1Ray_injective hmk
      by_cases hmhi : m = k_hi
      · rwa [hmhi, hL]
      · exact f1_coord_nonneg_of_pos ha hZhi m (hpos_hi m hm hmhi)
    · have hsub : Z' ⊆ S₅ := bl1F1_sub_fin5_of_image_sub (hSeq ▸ le_rfl) hZ'S
      rcases hdom_hi Z' hZ' hsub with hnorm | ⟨k, hk, hne, hle⟩
      · exact bl1F1_proj_norm_le_of_f1Norm hZhi hZ' hnorm a₂ a₃ a₄
      · exfalso
        exact (f1_coord_neg_of_neg ha hZ' k hne hle).not_ge
          (hcone k (hSeq ▸ Finset.mem_image_of_mem _ hk))
  · rw [ite_eq_right_iff.mpr fun hy ↦ (hcond hy).elim]
    refine bl1F1_worstCochar_helper hD hS hZlo hZlo (hSeq ▸ Finset.image_subset_image hloS) rfl
      (fun k hk ↦ ?_) fun Z' hZ' hZ'S hcone ↦ ?_
    · rw [← hSeq, Finset.mem_image] at hk
      obtain ⟨m, hm, hmk⟩ := hk; obtain rfl := bl1F1Ray_injective hmk
      exact f1_coord_nonneg_of_pos ha hZlo m (hpos_lo m hm)
    · have hsub : Z' ⊆ S₅ := bl1F1_sub_fin5_of_image_sub (hSeq ▸ le_rfl) hZ'S
      rcases hdom_lo Z' hZ' hsub with rfl | hnorm | ⟨k, hk, hne, hle⟩
      · exfalso
        exact hcond (hL ▸ hcone k_hi (hSeq ▸ Finset.mem_image_of_mem _ hk_hi))
      · exact bl1F1_proj_norm_le_of_f1Norm hZlo hZ' hnorm a₂ a₃ a₄
      · exfalso
        exact (f1_coord_neg_of_neg ha hZ' k hne hle).not_ge
          (hcone k (hSeq ▸ Finset.mem_image_of_mem _ hk))

/-- Case 1 (`main.tex` line 2311): `S = ∅`, `λ^D_∅ = -χ_D^*`. -/
theorem bl1F1_worstCochar_empty {a₂ a₃ a₄ : ℝ} (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (hS : (∅ : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      bl1F1ProjVec ∅ a₂ a₃ a₄ :=
  bl1F1_worstCochar_uncond hD hS ∅ ∅ (Finset.image_empty _) (by decide) (by decide)
    (by decide) (by decide)

/-- Case 2 (`main.tex` line 2313): `S = {0}`, `λ^D_0 = -Proj_{W_0} χ_D^*`. -/
theorem bl1F1_worstCochar_0 {a₂ a₃ a₄ : ℝ} (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (hS : ({bl1F1Ray 0} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      bl1F1ProjVec {0} a₂ a₃ a₄ :=
  bl1F1_worstCochar_uncond hD hS {0} {0} (Finset.image_singleton _ _) (by decide) (by decide)
    (by decide) (by decide)

/-- Case 3 (`main.tex` line 2315): `S = {1}`, `λ^D_1 = -χ_D^*` if `-1/4*a₂ + 1/4*a₄ ≥ 0`, else
`-Proj_{W_1} χ_D^*`. -/
theorem bl1F1_worstCochar_1 {a₂ a₃ a₄ : ℝ} (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (hS : ({bl1F1Ray 1} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      if 0 ≤ -1/4 * a₂ + 1/4 * a₄ then bl1F1ProjVec ∅ a₂ a₃ a₄
      else bl1F1ProjVec {1} a₂ a₃ a₄ :=
  bl1F1_worstCochar_cond hD hS {1} ∅ {1} (Finset.image_singleton _ _) (by decide) (by decide)
    (by decide) (by decide) 1 (by decide) _
    (by rw [bl1F1ProjVec_coord (by decide)]; norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3])
    (by decide) (by decide) (by decide) (by decide)

/-- Case 4 (`main.tex` line 2318): `S ∈ {{2}, {1,2}, {2,4}, {1,2,4}}`,
`λ^D_S = -Proj_{W_2} χ_D^*`. -/
theorem bl1F1_worstCochar_2_group {a₂ a₃ a₄ : ℝ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan) {S : Finset bl1F1Fan.Ray}
    (hSA : S = {bl1F1Ray 2} ∨ S = {bl1F1Ray 1, bl1F1Ray 2} ∨
      S = {bl1F1Ray 2, bl1F1Ray 4} ∨ S = {bl1F1Ray 1, bl1F1Ray 2, bl1F1Ray 4})
    (hS : S ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      bl1F1ProjVec {2} a₂ a₃ a₄ := by
  rcases hSA with rfl | rfl | rfl | rfl
  · exact bl1F1_worstCochar_uncond hD hS {2} {2} (Finset.image_singleton _ _) (by decide)
      (by decide) (by decide) (by decide)
  · exact bl1F1_worstCochar_uncond hD hS {1, 2} {2} (by simp [Finset.image_insert]) (by decide)
      (by decide) (by decide) (by decide)
  · exact bl1F1_worstCochar_uncond hD hS {2, 4} {2} (by simp [Finset.image_insert]) (by decide)
      (by decide) (by decide) (by decide)
  · exact bl1F1_worstCochar_uncond hD hS {1, 2, 4} {2} (by simp [Finset.image_insert]) (by decide)
      (by decide) (by decide) (by decide)

/-- Case 5 (`main.tex` line 2320): `S = {3}`, `λ^D_3 = -Proj_{W_3} χ_D^*`. -/
theorem bl1F1_worstCochar_3 {a₂ a₃ a₄ : ℝ} (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (hS : ({bl1F1Ray 3} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      bl1F1ProjVec {3} a₂ a₃ a₄ :=
  bl1F1_worstCochar_uncond hD hS {3} {3} (Finset.image_singleton _ _) (by decide) (by decide)
    (by decide) (by decide)

/-- Case 6 (`main.tex` line 2322): `S = {4}`, `λ^D_4 = -χ_D^*` if `-1/4*a₂ + 1/3*a₃ - 5/12*a₄ ≥ 0`,
else `-Proj_{W_4} χ_D^*`. -/
theorem bl1F1_worstCochar_4 {a₂ a₃ a₄ : ℝ} (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (hS : ({bl1F1Ray 4} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      if 0 ≤ -1/4 * a₂ + 1/3 * a₃ - 5/12 * a₄ then bl1F1ProjVec ∅ a₂ a₃ a₄
      else bl1F1ProjVec {4} a₂ a₃ a₄ :=
  bl1F1_worstCochar_cond hD hS {4} ∅ {4} (Finset.image_singleton _ _) (by decide) (by decide)
    (by decide) (by decide) 4 (by decide) _
    (by rw [bl1F1ProjVec_coord (by decide)]; norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; ring)
    (by decide) (by decide) (by decide) (by decide)

/-- Case 7 (`main.tex` line 2325): `S ∈ {{3,4}, {0,3,4}}`, `λ^D_S = -Proj_{W_{34}} χ_D^*`. -/
theorem bl1F1_worstCochar_34_group {a₂ a₃ a₄ : ℝ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan) {S : Finset bl1F1Fan.Ray}
    (hSA : S = {bl1F1Ray 3, bl1F1Ray 4} ∨ S = {bl1F1Ray 0, bl1F1Ray 3, bl1F1Ray 4})
    (hS : S ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      bl1F1ProjVec {3, 4} a₂ a₃ a₄ := by
  have ha := (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mp hD
  rcases hSA with rfl | rfl
  · exact bl1F1_worstCochar_uncond hD hS {3, 4} {3, 4} (by simp [Finset.image_insert]) (by decide)
      (by decide) (by decide) (by decide)
  · refine bl1F1_worstCochar_helper hD hS (by decide) (by decide)
      (by simp [Finset.image_insert, Finset.subset_iff]) rfl (fun k hk ↦ ?_)
      fun Z' hZ' hZ'S hcone ↦ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, bl1F1Ray_injective.eq_iff] at hk
      rcases hk with rfl | rfl | rfl <;>
        exact f1_coord_nonneg_of_pos ha (by decide) _ (by decide)
    · have hsub : Z' ⊆ {0, 3, 4} := bl1F1_sub_fin5_of_image_sub (by simp [Finset.image_insert]) hZ'S
      have hcases : f1Norm {3, 4} ⊆ f1Norm Z' ∨ Z' = {0} ∨
          ∃ k ∈ ({0, 3, 4} : Finset (Fin 5)),
            (f1C60Z Z' k 0 ≠ 0 ∨ f1C60Z Z' k 1 ≠ 0 ∨ f1C60Z Z' k 2 ≠ 0) ∧
            f1C60Z Z' k 1 + f1C60Z Z' k 2 ≤ 0 ∧ f1C60Z Z' k 0 + f1C60Z Z' k 1 ≤ 0 ∧
            f1C60Z Z' k 0 ≤ 0 :=
        (by decide : ∀ T ∈ f1UnstableList5, T ⊆ {0, 3, 4} → f1Norm {3, 4} ⊆ f1Norm T ∨ T = {0} ∨
          ∃ k ∈ ({0, 3, 4} : Finset (Fin 5)),
            (f1C60Z T k 0 ≠ 0 ∨ f1C60Z T k 1 ≠ 0 ∨ f1C60Z T k 2 ≠ 0) ∧
            f1C60Z T k 1 + f1C60Z T k 2 ≤ 0 ∧ f1C60Z T k 0 + f1C60Z T k 1 ≤ 0 ∧
            f1C60Z T k 0 ≤ 0) Z' hZ' hsub
      rcases hcases with hnorm | rfl | ⟨k, hk, hne, hle⟩
      · exact bl1F1_proj_norm_le_of_f1Norm (by decide) hZ' hnorm a₂ a₃ a₄
      · have h3 := hcone 3 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have h4 := hcone 4 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)))
        rw [bl1F1ProjVec_coord (by decide)] at h3 h4
        norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3] at h3 h4
        have heq_vec : bl1F1ProjVec {0} a₂ a₃ a₄ = bl1F1ProjVec {3, 4} a₂ a₃ a₄ := by
          refine oneParamEuclidean_ext fun ρ ↦ ?_
          obtain ⟨m, rfl⟩ := bl1F1RayEquiv.surjective ρ
          change (bl1F1ProjVec {0} a₂ a₃ a₄).1.ofLp (bl1F1Ray m) =
            (bl1F1ProjVec {3, 4} a₂ a₃ a₄).1.ofLp (bl1F1Ray m)
          rw [bl1F1ProjVec_coord (by decide), bl1F1ProjVec_coord (by decide)]
          fin_cases m <;> norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3] <;> linarith
        rw [heq_vec]
      · exfalso
        have hm : bl1F1Ray k ∈ ({bl1F1Ray 0, bl1F1Ray 3, bl1F1Ray 4} : Finset bl1F1Fan.Ray) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
          rcases hk with rfl | rfl | rfl <;> tauto
        exact (f1_coord_neg_of_neg ha hZ' k hne hle).not_ge (hcone k hm)

/-- Case 8 (`main.tex` line 2327): `S ∈ {{2,3}, {1,2,3}}`, `λ^D_S = -Proj_{W_{23}} χ_D^*`. -/
theorem bl1F1_worstCochar_23_group {a₂ a₃ a₄ : ℝ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan) {S : Finset bl1F1Fan.Ray}
    (hSA : S = {bl1F1Ray 2, bl1F1Ray 3} ∨ S = {bl1F1Ray 1, bl1F1Ray 2, bl1F1Ray 3})
    (hS : S ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      bl1F1ProjVec {2, 3} a₂ a₃ a₄ := by
  rcases hSA with rfl | rfl
  · exact bl1F1_worstCochar_uncond hD hS {2, 3} {2, 3} (by simp [Finset.image_insert]) (by decide)
      (by decide) (by decide) (by decide)
  · exact bl1F1_worstCochar_uncond hD hS {1, 2, 3} {2, 3} (by simp [Finset.image_insert])
      (by decide) (by decide) (by decide) (by decide)

/-- Case 9 (`main.tex` line 2329): `S ∈ {{0,2}, {0,2,4}}`, `λ^D_S = -Proj_{W_{02}} χ_D^*`. -/
theorem bl1F1_worstCochar_02_group {a₂ a₃ a₄ : ℝ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan) {S : Finset bl1F1Fan.Ray}
    (hSA : S = {bl1F1Ray 0, bl1F1Ray 2} ∨ S = {bl1F1Ray 0, bl1F1Ray 2, bl1F1Ray 4})
    (hS : S ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      bl1F1ProjVec {0, 2} a₂ a₃ a₄ := by
  rcases hSA with rfl | rfl
  · exact bl1F1_worstCochar_uncond hD hS {0, 2} {0, 2} (by simp [Finset.image_insert]) (by decide)
      (by decide) (by decide) (by decide)
  · exact bl1F1_worstCochar_uncond hD hS {0, 2, 4} {0, 2} (by simp [Finset.image_insert])
      (by decide) (by decide) (by decide) (by decide)

/-- Cases 10 & 15 (`main.tex` lines 2331, 2347): `S ∈ {{0,1}, {0,1,3}}`,
`λ^D_S = -Proj_{W_{01}} χ_D^*`. -/
theorem bl1F1_worstCochar_01_group {a₂ a₃ a₄ : ℝ}
    (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan) {S : Finset bl1F1Fan.Ray}
    (hSA : S = {bl1F1Ray 0, bl1F1Ray 1} ∨ S = {bl1F1Ray 0, bl1F1Ray 1, bl1F1Ray 3})
    (hS : S ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      bl1F1ProjVec {0, 1} a₂ a₃ a₄ := by
  rcases hSA with rfl | rfl
  · exact bl1F1_worstCochar_uncond hD hS {0, 1} {0, 1} (by simp [Finset.image_insert]) (by decide)
      (by decide) (by decide) (by decide)
  · exact bl1F1_worstCochar_uncond hD hS {0, 1, 3} {0, 1} (by simp [Finset.image_insert])
      (by decide) (by decide) (by decide) (by decide)

/-- Case 11 (`main.tex` line 2333): `S = {1,4}`, `λ^D_{14} = -Proj_{W_4} χ_D^*` if
`-2/5*a₂ + 1/5*a₃ ≥ 0`, else `-Proj_{W_{14}} χ_D^*`. -/
theorem bl1F1_worstCochar_14 {a₂ a₃ a₄ : ℝ} (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (hS : ({bl1F1Ray 1, bl1F1Ray 4} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      if 0 ≤ -2/5 * a₂ + 1/5 * a₃ then bl1F1ProjVec {4} a₂ a₃ a₄
      else bl1F1ProjVec {1, 4} a₂ a₃ a₄ := by
  have ha := (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mp hD
  have h14_sub (Z' : Finset (Fin 5)) (hZ'S : Z'.image bl1F1Ray ⊆ {bl1F1Ray 1, bl1F1Ray 4}) :
      Z' = ∅ ∨ Z' = {1} ∨ Z' = {4} ∨ Z' = {1, 4} := by
    have hz : Z' ⊆ {1, 4} := bl1F1_sub_fin5_of_image_sub (by simp [Finset.image_insert]) hZ'S
    rcases (by decide : ∀ T ⊆ ({1, 4} : Finset (Fin 5)),
        T = ∅ ∨ T = {1} ∨ T = {4} ∨ T = {1, 4}) Z' hz with h | h | h | h <;> simp [h]
  have h_empty (hcone : ∀ k : Fin 5, bl1F1Ray k ∈ ({bl1F1Ray 1, bl1F1Ray 4} : Finset _) →
      0 ≤ (bl1F1ProjVec ∅ a₂ a₃ a₄).1.ofLp (bl1F1Ray k)) : False := by
    have h1 := hcone 1 (Finset.mem_insert_self _ _)
    have h4 := hcone 4 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [bl1F1ProjVec_coord (by decide)] at h1 h4
    norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3] at h1 h4; linarith [ha.1]
  have h_1 (hcone : ∀ k : Fin 5, bl1F1Ray k ∈ ({bl1F1Ray 1, bl1F1Ray 4} : Finset _) →
      0 ≤ (bl1F1ProjVec {1} a₂ a₃ a₄).1.ofLp (bl1F1Ray k)) : False :=
    (f1_coord_neg_of_neg ha (by decide) 4 (by decide) (by decide)).not_ge
      (hcone 4 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  by_cases hcond : 0 ≤ -2/5 * a₂ + 1/5 * a₃
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim]
    refine bl1F1_worstCochar_helper hD hS (by decide) (by decide)
      (by simp [Finset.subset_iff]) rfl (fun k hk ↦ ?_)
      fun Z' _ hZ'S hcone ↦ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, bl1F1Ray_injective.eq_iff] at hk
      rcases hk with rfl | rfl
      · rw [bl1F1ProjVec_coord (by decide)]; norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; linarith
      · exact f1_coord_nonneg_of_pos ha (by decide) 4 (by decide)
    · rcases h14_sub Z' hZ'S with rfl | rfl | rfl | rfl
      · exact (h_empty hcone).elim
      · exact (h_1 hcone).elim
      · exact le_rfl
      · exact bl1F1_proj_norm_le_of_f1Norm (by decide) (by decide) (by decide) a₂ a₃ a₄
  · rw [ite_eq_right_iff.mpr fun hy ↦ (hcond hy).elim]
    refine bl1F1_worstCochar_helper hD hS (by decide) (by decide)
      (by simp [Finset.image_insert]) rfl (fun k hk ↦ ?_)
      fun Z' _ hZ'S hcone ↦ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, bl1F1Ray_injective.eq_iff] at hk
      rcases hk with rfl | rfl <;> exact f1_coord_nonneg_of_pos ha (by decide) _ (by decide)
    · rcases h14_sub Z' hZ'S with rfl | rfl | rfl | rfl
      · exact (h_empty hcone).elim
      · exact (h_1 hcone).elim
      · exfalso
        have h1 := hcone 1 (Finset.mem_insert_self _ _)
        rw [bl1F1ProjVec_coord (by decide)] at h1
        norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3] at h1; exact hcond (by linarith)
      · exact le_rfl

/-- Case 12 (`main.tex` line 2337): `S = {0,3}`, `λ^D_{03} = -Proj_{W_0} χ_D^*` if
`1/5*a₂ - 2/5*a₃ + 2/5*a₄ ≥ 0`, else `-Proj_{W_{03}} χ_D^*`. -/
theorem bl1F1_worstCochar_03 {a₂ a₃ a₄ : ℝ} (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (hS : ({bl1F1Ray 0, bl1F1Ray 3} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      if 0 ≤ 1/5 * a₂ - 2/5 * a₃ + 2/5 * a₄ then bl1F1ProjVec {0} a₂ a₃ a₄
      else bl1F1ProjVec {0, 3} a₂ a₃ a₄ :=
  bl1F1_worstCochar_cond hD hS {0, 3} {0} {0, 3} (by simp [Finset.image_insert]) (by decide)
    (by decide) (by decide) (by decide) 3 (by decide) _
    (by rw [bl1F1ProjVec_coord (by decide)]; norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; ring)
    (by decide) (by decide) (by decide) (by decide)

/-- Case 13 (`main.tex` line 2340): `S = {0,4}`, `λ^D_{04} = -Proj_{W_0} χ_D^*` if
`-1/5*a₂ + 2/5*a₃ - 2/5*a₄ ≥ 0`, else `-Proj_{W_{04}} χ_D^*`. -/
theorem bl1F1_worstCochar_04 {a₂ a₃ a₄ : ℝ} (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (hS : ({bl1F1Ray 0, bl1F1Ray 4} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      if 0 ≤ -1/5 * a₂ + 2/5 * a₃ - 2/5 * a₄ then bl1F1ProjVec {0} a₂ a₃ a₄
      else bl1F1ProjVec {0, 4} a₂ a₃ a₄ :=
  bl1F1_worstCochar_cond hD hS {0, 4} {0} {0, 4} (by simp [Finset.image_insert]) (by decide)
    (by decide) (by decide) (by decide) 4 (by decide) _
    (by rw [bl1F1ProjVec_coord (by decide)]; norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; ring)
    (by decide) (by decide) (by decide) (by decide)

/-- Case 14 (`main.tex` line 2343): `S = {1,3}`, `λ^D_{13} = -Proj_{W_3} χ_D^*` if
`-1/4*a₂ + 1/4*a₄ ≥ 0`, else `-Proj_{W_{13}} χ_D^*`. -/
theorem bl1F1_worstCochar_13 {a₂ a₃ a₄ : ℝ} (hD : bl1F1Divisor a₂ a₃ a₄ ∈ ampleCone bl1F1Fan)
    (hS : ({bl1F1Ray 1, bl1F1Ray 3} : Finset bl1F1Fan.Ray) ∈ unstableStateFinset bl1F1Fan) :
    rAmpleStateWorstCochar bl1F1Fan isProjectiveToricFan_bl1F1Fan (bl1F1Divisor a₂ a₃ a₄) hD hS =
      if 0 ≤ -1/4 * a₂ + 1/4 * a₄ then bl1F1ProjVec {3} a₂ a₃ a₄
      else bl1F1ProjVec {1, 3} a₂ a₃ a₄ :=
  bl1F1_worstCochar_cond hD hS {1, 3} {3} {1, 3} (by simp [Finset.image_insert]) (by decide)
    (by decide) (by decide) (by decide) 1 (by decide) _
    (by rw [bl1F1ProjVec_coord (by decide)]; norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3])
    (by decide) (by decide) (by decide) (by decide)

end PiecewiseWorstCocharacters

/-! ### 3. Complete Classification of Type-One Walls (§7.1.4) -/

section TypeOneWalls

/-- Type-one wall `2a₂ - a₃ = 0` (`([4], 1)` in `main.tex`
eq. `\ref{type_one_wall_list_blow-up_Hirz}`). -/
def bl1F1Wall4_1 : Set (PicardReal bl1F1Fan) :=
  {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧
    a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧ 2 * a₂ - a₃ = 0}

/-- Type-one wall `-a₂ + 2a₃ - 2a₄ = 0` (`([0], 3)` and `([0], 4)`). -/
def bl1F1Wall0_34 : Set (PicardReal bl1F1Fan) :=
  {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧
    a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧ -a₂ + 2 * a₃ - 2 * a₄ = 0}

/-- Type-one wall `3a₂ - 4a₃ + 5a₄ = 0` (`([], 4)`). -/
def bl1F1WallEmpty_4 : Set (PicardReal bl1F1Fan) :=
  {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧
    a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧ 3 * a₂ - 4 * a₃ + 5 * a₄ = 0}

/-- Type-one wall `a₂ - a₄ = 0` (`([3], 1)` and `([], 1)`). -/
def bl1F1WallEmpty_1 : Set (PicardReal bl1F1Fan) :=
  {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧
    a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧ a₂ - a₄ = 0}

private def f1T1Kind (Z : Finset (Fin 5)) (k : Fin 5) : Fin 7 :=
  let c0 := f1C60Z Z k 0; let c1 := f1C60Z Z k 1; let c2 := f1C60Z Z k 2
  if c0 = 0 ∧ c1 = 0 ∧ c2 = 0 then 0
  else if (0 ≤ c1 + c2 ∧ 0 ≤ c0 + c1 ∧ 0 ≤ c0) ∨
      (c1 + c2 ≤ 0 ∧ c0 + c1 ≤ 0 ∧ c0 ≤ 0) then 1
  else if Z = {4} ∧ k = 1 then 2
  else if Z = {0} ∧ (k = 3 ∨ k = 4) then 3
  else if Z = ∅ ∧ k = 4 then 4
  else if (Z = ∅ ∨ Z = {3}) ∧ k = 1 then 5
  else 6

private lemma bl1F1_toricProjEqualLocus_insert_eq {Z : Finset (Fin 5)}
    (hZ : Z ∈ f1UnstableList5) (k : Fin 5) :
    toricProjEqualLocus bl1F1Fan (Z.image bl1F1Ray) (insert (bl1F1Ray k) (Z.image bl1F1Ray)) =
      {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧ a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧
        (f1C60Z Z k 0 : ℝ) * a₂ + (f1C60Z Z k 1 : ℝ) * a₃ + (f1C60Z Z k 2 : ℝ) * a₄ = 0} := by
  ext D
  rw [toricProjEqualLocus_insert_eq_ker_inter_ampleCone, Set.mem_inter_iff, SetLike.mem_coe,
    LinearMap.mem_ker, wallTypeOneFunctional_apply]
  have hcoord (a₂ a₃ a₄ : ℝ) :
      -(orthProj (toricStateSubspace bl1F1Fan (Z.image bl1F1Ray))
        (picardRieszDual bl1F1Fan (bl1F1Divisor a₂ a₃ a₄))).1.ofLp (bl1F1Ray k) =
      (f1C60Z Z k 0 : ℝ) / 60 * a₂ + (f1C60Z Z k 1 : ℝ) / 60 * a₃ +
        (f1C60Z Z k 2 : ℝ) / 60 * a₄ := by
    have h := bl1F1ProjVec_coord hZ a₂ a₃ a₄ k
    rwa [← bl1F1_neg_orthProj_eq_projVec (mem_bl1F1UnstableList5_iff.mpr hZ)] at h
  constructor
  · rintro ⟨h0, hamp⟩
    obtain ⟨⟨a₂, a₃, a₄⟩, rfl⟩ := bl1F1Divisor_surjective D
    obtain ⟨h3, h4, ha0⟩ := (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mp hamp
    have hc := hcoord a₂ a₃ a₄; rw [h0, neg_zero] at hc
    exact ⟨a₂, a₃, a₄, rfl, h3, h4, ha0, by linarith⟩
  · rintro ⟨a₂, a₃, a₄, rfl, h3, h4, ha0, heq⟩
    exact ⟨by have hc := hcoord a₂ a₃ a₄; linarith,
      (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mpr ⟨h3, h4, ha0⟩⟩

private lemma bl1F1_wall_locus_eq {Z : Finset (Fin 5)} (hZ : Z ∈ f1UnstableList5) (k : Fin 5)
    {p : ℝ → ℝ → ℝ → ℝ}
    (hp : ∀ a₂ a₃ a₄ : ℝ,
      ((f1C60Z Z k 0 : ℝ) * a₂ + (f1C60Z Z k 1 : ℝ) * a₃ + (f1C60Z Z k 2 : ℝ) * a₄ = 0 ↔
        p a₂ a₃ a₄ = 0)) :
    toricProjEqualLocus bl1F1Fan (Z.image bl1F1Ray) (insert (bl1F1Ray k) (Z.image bl1F1Ray)) =
      {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧
        a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧ p a₂ a₃ a₄ = 0} := by
  rw [bl1F1_toricProjEqualLocus_insert_eq hZ k]
  ext D; simp only [Set.mem_ofPred_eq, hp]

private lemma bl1F1_wall_locus_4_1 :
    toricProjEqualLocus bl1F1Fan (({4} : Finset (Fin 5)).image bl1F1Ray)
      (insert (bl1F1Ray 1) (({4} : Finset (Fin 5)).image bl1F1Ray)) = bl1F1Wall4_1 :=
  bl1F1_wall_locus_eq (by decide) 1 fun _ _ _ ↦ by
    norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; constructor <;> intro h <;> linarith

private lemma bl1F1_wall_locus_0_3 :
    toricProjEqualLocus bl1F1Fan (({0} : Finset (Fin 5)).image bl1F1Ray)
      (insert (bl1F1Ray 3) (({0} : Finset (Fin 5)).image bl1F1Ray)) = bl1F1Wall0_34 :=
  bl1F1_wall_locus_eq (by decide) 3 fun _ _ _ ↦ by
    norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; constructor <;> intro h <;> linarith

private lemma bl1F1_wall_locus_0_4 :
    toricProjEqualLocus bl1F1Fan (({0} : Finset (Fin 5)).image bl1F1Ray)
      (insert (bl1F1Ray 4) (({0} : Finset (Fin 5)).image bl1F1Ray)) = bl1F1Wall0_34 :=
  bl1F1_wall_locus_eq (by decide) 4 fun _ _ _ ↦ by
    norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; constructor <;> intro h <;> linarith

private lemma bl1F1_wall_locus_empty_4 :
    toricProjEqualLocus bl1F1Fan (∅ : Finset bl1F1Fan.Ray)
      (insert (bl1F1Ray 4) (∅ : Finset bl1F1Fan.Ray)) = bl1F1WallEmpty_4 := by
  rw [show (∅ : Finset bl1F1Fan.Ray) = (∅ : Finset (Fin 5)).image bl1F1Ray by simp]
  exact bl1F1_wall_locus_eq (by decide) 4 fun _ _ _ ↦ by
    norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; constructor <;> intro h <;> linarith

private lemma bl1F1_wall_locus_empty_1 :
    toricProjEqualLocus bl1F1Fan (∅ : Finset bl1F1Fan.Ray)
      (insert (bl1F1Ray 1) (∅ : Finset bl1F1Fan.Ray)) = bl1F1WallEmpty_1 := by
  rw [show (∅ : Finset bl1F1Fan.Ray) = (∅ : Finset (Fin 5)).image bl1F1Ray by simp]
  exact bl1F1_wall_locus_eq (by decide) 1 fun _ _ _ ↦ by
    norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; constructor <;> intro h <;> linarith

private lemma bl1F1_wall_locus_3_1 :
    toricProjEqualLocus bl1F1Fan (({3} : Finset (Fin 5)).image bl1F1Ray)
      (insert (bl1F1Ray 1) (({3} : Finset (Fin 5)).image bl1F1Ray)) = bl1F1WallEmpty_1 :=
  bl1F1_wall_locus_eq (by decide) 1 fun _ _ _ ↦ by
    norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3]; constructor <;> intro h <;> linarith

private lemma bl1F1_wall_ssubset {p : ℝ → ℝ → ℝ → ℝ} (h331 : p 3 3 1 ≠ 0) :
    {D | ∃ a₂ a₃ a₄ : ℝ, D = bl1F1Divisor a₂ a₃ a₄ ∧
      a₃ < a₂ + a₄ ∧ a₄ < a₃ ∧ 0 < a₄ ∧ p a₂ a₃ a₄ = 0} ⊂ ampleCone bl1F1Fan := by
  refine ssubset_iff_subset_ne.mpr ⟨fun D ⟨a₂, a₃, a₄, hD, h3, h4, h0, _⟩ ↦
    hD ▸ (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mpr ⟨h3, h4, h0⟩, fun heq ↦ ?_⟩
  have hmem : bl1F1Divisor 3 3 1 ∈ ampleCone bl1F1Fan :=
    (bl1F1_mem_ampleCone_iff 3 3 1).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  rw [← heq] at hmem
  obtain ⟨a₂, a₃, a₄, hD, _, _, _, hp0⟩ := hmem
  have hinj := bl1F1Divisor_injective (a₁ := (3, 3, 1)) (a₂ := (a₂, a₃, a₄)) hD
  have h2 : (3 : ℝ) = a₂ := congrArg Prod.fst hinj
  have h3 : (3 : ℝ) = a₃ := congrArg (fun x ↦ x.2.1) hinj
  have h4 : (1 : ℝ) = a₄ := congrArg (fun x ↦ x.2.2) hinj
  rw [← h2, ← h3, ← h4] at hp0; exact h331 hp0

private lemma bl1F1_t1_witness (H : Set (PicardReal bl1F1Fan)) (Z : Finset (Fin 5)) (k : Fin 5)
    {b₂ b₃ b₄ : ℝ} (hD₀ : bl1F1Divisor b₂ b₃ b₄ ∈ H)
    (hss : H ⊂ ampleCone bl1F1Fan) (hZ : Z ∈ f1UnstableList5)
    (hne : (bl1F1ProjVec Z 3 3 1).1.ofLp (bl1F1Ray k) ≠ 0)
    (hlocus : toricProjEqualLocus bl1F1Fan (Z.image bl1F1Ray)
      (insert (bl1F1Ray k) (Z.image bl1F1Ray)) = H) :
    H.Nonempty ∧ H ⊂ ampleCone bl1F1Fan ∧
      ∃ (Z' : Finset bl1F1Fan.Ray) (ρ : bl1F1Fan.Ray),
        Z' ∈ unstableStateFinset bl1F1Fan ∧
        {ρ} ∈ unstableStateFinset bl1F1Fan ∧
        Module.finrank ℝ (toricStateSubspace bl1F1Fan (insert ρ Z')) + 1 =
          Module.finrank ℝ (toricStateSubspace bl1F1Fan Z') ∧
        H = toricProjEqualLocus bl1F1Fan Z' (insert ρ Z') :=
  ⟨⟨bl1F1Divisor b₂ b₃ b₄, hD₀⟩, hss, Z.image bl1F1Ray, bl1F1Ray k,
    (bl1F1_mem_unstableStateFinset_image_iff Z).mpr (mem_bl1F1UnstableList5_iff.mpr hZ),
    (bl1F1_mem_unstableStateFinset_image_iff ({k} : Finset (Fin 5))).mpr
      (mem_bl1F1UnstableList5_iff.mpr (by fin_cases k <;> decide)),
    bl1F1_finrank_insert_add_one hZ k 3 3 1 hne, hlocus.symm⟩

/-- Complete classification of type-one walls in `ampleCone bl1F1Fan` (`main.tex`
eq. `\ref{type_one_wall_list_blow-up_Hirz}`):
`2a₂ - a₃ = 0`, `-a₂ + 2a₃ - 2a₄ = 0`, `3a₂ - 4a₃ + 5a₄ = 0`, and `a₂ - a₄ = 0`. -/
theorem isTypeOneWall_bl1F1Fan_iff (H : Set (PicardReal bl1F1Fan)) :
    IsTypeOneWall bl1F1Fan H ↔
      H = bl1F1Wall4_1 ∨ H = bl1F1Wall0_34 ∨ H = bl1F1WallEmpty_4 ∨ H = bl1F1WallEmpty_1 := by
  rw [isTypeOneWall_def]
  constructor
  · rintro ⟨⟨D₀, hD₀⟩, hss, Z', ρ, hZ', _, _, rfl⟩
    obtain ⟨Z, hZ, rfl⟩ : ∃ Z ∈ f1UnstableList5, Z.image bl1F1Ray = Z' :=
      ⟨Z'.image bl1F1RayEquiv.symm,
        mem_bl1F1UnstableList5_iff.mp ((bl1F1_mem_unstableStateFinset_iff Z').mp hZ'),
        image_ray_symm Z'⟩
    obtain ⟨k, rfl⟩ := bl1F1RayEquiv.surjective ρ
    have hne6 : f1T1Kind Z k ≠ 6 :=
      (by decide : ∀ T ∈ f1UnstableList5, ∀ j : Fin 5, f1T1Kind T j ≠ 6) Z hZ k
    set kd := f1T1Kind Z k with hkind_eq
    have hkind : f1T1Kind Z k = kd := hkind_eq.symm
    clear_value kd
    fin_cases kd
    · exfalso
      have h0 : f1C60Z Z k 0 = 0 ∧ f1C60Z Z k 1 = 0 ∧ f1C60Z Z k 2 = 0 :=
        (by decide : ∀ T ∈ f1UnstableList5, ∀ j : Fin 5, f1T1Kind T j = 0 →
          f1C60Z T j 0 = 0 ∧ f1C60Z T j 1 = 0 ∧ f1C60Z T j 2 = 0) Z hZ k hkind
      apply hss.ne
      change toricProjEqualLocus bl1F1Fan (Z.image bl1F1Ray)
        (insert (bl1F1Ray k) (Z.image bl1F1Ray)) = ampleCone bl1F1Fan
      rw [bl1F1_toricProjEqualLocus_insert_eq hZ]
      ext D; simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨a₂, a₃, a₄, hD, h1, h2, h3, _⟩ ↦
          hD ▸ (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mpr ⟨h1, h2, h3⟩,
        fun hD ↦ by
          obtain ⟨⟨a₂, a₃, a₄⟩, rfl⟩ := bl1F1Divisor_surjective D
          obtain ⟨h1, h2, h3⟩ := (bl1F1_mem_ampleCone_iff a₂ a₃ a₄).mp hD
          exact ⟨a₂, a₃, a₄, rfl, h1, h2, h3, by simp [h0.1, h0.2.1, h0.2.2]⟩⟩
    · exfalso
      have hcs : (f1C60Z Z k 0 ≠ 0 ∨ f1C60Z Z k 1 ≠ 0 ∨ f1C60Z Z k 2 ≠ 0) ∧
          ((0 ≤ f1C60Z Z k 1 + f1C60Z Z k 2 ∧ 0 ≤ f1C60Z Z k 0 + f1C60Z Z k 1 ∧
              0 ≤ f1C60Z Z k 0) ∨
            (f1C60Z Z k 1 + f1C60Z Z k 2 ≤ 0 ∧ f1C60Z Z k 0 + f1C60Z Z k 1 ≤ 0 ∧
              f1C60Z Z k 0 ≤ 0)) :=
        (by decide : ∀ T ∈ f1UnstableList5, ∀ j : Fin 5, f1T1Kind T j = 1 →
          (f1C60Z T j 0 ≠ 0 ∨ f1C60Z T j 1 ≠ 0 ∨ f1C60Z T j 2 ≠ 0) ∧
          ((0 ≤ f1C60Z T j 1 + f1C60Z T j 2 ∧ 0 ≤ f1C60Z T j 0 + f1C60Z T j 1 ∧
              0 ≤ f1C60Z T j 0) ∨
            (f1C60Z T j 1 + f1C60Z T j 2 ≤ 0 ∧ f1C60Z T j 0 + f1C60Z T j 1 ≤ 0 ∧
              f1C60Z T j 0 ≤ 0))) Z hZ k hkind
      change D₀ ∈ toricProjEqualLocus bl1F1Fan (Z.image bl1F1Ray)
        (insert (bl1F1Ray k) (Z.image bl1F1Ray)) at hD₀
      rw [bl1F1_toricProjEqualLocus_insert_eq hZ] at hD₀
      obtain ⟨a₂, a₃, a₄, _, ha3, ha4, ha0, heq⟩ := hD₀
      have hcoord : (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray k) = 0 := by
        rw [bl1F1ProjVec_coord hZ]; linear_combination heq / 60
      rcases hcs.2 with hp | hn
      · have hpos_val : 0 < (bl1F1ProjVec Z a₂ a₃ a₄).1.ofLp (bl1F1Ray k) := by
          have hd := f1Proj_coord_decomp hZ a₂ a₃ a₄ k
          have ha1 : 0 < a₄ := ha0
          have ha2 : 0 < a₃ - a₄ := by linarith
          have ha3' : 0 < a₂ + a₄ - a₃ := by linarith
          have h1 : (0 : ℝ) ≤ (f1C60Z Z k 1 + f1C60Z Z k 2 : ℤ) := by exact_mod_cast hp.1
          have h2 : (0 : ℝ) ≤ (f1C60Z Z k 0 + f1C60Z Z k 1 : ℤ) := by exact_mod_cast hp.2.1
          have h3 : (0 : ℝ) ≤ (f1C60Z Z k 0 : ℤ) := by exact_mod_cast hp.2.2
          have hne' : f1C60Z Z k 1 + f1C60Z Z k 2 ≠ 0 ∨ f1C60Z Z k 0 + f1C60Z Z k 1 ≠ 0 ∨
              f1C60Z Z k 0 ≠ 0 := by omega
          rcases hne' with hne1 | hne2 | hne3
          · have hlt : (0 : ℝ) < (f1C60Z Z k 1 + f1C60Z Z k 2 : ℤ) :=
              by exact_mod_cast lt_of_le_of_ne hp.1 hne1.symm
            nlinarith
          · have hlt : (0 : ℝ) < (f1C60Z Z k 0 + f1C60Z Z k 1 : ℤ) :=
              by exact_mod_cast lt_of_le_of_ne hp.2.1 hne2.symm
            nlinarith
          · have hlt : (0 : ℝ) < (f1C60Z Z k 0 : ℤ) :=
              by exact_mod_cast lt_of_le_of_ne hp.2.2 hne3.symm
            nlinarith
        exact hpos_val.ne' hcoord
      · exact (f1_coord_neg_of_neg ⟨ha3, ha4, ha0⟩ hZ k hcs.1 hn).ne hcoord
    · have hZk : Z = {4} ∧ k = 1 :=
        (by decide : ∀ T ∈ f1UnstableList5, ∀ j : Fin 5, f1T1Kind T j = 2 →
          T = {4} ∧ j = 1) Z hZ k hkind
      rcases hZk with ⟨rfl, rfl⟩; exact Or.inl bl1F1_wall_locus_4_1
    · have hZk : Z = {0} ∧ (k = 3 ∨ k = 4) :=
        (by decide : ∀ T ∈ f1UnstableList5, ∀ j : Fin 5, f1T1Kind T j = 3 →
          T = {0} ∧ (j = 3 ∨ j = 4)) Z hZ k hkind
      rcases hZk with ⟨rfl, rfl | rfl⟩
      · exact Or.inr (Or.inl bl1F1_wall_locus_0_3)
      · exact Or.inr (Or.inl bl1F1_wall_locus_0_4)
    · have hZk : Z = ∅ ∧ k = 4 :=
        (by decide : ∀ T ∈ f1UnstableList5, ∀ j : Fin 5, f1T1Kind T j = 4 →
          T = ∅ ∧ j = 4) Z hZ k hkind
      rcases hZk with ⟨rfl, rfl⟩
      rw [Finset.image_empty]; exact Or.inr (Or.inr (Or.inl bl1F1_wall_locus_empty_4))
    · have hZk : (Z = ∅ ∨ Z = {3}) ∧ k = 1 :=
        (by decide : ∀ T ∈ f1UnstableList5, ∀ j : Fin 5, f1T1Kind T j = 5 →
          (T = ∅ ∨ T = {3}) ∧ j = 1) Z hZ k hkind
      rcases hZk with ⟨rfl | rfl, rfl⟩
      · rw [Finset.image_empty]; exact Or.inr (Or.inr (Or.inr bl1F1_wall_locus_empty_1))
      · exact Or.inr (Or.inr (Or.inr bl1F1_wall_locus_3_1))
    · exfalso; exact hne6 rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact bl1F1_t1_witness bl1F1Wall4_1 {4} 1
        ⟨2, 4, 3, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩
        (bl1F1_wall_ssubset (by norm_num)) (by decide)
        (by rw [bl1F1ProjVec_coord (by decide)]; norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3])
        bl1F1_wall_locus_4_1
    · exact bl1F1_t1_witness bl1F1Wall0_34 {0} 3
        ⟨4, 7, 5, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩
        (bl1F1_wall_ssubset (by norm_num)) (by decide)
        (by rw [bl1F1ProjVec_coord (by decide)]; norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3])
        bl1F1_wall_locus_0_3
    · exact bl1F1_t1_witness bl1F1WallEmpty_4 ∅ 4
        ⟨5, 5, 1, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩
        (bl1F1_wall_ssubset (by norm_num)) (by decide)
        (by rw [bl1F1ProjVec_coord (by decide)]; norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3])
        (by simpa [Finset.image_empty] using bl1F1_wall_locus_empty_4)
    · exact bl1F1_t1_witness bl1F1WallEmpty_1 ∅ 1
        ⟨2, 3, 2, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩
        (bl1F1_wall_ssubset (by norm_num)) (by decide)
        (by rw [bl1F1ProjVec_coord (by decide)]; norm_num [f1C60Z, f1C60, f1Mat5, f1Vec3])
        (by simpa [Finset.image_empty] using bl1F1_wall_locus_empty_1)

end TypeOneWalls

end Papers.arxiv_2102_02686
