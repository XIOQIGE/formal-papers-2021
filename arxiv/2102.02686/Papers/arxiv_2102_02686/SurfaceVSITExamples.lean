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

public import Papers.arxiv_2102_02686.ToricWallEquations
public import Papers.arxiv_2102_02686.SimplicialPicard

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Surface Toric VSIT Foundations: Matrix Kernel, Planar Helpers, and $\mathrm{Bl}_1(\mathbb{P}^2)$

Formalization under standard Lean axioms of Remark 6.5, shared 4-ray planar fan and
stratification helpers, and the fan setup, ample cone, cocharacter lattice, primitive collections,
and orthogonal projections of $\mathrm{Bl}_1(\mathbb{P}^2)$ (Section 5.4, lines 1335–1437) in
Chi-yu Cheng, *Variation of Stratifications From Toric GIT* (`arXiv:2102.02686v1`).
Piecewise worst 1-PS, exact walls, and the 6-region classification (Table 1) continue in
`Bl1P2Classification.lean`; the $\mathbb{P}^1 \times \mathbb{P}^1$ example (Sections 6.3–6.5) is
formalized in `P1ProdP1Example.lean`.

## Main declarations

- **Remark 6.5 (matrix kernel)**: `toricAugmentedTransposeMatrix`,
  `mem_toricAmbientStateSubspace_iff_mulVec_eq_zero`,
  `mem_toricStateSubspace_iff_mulVec_eq_zero`.
- **Shared 4-ray helpers**: `planarCyclicFan_maximal_cones_iff_fin4`,
  `planarCyclicFan_ray_le_maxCone_iff_fin4`, `isPrimitiveCollection_planarCyclicFan_fin4_iff`,
  `mem_unstableStateFinset_planarCyclicFan_fin4_iff`, `orthProj_toricStateSubspace_eq_of`,
  `eq_rAmpleStateWorstCochar_of_candidate`, `areRampleSITEquivalent_of_fin`,
  `hasTypeTwoVariation_of_fin`, `mem_rAmpleStratum_fin4_iff`, `rAmpleFinset_fin4_eq`.
- **Section 5.4 (`Bl₁(ℙ²)`)**: `bl1P2CyclicRays`, `isCyclicPlanarFanRays_bl1P2`, `bl1P2Fan`,
  `bl1P2Ray`, `bl1P2_classGroup_relations`, `bl1P2_cDiv_basis`, `bl1P2Divisor`,
  `isProjectiveToricFan_bl1P2Fan`, `mem_ampleCone_bl1P2Fan_iff`, `bl1P2_coxGroup_mem_range_iff`,
  `bl1P2_oneParam_mem_range_iff`, `bl1P2OneParamVec`, `bl1P2OneParamVec_inner`,
  `bl1P2_isPrimitiveCollection_iff`, `bl1P2_unstableStateFinset_iff`, `bl1P2VecEmpty`,
  `bl1P2VecA`, `bl1P2Vec1`, `bl1P2Vec3`, `bl1P2_proj_empty`, `bl1P2_proj_A`, `bl1P2_proj_1`,
  `bl1P2_proj_3`, `bl1P2_subspace_13_eq_bot`, `bl1P2_proj_13`.

## Source correspondence

Source: `main.tex` (`arXiv:2102.02686v1`).
- Remark 6.5 (`\label{remark_subspaces_for_worst_one_PS}` & eq. (6.3), lines 1943–1963).
- Section 5.4.1–5.4.4 (`Bl₁(ℙ²)` setup, ample cone, 1-PS projections, lines 1335–1437).

## Formalization notes

None.
-/

public section

open AlgebraicGeometry Set Topology TauCeti TauCeti.Toric
open scoped Matrix Pointwise RealInnerProductSpace TensorProduct

namespace Papers.arxiv_2102_02686

/-! ### 1. Matrix Kernel Characterization (Remark 6.5) and Planar Helpers -/

section MatrixKernelAndPlanarHelpers

/-- Augmented transpose matrix `(B_Z)^T` with `d` ray-coordinate rows and `Z` vanishing rows. -/
noncomputable def toricAugmentedTransposeMatrix {d : ℕ} (Φ : Fan (intCastVec (d := d)))
    (Z : Finset Φ.Ray) : Matrix (Fin d ⊕ Z) Φ.Ray ℝ :=
  let _ := Classical.decEq Φ.Ray
  Matrix.of fun r ρ ↦ match r with
    | Sum.inl k => (Φ.rayGenerator ρ k : ℝ)
    | Sum.inr ρ' => if ρ = ρ'.1 then 1 else 0

@[simp, grind =]
theorem toricAugmentedTransposeMatrix_inl {d : ℕ} (Φ : Fan (intCastVec (d := d)))
    (Z : Finset Φ.Ray) (k : Fin d) (ρ : Φ.Ray) :
    toricAugmentedTransposeMatrix Φ Z (Sum.inl k) ρ = (Φ.rayGenerator ρ k : ℝ) := by
  delta toricAugmentedTransposeMatrix; rfl

@[simp, grind =]
theorem toricAugmentedTransposeMatrix_inr {d : ℕ} (Φ : Fan (intCastVec (d := d)))
    (Z : Finset Φ.Ray) (ρ' : Z) (ρ : Φ.Ray) [Decidable (ρ = ρ'.1)] :
    toricAugmentedTransposeMatrix Φ Z (Sum.inr ρ') ρ = if ρ = ρ'.1 then 1 else 0 := by
  delta toricAugmentedTransposeMatrix; dsimp only [Matrix.of_apply]
  split_ifs <;> simp_all

/-- Characterization of the kernel of `rayRelationReal Φ` via ray-generator coordinates. -/
theorem rayRelationReal_eq_zero_iff_sum {d : ℕ} (Φ : Fan (intCastVec (d := d)))
    [Fintype Φ.Ray] (x : Φ.Ray →₀ ℝ) :
    rayRelationReal Φ x = 0 ↔ ∀ k : Fin d, ∑ ρ : Φ.Ray, x ρ * (Φ.rayGenerator ρ k : ℝ) = 0 := by
  let bZ := Pi.basisFun ℤ (Fin d)
  let bR := (TensorProduct.isBaseChange ℤ (Fin d → ℤ) ℝ).basis bZ
  have hx : x = ∑ ρ : Φ.Ray, Finsupp.single ρ (x ρ) := by ext ν; simp
  have hrr : rayRelationReal Φ x = ∑ ρ : Φ.Ray, (x ρ) ⊗ₜ[ℤ] Φ.rayGenerator ρ := by
    conv_lhs => rw [hx, map_sum]
    exact Finset.sum_congr rfl fun ρ _ ↦ rayRelationReal_single Φ ρ (x ρ)
  have hcoord (k : Fin d) (y : ℝ ⊗[ℤ] (Fin d → ℤ)) :
      bR.coord k y = LinearMap.liftBaseChange ℝ
        ((Algebra.ofId ℤ ℝ).toLinearMap.comp (LinearMap.proj k)) y := by
    refine LinearMap.congr_fun (bR.ext fun j ↦ ?_) y
    have hbj : bR j = (1 : ℝ) ⊗ₜ[ℤ] Pi.single j (1 : ℤ) := by
      simpa [bR, bZ] using (TensorProduct.isBaseChange ℤ (Fin d → ℤ) ℝ).basis_apply bZ j
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, hbj, LinearMap.liftBaseChange_tmul]
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  constructor
  · intro h0 k
    have hk := congrArg (bR.coord k) h0
    rw [map_zero, hrr, map_sum] at hk
    simp_rw [hcoord] at hk
    simpa [LinearMap.liftBaseChange_tmul, eq_comm] using hk
  · intro hk
    refine bR.ext_elem fun k ↦ ?_
    rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply, hcoord, hrr, map_sum]
    simpa [LinearMap.liftBaseChange_tmul, eq_comm] using hk k

/-- **Remark 6.5 (`\label{remark_subspaces_for_worst_one_PS}` & §6.3 eq. (6.3))**:
`toricAmbientStateSubspace Φ Z` is precisely the right kernel of `(B_Z)^T`. -/
theorem mem_toricAmbientStateSubspace_iff_mulVec_eq_zero {d : ℕ} (Φ : Fan (intCastVec (d := d)))
    [Fintype Φ.Ray] (Z : Finset Φ.Ray) (u : EuclideanSpace ℝ Φ.Ray) :
    u ∈ toricAmbientStateSubspace Φ Z ↔
      (toricAugmentedTransposeMatrix Φ Z) *ᵥ u.ofLp = 0 := by
  classical
  rw [mem_toricAmbientStateSubspace_iff, rayRelationReal_eq_zero_iff_sum]
  constructor
  · rintro ⟨hrel, hZ⟩
    ext r; rcases r with k | ⟨ρ', hρ'⟩
    · simp only [Matrix.mulVec, dotProduct, toricAugmentedTransposeMatrix_inl, Pi.zero_apply]
      simpa [mul_comm] using hrel k
    · rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine (Finset.sum_eq_single ρ' (fun ρ _ hne ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
      · simp [toricAugmentedTransposeMatrix_inr, hne]
      · simp [toricAugmentedTransposeMatrix_inr, hZ ρ' hρ']
  · intro hmul
    refine ⟨fun k ↦ ?_, fun ρ' hρ' ↦ ?_⟩
    · have hk := congrFun hmul (Sum.inl k)
      simp only [Matrix.mulVec, dotProduct, toricAugmentedTransposeMatrix_inl, Pi.zero_apply] at hk
      simpa [mul_comm] using hk
    · have hρ := congrFun hmul (Sum.inr ⟨ρ', hρ'⟩)
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hρ
      have hsingle : ∑ ρ : Φ.Ray,
          toricAugmentedTransposeMatrix Φ Z (Sum.inr ⟨ρ', hρ'⟩) ρ * u.ofLp ρ = u.ofLp ρ' :=
        (Finset.sum_eq_single ρ' (fun ρ _ hne ↦ by simp [toricAugmentedTransposeMatrix_inr, hne])
          (fun h ↦ (h (Finset.mem_univ _)).elim)).trans
          (by simp [toricAugmentedTransposeMatrix_inr])
      rwa [hsingle] at hρ

/-- Cocharacter-subspace `W_Z` right-kernel characterization `((B_Z)^T) *ᵥ v = 0`. -/
theorem mem_toricStateSubspace_iff_mulVec_eq_zero {d : ℕ} (Φ : Fan (intCastVec (d := d)))
    [Fintype Φ.Ray] (Z : Finset Φ.Ray) (v : OneParamEuclidean Φ) :
    v ∈ toricStateSubspace Φ Z ↔
      (toricAugmentedTransposeMatrix Φ Z) *ᵥ v.1.ofLp = 0 := by
  rw [← mem_toricAmbientStateSubspace_iff_mulVec_eq_zero, ← remark_subspaces_for_worst_one_PS]
  exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, hwe⟩ ↦ Subtype.ext hwe ▸ hw⟩

/-! #### Shared Planar-Fan, Projection, and Stratification Helpers -/

/-- Primitivity witness when a planar integer vector has coordinate `1`. -/
theorem isPrim1 {v : Fin 2 → ℤ} (k : Fin 2) (hk : v k = 1) : IsPrimitive v :=
  isPrimitive_def.2 ⟨LinearMap.proj k, hk⟩

/-- Primitivity witness when a planar integer vector has coordinate `-1`. -/
theorem isPrimNeg1 {v : Fin 2 → ℤ} (k : Fin 2) (hk : v k = -1) : IsPrimitive v :=
  isPrimitive_def.2 ⟨-LinearMap.proj k, by simp [hk]⟩

/-- Membership criterion for a planar two-ray cone with positive determinant. -/
theorem mem_cone_pos {u v : Fin 2 → ℤ} {x : Fin 2 → ℝ} (hdet : 0 < finTwoDet u v)
    (h1 : 0 ≤ (u 0 : ℝ) * x 1 - (u 1 : ℝ) * x 0)
    (h2 : 0 ≤ x 0 * (v 1 : ℝ) - x 1 * (v 0 : ℝ)) :
    x ∈ planarTwoRayCone (intCastVec u) (intCastVec v) :=
  (mem_planarTwoRayCone_iff_det (by rw [finTwoDet_intCastVec]; exact_mod_cast hdet)).2 ⟨h1, h2⟩

/-- Disjointness of two maximal planar cones separated by a covector `w`. -/
theorem maxCone_disj {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {i j : Fin c} (w : Fin 2 → ℤ)
    (h1 : finTwoDet w (r i) < 0) (h2 : finTwoDet w (r (cyclicNext i)) < 0)
    (h3 : 0 ≤ finTwoDet w (r j)) (h4 : 0 ≤ finTwoDet w (r (cyclicNext j))) :
    planarCyclicMaxCone r i ⊓ planarCyclicMaxCone r j = ⊥ :=
  planarTwoRayCone_inf_eq_bot_of_separating w h1.le h2.le h3 h4 (Or.inl ⟨h1, h2⟩)

/-- `cyclicNext 0 = 1` on `Fin 4`. -/
theorem cyclicNext_fin4_zero : cyclicNext (0 : Fin 4) = 1 :=
  Fin.ext (by simp [cyclicNext_val])

/-- `cyclicNext 1 = 2` on `Fin 4`. -/
theorem cyclicNext_fin4_one : cyclicNext (1 : Fin 4) = 2 :=
  Fin.ext (by simp [cyclicNext_val])

/-- `cyclicNext 2 = 3` on `Fin 4`. -/
theorem cyclicNext_fin4_two : cyclicNext (2 : Fin 4) = 3 :=
  Fin.ext (by simp [cyclicNext_val])

/-- `cyclicNext 3 = 0` on `Fin 4`. -/
theorem cyclicNext_fin4_three : cyclicNext (3 : Fin 4) = 0 :=
  Fin.ext (by simp [cyclicNext_val])

/-- Inclusion between maximal cones of a 4-ray cyclic planar fan forces equality of indices. -/
theorem planarCyclicMaxCone_eq_of_le_fin4 {r : Fin 4 → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) {k j : Fin 4}
    (hle : planarCyclicMaxCone r k ≤ planarCyclicMaxCone r j) : k = j := by
  by_contra hkj
  have h1 : intCastVec (r k) ∈ planarCyclicMaxCone r j :=
    hle (by rw [planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp))
  have h2 : intCastVec (r (cyclicNext k)) ∈ planarCyclicMaxCone r j :=
    hle (by rw [planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp))
  have hk_eq : k = cyclicNext j := by by_contra hkn; exact h.notMem_cone_of_ne hkj hkn h1
  have hcc : cyclicNext (cyclicNext j) ≠ j := by fin_cases j <;> decide
  exact h.notMem_cone_of_ne (hk_eq ▸ hcc) (hk_eq ▸ cyclicNext_ne_self (by decide) k) h2

/-- Maximal cones of a 4-ray cyclic planar fan are precisely the four sectors
`planarCyclicMaxCone r k`. -/
theorem planarCyclicFan_maximal_cones_iff_fin4 {r : Fin 4 → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) {σ : PointedCone ℝ (Fin 2 → ℝ)} :
    Maximal (· ∈ (planarCyclicFan h).cones) σ ↔ ∃ k : Fin 4, σ = planarCyclicMaxCone r k := by
  refine ⟨fun hσ ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ ⟨planarCyclicMaxCone_mem_planarCyclicFan h k,
    fun τ hτ hle ↦ ?_⟩⟩
  · rcases (mem_planarCyclicFan_cones_iff_cases h).mp hσ.prop with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hne : (⊥ : PointedCone ℝ (Fin 2 → ℝ)) ≠ planarCyclicMaxCone r 0 := fun heq ↦
        (h.isPrimitive 0).ne_zero <| (isIntegralLattice_intCastVec 2).injective <| by
          simpa using
            (heq ▸ by rw [planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp) :
              intCastVec (r 0) ∈ (⊥ : PointedCone ℝ (Fin 2 → ℝ)))
      exact (hne (hσ.eq_of_ge (planarCyclicMaxCone_mem_planarCyclicFan h 0) bot_le).symm).elim
    · exact ⟨k, (hσ.eq_of_ge (planarCyclicMaxCone_mem_planarCyclicFan h k)
        (by rw [planarCyclicMaxCone_def]; exact Submodule.span_mono (by simp))).symm⟩
    · exact ⟨k, rfl⟩
  · rcases (mem_planarCyclicFan_cones_iff_cases h).mp hτ with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ((h.isPrimitive k).ne_zero <| (isIntegralLattice_intCastVec 2).injective <| by
        simpa using
          (hle (by rw [planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp)) :
            intCastVec (r k) ∈ (⊥ : PointedCone ℝ (Fin 2 → ℝ)))).elim
    · exfalso
      obtain ⟨a, ha⟩ := (Submodule.mem_span_singleton (R := Nonneg ℝ)).mp
        (hle (by rw [planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp)) :
          intCastVec (r k) ∈ PointedCone.hull ℝ {intCastVec (r j)})
      obtain ⟨b, hb⟩ := (Submodule.mem_span_singleton (R := Nonneg ℝ)).mp
        (hle (by rw [planarCyclicMaxCone_def]; exact PointedCone.subset_hull (by simp)) :
          intCastVec (r (cyclicNext k)) ∈ PointedCone.hull ℝ {intCastVec (r j)})
      have hdet0 : finTwoDet (intCastVec (r k)) (intCastVec (r (cyclicNext k))) = 0 := by
        rw [← ha, ← hb, finTwoDet_apply]
        change (a : ℝ) * intCastVec (r j) 0 * ((b : ℝ) * intCastVec (r j) 1) -
          (a : ℝ) * intCastVec (r j) 1 * ((b : ℝ) * intCastVec (r j) 0) = 0; ring
      have hpos : (0 : ℝ) < ((finTwoDet (r k) (r (cyclicNext k)) : ℤ) : ℝ) := by
        exact_mod_cast h.det_pos k
      simp [finTwoDet_apply, intCastVec_def] at hdet0 hpos; linarith
    · rw [planarCyclicMaxCone_eq_of_le_fin4 h hle]

/-- Ray containment in a maximal sector of a 4-ray cyclic planar fan. -/
theorem planarCyclicFan_ray_le_maxCone_iff_fin4 {r : Fin 4 → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (j k : Fin 4) :
    (planarCyclicFanRayEquiv h j).toCone.1 ≤ planarCyclicMaxCone r k ↔
      j = k ∨ j = cyclicNext k :=
  ⟨fun hle ↦ by
    by_contra hne; push Not at hne
    exact h.notMem_cone_of_ne hne.1 hne.2 <| hle <| by
      rw [toCone_planarCyclicFanRayEquiv]; exact PointedCone.subset_hull (Set.mem_singleton _),
   fun hjk ↦ by
    rcases hjk with rfl | rfl <;>
      · rw [toCone_planarCyclicFanRayEquiv, planarCyclicMaxCone_def]
        exact Submodule.span_mono (by simp)⟩

/-- Primitive collections of a 4-ray cyclic planar fan are `{0, 2}` and `{1, 3}`. -/
theorem isPrimitiveCollection_planarCyclicFan_fin4_iff {r : Fin 4 → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) [DecidableEq (planarCyclicFan h).Ray]
    (C : Finset (planarCyclicFan h).Ray) :
    (planarCyclicFan h).IsPrimitiveCollection C ↔
      C = {planarCyclicFanRayEquiv h 0, planarCyclicFanRayEquiv h 2} ∨
      C = {planarCyclicFanRayEquiv h 1, planarCyclicFanRayEquiv h 3} := by
  let e := planarCyclicFanRayEquiv h
  have hcone_iff (S : Finset (planarCyclicFan h).Ray) :
      (∃ σ ∈ (planarCyclicFan h).cones, ∀ ρ ∈ S, ρ.toCone.1 ≤ σ) ↔
        ∃ k : Fin 4, ∀ ρ ∈ S, ρ.toCone.1 ≤ planarCyclicMaxCone r k :=
    ⟨fun ⟨σ, hσ, hS⟩ ↦ let ⟨k, hk⟩ := (mem_planarCyclicFan_cones h).mp hσ;
      ⟨k, fun ρ hρ ↦ (hS ρ hρ).trans hk.le⟩,
     fun ⟨k, hk⟩ ↦ ⟨planarCyclicMaxCone r k, planarCyclicMaxCone_mem_planarCyclicFan h k, hk⟩⟩
  have hpair_not {a b : Fin 4} (hab : (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3)) :
      ¬ ∃ k : Fin 4, ∀ ρ ∈ ({e a, e b} : Finset (planarCyclicFan h).Ray),
        ρ.toCone.1 ≤ planarCyclicMaxCone r k := by
    rintro ⟨k, hk⟩
    have ha := (planarCyclicFan_ray_le_maxCone_iff_fin4 h a k).mp
      (hk _ (Finset.mem_insert_self _ _))
    have hb := (planarCyclicFan_ray_le_maxCone_iff_fin4 h b k).mp
      (hk _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases k <;>
      simp [cyclicNext_fin4_zero, cyclicNext_fin4_one, cyclicNext_fin4_two,
        cyclicNext_fin4_three] at ha hb
  have hle_cone_of_not (S : Finset (planarCyclicFan h).Ray)
      (h02 : ¬ ({e 0, e 2} ⊆ S)) (h13 : ¬ ({e 1, e 3} ⊆ S)) :
      ∃ k : Fin 4, ∀ ρ ∈ S, ρ.toCone.1 ≤ planarCyclicMaxCone r k := by
    have h02' : ¬ (e 0 ∈ S ∧ e 2 ∈ S) := fun ⟨a, b⟩ ↦
      h02 (Finset.insert_subset_iff.mpr ⟨a, Finset.singleton_subset_iff.mpr b⟩)
    have h13' : ¬ (e 1 ∈ S ∧ e 3 ∈ S) := fun ⟨a, b⟩ ↦
      h13 (Finset.insert_subset_iff.mpr ⟨a, Finset.singleton_subset_iff.mpr b⟩)
    let k0 : Fin 4 := if e 0 ∈ S then 0 else 2
    let k1 : Fin 4 := if e 1 ∈ S then 1 else 3
    have hm : ∃ m : Fin 4, (k0 = m ∨ k0 = cyclicNext m) ∧ (k1 = m ∨ k1 = cyclicNext m) := by
      dsimp only [k0, k1]; split_ifs
      · exact ⟨0, Or.inl rfl, Or.inr cyclicNext_fin4_zero.symm⟩
      · exact ⟨3, Or.inr cyclicNext_fin4_three.symm, Or.inl rfl⟩
      · exact ⟨1, Or.inr cyclicNext_fin4_one.symm, Or.inl rfl⟩
      · exact ⟨2, Or.inl rfl, Or.inr cyclicNext_fin4_two.symm⟩
    obtain ⟨m, hm0, hm1⟩ := hm
    refine ⟨m, fun ρ hρ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective ρ
    rw [planarCyclicFan_ray_le_maxCone_iff_fin4]
    fin_cases i
    · change e 0 ∈ S at hρ
      change (0 : Fin 4) = m ∨ (0 : Fin 4) = cyclicNext m
      rwa [show (0 : Fin 4) = k0 from (ite_eq_left_iff.mpr fun h0 ↦ absurd hρ h0).symm]
    · change e 1 ∈ S at hρ
      change (1 : Fin 4) = m ∨ (1 : Fin 4) = cyclicNext m
      rwa [show (1 : Fin 4) = k1 from (ite_eq_left_iff.mpr fun h1 ↦ absurd hρ h1).symm]
    · change e 2 ∈ S at hρ
      change (2 : Fin 4) = m ∨ (2 : Fin 4) = cyclicNext m
      have h0n : e 0 ∉ S := fun h0 ↦ h02' ⟨h0, hρ⟩
      rwa [show (2 : Fin 4) = k0 from (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h0n).symm]
    · change e 3 ∈ S at hρ
      change (3 : Fin 4) = m ∨ (3 : Fin 4) = cyclicNext m
      have h1n : e 1 ∉ S := fun h1 ↦ h13' ⟨h1, hρ⟩
      rwa [show (3 : Fin 4) = k1 from (ite_eq_right_iff.mpr fun h1 ↦ absurd h1 h1n).symm]
  rw [(planarCyclicFan h).isPrimitiveCollection_def]
  simp_rw [hcone_iff]
  constructor
  · rintro ⟨hnot, hprop⟩
    have hsub : {e 0, e 2} ⊆ C ∨ {e 1, e 3} ⊆ C := by
      by_contra hnone; push Not at hnone; exact hnot (hle_cone_of_not C hnone.1 hnone.2)
    rcases hsub with h02 | h13
    · left; by_contra hne
      exact hpair_not (Or.inl ⟨rfl, rfl⟩) (hprop _ (lt_of_le_of_ne h02 (Ne.symm hne)))
    · right; by_contra hne
      exact hpair_not (Or.inr ⟨rfl, rfl⟩) (hprop _ (lt_of_le_of_ne h13 (Ne.symm hne)))
  · rintro (rfl | rfl)
    · refine ⟨hpair_not (Or.inl ⟨rfl, rfl⟩), fun Q hQ ↦
        hle_cone_of_not Q (fun hsub ↦ (hQ.not_ge hsub).elim) fun hsub ↦ ?_⟩
      have h1 := hQ.subset (hsub (Finset.mem_insert_self _ _))
      simp only [Finset.mem_insert, Finset.mem_singleton, e.injective.eq_iff, e] at h1; omega
    · refine ⟨hpair_not (Or.inr ⟨rfl, rfl⟩), fun Q hQ ↦
        hle_cone_of_not Q (fun hsub ↦ ?_) (fun hsub ↦ (hQ.not_ge hsub).elim)⟩
      have h0 := hQ.subset (hsub (Finset.mem_insert_self _ _))
      simp only [Finset.mem_insert, Finset.mem_singleton, e.injective.eq_iff, e] at h0; omega

/-- Case split on subsets of a two-element `Finset`. -/
theorem finset_subset_pair_cases {α : Type*} [DecidableEq α] {a b : α} {S : Finset α}
    (hS : S ⊆ {a, b}) : S = ∅ ∨ S = {a} ∨ S = {b} ∨ S = {a, b} := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · exact Or.inr (Or.inr (Or.inr (Finset.Subset.antisymm hS fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun he ↦ he ▸ ha)
        fun hx' ↦ Finset.mem_singleton.mp hx' ▸ hb)))
  · exact Or.inr (Or.inl (Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun x hx ↦
      (Finset.mem_insert.mp (hS hx)).resolve_right
        fun hx' ↦ hb (Finset.mem_singleton.mp hx' ▸ hx)⟩))
  · exact Or.inr (Or.inr (Or.inl (Finset.eq_singleton_iff_unique_mem.mpr ⟨hb, fun x hx ↦
      (Finset.mem_insert.mp (hS hx)).elim (fun he ↦ (ha (he ▸ hx)).elim)
        Finset.mem_singleton.mp⟩)))
  · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      (Finset.mem_insert.mp (hS hx)).elim (fun he ↦ ha (he ▸ hx))
        fun hx' ↦ hb (Finset.mem_singleton.mp hx' ▸ hx))

/-- Unstable states of a 4-ray cyclic planar fan. -/
theorem mem_unstableStateFinset_planarCyclicFan_fin4_iff {r : Fin 4 → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) (S : Finset (planarCyclicFan h).Ray) :
    S ∈ unstableStateFinset (planarCyclicFan h) ↔
      S = ∅ ∨ S = {planarCyclicFanRayEquiv h 0} ∨ S = {planarCyclicFanRayEquiv h 2} ∨
        S = {planarCyclicFanRayEquiv h 0, planarCyclicFanRayEquiv h 2} ∨
        S = {planarCyclicFanRayEquiv h 1} ∨ S = {planarCyclicFanRayEquiv h 3} ∨
        S = {planarCyclicFanRayEquiv h 1, planarCyclicFanRayEquiv h 3} := by
  classical
  let e := planarCyclicFanRayEquiv h
  rw [mem_unstableStateFinset_iff]; simp_rw [isPrimitiveCollection_planarCyclicFan_fin4_iff h]
  constructor
  · rintro ⟨C, hC | hC, hdisj⟩
    · rw [hC] at hdisj
      have hsub : S ⊆ {e 1, e 3} := fun ρ hρ ↦ by
        obtain ⟨i, rfl⟩ := e.surjective ρ
        have hnd := Finset.disjoint_left.mp hdisj hρ
        fin_cases i
        · exact (hnd (Finset.mem_insert_self _ _)).elim
        · exact Finset.mem_insert_self _ _
        · exact (hnd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases finset_subset_pair_cases hsub with rfl | rfl | rfl | rfl <;> tauto
    · rw [hC] at hdisj
      have hsub : S ⊆ {e 0, e 2} := fun ρ hρ ↦ by
        obtain ⟨i, rfl⟩ := e.surjective ρ
        have hnd := Finset.disjoint_left.mp hdisj hρ
        fin_cases i
        · exact Finset.mem_insert_self _ _
        · exact (hnd (Finset.mem_insert_self _ _)).elim
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact (hnd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
      rcases finset_subset_pair_cases hsub with rfl | rfl | rfl | rfl <;> tauto
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨{e 0, e 2}, Or.inl rfl, Finset.disjoint_empty_left _⟩
    · exact ⟨{e 1, e 3}, Or.inr rfl,
        Finset.disjoint_singleton_left.mpr (by simp [e, e.injective.eq_iff])⟩
    · exact ⟨{e 1, e 3}, Or.inr rfl,
        Finset.disjoint_singleton_left.mpr (by simp [e, e.injective.eq_iff])⟩
    · exact ⟨{e 1, e 3}, Or.inr rfl, Finset.disjoint_left.mpr fun ρ hρ ↦ by
        rcases Finset.mem_insert.mp hρ with rfl | hρ'
        · simp [e, e.injective.eq_iff]
        · rw [Finset.mem_singleton.mp hρ']; simp [e, e.injective.eq_iff]⟩
    · exact ⟨{e 0, e 2}, Or.inl rfl,
        Finset.disjoint_singleton_left.mpr (by simp [e, e.injective.eq_iff])⟩
    · exact ⟨{e 0, e 2}, Or.inl rfl,
        Finset.disjoint_singleton_left.mpr (by simp [e, e.injective.eq_iff])⟩
    · exact ⟨{e 0, e 2}, Or.inl rfl, Finset.disjoint_left.mpr fun ρ hρ ↦ by
        rcases Finset.mem_insert.mp hρ with rfl | hρ'
        · simp [e, e.injective.eq_iff]
        · rw [Finset.mem_singleton.mp hρ']; simp [e, e.injective.eq_iff]⟩

/-- Characterization of `orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D)` by membership
and orthogonality to `toricStateSubspace Φ Z`. -/
theorem orthProj_toricStateSubspace_eq_of {d : ℕ} {Φ : Fan (intCastVec (d := d))}
    {Z : Finset Φ.Ray} {D : PicardReal Φ} {a : Φ.Ray → ℝ}
    (hD : let _ := Fintype.ofFinite Φ.Ray
      picardToClassReal Φ D = ∑ ρ : Φ.Ray, a ρ • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ρ))
    {w : OneParamEuclidean Φ} (hwZ : w ∈ toricStateSubspace Φ Z)
    (horth : let _ := Fintype.ofFinite Φ.Ray
      ∀ u ∈ toricStateSubspace Φ Z, ∑ ρ : Φ.Ray, (a ρ - w.1.ofLp ρ) * u.1.ofLp ρ = 0) :
    orthProj (toricStateSubspace Φ Z) (picardRieszDual Φ D) = w := by
  let _ := Fintype.ofFinite Φ.Ray
  symm; rw [eq_orthProj_iff]; refine ⟨hwZ, fun u hu ↦ ?_⟩
  rw [inner_sub_left, inner_picardRieszDual_left, picardRealFunctional_apply, hD, map_sum,
    LinearMap.sum_apply, oneParamEuclidean_inner_eq_sum]
  have hL : (∑ ρ : Φ.Ray, classRealFunctional Φ
      (a ρ • ((1 : ℝ) ⊗ₜ[ℤ] Φ.coxRayWeight ρ)) u) = ∑ ρ : Φ.Ray, a ρ * u.1.ofLp ρ :=
    Finset.sum_congr rfl fun ρ _ ↦ by
      rw [map_smul, LinearMap.smul_apply, classRealFunctional_coxRayWeight_apply, smul_eq_mul]
  rw [hL, ← Finset.sum_sub_distrib]; simp_rw [← sub_mul]; exact horth u hu

/-- Identifying `rAmpleStateWorstCochar` via the unique norm-maximizing candidate. -/
theorem eq_rAmpleStateWorstCochar_of_candidate {N V : Type*} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D : PicardReal Φ} (hD : D ∈ ampleCone Φ) {S : Finset Φ.Ray}
    (hS : S ∈ unstableStateFinset Φ) {v₀ : OneParamEuclidean Φ}
    (hv₀ : v₀ ∈ toricCandidateFinset Φ D S)
    (hmax : ∀ v' ∈ toricCandidateFinset Φ D S, ‖v'‖ ≤ ‖v₀‖) :
    rAmpleStateWorstCochar Φ hproj D hD hS = v₀ := by
  have hxS := stateIndicator_mem_coxIrrelevantLocus_iff.mpr hS
  have hwc :=
    rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hxS hS (pointState_stateIndicator S)
  have hcand : toricPointCandidateFinset Φ D (stateIndicator S) = toricCandidateFinset Φ D S := by
    rw [toricPointCandidateFinset_def, pointState_stateIndicator]
  have hmem : rAmpleWorstCochar Φ hproj D hD hxS ∈ toricCandidateFinset Φ D S := by
    rw [hwc]; exact rAmpleStateWorstCochar_mem_toricCandidateFinset (Φ := Φ) hproj hD hS
  have hkempf := (kempf_ext_to_R_ample hproj hD hxS).2.2.2.2.2.1 v₀ (hcand ▸ hv₀)
  by_contra hne; exact (hkempf fun heq ↦ hne (heq.trans hwc).symm).not_ge (hmax _ hmem)

/-- Equivalence `Fin m ≃ rAmpleFinset Φ hproj D hD` induced by an injective enumeration. -/
noncomputable def rAmpleFinsetEquivFin {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ}
    (hD : D ∈ ampleCone Φ) {m : ℕ} (f : Fin m → OneParamEuclidean Φ)
    (hinj : Function.Injective f) (hmem : ∀ k, f k ∈ rAmpleFinset Φ hproj D hD)
    (hcov : ∀ v ∈ rAmpleFinset Φ hproj D hD, ∃ k, f k = v) :
    Fin m ≃ rAmpleFinset Φ hproj D hD :=
  Equiv.ofBijective (fun k ↦ ⟨f k, hmem k⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun ⟨v, hv⟩ ↦ let ⟨k, hk⟩ := hcov v hv; ⟨k, Subtype.ext hk⟩⟩

@[simp, grind =]
theorem coe_rAmpleFinsetEquivFin {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ : Fan i} (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ}
    (hD : D ∈ ampleCone Φ) {m : ℕ} (f : Fin m → OneParamEuclidean Φ)
    (hinj : Function.Injective f) (hmem : ∀ k, f k ∈ rAmpleFinset Φ hproj D hD)
    (hcov : ∀ v ∈ rAmpleFinset Φ hproj D hD, ∃ k, f k = v) (k : Fin m) :
    (rAmpleFinsetEquivFin hproj hD f hinj hmem hcov k : OneParamEuclidean Φ) = f k := by
  rw [rAmpleFinsetEquivFin]; rfl

/-- Stratum-preservation lemma for finite enumerations of `rAmpleFinset`. -/
theorem optionEquiv_stratum_pres {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D₁ D₂ : PicardReal Φ} (hD₁ : D₁ ∈ ampleCone Φ) (hD₂ : D₂ ∈ ampleCone Φ) {m : ℕ}
    (f₁ f₂ : Fin m → OneParamEuclidean Φ)
    (e₁ : Fin m ≃ rAmpleFinset Φ hproj D₁ hD₁) (e₂ : Fin m ≃ rAmpleFinset Φ hproj D₂ hD₂)
    (he₁ : ∀ k, (e₁ k : OneParamEuclidean Φ) = f₁ k)
    (he₂ : ∀ k, (e₂ k : OneParamEuclidean Φ) = f₂ k)
    (hstr : ∀ k, rAmpleStratum Φ hproj D₁ hD₁ (f₁ k) = rAmpleStratum Φ hproj D₂ hD₂ (f₂ k))
    (a : Option (rAmpleFinset Φ hproj D₁ hD₁)) :
    let _ : TopologicalSpace (Φ.Ray → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray
    (rAmpleHesselinkStratification Φ hproj D₂ hD₂).stratum ((e₁.symm.trans e₂).optionCongr a) =
      (rAmpleHesselinkStratification Φ hproj D₁ hD₁).stratum a := by
  let _ : TopologicalSpace (Φ.Ray → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray
  rcases a with _ | v
  · have hnone : (e₁.symm.trans e₂).optionCongr none = none := rfl
    rw [hnone, rAmpleHesselinkStratification_stratum_none,
      rAmpleHesselinkStratification_stratum_none]
  · obtain ⟨k, rfl⟩ := e₁.surjective v
    have hs : (e₁.symm.trans e₂).optionCongr (some (e₁ k)) = some (e₂ k) := by
      change Option.map (e₁.symm.trans e₂) (some (e₁ k)) = some (e₂ k); simp
    rw [hs, rAmpleHesselinkStratification_stratum_some, rAmpleHesselinkStratification_stratum_some]
    simp_rw [he₁, he₂]; exact (hstr k).symm

/-- Criterion for `AreRampleSITEquivalent` via matching finite enumerations of strata. -/
theorem areRampleSITEquivalent_of_fin {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D₁ D₂ : PicardReal Φ} (hD₁ : D₁ ∈ ampleCone Φ) (hD₂ : D₂ ∈ ampleCone Φ) {m : ℕ}
    (f₁ f₂ : Fin m → OneParamEuclidean Φ)
    (e₁ : Fin m ≃ rAmpleFinset Φ hproj D₁ hD₁) (e₂ : Fin m ≃ rAmpleFinset Φ hproj D₂ hD₂)
    (he₁ : ∀ k, (e₁ k : OneParamEuclidean Φ) = f₁ k)
    (he₂ : ∀ k, (e₂ k : OneParamEuclidean Φ) = f₂ k)
    (hstr : ∀ k, rAmpleStratum Φ hproj D₁ hD₁ (f₁ k) = rAmpleStratum Φ hproj D₂ hD₂ (f₂ k))
    (hord : ∀ j k, ‖f₂ j‖ < ‖f₂ k‖ ↔ ‖f₁ j‖ < ‖f₁ k‖) :
    AreRampleSITEquivalent Φ hproj hD₁ hD₂ := by
  let _ : TopologicalSpace (Φ.Ray → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray
  rw [areRampleSITEquivalent_iff]
  let Ψ := (e₁.symm.trans e₂).optionCongr
  have hΨs (k : Fin m) : Ψ (some (e₁ k)) = some (e₂ k) := by
    change Option.map (e₁.symm.trans e₂) (some (e₁ k)) = some (e₂ k); simp
  refine ⟨Ψ, optionEquiv_stratum_pres hproj hD₁ hD₂ f₁ f₂ e₁ e₂ he₁ he₂ hstr, fun a a' ↦ ?_⟩
  rcases a with _ | v <;> rcases a' with _ | v'
  · rw [show Ψ none = none from rfl, rAmpleHesselinkStratification_lt_apply,
      rAmpleHesselinkStratification_lt_apply, rAmpleStrataLt_none, rAmpleStrataLt_none]
  · obtain ⟨j, rfl⟩ := e₁.surjective v'
    rw [show Ψ none = none from rfl, hΨs j, rAmpleHesselinkStratification_lt_apply,
      rAmpleHesselinkStratification_lt_apply, rAmpleStrataLt_none, rAmpleStrataLt_none]
  · obtain ⟨k, rfl⟩ := e₁.surjective v
    rw [show Ψ none = none from rfl, hΨs k, rAmpleHesselinkStratification_lt_apply,
      rAmpleHesselinkStratification_lt_apply, rAmpleStrataLt_none_some, rAmpleStrataLt_none_some]
  · obtain ⟨k, rfl⟩ := e₁.surjective v; obtain ⟨j, rfl⟩ := e₁.surjective v'
    rw [hΨs k, hΨs j, rAmpleHesselinkStratification_lt_apply,
      rAmpleHesselinkStratification_lt_apply, rAmpleStrataLt_some_some, rAmpleStrataLt_some_some]
    simp_rw [he₁, he₂]; exact hord j k

/-- Criterion for `Stratification.HasTypeTwoVariation` via matching finite enumerations with an
order reversal. -/
theorem hasTypeTwoVariation_of_fin {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ : Fan i} (hproj : IsProjectiveToricFan Φ)
    {D₁ D₂ : PicardReal Φ} (hD₁ : D₁ ∈ ampleCone Φ) (hD₂ : D₂ ∈ ampleCone Φ) {m : ℕ}
    (f₁ f₂ : Fin m → OneParamEuclidean Φ)
    (e₁ : Fin m ≃ rAmpleFinset Φ hproj D₁ hD₁) (e₂ : Fin m ≃ rAmpleFinset Φ hproj D₂ hD₂)
    (he₁ : ∀ k, (e₁ k : OneParamEuclidean Φ) = f₁ k)
    (he₂ : ∀ k, (e₂ k : OneParamEuclidean Φ) = f₂ k)
    (hstr : ∀ k, rAmpleStratum Φ hproj D₁ hD₁ (f₁ k) = rAmpleStratum Φ hproj D₂ hD₂ (f₂ k))
    (hne_ss : ((coxIrrelevantLocus Φ)ᶜ).Nonempty)
    (hne_un : ∀ k, (rAmpleStratum Φ hproj D₁ hD₁ (f₁ k)).Nonempty)
    (hdiff : ∃ j k, ¬ (‖f₂ j‖ < ‖f₂ k‖ ↔ ‖f₁ j‖ < ‖f₁ k‖)) :
    @Stratification.HasTypeTwoVariation (Φ.Ray → ℂ)
      (AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray) _ _
      (rAmpleHesselinkStratification Φ hproj D₁ hD₁)
      (rAmpleHesselinkStratification Φ hproj D₂ hD₂) := by
  let _ : TopologicalSpace (Φ.Ray → ℂ) := AlgebraicGeometry.affineZariskiTopology ℂ Φ.Ray
  rw [Stratification.hasTypeTwoVariation_iff_exists_not_order_of_nonempty]
  · obtain ⟨j, k, hjk⟩ := hdiff
    let Ψ := (e₁.symm.trans e₂).optionCongr
    have hΨs (idx : Fin m) : Ψ (some (e₁ idx)) = some (e₂ idx) := by
      change Option.map (e₁.symm.trans e₂) (some (e₁ idx)) = some (e₂ idx); simp
    refine ⟨Ψ, optionEquiv_stratum_pres hproj hD₁ hD₂ f₁ f₂ e₁ e₂ he₁ he₂ hstr, fun hall ↦ hjk ?_⟩
    have hk := hall (some (e₁ k)) (some (e₁ j))
    rw [hΨs k, hΨs j, rAmpleHesselinkStratification_lt_apply,
      rAmpleHesselinkStratification_lt_apply, rAmpleStrataLt_some_some,
      rAmpleStrataLt_some_some] at hk
    simpa [he₁, he₂] using hk
  · rintro (_ | v)
    · rw [rAmpleHesselinkStratification_stratum_none]; exact hne_ss
    · obtain ⟨k, rfl⟩ := e₁.surjective v; simpa [he₁] using hne_un k

/-- Coordinate image under `picardOffConeMap` of the prime divisor of an off-cone ray. -/
theorem picardOffConeMap_picardPrimeDivisorOfIsRegular {N V : Type*} [AddCommGroup N]
    [AddCommGroup V] [Module ℝ V] {i : N →+ V} {Φ : Fan i} (hreg : Φ.IsRegular)
    {σ₀ : PointedCone ℝ V} (hσ₀ : σ₀ ∈ Φ.cones) (hspan : Submodule.span ℝ (σ₀ : Set V) = ⊤)
    (ρ₀ : {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀})
    [DecidableEq {ρ : Φ.Ray // ¬ ρ.toCone.1 ≤ σ₀}] :
    picardOffConeMap Φ hσ₀ hspan (picardPrimeDivisorOfIsRegular hreg ρ₀.1) = Pi.single ρ₀ 1 := by
  classical
  obtain ⟨ψ, hψ⟩ := Φ.divisorOfSupportFunction_surjective hreg (Φ.primeDivisor ρ₀.1)
  have hp : picardPrimeDivisorOfIsRegular hreg ρ₀.1 = Φ.toToricPicardGroup ψ :=
    Φ.picardToClassGroupHom_injective (by
      rw [picardToClassGroupHom_picardPrimeDivisorOfIsRegular,
        Φ.picardToClassGroupHom_toToricPicardGroup, hψ])
  have hm : coneCharacterHom Φ hσ₀ hspan ψ = 0 :=
    eq_of_rayGenerator_eq_of_span_eq_top hσ₀ hspan fun ν hν ↦ by
      rw [coneCharacterHom_rayGenerator Φ hσ₀ hspan ψ hν, hψ]
      simp [Fan.primeDivisor_def, show ρ₀.1 ≠ ν from fun h ↦ ρ₀.2 (h ▸ hν)]
  ext ⟨ν, hν⟩
  rw [hp, picardOffConeMap_eq_wallFunctionalInt, wallFunctionalInt_toToricPicardGroup, hm,
    AddMonoidHom.zero_apply, zero_add, hψ]
  by_cases heq : (⟨ν, hν⟩ : {r : Φ.Ray // ¬ r.toCone.1 ≤ σ₀}) = ρ₀
  · rw [heq, Pi.single_eq_same]; simp [Fan.primeDivisor_def]
  · rw [Pi.single_eq_of_ne heq]
    simp [Fan.primeDivisor_def, show ρ₀.1 ≠ ν from fun h ↦ heq (Subtype.ext h.symm)]

/-- Point-state characterization via a 4-element indexing bijection. -/
theorem fin4_pointState_eq_iff {ι : Type*} [Fintype ι] (ray : Fin 4 ≃ ι) {x : ι → ℂ}
    {S : Finset ι} : pointState x = S ↔ ∀ k : Fin 4, x (ray k) ≠ 0 ↔ ray k ∈ S := by
  rw [Finset.ext_iff]
  exact ⟨fun h k ↦ mem_pointState_iff.symm.trans (h (ray k)),
    fun h ρ ↦ by obtain ⟨k, rfl⟩ := ray.surjective ρ; exact mem_pointState_iff.trans (h k)⟩

/-- Nonemptiness of the semistable locus `(coxIrrelevantLocus Φ)ᶜ` for 4-ray cyclic fans. -/
theorem fin4_compl_coxIrrelevantLocus_nonempty {d : ℕ} {Φ : Fan (intCastVec (d := d))}
    (ray : Fin 4 ≃ Φ.Ray)
    (hunst : ∀ S, S ∈ unstableStateFinset Φ ↔
      S = ∅ ∨ S = {ray 0} ∨ S = {ray 2} ∨ S = {ray 0, ray 2} ∨
        S = {ray 1} ∨ S = {ray 3} ∨ S = {ray 1, ray 3}) :
    ((coxIrrelevantLocus Φ)ᶜ).Nonempty := by
  refine ⟨fun _ ↦ 1, fun hx ↦ ?_⟩
  let _ := Fintype.ofFinite Φ.Ray
  have hmem := (hunst _).mp (mem_coxIrrelevantLocus_iff_pointState_mem.mp hx)
  have hps {S : Finset Φ.Ray} (h : pointState (fun _ : Φ.Ray ↦ (1 : ℂ)) = S) :
      ∀ k : Fin 4, ray k ∈ S := fun k ↦ ((fin4_pointState_eq_iff ray).mp h k).mp one_ne_zero
  rcases hmem with h | h | h | h | h | h | h
  · exact Finset.notMem_empty _ (hps h 0)
  all_goals
    have h0 := hps h 0; have h1 := hps h 1; have h2 := hps h 2; have h3 := hps h 3
    simp [ray.injective.eq_iff] at h0 h1 h2 h3

/-- Nonemptiness of `coordZeroLocus S₁ \ coordZeroLocus S₂` when `j₀ ∈ S₂ \ S₁`. -/
theorem fin4_coordZeroLocus_sdiff_nonempty {ι : Type*} (S₁ S₂ : Finset ι)
    {j₀ : ι} (hj₂ : j₀ ∈ S₂) (hj₁ : j₀ ∉ S₁) :
    (coordZeroLocus S₁ \ coordZeroLocus S₂).Nonempty := by
  classical
  refine ⟨stateIndicator (S₂ \ S₁),
    mem_coordZeroLocus_iff.mpr fun ρ hρ ↦ stateIndicator_apply_of_notMem fun hm ↦
      (Finset.mem_sdiff.mp hm).2 hρ,
    fun hz ↦ one_ne_zero (by
      have h1 := mem_coordZeroLocus_iff.mp hz j₀ hj₂
      rwa [stateIndicator_apply_of_mem (Finset.mem_sdiff.mpr ⟨hj₂, hj₁⟩)] at h1)⟩

/-- Membership characterization for `rAmpleStratum` on a 4-ray cyclic fan. -/
theorem mem_rAmpleStratum_fin4_iff {d : ℕ} {Φ : Fan (intCastVec (d := d))}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    (ray : Fin 4 ≃ Φ.Ray)
    (hunst : ∀ S, S ∈ unstableStateFinset Φ ↔
      S = ∅ ∨ S = {ray 0} ∨ S = {ray 2} ∨ S = {ray 0, ray 2} ∨
        S = {ray 1} ∨ S = {ray 3} ∨ S = {ray 1, ray 3})
    {wE wA w1 w3 : OneParamEuclidean Φ}
    (hwE : ∀ (hS : (∅ : Finset Φ.Ray) ∈ unstableStateFinset Φ),
      rAmpleStateWorstCochar Φ hproj D hD hS = wE)
    (hwA : ∀ S (hS : S ∈ unstableStateFinset Φ),
      S = {ray 0} ∨ S = {ray 2} ∨ S = {ray 0, ray 2} →
      rAmpleStateWorstCochar Φ hproj D hD hS = wA)
    (hw1 : ∀ (hS : ({ray 1} : Finset Φ.Ray) ∈ unstableStateFinset Φ),
      rAmpleStateWorstCochar Φ hproj D hD hS = w1)
    (hw3 : ∀ S (hS : S ∈ unstableStateFinset Φ), S = {ray 3} ∨ S = {ray 1, ray 3} →
      rAmpleStateWorstCochar Φ hproj D hD hS = w3)
    (v : OneParamEuclidean Φ) (x : Φ.Ray → ℂ) :
    x ∈ rAmpleStratum Φ hproj D hD v ↔
      (x (ray 0) = 0 ∧ x (ray 2) = 0 ∧ x (ray 3) = 0 ∧ x (ray 1) = 0 ∧ wE = v) ∨
      (x (ray 0) = 0 ∧ x (ray 2) = 0 ∧ x (ray 3) = 0 ∧ x (ray 1) ≠ 0 ∧ w1 = v) ∨
      (x (ray 1) = 0 ∧ x (ray 3) = 0 ∧ (x (ray 0) ≠ 0 ∨ x (ray 2) ≠ 0) ∧ wA = v) ∨
      (x (ray 0) = 0 ∧ x (ray 2) = 0 ∧ x (ray 3) ≠ 0 ∧ w3 = v) := by
  let _ := Fintype.ofFinite Φ.Ray
  rw [mem_rAmpleStratum_iff]
  have hps_iff {S : Finset Φ.Ray} : pointState x = S ↔
      ∀ k : Fin 4, x (ray k) ≠ 0 ↔ ray k ∈ S := fin4_pointState_eq_iff ray
  constructor
  · rintro ⟨hx, hwc⟩
    have hS := mem_coxIrrelevantLocus_iff_pointState_mem.mp hx
    rw [rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hx hS rfl] at hwc
    have hk := hps_iff.mp rfl
    rcases (hunst (pointState x)).mp hS with h | h | h | h | h | h | h
    · have hw := (hwE ((hunst _).mpr (Or.inl rfl))).symm.trans (by simpa [h] using hwc)
      rw [h] at hk; simp only [Finset.notMem_empty, iff_false, not_not] at hk
      exact Or.inl ⟨hk 0, hk 2, hk 3, hk 1, hw⟩
    · have hw := (hwA _ hS (Or.inl h)).symm.trans hwc
      rw [h] at hk; simp only [Finset.mem_singleton, ray.injective.eq_iff] at hk
      exact Or.inr (Or.inr (Or.inl ⟨by simpa using hk 1, by simpa using hk 3,
        Or.inl ((hk 0).mpr rfl), hw⟩))
    · have hw := (hwA _ hS (Or.inr (Or.inl h))).symm.trans hwc
      rw [h] at hk; simp only [Finset.mem_singleton, ray.injective.eq_iff] at hk
      exact Or.inr (Or.inr (Or.inl ⟨by simpa using hk 1, by simpa using hk 3,
        Or.inr ((hk 2).mpr rfl), hw⟩))
    · have hw := (hwA _ hS (Or.inr (Or.inr h))).symm.trans hwc
      rw [h] at hk; simp only [Finset.mem_insert, Finset.mem_singleton, ray.injective.eq_iff] at hk
      exact Or.inr (Or.inr (Or.inl ⟨by simpa using hk 1, by simpa using hk 3,
        Or.inl ((hk 0).mpr (Or.inl rfl)), hw⟩))
    · have hw := (hw1 ((hunst _).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))).symm.trans (by simpa [h] using hwc)
      rw [h] at hk; simp only [Finset.mem_singleton, ray.injective.eq_iff] at hk
      exact Or.inr (Or.inl ⟨by simpa using hk 0, by simpa using hk 2, by simpa using hk 3,
        (hk 1).mpr rfl, hw⟩)
    · have hw := (hw3 _ hS (Or.inl h)).symm.trans hwc
      rw [h] at hk; simp only [Finset.mem_singleton, ray.injective.eq_iff] at hk
      exact Or.inr (Or.inr (Or.inr ⟨by simpa using hk 0, by simpa using hk 2,
        (hk 3).mpr rfl, hw⟩))
    · have hw := (hw3 _ hS (Or.inr h)).symm.trans hwc
      rw [h] at hk; simp only [Finset.mem_insert, Finset.mem_singleton, ray.injective.eq_iff] at hk
      exact Or.inr (Or.inr (Or.inr ⟨by simpa using hk 0, by simpa using hk 2,
        (hk 3).mpr (Or.inr rfl), hw⟩))
  · have hmem {S : Finset Φ.Ray} (hS : S ∈ unstableStateFinset Φ)
        (hps : ∀ k : Fin 4, x (ray k) ≠ 0 ↔ ray k ∈ S)
        (hw : rAmpleStateWorstCochar Φ hproj D hD hS = v) :
        ∃ hx : x ∈ coxIrrelevantLocus Φ, rAmpleWorstCochar Φ hproj D hD hx = v := by
      have hps' : pointState x = S := hps_iff.mpr hps
      have hx := mem_coxIrrelevantLocus_iff_pointState_mem.mpr (hps' ▸ hS)
      exact ⟨hx, (rAmpleWorstCochar_eq_rAmpleStateWorstCochar hproj hD hx hS hps').trans hw⟩
    rintro (⟨h0, h2, h3, h1, rfl⟩ | ⟨h0, h2, h3, h1, rfl⟩ |
        ⟨h1, h3, h02, rfl⟩ | ⟨h0, h2, h3, rfl⟩)
    · exact hmem ((hunst _).mpr (Or.inl rfl))
        (fun k ↦ by fin_cases k <;> simp [h0, h1, h2, h3]) (hwE _)
    · exact hmem ((hunst _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        (fun k ↦ by fin_cases k <;> simp [h0, h1, h2, h3, ray.injective.eq_iff]) (hw1 _)
    · by_cases h0z : x (ray 0) = 0 <;> by_cases h2z : x (ray 2) = 0
      · exact absurd h02 (by push Not; exact ⟨h0z, h2z⟩)
      · exact hmem ((hunst _).mpr (Or.inr (Or.inr (Or.inl rfl))))
          (fun k ↦ by fin_cases k <;> simp [h0z, h1, h2z, h3, ray.injective.eq_iff])
          (hwA _ _ (Or.inr (Or.inl rfl)))
      · exact hmem ((hunst _).mpr (Or.inr (Or.inl rfl)))
          (fun k ↦ by fin_cases k <;> simp [h0z, h1, h2z, h3, ray.injective.eq_iff])
          (hwA _ _ (Or.inl rfl))
      · exact hmem ((hunst _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          (fun k ↦ by fin_cases k <;> simp [h0z, h1, h2z, h3, ray.injective.eq_iff])
          (hwA _ _ (Or.inr (Or.inr rfl)))
    · by_cases h1z : x (ray 1) = 0
      · exact hmem ((hunst _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
          (fun k ↦ by fin_cases k <;> simp [h0, h1z, h2, h3, ray.injective.eq_iff])
          (hw3 _ _ (Or.inl rfl))
      · exact hmem ((hunst _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
          (fun k ↦ by fin_cases k <;> simp [h0, h1z, h2, h3, ray.injective.eq_iff])
          (hw3 _ _ (Or.inr rfl))

/-- Image description of `rAmpleFinset` on a 4-ray cyclic fan. -/
theorem rAmpleFinset_fin4_eq {d : ℕ} {Φ : Fan (intCastVec (d := d))}
    (hproj : IsProjectiveToricFan Φ) {D : PicardReal Φ} (hD : D ∈ ampleCone Φ)
    (ray : Fin 4 ≃ Φ.Ray)
    (hunst : ∀ S, S ∈ unstableStateFinset Φ ↔
      S = ∅ ∨ S = {ray 0} ∨ S = {ray 2} ∨ S = {ray 0, ray 2} ∨
        S = {ray 1} ∨ S = {ray 3} ∨ S = {ray 1, ray 3})
    {wE wA w1 w3 : OneParamEuclidean Φ}
    (hwE : ∀ (hS : (∅ : Finset Φ.Ray) ∈ unstableStateFinset Φ),
      rAmpleStateWorstCochar Φ hproj D hD hS = wE)
    (hwA : ∀ S (hS : S ∈ unstableStateFinset Φ),
      S = {ray 0} ∨ S = {ray 2} ∨ S = {ray 0, ray 2} →
      rAmpleStateWorstCochar Φ hproj D hD hS = wA)
    (hw1 : ∀ (hS : ({ray 1} : Finset Φ.Ray) ∈ unstableStateFinset Φ),
      rAmpleStateWorstCochar Φ hproj D hD hS = w1)
    (hw3 : ∀ S (hS : S ∈ unstableStateFinset Φ), S = {ray 3} ∨ S = {ray 1, ray 3} →
      rAmpleStateWorstCochar Φ hproj D hD hS = w3) :
    rAmpleFinset Φ hproj D hD = {wE, w1, w3, wA} := by
  classical
  ext v; rw [mem_rAmpleFinset_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨S, hS, rfl⟩
    rcases (hunst S).mp hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [Or.inl (hwE hS), Or.inr (Or.inr (Or.inr (hwA _ hS (Or.inl rfl)))),
      Or.inr (Or.inr (Or.inr (hwA _ hS (Or.inr (Or.inl rfl))))),
      Or.inr (Or.inr (Or.inr (hwA _ hS (Or.inr (Or.inr rfl))))), Or.inr (Or.inl (hw1 hS)),
      Or.inr (Or.inr (Or.inl (hw3 _ hS (Or.inl rfl)))),
      Or.inr (Or.inr (Or.inl (hw3 _ hS (Or.inr rfl))))]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨∅, (hunst _).mpr (Or.inl rfl), hwE _⟩
    · exact ⟨{ray 1}, (hunst _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hw1 _⟩
    · exact ⟨{ray 3}, (hunst _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
        hw3 _ _ (Or.inl rfl)⟩
    · exact ⟨{ray 0}, (hunst _).mpr (Or.inr (Or.inl rfl)), hwA _ _ (Or.inl rfl)⟩

end MatrixKernelAndPlanarHelpers

/-! ### 2. Section 5.4: Blow-Up of $\mathbb{P}^2$ at a Point ($\mathrm{Bl}_1(\mathbb{P}^2)$) -/

section Bl1P2Example

/-- Counterclockwise ray generators `(1, 0), (0, 1), (-1, 1), (0, -1)` for `Bl₁(ℙ²)` (§5.4). -/
@[expose] def bl1P2CyclicRays : Fin 4 → (Fin 2 → ℤ) :=
  ![![1, 0], ![0, 1], ![-1, 1], ![0, -1]]

@[simp, grind =]
theorem bl1P2CyclicRays_zero : bl1P2CyclicRays 0 = ![1, 0] := rfl

@[simp, grind =]
theorem bl1P2CyclicRays_one : bl1P2CyclicRays 1 = ![0, 1] := rfl

@[simp, grind =]
theorem bl1P2CyclicRays_two : bl1P2CyclicRays 2 = ![-1, 1] := rfl

@[simp, grind =]
theorem bl1P2CyclicRays_three : bl1P2CyclicRays 3 = ![0, -1] := rfl

/-- `bl1P2CyclicRays` forms a complete cyclic planar fan ray system. -/
theorem isCyclicPlanarFanRays_bl1P2 : IsCyclicPlanarFanRays bl1P2CyclicRays := by
  refine isCyclicPlanarFanRays_of_nonadjacent_disjoint (by decide) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [isPrim1 0 rfl, isPrim1 1 rfl, isPrim1 1 rfl, isPrimNeg1 1 rfl]
  · intro i; fin_cases i <;> decide
  · intro x; by_cases hx0 : 0 ≤ x 0
    · by_cases hx1 : 0 ≤ x 1
      · exact ⟨0, mem_cone_pos (u := ![1, 0]) (v := ![0, 1]) (by decide) (by simpa) (by simpa)⟩
      · exact ⟨3, mem_cone_pos (u := ![0, -1]) (v := ![1, 0])
          (by decide) (by norm_num; linarith) (by norm_num; linarith)⟩
    · by_cases hxy : 0 ≤ x 0 + x 1
      · exact ⟨1, mem_cone_pos (u := ![0, 1]) (v := ![-1, 1])
          (by decide) (by norm_num; linarith) (by norm_num; linarith)⟩
      · exact ⟨2, mem_cone_pos (u := ![-1, 1]) (v := ![0, -1])
          (by decide) (by norm_num; linarith) (by norm_num; linarith)⟩
  · intro i j hji hjn hin; fin_cases i <;> fin_cases j <;> first
      | exact (hji rfl).elim | exact (hjn rfl).elim | exact (hin rfl).elim
      | exact maxCone_disj ![-1, 1] (by decide) (by decide) (by decide) (by decide)
      | exact maxCone_disj ![-1, -2] (by decide) (by decide) (by decide) (by decide)
      | (rw [inf_comm]; exact maxCone_disj ![-1, 1] (by decide) (by decide) (by decide) (by decide))
      | (rw [inf_comm]
         exact maxCone_disj ![-1, -2] (by decide) (by decide) (by decide) (by decide))

/-- The smooth complete fan of `Bl₁(ℙ²)` with rays `u₀=(-1,1), u₁=(0,1), u₂=(1,0), u₃=(0,-1)`.
-/
noncomputable abbrev bl1P2Fan : Fan (intCastVec (d := 2)) :=
  planarCyclicFan isCyclicPlanarFanRays_bl1P2

theorem isComplete_bl1P2Fan : bl1P2Fan.IsComplete :=
  isComplete_planarCyclicFan isCyclicPlanarFanRays_bl1P2

theorem isSimplicial_bl1P2Fan : bl1P2Fan.IsSimplicial :=
  isSimplicial_planarCyclicFan isCyclicPlanarFanRays_bl1P2

theorem isRegular_bl1P2Fan : bl1P2Fan.IsRegular :=
  (isRegular_planarCyclicFan_iff isCyclicPlanarFanRays_bl1P2).mpr fun k ↦ by fin_cases k <;> decide

/-- Indexing `Fin 4 ≃ bl1P2Fan.Ray` matching §5.4 (`u₀=(-1,1), u₁=(0,1), u₂=(1,0), u₃=(0,-1)`).
-/
@[expose] noncomputable def bl1P2Ray : Fin 4 ≃ bl1P2Fan.Ray :=
  (Equiv.swap (0 : Fin 4) 2).trans (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2)

@[simp]
theorem bl1P2Fan_rayGenerator_bl1P2Ray (k : Fin 4) :
    bl1P2Fan.rayGenerator (bl1P2Ray k) = ![![-1, 1], ![0, 1], ![1, 0], ![0, -1]] k := by
  change (planarCyclicFan isCyclicPlanarFanRays_bl1P2).rayGenerator
    (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 (Equiv.swap (0 : Fin 4) 2 k)) = _
  rw [rayGenerator_planarCyclicFanRayEquiv]; fin_cases k <;> rfl

/-- Equivalence relating `bl1P2Ray` to the cyclic indexing `planarCyclicFanRayEquiv`. -/
theorem bl1P2Ray_eq_cyclic (k : Fin 4) :
    bl1P2Ray k = planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2
      (Equiv.swap (0 : Fin 4) 2 k) := rfl

/-- Divisor class relations `D₀ = D₂` and `D₀ + D₁ = D₃` in `Cl(Bl₁(ℙ²))` (§5.4.2). -/
theorem bl1P2_classGroup_relations :
    bl1P2Fan.toToricClassGroup (bl1P2Fan.primeDivisor (bl1P2Ray 0)) =
      bl1P2Fan.toToricClassGroup (bl1P2Fan.primeDivisor (bl1P2Ray 2)) ∧
    bl1P2Fan.toToricClassGroup (bl1P2Fan.primeDivisor (bl1P2Ray 0)) +
      bl1P2Fan.toToricClassGroup (bl1P2Fan.primeDivisor (bl1P2Ray 1)) =
      bl1P2Fan.toToricClassGroup (bl1P2Fan.primeDivisor (bl1P2Ray 3)) := by
  have h02 : -bl1P2Fan.primeDivisor (bl1P2Ray 0) + bl1P2Fan.primeDivisor (bl1P2Ray 2) =
      bl1P2Fan.principalDivisorHom
        (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0).toAddMonoidHom := by
    ext ρ; obtain ⟨k, rfl⟩ := bl1P2Ray.surjective ρ
    fin_cases k <;> simp [Fan.primeDivisor_def, bl1P2Fan.principalDivisorHom_apply,
      bl1P2Ray.injective.eq_iff]
  have h013 : bl1P2Fan.primeDivisor (bl1P2Ray 0) + bl1P2Fan.primeDivisor (bl1P2Ray 1) -
      bl1P2Fan.primeDivisor (bl1P2Ray 3) =
      bl1P2Fan.principalDivisorHom
        (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 1).toAddMonoidHom := by
    ext ρ; obtain ⟨k, rfl⟩ := bl1P2Ray.surjective ρ
    fin_cases k <;> simp [Fan.primeDivisor_def, bl1P2Fan.principalDivisorHom_apply,
      bl1P2Ray.injective.eq_iff]
  have hc1 := congrArg bl1P2Fan.toToricClassGroup h02
  have hc2 := congrArg bl1P2Fan.toToricClassGroup h013
  rw [map_add, map_neg, bl1P2Fan.toToricClassGroup_principalDivisorHom,
    neg_add_eq_zero] at hc1
  rw [map_sub, map_add, bl1P2Fan.toToricClassGroup_principalDivisorHom, sub_eq_zero] at hc2
  exact ⟨hc1, hc2⟩

/-- Membership of the reference maximal cone `τ₂ = Cone(u₂, u₃)` in `bl1P2Fan.cones`. -/
theorem bl1P2_tau2_mem :
    planarCyclicMaxCone bl1P2CyclicRays 3 ∈ bl1P2Fan.cones :=
  planarCyclicMaxCone_mem_planarCyclicFan isCyclicPlanarFanRays_bl1P2 3

/-- The reference maximal cone `τ₂ = Cone(u₂, u₃)` spans `ℝ²`. -/
theorem bl1P2_tau2_span :
    Submodule.span ℝ (planarCyclicMaxCone bl1P2CyclicRays 3 : Set (Fin 2 → ℝ)) = ⊤ :=
  isComplete_span_eq_top_of_maximal isComplete_bl1P2Fan <|
    (planarCyclicFan_maximal_cones_iff_fin4 isCyclicPlanarFanRays_bl1P2).mpr ⟨3, rfl⟩

private theorem bl1P2_ray_le_tau2_iff (k : Fin 4) :
    (bl1P2Ray k).toCone.1 ≤ planarCyclicMaxCone bl1P2CyclicRays 3 ↔ k = 2 ∨ k = 3 := by
  rw [bl1P2Ray_eq_cyclic,
    planarCyclicFan_ray_le_maxCone_iff_fin4 isCyclicPlanarFanRays_bl1P2 _ 3,
    cyclicNext_fin4_three]
  fin_cases k <;> decide

private noncomputable def bl1P2OffConeEquiv :
    Fin 2 ≃ {ρ : bl1P2Fan.Ray // ¬ ρ.toCone.1 ≤ planarCyclicMaxCone bl1P2CyclicRays 3} where
  toFun i := ⟨bl1P2Ray (Fin.castAdd 2 i), by
    rw [bl1P2_ray_le_tau2_iff]; fin_cases i <;> decide⟩
  invFun ρ :=
    let k := bl1P2Ray.symm ρ.1
    if k = 0 then 0 else 1
  left_inv i := by
    fin_cases i <;> simp [Fin.castAdd, Equiv.symm_apply_apply]
  right_inv ρ := by
    have hk := ρ.2; rw [← bl1P2Ray.apply_symm_apply ρ.1, bl1P2_ray_le_tau2_iff] at hk
    generalize heq : bl1P2Ray.symm ρ.1 = k at hk ⊢
    have hρ : bl1P2Ray k = ρ.1 := heq ▸ bl1P2Ray.apply_symm_apply ρ.1
    apply Subtype.ext; dsimp only; fin_cases k
    · simpa [heq] using hρ
    · simpa [heq] using hρ
    · exact absurd (Or.inl rfl) hk
    · exact absurd (Or.inr rfl) hk

/-- Explicit `ℤ`-basis `{D₀, D₁}` of `Cl(Bl₁(ℙ²)) ≃ Pic(Bl₁(ℙ²))` off `τ₂ = Cone(u₂, u₃)`
(§5.4.2). -/
theorem bl1P2_cDiv_basis :
    Function.Bijective bl1P2Fan.picardToClassGroupHom ∧
      Module.Free ℤ bl1P2Fan.ToricPicardGroup ∧
      Module.Free ℤ bl1P2Fan.ToricClassGroup ∧
      ∃ b : Module.Basis (Fin 2) ℤ bl1P2Fan.ToricClassGroup,
        b 0 = bl1P2Fan.toToricClassGroup (bl1P2Fan.primeDivisor (bl1P2Ray 0)) ∧
        b 1 = bl1P2Fan.toToricClassGroup (bl1P2Fan.primeDivisor (bl1P2Ray 1)) := by
  have hc := cDiv_basis_isRegular isRegular_bl1P2Fan bl1P2_tau2_mem bl1P2_tau2_span
  let b := (classGroupBasisOfIsRegular isRegular_bl1P2Fan bl1P2_tau2_mem
    bl1P2_tau2_span).reindex bl1P2OffConeEquiv.symm
  exact ⟨hc.1, hc.2.1, hc.2.2.1, b, by simp [b, hc.2.2.2.2, bl1P2OffConeEquiv, Fin.castAdd],
    by simp [b, hc.2.2.2.2, bl1P2OffConeEquiv, Fin.castAdd]⟩

/-- Real divisor `D = a₀ D₀ + a₁ D₁ ∈ Pic(Bl₁(ℙ²))_ℝ` (§5.4.2). -/
noncomputable def bl1P2Divisor (a₀ a₁ : ℝ) : PicardReal bl1P2Fan :=
  a₀ • picardToReal bl1P2Fan (picardPrimeDivisorOfIsRegular isRegular_bl1P2Fan (bl1P2Ray 0)) +
  a₁ • picardToReal bl1P2Fan (picardPrimeDivisorOfIsRegular isRegular_bl1P2Fan (bl1P2Ray 1))

private theorem bl1P2_picardOffConeRealMap_divisor (a₀ a₁ : ℝ) :
    ∀ i : Fin 2,
      picardOffConeRealMap bl1P2Fan bl1P2_tau2_mem bl1P2_tau2_span (bl1P2Divisor a₀ a₁)
        (bl1P2OffConeEquiv i) = if i = 0 then a₀ else a₁ := by
  classical
  have hmap (k : Fin 2) :=
    picardOffConeMap_picardPrimeDivisorOfIsRegular isRegular_bl1P2Fan bl1P2_tau2_mem
      bl1P2_tau2_span (bl1P2OffConeEquiv k)
  intro i; simp only [bl1P2Divisor, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    picardToReal_apply, picardOffConeRealMap_tmul, one_mul]
  change a₀ * (picardOffConeMap bl1P2Fan bl1P2_tau2_mem bl1P2_tau2_span
      (picardPrimeDivisorOfIsRegular isRegular_bl1P2Fan (bl1P2OffConeEquiv 0).1)
      (bl1P2OffConeEquiv i) : ℝ) +
    a₁ * (picardOffConeMap bl1P2Fan bl1P2_tau2_mem bl1P2_tau2_span
      (picardPrimeDivisorOfIsRegular isRegular_bl1P2Fan (bl1P2OffConeEquiv 1).1)
      (bl1P2OffConeEquiv i) : ℝ) = _
  rw [hmap 0, hmap 1]; fin_cases i <;> simp [bl1P2OffConeEquiv.injective.eq_iff]

/-- Injectivity of the basis parametrization `bl1P2Divisor`. -/
theorem bl1P2Divisor_inj {a₀ a₁ b₀ b₁ : ℝ}
    (h : bl1P2Divisor a₀ a₁ = bl1P2Divisor b₀ b₁) : a₀ = b₀ ∧ a₁ = b₁ := by
  have h0 := bl1P2_picardOffConeRealMap_divisor a₀ a₁ 0
  have h1 := bl1P2_picardOffConeRealMap_divisor a₀ a₁ 1
  rw [h, bl1P2_picardOffConeRealMap_divisor] at h0 h1
  exact ⟨Eq.symm (by simpa using h0), Eq.symm (by simpa using h1)⟩

/-- Every `D ∈ Pic(Bl₁(ℙ²))_ℝ` is uniquely of the form `bl1P2Divisor a₀ a₁`. -/
theorem exists_unique_bl1P2Divisor (D : PicardReal bl1P2Fan) :
    ∃! p : ℝ × ℝ, D = bl1P2Divisor p.1 p.2 := by
  let f := picardOffConeRealMap bl1P2Fan bl1P2_tau2_mem bl1P2_tau2_span D
  refine ⟨(f (bl1P2OffConeEquiv 0), f (bl1P2OffConeEquiv 1)), ?_, fun ⟨b₀, b₁⟩ hb ↦ ?_⟩
  · apply picardOffConeRealMap_injective bl1P2Fan bl1P2_tau2_mem bl1P2_tau2_span
    ext ν; obtain ⟨i, rfl⟩ := bl1P2OffConeEquiv.surjective ν
    rw [bl1P2_picardOffConeRealMap_divisor]; fin_cases i <;> rfl
  · have h0 := bl1P2_picardOffConeRealMap_divisor b₀ b₁ 0
    have h1 := bl1P2_picardOffConeRealMap_divisor b₀ b₁ 1
    rw [← hb] at h0 h1; exact Prod.ext h0.symm h1.symm

private noncomputable def bl1P2RatCoeff :
    PointedCone ℝ (Fin 2 → ℝ) → bl1P2Fan.Ray → bl1P2Fan.Ray → ℚ := by
  classical
  exact fun σ ρ' ρ ↦
    if hσ : ∃ k : Fin 4, σ = planarCyclicMaxCone bl1P2CyclicRays k then
      let k := hσ.choose
      let j := (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2).symm ρ'
      let i := (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2).symm ρ
      if i = k then ((finTwoDet (bl1P2CyclicRays j) (bl1P2CyclicRays (cyclicNext k)) : ℤ) : ℚ)
      else if i = cyclicNext k then
        ((finTwoDet (bl1P2CyclicRays k) (bl1P2CyclicRays j) : ℤ) : ℚ) else 0
    else 0

private theorem bl1P2RatCoeff_apply_maxCone (k j i : Fin 4) :
    bl1P2RatCoeff (planarCyclicMaxCone bl1P2CyclicRays k)
        (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 j)
        (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 i) =
      if i = k then ((finTwoDet (bl1P2CyclicRays j) (bl1P2CyclicRays (cyclicNext k)) : ℤ) : ℚ)
      else if i = cyclicNext k then
        ((finTwoDet (bl1P2CyclicRays k) (bl1P2CyclicRays j) : ℤ) : ℚ) else 0 := by
  classical
  have hex : ∃ k' : Fin 4, planarCyclicMaxCone bl1P2CyclicRays k =
      planarCyclicMaxCone bl1P2CyclicRays k' := ⟨k, rfl⟩
  have hkeq : hex.choose = k :=
    planarCyclicMaxCone_eq_of_le_fin4 isCyclicPlanarFanRays_bl1P2 hex.choose_spec.symm.le
  simp [bl1P2RatCoeff, hex, hkeq]

private theorem bl1P2RatCoeff_supp :
    ∀ σ, Maximal (· ∈ bl1P2Fan.cones) σ → ∀ ρ', ¬ ρ'.toCone.1 ≤ σ →
      ∀ ρ, ¬ ρ.toCone.1 ≤ σ → bl1P2RatCoeff σ ρ' ρ = 0 := by
  intro σ hσ ρ' _ ρ hρ
  obtain ⟨k, rfl⟩ := (planarCyclicFan_maximal_cones_iff_fin4 isCyclicPlanarFanRays_bl1P2).mp hσ
  let e : Fin 4 ≃ bl1P2Fan.Ray := planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2
  rw [← e.apply_symm_apply ρ', ← e.apply_symm_apply ρ]; dsimp only [e]
  rw [bl1P2RatCoeff_apply_maxCone]
  have h1 : e.symm ρ ≠ k := fun he ↦ hρ <| by
    rw [← e.apply_symm_apply ρ, he]
    exact (planarCyclicFan_ray_le_maxCone_iff_fin4 isCyclicPlanarFanRays_bl1P2 _ _).mpr (Or.inl rfl)
  have h2 : e.symm ρ ≠ cyclicNext k := fun he ↦ hρ <| by
    rw [← e.apply_symm_apply ρ, he]
    exact (planarCyclicFan_ray_le_maxCone_iff_fin4 isCyclicPlanarFanRays_bl1P2 _ _).mpr (Or.inr rfl)
  simp [e, h1, h2]

private theorem bl1P2RatCoeff_sum {M : Type*} [AddCommMonoid M]
    [Module ℚ M] (k j : Fin 4) (f : bl1P2Fan.Ray → M) :
    ∑ ρ : bl1P2Fan.Ray, bl1P2RatCoeff (planarCyclicMaxCone bl1P2CyclicRays k)
        (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 j) ρ • f ρ =
      ((finTwoDet (bl1P2CyclicRays j) (bl1P2CyclicRays (cyclicNext k)) : ℤ) : ℚ) •
          f (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 k) +
        ((finTwoDet (bl1P2CyclicRays k) (bl1P2CyclicRays j) : ℤ) : ℚ) •
          f (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 (cyclicNext k)) := by
  let e : Fin 4 ≃ bl1P2Fan.Ray := planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2
  have hne : cyclicNext k ≠ k := cyclicNext_ne_self (by decide) k
  rw [← e.sum_comp,
    ← Finset.sum_subset (Finset.subset_univ ({k, cyclicNext k} : Finset (Fin 4)))]
  · rw [Finset.sum_pair hne.symm]; dsimp only [e]
    rw [bl1P2RatCoeff_apply_maxCone, bl1P2RatCoeff_apply_maxCone]
    simp [hne]
  · intro i _ hi; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    dsimp only [e]; rw [bl1P2RatCoeff_apply_maxCone]; simp [hi.1, hi.2]

private theorem bl1P2RatCoeff_rel :
    ∀ σ, Maximal (· ∈ bl1P2Fan.cones) σ → ∀ ρ', ¬ ρ'.toCone.1 ≤ σ →
      ∑ ρ : bl1P2Fan.Ray, bl1P2RatCoeff σ ρ' ρ • ((1 : ℚ) ⊗ₜ[ℤ] bl1P2Fan.rayGenerator ρ) =
        (1 : ℚ) ⊗ₜ[ℤ] bl1P2Fan.rayGenerator ρ' := by
  intro σ hσ ρ' _
  obtain ⟨k, rfl⟩ := (planarCyclicFan_maximal_cones_iff_fin4 isCyclicPlanarFanRays_bl1P2).mp hσ
  let e : Fin 4 ≃ bl1P2Fan.Ray := planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2
  rw [← e.apply_symm_apply ρ']; dsimp only [e]; rw [bl1P2RatCoeff_sum]
  change _ = (1 : ℚ) ⊗ₜ[ℤ]
    (planarCyclicFan isCyclicPlanarFanRays_bl1P2).rayGenerator (e (e.symm ρ'))
  dsimp only [e]
  rw [rayGenerator_planarCyclicFanRayEquiv, rayGenerator_planarCyclicFanRayEquiv,
    rayGenerator_planarCyclicFanRayEquiv]
  have hdet1 : finTwoDet (bl1P2CyclicRays k) (bl1P2CyclicRays (cyclicNext k)) = 1 := by
    fin_cases k <;> decide
  have hsm := finTwoDet_smul_eq (bl1P2CyclicRays k) (bl1P2CyclicRays (cyclicNext k))
    (bl1P2CyclicRays (e.symm ρ'))
  rw [hdet1, one_smul] at hsm
  have hzt (z : ℤ) (v : Fin 2 → ℤ) : ((z : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] v)) = (1 : ℚ) ⊗ₜ[ℤ] (z • v) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul, zsmul_eq_mul,
      mul_one]
  rw [hzt, hzt, ← TensorProduct.tmul_add, ← hsm]

/-- `bl1P2Fan` is a projective toric fan (`2 D₀ + D₁` is ample, §5.4.2). -/
theorem isProjectiveToricFan_bl1P2Fan : IsProjectiveToricFan bl1P2Fan := by
  let _ := Fintype.ofFinite bl1P2Fan.Ray
  let D : bl1P2Fan.Ray →₀ ℤ :=
    2 • bl1P2Fan.primeDivisor (bl1P2Ray 0) + bl1P2Fan.primeDivisor (bl1P2Ray 1)
  obtain ⟨ψ, hψ⟩ := bl1P2Fan.divisorOfSupportFunction_surjective isRegular_bl1P2Fan D
  rw [isProjectiveToricFan_iff]
  refine ⟨isComplete_bl1P2Fan, bl1P2Fan.toToricPicardGroup ψ, ?_⟩
  rw [isAmplePicardClass_toToricPicardGroup, ← isAmpleCartierDivisor_divisorOfSupportFunction, hψ,
    isAmpleCartierDivisor_iff_forall_ratRelation isComplete_bl1P2Fan ⟨ψ, hψ⟩
      bl1P2RatCoeff bl1P2RatCoeff_supp bl1P2RatCoeff_rel]
  intro σ hσ ρ' hρ'
  obtain ⟨k, rfl⟩ := (planarCyclicFan_maximal_cones_iff_fin4 isCyclicPlanarFanRays_bl1P2).mp hσ
  let e : Fin 4 ≃ bl1P2Fan.Ray := planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2
  have hj : ¬ (e (e.symm ρ')).toCone.1 ≤ planarCyclicMaxCone bl1P2CyclicRays k := by
    rwa [e.apply_symm_apply]
  dsimp only [e] at hj
  rw [planarCyclicFan_ray_le_maxCone_iff_fin4 isCyclicPlanarFanRays_bl1P2] at hj; push Not at hj
  have hsum := bl1P2RatCoeff_sum k (e.symm ρ') fun ρ ↦ (D ρ : ℚ)
  simp only [smul_eq_mul] at hsum; rw [← e.apply_symm_apply ρ']; dsimp only [e]; rw [hsum]
  have hD (i : Fin 4) : (D (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 i) : ℚ) =
      ![0, 1, 2, 0] i := by
    have hinj := (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2).injective
    have hs0 : Equiv.swap (0 : Fin 4) 2 0 = 2 := rfl
    have hs1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := rfl
    fin_cases i <;> simp [D, bl1P2Ray_eq_cyclic, hs0, hs1, Fan.primeDivisor_def, hinj.eq_iff]
  simp_rw [hD]; generalize (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2).symm ρ' = j at hj ⊢
  fin_cases k <;> fin_cases j <;>
    simp_all [cyclicNext_fin4_zero, cyclicNext_fin4_one, cyclicNext_fin4_two,
      cyclicNext_fin4_three, finTwoDet_apply]

/-- **Ample cone of `Bl₁(ℙ²)` (§5.4.2)**: `a₀ D₀ + a₁ D₁ ∈ ampleCone` iff `a₁ < a₀ ∧ 0 < a₁`. -/
theorem mem_ampleCone_bl1P2Fan_iff (a₀ a₁ : ℝ) :
    bl1P2Divisor a₀ a₁ ∈ ampleCone bl1P2Fan ↔ a₁ < a₀ ∧ 0 < a₁ := by
  let _ := Fintype.ofFinite bl1P2Fan.Ray
  let e : Fin 4 ≃ bl1P2Fan.Ray := planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2
  let aRay : bl1P2Fan.Ray → ℝ := ![0, a₁, a₀, 0] ∘ e.symm
  have ha_zero : ∀ ρ : bl1P2Fan.Ray, ρ.toCone.1 ≤ planarCyclicMaxCone bl1P2CyclicRays 3 →
      aRay ρ = 0 := fun ρ hρ ↦ by
    have hρ' : (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 (e.symm ρ)).toCone.1 ≤
        planarCyclicMaxCone bl1P2CyclicRays 3 := by
      change (e (e.symm ρ)).toCone.1 ≤ _; rwa [e.apply_symm_apply]
    rw [planarCyclicFan_ray_le_maxCone_iff_fin4, cyclicNext_fin4_three] at hρ'
    rcases hρ' with h | h <;> simp [aRay, e, h]
  have ha_rep : ∀ (ρ : bl1P2Fan.Ray)
      (hρ : ¬ ρ.toCone.1 ≤ planarCyclicMaxCone bl1P2CyclicRays 3),
      picardOffConeRealMap bl1P2Fan bl1P2_tau2_mem bl1P2_tau2_span (bl1P2Divisor a₀ a₁) ⟨ρ, hρ⟩ =
        aRay ρ := fun ρ hρ ↦ by
    obtain ⟨i, hi⟩ := bl1P2OffConeEquiv.surjective ⟨ρ, hρ⟩
    have hρ' : (⟨ρ, hρ⟩ : {ν : bl1P2Fan.Ray //
        ¬ ν.toCone.1 ≤ planarCyclicMaxCone bl1P2CyclicRays 3}) = bl1P2OffConeEquiv i := hi.symm
    rw [hρ', bl1P2_picardOffConeRealMap_divisor,
      show ρ = (bl1P2OffConeEquiv i).1 from congrArg Subtype.val hρ']
    fin_cases i <;> simp [aRay, bl1P2OffConeEquiv, bl1P2Ray_eq_cyclic, Fin.castAdd,
      Equiv.swap_apply_def, e]
  rw [mem_ampleCone_iff_forall_ratRelation isProjectiveToricFan_bl1P2Fan bl1P2_tau2_mem
    bl1P2_tau2_span bl1P2RatCoeff bl1P2RatCoeff_supp bl1P2RatCoeff_rel _ aRay ha_zero ha_rep]
  have hsum (k j : Fin 4) :
      ∑ ρ : bl1P2Fan.Ray,
          (bl1P2RatCoeff (planarCyclicMaxCone bl1P2CyclicRays k) (e j) ρ : ℝ) * aRay ρ =
        ((finTwoDet (bl1P2CyclicRays j) (bl1P2CyclicRays (cyclicNext k)) : ℤ) : ℝ) *
            ![0, a₁, a₀, 0] k +
          ((finTwoDet (bl1P2CyclicRays k) (bl1P2CyclicRays j) : ℤ) : ℝ) *
            ![0, a₁, a₀, 0] (cyclicNext k) := by
    simp_rw [← Rat.smul_def]; dsimp only [e]; rw [bl1P2RatCoeff_sum]; simp [Rat.smul_def, aRay, e]
  constructor
  · intro H
    have h1 := H (planarCyclicMaxCone bl1P2CyclicRays 0)
      ((planarCyclicFan_maximal_cones_iff_fin4 isCyclicPlanarFanRays_bl1P2).mpr ⟨0, rfl⟩) (e 2)
      (by
        dsimp only [e]
        rw [planarCyclicFan_ray_le_maxCone_iff_fin4, cyclicNext_fin4_zero]; decide)
    have h2 := H (planarCyclicMaxCone bl1P2CyclicRays 0)
      ((planarCyclicFan_maximal_cones_iff_fin4 isCyclicPlanarFanRays_bl1P2).mpr ⟨0, rfl⟩) (e 3)
      (by
        dsimp only [e]
        rw [planarCyclicFan_ray_le_maxCone_iff_fin4, cyclicNext_fin4_zero]; decide)
    rw [hsum] at h1 h2
    simp only [aRay, Function.comp_apply, Equiv.symm_apply_apply, cyclicNext_fin4_zero,
      finTwoDet_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h1 h2
    norm_num at h1 h2; exact ⟨h1, by linarith⟩
  · rintro ⟨ha01, ha1⟩ σ hσ ρ' hρ'
    obtain ⟨k, rfl⟩ := (planarCyclicFan_maximal_cones_iff_fin4 isCyclicPlanarFanRays_bl1P2).mp hσ
    have hj : ¬ (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 (e.symm ρ')).toCone.1 ≤
        planarCyclicMaxCone bl1P2CyclicRays k := by
      change ¬ (e (e.symm ρ')).toCone.1 ≤ _; rwa [e.apply_symm_apply]
    rw [planarCyclicFan_ray_le_maxCone_iff_fin4] at hj; push Not at hj
    rw [← e.apply_symm_apply ρ', hsum]
    change _ < aRay (e (e.symm ρ'))
    simp only [aRay, Function.comp_apply, Equiv.symm_apply_apply]
    have hcn : ∀ x : Fin 4, cyclicNext x =
        if x = 0 then 1 else if x = 1 then 2 else if x = 2 then 3 else 0 :=
      fun x ↦ by fin_cases x <;> decide
    simp_rw [hcn] at hj ⊢
    generalize e.symm ρ' = j at hj ⊢
    fin_cases k <;> fin_cases j <;> first
      | exact absurd (by decide) hj.1
      | exact absurd (by decide) hj.2
      | (dsimp only [bl1P2CyclicRays, finTwoDet_apply]; norm_num; linarith)

/-- Explicit embedding `G ≃ (ℂˣ)² ↪ (ℂˣ)⁴`, `(t₁, t₂) ↦ (t₁, t₂, t₁, t₁·t₂)` (§5.4.3). -/
theorem bl1P2_coxGroup_mem_range_iff (t : bl1P2Fan.Ray → ℂˣ) :
    t ∈ Set.range (coxGroupToTorus bl1P2Fan) ↔
      ∃ t₁ t₂ : ℂˣ, ∀ k : Fin 4, t (bl1P2Ray k) = ![t₁, t₂, t₁, t₁ * t₂] k := by
  let _ := Fintype.ofFinite bl1P2Fan.Ray; rw [mem_range_coxGroupToTorus_iff]
  have hprod (m : (Fin 2 → ℤ) →+ ℤ) :
      (∏ ρ : bl1P2Fan.Ray, t ρ ^ m (bl1P2Fan.rayGenerator ρ)) =
        t (bl1P2Ray 0) ^ m ![-1, 1] * t (bl1P2Ray 1) ^ m ![0, 1] *
          t (bl1P2Ray 2) ^ m ![1, 0] * t (bl1P2Ray 3) ^ m ![0, -1] := by
    rw [← bl1P2Ray.prod_comp (g := fun ρ ↦ t ρ ^ m (bl1P2Fan.rayGenerator ρ))]
    simp [Fin.prod_univ_four, mul_assoc]
  constructor
  · intro hm
    have hm0 := hm (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 0).toAddMonoidHom
    have hm1 := hm (LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 ↦ ℤ) 1).toAddMonoidHom
    rw [hprod] at hm0 hm1; norm_num at hm0 hm1
    have ht2 : t (bl1P2Ray 2) = t (bl1P2Ray 0) :=
      (eq_of_inv_mul_eq_one (by simpa [mul_assoc] using hm0)).symm
    have ht3 : t (bl1P2Ray 3) = t (bl1P2Ray 0) * t (bl1P2Ray 1) :=
      (mul_inv_eq_one.mp (by simpa [mul_assoc] using hm1)).symm
    exact ⟨t (bl1P2Ray 0), t (bl1P2Ray 1), fun k ↦ by fin_cases k <;> simp [ht2, ht3]⟩
  · rintro ⟨t₁, t₂, ht⟩ m; rw [hprod]
    have h0 : (![t₁, t₂, t₁, t₁ * t₂] : Fin 4 → ℂˣ) 0 = t₁ := rfl
    have h1 : (![t₁, t₂, t₁, t₁ * t₂] : Fin 4 → ℂˣ) 1 = t₂ := rfl
    have h2 : (![t₁, t₂, t₁, t₁ * t₂] : Fin 4 → ℂˣ) 2 = t₁ := rfl
    have h3 : (![t₁, t₂, t₁, t₁ * t₂] : Fin 4 → ℂˣ) 3 = t₁ * t₂ := rfl
    rw [ht 0, ht 1, ht 2, ht 3, h0, h1, h2, h3]
    have hsplit (a b : ℤ) : m ![a, b] = a * m ![1, 0] + b * m ![0, 1] := by
      have hvec : (![a, b] : Fin 2 → ℤ) = a • ![1, 0] + b • ![0, 1] := by
        ext k; fin_cases k <;> simp
      rw [hvec, map_add, map_zsmul, map_zsmul]; simp
    rw [hsplit (-1) 1, hsplit 0 1, hsplit 1 0, hsplit 0 (-1)]
    simp only [zero_mul, zero_add, neg_mul, one_mul, zpow_zero, mul_one, zpow_add, zpow_neg,
      mul_zpow, mul_inv_rev]
    rw [show (t₁ ^ m ![1, 0])⁻¹ * t₁ ^ m ![0, 1] * t₂ ^ m ![0, 1] * t₁ ^ m ![1, 0] *
        ((t₂ ^ m ![0, 1])⁻¹ * (t₁ ^ m ![0, 1])⁻¹) =
        ((t₁ ^ m ![1, 0])⁻¹ * t₁ ^ m ![1, 0]) *
        (t₁ ^ m ![0, 1] * (t₁ ^ m ![0, 1])⁻¹) *
        (t₂ ^ m ![0, 1] * (t₂ ^ m ![0, 1])⁻¹) by ac_rfl]
    simp

/-- Explicit lattice embedding `Γ(G) ≃ ℤ² ↪ ℤ⁴`, `(a, b) ↦ (a, b, a, a + b)` (§5.4.3). -/
theorem bl1P2_oneParam_mem_range_iff (b : bl1P2Fan.Ray →₀ ℤ) :
    b ∈ Set.range (oneParamToRayDivisor bl1P2Fan) ↔
      ∃ a b' : ℤ, ∀ k : Fin 4, b (bl1P2Ray k) = ![a, b', a, a + b'] k := by
  let _ := Fintype.ofFinite bl1P2Fan.Ray
  rw [mem_range_oneParamToRayDivisor_iff, rayRelationMap_apply_fintype,
    ← bl1P2Ray.sum_comp (g := fun ρ ↦ b ρ • bl1P2Fan.rayGenerator ρ)]
  simp only [Fin.sum_univ_four, bl1P2Fan_rayGenerator_bl1P2Ray]
  constructor
  · intro h0; have hc0 := congrFun h0 0; have hc1 := congrFun h0 1; simp at hc0 hc1
    exact ⟨b (bl1P2Ray 0), b (bl1P2Ray 1), fun k ↦ by fin_cases k <;> simp <;> omega⟩
  · rintro ⟨a, b', hb⟩; ext j; fin_cases j <;> simp [hb 0, hb 1, hb 2, hb 3]

/-- Explicit element `(a, b) ↦ (a, b, a, a + b)` of `OneParamEuclidean bl1P2Fan` (§5.4.3). -/
noncomputable def bl1P2OneParamVec (a b : ℝ) : OneParamEuclidean bl1P2Fan :=
  ⟨WithLp.toLp 2 (fun ρ ↦ ![a, b, a, a + b] (bl1P2Ray.symm ρ)), by
    let _ := Fintype.ofFinite bl1P2Fan.Ray
    rw [mem_oneParamEuclideanSubmodule_iff, rayRelationReal_eq_zero_iff_sum]
    intro k; rw [← bl1P2Ray.sum_comp]; fin_cases k <;> simp [Fin.sum_univ_four]⟩

@[simp, grind =]
theorem bl1P2OneParamVec_zero (a b : ℝ) : (bl1P2OneParamVec a b).1.ofLp (bl1P2Ray 0) = a := by
  simp [bl1P2OneParamVec]
@[simp, grind =]
theorem bl1P2OneParamVec_one (a b : ℝ) : (bl1P2OneParamVec a b).1.ofLp (bl1P2Ray 1) = b := by
  simp [bl1P2OneParamVec]
@[simp, grind =]
theorem bl1P2OneParamVec_two (a b : ℝ) : (bl1P2OneParamVec a b).1.ofLp (bl1P2Ray 2) = a := by
  simp [bl1P2OneParamVec]
@[simp, grind =]
theorem bl1P2OneParamVec_three (a b : ℝ) :
    (bl1P2OneParamVec a b).1.ofLp (bl1P2Ray 3) = a + b := by
  simp [bl1P2OneParamVec]

/-- Coordinate evaluation of `bl1P2OneParamVec`. -/
theorem bl1P2OneParamVec_apply (a b : ℝ) (k : Fin 4) :
    (bl1P2OneParamVec a b).1.ofLp (bl1P2Ray k) = ![a, b, a, a + b] k := by simp [bl1P2OneParamVec]

/-- Every element of `OneParamEuclidean bl1P2Fan` is uniquely `bl1P2OneParamVec a b`. -/
theorem exists_unique_bl1P2OneParamVec (v : OneParamEuclidean bl1P2Fan) :
    ∃! p : ℝ × ℝ, v = bl1P2OneParamVec p.1 p.2 := by
  let _ := Fintype.ofFinite bl1P2Fan.Ray
  have hrel := (rayRelationReal_eq_zero_iff_sum bl1P2Fan _).mp
    ((mem_oneParamEuclideanSubmodule_iff bl1P2Fan _).mp v.2)
  have h0 := hrel 0; have h1 := hrel 1; rw [← bl1P2Ray.sum_comp] at h0 h1
  simp only [Fin.sum_univ_four, Finsupp.equivFunOnFinite_symm_apply_apply,
    bl1P2Fan_rayGenerator_bl1P2Ray] at h0 h1
  norm_num at h0 h1
  refine ⟨(v.1.ofLp (bl1P2Ray 0), v.1.ofLp (bl1P2Ray 1)),
    oneParamEuclidean_ext fun ρ ↦ ?_, fun ⟨a, b⟩ h ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases k <;> simp <;> linarith
  · have h' := congrArg (fun w : OneParamEuclidean bl1P2Fan ↦
        (w.1.ofLp (bl1P2Ray 0), w.1.ofLp (bl1P2Ray 1))) h
    simpa using h'.symm

/-- Inner product formula on `Γ(G)_ℝ` for `Bl₁(ℙ²)` (§5.4.3). -/
theorem bl1P2OneParamVec_inner (a b c d : ℝ) :
    ⟪bl1P2OneParamVec a b, bl1P2OneParamVec c d⟫ = 2 * a * c + b * d + (a + b) * (c + d) := by
  let _ := Fintype.ofFinite bl1P2Fan.Ray
  rw [oneParamEuclidean_inner_eq_sum, ← bl1P2Ray.sum_comp]
  simp only [Fin.sum_univ_four, bl1P2OneParamVec_zero, bl1P2OneParamVec_one,
    bl1P2OneParamVec_two, bl1P2OneParamVec_three]; ring

/-- Squared norm formula `‖(a, b)‖² = 3a² + 2ab + 2b²` on `Γ(G)_ℝ` for `Bl₁(ℙ²)`. -/
theorem bl1P2OneParamVec_norm_sq (a b : ℝ) :
    ‖bl1P2OneParamVec a b‖ ^ 2 = 3 * a ^ 2 + 2 * a * b + 2 * b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, bl1P2OneParamVec_inner]; ring

/-- Primitive collections of `Bl₁(ℙ²)` are `{0, 2}` and `{1, 3}` (§5.4.4). -/
theorem bl1P2_isPrimitiveCollection_iff (C : Finset bl1P2Fan.Ray) :
    bl1P2Fan.IsPrimitiveCollection C ↔
      C = {bl1P2Ray 0, bl1P2Ray 2} ∨ C = {bl1P2Ray 1, bl1P2Ray 3} := by
  rw [isPrimitiveCollection_planarCyclicFan_fin4_iff]
  have h0 : bl1P2Ray 0 = planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 2 := rfl
  have h1 : bl1P2Ray 1 = planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 1 := rfl
  have h2 : bl1P2Ray 2 = planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 0 := rfl
  have h3 : bl1P2Ray 3 = planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 3 := rfl
  rw [h0, h1, h2, h3, Finset.pair_comm (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 2)]

/-- Unstable states `𝓛(Bl₁(ℙ²))` consist of the 7 sets `∅, {0}, {2}, {1}, {3}, {0,2}, {1,3}`.
-/
theorem bl1P2_unstableStateFinset_iff (S : Finset bl1P2Fan.Ray) :
    S ∈ unstableStateFinset bl1P2Fan ↔
      S = ∅ ∨ S = {bl1P2Ray 0} ∨ S = {bl1P2Ray 2} ∨ S = {bl1P2Ray 0, bl1P2Ray 2} ∨
        S = {bl1P2Ray 1} ∨ S = {bl1P2Ray 3} ∨ S = {bl1P2Ray 1, bl1P2Ray 3} := by
  rw [mem_unstableStateFinset_planarCyclicFan_fin4_iff]
  have h0 : bl1P2Ray 0 = planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 2 := rfl
  have h1 : bl1P2Ray 1 = planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 1 := rfl
  have h2 : bl1P2Ray 2 = planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 0 := rfl
  have h3 : bl1P2Ray 3 = planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 3 := rfl
  rw [h0, h1, h2, h3, Finset.pair_comm (planarCyclicFanRayEquiv isCyclicPlanarFanRays_bl1P2 2)]
  tauto

private theorem bl1P2_picardToClassReal_divisor (a₀ a₁ : ℝ) :
    let _ := Fintype.ofFinite bl1P2Fan.Ray
    picardToClassReal bl1P2Fan (bl1P2Divisor a₀ a₁) =
      ∑ ρ : bl1P2Fan.Ray, ![a₀, a₁, 0, 0] (bl1P2Ray.symm ρ) •
        ((1 : ℝ) ⊗ₜ[ℤ] bl1P2Fan.coxRayWeight ρ) := by
  dsimp only; rw [← bl1P2Ray.sum_comp, Fin.sum_univ_four]
  simp only [Equiv.symm_apply_apply, bl1P2Divisor, map_add, map_smul, picardToReal_apply,
    picardToClassReal_tmul, picardToClassGroupHom_picardPrimeDivisorOfIsRegular,
    Fan.coxRayWeight_apply]
  have h0 : (![a₀, a₁, 0, 0] : Fin 4 → ℝ) 0 = a₀ := rfl
  have h1 : (![a₀, a₁, 0, 0] : Fin 4 → ℝ) 1 = a₁ := rfl
  have h2 : (![a₀, a₁, 0, 0] : Fin 4 → ℝ) 2 = 0 := rfl
  have h3 : (![a₀, a₁, 0, 0] : Fin 4 → ℝ) 3 = 0 := rfl
  rw [h0, h1, h2, h3, zero_smul, zero_smul, add_zero, add_zero]

private theorem bl1P2_neg_proj_aux (a₀ a₁ x y : ℝ) {Z : Finset bl1P2Fan.Ray}
    (hwZ : bl1P2OneParamVec x y ∈ toricStateSubspace bl1P2Fan Z)
    (horth : ∀ c d : ℝ, bl1P2OneParamVec c d ∈ toricStateSubspace bl1P2Fan Z →
      (a₀ + 3 * x + y) * c + (a₁ + x + 2 * y) * d = 0) :
    -orthProj (toricStateSubspace bl1P2Fan Z)
      (picardRieszDual bl1P2Fan (bl1P2Divisor a₀ a₁)) = bl1P2OneParamVec x y := by
  have hneg : -bl1P2OneParamVec x y = bl1P2OneParamVec (-x) (-y) :=
    oneParamEuclidean_ext fun ρ ↦ by
      obtain ⟨k, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases k <;> simp; ring
  rw [neg_eq_iff_eq_neg, hneg]
  refine orthProj_toricStateSubspace_eq_of (bl1P2_picardToClassReal_divisor a₀ a₁)
    (hneg ▸ (toricStateSubspace bl1P2Fan Z).neg_mem hwZ) fun u hu ↦ ?_
  obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec u
  let _ := Fintype.ofFinite bl1P2Fan.Ray; rw [← bl1P2Ray.sum_comp]
  have heq : (∑ k : Fin 4, (![a₀, a₁, 0, 0] (bl1P2Ray.symm (bl1P2Ray k)) -
        (bl1P2OneParamVec (-x) (-y)).1.ofLp (bl1P2Ray k)) *
      (bl1P2OneParamVec c d).1.ofLp (bl1P2Ray k)) =
      (a₀ + 3 * x + y) * c + (a₁ + x + 2 * y) * d := by
    simp [Fin.sum_univ_four, bl1P2OneParamVec_apply]; ring
  rw [heq]; exact horth c d hu

/-- Potential 1-PS `-χ_D^*` on `Bl₁(ℙ²)` (§5.4.4). -/
noncomputable def bl1P2VecEmpty (a₀ a₁ : ℝ) : OneParamEuclidean bl1P2Fan :=
  bl1P2OneParamVec ((-2 * a₀ + a₁) / 5) ((a₀ - 3 * a₁) / 5)

/-- Potential 1-PS `-Proj_{W_Z} χ_D^*` for `Z ∈ {{0}, {2}, {0,2}}` on `Bl₁(ℙ²)` (§5.4.4). -/
noncomputable def bl1P2VecA (a₁ : ℝ) : OneParamEuclidean bl1P2Fan := bl1P2OneParamVec 0 (-a₁ / 2)

/-- Potential 1-PS `-Proj_{W_1} χ_D^*` on `Bl₁(ℙ²)` (§5.4.4). -/
noncomputable def bl1P2Vec1 (a₀ : ℝ) : OneParamEuclidean bl1P2Fan := bl1P2OneParamVec (-a₀ / 3) 0

/-- Potential 1-PS `-Proj_{W_3} χ_D^*` on `Bl₁(ℙ²)` (§5.4.4). -/
noncomputable def bl1P2Vec3 (a₀ a₁ : ℝ) : OneParamEuclidean bl1P2Fan :=
  bl1P2OneParamVec ((-a₀ + a₁) / 3) ((a₀ - a₁) / 3)

@[simp] theorem bl1P2VecEmpty_norm_sq (a₀ a₁ : ℝ) :
    ‖bl1P2VecEmpty a₀ a₁‖ ^ 2 = (2 * a₀ ^ 2 - 2 * a₀ * a₁ + 3 * a₁ ^ 2) / 5 := by
  rw [bl1P2VecEmpty, bl1P2OneParamVec_norm_sq]; ring
@[simp] theorem bl1P2VecA_norm_sq (a₁ : ℝ) : ‖bl1P2VecA a₁‖ ^ 2 = a₁ ^ 2 / 2 := by
  rw [bl1P2VecA, bl1P2OneParamVec_norm_sq]; ring
@[simp] theorem bl1P2Vec1_norm_sq (a₀ : ℝ) : ‖bl1P2Vec1 a₀‖ ^ 2 = a₀ ^ 2 / 3 := by
  rw [bl1P2Vec1, bl1P2OneParamVec_norm_sq]; ring
@[simp] theorem bl1P2Vec3_norm_sq (a₀ a₁ : ℝ) : ‖bl1P2Vec3 a₀ a₁‖ ^ 2 = (a₀ - a₁) ^ 2 / 3 := by
  rw [bl1P2Vec3, bl1P2OneParamVec_norm_sq]; ring

theorem bl1P2VecEmpty_def (a₀ a₁ : ℝ) :
    bl1P2VecEmpty a₀ a₁ = bl1P2OneParamVec ((-2 * a₀ + a₁) / 5) ((a₀ - 3 * a₁) / 5) := by rfl
theorem bl1P2VecA_def (a₁ : ℝ) : bl1P2VecA a₁ = bl1P2OneParamVec 0 (-a₁ / 2) := by rfl
theorem bl1P2Vec1_def (a₀ : ℝ) : bl1P2Vec1 a₀ = bl1P2OneParamVec (-a₀ / 3) 0 := by rfl
theorem bl1P2Vec3_def (a₀ a₁ : ℝ) :
    bl1P2Vec3 a₀ a₁ = bl1P2OneParamVec ((-a₀ + a₁) / 3) ((a₀ - a₁) / 3) := by rfl

@[simp, grind =] theorem bl1P2VecEmpty_zero (a₀ a₁ : ℝ) :
    (bl1P2VecEmpty a₀ a₁).1.ofLp (bl1P2Ray 0) = (-2 * a₀ + a₁) / 5 := by
  rw [bl1P2VecEmpty_def, bl1P2OneParamVec_zero]
@[simp, grind =] theorem bl1P2VecEmpty_one (a₀ a₁ : ℝ) :
    (bl1P2VecEmpty a₀ a₁).1.ofLp (bl1P2Ray 1) = (a₀ - 3 * a₁) / 5 := by
  rw [bl1P2VecEmpty_def, bl1P2OneParamVec_one]
@[simp, grind =] theorem bl1P2VecEmpty_two (a₀ a₁ : ℝ) :
    (bl1P2VecEmpty a₀ a₁).1.ofLp (bl1P2Ray 2) = (-2 * a₀ + a₁) / 5 := by
  rw [bl1P2VecEmpty_def, bl1P2OneParamVec_two]
@[simp, grind =] theorem bl1P2VecEmpty_three (a₀ a₁ : ℝ) :
    (bl1P2VecEmpty a₀ a₁).1.ofLp (bl1P2Ray 3) = (-a₀ - 2 * a₁) / 5 := by
  rw [bl1P2VecEmpty_def, bl1P2OneParamVec_three]; ring

@[simp, grind =] theorem bl1P2VecA_zero (a₁ : ℝ) :
    (bl1P2VecA a₁).1.ofLp (bl1P2Ray 0) = 0 := by rw [bl1P2VecA_def, bl1P2OneParamVec_zero]
@[simp, grind =] theorem bl1P2VecA_one (a₁ : ℝ) :
    (bl1P2VecA a₁).1.ofLp (bl1P2Ray 1) = -a₁ / 2 := by rw [bl1P2VecA_def, bl1P2OneParamVec_one]
@[simp, grind =] theorem bl1P2VecA_two (a₁ : ℝ) :
    (bl1P2VecA a₁).1.ofLp (bl1P2Ray 2) = 0 := by rw [bl1P2VecA_def, bl1P2OneParamVec_two]
@[simp, grind =] theorem bl1P2VecA_three (a₁ : ℝ) :
    (bl1P2VecA a₁).1.ofLp (bl1P2Ray 3) = -a₁ / 2 := by
  rw [bl1P2VecA_def, bl1P2OneParamVec_three]; ring

@[simp, grind =] theorem bl1P2Vec1_zero (a₀ : ℝ) :
    (bl1P2Vec1 a₀).1.ofLp (bl1P2Ray 0) = -a₀ / 3 := by rw [bl1P2Vec1_def, bl1P2OneParamVec_zero]
@[simp, grind =] theorem bl1P2Vec1_one (a₀ : ℝ) :
    (bl1P2Vec1 a₀).1.ofLp (bl1P2Ray 1) = 0 := by rw [bl1P2Vec1_def, bl1P2OneParamVec_one]
@[simp, grind =] theorem bl1P2Vec1_two (a₀ : ℝ) :
    (bl1P2Vec1 a₀).1.ofLp (bl1P2Ray 2) = -a₀ / 3 := by rw [bl1P2Vec1_def, bl1P2OneParamVec_two]
@[simp, grind =] theorem bl1P2Vec1_three (a₀ : ℝ) :
    (bl1P2Vec1 a₀).1.ofLp (bl1P2Ray 3) = -a₀ / 3 := by
  rw [bl1P2Vec1_def, bl1P2OneParamVec_three]; ring

@[simp, grind =] theorem bl1P2Vec3_zero (a₀ a₁ : ℝ) :
    (bl1P2Vec3 a₀ a₁).1.ofLp (bl1P2Ray 0) = (-a₀ + a₁) / 3 := by
  rw [bl1P2Vec3_def, bl1P2OneParamVec_zero]
@[simp, grind =] theorem bl1P2Vec3_one (a₀ a₁ : ℝ) :
    (bl1P2Vec3 a₀ a₁).1.ofLp (bl1P2Ray 1) = (a₀ - a₁) / 3 := by
  rw [bl1P2Vec3_def, bl1P2OneParamVec_one]
@[simp, grind =] theorem bl1P2Vec3_two (a₀ a₁ : ℝ) :
    (bl1P2Vec3 a₀ a₁).1.ofLp (bl1P2Ray 2) = (-a₀ + a₁) / 3 := by
  rw [bl1P2Vec3_def, bl1P2OneParamVec_two]
@[simp, grind =] theorem bl1P2Vec3_three (a₀ a₁ : ℝ) :
    (bl1P2Vec3 a₀ a₁).1.ofLp (bl1P2Ray 3) = 0 := by
  rw [bl1P2Vec3_def, bl1P2OneParamVec_three]; ring

/-- `-Proj_{W_∅} χ_D^* = -χ_D^* = ((-2a₀ + a₁)/5, (a₀ - 3a₁)/5)` (`\label{chi_ast}`). -/
theorem bl1P2_proj_empty (a₀ a₁ : ℝ) :
    -orthProj (toricStateSubspace bl1P2Fan ∅) (picardRieszDual bl1P2Fan (bl1P2Divisor a₀ a₁)) =
      bl1P2VecEmpty a₀ a₁ :=
  bl1P2_neg_proj_aux a₀ a₁ _ _
    (mem_toricStateSubspace_iff.mpr fun _ h ↦ (Finset.notMem_empty _ h).elim) fun _ _ _ ↦ by ring

/-- `-Proj_{W_Z} χ_D^* = (0, -a₁/2)` for `Z ∈ {{0}, {2}, {0, 2}}` (§5.4.4). -/
theorem bl1P2_proj_A (a₀ a₁ : ℝ) {Z : Finset bl1P2Fan.Ray}
    (hZ : Z = {bl1P2Ray 0} ∨ Z = {bl1P2Ray 2} ∨ Z = {bl1P2Ray 0, bl1P2Ray 2}) :
    -orthProj (toricStateSubspace bl1P2Fan Z) (picardRieszDual bl1P2Fan (bl1P2Divisor a₀ a₁)) =
      bl1P2VecA a₁ := by
  refine bl1P2_neg_proj_aux a₀ a₁ 0 (-a₁ / 2) (mem_toricStateSubspace_iff.mpr fun ρ hρ ↦ ?_)
    fun c _ hcd ↦ ?_
  · rcases hZ with rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hρ
    · subst hρ; simp
    · subst hρ; simp
    · rcases hρ with rfl | rfl <;> simp
  · have hc0 : c = 0 := by
      have hz := mem_toricStateSubspace_iff.mp hcd
      rcases hZ with rfl | rfl | rfl
      · simpa using hz (bl1P2Ray 0) (Finset.mem_singleton_self _)
      · simpa using hz (bl1P2Ray 2) (Finset.mem_singleton_self _)
      · simpa using hz (bl1P2Ray 0) (Finset.mem_insert_self _ _)
    rw [hc0]; ring

/-- `-Proj_{W_1} χ_D^* = (-a₀/3, 0)` (§5.4.4). -/
theorem bl1P2_proj_1 (a₀ a₁ : ℝ) :
    -orthProj (toricStateSubspace bl1P2Fan {bl1P2Ray 1})
      (picardRieszDual bl1P2Fan (bl1P2Divisor a₀ a₁)) = bl1P2Vec1 a₀ :=
  bl1P2_neg_proj_aux a₀ a₁ (-a₀ / 3) 0
    (mem_toricStateSubspace_iff.mpr fun ρ hρ ↦ by rw [Finset.mem_singleton.mp hρ]; simp)
    fun _ d hcd ↦ by
      have hd : d = 0 := by
        simpa using mem_toricStateSubspace_iff.mp hcd (bl1P2Ray 1) (Finset.mem_singleton_self _)
      rw [hd]; ring

/-- `-Proj_{W_3} χ_D^* = ((-a₀ + a₁)/3, (a₀ - a₁)/3)` (§5.4.4). -/
theorem bl1P2_proj_3 (a₀ a₁ : ℝ) :
    -orthProj (toricStateSubspace bl1P2Fan {bl1P2Ray 3})
      (picardRieszDual bl1P2Fan (bl1P2Divisor a₀ a₁)) = bl1P2Vec3 a₀ a₁ :=
  bl1P2_neg_proj_aux a₀ a₁ ((-a₀ + a₁) / 3) ((a₀ - a₁) / 3)
    (mem_toricStateSubspace_iff.mpr fun ρ hρ ↦ by rw [Finset.mem_singleton.mp hρ]; simp; ring)
    fun c d hcd ↦ by
      have hd : c + d = 0 := by
        simpa using mem_toricStateSubspace_iff.mp hcd (bl1P2Ray 3) (Finset.mem_singleton_self _)
      rw [show d = -c by linarith]; ring

/-- The state subspace `W_{13}` vanishes on `Bl₁(ℙ²)` (§5.4.4). -/
theorem bl1P2_subspace_13_eq_bot :
    toricStateSubspace bl1P2Fan {bl1P2Ray 1, bl1P2Ray 3} = ⊥ := by
  rw [eq_bot_iff]; intro v hv
  obtain ⟨⟨c, d⟩, rfl, -⟩ := exists_unique_bl1P2OneParamVec v
  have h1 : d = 0 := by
    simpa using mem_toricStateSubspace_iff.mp hv (bl1P2Ray 1) (Finset.mem_insert_self _ _)
  have h3 : c + d = 0 := by
    simpa using mem_toricStateSubspace_iff.mp hv (bl1P2Ray 3)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hc : c = 0 := by linarith
  subst hc h1; ext ρ; obtain ⟨k, rfl⟩ := bl1P2Ray.surjective ρ; fin_cases k <;> simp

/-- `-Proj_{W_{13}} χ_D^* = 0` since `W_{13} = 0` (§5.4.4). -/
theorem bl1P2_proj_13 (a₀ a₁ : ℝ) :
    -orthProj (toricStateSubspace bl1P2Fan {bl1P2Ray 1, bl1P2Ray 3})
      (picardRieszDual bl1P2Fan (bl1P2Divisor a₀ a₁)) = 0 := by
  rw [bl1P2_subspace_13_eq_bot]; simp

end Bl1P2Example

end Papers.arxiv_2102_02686
