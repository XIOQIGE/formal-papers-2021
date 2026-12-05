module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Henk, Stefan Kuhlmann, Robert
   Weismantel, "On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases",
   arXiv:2110.02893, https://arxiv.org/abs/2110.02893, DOI: https://doi.org/10.1137/21m145416x.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2110_02893.Defs

import PaperLib.LinearAlgebra.Matrix.SmithNormalForm

/-!
# Unimodular Column-Change Invariance of Ray Generators and Hilbert Bases

Formalization of unimodular column-change invariance (`A ↦ A * U` for `U : GL n ℤ`) of
`rayScaleFactor`, `primitiveRayGens`, `normalizedRayGens`, `coneHilbertBasis`,
`IsTrivialHilbertElem`, and `ConeSatisfiesSHC` from Section 3.1 of Henk–Kuhlmann–Weismantel
(`arXiv:2110.02893`, *SIAM J. Discrete Math.* 2022) under standard Lean axioms.

## Main declarations

- `rayScaleFactor_mul_unit`: `rayScaleFactor` invariance under `A ↦ A * U` and `r ↦ U⁻¹ *ᵥ r`.
- `mem_primitiveRayGens_mul_unit_iff`, `mem_normalizedRayGens_mul_unit_iff`,
  `mem_normalizedRayGensReal_mul_unit_iff`: invariance of primitive and normalized extreme-ray
  generators under `U : GL n ℤ`.
- `isTrivialHilbertElem_mul_unit_iff`, `isNontrivialHilbertElem_intLattice_mul_unit_iff`:
  invariance of trivial and nontrivial Hilbert basis element predicates under `U : GL (Fin n) ℤ`.
- `unimodular_hilbert_and_hull`, `coneSatisfiesSHC_mul_unit_iff`: invariance of
  `coneHilbertBasis`, `convexHull (insert 0 normalizedRayGensReal)`, and `ConeSatisfiesSHC`.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

section UnimodularInvariance

private lemma intVecGcd_mulVec_unit {n : Type*} [Fintype n] [DecidableEq n]
    (U : GL n ℤ) (z : n → ℤ) :
    Matrix.intVecGcd ((U : Matrix n n ℤ) *ᵥ z) = Matrix.intVecGcd z := by
  refine Nat.dvd_antisymm ?_ ?_
  · rw [Matrix.dvd_intVecGcd_iff]
    intro i
    have hmul := Matrix.intVecGcd_dvd_mulVec_apply ((↑U⁻¹ : Matrix n n ℤ))
      ((U : Matrix n n ℤ) *ᵥ z) i
    simpa [Matrix.mulVec_mulVec] using hmul
  · rw [Matrix.dvd_intVecGcd_iff]
    intro i
    exact Matrix.intVecGcd_dvd_mulVec_apply (U : Matrix n n ℤ) z i

private lemma isExtremalRayGen_nonnegPointedCone_mul_unit_iff {m n : Type*}
    [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (U : GL n ℤ) (v : n → ℝ) :
    ((A * (U : Matrix n n ℤ)).map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen v ↔
      (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.IsExtremalRayGen
        (((U : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ v) := by
  let U_R : Matrix n n ℝ := (U : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)
  let U_inv_R : Matrix n n ℝ := (↑U⁻¹ : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)
  have hUI : U_inv_R * U_R = 1 := by
    ext i j
    have h := congrFun (congrFun (Units.inv_mul U) i) j
    simpa [U_inv_R, U_R, Matrix.mul_apply, Matrix.one_apply] using
      congrArg (Int.cast : ℤ → ℝ) h
  have hIU : U_R * U_inv_R = 1 := by
    ext i j
    have h := congrFun (congrFun (Units.mul_inv U) i) j
    simpa [U_inv_R, U_R, Matrix.mul_apply, Matrix.one_apply] using
      congrArg (Int.cast : ℤ → ℝ) h
  have hAU : (A * (U : Matrix n n ℤ)).map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) * U_R := by
    ext i j; simp [U_R, Matrix.mul_apply]
  let e_R : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := fun x ↦ U_R *ᵥ x
      map_add' := fun x y ↦ Matrix.mulVec_add U_R x y
      map_smul' := fun c x ↦ Matrix.mulVec_smul U_R c x
      invFun := fun y ↦ U_inv_R *ᵥ y
      left_inv := fun x ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hUI, Matrix.one_mulVec]
      right_inv := fun y ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hIU, Matrix.one_mulVec] }
  let C' := ((A * (U : Matrix n n ℤ)).map (Int.cast : ℤ → ℝ)).nonnegPointedCone
  let C := (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone
  have hmem_iff (x : n → ℝ) : x ∈ C' ↔ e_R x ∈ C := by
    change x ∈ C' ↔ U_R *ᵥ x ∈ C
    rw [Matrix.mem_nonnegPointedCone_iff, Matrix.mem_nonnegPointedCone_iff, hAU,
      Matrix.mulVec_mulVec]
  rw [PointedCone.isExtremalRayGen_iff, PointedCone.isExtremalRayGen_iff]
  refine ⟨fun ⟨hv0, hvC, hext⟩ ↦ ⟨fun h0 ↦ hv0 (e_R.injective (h0.trans e_R.map_zero.symm)),
    (Submodule.span_singleton_le_iff_mem _ _).mpr ((hmem_iff v).mp
      ((Submodule.span_singleton_le_iff_mem _ _).mp hvC)), ?_⟩,
    fun ⟨hv0, hvC, hext⟩ ↦ ⟨fun h0 ↦ hv0 (by change U_R *ᵥ v = 0; rw [h0, Matrix.mulVec_zero]),
      (Submodule.span_singleton_le_iff_mem _ _).mpr ((hmem_iff v).mpr
        ((Submodule.span_singleton_le_iff_mem _ _).mp hvC)), ?_⟩⟩
  · intro x y a hx hy ha hxy
    obtain ⟨t, ht_nn, htv⟩ := PointedCone.mem_hull_singleton.mp hxy
    have hsub := @hext (e_R.symm x) (e_R.symm y) a
      ((hmem_iff _).mpr (by rwa [e_R.apply_symm_apply]))
      ((hmem_iff _).mpr (by rwa [e_R.apply_symm_apply])) ha
      (PointedCone.mem_hull_singleton.mpr ⟨t, ht_nn, by
        apply e_R.injective
        rw [map_smul, map_add, map_smul, e_R.apply_symm_apply, e_R.apply_symm_apply]
        exact htv⟩)
    obtain ⟨s, hs_nn, hsv⟩ := PointedCone.mem_hull_singleton.mp hsub
    refine PointedCone.mem_hull_singleton.mpr ⟨s, hs_nn, ?_⟩
    have hres := congrArg e_R hsv
    rw [map_smul, e_R.apply_symm_apply] at hres
    exact hres
  · intro x y a hx hy ha hxy
    obtain ⟨t, ht_nn, htv⟩ := PointedCone.mem_hull_singleton.mp hxy
    have hsub := @hext (e_R x) (e_R y) a ((hmem_iff x).mp hx) ((hmem_iff y).mp hy) ha
      (PointedCone.mem_hull_singleton.mpr ⟨t, ht_nn, by
        have h' := congrArg e_R htv
        rw [map_smul, map_add, map_smul] at h'
        exact h'⟩)
    obtain ⟨s, hs_nn, hsv⟩ := PointedCone.mem_hull_singleton.mp hsub
    refine PointedCone.mem_hull_singleton.mpr ⟨s, hs_nn, ?_⟩
    apply e_R.injective
    rw [map_smul]
    exact hsv

/-- Right multiplication by a unimodular matrix `U : GL n ℤ` preserves `rayScaleFactor` along
the induced action `r ↦ U *ᵥ r`. -/
theorem rayScaleFactor_mul_unit {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (U : GL n ℤ) (r : n → ℤ) :
    (A * (U : Matrix n n ℤ)).rayScaleFactor r = A.rayScaleFactor ((U : Matrix n n ℤ) *ᵥ r) := by
  classical
  rw [Matrix.rayScaleFactor_def, Matrix.rayScaleFactor_def]
  have hsub_eq (e : Fin (Fintype.card n - 1) ↪ m) :
      (A * (U : Matrix n n ℤ)).submatrix e id = A.submatrix e id * (U : Matrix n n ℤ) := by
    ext i j; simp [Matrix.mul_apply]
  have hfilter :
      (Finset.univ.filter fun e : Fin (Fintype.card n - 1) ↪ m ↦
          ((A * (U : Matrix n n ℤ)).submatrix e id) *ᵥ r = 0) =
        Finset.univ.filter fun e : Fin (Fintype.card n - 1) ↪ m ↦
          (A.submatrix e id) *ᵥ ((U : Matrix n n ℤ) *ᵥ r) = 0 := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsub_eq e, Matrix.mulVec_mulVec]
  rw [hfilter]
  refine Finset.sup_congr rfl fun e _ ↦ ?_
  rw [hsub_eq e, Matrix.minorGcd_mul_unit]

/-- Primitive extreme-ray generator invariance under unimodular column change `A ↦ A * U`. -/
theorem mem_primitiveRayGens_mul_unit_iff {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (U : GL n ℤ) (r : n → ℤ) :
    r ∈ (A * (U : Matrix n n ℤ)).primitiveRayGens ↔
      (U : Matrix n n ℤ) *ᵥ r ∈ A.primitiveRayGens := by
  simp only [Matrix.mem_primitiveRayGens_iff, Matrix.isPrimitiveIntVec_iff]
  rw [intVecGcd_mulVec_unit U r]
  refine and_congr Iff.rfl ?_
  have hcast : (fun j ↦ (((U : Matrix n n ℤ) *ᵥ r) j : ℝ)) =
      ((U : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (r j : ℝ) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [hcast]
  exact isExtremalRayGen_nonnegPointedCone_mul_unit_iff A U (fun j ↦ (r j : ℝ))

/-- Normalized integer extreme-ray generator invariance under unimodular column change
`A ↦ A * U`. -/
theorem mem_normalizedRayGens_mul_unit_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (U : GL n ℤ) (u : n → ℤ) :
    u ∈ (A * (U : Matrix n n ℤ)).normalizedRayGens ↔
      (U : Matrix n n ℤ) *ᵥ u ∈ A.normalizedRayGens := by
  simp only [Matrix.mem_normalizedRayGens_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(U : Matrix n n ℤ) *ᵥ r, (mem_primitiveRayGens_mul_unit_iff A U r).mp hr, ?_⟩
    rw [rayScaleFactor_mul_unit A U r, Matrix.mulVec_smul]
  · rintro ⟨r', hr', h_eq⟩
    let r : n → ℤ := (↑U⁻¹ : Matrix n n ℤ) *ᵥ r'
    have hr_mul : (U : Matrix n n ℤ) *ᵥ r = r' := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv U, Matrix.one_mulVec]
    refine ⟨r, (mem_primitiveRayGens_mul_unit_iff A U r).mpr (hr_mul ▸ hr'), ?_⟩
    have hmul : (U : Matrix n n ℤ) *ᵥ (((A * (U : Matrix n n ℤ)).rayScaleFactor r : ℤ) • r) =
        (U : Matrix n n ℤ) *ᵥ u := by
      rw [Matrix.mulVec_smul, rayScaleFactor_mul_unit A U r, hr_mul, h_eq]
    calc ((A * (U : Matrix n n ℤ)).rayScaleFactor r : ℤ) • r
        = ((↑U⁻¹ : Matrix n n ℤ) * (U : Matrix n n ℤ)) *ᵥ
            (((A * (U : Matrix n n ℤ)).rayScaleFactor r : ℤ) • r) := by simp
      _ = (↑U⁻¹ : Matrix n n ℤ) *ᵥ
            ((U : Matrix n n ℤ) *ᵥ (((A * (U : Matrix n n ℤ)).rayScaleFactor r : ℤ) • r)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (↑U⁻¹ : Matrix n n ℤ) *ᵥ ((U : Matrix n n ℤ) *ᵥ u) := by rw [hmul]
      _ = ((↑U⁻¹ : Matrix n n ℤ) * (U : Matrix n n ℤ)) *ᵥ u := Matrix.mulVec_mulVec _ _ _
      _ = u := by simp

/-- Real-space normalized extreme-ray generator invariance under unimodular column change. -/
theorem mem_normalizedRayGensReal_mul_unit_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℤ) (U : GL n ℤ) (v : n → ℝ) :
    v ∈ (A * (U : Matrix n n ℤ)).normalizedRayGensReal ↔
      ((U : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ v ∈ A.normalizedRayGensReal := by
  simp only [Matrix.mem_normalizedRayGensReal_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(U : Matrix n n ℤ) *ᵥ u, (mem_normalizedRayGens_mul_unit_iff A U u).mp hu, ?_⟩
    ext i; simp [Matrix.mulVec, dotProduct]
  · rintro ⟨u', hu', hu'_eq⟩
    let u : n → ℤ := (↑U⁻¹ : Matrix n n ℤ) *ᵥ u'
    have hu_mul : (U : Matrix n n ℤ) *ᵥ u = u' := by
      rw [Matrix.mulVec_mulVec, Units.mul_inv U, Matrix.one_mulVec]
    refine ⟨u, (mem_normalizedRayGens_mul_unit_iff A U u).mpr (hu_mul ▸ hu'), ?_⟩
    have hcast : ((U : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (u j : ℝ)) =
        ((U : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ v := by
      rw [← hu'_eq]
      ext i
      have hi := congrArg (Int.cast : ℤ → ℝ) (congrFun hu_mul i)
      simpa [Matrix.mulVec, dotProduct] using hi
    have hinv := congrArg (((↑U⁻¹ : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ ·) hcast
    have hUI : ((↑U⁻¹ : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)) *
        ((U : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)) = 1 := by
      ext r c
      have h1 := congrFun (congrFun (Units.inv_mul U) r) c
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (Int.cast : ℤ → ℝ) h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUI, Matrix.one_mulVec, Matrix.one_mulVec]
      at hinv
    exact hinv

/-- Trivial Hilbert basis element predicate invariance under unimodular column change `A ↦ A * U`.
-/
theorem isTrivialHilbertElem_mul_unit_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (U : GL (Fin n) ℤ) (v : Fin n → ℝ) :
    IsTrivialHilbertElem (A * (U : Matrix (Fin n) (Fin n) ℤ)) v ↔
      IsTrivialHilbertElem A (((U : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ v) := by
  rw [isTrivialHilbertElem_def, isTrivialHilbertElem_def]
  exact isExtremalRayGen_nonnegPointedCone_mul_unit_iff A U v

/-- Simultaneous invariance of `coneHilbertBasis` and the convex hull of normalized extreme-ray
generators (with `0`) under unimodular column change `A ↦ A * U`. -/
theorem unimodular_hilbert_and_hull {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (U : GL n ℤ) :
    let U_inv_R : Matrix n n ℝ := (↑U⁻¹ : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)
    (∀ h : n → ℝ,
      h ∈ Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone
        (Optimization.intLatticeReal n) ↔
      U_inv_R *ᵥ h ∈ Optimization.coneHilbertBasis
        ((A * (U : Matrix n n ℤ)).map (Int.cast : ℤ → ℝ)).nonnegCone
        (Optimization.intLatticeReal n)) ∧
    (∀ h : n → ℝ,
      h ∈ convexHull ℝ (insert (0 : n → ℝ) A.normalizedRayGensReal) ↔
      U_inv_R *ᵥ h ∈ convexHull ℝ
        (insert (0 : n → ℝ) (A * (U : Matrix n n ℤ)).normalizedRayGensReal)) := by
  intro U_inv_R
  let U_R : Matrix n n ℝ := (U : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)
  have hUI : U_inv_R * U_R = 1 := by
    ext i j
    have h := congrFun (congrFun (Units.inv_mul U) i) j
    simpa [U_inv_R, U_R, Matrix.mul_apply, Matrix.one_apply] using
      congrArg (Int.cast : ℤ → ℝ) h
  have hIU : U_R * U_inv_R = 1 := by
    ext i j
    have h := congrFun (congrFun (Units.mul_inv U) i) j
    simpa [U_inv_R, U_R, Matrix.mul_apply, Matrix.one_apply] using
      congrArg (Int.cast : ℤ → ℝ) h
  have hAU : (A * (U : Matrix n n ℤ)).map (Int.cast : ℤ → ℝ) =
      A.map (Int.cast : ℤ → ℝ) * U_R := by
    ext i j; simp [U_R, Matrix.mul_apply]
  let e_R : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := fun x ↦ U_R *ᵥ x
      map_add' := fun x y ↦ Matrix.mulVec_add U_R x y
      map_smul' := fun c x ↦ Matrix.mulVec_smul U_R c x
      invFun := fun y ↦ U_inv_R *ᵥ y
      left_inv := fun x ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hUI, Matrix.one_mulVec]
      right_inv := fun y ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hIU, Matrix.one_mulVec] }
  have hcone :
      (e_R '' ((A * (U : Matrix n n ℤ)).map (Int.cast : ℤ → ℝ)).nonnegCone) =
        (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨e_R.symm y, ?_, e_R.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [Matrix.mem_nonnegCone_iff] at hx ⊢
      simpa [e_R, hAU, Matrix.mulVec_mulVec] using hx
    · rw [Matrix.mem_nonnegCone_iff] at hy ⊢
      change 0 ≤ (A * (U : Matrix n n ℤ)).map (Int.cast : ℤ → ℝ) *ᵥ (U_inv_R *ᵥ y)
      rw [hAU, Matrix.mulVec_mulVec, Matrix.mul_assoc, hIU, Matrix.mul_one]
      exact hy
  have hlat :
      (Optimization.intLatticeReal n).map e_R.toAddEquiv.toAddMonoidHom =
        Optimization.intLatticeReal n := by
    ext y
    simp only [AddSubgroup.mem_map, Optimization.mem_intLatticeReal_iff, mem_intPoints_iff]
    refine ⟨?_, fun hz ↦ ⟨e_R.symm y, ?_, e_R.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩ i
      choose z hz using hx
      refine ⟨((U : Matrix n n ℤ) *ᵥ z) i, ?_⟩
      change _ = (U_R *ᵥ x) i
      simp only [U_R, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hz j]
    · choose z hz using hz
      refine fun i ↦ ⟨((↑U⁻¹ : Matrix n n ℤ) *ᵥ z) i, ?_⟩
      change _ = (U_inv_R *ᵥ y) i
      simp only [U_inv_R, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hz j]
  have hhb :
      Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone
          (Optimization.intLatticeReal n) =
        e_R '' Optimization.coneHilbertBasis
          ((A * (U : Matrix n n ℤ)).map (Int.cast : ℤ → ℝ)).nonnegCone
          (Optimization.intLatticeReal n) := by
    have h := Optimization.coneHilbertBasis_map_addEquiv e_R.toAddEquiv
      ((A * (U : Matrix n n ℤ)).map (Int.cast : ℤ → ℝ)).nonnegCone (Optimization.intLatticeReal n)
    change Optimization.coneHilbertBasis (e_R '' _)
        (AddSubgroup.map e_R.toAddEquiv.toAddMonoidHom _) = e_R '' _ at h
    rw [hcone, hlat] at h
    exact h
  have hgens : A.normalizedRayGensReal =
      e_R '' (A * (U : Matrix n n ℤ)).normalizedRayGensReal := by
    ext v
    refine ⟨fun hv ↦ ⟨e_R.symm v,
      (mem_normalizedRayGensReal_mul_unit_iff A U (e_R.symm v)).mpr ?_,
      e_R.apply_symm_apply v⟩, ?_⟩
    · change e_R (e_R.symm v) ∈ A.normalizedRayGensReal
      rwa [e_R.apply_symm_apply]
    · rintro ⟨w, hw, rfl⟩
      exact (mem_normalizedRayGensReal_mul_unit_iff A U w).mp hw
  have hhull :
      convexHull ℝ (insert (0 : n → ℝ) A.normalizedRayGensReal) =
        e_R '' convexHull ℝ
          (insert (0 : n → ℝ) (A * (U : Matrix n n ℤ)).normalizedRayGensReal) := by
    rw [hgens]
    conv_lhs => rw [← e_R.map_zero]
    rw [← Set.image_insert_eq]
    exact (e_R.toLinearMap.image_convexHull _).symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · change h ∈ Optimization.coneHilbertBasis _ _ ↔ e_R.symm h ∈ Optimization.coneHilbertBasis _ _
    rw [hhb]
    refine ⟨fun ⟨h', hh', heq⟩ ↦ ?_, fun hmem ↦ ⟨e_R.symm h, hmem, e_R.apply_symm_apply h⟩⟩
    have : h' = e_R.symm h := by rw [← heq, e_R.symm_apply_apply]
    rwa [← this]
  · change h ∈ convexHull ℝ _ ↔ e_R.symm h ∈ convexHull ℝ _
    rw [hhull]
    refine ⟨fun ⟨h', hh', heq⟩ ↦ ?_, fun hmem ↦ ⟨e_R.symm h, hmem, e_R.apply_symm_apply h⟩⟩
    have : h' = e_R.symm h := by rw [← heq, e_R.symm_apply_apply]
    rwa [← this]

/-- Nontrivial Hilbert basis element invariance under unimodular column change `A ↦ A * U`
for `intLattice n`. -/
theorem isNontrivialHilbertElem_intLattice_mul_unit_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (U : GL (Fin n) ℤ) (h : Fin n → ℝ) :
    IsNontrivialHilbertElem A (intLattice n) h ↔
      IsNontrivialHilbertElem (A * (U : Matrix (Fin n) (Fin n) ℤ)) (intLattice n)
        (((↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ h) := by
  let U_R : Matrix (Fin n) (Fin n) ℝ := (U : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)
  let U_inv_R : Matrix (Fin n) (Fin n) ℝ :=
    (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)
  have hUI : U_R * U_inv_R = 1 := by
    ext i j
    have h1 := congrFun (congrFun (Units.mul_inv U) i) j
    simpa [U_R, U_inv_R, Matrix.mul_apply, Matrix.one_apply] using
      congrArg (Int.cast : ℤ → ℝ) h1
  have hback : U_R *ᵥ (U_inv_R *ᵥ h) = h := by
    rw [Matrix.mulVec_mulVec, hUI, Matrix.one_mulVec]
  obtain ⟨hhb, _⟩ := unimodular_hilbert_and_hull A U
  rw [isNontrivialHilbertElem_def, isNontrivialHilbertElem_def, intLattice_def,
    ← Optimization.mem_coneHilbertBasis_iff, ← Optimization.mem_coneHilbertBasis_iff,
    isTrivialHilbertElem_mul_unit_iff A U (U_inv_R *ᵥ h), hback]
  exact and_congr (hhb h) Iff.rfl

/-- **Unimodular column-change invariance**: `ConeSatisfiesSHC` is invariant under multiplying `A`
on the right by any unimodular matrix `U : GL n ℤ`. -/
theorem coneSatisfiesSHC_mul_unit_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℤ) (U : GL n ℤ) :
    Optimization.ConeSatisfiesSHC A ↔
      Optimization.ConeSatisfiesSHC (A * (U : Matrix n n ℤ)) := by
  obtain ⟨hhb, hhull⟩ := unimodular_hilbert_and_hull A U
  let U_R : Matrix n n ℝ := (U : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)
  let U_inv_R : Matrix n n ℝ := (↑U⁻¹ : Matrix n n ℤ).map (Int.cast : ℤ → ℝ)
  have hUI : U_inv_R * U_R = 1 := by
    ext i j
    have h1 := congrFun (congrFun (Units.inv_mul U) i) j
    simpa [U_inv_R, U_R, Matrix.mul_apply, Matrix.one_apply] using
      congrArg (Int.cast : ℤ → ℝ) h1
  rw [Optimization.coneSatisfiesSHC_iff, Optimization.coneSatisfiesSHC_iff]
  constructor <;> intro hSHC h hh
  · have h_id : U_inv_R *ᵥ (U_R *ᵥ h) = h := by
      rw [Matrix.mulVec_mulVec, hUI, Matrix.one_mulVec]
    have hh_orig := (hhb (U_R *ᵥ h)).mpr (h_id.symm ▸ hh)
    have hcv := (hhull (U_R *ᵥ h)).mp (hSHC (U_R *ᵥ h) hh_orig)
    rwa [h_id] at hcv
  · exact (hhull h).mpr (hSHC (U_inv_R *ᵥ h) ((hhb h).mp hh))

end UnimodularInvariance

end Papers.arxiv_2110_02893
