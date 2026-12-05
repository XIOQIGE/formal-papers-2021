module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shara Balakrishnan, Aqib Hasnain, Rob
   Egbert, Enoch Yeung, "The Effect of Sensor Fusion on Data-Driven Learning of Koopman
   Operators", arXiv:2106.15091, https://arxiv.org/abs/2106.15091. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2106_15091.Defs
public import Papers.arxiv_2106_15091.EquivalenceAndScaling
public import Papers.arxiv_2106_15091.ExamplesAndErrata

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Affine Standardization Scaling, Unit Eigenvalues, and Section 5 Non-Vacuity

Formalization of Section 5.2 of *The Effect of Sensor Fusion on Data-Driven Learning of Koopman
Operators* (`arXiv:2106.15091`, Proposition 3) together with concrete intended-domain non-vacuity
witnesses for Section 5 (Proposition 2, Theorem 3, and Proposition 3):

1. **Affine smooth diffeomorphic conjugacy and Proposition 3 API**:
   `prop3AffineDiffeo`, `prop3StateAffineDiffeo_isSmoothConjugacy`, and field/evaluation equations
   for `prop3AffineMap`, `prop3AffineInv`, `prop3ScaledSet`, `prop3ScaledDyn`, and
   `repairedScaledOCKoopmanRep`.
2. **Unit eigenvalue theorem (`λ = 1`) for affine-scaled OC-KO matrices**:
   `prop3ScaledK_det_one_sub_eq_zero`, `prop3ScaledK_hasEigenvalue_one`,
   `prop3ScaledK_exists_fixed_eigenvector`, and the packaged Proposition 3 statement
   `affine_scaling_ockoopman`.
3. **Intended-domain non-vacuity on Example 1 (`ex1Dyn`, `ex1Output`)**:
   - Proposition 2 chart completion around `![1, 1]` for `x₀ * x₁`
     (`ex1_prop2_coordinate_chart_nonvacuity`);
   - Theorem 3 direct-to-sequential OC-KO splitting on a non-sparse sheared 5-dimensional
     representation of the finite-closure system (`ex1_thm3_equivalence_nonvacuity`);
   - Proposition 3 affine standardization on the finite-closure benchmark producing a 6-dimensional
     OC-KO with unit eigenvalue `1` (`ex1_prop3_scaled_nonvacuity`).

## Main declarations

- `Papers.arxiv_2106_15091.prop3AffineDiffeo`,
  `Papers.arxiv_2106_15091.prop3StateAffineDiffeo_isSmoothConjugacy`,
  `Papers.arxiv_2106_15091.prop3ScaledK_det_one_sub_eq_zero`,
  `Papers.arxiv_2106_15091.prop3ScaledK_hasEigenvalue_one`,
  `Papers.arxiv_2106_15091.prop3ScaledK_exists_fixed_eigenvector`,
  `Papers.arxiv_2106_15091.affine_scaling_ockoopman`.
- `Papers.arxiv_2106_15091.ex1_prop2_coordinate_chart_nonvacuity`,
  `Papers.arxiv_2106_15091.ex1_thm3_equivalence_nonvacuity`,
  `Papers.arxiv_2106_15091.ex1_prop3_scaled_nonvacuity`.

## Source correspondence

- `sections/5_ocdeepDMD.tex`: Section 5.2 standardization and unit-eigenvalue statement.
- `theorems/theorem_scaling.tex`: Proposition 3 (repaired Equations (34) and (35)).
- `example_systems/system_theoretical_closure.tex`: standardized 6-dimensional benchmark and
  unit eigenvalue `λ = 1`.

## Formalization notes

- For the printed sign discrepancies in the `(2, 3)` block of `K̃` and third block of `W̃_h` in
  Equations (34)–(35) (`theorems/theorem_scaling.tex`), see `prop3_printed_sign_counterexample`
  in `ExamplesAndErrata` and `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2106_15091

/-! ### 1. Affine Smooth Diffeomorphism, Conjugacy, and Unit Eigenvalue (Proposition 3) -/

section Proposition3Scaling

/-- Pointwise left inverse `prop3AffineInv P b (prop3AffineMap P b x) = x` when `IsUnit P.det`. -/
theorem prop3AffineInv_prop3AffineMap {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det)
    (b x : Fin n → ℝ) :
    prop3AffineInv P b (prop3AffineMap P b x) = x := by
  rw [prop3AffineInv_def, prop3AffineMap_def, add_sub_cancel_right, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec]

/-- Pointwise right inverse `prop3AffineMap P b (prop3AffineInv P b z) = z` when `IsUnit P.det`. -/
theorem prop3AffineMap_prop3AffineInv {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det)
    (b z : Fin n → ℝ) :
    prop3AffineMap P b (prop3AffineInv P b z) = z := by
  rw [prop3AffineMap_def, prop3AffineInv_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP,
    Matrix.one_mulVec, sub_add_cancel]

/-- Membership characterization for `prop3ScaledSet P b M` when `IsUnit P.det`. -/
theorem mem_prop3ScaledSet_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det)
    (b : Fin n → ℝ) (M : Set (Fin n → ℝ)) (z : Fin n → ℝ) :
    z ∈ prop3ScaledSet P b M ↔ prop3AffineInv P b z ∈ M := by
  rw [prop3ScaledSet_def]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [prop3AffineInv_prop3AffineMap hP b x]
  · intro hz
    exact ⟨prop3AffineInv P b z, hz, prop3AffineMap_prop3AffineInv hP b z⟩

/-- Forward-invariance preservation under `prop3ScaledDyn P b f`. -/
theorem prop3ScaledDyn_mapsTo {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsUnit P.det)
    (b : Fin n → ℝ) {M : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Set.MapsTo f M M) :
    Set.MapsTo (prop3ScaledDyn P b f) (prop3ScaledSet P b M) (prop3ScaledSet P b M) := by
  rintro z hz
  rw [mem_prop3ScaledSet_iff hP] at hz ⊢
  rw [prop3ScaledDyn_def, prop3AffineInv_prop3AffineMap hP]
  exact hf hz

/-- Smooth (`C^∞`) affine diffeomorphism `x ↦ P *ᵥ x + b` on `Fin n → ℝ` for invertible `P`. -/
noncomputable def prop3AffineDiffeo {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det)
    (b : Fin n → ℝ) :
    (Fin n → ℝ) ≃ₘ^⊤⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ (Fin n → ℝ) :=
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toLinearMap := P.mulVecLin
      invFun := P⁻¹.mulVec
      left_inv := fun x ↦ by
        change P⁻¹ *ᵥ (P *ᵥ x) = x
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec]
      right_inv := fun z ↦ by
        change P *ᵥ (P⁻¹ *ᵥ z) = z
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hP, Matrix.one_mulVec] }
  (linearEquivToSmoothDiffeo e).trans (Diffeomorph.smulAdd ⊤ (1 : ℝ) b one_ne_zero)

/-- Forward evaluation of `prop3AffineDiffeo`. -/
@[simp, grind =]
theorem prop3AffineDiffeo_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det)
    (b x : Fin n → ℝ) :
    prop3AffineDiffeo P hP b x = prop3AffineMap P b x := by
  rw [prop3AffineDiffeo]
  change Diffeomorph.smulAdd ⊤ (1 : ℝ) b one_ne_zero (linearEquivToSmoothDiffeo _ x) =
    prop3AffineMap P b x
  rw [Diffeomorph.smulAdd_apply, one_smul, linearEquivToSmoothDiffeo_apply, prop3AffineMap_def]
  rfl

/-- Inverse evaluation of `prop3AffineDiffeo`. -/
@[simp, grind =]
theorem prop3AffineDiffeo_symm_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det)
    (b z : Fin n → ℝ) :
    (prop3AffineDiffeo P hP b).symm z = prop3AffineInv P b z := by
  rw [prop3AffineDiffeo]
  change (linearEquivToSmoothDiffeo _).symm
      ((Diffeomorph.smulAdd ⊤ (1 : ℝ) b one_ne_zero).symm z) =
    prop3AffineInv P b z
  rw [Diffeomorph.smulAdd_symm_apply, inv_one, one_smul, linearEquivToSmoothDiffeo_symm_apply,
    prop3AffineInv_def]
  rfl

/-- `prop3AffineDiffeo P hP b` is a `C^∞` smooth conjugacy from `f` to `prop3ScaledDyn P b f`. -/
theorem prop3StateAffineDiffeo_isSmoothConjugacy {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : IsUnit P.det) (b : Fin n → ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    (prop3AffineDiffeo P hP b).IsSmoothConjugacy f (prop3ScaledDyn P b f) := by
  rw [Diffeomorph.isSmoothConjugacy_iff]
  intro x
  rw [prop3AffineDiffeo_apply, prop3ScaledDyn_def, prop3AffineDiffeo_apply,
    prop3AffineInv_prop3AffineMap hP]

/-- Observable vector field of `repairedScaledOCKoopmanRep`. -/
@[simp, grind =]
theorem repairedScaledOCKoopmanRep_ψ {n m p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h (n + m)) (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (hψ : R.ψ = stateInclusiveObs φ)
    (K₁₁ : Matrix (Fin n) (Fin n) ℝ) (K₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (K₂₁ : Matrix (Fin m) (Fin n) ℝ) (K₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (Wh₁ : Matrix (Fin p) (Fin n) ℝ) (Wh₂ : Matrix (Fin p) (Fin m) ℝ)
    (hK : R.K = (Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)
    (hWh : R.Wh = (Matrix.fromCols Wh₁ Wh₂).submatrix id finSumFinEquiv.symm)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (b : Fin n → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (c : Fin p → ℝ) :
    (repairedScaledOCKoopmanRep R φ hψ K₁₁ K₁₂ K₂₁ K₂₂ Wh₁ Wh₂ hK hWh P hP b Q c).ψ =
      prop3ScaledObs P b φ := rfl

/-- Koopman matrix field of `repairedScaledOCKoopmanRep`. -/
@[simp, grind =]
theorem repairedScaledOCKoopmanRep_K {n m p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h (n + m)) (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (hψ : R.ψ = stateInclusiveObs φ)
    (K₁₁ : Matrix (Fin n) (Fin n) ℝ) (K₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (K₂₁ : Matrix (Fin m) (Fin n) ℝ) (K₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (Wh₁ : Matrix (Fin p) (Fin n) ℝ) (Wh₂ : Matrix (Fin p) (Fin m) ℝ)
    (hK : R.K = (Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)
    (hWh : R.Wh = (Matrix.fromCols Wh₁ Wh₂).submatrix id finSumFinEquiv.symm)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (b : Fin n → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (c : Fin p → ℝ) :
    (repairedScaledOCKoopmanRep R φ hψ K₁₁ K₁₂ K₂₁ K₂₂ Wh₁ Wh₂ hK hWh P hP b Q c).K =
      prop3ScaledK (-1) P K₁₁ K₁₂ K₂₁ K₂₂ b := rfl

/-- Output matrix field of `repairedScaledOCKoopmanRep`. -/
@[simp, grind =]
theorem repairedScaledOCKoopmanRep_Wh {n m p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h (n + m)) (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (hψ : R.ψ = stateInclusiveObs φ)
    (K₁₁ : Matrix (Fin n) (Fin n) ℝ) (K₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (K₂₁ : Matrix (Fin m) (Fin n) ℝ) (K₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (Wh₁ : Matrix (Fin p) (Fin n) ℝ) (Wh₂ : Matrix (Fin p) (Fin m) ℝ)
    (hK : R.K = (Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)
    (hWh : R.Wh = (Matrix.fromCols Wh₁ Wh₂).submatrix id finSumFinEquiv.symm)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (b : Fin n → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (c : Fin p → ℝ) :
    (repairedScaledOCKoopmanRep R φ hψ K₁₁ K₁₂ K₂₁ K₂₂ Wh₁ Wh₂ hK hWh P hP b Q c).Wh =
      prop3ScaledWh (-1) P Q Wh₁ Wh₂ b c := rfl

/-- The affine-scaled Koopman matrix has `(1 - K̃).det = 0`, matching the unit eigenvalue induced by
the constant observable `1`. -/
theorem prop3ScaledK_det_one_sub_eq_zero {n m : ℕ} (sgn : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (K₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (K₁₂ : Matrix (Fin n) (Fin m) ℝ) (K₂₁ : Matrix (Fin m) (Fin n) ℝ)
    (K₂₂ : Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ) :
    (1 - prop3ScaledK sgn P K₁₁ K₁₂ K₂₁ K₂₂ b).det = 0 := by
  let Ktilde := prop3ScaledK sgn P K₁₁ K₁₂ K₂₁ K₂₂ b
  have heig : (Ktildeᵀ - 1) *ᵥ Pi.single (Fin.last (n + m)) 1 = 0 :=
    prop3ScaledK_transpose_sub_one_mulVec_last sgn P K₁₁ K₁₂ K₂₁ K₂₂ b
  have hnotinj : ¬ Function.Injective (Ktildeᵀ - 1).mulVec := by
    intro hinj
    have h0 := hinj (heig.trans (Matrix.mulVec_zero (Ktildeᵀ - 1)).symm)
    have h1 := congrFun h0 (Fin.last (n + m))
    simp at h1
  have hnotunit : ¬ IsUnit (Ktildeᵀ - 1).det := fun hu ↦
    hnotinj (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu))
  have hdetT : (Ktildeᵀ - 1).det = 0 := by
    by_contra hne
    exact hnotunit (Ne.isUnit hne)
  have htr : Ktildeᵀ - 1 = (Ktilde - 1)ᵀ := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  have hdet_sub : (Ktilde - 1).det = 0 := by
    rw [htr, Matrix.det_transpose] at hdetT
    exact hdetT
  have hneg : 1 - Ktilde = - (Ktilde - 1) := by abel
  rw [hneg, Matrix.det_neg, hdet_sub, mul_zero]

/-- `1` is an eigenvalue of `Matrix.toLin' (prop3ScaledK sgn P K₁₁ K₁₂ K₂₁ K₂₂ b)` and there exists
a nonzero fixed eigenvector `v` with `K̃ *ᵥ v = v`. -/
theorem prop3ScaledK_exists_fixed_eigenvector {n m : ℕ} (sgn : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (K₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (K₁₂ : Matrix (Fin n) (Fin m) ℝ) (K₂₁ : Matrix (Fin m) (Fin n) ℝ)
    (K₂₂ : Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ) :
    ∃ v : Fin (n + m + 1) → ℝ, v ≠ 0 ∧ prop3ScaledK sgn P K₁₁ K₁₂ K₂₁ K₂₂ b *ᵥ v = v := by
  let Ktilde := prop3ScaledK sgn P K₁₁ K₁₂ K₂₁ K₂₂ b
  have hdet0 : (1 - Ktilde).det = 0 :=
    prop3ScaledK_det_one_sub_eq_zero sgn P K₁₁ K₁₂ K₂₁ K₂₂ b
  have hnotinj : ¬ Function.Injective (1 - Ktilde).mulVec := by
    intro hinj
    have hu := (Matrix.isUnit_iff_isUnit_det (1 - Ktilde)).mp
      (Matrix.mulVec_injective_iff_isUnit.mp hinj)
    rw [hdet0] at hu
    exact not_isUnit_zero hu
  have hker : LinearMap.ker (Matrix.toLin' (1 - Ktilde)) ≠ ⊥ := by
    intro hbot
    exact hnotinj ((LinearMap.ker_eq_bot).mp hbot)
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_zero] at hv_mem
  exact ⟨v, hv_ne, hv_mem.symm⟩

/-- `1` is an eigenvalue of the linear operator `Matrix.toLin' (prop3ScaledK ...)`. -/
theorem prop3ScaledK_hasEigenvalue_one {n m : ℕ} (sgn : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (K₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (K₁₂ : Matrix (Fin n) (Fin m) ℝ) (K₂₁ : Matrix (Fin m) (Fin n) ℝ)
    (K₂₂ : Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (prop3ScaledK sgn P K₁₁ K₁₂ K₂₁ K₂₂ b)) 1 := by
  obtain ⟨v, hv_ne, hv_eq⟩ :=
    prop3ScaledK_exists_fixed_eigenvector sgn P K₁₁ K₁₂ K₂₁ K₂₂ b
  rw [Module.End.hasEigenvalue_iff]
  intro hbot
  have hv_eig : v ∈ Module.End.eigenspace
      (Matrix.toLin' (prop3ScaledK sgn P K₁₁ K₁₂ K₂₁ K₂₂ b)) 1 := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hv_eq, one_smul]
  rw [hbot, Submodule.mem_bot] at hv_eig
  exact hv_ne hv_eig

/-- **Repaired affine standardization scaling theorem (Proposition 3)**:
under invertible affine transformations `x̃ = P x + b` and `ỹ = Q y + c` of a state-inclusive
OC-KO representation `R`, the `(n + m + 1)`-dimensional representation
`repairedScaledOCKoopmanRep` (with `- K₂₁ P⁻¹ b` and `- Q W_{h1} P⁻¹ b + c`) captures the
affine-conjugated system, `prop3AffineDiffeo P hP b` gives a `C^∞` conjugacy and eigenfunction
bijection, and `1` is an eigenvalue of the transformed Koopman matrix `Rrep.K`. -/
theorem affine_scaling_ockoopman {n m p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h (n + m)) (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (hψ : R.ψ = stateInclusiveObs φ)
    (K₁₁ : Matrix (Fin n) (Fin n) ℝ) (K₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (K₂₁ : Matrix (Fin m) (Fin n) ℝ) (K₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (Wh₁ : Matrix (Fin p) (Fin n) ℝ) (Wh₂ : Matrix (Fin p) (Fin m) ℝ)
    (hK : R.K = (Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)
    (hWh : R.Wh = (Matrix.fromCols Wh₁ Wh₂).submatrix id finSumFinEquiv.symm)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (b : Fin n → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : IsUnit Q.det) (c : Fin p → ℝ) :
    let Rrep := repairedScaledOCKoopmanRep R φ hψ K₁₁ K₁₂ K₂₁ K₂₂ Wh₁ Wh₂ hK hWh P hP b Q c
    let Hx := prop3AffineDiffeo P hP b
    let Hy := prop3AffineDiffeo Q hQ c
    (∀ z ∈ prop3ScaledSet P b M, Rrep.ψ (prop3ScaledDyn P b f z) = Rrep.K *ᵥ Rrep.ψ z) ∧
    (∀ z ∈ prop3ScaledSet P b M, prop3ScaledOutput P b Q c h z = Rrep.Wh *ᵥ Rrep.ψ z) ∧
    Rrep.K = prop3ScaledK (-1) P K₁₁ K₁₂ K₂₁ K₂₂ b ∧
    Rrep.Wh = prop3ScaledWh (-1) P Q Wh₁ Wh₂ b c ∧
    Hx.IsSmoothConjugacy f (prop3ScaledDyn P b f) ∧
    (∀ x : Fin n → ℝ, Hy (h x) = prop3ScaledOutput P b Q c h (Hx x)) ∧
    (1 - Rrep.K).det = 0 ∧
    Module.End.HasEigenvalue (Matrix.toLin' Rrep.K) 1 ∧
    ((Rrep.Kᵀ - 1) *ᵥ Pi.single (Fin.last (n + m)) 1 = 0) ∧
    ∀ {𝕜 : Type} [Field 𝕜] (lam : 𝕜),
      Nonempty
        ({φ₂ : (Fin n → ℝ) → 𝕜 //
          IsKoopmanEigenfunctionOn Set.univ (prop3ScaledDyn P b f) lam φ₂} ≃
        {φ₁ : (Fin n → ℝ) → 𝕜 //
          IsKoopmanEigenfunctionOn Set.univ f lam φ₁}) := by
  intro Rrep Hx Hy
  have hconj := prop3StateAffineDiffeo_isSmoothConjugacy P hP b f
  refine ⟨Rrep.koopman_eq, Rrep.output_eq, rfl, rfl, hconj, fun x ↦ ?_,
    prop3ScaledK_det_one_sub_eq_zero (-1) P K₁₁ K₁₂ K₂₁ K₂₂ b,
    prop3ScaledK_hasEigenvalue_one (-1) P K₁₁ K₁₂ K₂₁ K₂₂ b,
    prop3ScaledK_transpose_sub_one_mulVec_last (-1) P K₁₁ K₁₂ K₂₁ K₂₂ b,
    fun {𝕜} _ lam ↦ ⟨eigenfunctionEquivOfDiffeoConjugate hconj lam⟩⟩
  rw [prop3AffineDiffeo_apply, prop3AffineDiffeo_apply, prop3ScaledOutput_def, prop3AffineMap_def,
    prop3AffineInv_prop3AffineMap hP]

end Proposition3Scaling

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses (Sections 5.1–5.3) -/

section Section5NonVacuity

/-- **Proposition 2 non-vacuity on Example 1's output**: around `p = ![1, 1]`, the nonlinear smooth
bilinear output `f₀(x) = x₀ * x₁` on `ℝ²` satisfies all hypotheses of
`coordinate_chart_completion_euclid` (`k = 1, n = 2, r = ⊤`), producing an open neighborhood `U` of
`p`, complementary smooth function `g₀`, and local `C^∞` chart `φ` whose first coordinate is
`x₀ * x₁`. -/
theorem ex1_prop2_coordinate_chart_nonvacuity :
    let p : Fin 2 → ℝ := ![1, 1]
    ∃ hk : 1 ≤ 2, ∃ (U : Set (Fin 2 → ℝ)) (g : Fin (2 - 1) → (Fin 2 → ℝ) → ℝ)
      (φ : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ)),
      IsOpen U ∧ p ∈ U ∧ φ.source = U ∧
      ContDiffOn ℝ ⊤ φ U ∧ ContDiffOn ℝ ⊤ φ.symm φ.target ∧
      (∀ j : Fin (2 - 1), ContDiffOn ℝ ⊤ (g j) U) ∧
      (∀ x ∈ U, φ x (Fin.castLE hk 0) = x 0 * x 1) := by
  intro p
  let f₀ : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ x ↦ x 0 * x 1
  have hc0 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff
  have hc1 : ContDiff ℝ ⊤ (fun x : Fin 2 → ℝ ↦ x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff
  have hf_cd : ∀ i : Fin 1, ContDiffOn ℝ ⊤ (f₀ i) Set.univ := fun _ ↦
    (hc0.mul hc1).contDiffOn
  have hlin : LinearIndependent ℝ (fun i : Fin 1 ↦ fderiv ℝ (f₀ i) p) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.eq_zero i]
    have hfd : fderiv ℝ (f₀ 0) p ![1, 0] = 1 := by
      have hd0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) p :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
      have hd1 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) p :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
      have hmul : HasFDerivAt (f₀ 0)
          (p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
            p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) p :=
        hd0.mul hd1
      rw [hmul.fderiv]
      simp [p]
    have h0 := ContinuousLinearMap.ext_iff.mp hc ![1, 0]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      FunLike.coe_smul, zero_apply, Pi.smul_apply, smul_eq_mul, hfd, mul_one] at h0
    exact h0
  obtain ⟨hk, U, g, φ, hU, hpU, _, hsrc, hφ, hφs, hg, hfi, _⟩ :=
    coordinate_chart_completion_euclid (n := 2) (k := 1) (r := ⊤) (by simp) isOpen_univ
      (Set.mem_univ p) hf_cd hlin
  exact ⟨hk, U, g, φ, hU, hpU, hsrc, hφ, hφs, hg, fun x hx ↦ hfi x hx 0⟩

private theorem ex1_five_obs_linearIndependent :
    LinearIndependent ℝ (fun (k : Fin 5) (x : (Set.univ : Set (Fin 2 → ℝ))) ↦
      ![x.1 0, x.1 1, x.1 0 ^ 2, x.1 0 * x.1 1, x.1 0 ^ 3] k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have ev : ∀ x : Fin 2 → ℝ,
      c 0 * x 0 + c 1 * x 1 + c 2 * x 0 ^ 2 + c 3 * (x 0 * x 1) + c 4 * x 0 ^ 3 = 0 := by
    intro x
    have hx := congrFun hc ⟨x, Set.mem_univ x⟩
    simp only [Fin.sum_univ_five, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hx
    exact hx
  have e01 := ev ![0, 1]
  have e10 := ev ![1, 0]
  have en10 := ev ![-1, 0]
  have e11 := ev ![1, 1]
  have e20 := ev ![2, 0]
  norm_num at e01 e10 en10 e11 e20
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  intro k
  fin_cases k <;> assumption

private theorem ex1_sheared_five_obs_linearIndependent :
    LinearIndependent ℝ (fun (k : Fin 5) (x : (Set.univ : Set (Fin 2 → ℝ))) ↦
      stateInclusiveObs
        (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 2 + z 0 * z 1, z 0 * z 1 + z 0 ^ 3, z 0 ^ 3]) x.1 k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∑ i : Fin 5,
      (fun i : Fin 5 ↦ match i with
        | 0 => c 0
        | 1 => c 1
        | 2 => c 2
        | 3 => c 2 + c 3
        | 4 => c 3 + c 4) i •
        (fun x : (Set.univ : Set (Fin 2 → ℝ)) ↦
          ![x.1 0, x.1 1, x.1 0 ^ 2, x.1 0 * x.1 1, x.1 0 ^ 3] i) = 0 := by
    ext ⟨x, _⟩
    have hx := congrFun hc ⟨x, Set.mem_univ x⟩
    simp only [Fin.sum_univ_five, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      stateInclusiveObs_def] at hx ⊢
    have h0 : Fin.append x ![x 0 ^ 2 + x 0 * x 1, x 0 * x 1 + x 0 ^ 3, x 0 ^ 3] 0 = x 0 :=
      Fin.append_left x _ 0
    have h1 : Fin.append x ![x 0 ^ 2 + x 0 * x 1, x 0 * x 1 + x 0 ^ 3, x 0 ^ 3] 1 = x 1 :=
      Fin.append_left x _ 1
    have h2 : Fin.append x ![x 0 ^ 2 + x 0 * x 1, x 0 * x 1 + x 0 ^ 3, x 0 ^ 3] 2 =
        x 0 ^ 2 + x 0 * x 1 := Fin.append_right x _ 0
    have h3 : Fin.append x ![x 0 ^ 2 + x 0 * x 1, x 0 * x 1 + x 0 ^ 3, x 0 ^ 3] 3 =
        x 0 * x 1 + x 0 ^ 3 := Fin.append_right x _ 1
    have h4 : Fin.append x ![x 0 ^ 2 + x 0 * x 1, x 0 * x 1 + x 0 ^ 3, x 0 ^ 3] 4 =
        x 0 ^ 3 := Fin.append_right x _ 2
    rw [h0, h1, h2, h3, h4] at hx
    change c 0 * x 0 + c 1 * x 1 + c 2 * x 0 ^ 2 + (c 2 + c 3) * (x 0 * x 1) +
      (c 3 + c 4) * x 0 ^ 3 = 0
    linarith [hx]
  have hc' := Fintype.linearIndependent_iff.mp ex1_five_obs_linearIndependent _ hsum
  have h0 := hc' 0
  have h1 := hc' 1
  have h2 := hc' 2
  have h3 := hc' 3
  have h4 := hc' 4
  dsimp only at h0 h1 h2 h3 h4
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · change c 3 = 0; linarith
  · change c 4 = 0; linarith

/-- **Theorem 3 non-vacuity on Example 1**: shearing the three nonlinear observables
`[x₀², x₀ x₁, x₀³]` by the invertible matrix `J = !![1, 1, 0; 0, 1, 1; 0, 0, 1]` yields a
non-block-triangular 5-dimensional minimal direct OC-KO `Rdir` for the benchmark system
`(ex1Dyn (9/10) (-2/5) (-4/5) (-9/10), ex1Output)`. All hypotheses of
`direct_ocKoopmanRep_step1_state_split`, `direct_ocKoopmanRep_step2_output_split`, and
`equivalence_direct_sequential_ocdmd` hold jointly on `(Rdir, T₁₁, L)` and yield a sequential
OC-KO `S` achieving zero direct and sequential OC-DMD loss on trajectories. -/
theorem ex1_thm3_equivalence_nonvacuity :
    let f := ex1Dyn (9 / 10) (-2 / 5) (-4 / 5) (-9 / 10)
    ∃ S : SeqOCKoopmanRep (Set.univ : Set (Fin 2 → ℝ)) f ex1Output 1 1 1,
      S.φx = (fun x ↦ ![x 0 ^ 2]) ∧
      S.φy = (fun x ↦ ![x 0 * x 1]) ∧
      ∀ {N : ℕ} (Xp Xf : Matrix (Fin 2) (Fin N) ℝ) (Yp : Matrix (Fin 1) (Fin N) ℝ),
        (∀ k : Fin N, (fun r ↦ Xf r k) = f (fun r ↦ Xp r k)) →
        (∀ k : Fin N, (fun r ↦ Yp r k) = ex1Output (fun r ↦ Xp r k)) →
        directOCDMDLoss Xp Xf Yp S.fullObs S.fullK S.fullWh = 0 ∧
        seqOCDMDStateLoss Xp Xf (stateInclusiveObs S.φx) S.K₁ = 0 ∧
        seqOCDMDOutputLoss Xp Yp (stateInclusiveObs S.φx) S.φy S.Wh₁ = 0 ∧
        seqOCDMDClosureLoss Xp Xf (stateInclusiveObs S.φx) S.φy S.φxy S.K₂ = 0 := by
  intro f
  let φystar : (Fin 2 → ℝ) → (Fin 3 → ℝ) :=
    fun x ↦ ![x 0 ^ 2 + x 0 * x 1, x 0 * x 1 + x 0 ^ 3, x 0 ^ 3]
  let R0 := (ex1SeqOCKoopmanRep (9 / 10) (-2 / 5) (-4 / 5) (-9 / 10)).toOCKoopmanRep
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 1]]
  let e23 : Fin 2 ⊕ Fin 3 ≃ Fin (2 + 3) := finSumFinEquiv
  let A : Matrix (Fin (2 + 3)) (Fin (2 + 3)) ℝ :=
    (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 J).submatrix e23.symm e23.symm
  have hJinv : J * Matrix.of ![![1, -1, 1], ![0, 1, -1], ![0, 0, 1]] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [J, Matrix.mul_apply, Fin.sum_univ_three]
  have hA : IsUnit A.det := by
    rw [Matrix.det_submatrix_equiv_self e23.symm, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, one_mul]
    exact Matrix.isUnit_det_of_right_inverse hJinv
  have hs0 : e23.symm 0 = Sum.inl 0 := by decide
  have hs1 : e23.symm 1 = Sum.inl 1 := by decide
  have hs2 : e23.symm 2 = Sum.inr 0 := by decide
  have hs3 : e23.symm 3 = Sum.inr 1 := by decide
  have hs4 : e23.symm 4 = Sum.inr 2 := by decide
  have hA_mul : ∀ z : Fin 2 → ℝ, stateInclusiveObs φystar z = A *ᵥ R0.ψ z := by
    intro z
    have ev0 : stateInclusiveObs φystar z 0 = z 0 := stateInclusiveObs_castAdd φystar z 0
    have ev1 : stateInclusiveObs φystar z 1 = z 1 := stateInclusiveObs_castAdd φystar z 1
    have ev2 : stateInclusiveObs φystar z 2 = φystar z 0 := stateInclusiveObs_natAdd φystar z 0
    have ev3 : stateInclusiveObs φystar z 3 = φystar z 1 := stateInclusiveObs_natAdd φystar z 1
    have ev4 : stateInclusiveObs φystar z 4 = φystar z 2 := stateInclusiveObs_natAdd φystar z 2
    have hmul : ∀ k : Fin (2 + 3),
        (A *ᵥ ![z 0, z 1, z 0 ^ 2, z 0 * z 1, z 0 ^ 3]) k =
          ∑ i : Fin 2, A k (Fin.castAdd 3 i) *
            ![z 0, z 1, z 0 ^ 2, z 0 * z 1, z 0 ^ 3] (Fin.castAdd 3 i) +
          ∑ j : Fin 3, A k (Fin.natAdd 2 j) *
            ![z 0, z 1, z 0 ^ 2, z 0 * z 1, z 0 ^ 3] (Fin.natAdd 2 j) := fun k ↦ by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
    rw [ex1OCKoopman_psi_eq]
    ext k
    fin_cases k
    · change stateInclusiveObs φystar z 0 = _
      rw [ev0, hmul, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num [A, J, Matrix.submatrix_apply, hs0, hs1, hs2, hs3, hs4]
    · change stateInclusiveObs φystar z 1 = _
      rw [ev1, hmul, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num [A, J, Matrix.submatrix_apply, hs0, hs1, hs2, hs3, hs4]
    · change stateInclusiveObs φystar z 2 = _
      rw [ev2, hmul, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num [A, J, Matrix.submatrix_apply, hs0, hs1, hs2, hs3, hs4, φystar]
    · change stateInclusiveObs φystar z 3 = _
      rw [ev3, hmul, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num [A, J, Matrix.submatrix_apply, hs0, hs1, hs2, hs3, hs4, φystar]
    · change stateInclusiveObs φystar z 4 = _
      rw [ev4, hmul, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num [A, J, Matrix.submatrix_apply, hs0, hs1, hs2, hs3, hs4, φystar]
  let Rdir : OCKoopmanRep (Set.univ : Set (Fin 2 → ℝ)) f ex1Output (2 + 3) :=
    { ψ := stateInclusiveObs φystar
      K := A * R0.K * A⁻¹
      Wh := R0.Wh * A⁻¹
      koopman_eq := fun x _ ↦ by
        rw [hA_mul (f x), hA_mul x, R0.koopman_eq x (Set.mem_univ x), Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.mul_assoc (A * R0.K) A⁻¹ A,
          Matrix.nonsing_inv_mul A hA, Matrix.mul_one]
      output_eq := fun x _ ↦ by
        rw [hA_mul x, R0.output_eq x (Set.mem_univ x), Matrix.mulVec_mulVec,
          Matrix.mul_assoc R0.Wh A⁻¹ A, Matrix.nonsing_inv_mul A hA, Matrix.mul_one] }
  let T₁₁ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, -1, 1]]
  let L : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 1, -1]]
  let φx : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x ↦ ![x 0 ^ 2]
  let φy : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x ↦ ![x 0 * x 1]
  let K₁ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ :=
    (ex1StateKoopmanRep (9 / 10) (-2 / 5) (-4 / 5) (-9 / 10)).K
  let Wh₁ : Matrix (Fin 1) (Fin (2 + 1 + 1)) ℝ := Matrix.of ![![0, 0, 0, 1]]
  have hT₁₁ : T₁₁.rank = 1 := by
    refine ((Matrix.rank_eq_card_iff_vecMul_injective T₁₁).mpr ?_).trans (Fintype.card_fin 1)
    intro u v huv
    have hz := congrFun huv 0
    norm_num [Matrix.vecMul, dotProduct, T₁₁] at hz
    ext i; rw [Fin.eq_zero i]; exact hz
  have hB : ((Matrix.fromRows T₁₁ L).submatrix finSumFinEquiv.symm id).rank = 1 + 1 := by
    conv_rhs => rw [show 1 + 1 = Fintype.card (Fin (1 + 1)) from (Fintype.card_fin 2).symm]
    rw [Matrix.rank_eq_card_iff_vecMul_injective]
    intro u v huv
    have hu0 := congrFun huv 0
    have hu1 := congrFun huv 1
    have ht0 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin (1 + 1)).symm 0 = Sum.inl 0 := by decide
    have ht1 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin (1 + 1)).symm 1 = Sum.inr 0 := by decide
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_add, Fin.sum_univ_one] at hu0 hu1
    norm_num [Matrix.submatrix_apply, ht0, ht1, T₁₁, L] at hu0 hu1
    have huv0 : u 0 = v 0 := hu0
    have huv1 : u 1 = v 1 := by linarith
    ext i
    fin_cases i
    · exact huv0
    · exact huv1
  have hφx : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), φx x = T₁₁ *ᵥ φystar x := by
    intro x _; ext i; rw [Fin.eq_zero i]
    simp [φx, T₁₁, φystar, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hφy : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), φy x = L *ᵥ φystar x := by
    intro x _; ext i; rw [Fin.eq_zero i]
    simp [φy, L, φystar, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hK₁ : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)),
      stateInclusiveObs φx (f x) = K₁ *ᵥ stateInclusiveObs φx x :=
    (ex1StateKoopmanRep (9 / 10) (-2 / 5) (-4 / 5) (-9 / 10)).koopman_eq
  have hWh₁ : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)),
      ex1Output x = Wh₁ *ᵥ Fin.append (stateInclusiveObs φx x) (φy x) := by
    intro x _
    ext i; rw [Fin.eq_zero i]
    simp only [ex1Output_apply, Wh₁, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have h0 : Fin.append (stateInclusiveObs φx x) (φy x) 0 = x 0 :=
      (Fin.append_left _ _ 0).trans (stateInclusiveObs_castAdd φx x 0)
    have h1 : Fin.append (stateInclusiveObs φx x) (φy x) 1 = x 1 :=
      (Fin.append_left _ _ 1).trans (stateInclusiveObs_castAdd φx x 1)
    have h2 : Fin.append (stateInclusiveObs φx x) (φy x) 2 = φx x 0 :=
      (Fin.append_left _ _ 2).trans (stateInclusiveObs_natAdd φx x 0)
    have h3 : Fin.append (stateInclusiveObs φx x) (φy x) 3 = x 0 * x 1 :=
      Fin.append_right (stateInclusiveObs φx x) (φy x) 0
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    norm_num
  obtain ⟨_, _, _, _⟩ := direct_ocKoopmanRep_step1_state_split Rdir
    (Set.mapsTo_univ f Set.univ) φystar rfl ex1_sheared_five_obs_linearIndependent
    T₁₁ hT₁₁ φx hφx K₁ hK₁
  obtain ⟨_, S, _, _, _, hφx_eq, hφy_eq, _⟩ :=
    (equivalence_direct_sequential_ocdmd (Set.mapsTo_univ f Set.univ)).2
      Rdir φystar rfl ex1_sheared_five_obs_linearIndependent
      T₁₁ φx hφx K₁ hK₁ L hB φy hφy Wh₁ hWh₁
  let S' : SeqOCKoopmanRep (Set.univ : Set (Fin 2 → ℝ)) f ex1Output 1 1 1 := S
  refine ⟨S', hφx_eq, hφy_eq, fun Xp Xf Yp hXf hYp ↦ ?_⟩
  have hl := S'.seqOCDMD_losses_zero Xp Xf Yp (fun _ ↦ Set.mem_univ _) hXf hYp
  exact ⟨hl.2.2.2, hl.1, hl.2.1, hl.2.2.1⟩

/-- **Proposition 3 non-vacuity on Example 1**: applying `affine_scaling_ockoopman` to the
5-dimensional finite-closure benchmark OC-KO (`ex1SeqOCKoopmanRep (9/10) (-2/5) (-4/5) (-9/10)`)
with nontrivial scaling `P = diag(2, 5)`, `b = ![1, -1]`, `Q = ![![3]]`, `c = ![-2]` yields a
valid 6-dimensional standardized OC-KO with unit eigenvalue `1` (`HasEigenvalue`). -/
theorem ex1_prop3_scaled_nonvacuity :
    let f := ex1Dyn (9 / 10) (-2 / 5) (-4 / 5) (-9 / 10)
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 5]]
    let b : Fin 2 → ℝ := ![1, -1]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![3]]
    let c : Fin 1 → ℝ := ![-2]
    ∃ Rrep : OCKoopmanRep (prop3ScaledSet P b Set.univ) (prop3ScaledDyn P b f)
      (prop3ScaledOutput P b Q c ex1Output) (2 + 3 + 1),
      (1 - Rrep.K).det = 0 ∧
      Module.End.HasEigenvalue (Matrix.toLin' Rrep.K) 1 ∧
      ((Rrep.Kᵀ - 1) *ᵥ Pi.single (Fin.last (2 + 3)) 1 = 0) ∧
      (prop3ScaledK (-1) P
        (Matrix.of ![![9 / 10, 0], ![-2 / 5, -4 / 5]])
        (Matrix.of ![![0, 0, 0], ![-9 / 10, 0, 0]])
        (Matrix.of ![![0, 0], ![0, 0], ![0, 0]])
        (Matrix.of ![![81 / 100, 0, 0], ![(-9 / 10) * (2 / 5), -18 / 25, -81 / 100],
          ![0, 0, 729 / 1000]])
        b = Rrep.K) := by
  intro f P b Q c
  let R0 := (ex1SeqOCKoopmanRep (9 / 10) (-2 / 5) (-4 / 5) (-9 / 10)).toOCKoopmanRep
  let φ : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![x 0 ^ 2, x 0 * x 1, x 0 ^ 3]
  let K₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![9 / 10, 0], ![-2 / 5, -4 / 5]]
  let K₁₂ : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![-9 / 10, 0, 0]]
  let K₂₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 0], ![0, 0]]
  let K₂₂ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
    ![![(9 / 10) ^ 2, 0, 0],
      ![(9 / 10) * (-2 / 5), (9 / 10) * (-4 / 5), (9 / 10) * (-9 / 10)],
      ![0, 0, (9 / 10) ^ 3]]
  let Wh₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 0]]
  let Wh₂ : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 1, 0]]
  have hψ : R0.ψ = stateInclusiveObs φ := by
    ext x k
    rw [ex1OCKoopman_psi_eq]
    fin_cases k
    · exact (stateInclusiveObs_castAdd φ x 0).symm
    · exact (stateInclusiveObs_castAdd φ x 1).symm
    · exact (stateInclusiveObs_natAdd φ x 0).symm
    · exact (stateInclusiveObs_natAdd φ x 1).symm
    · exact (stateInclusiveObs_natAdd φ x 2).symm
  have hs0 : (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin (2 + 3)).symm 0 = Sum.inl 0 := by decide
  have hs1 : (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin (2 + 3)).symm 1 = Sum.inl 1 := by decide
  have hs2 : (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin (2 + 3)).symm 2 = Sum.inr 0 := by decide
  have hs3 : (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin (2 + 3)).symm 3 = Sum.inr 1 := by decide
  have hs4 : (finSumFinEquiv : Fin 2 ⊕ Fin 3 ≃ Fin (2 + 3)).symm 4 = Sum.inr 2 := by decide
  have hK : R0.K = (Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [ex1OCKoopman_K_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K₁₁, K₁₂, K₂₁, K₂₂, Matrix.submatrix_apply, hs0, hs1, hs2, hs3, hs4]
  have hWh : R0.Wh = (Matrix.fromCols Wh₁ Wh₂).submatrix id finSumFinEquiv.symm := by
    rw [ex1OCKoopman_Wh_eq]
    ext i j
    rw [Fin.eq_zero i]
    fin_cases j <;> norm_num [Wh₁, Wh₂, Matrix.submatrix_apply, hs0, hs1, hs2, hs3, hs4]
  have hP : IsUnit P.det := by
    have hPPinv : P * Matrix.of ![![1 / 2, 0], ![0, 1 / 5]] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
    exact Matrix.isUnit_det_of_right_inverse hPPinv
  have hQ : IsUnit Q.det := by
    have hQQinv : Q * Matrix.of ![![1 / 3]] = 1 := by
      ext i j; fin_cases i; fin_cases j; norm_num [Q, Matrix.mul_apply]
    exact Matrix.isUnit_det_of_right_inverse hQQinv
  let Rrep := repairedScaledOCKoopmanRep R0 φ hψ K₁₁ K₁₂ K₂₁ K₂₂ Wh₁ Wh₂ hK hWh P hP b Q c
  have hscaled := affine_scaling_ockoopman R0 φ hψ K₁₁ K₁₂ K₂₁ K₂₂ Wh₁ Wh₂ hK hWh P hP b Q hQ c
  refine ⟨Rrep, hscaled.2.2.2.2.2.2.1, hscaled.2.2.2.2.2.2.2.1, hscaled.2.2.2.2.2.2.2.2.1, ?_⟩
  rw [repairedScaledOCKoopmanRep_K]
  congr 2; ext i j; fin_cases i <;> fin_cases j <;> norm_num [K₁₂, K₂₂]

end Section5NonVacuity

end Papers.arxiv_2106_15091
