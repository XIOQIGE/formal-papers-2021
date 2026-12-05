module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Huajun Lu, Yu Ye, Chi Zhang,
   "Centers of multilinear forms and applications", arXiv:2110.07915,
   https://arxiv.org/abs/2110.07915, DOI: https://doi.org/10.1016/j.laa.2023.05.012. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Multilinear.Basis
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2110_07915.Center

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrix Slice Characterization of Centers and Explicit Central Forms

Given a `d`-linear map `Θ : (Fin d → V) →ₘₗ[k] T` (`3 ≤ d`), this module establishes the matrix
slice characterization of the center `Z(V, T, Θ)`, constructs explicit central jointly
nondegenerate `d`-linear forms in dimensions `2` and `n ≥ 3` over fields with `n < |k|`, and
provides a compiling disproof for Erratum 1a.

## Main declarations

* `Papers.arxiv_2110_07915.sliceMatrix`,
  `Papers.arxiv_2110_07915.toLin'_mem_centerSubmodule_iff_sliceMatrix`,
  `Papers.arxiv_2110_07915.formMatrixCenterSubmodule`,
  `Papers.arxiv_2110_07915.formMatrixCenter`,
  `Papers.arxiv_2110_07915.centerAlgEquivFormMatrixCenter`,
  `Papers.arxiv_2110_07915.basisCenterAlgEquivFormMatrixCenter`,
  `Papers.arxiv_2110_07915.coordSliceMatrix`,
  `Papers.arxiv_2110_07915.toLin'_mem_centerSubmodule_pi_iff`,
  `Papers.arxiv_2110_07915.mapMatrixCenterSubmodule`,
  `Papers.arxiv_2110_07915.mapMatrixCenter`,
  `Papers.arxiv_2110_07915.centerAlgEquivMapMatrixCenter`.
* `Papers.arxiv_2110_07915.exampleDimTwoForm`,
  `Papers.arxiv_2110_07915.isCentral_exampleDimTwoForm`,
  `Papers.arxiv_2110_07915.isJointNondegenerate_exampleDimTwoForm`,
  `Papers.arxiv_2110_07915.not_isSymmetric_exampleDimTwoForm`.
* `Papers.arxiv_2110_07915.exampleHigherDimForm`,
  `Papers.arxiv_2110_07915.isCentral_exampleHigherDimForm`,
  `Papers.arxiv_2110_07915.isJointNondegenerate_exampleHigherDimForm`,
  `Papers.arxiv_2110_07915.exists_exampleHigherDimParams_of_lt_card`,
  `Papers.arxiv_2110_07915.exists_exampleHigherDimParams_of_infinite`.
* `Papers.arxiv_2110_07915.not_exists_exampleHigherDimParams_zmod5`.

## Source correspondence

Corresponds to `main.tex`:
* `\eqref{ec}`: `Papers.arxiv_2110_07915.sliceMatrix`,
  `Papers.arxiv_2110_07915.formMatrixCenter`,
  `Papers.arxiv_2110_07915.centerAlgEquivFormMatrixCenter`,
  `Papers.arxiv_2110_07915.basisCenterAlgEquivFormMatrixCenter`,
  `Papers.arxiv_2110_07915.coordSliceMatrix`,
  `Papers.arxiv_2110_07915.centerAlgEquivMapMatrixCenter`.
* `\label{s}`: `Papers.arxiv_2110_07915.exampleDimTwoForm`,
  `Papers.arxiv_2110_07915.exampleHigherDimForm`,
  `Papers.arxiv_2110_07915.exists_exampleHigherDimParams_of_lt_card`,
  `Papers.arxiv_2110_07915.exists_exampleHigherDimParams_of_infinite`.

## Formalization notes

1. **Note 1a (`\label{s}`, `n ≥ 3`)**: `pⱼ / pᵢ ≠ qⱼ / qᵢ` requires `n ≤ |kˣ|`, failing at
   `ZMod 5`, `n = 5` (`not_exists_exampleHigherDimParams_zmod5`). Repaired via `n < |k|` and
   unconditionally superseded by `universalCentralForm` in
   `Papers.arxiv_2110_07915.ZariskiCentral`.
-/

@[expose] public section

namespace Papers.arxiv_2110_07915

open MultilinearMap

/-! ### 1. Matrix slice characterization of centers -/

section SliceMatrix

variable {k σ τ : Type*} {d : ℕ} [CommSemiring k] [DecidableEq σ]

/-- The `(r, s)`-coordinate slice matrix of a `d`-linear form `Θ : (Fin d → (σ → k)) →ₘₗ[k] k` at a
base multi-index `m : Fin d → σ`, whose `(i, j)`-entry evaluates `Θ` on the standard basis tuple
`t ↦ Pi.single (m t) 1` updated by `Pi.single i 1` in slot `r` and `Pi.single j 1` in slot `s`. -/
def sliceMatrix (Θ : (Fin d → (σ → k)) →ₘₗ[k] k) (r s : Fin d) (m : Fin d → σ) : Matrix σ σ k :=
  Matrix.of fun i j ↦ Θ (Function.update
    (Function.update (fun t ↦ Pi.single (m t) 1) r (Pi.single i 1)) s (Pi.single j 1))

theorem sliceMatrix_def (Θ : (Fin d → (σ → k)) →ₘₗ[k] k) (r s : Fin d) (m : Fin d → σ) :
    sliceMatrix Θ r s m = Matrix.of fun i j ↦ Θ (Function.update
      (Function.update (fun t ↦ Pi.single (m t) 1) r (Pi.single i 1)) s (Pi.single j 1)) := rfl

@[simp, grind =]
theorem sliceMatrix_apply (Θ : (Fin d → (σ → k)) →ₘₗ[k] k) (r s : Fin d) (m : Fin d → σ)
    (i j : σ) : sliceMatrix Θ r s m i j = Θ (Function.update
      (Function.update (fun t ↦ Pi.single (m t) 1) r (Pi.single i 1)) s (Pi.single j 1)) := rfl

/-- Rewriting `sliceMatrix` by updating `m` before applying `Pi.single · 1`. -/
theorem sliceMatrix_apply_piSingle (Θ : (Fin d → (σ → k)) →ₘₗ[k] k) (r s : Fin d) (m : Fin d → σ)
    (i j : σ) : sliceMatrix Θ r s m i j =
      Θ (fun t ↦ Pi.single (Function.update (Function.update m r i) s j t) 1) := by
  rw [sliceMatrix_apply]; congr 1; funext t
  rcases eq_or_ne t s with rfl | hts <;> [simp; rcases eq_or_ne t r with rfl | htr <;> simp [*]]

/-- The `l`-th output coordinate `(r, s)`-slice matrix of a vector-valued `d`-linear map
`Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)` at a base multi-index `m : Fin d → σ`. -/
def coordSliceMatrix (Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)) (r s : Fin d) (m : Fin d → σ)
    (l : τ) : Matrix σ σ k :=
  sliceMatrix ((LinearMap.proj l).compMultilinearMap Θ) r s m

theorem coordSliceMatrix_def (Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)) (r s : Fin d)
    (m : Fin d → σ) (l : τ) :
    coordSliceMatrix Θ r s m l = sliceMatrix ((LinearMap.proj l).compMultilinearMap Θ) r s m := rfl

@[simp, grind =]
theorem coordSliceMatrix_apply (Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)) (r s : Fin d)
    (m : Fin d → σ) (l : τ) (i j : σ) : coordSliceMatrix Θ r s m l i j = Θ (Function.update
      (Function.update (fun t ↦ Pi.single (m t) 1) r (Pi.single i 1)) s (Pi.single j 1)) l := rfl

/-- Rewriting `coordSliceMatrix` by updating `m` before applying `Pi.single · 1`. -/
theorem coordSliceMatrix_apply_piSingle (Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)) (r s : Fin d)
    (m : Fin d → σ) (l : τ) (i j : σ) : coordSliceMatrix Θ r s m l i j =
      Θ (fun t ↦ Pi.single (Function.update (Function.update m r i) s j t) 1) l :=
  sliceMatrix_apply_piSingle ((LinearMap.proj l).compMultilinearMap Θ) r s m i j

end SliceMatrix

section MatrixCenter

variable {k σ τ : Type*} {d : ℕ} [CommSemiring k] [Fintype σ] [DecidableEq σ]

private theorem sum_toLin'_single_eq (X : Matrix σ σ k) (i : σ) :
    ∑ a : σ, X a i • (Pi.single a 1 : σ → k) = Matrix.toLin' X (Pi.single i 1) := by
  ext b; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.toLin'_apply,
    Matrix.mulVec_single_one, Matrix.col_apply]
  rw [Finset.sum_eq_single b (fun a _ hab ↦ by simp [Pi.single_eq_of_ne hab.symm])
    (fun hb ↦ absurd (Finset.mem_univ b) hb)]; simp

private theorem transpose_mul_sliceMatrix_apply (Θ : (Fin d → (σ → k)) →ₘₗ[k] k)
    {r s : Fin d} (hrs : r ≠ s) (m : Fin d → σ) (X : Matrix σ σ k) (i j : σ) :
    (X.transpose * sliceMatrix Θ r s m) i j =
      Θ (Function.update (Function.update (Function.update (fun t ↦ Pi.single (m t) 1)
        r (Pi.single i 1)) s (Pi.single j 1)) r (Matrix.toLin' X (Pi.single i 1))) := by
  let v₀ : Fin d → (σ → k) := fun t ↦ Pi.single (m t) 1
  have hupd (u : σ → k) := Function.update_comm hrs u (Pi.single j 1) v₀
  rw [Matrix.mul_apply]
  calc ∑ a : σ, X.transpose i a * sliceMatrix Θ r s m a j = ∑ a : σ, X a i • Θ (Function.update
        (Function.update v₀ s (Pi.single j 1)) r (Pi.single a 1)) := Finset.sum_congr rfl fun a _
        ↦ by rw [Matrix.transpose_apply, sliceMatrix_apply, hupd, smul_eq_mul]
    _ = Θ (Function.update (Function.update v₀ s (Pi.single j 1)) r
          (∑ a : σ, X a i • Pi.single a 1)) := by
        symm
        rw [Θ.map_update_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Θ.map_update_smul, RingHom.id_apply]
    _ = _ := by rw [sum_toLin'_single_eq, hupd (Pi.single i 1), Function.update_idem]

private theorem sliceMatrix_mul_apply (Θ : (Fin d → (σ → k)) →ₘₗ[k] k)
    (r s : Fin d) (m : Fin d → σ) (X : Matrix σ σ k) (i j : σ) :
    (sliceMatrix Θ r s m * X) i j =
      Θ (Function.update (Function.update (Function.update (fun t ↦ Pi.single (m t) 1)
        r (Pi.single i 1)) s (Pi.single j 1)) s (Matrix.toLin' X (Pi.single j 1))) := by
  let v₁ : Fin d → (σ → k) := Function.update (fun t ↦ Pi.single (m t) 1) r (Pi.single i 1)
  rw [Matrix.mul_apply]
  calc ∑ b : σ, sliceMatrix Θ r s m i b * X b j =
        ∑ b : σ, X b j • Θ (Function.update v₁ s (Pi.single b 1)) :=
      Finset.sum_congr rfl fun b _ ↦ by rw [sliceMatrix_apply, smul_eq_mul, mul_comm]
    _ = Θ (Function.update v₁ s (∑ b : σ, X b j • Pi.single b 1)) := by
        symm
        rw [Θ.map_update_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Θ.map_update_smul, RingHom.id_apply]
    _ = _ := by rw [sum_toLin'_single_eq, Function.update_idem]

/-- Matrix slice characterization of the center of a `d`-linear form: `Matrix.toLin' X` lies in
`centerSubmodule Θ` if and only if `X.transpose * sliceMatrix Θ r s m = sliceMatrix Θ r s m * X`
for all distinct slots `r ≠ s` and all multi-indices `m : Fin d → σ`. -/
theorem toLin'_mem_centerSubmodule_iff_sliceMatrix (Θ : (Fin d → (σ → k)) →ₘₗ[k] k)
    (X : Matrix σ σ k) :
    Matrix.toLin' X ∈ centerSubmodule Θ ↔
      ∀ (r s : Fin d), r ≠ s → ∀ (m : Fin d → σ),
        X.transpose * sliceMatrix Θ r s m = sliceMatrix Θ r s m * X := by
  refine ⟨fun hX r s hrs m ↦ ?_, fun hX ↦ ?_⟩
  · ext i j
    let w := Function.update (Function.update (fun t ↦ (Pi.single (m t) 1 : σ → k))
      r (Pi.single i 1)) s (Pi.single j 1)
    rw [transpose_mul_sliceMatrix_apply Θ hrs m X i j, sliceMatrix_mul_apply Θ r s m X i j]
    simpa only [w, Function.update_of_ne hrs, Function.update_self] using
      mem_centerSubmodule_iff.mp hX r s w
  · rw [mem_centerSubmodule_iff_compSlot]; intro r s
    rcases eq_or_ne r s with rfl | hrs
    · rfl
    · refine Module.Basis.ext_multilinearTuple_of_eq (fun _ : Fin d ↦ Pi.basisFun k σ) fun m ↦ ?_
      have htuple : Module.Basis.multilinearTuple (fun _ : Fin d ↦ Pi.basisFun k σ) m =
          fun t ↦ Pi.single (m t) 1 := by
        ext t a; simp [Module.Basis.multilinearTuple_apply, Pi.basisFun_apply]
      have hw : Function.update (Function.update (fun t ↦ (Pi.single (m t) 1 : σ → k))
          r (Pi.single (m r) 1)) s (Pi.single (m s) 1) = fun t ↦ (Pi.single (m t) 1 : σ → k) := by
        ext t a; rcases eq_or_ne t s with rfl | hts <;>
          [simp; rcases eq_or_ne t r with rfl | htr <;> simp [*]]
      have hmat := congrArg (fun M : Matrix σ σ k ↦ M (m r) (m s)) (hX r s hrs m)
      rw [transpose_mul_sliceMatrix_apply Θ hrs m X (m r) (m s),
        sliceMatrix_mul_apply Θ r s m X (m r) (m s), hw] at hmat
      simpa only [compSlot_apply, htuple] using hmat

/-- The submodule of `σ × σ` matrices `X` satisfying
`X.transpose * sliceMatrix Θ r s m = sliceMatrix Θ r s m * X` across all distinct slots `r ≠ s`
and multi-indices `m : Fin d → σ`. -/
def formMatrixCenterSubmodule (Θ : (Fin d → (σ → k)) →ₘₗ[k] k) : Submodule k (Matrix σ σ k) where
  carrier := {X | ∀ (r s : Fin d), r ≠ s → ∀ m,
    X.transpose * sliceMatrix Θ r s m = sliceMatrix Θ r s m * X}
  zero_mem' _ _ _ _ := by simp
  add_mem' {X Y} hX hY r s hrs m := by
    rw [Matrix.transpose_add, add_mul, mul_add, hX r s hrs m, hY r s hrs m]
  smul_mem' c {X} hX r s hrs m := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hX r s hrs m]

theorem formMatrixCenterSubmodule_def (Θ : (Fin d → (σ → k)) →ₘₗ[k] k) :
    (formMatrixCenterSubmodule Θ : Set (Matrix σ σ k)) = {X | ∀ (r s : Fin d), r ≠ s → ∀ m,
      X.transpose * sliceMatrix Θ r s m = sliceMatrix Θ r s m * X} := rfl

@[simp, grind =]
theorem mem_formMatrixCenterSubmodule_iff {Θ : (Fin d → (σ → k)) →ₘₗ[k] k} {X : Matrix σ σ k} :
    X ∈ formMatrixCenterSubmodule Θ ↔ ∀ (r s : Fin d), r ≠ s → ∀ m,
      X.transpose * sliceMatrix Θ r s m = sliceMatrix Θ r s m * X := Iff.rfl

theorem toLin'_mem_centerSubmodule_iff {Θ : (Fin d → (σ → k)) →ₘₗ[k] k} {X : Matrix σ σ k} :
    Matrix.toLin' X ∈ centerSubmodule Θ ↔ X ∈ formMatrixCenterSubmodule Θ :=
  toLin'_mem_centerSubmodule_iff_sliceMatrix Θ X

/-- For `3 ≤ d`, the `k`-subalgebra of `Matrix σ σ k` consisting of all matrices `X` satisfying
`X.transpose * sliceMatrix Θ r s m = sliceMatrix Θ r s m * X` for all `r ≠ s` and `m`. -/
def formMatrixCenter (Θ : (Fin d → (σ → k)) →ₘₗ[k] k) (hd : 3 ≤ d) :
    Subalgebra k (Matrix σ σ k) where
  __ := formMatrixCenterSubmodule Θ
  one_mem' _ _ _ _ := by simp
  mul_mem' {X Y} hX hY := toLin'_mem_centerSubmodule_iff.mp <| by
    rw [Matrix.toLin'_mul]; exact mul_mem_centerSubmodule hd
      (toLin'_mem_centerSubmodule_iff.mpr hX) (toLin'_mem_centerSubmodule_iff.mpr hY)
  algebraMap_mem' c r s _ m := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one]

theorem formMatrixCenter_def (Θ : (Fin d → (σ → k)) →ₘₗ[k] k) (hd : 3 ≤ d) :
    (formMatrixCenter Θ hd : Set (Matrix σ σ k)) = formMatrixCenterSubmodule Θ := rfl

@[simp, grind =]
theorem mem_formMatrixCenter_iff {Θ : (Fin d → (σ → k)) →ₘₗ[k] k} {hd : 3 ≤ d}
    {X : Matrix σ σ k} :
    X ∈ formMatrixCenter Θ hd ↔ ∀ (r s : Fin d), r ≠ s → ∀ m,
      X.transpose * sliceMatrix Θ r s m = sliceMatrix Θ r s m * X := Iff.rfl

@[simp]
theorem toSubmodule_formMatrixCenter (Θ : (Fin d → (σ → k)) →ₘₗ[k] k) (hd : 3 ≤ d) :
    Subalgebra.toSubmodule (formMatrixCenter Θ hd) = formMatrixCenterSubmodule Θ := rfl

/-- Canonical `k`-algebra isomorphism between `center Θ hd` and `formMatrixCenter Θ hd`. -/
def centerAlgEquivFormMatrixCenter (Θ : (Fin d → (σ → k)) →ₘₗ[k] k) (hd : 3 ≤ d) :
    center Θ hd ≃ₐ[k] formMatrixCenter Θ hd where
  toFun φ := ⟨LinearMap.toMatrix' φ.1, by
    rw [mem_formMatrixCenter_iff, ← toLin'_mem_centerSubmodule_iff_sliceMatrix,
      Matrix.toLin'_toMatrix']; exact φ.2⟩
  invFun X := ⟨Matrix.toLin' X.1, toLin'_mem_centerSubmodule_iff.mpr X.2⟩
  left_inv φ := Subtype.ext (Matrix.toLin'_toMatrix' φ.1)
  right_inv X := Subtype.ext (LinearMap.toMatrix'_toLin' X.1)
  map_mul' φ ψ := Subtype.ext (LinearMap.toMatrix'_mul φ.1 ψ.1)
  map_add' φ ψ := Subtype.ext (map_add LinearMap.toMatrix' φ.1 ψ.1)
  commutes' c := Subtype.ext <| by
    change LinearMap.toMatrix' (algebraMap k (Module.End k (σ → k)) c) =
      algebraMap k (Matrix σ σ k) c
    rw [LinearMap.toMatrix'_algebraMap]; rfl

@[simp]
theorem coe_centerAlgEquivFormMatrixCenter_apply (Θ : (Fin d → (σ → k)) →ₘₗ[k] k) (hd : 3 ≤ d)
    (φ : center Θ hd) : ((centerAlgEquivFormMatrixCenter Θ hd φ : formMatrixCenter Θ hd) :
      Matrix σ σ k) = LinearMap.toMatrix' φ.1 := rfl

@[simp]
theorem coe_centerAlgEquivFormMatrixCenter_symm_apply (Θ : (Fin d → (σ → k)) →ₘₗ[k] k)
    (hd : 3 ≤ d) (X : formMatrixCenter Θ hd) : (((centerAlgEquivFormMatrixCenter Θ hd).symm X :
      center Θ hd) : Module.End k (σ → k)) = Matrix.toLin' X.1 := rfl

/-- Matrix slice characterization of the center of a coordinate vector-valued `d`-linear map
`Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)`. -/
theorem toLin'_mem_centerSubmodule_pi_iff (Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k))
    (X : Matrix σ σ k) : Matrix.toLin' X ∈ centerSubmodule Θ ↔
      ∀ (r s : Fin d), r ≠ s → ∀ (m : Fin d → σ) (l : τ),
        X.transpose * coordSliceMatrix Θ r s m l = coordSliceMatrix Θ r s m l * X := by
  have hproj : Matrix.toLin' X ∈ centerSubmodule Θ ↔
      ∀ l : τ, Matrix.toLin' X ∈ centerSubmodule ((LinearMap.proj l).compMultilinearMap Θ) := by
    simp only [mem_centerSubmodule_iff, LinearMap.compMultilinearMap_apply, LinearMap.proj_apply]
    exact ⟨fun h l i j v ↦ congrFun (h i j v) l, fun h i j v ↦ funext fun l ↦ h l i j v⟩
  rw [hproj]; simp_rw [toLin'_mem_centerSubmodule_iff_sliceMatrix, ← coordSliceMatrix_def]
  exact ⟨fun h r s hrs m l ↦ h l r s hrs m, fun h l r s hrs m ↦ h r s hrs m l⟩

/-- The submodule of `Matrix σ σ k` cut out by all output-coordinate slice equations for a
vector-valued `d`-linear map `Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)`. -/
def mapMatrixCenterSubmodule (Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)) :
    Submodule k (Matrix σ σ k) where
  carrier := {X | ∀ (r s : Fin d), r ≠ s → ∀ m l,
    X.transpose * coordSliceMatrix Θ r s m l = coordSliceMatrix Θ r s m l * X}
  zero_mem' _ _ _ _ _ := by simp
  add_mem' {X Y} hX hY r s hrs m l := by
    rw [Matrix.transpose_add, add_mul, mul_add, hX r s hrs m l, hY r s hrs m l]
  smul_mem' c {X} hX r s hrs m l := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hX r s hrs m l]

theorem mapMatrixCenterSubmodule_def (Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)) :
    (mapMatrixCenterSubmodule Θ : Set (Matrix σ σ k)) = {X | ∀ (r s : Fin d), r ≠ s → ∀ m l,
      X.transpose * coordSliceMatrix Θ r s m l = coordSliceMatrix Θ r s m l * X} := rfl

@[simp, grind =]
theorem mem_mapMatrixCenterSubmodule_iff {Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)}
    {X : Matrix σ σ k} :
    X ∈ mapMatrixCenterSubmodule Θ ↔ ∀ (r s : Fin d), r ≠ s → ∀ m l,
      X.transpose * coordSliceMatrix Θ r s m l = coordSliceMatrix Θ r s m l * X := Iff.rfl

/-- For `3 ≤ d`, the `k`-subalgebra of `Matrix σ σ k` corresponding to the center of a coordinate
vector-valued `d`-linear map `Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)`. -/
def mapMatrixCenter (Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)) (hd : 3 ≤ d) :
    Subalgebra k (Matrix σ σ k) where
  __ := mapMatrixCenterSubmodule Θ
  one_mem' _ _ _ _ _ := by simp
  mul_mem' {X Y} hX hY := (toLin'_mem_centerSubmodule_pi_iff Θ _).mp <| by
    rw [Matrix.toLin'_mul]; exact mul_mem_centerSubmodule hd
      ((toLin'_mem_centerSubmodule_pi_iff Θ X).mpr hX)
      ((toLin'_mem_centerSubmodule_pi_iff Θ Y).mpr hY)
  algebraMap_mem' c r s _ m l := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, one_mul, Matrix.mul_smul, mul_one]

theorem mapMatrixCenter_def (Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)) (hd : 3 ≤ d) :
    (mapMatrixCenter Θ hd : Set (Matrix σ σ k)) = mapMatrixCenterSubmodule Θ := rfl

@[simp, grind =]
theorem mem_mapMatrixCenter_iff {Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)} {hd : 3 ≤ d}
    {X : Matrix σ σ k} :
    X ∈ mapMatrixCenter Θ hd ↔ ∀ (r s : Fin d), r ≠ s → ∀ m l,
      X.transpose * coordSliceMatrix Θ r s m l = coordSliceMatrix Θ r s m l * X := Iff.rfl

/-- Canonical `k`-algebra isomorphism between `center Θ hd` and `mapMatrixCenter Θ hd` for a
coordinate vector-valued `d`-linear map `Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)`. -/
def centerAlgEquivMapMatrixCenter (Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k)) (hd : 3 ≤ d) :
    center Θ hd ≃ₐ[k] mapMatrixCenter Θ hd where
  toFun φ := ⟨LinearMap.toMatrix' φ.1, by
    rw [mem_mapMatrixCenter_iff, ← toLin'_mem_centerSubmodule_pi_iff, Matrix.toLin'_toMatrix']
    exact φ.2⟩
  invFun X := ⟨Matrix.toLin' X.1, (toLin'_mem_centerSubmodule_pi_iff Θ X.1).mpr X.2⟩
  left_inv φ := Subtype.ext (Matrix.toLin'_toMatrix' φ.1)
  right_inv X := Subtype.ext (LinearMap.toMatrix'_toLin' X.1)
  map_mul' φ ψ := Subtype.ext (LinearMap.toMatrix'_mul φ.1 ψ.1)
  map_add' φ ψ := Subtype.ext (map_add LinearMap.toMatrix' φ.1 ψ.1)
  commutes' c := Subtype.ext <| by
    change LinearMap.toMatrix' (algebraMap k (Module.End k (σ → k)) c) =
      algebraMap k (Matrix σ σ k) c
    rw [LinearMap.toMatrix'_algebraMap]; rfl

@[simp]
theorem coe_centerAlgEquivMapMatrixCenter_apply (Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k))
    (hd : 3 ≤ d) (φ : center Θ hd) : ((centerAlgEquivMapMatrixCenter Θ hd φ :
      mapMatrixCenter Θ hd) : Matrix σ σ k) = LinearMap.toMatrix' φ.1 := rfl

@[simp]
theorem coe_centerAlgEquivMapMatrixCenter_symm_apply (Θ : (Fin d → (σ → k)) →ₘₗ[k] (τ → k))
    (hd : 3 ≤ d) (X : mapMatrixCenter Θ hd) : (((centerAlgEquivMapMatrixCenter Θ hd).symm X :
      center Θ hd) : Module.End k (σ → k)) = Matrix.toLin' X.1 := rfl

end MatrixCenter

section BasisMatrixCenter

variable {k V σ : Type*} {d : ℕ} [CommSemiring k] [AddCommMonoid V] [Module k V]
  [Fintype σ] [DecidableEq σ]

/-- Given a finite basis `b : Module.Basis σ k V` and a `d`-linear form `Θ : (Fin d → V) →ₘₗ[k] k`
(`3 ≤ d`), `basisCenterAlgEquivFormMatrixCenter b Θ hd` identifies `center Θ hd` as a `k`-algebra
with the matrix slice center `formMatrixCenter` of the coordinate form of `Θ` in `b`. -/
noncomputable def basisCenterAlgEquivFormMatrixCenter (b : Module.Basis σ k V)
    (Θ : (Fin d → V) →ₘₗ[k] k) (hd : 3 ≤ d) :
    center Θ hd ≃ₐ[k]
      formMatrixCenter (Θ.compLinearMap fun _ ↦ b.equivFun.symm.toLinearMap) hd :=
  (centerEquivOfLinearEquiv b.equivFun.symm Θ hd).symm.trans
    (centerAlgEquivFormMatrixCenter
      (Θ.compLinearMap fun _ ↦ b.equivFun.symm.toLinearMap) hd)

@[simp]
theorem coe_basisCenterAlgEquivFormMatrixCenter_apply (b : Module.Basis σ k V)
    (Θ : (Fin d → V) →ₘₗ[k] k) (hd : 3 ≤ d) (φ : center Θ hd) :
    ((basisCenterAlgEquivFormMatrixCenter b Θ hd φ : formMatrixCenter
        (Θ.compLinearMap fun _ ↦ b.equivFun.symm.toLinearMap) hd) : Matrix σ σ k) =
      LinearMap.toMatrix b b φ.1 := by
  ext i j
  change LinearMap.toMatrix' (b.equivFun.conj φ.1) i j = LinearMap.toMatrix b b φ.1 i j
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix_apply, LinearEquiv.conj_apply]
  have hsingle : b.equivFun.symm (Pi.single j 1) = b j := b.equivFun.injective (by simp)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    hsingle, b.equivFun_apply]

@[simp]
theorem coe_basisCenterAlgEquivFormMatrixCenter_symm_apply (b : Module.Basis σ k V)
    (Θ : (Fin d → V) →ₘₗ[k] k) (hd : 3 ≤ d) (X : formMatrixCenter
      (Θ.compLinearMap fun _ ↦ b.equivFun.symm.toLinearMap) hd) :
    (((basisCenterAlgEquivFormMatrixCenter b Θ hd).symm X : center Θ hd) : Module.End k V) =
      Matrix.toLin b b X.1 := by
  apply (LinearMap.toMatrix b b).injective
  have hmat := congrArg Subtype.val
    ((basisCenterAlgEquivFormMatrixCenter b Θ hd).apply_symm_apply X)
  rw [coe_basisCenterAlgEquivFormMatrixCenter_apply] at hmat; rw [hmat, LinearMap.toMatrix_toLin]

end BasisMatrixCenter

/-! ### 2. Explicit central forms, parameter existence, and Erratum 1a disproof -/

/-- Coordinate projection at natural index `c`, returning `0` when `n ≤ c`. -/
def coordOrZero {k : Type*} [Semiring k] {n : ℕ} (c : ℕ) : (Fin n → k) →ₗ[k] k :=
  if hc : c < n then LinearMap.proj ⟨c, hc⟩ else 0

theorem coordOrZero_apply_lt {k : Type*} [Semiring k] {n : ℕ} {c : ℕ} (hc : c < n)
    (u : Fin n → k) : coordOrZero c u = u ⟨c, hc⟩ := by simp [coordOrZero, hc]

/-- Sum of all coordinates linear functional on `Fin n → k`. -/
def sumCoordsLinear (k : Type*) [Semiring k] (n : ℕ) : (Fin n → k) →ₗ[k] k :=
  ∑ i : Fin n, LinearMap.proj i

theorem sumCoordsLinear_apply {k : Type*} [Semiring k] {n : ℕ} (u : Fin n → k) :
    sumCoordsLinear k n u = ∑ i : Fin n, u i := by simp [sumCoordsLinear]

private theorem sumCoordsLinear_single_one {k : Type*} [Semiring k] {n : ℕ} (i : Fin n) :
    sumCoordsLinear k n (Pi.single i 1) = 1 := by
  rw [sumCoordsLinear_apply, Finset.sum_eq_single i (fun _ _ hji ↦ Pi.single_eq_of_ne hji 1)
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp

/-- Splitting a finite product over `Fin d` (`2 ≤ d`) into the `0`, `1`, and `2 ≤ r` factors. -/
theorem prod_fin_split_two {M : Type*} [CommMonoid M] {d : ℕ} (hd : 2 ≤ d)
    (f : Fin d → M) : (∏ r : Fin d, f r) = f ⟨0, by omega⟩ * f ⟨1, by omega⟩ *
      ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 2 ≤ r.1), f r := by
  have huniv : (Finset.univ : Finset (Fin d)) = insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
      (Finset.univ.filter (fun r : Fin d ↦ 2 ≤ r.1))) := by
    ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff]; omega
  calc ∏ r : Fin d, f r = ∏ r ∈ insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
      (Finset.univ.filter (fun r : Fin d ↦ 2 ≤ r.1))), f r := by rw [← huniv]
    _ = _ := by
      rw [Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_insert (by simp), ← mul_assoc]

/-- If the standard-basis matrix of `φ` is a scalar matrix `algebraMap k _ c`, then `φ ∈ ⊥`. -/
theorem mem_bot_of_toMatrix'_eq_algebraMap {k : Type*} {n : ℕ} [CommRing k]
    {φ : Module.End k (Fin n → k)} {c : k}
    (hscalar : LinearMap.toMatrix' φ = algebraMap k (Matrix (Fin n) (Fin n) k) c) :
    φ ∈ (⊥ : Subalgebra k (Module.End k (Fin n → k))) := by
  rw [Algebra.mem_bot, Set.mem_range]; refine ⟨c, ?_⟩
  have hlin := congrArg Matrix.toLinAlgEquiv' hscalar
  change Matrix.toLin' (LinearMap.toMatrix' φ) =
      Matrix.toLinAlgEquiv' (algebraMap k (Matrix (Fin n) (Fin n) k) c) at hlin
  rw [Matrix.toLin'_toMatrix' φ, AlgEquiv.commutes] at hlin; exact hlin.symm

/-- Any central endomorphism `φ ∈ center Θ hd` satisfies
`(LinearMap.toMatrix' φ).transpose * sliceMatrix Θ r s m =
sliceMatrix Θ r s m * LinearMap.toMatrix' φ` on every coordinate slice matrix (`r ≠ s`). -/
theorem transpose_mul_sliceMatrix_eq_mul_of_mem_center {k : Type*} {d n : ℕ} [Field k]
    {Θ : (Fin d → (Fin n → k)) →ₘₗ[k] k} {hd : 3 ≤ d} {φ : Module.End k (Fin n → k)}
    (hφ : φ ∈ center Θ hd) {r s : Fin d} (hrs : r ≠ s) (m : Fin d → Fin n) :
    (LinearMap.toMatrix' φ).transpose * sliceMatrix Θ r s m =
      sliceMatrix Θ r s m * LinearMap.toMatrix' φ :=
  mem_formMatrixCenter_iff.mp ((centerAlgEquivFormMatrixCenter Θ hd ⟨φ, hφ⟩).2) r s hrs m

section ExampleDimTwo

/-- Explicit `d`-linear form on `k²` whose tensor entries in the standard basis satisfy
`a_{i₁ i₂ … i_d} = a_{i₁ i₂}` with `A = !![1, -1; 1, 0]`, i.e., evaluating `v` to
`(v 0 0 * v 1 0 - v 0 0 * v 1 1 + v 0 1 * v 1 0) * ∏_{r ≥ 2} (v r 0 + v r 1)` for `2 ≤ d`. -/
def exampleDimTwoForm (k : Type*) [Field k] (d : ℕ) : (Fin d → (Fin 2 → k)) →ₘₗ[k] k :=
  (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
      (fun r ↦ if r.1 = 0 then LinearMap.proj 0
        else if r.1 = 1 then LinearMap.proj 0 else sumCoordsLinear k 2) -
    (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
      (fun r ↦ if r.1 = 0 then LinearMap.proj 0
        else if r.1 = 1 then LinearMap.proj 1 else sumCoordsLinear k 2) +
    (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
      (fun r ↦ if r.1 = 0 then LinearMap.proj 1
        else if r.1 = 1 then LinearMap.proj 0 else sumCoordsLinear k 2)

theorem exampleDimTwoForm_def (k : Type*) [Field k] (d : ℕ) : exampleDimTwoForm k d =
      (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap (fun r ↦ if r.1 = 0 then
          LinearMap.proj 0 else if r.1 = 1 then LinearMap.proj 0 else sumCoordsLinear k 2) -
        (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap (fun r ↦ if r.1 = 0 then
          LinearMap.proj 0 else if r.1 = 1 then LinearMap.proj 1 else sumCoordsLinear k 2) +
        (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap (fun r ↦ if r.1 = 0 then
          LinearMap.proj 1 else if r.1 = 1 then LinearMap.proj 0 else sumCoordsLinear k 2) := rfl

/-- Explicit evaluation formula for `exampleDimTwoForm` when `2 ≤ d`. -/
theorem exampleDimTwoForm_apply {k : Type*} [Field k] {d : ℕ} (hd : 2 ≤ d)
    (v : Fin d → (Fin 2 → k)) : exampleDimTwoForm k d v =
      (v ⟨0, by omega⟩ 0 * v ⟨1, by omega⟩ 0 - v ⟨0, by omega⟩ 0 * v ⟨1, by omega⟩ 1 +
        v ⟨0, by omega⟩ 1 * v ⟨1, by omega⟩ 0) *
        ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 2 ≤ r.1), (v r 0 + v r 1) := by
  have hterm (a b : Fin 2) : (∏ r : Fin d, (if r.1 = 0 then LinearMap.proj a
        else if r.1 = 1 then LinearMap.proj b else sumCoordsLinear k 2) (v r)) =
      v ⟨0, by omega⟩ a * v ⟨1, by omega⟩ b *
        ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 2 ≤ r.1), (v r 0 + v r 1) := by
    rw [prod_fin_split_two hd, show (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 2 ≤ r.1),
        (if r.1 = 0 then LinearMap.proj a else if r.1 = 1 then LinearMap.proj b
          else sumCoordsLinear k 2) (v r)) =
        ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 2 ≤ r.1), (v r 0 + v r 1) from
      Finset.prod_congr rfl fun r hr ↦ by
        have hr2 : 2 ≤ r.1 := (Finset.mem_filter.mp hr).2
        simp [show r.1 ≠ 0 by omega, show r.1 ≠ 1 by omega, sumCoordsLinear_apply,
          Fin.sum_univ_two]]
    simp
  simp only [exampleDimTwoForm, add_apply, sub_apply, compLinearMap_apply, mkPiAlgebra_apply]
  rw [hterm 0 0, hterm 0 1, hterm 1 0]; ring

/-- On basis tuples `t ↦ Pi.single (m t) 1` (`2 ≤ d`), `exampleDimTwoForm` reproduces the `2 × 2`
matrix `!![1, -1; 1, 0]` in its first two slots independently of the remaining indices. -/
theorem exampleDimTwoForm_apply_single {k : Type*} [Field k] {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d → Fin 2) :
    exampleDimTwoForm k d (fun t ↦ Pi.single (m t) 1) =
      if m ⟨0, by omega⟩ = 0 then if m ⟨1, by omega⟩ = 0 then 1 else -1
      else if m ⟨1, by omega⟩ = 0 then 1 else 0 := by
  rw [exampleDimTwoForm_apply hd]
  have hprod : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 2 ≤ r.1),
      ((Pi.single (m r) 1 : Fin 2 → k) 0 + (Pi.single (m r) 1 : Fin 2 → k) 1)) = 1 :=
    Finset.prod_eq_one fun r _ ↦ by
      have h := sumCoordsLinear_single_one (k := k) (m r)
      rw [sumCoordsLinear_apply, Fin.sum_univ_two] at h; exact h
  rw [hprod, mul_one]
  rcases Fin.exists_fin_two.mp ⟨m ⟨0, by omega⟩, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨m ⟨1, by omega⟩, rfl⟩ with h1 | h1 <;> simp [h0, h1]

/-- Over every field `k` and every `3 ≤ d`, `exampleDimTwoForm k d` is central. -/
theorem isCentral_exampleDimTwoForm {k : Type*} [Field k] {d : ℕ} (hd : 3 ≤ d) :
    IsCentral (exampleDimTwoForm k d) hd := by
  rw [isCentral_iff_center_eq_bot _ hd, eq_bot_iff]; intro φ hφ
  let X := LinearMap.toMatrix' φ; let r : Fin d := ⟨1, by omega⟩; let s : Fin d := ⟨2, by omega⟩
  have hrs : r ≠ s := by simp [Fin.ext_iff, r, s]
  let m : Fin d → Fin 2 := fun _ ↦ 1
  have hslice : sliceMatrix (exampleDimTwoForm k d) r s m =
      Matrix.of fun i _ : Fin 2 ↦ if i = 0 then 1 else 0 := by
    ext i j; rw [sliceMatrix_apply_piSingle, exampleDimTwoForm_apply_single (by omega)]
    have hm0 : Function.update (Function.update m r i) s j ⟨0, by omega⟩ = 1 := by simp [m, r, s]
    have hm1 : Function.update (Function.update m r i) s j ⟨1, by omega⟩ = i := by
      simp [Function.update_of_ne (by simp [Fin.ext_iff, s] : (⟨1, by omega⟩ : Fin d) ≠ s), r]
    rw [hm0, hm1]; simp
  have heq := transpose_mul_sliceMatrix_eq_mul_of_mem_center hφ hrs m
  change X.transpose * sliceMatrix (exampleDimTwoForm k d) r s m =
      sliceMatrix (exampleDimTwoForm k d) r s m * X at heq
  rw [hslice] at heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 0) heq
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 1 0) heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k ↦ M 0 1) heq
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.of_apply,
    ↓reduceIte, ite_eq_right (fun h ↦ absurd h (by decide : (1 : Fin 2) ≠ 0)), mul_one, mul_zero,
    add_zero, zero_mul, one_mul] at h00 h10 h01
  have hx10 : X 1 0 = 0 := by simpa [add_sub_cancel_left] using (sub_eq_zero.mpr h00.symm)
  have hx01 : X 0 1 = 0 := h10
  have hx11 : X 1 1 = X 0 0 := by rw [hx01, zero_add] at h01; exact h01.symm
  refine mem_bot_of_toMatrix'_eq_algebraMap (c := X 0 0) ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [X, Algebra.algebraMap_eq_smul_one, hx10, hx01, hx11]

/-- Over every field `k` and every `2 ≤ d`, `exampleDimTwoForm k d` is jointly nondegenerate. -/
theorem isJointNondegenerate_exampleDimTwoForm {k : Type*} [Field k] {d : ℕ} (hd : 2 ≤ d) :
    IsJointNondegenerate (exampleDimTwoForm k d) := by
  rw [isJointNondegenerate_iff]; intro u hu
  let r₀ : Fin d := ⟨0, by omega⟩; let r₁ : Fin d := ⟨1, by omega⟩
  have h01 : r₀ ≠ r₁ := by simp [Fin.ext_iff, r₀, r₁]
  have htail (b : Fin 2) :
      (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 2 ≤ r.1),
        (Function.update (Function.update (fun _ : Fin d ↦ (Pi.single 0 1 : Fin 2 → k)) r₁
          (Pi.single b 1)) r₀ u r 0 +
        Function.update (Function.update (fun _ : Fin d ↦ (Pi.single 0 1 : Fin 2 → k)) r₁
          (Pi.single b 1)) r₀ u r 1)) = 1 :=
    Finset.prod_eq_one fun r hr ↦ by
      have hr2 : 2 ≤ r.1 := (Finset.mem_filter.mp hr).2
      simp [show r ≠ r₀ by simp [Fin.ext_iff, r₀]; omega,
        show r ≠ r₁ by simp [Fin.ext_iff, r₁]; omega]
  have eq1 := hu r₀ (Function.update (fun _ ↦ Pi.single 0 1) r₁ (Pi.single 1 1))
  rw [exampleDimTwoForm_apply hd, htail 1] at eq1
  simp only [r₀, r₁, Function.update_self, Function.update_of_ne h01.symm, Pi.single_eq_same,
    Fin.isValue, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, mul_one, zero_sub,
    add_zero, neg_eq_zero] at eq1
  have eq0 := hu r₀ (Function.update (fun _ ↦ Pi.single 0 1) r₁ (Pi.single 0 1))
  rw [exampleDimTwoForm_apply hd, htail 0] at eq0
  simp only [r₀, r₁, Function.update_self, Function.update_of_ne h01.symm, Pi.single_eq_same,
    Fin.isValue, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_one, mul_zero, sub_zero,
    eq1, zero_add] at eq0
  ext i; fin_cases i <;> [exact eq1; exact eq0]

/-- Explicit witness that `exampleDimTwoForm k d` (`3 ≤ d`) is not invariant under swapping slots
`0` and `2` over any field `k` (including characteristic `2`). -/
theorem exists_apply_ne_swap_exampleDimTwoForm (k : Type*) [Field k] {d : ℕ} (hd : 3 ≤ d) :
    ∃ v : Fin d → (Fin 2 → k),
      exampleDimTwoForm k d v ≠
        exampleDimTwoForm k d (v ∘ Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩) := by
  let r₀ : Fin d := ⟨0, by omega⟩; let r₂ : Fin d := ⟨2, by omega⟩
  let m : Fin d → Fin 2 := Function.update (fun _ ↦ 1) r₂ 0
  refine ⟨fun t ↦ Pi.single (m t) 1, ?_⟩
  have hcomp : ((fun t ↦ (Pi.single (m t) 1 : Fin 2 → k)) ∘ Equiv.swap r₀ r₂) =
      fun t ↦ Pi.single (m (Equiv.swap r₀ r₂ t)) 1 := rfl
  rw [exampleDimTwoForm_apply_single (by omega), hcomp, exampleDimTwoForm_apply_single (by omega)]
  have hm0 : m r₀ = 1 := by simp [m, show r₀ ≠ r₂ by simp [Fin.ext_iff, r₀, r₂]]
  have hm1 : m ⟨1, by omega⟩ = 1 := by
    simp [m, show (⟨1, by omega⟩ : Fin d) ≠ r₂ by simp [Fin.ext_iff, r₂]]
  have hswap0 : m (Equiv.swap r₀ r₂ r₀) = 0 := by simp [m]
  have hswap1 : m (Equiv.swap r₀ r₂ ⟨1, by omega⟩) = 1 := by
    rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, r₀]) (by simp [Fin.ext_iff, r₂]), hm1]
  change (if m r₀ = 0 then _ else _) ≠ (if m (Equiv.swap r₀ r₂ r₀) = 0 then _ else _)
  rw [hm0, hm1, hswap0, hswap1]; simp

/-- Over every field `k` and every `3 ≤ d`, `exampleDimTwoForm k d` is not symmetric. -/
theorem not_isSymmetric_exampleDimTwoForm {k : Type*} [Field k] {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsSymmetric (exampleDimTwoForm k d) := by
  intro hsym; obtain ⟨v, hv⟩ := exists_apply_ne_swap_exampleDimTwoForm k hd
  exact hv (congrArg (fun f : (Fin d → (Fin 2 → k)) →ₘₗ[k] k ↦ f v)
    (hsym (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩))).symm

end ExampleDimTwo

section ExampleHigherDim

/-- Explicit `d`-linear form on `kⁿ` associated to vectors `p, q : Fin n → k`, whose `(1, 2)`-slice
matrices along the first slot `i₀ = 0, 1, 2` (for `3 ≤ d` and `3 ≤ n`) are `Matrix.diagonal p`,
`Matrix.diagonal q`, and the all-ones matrix `Matrix.of fun _ _ ↦ 1`, and `0` for `3 ≤ i₀`. -/
def exampleHigherDimForm {k : Type*} [CommSemiring k] {n : ℕ} (d : ℕ) (p q : Fin n → k) :
    (Fin d → (Fin n → k)) →ₘₗ[k] k :=
  (∑ a : Fin n, p a • (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
      (fun r ↦ if r.1 = 0 then coordOrZero 0 else if r.1 = 1 then LinearMap.proj a
        else if r.1 = 2 then LinearMap.proj a else sumCoordsLinear k n)) +
    (∑ a : Fin n, q a • (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
      (fun r ↦ if r.1 = 0 then coordOrZero 1 else if r.1 = 1 then LinearMap.proj a
        else if r.1 = 2 then LinearMap.proj a else sumCoordsLinear k n)) +
    (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
      (fun r ↦ if r.1 = 0 then coordOrZero 2 else sumCoordsLinear k n)

theorem exampleHigherDimForm_def {k : Type*} [CommSemiring k] {n : ℕ} (d : ℕ)
    (p q : Fin n → k) : exampleHigherDimForm d p q =
      (∑ a : Fin n, p a • (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
          (fun r ↦ if r.1 = 0 then coordOrZero 0 else if r.1 = 1 then LinearMap.proj a
            else if r.1 = 2 then LinearMap.proj a else sumCoordsLinear k n)) +
        (∑ a : Fin n, q a • (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
          (fun r ↦ if r.1 = 0 then coordOrZero 1 else if r.1 = 1 then LinearMap.proj a
            else if r.1 = 2 then LinearMap.proj a else sumCoordsLinear k n)) +
        (MultilinearMap.mkPiAlgebra k (Fin d) k).compLinearMap
          (fun r ↦ if r.1 = 0 then coordOrZero 2 else sumCoordsLinear k n) := rfl

private theorem prod_fin_split_three {M : Type*} [CommMonoid M] {d : ℕ} (hd : 3 ≤ d)
    (f : Fin d → M) : (∏ r : Fin d, f r) = f ⟨0, by omega⟩ * f ⟨1, by omega⟩ * f ⟨2, by omega⟩ *
      ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1), f r := by
  have huniv : (Finset.univ : Finset (Fin d)) =
      insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (insert ⟨2, by omega⟩
        (Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1)))) := by
    ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff]; omega
  calc ∏ r : Fin d, f r = ∏ r ∈ insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩ (insert ⟨2, by omega⟩
      (Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1)))), f r := by rw [← huniv]
    _ = _ := by
      rw [Finset.prod_insert (by simp [Fin.ext_iff]), Finset.prod_insert (by simp [Fin.ext_iff]),
        Finset.prod_insert (by simp)]
      simp only [mul_assoc]

/-- Splitting a finite product over `Fin d` (`3 ≤ d`) when factors for `3 ≤ r` agree with `g`. -/
theorem prod_fin_split_three_const_tail {M : Type*} [CommMonoid M] {d : ℕ} (hd : 3 ≤ d)
    (f g : Fin d → M) (hfg : ∀ r : Fin d, 3 ≤ r.1 → f r = g r) : (∏ r : Fin d, f r) =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ * f ⟨2, by omega⟩ *
        ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1), g r := by
  rw [prod_fin_split_three hd]; congr 1
  exact Finset.prod_congr rfl fun r hr ↦ hfg r (Finset.mem_filter.mp hr).2

/-- Evaluation of a product of slot-dependent linear functionals branching on slots `0, 1, 2`. -/
theorem prod_fin_three_if_apply {k : Type*} [CommSemiring k] {d n : ℕ} (hd : 3 ≤ d)
    (f₀ f₁ f₂ f₃ : (Fin n → k) →ₗ[k] k) (v : Fin d → (Fin n → k)) :
    (∏ r : Fin d, (if r.1 = 0 then f₀ else if r.1 = 1 then f₁
        else if r.1 = 2 then f₂ else f₃) (v r)) =
      f₀ (v ⟨0, by omega⟩) * f₁ (v ⟨1, by omega⟩) * f₂ (v ⟨2, by omega⟩) *
        ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1), f₃ (v r) := by
  rw [prod_fin_split_three_const_tail hd _ (fun r ↦ f₃ (v r)) (fun r hr ↦ by
    simp [show r.1 ≠ 0 by omega, show r.1 ≠ 1 by omega, show r.1 ≠ 2 by omega])]
  simp

/-- Explicit evaluation formula for `exampleHigherDimForm` when `3 ≤ d` and `3 ≤ n`. -/
theorem exampleHigherDimForm_apply {k : Type*} [CommSemiring k] {d n : ℕ} (hd : 3 ≤ d)
    (hn : 3 ≤ n) (p q : Fin n → k) (v : Fin d → (Fin n → k)) :
    exampleHigherDimForm d p q v =
      (v ⟨0, by omega⟩ ⟨0, by omega⟩ * ∑ a : Fin n, p a * v ⟨1, by omega⟩ a * v ⟨2, by omega⟩ a +
        v ⟨0, by omega⟩ ⟨1, by omega⟩ * ∑ a : Fin n, q a * v ⟨1, by omega⟩ a * v ⟨2, by omega⟩ a +
        v ⟨0, by omega⟩ ⟨2, by omega⟩ * (∑ a : Fin n, v ⟨1, by omega⟩ a) *
          (∑ b : Fin n, v ⟨2, by omega⟩ b)) *
        ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1), ∑ a : Fin n, v r a := by
  let tail := ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1), ∑ a : Fin n, v r a
  have hdiag (c : ℕ) (hc : c < n) (w : Fin n → k) :
      (∑ a : Fin n, w a * ∏ r : Fin d, (if r.1 = 0 then coordOrZero c
        else if r.1 = 1 then LinearMap.proj a else if r.1 = 2 then LinearMap.proj a
        else sumCoordsLinear k n) (v r)) =
        (v ⟨0, by omega⟩ ⟨c, hc⟩ * ∑ a : Fin n, w a * v ⟨1, by omega⟩ a * v ⟨2, by omega⟩ a) *
          tail := by
    have hterm (a : Fin n) : w a * (∏ r : Fin d, (if r.1 = 0 then coordOrZero c
        else if r.1 = 1 then LinearMap.proj a else if r.1 = 2 then LinearMap.proj a
        else sumCoordsLinear k n) (v r)) =
        v ⟨0, by omega⟩ ⟨c, hc⟩ * (w a * v ⟨1, by omega⟩ a * v ⟨2, by omega⟩ a) * tail := by
      rw [prod_fin_three_if_apply hd]; simp [coordOrZero_apply_lt hc, sumCoordsLinear_apply, tail]
      ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  have hones : (∏ r : Fin d, (if r.1 = 0 then coordOrZero 2 else sumCoordsLinear k n) (v r)) =
      (v ⟨0, by omega⟩ ⟨2, by omega⟩ * (∑ a : Fin n, v ⟨1, by omega⟩ a) *
        (∑ b : Fin n, v ⟨2, by omega⟩ b)) * tail := by
    rw [prod_fin_split_three_const_tail hd _ (fun r ↦ ∑ x : Fin n, v r x) (fun r hr ↦ by
      simp [ite_eq_right (fun h ↦ absurd h (by omega : r.1 ≠ 0)), sumCoordsLinear_apply])]
    simp [coordOrZero_apply_lt (by omega : 2 < n), sumCoordsLinear_apply]; rfl
  simp only [exampleHigherDimForm, add_apply, sum_apply, smul_apply, smul_eq_mul,
    compLinearMap_apply, mkPiAlgebra_apply]
  rw [hdiag 0 (by omega) p, hdiag 1 (by omega) q, hones]; ring

/-- Evaluation of `exampleHigherDimForm d p q` on standard basis tuples (`3 ≤ d`, `3 ≤ n`). -/
theorem exampleHigherDimForm_apply_single {k : Type*} [CommSemiring k] {d n : ℕ} (hd : 3 ≤ d)
    (hn : 3 ≤ n) (p q : Fin n → k) (m : Fin d → Fin n) :
    exampleHigherDimForm d p q (fun t ↦ Pi.single (m t) 1) =
      if (m ⟨0, by omega⟩).1 = 0 then
        if m ⟨1, by omega⟩ = m ⟨2, by omega⟩ then p (m ⟨1, by omega⟩) else 0
      else if (m ⟨0, by omega⟩).1 = 1 then
        if m ⟨1, by omega⟩ = m ⟨2, by omega⟩ then q (m ⟨1, by omega⟩) else 0
      else if (m ⟨0, by omega⟩).1 = 2 then 1 else 0 := by
  rw [exampleHigherDimForm_apply hd hn]
  have hsum_single (i : Fin n) : (∑ a : Fin n, (Pi.single i 1 : Fin n → k) a) = 1 := by
    have h := sumCoordsLinear_single_one (k := k) i; rw [sumCoordsLinear_apply] at h; exact h
  have htail : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1),
      ∑ a : Fin n, (Pi.single (m r) 1 : Fin n → k) a) = 1 :=
    Finset.prod_eq_one fun r _ ↦ hsum_single (m r)
  have hdiag_sum (w : Fin n → k) :
      (∑ a : Fin n, w a * (Pi.single (m ⟨1, by omega⟩) 1 : Fin n → k) a *
        (Pi.single (m ⟨2, by omega⟩) 1 : Fin n → k) a) =
        if m ⟨1, by omega⟩ = m ⟨2, by omega⟩ then w (m ⟨1, by omega⟩) else 0 := by
    rw [Finset.sum_eq_single (m ⟨1, by omega⟩)
      (fun a _ ha ↦ by simp [Pi.single_eq_of_ne ha]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rcases eq_or_ne (m ⟨1, by omega⟩) (m ⟨2, by omega⟩) with heq | hne <;> [simp [heq]; simp [hne]]
  rw [htail, mul_one, hsum_single, hsum_single, mul_one, mul_one, hdiag_sum p, hdiag_sum q]
  have h0 (c : ℕ) (hc : c < n) : (Pi.single (m ⟨0, by omega⟩) 1 : Fin n → k) ⟨c, hc⟩ =
      if (m ⟨0, by omega⟩).1 = c then 1 else 0 := by
    rcases eq_or_ne (m ⟨0, by omega⟩) ⟨c, hc⟩ with heq | hne
    · simp [heq]
    · have hne' : (m ⟨0, by omega⟩).1 ≠ c := fun hv ↦ hne (Fin.ext hv)
      simp [Pi.single_eq_of_ne hne.symm, hne']
  rw [h0 0 (by omega), h0 1 (by omega), h0 2 (by omega)]
  rcases eq_or_ne (m ⟨0, by omega⟩).1 0 with hc0 | hc0
  · simp [hc0]
  · rcases eq_or_ne (m ⟨0, by omega⟩).1 1 with hc1 | hc1
    · simp [hc1]
    · rcases eq_or_ne (m ⟨0, by omega⟩).1 2 with hc2 | hc2 <;> simp [hc0, hc1, hc2]

/-- Given `3 ≤ d`, `3 ≤ n`, and nonzero parameters `p, q : Fin n → k` satisfying
`p j / p i ≠ q j / q i` for `i ≠ j`, `exampleHigherDimForm d p q` is central. -/
theorem isCentral_exampleHigherDimForm {k : Type*} [Field k] {d n : ℕ} (hd : 3 ≤ d)
    (hn : 3 ≤ n) {p q : Fin n → k} (hp : ∀ i, p i ≠ 0) (hq : ∀ i, q i ≠ 0)
    (hpq : ∀ i j, i ≠ j → p j / p i ≠ q j / q i) :
    IsCentral (exampleHigherDimForm d p q) hd := by
  have _ : Nontrivial (Fin n → k) :=
    ⟨0, Pi.single ⟨0, by omega⟩ 1, fun h ↦ one_ne_zero (congrFun h ⟨0, by omega⟩).symm⟩
  rw [isCentral_iff_center_eq_bot _ hd, eq_bot_iff]; intro φ hφ
  let X := LinearMap.toMatrix' φ
  let r : Fin d := ⟨1, by omega⟩; let s : Fin d := ⟨2, by omega⟩
  have hrs : r ≠ s := by simp [Fin.ext_iff, r, s]
  have hslice_diag (c : ℕ) (hc : c < n) :
      sliceMatrix (exampleHigherDimForm d p q) r s (fun _ ↦ ⟨c, hc⟩) =
        if c = 0 then Matrix.diagonal p else if c = 1 then Matrix.diagonal q
        else if c = 2 then Matrix.of (fun _ _ ↦ 1) else 0 := by
    ext i j; rw [sliceMatrix_apply_piSingle, exampleHigherDimForm_apply_single hd hn]
    have hm0 : (Function.update (Function.update (fun _ : Fin d ↦ (⟨c, hc⟩ : Fin n)) r i) s j
        ⟨0, by omega⟩).1 = c := by
      simp [show (⟨0, by omega⟩ : Fin d) ≠ r by simp [Fin.ext_iff, r],
        show (⟨0, by omega⟩ : Fin d) ≠ s by simp [Fin.ext_iff, s]]
    rw [hm0, show Function.update (Function.update (fun _ : Fin d ↦ (⟨c, hc⟩ : Fin n)) r i) s j
        ⟨1, by omega⟩ = i by simp [Function.update_of_ne hrs, r],
      show Function.update (Function.update (fun _ : Fin d ↦ (⟨c, hc⟩ : Fin n)) r i) s j
        ⟨2, by omega⟩ = j by simp [s]]
    rcases eq_or_ne c 0 with rfl | hc0; · simp [Matrix.diagonal_apply]
    · rcases eq_or_ne c 1 with rfl | hc1; · simp [hc0, Matrix.diagonal_apply]
      · rcases eq_or_ne c 2 with rfl | hc2 <;> [simp [hc0, hc1]; simp [hc0, hc1, hc2]]
  have hA (c : ℕ) (hc : c < n) :=
    transpose_mul_sliceMatrix_eq_mul_of_mem_center hφ hrs (fun _ ↦ ⟨c, hc⟩)
  have hA1 := hA 0 (by omega); have hA2 := hA 1 (by omega); have hA3 := hA 2 (by omega)
  change X.transpose * _ = _ * X at hA1 hA2 hA3
  rw [hslice_diag 0 (by omega)] at hA1; simp only [↓reduceIte] at hA1
  rw [hslice_diag 1 (by omega)] at hA2; simp only [Nat.one_ne_zero, ↓reduceIte] at hA2
  rw [hslice_diag 2 (by omega)] at hA3
  simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at hA3
  have hXdiag {i j : Fin n} (hij : i ≠ j) : X i j = 0 := by
    have eq1 := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M i j) hA1
    have eq2 := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M i j) hA2
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply] at eq1 eq2
    by_contra hxij
    have hxji : X j i ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at eq1; exact mul_ne_zero (hp i) hxij eq1.symm
    have hcross : p j * q i * X j i = q j * p i * X j i := by
      calc p j * q i * X j i = q i * (X j i * p j) := by ring
        _ = q i * (p i * X i j) := by rw [eq1]
        _ = p i * (q i * X i j) := by ring
        _ = p i * (X j i * q j) := by rw [← eq2]
        _ = q j * p i * X j i := by ring
    exact hpq i j hij ((div_eq_div_iff (hp i) (hq i)).mpr (mul_right_cancel₀ hxji hcross))
  have hXconst (i : Fin n) : X i i = X ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    have eq3 := congrArg (fun M : Matrix (Fin n) (Fin n) k ↦ M i ⟨0, by omega⟩) hA3
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mul_one, one_mul] at eq3
    rwa [Finset.sum_eq_single i (fun _ _ hai ↦ hXdiag hai) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single ⟨0, by omega⟩ (fun _ _ hb0 ↦ hXdiag hb0)
        (fun h ↦ absurd (Finset.mem_univ _) h)] at eq3
  refine mem_bot_of_toMatrix'_eq_algebraMap (c := X ⟨0, by omega⟩ ⟨0, by omega⟩) ?_
  ext i j; rcases eq_or_ne i j with rfl | hij <;>
    [simp [X, Algebra.algebraMap_eq_smul_one, hXconst i];
      simp [X, Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hij, hXdiag hij]]

/-- Given `3 ≤ d`, `3 ≤ n`, and `∀ i, p i ≠ 0`, `exampleHigherDimForm d p q` is jointly
nondegenerate. -/
theorem isJointNondegenerate_exampleHigherDimForm {k : Type*} [Field k] {d n : ℕ} (hd : 3 ≤ d)
    (hn : 3 ≤ n) {p q : Fin n → k} (hp : ∀ i, p i ≠ 0) :
    IsJointNondegenerate (exampleHigherDimForm d p q) := by
  rw [isJointNondegenerate_iff]; intro u hu; ext i
  let r₀ : Fin d := ⟨0, by omega⟩; let r₁ : Fin d := ⟨1, by omega⟩; let r₂ : Fin d := ⟨2, by omega⟩
  let v : Fin d → (Fin n → k) :=
    Function.update (fun _ ↦ Pi.single ⟨0, by omega⟩ 1) r₂ (Pi.single i 1)
  have hv := hu r₁ v; rw [exampleHigherDimForm_apply hd hn] at hv
  have hv0 : Function.update v r₁ u r₀ = Pi.single ⟨0, by omega⟩ 1 := by
    simp [v, Function.update_of_ne (by simp [Fin.ext_iff, r₀, r₁] : r₀ ≠ r₁),
      Function.update_of_ne (by simp [Fin.ext_iff, r₂, r₀] : r₀ ≠ r₂)]
  have htail : (∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1),
      ∑ a : Fin n, Function.update v r₁ u r a) = 1 :=
    Finset.prod_eq_one fun r hr ↦ by
      have hr3 : 3 ≤ r.1 := (Finset.mem_filter.mp hr).2
      simp [v, show r ≠ r₁ by simp [Fin.ext_iff, r₁]; omega,
        show r ≠ r₂ by simp [Fin.ext_iff, r₂]; omega]
  change (_ * ∏ r ∈ Finset.univ.filter (fun r : Fin d ↦ 3 ≤ r.1),
    ∑ a : Fin n, Function.update v r₁ u r a) = 0 at hv
  rw [htail, mul_one, hv0, Function.update_self,
    show Function.update v r₁ u r₂ = Pi.single i 1 by
      simp [v, Function.update_of_ne (by simp [Fin.ext_iff, r₂, r₁] : r₂ ≠ r₁)]] at hv
  simp only [Pi.single_eq_same,
    Pi.single_eq_of_ne (by simp [Fin.ext_iff] : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
    Pi.single_eq_of_ne (by simp [Fin.ext_iff] : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩),
    one_mul, zero_mul, add_zero] at hv
  rw [Finset.sum_eq_single i (fun a _ hai ↦ by simp [Pi.single_eq_of_ne hai])
    (fun h ↦ absurd (Finset.mem_univ _) h)] at hv
  simp only [Pi.single_eq_same, mul_one] at hv
  exact (mul_eq_zero.mp hv).resolve_left (hp i)

/-- Over any field `k` with `n < ENat.card k` (equivalently `n ≤ |kˣ|`), there exist nonzero
vectors `p, q : Fin n → k` satisfying `p j / p i ≠ q j / q i` for all `i ≠ j`. -/
theorem exists_exampleHigherDimParams_of_lt_card {k : Type*} [Field k] {n : ℕ}
    (hcard : (n : ENat) < ENat.card k) :
    ∃ p q : Fin n → k,
      (∀ i, p i ≠ 0) ∧ (∀ i, q i ≠ 0) ∧ ∀ i j, i ≠ j → p j / p i ≠ q j / q i := by
  classical
  have hex_emb : Nonempty (Fin n ↪ {x : k // x ≠ 0}) := by
    rcases finite_or_infinite k with hfin | hinf
    · cases nonempty_fintype k; rw [ENat.card_eq_coe_fintype_card, Nat.cast_lt] at hcard
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    · let f := Set.Infinite.natEmbedding (Set.univ \ {(0 : k)})
        (Set.infinite_univ.sdiff (Set.finite_singleton 0))
      exact ⟨⟨fun i ↦ ⟨(f i.1).1, (f i.1).2.2⟩, fun i j hij ↦
        Fin.ext (f.injective (Subtype.ext (congrArg (fun x : {x : k // x ≠ 0} ↦ x.1) hij)))⟩⟩
  obtain ⟨emb⟩ := hex_emb
  refine ⟨fun _ ↦ 1, fun i ↦ (emb i).1, fun _ ↦ one_ne_zero, fun i ↦ (emb i).2,
    fun i j hij heq ↦ ?_⟩
  rw [div_self one_ne_zero, eq_comm, div_eq_one_iff_eq (emb i).2] at heq
  exact hij (emb.injective (Subtype.ext heq.symm))

/-- Over any infinite field `k`, every dimension `n` admits nonzero parameters `p, q : Fin n → k`
satisfying `p j / p i ≠ q j / q i` for all `i ≠ j`. -/
theorem exists_exampleHigherDimParams_of_infinite (k : Type*) [Field k] [Infinite k] (n : ℕ) :
    ∃ p q : Fin n → k,
      (∀ i, p i ≠ 0) ∧ (∀ i, q i ≠ 0) ∧ ∀ i j, i ≠ j → p j / p i ≠ q j / q i :=
  exists_exampleHigherDimParams_of_lt_card (by simp)

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Erratum 1a disproof**: over the prime field `ZMod 5` (which has characteristic `5 > 3`), for
`n = 5 ≥ 3` there do **not** exist nonzero vectors `p, q : Fin 5 → ZMod 5` satisfying
`p j / p i ≠ q j / q i` for all `i ≠ j`. -/
theorem not_exists_exampleHigherDimParams_zmod5 :
    ¬ ∃ p q : Fin 5 → ZMod 5,
      (∀ i, p i ≠ 0) ∧ (∀ i, q i ≠ 0) ∧ ∀ i j, i ≠ j → p j / p i ≠ q j / q i := by
  rintro ⟨p, q, hp, hq, hpq⟩
  let u : Fin 5 → (ZMod 5)ˣ := fun i ↦ Units.mk0 (p i / q i) (div_ne_zero (hp i) (hq i))
  have hinj : Function.Injective u := fun i j hij ↦ by
    by_contra hne
    have hmul : p i * q j = p j * q i := (div_eq_div_iff (hq i) (hq j)).mp (congrArg Units.val hij)
    exact hpq i j hne ((div_eq_div_iff (hp i) (hq i)).mpr (by linear_combination -hmul))
  have hle := Fintype.card_le_of_injective u hinj
  have hcardU : Fintype.card (ZMod 5)ˣ = 4 := by decide
  rw [Fintype.card_fin] at hle; omega

end ExampleHigherDim

end Papers.arxiv_2110_07915
