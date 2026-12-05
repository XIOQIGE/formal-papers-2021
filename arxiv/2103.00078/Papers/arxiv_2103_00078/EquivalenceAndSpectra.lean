module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Canteaut, Alain Couvreur, Léo Perrin,
   "Recovering or Testing Extended-Affine Equivalence", arXiv:2103.00078,
   https://arxiv.org/abs/2103.00078. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SpectralDecomposition
public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import PaperLib.Combinatorics.BooleanFunction.DirectionalDerivative
public import PaperLib.Combinatorics.BooleanFunction.Vectorial
public import PaperLib.FieldTheory.Finite.DifferentialUniformity
public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.FieldTheory.Finite.Basic

/-!
# Vectorial Boolean Equivalence, Spectra, and Differential Properties

Develops Sections 1–2 of `arXiv:2103.00078` for $F \colon \mathbb{F}_2^n \to \mathbb{F}_2^m$
using `ZMod 2`, `AffineEquiv`, `AffineMap`, `TauCeti.LinearCode`, and `Multiset`.

## Main declarations

* `Papers.arxiv_2103_00078.IsAffineEquiv`, `Papers.arxiv_2103_00078.IsExtendedAffineEquiv`:
  affine and extended-affine (EA) equivalence of Boolean functions, with reflexivity, symmetry,
  transitivity, and matrix/translation decompositions (`affineLinearMat`, `affineMapLinearMat`).
* `Papers.arxiv_2103_00078.assocCode`,
  `Papers.arxiv_2103_00078.isCCZEquiv_imp_codePermutationEquivalent`: linear code of $1$, $x_i$,
  and $F_j(x)$, preserving `TauCeti.IsPermutationEquivalent` under CCZ-equivalence.
* `Papers.arxiv_2103_00078.derivVec`, `Papers.arxiv_2103_00078.ddtEntry`,
  `Papers.arxiv_2103_00078.diffUniformity`, `Papers.arxiv_2103_00078.diffSpectrum`,
  `Papers.arxiv_2103_00078.fullDdtMult`, `Papers.arxiv_2103_00078.IsPerfectNonlinear`,
  `Papers.arxiv_2103_00078.IsAlmostPerfectNonlinear`: derivatives, DDT, diff. uniformity &
  spectrum ($a \neq 0$), full DDT, evenness, PN ($2^{n-m} \le \delta(F)$), APN ($2 \le \delta(F)$).
* `Papers.arxiv_2103_00078.signZMod2`, `Papers.arxiv_2103_00078.walshTransform`,
  `Papers.arxiv_2103_00078.walshSpectrum`, `Papers.arxiv_2103_00078.extendedWalshSpectrum`,
  `Papers.arxiv_2103_00078.walshTransform_cast_eq_walshFourier`: Walsh transform, signed/extended
  Walsh spectra, and compatibility with `BooleanFunction.walshFourier`.
* `Papers.arxiv_2103_00078.graphSet`, `Papers.arxiv_2103_00078.IsCCZEquiv.diffUniformity_eq`,
  `Papers.arxiv_2103_00078.prodDot`, `Papers.arxiv_2103_00078.IsCCZEquiv.diffSpectrum_eq`,
  `Papers.arxiv_2103_00078.IsCCZEquiv`, `Papers.arxiv_2103_00078.IsAdmissibleAffine`,
  `Papers.arxiv_2103_00078.prodTranspose`, `Papers.arxiv_2103_00078.prodTransposeEquiv`,
  `Papers.arxiv_2103_00078.IsExtendedAffineEquiv.isCCZEquiv`,
  `Papers.arxiv_2103_00078.IsCCZEquiv.extendedWalshSpectrum_eq`: CCZ-equiv., admissible
  affine permutations, product transpose, EA $\implies$ CCZ, diff. & extended Walsh invariance.

## Source correspondence (`ArXiv_final_2.tex`)

* Section 1 (`sec:intro`): EA Equivalence (lines 230–237), associated code (lines 320–332).
* Section 2 (`sec:preliminaries`): Derivative, DDT, Differential Spectrum, Walsh Transform,
  CCZ-equivalence, Admissible Affine Permutations (lines 582–625, 646–675).
* Section 4.1.1 (`sec:invariants-list-old`): CCZ-invariance notes (lines 2337–2342).
-/

@[expose] public section

namespace Papers.arxiv_2103_00078

open Finset Matrix BooleanFunction
open scoped BigOperators

section ZMod2Helpers

private lemma add_self_zmod2 {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] (x : α) :
    x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]
  simpa [add_smul] using h

private lemma neg_eq_self_zmod2 {α : Type*} [AddCommGroup α] [Module (ZMod 2) α] (x : α) :
    -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_zmod2 x)

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Standard inner product `(u, v) · (x, y) = u · x + v · y` on $\mathbb{F}_2^n \times
\mathbb{F}_2^m$. -/
def prodDot {n m : ℕ} (p q : (Fin n → ZMod 2) × (Fin m → ZMod 2)) : ZMod 2 :=
  dotProduct p.1 q.1 + dotProduct p.2 q.2

lemma prodDot_def {n m : ℕ} (p q : (Fin n → ZMod 2) × (Fin m → ZMod 2)) :
    prodDot p q = dotProduct p.1 q.1 + dotProduct p.2 q.2 :=
  rfl

/-- Transpose of a linear endomorphism of $\mathbb{F}_2^n \times \mathbb{F}_2^m$ with respect to
`prodDot`. -/
def prodTranspose {n m : ℕ}
    (L : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) where
  toFun p :=
    (fun i ↦ prodDot p (L (Pi.single i 1, 0)), fun j ↦ prodDot p (L (0, Pi.single j 1)))
  map_add' p₁ p₂ := by
    ext k <;> simp [prodDot_def, add_dotProduct] <;> ring
  map_smul' c p := by
    ext k <;> simp [prodDot_def, smul_dotProduct, mul_add]

@[simp, grind =]
lemma prodTranspose_apply {n m : ℕ}
    (L : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)))
    (p : (Fin n → ZMod 2) × (Fin m → ZMod 2)) :
    prodTranspose L p =
      (fun i ↦ prodDot p (L (Pi.single i 1, 0)), fun j ↦ prodDot p (L (0, Pi.single j 1))) :=
  rfl

lemma prodDot_left_prodTranspose {n m : ℕ}
    (L : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)))
    (p q : (Fin n → ZMod 2) × (Fin m → ZMod 2)) :
    prodDot p (L q) = prodDot (prodTranspose L p) q := by
  have hq : q = (∑ i : Fin n, q.1 i • (Pi.single i (1 : ZMod 2), (0 : Fin m → ZMod 2))) +
      (∑ j : Fin m, q.2 j • ((0 : Fin n → ZMod 2), Pi.single j (1 : ZMod 2))) := by
    refine Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
    · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
      simp [Finset.sum_apply, Pi.single_apply]
    · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
      simp [Finset.sum_apply, Pi.single_apply]
  have hL : L q = (∑ i : Fin n, q.1 i • L (Pi.single i 1, 0)) +
      (∑ j : Fin m, q.2 j • L (0, Pi.single j 1)) := by
    conv_lhs => rw [hq, map_add, map_sum, map_sum]
    simp_rw [map_smul]
  have hp_add : ∀ x y, prodDot p (x + y) = prodDot p x + prodDot p y := fun x y ↦ by
    rw [prodDot_def, prodDot_def, prodDot_def, Prod.fst_add, Prod.snd_add, dotProduct_add,
      dotProduct_add]
    ring
  have hp_smul : ∀ c x, prodDot p (c • x) = c * prodDot p x := fun c x ↦ by
    simp only [prodDot_def, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring
  have hp_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin n → ZMod 2) × (Fin m → ZMod 2)),
      prodDot p (∑ k ∈ s, f k) = ∑ k ∈ s, prodDot p (f k) := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [prodDot_def]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hp_add, ih]
  have hs1 := hp_sum Finset.univ (fun i : Fin n ↦ q.1 i • L (Pi.single i 1, 0))
  have hs2 := hp_sum Finset.univ (fun j : Fin m ↦ q.2 j • L (0, Pi.single j 1))
  rw [hL, hp_add, hs1, hs2]
  simp_rw [hp_smul]
  rw [prodDot_def]
  change (∑ i, q.1 i * prodDot p (L (Pi.single i 1, 0))) +
      (∑ j, q.2 j * prodDot p (L (0, Pi.single j 1))) =
    (fun i ↦ prodDot p (L (Pi.single i 1, 0))) ⬝ᵥ q.1 +
      (fun j ↦ prodDot p (L (0, Pi.single j 1))) ⬝ᵥ q.2
  simp only [dotProduct, mul_comm]

@[simp]
lemma prodTranspose_id {n m : ℕ} :
    prodTranspose (LinearMap.id : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2] _) =
      LinearMap.id := by
  refine LinearMap.ext fun p ↦ Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · simp [prodDot_def]
  · simp [prodDot_def]

lemma prodTranspose_comp {n m : ℕ}
    (L₁ L₂ : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    prodTranspose (L₁.comp L₂) = (prodTranspose L₂).comp (prodTranspose L₁) := by
  refine LinearMap.ext fun p ↦ Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · have h := prodDot_left_prodTranspose (L₁.comp L₂) p (Pi.single k 1, 0)
    have h2 : prodDot p (L₁ (L₂ (Pi.single k 1, 0))) =
        prodDot (prodTranspose L₂ (prodTranspose L₁ p)) (Pi.single k 1, 0) := by
      rw [prodDot_left_prodTranspose L₁, prodDot_left_prodTranspose L₂]
    have h3 := h.symm.trans h2
    simpa [prodDot_def] using h3
  · have h := prodDot_left_prodTranspose (L₁.comp L₂) p (0, Pi.single k 1)
    have h2 : prodDot p (L₁ (L₂ (0, Pi.single k 1))) =
        prodDot (prodTranspose L₂ (prodTranspose L₁ p)) (0, Pi.single k 1) := by
      rw [prodDot_left_prodTranspose L₁, prodDot_left_prodTranspose L₂]
    have h3 := h.symm.trans h2
    simpa [prodDot_def] using h3

/-- Transpose linear equivalence induced by a linear automorphism of
$\mathbb{F}_2^n \times \mathbb{F}_2^m$. -/
def prodTransposeEquiv {n m : ℕ}
    (L : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)) where
  toLinearMap := prodTranspose L.toLinearMap
  invFun := prodTranspose L.symm.toLinearMap
  left_inv p := by
    change ((prodTranspose L.symm.toLinearMap).comp (prodTranspose L.toLinearMap)) p = p
    rw [← prodTranspose_comp, LinearEquiv.comp_symm, prodTranspose_id, LinearMap.id_apply]
  right_inv p := by
    change ((prodTranspose L.toLinearMap).comp (prodTranspose L.symm.toLinearMap)) p = p
    rw [← prodTranspose_comp, LinearEquiv.symm_comp, prodTranspose_id, LinearMap.id_apply]

@[simp, grind =]
lemma prodTransposeEquiv_apply {n m : ℕ}
    (L : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)))
    (p : (Fin n → ZMod 2) × (Fin m → ZMod 2)) :
    prodTransposeEquiv L p = prodTranspose L.toLinearMap p :=
  rfl

@[simp]
lemma prodTransposeEquiv_refl {n m : ℕ} :
    prodTransposeEquiv
        (LinearEquiv.refl (ZMod 2) ((Fin n → ZMod 2) × (Fin m → ZMod 2))) =
      LinearEquiv.refl (ZMod 2) _ := by
  refine LinearEquiv.ext fun p ↦ ?_
  rw [prodTransposeEquiv_apply, LinearEquiv.refl_toLinearMap, prodTranspose_id,
    LinearMap.id_apply, LinearEquiv.refl_apply]

lemma prodDot_left_prodTransposeEquiv {n m : ℕ}
    (L : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2)))
    (p q : (Fin n → ZMod 2) × (Fin m → ZMod 2)) :
    prodDot p (L q) = prodDot (prodTransposeEquiv L p) q :=
  prodDot_left_prodTranspose L.toLinearMap p q

end ZMod2Helpers

section AffineMapsAndMatrices

/-- Matrix representation (in standard bases) of the linear part of an affine equivalence on
`Fin m → ZMod 2`. -/
noncomputable def affineLinearMat {m : ℕ}
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2)) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  LinearMap.toMatrix' (A.linear : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))

/-- Definitional formula for `Papers.arxiv_2103_00078.affineLinearMat`. -/
lemma affineLinearMat_def {m : ℕ}
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2)) :
    affineLinearMat A =
      LinearMap.toMatrix' (A.linear : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) :=
  rfl

@[simp, grind =]
lemma affineLinearMat_mulVec {m : ℕ}
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2)) (y : Fin m → ZMod 2) :
    (affineLinearMat A).mulVec y = A.linear y := by
  rw [affineLinearMat_def]
  exact LinearMap.toMatrix'_mulVec _ y

/-- Decomposes an affine equivalence `A` on `Fin m → ZMod 2` into its linear matrix plus
translation `A 0`. -/
lemma affineEquiv_apply_eq_mulVec {m : ℕ}
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2)) (y : Fin m → ZMod 2) :
    A y = (affineLinearMat A).mulVec y + A 0 := by
  rw [affineLinearMat_mulVec]
  exact AffineEquiv.apply_eq_linear_add A y

@[simp]
lemma affineLinearMat_one {m : ℕ} :
    affineLinearMat (1 : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2)) = 1 := by
  ext i j
  rw [affineLinearMat_def, LinearMap.toMatrix'_apply]
  change ((Pi.single j (1 : ZMod 2) : Fin m → ZMod 2) i) =
    (1 : Matrix (Fin m) (Fin m) (ZMod 2)) i j
  rw [Pi.single_apply, Matrix.one_apply]

@[simp]
lemma affineLinearMat_trans {m : ℕ}
    (A B : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2)) :
    affineLinearMat (A.trans B) = affineLinearMat B * affineLinearMat A := by
  ext i j
  rw [affineLinearMat_def, affineLinearMat_def, affineLinearMat_def]
  have hcomp : ((A.trans B).linear : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) =
      (B.linear : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)).comp
        (A.linear : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) := rfl
  rw [hcomp, LinearMap.toMatrix'_comp]

@[simp]
lemma affineLinearMat_mul_symm {m : ℕ}
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2)) :
    affineLinearMat A * affineLinearMat A.symm = 1 := by
  rw [← affineLinearMat_trans, AffineEquiv.symm_trans_self]
  change affineLinearMat 1 = 1
  exact affineLinearMat_one

@[simp]
lemma affineLinearMat_symm_mul {m : ℕ}
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2)) :
    affineLinearMat A.symm * affineLinearMat A = 1 := by
  rw [← affineLinearMat_trans, AffineEquiv.self_trans_symm]
  change affineLinearMat 1 = 1
  exact affineLinearMat_one

/-- The linear matrix of an affine equivalence on `Fin m → ZMod 2` is invertible. -/
lemma isUnit_det_affineLinearMat {m : ℕ}
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2)) : IsUnit (affineLinearMat A).det := by
  have h := congrArg Matrix.det (affineLinearMat_mul_symm A)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

lemma affineLinearMat_symm_eq_inv {m : ℕ}
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2)) :
    affineLinearMat A.symm = (affineLinearMat A)⁻¹ :=
  (Matrix.inv_eq_right_inv (affineLinearMat_mul_symm A)).symm

/-- Matrix representation (in standard bases) of the linear part of an affine map
`(Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2)`. -/
noncomputable def affineMapLinearMat {n m : ℕ}
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2)) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  LinearMap.toMatrix' C.linear

lemma affineMapLinearMat_def {n m : ℕ}
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2)) :
    affineMapLinearMat C = LinearMap.toMatrix' C.linear :=
  rfl

@[simp, grind =]
lemma affineMapLinearMat_mulVec {n m : ℕ}
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2)) (x : Fin n → ZMod 2) :
    (affineMapLinearMat C).mulVec x = C.linear x := by
  rw [affineMapLinearMat_def]
  exact LinearMap.toMatrix'_mulVec _ x

/-- Decomposes an affine map `C` into its linear matrix plus translation `C 0`. -/
lemma affineMap_apply_eq_mulVec {n m : ℕ}
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2)) (x : Fin n → ZMod 2) :
    C x = (affineMapLinearMat C).mulVec x + C 0 := by
  rw [affineMapLinearMat_mulVec]
  exact congrFun C.decomp x

/-- Construct an affine equivalence from an invertible linear matrix and translation vector. -/
noncomputable def affineEquivOfMatrix {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (ZMod 2)) (hM : IsUnit M.det) (a : Fin m → ZMod 2) :
    (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2) :=
  let L : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    { toFun := M.mulVec
      map_add' := fun x y ↦ M.mulVec_add x y
      map_smul' := fun c x ↦ M.mulVec_smul c x
      invFun := M⁻¹.mulVec
      left_inv := fun x ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec] }
  L.toAffineEquiv.trans (AffineEquiv.constVAdd (ZMod 2) (Fin m → ZMod 2) a)

@[simp, grind =]
lemma affineEquivOfMatrix_apply {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (ZMod 2)) (hM : IsUnit M.det) (a x : Fin m → ZMod 2) :
    affineEquivOfMatrix M hM a x = M.mulVec x + a := by
  change a +ᵥ M.mulVec x = M.mulVec x + a
  rw [vadd_eq_add, add_comm]

@[simp, grind =]
lemma affineLinearMat_affineEquivOfMatrix {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (ZMod 2)) (hM : IsUnit M.det) (a : Fin m → ZMod 2) :
    affineLinearMat (affineEquivOfMatrix M hM a) = M := by
  ext i j
  rw [affineLinearMat_def, LinearMap.toMatrix'_apply]
  change (M.mulVec (Pi.single j 1)) i = M i j
  simp [Matrix.mulVec_single]

/-- Construct an affine map `(Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2)` from a matrix and
translation vector. -/
def affineMapOfMatrix {n m : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (c : Fin m → ZMod 2) :
    (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2) where
  toFun x := M.mulVec x + c
  linear := M.mulVecLin
  map_vadd' x v := by
    change M.mulVec (v + x) + c = M.mulVec v + (M.mulVec x + c)
    rw [M.mulVec_add, add_assoc]

@[simp, grind =]
lemma affineMapOfMatrix_apply {n m : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (c : Fin m → ZMod 2) (x : Fin n → ZMod 2) :
    affineMapOfMatrix M c x = M.mulVec x + c :=
  rfl

@[simp, grind =]
lemma affineMapLinearMat_affineMapOfMatrix {n m : ℕ}
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) (c : Fin m → ZMod 2) :
    affineMapLinearMat (affineMapOfMatrix M c) = M := by
  ext i j
  rw [affineMapLinearMat_def]
  change (M.mulVec (Pi.single j 1)) i = M i j
  simp [Matrix.mulVec_single]

end AffineMapsAndMatrices

section EquivalenceDefs

/-- Two vectorial Boolean functions $F, G : \mathbb{F}_2^n \to \mathbb{F}_2^m$ are *affine
equivalent* if $G = A \circ F \circ B$ for affine permutations $A$ of $\mathbb{F}_2^m$ and $B$ of
$\mathbb{F}_2^n$ (the source prose briefly swaps $n$ and $m$ on $A, B$, whereas $A \circ F \circ B$
acts with $A$ on $\mathbb{F}_2^m$ and $B$ on $\mathbb{F}_2^n$). -/
def IsAffineEquiv {n m : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  ∃ (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
    (B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2)),
    G = fun x ↦ A (F (B x))

lemma isAffineEquiv_def {n m : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsAffineEquiv F G ↔
      ∃ (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
        (B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2)),
        G = fun x ↦ A (F (B x)) :=
  Iff.rfl

/-- Two vectorial Boolean functions $F, G : \mathbb{F}_2^n \to \mathbb{F}_2^m$ are *extended-affine
equivalent* (EA-equivalent) if $G = A \circ F \circ B + C$ for affine permutations $A$ of
$\mathbb{F}_2^m$ and $B$ of $\mathbb{F}_2^n$, and an affine map $C : \mathbb{F}_2^n \to
\mathbb{F}_2^m$. -/
def IsExtendedAffineEquiv {n m : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  Function.IsEAEquiv F G

private def negLinearCompAffine {n m : ℕ}
    (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
    (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2)) :
    (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2) where
  toFun x := -A.symm.linear (C x)
  linear := -(A.symm.linear.toLinearMap.comp C.linear)
  map_vadd' x v := by
    change -A.symm.linear (C (v +ᵥ x)) =
      (-(A.symm.linear.toLinearMap.comp C.linear)) v +ᵥ (-A.symm.linear (C x))
    rw [C.map_vadd, vadd_eq_add, map_add, neg_add]
    simp only [vadd_eq_add, LinearMap.neg_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply]

lemma isExtendedAffineEquiv_def {n m : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsExtendedAffineEquiv F G ↔
      ∃ (A : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
        (B : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
        (C : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2)),
        G = fun x ↦ A (F (B x)) + C x := by
  have hdef : IsExtendedAffineEquiv F G ↔
      ∃ (L₁ : (Fin n → ZMod 2) ≃ᵃ[ZMod 2] (Fin n → ZMod 2))
        (L₂ : (Fin m → ZMod 2) ≃ᵃ[ZMod 2] (Fin m → ZMod 2))
        (A : (Fin n → ZMod 2) →ᵃ[ZMod 2] (Fin m → ZMod 2)),
        ∀ x, F x = L₂ (G (L₁ x)) + A (L₁ x) :=
    Function.isEAEquivOver_iff (ZMod 2)
  rw [hdef]
  constructor
  · rintro ⟨B, A, C, hF⟩
    refine ⟨A.symm, B.symm, negLinearCompAffine A C, ?_⟩
    ext x i
    have hdecomp := AffineEquiv.apply_eq_linear_add A.symm (A (G x) + C x)
    have hdecomp2 := AffineEquiv.apply_eq_linear_add A.symm (A (G x))
    have hFx : F (B.symm x) = A (G x) + C x := by simpa using hF (B.symm x)
    have hstep : G x = A.symm (F (B.symm x)) + negLinearCompAffine A C x := by
      calc
        G x = A.symm (A (G x)) := (A.symm_apply_apply (G x)).symm
        _ = A.symm.linear (A (G x)) + A.symm 0 := hdecomp2
        _ = (A.symm.linear (A (G x) + C x) + A.symm 0) + (-A.symm.linear (C x)) := by
              rw [map_add]; abel
        _ = A.symm (F (B.symm x)) + negLinearCompAffine A C x := by
              rw [← hdecomp, hFx]; rfl
    exact congrFun hstep i
  · rintro ⟨A, B, C, rfl⟩
    refine ⟨B.symm, A.symm, negLinearCompAffine A C, fun x ↦ ?_⟩
    have hdecomp := AffineEquiv.apply_eq_linear_add A.symm (A (F x) + C (B.symm x))
    have hdecomp2 := AffineEquiv.apply_eq_linear_add A.symm (A (F x))
    calc
      F x = A.symm (A (F x)) := (A.symm_apply_apply (F x)).symm
      _ = A.symm.linear (A (F x)) + A.symm 0 := hdecomp2
      _ = (A.symm.linear (A (F x) + C (B.symm x)) + A.symm 0) +
            (-A.symm.linear (C (B.symm x))) := by
          rw [map_add]; abel
      _ = A.symm (A (F (B (B.symm x))) + C (B.symm x)) +
            negLinearCompAffine A C (B.symm x) := by
          rw [← hdecomp, B.apply_symm_apply]; rfl

/-- Affine equivalence implies extended-affine equivalence. -/
theorem IsAffineEquiv.isExtendedAffineEquiv {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsAffineEquiv F G) :
    IsExtendedAffineEquiv F G := by
  rcases h with ⟨A, B, rfl⟩
  refine (isExtendedAffineEquiv_def _ _).mpr
    ⟨A, B, AffineMap.const (ZMod 2) (Fin n → ZMod 2) 0, ?_⟩
  ext x i
  simp

/-- Affine equivalence is reflexive. -/
@[refl]
theorem isAffineEquiv_refl {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsAffineEquiv F F :=
  ⟨AffineEquiv.refl _ _, AffineEquiv.refl _ _, rfl⟩

/-- Affine equivalence is symmetric. -/
@[symm]
theorem IsAffineEquiv.symm {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (h : IsAffineEquiv F G) : IsAffineEquiv G F := by
  rcases h with ⟨A, B, rfl⟩
  refine ⟨A.symm, B.symm, ?_⟩
  ext x i
  simp

/-- Affine equivalence is transitive. -/
@[trans]
theorem IsAffineEquiv.trans {n m : ℕ} {F G H : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hFG : IsAffineEquiv F G) (hGH : IsAffineEquiv G H) : IsAffineEquiv F H := by
  rcases hFG with ⟨A₁, B₁, rfl⟩
  rcases hGH with ⟨A₂, B₂, rfl⟩
  exact ⟨A₁.trans A₂, B₂.trans B₁, rfl⟩

/-- Extended-affine equivalence is reflexive. -/
@[refl]
theorem isExtendedAffineEquiv_refl {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsExtendedAffineEquiv F F :=
  (isAffineEquiv_refl F).isExtendedAffineEquiv

/-- Extended-affine equivalence is symmetric. -/
@[symm]
theorem IsExtendedAffineEquiv.symm {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (h : IsExtendedAffineEquiv F G) : IsExtendedAffineEquiv G F := by
  rcases (isExtendedAffineEquiv_def F G).mp h with ⟨A, B, C, rfl⟩
  refine (isExtendedAffineEquiv_def _ _).mpr ⟨A.symm, B.symm, ?_, ?_⟩
  · refine ⟨fun x ↦ -A.symm.linear (C (B.symm x)),
      -(A.symm.linear.toLinearMap.comp C.linear) ∘ₗ B.symm.linear.toLinearMap, ?_⟩
    intro x v
    change -A.symm.linear (C (B.symm (v +ᵥ x))) =
      (-(A.symm.linear.toLinearMap.comp C.linear) ∘ₗ B.symm.linear.toLinearMap) v +ᵥ
        (-A.symm.linear (C (B.symm x)))
    rw [B.symm.map_vadd, C.map_vadd, vadd_eq_add, map_add, neg_add]
    simp only [vadd_eq_add, LinearMap.coe_comp, LinearMap.neg_apply, LinearEquiv.coe_coe,
      Function.comp_apply]
  · ext x i
    have hdecomp : A.symm (A (F x) + C (B.symm x)) =
        A.symm.linear (A (F x) + C (B.symm x)) + A.symm 0 :=
      AffineEquiv.apply_eq_linear_add A.symm _
    have hdecomp2 : A.symm (A (F x)) = A.symm.linear (A (F x)) + A.symm 0 :=
      AffineEquiv.apply_eq_linear_add A.symm _
    have hc : F x = A.symm (A (F x)) := by simp
    have hx : A (F (B (B.symm x))) = A (F x) := by simp
    have hstep : F x =
        A.symm (A (F (B (B.symm x))) + C (B.symm x)) + (-A.symm.linear (C (B.symm x))) := by
      calc
        F x = A.symm (A (F x)) := hc
        _ = A.symm.linear (A (F x)) + A.symm 0 := hdecomp2
        _ = (A.symm.linear (A (F x) + C (B.symm x)) + A.symm 0) +
              (-A.symm.linear (C (B.symm x))) := by
            rw [map_add]; abel
        _ = A.symm (A (F (B (B.symm x))) + C (B.symm x)) +
              (-A.symm.linear (C (B.symm x))) := by
            rw [← hdecomp, hx]
    exact congrFun hstep i

/-- Extended-affine equivalence is transitive. -/
@[trans]
theorem IsExtendedAffineEquiv.trans {n m : ℕ} {F G H : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hFG : IsExtendedAffineEquiv F G) (hGH : IsExtendedAffineEquiv G H) :
    IsExtendedAffineEquiv F H := by
  rcases (isExtendedAffineEquiv_def F G).mp hFG with ⟨A₁, B₁, C₁, rfl⟩
  rcases (isExtendedAffineEquiv_def _ H).mp hGH with ⟨A₂, B₂, C₂, rfl⟩
  refine (isExtendedAffineEquiv_def _ _).mpr ⟨A₁.trans A₂, B₂.trans B₁, ?_, ?_⟩
  · refine ⟨fun x ↦ A₂.linear (C₁ (B₂ x)) + C₂ x,
      A₂.linear.toLinearMap ∘ₗ C₁.linear ∘ₗ B₂.linear.toLinearMap + C₂.linear, ?_⟩
    intro x v
    change A₂.linear (C₁ (B₂ (v +ᵥ x))) + C₂ (v +ᵥ x) =
      (A₂.linear.toLinearMap ∘ₗ C₁.linear ∘ₗ B₂.linear.toLinearMap + C₂.linear) v +ᵥ
        (A₂.linear (C₁ (B₂ x)) + C₂ x)
    rw [B₂.map_vadd, C₁.map_vadd, vadd_eq_add, map_add, C₂.map_vadd, vadd_eq_add]
    simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
    abel
  · ext x i
    have h1 := AffineEquiv.apply_eq_linear_add A₂ (A₁ (F (B₁ (B₂ x))) + C₁ (B₂ x))
    have h2 := AffineEquiv.apply_eq_linear_add A₂ (A₁ (F (B₁ (B₂ x))))
    have hstep : A₂ (A₁ (F (B₁ (B₂ x))) + C₁ (B₂ x)) + C₂ x =
        A₂ (A₁ (F (B₁ (B₂ x)))) + (A₂.linear (C₁ (B₂ x)) + C₂ x) := by
      rw [h1, h2, map_add]
      abel
    exact congrFun hstep i

/-- Explicit matrix characterization of extended-affine equivalence:
$G(x) = A_0 F(B_0 x + b) + a + C_0 x + c$ with invertible matrices $A_0, B_0$. -/
theorem isExtendedAffineEquiv_iff_matrices {n m : ℕ}
    (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsExtendedAffineEquiv F G ↔
      ∃ (A₀ : Matrix (Fin m) (Fin m) (ZMod 2)) (B₀ : Matrix (Fin n) (Fin n) (ZMod 2))
        (C₀ : Matrix (Fin m) (Fin n) (ZMod 2)) (a c : Fin m → ZMod 2) (b : Fin n → ZMod 2),
        IsUnit A₀.det ∧ IsUnit B₀.det ∧
          ∀ x, G x = A₀.mulVec (F (B₀.mulVec x + b)) + a + C₀.mulVec x + c := by
  rw [isExtendedAffineEquiv_def]
  constructor
  · rintro ⟨A, B, C, rfl⟩
    refine ⟨affineLinearMat A, affineLinearMat B, affineMapLinearMat C, A 0, C 0, B 0,
      isUnit_det_affineLinearMat A, isUnit_det_affineLinearMat B, fun x ↦ ?_⟩
    dsimp only
    rw [affineEquiv_apply_eq_mulVec A, affineEquiv_apply_eq_mulVec B, affineMap_apply_eq_mulVec C]
    abel
  · rintro ⟨A₀, B₀, C₀, a, c, b, hA, hB, hG⟩
    refine ⟨affineEquivOfMatrix A₀ hA a, affineEquivOfMatrix B₀ hB b, affineMapOfMatrix C₀ c, ?_⟩
    ext x i
    rw [hG x, affineEquivOfMatrix_apply, affineEquivOfMatrix_apply, affineMapOfMatrix_apply]
    simp [add_assoc]

end EquivalenceDefs

section CCZAndCodeEquivalence

/-- The graph $\{(x, F(x)) \mid x \in \mathbb{F}_2^n\} \subseteq \mathbb{F}_2^n \times
\mathbb{F}_2^m$ of a vectorial Boolean function $F$. -/
def graphSet {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    Set ((Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
  Set.range fun x ↦ (x, F x)

@[simp, grind =]
lemma mem_graphSet_iff {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (p : (Fin n → ZMod 2) × (Fin m → ZMod 2)) :
    p ∈ graphSet F ↔ F p.1 = p.2 :=
  ⟨fun ⟨x, hx⟩ ↦ by cases hx; rfl, fun h ↦ ⟨p.1, Prod.ext rfl h⟩⟩

/-- Two functions $F, G : \mathbb{F}_2^n \to \mathbb{F}_2^m$ are *CCZ-equivalent* if there is an
affine permutation $\mathcal{A}$ of $\mathbb{F}_2^n \times \mathbb{F}_2^m$ mapping the graph of
$F$ onto the graph of $G$. -/
def IsCCZEquiv {n m : ℕ} (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  Function.IsCCZEquiv F G

lemma isCCZEquiv_def {n m : ℕ} (F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsCCZEquiv F G ↔
      ∃ 𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin m → ZMod 2)), 𝒜 '' graphSet F = graphSet G := by
  have hdef : IsCCZEquiv F G ↔
      ∃ L : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
        ((Fin n → ZMod 2) × (Fin m → ZMod 2)),
        L '' {(x, F x) | x : Fin n → ZMod 2} = {(u, G u) | u : Fin n → ZMod 2} :=
    Function.isCCZEquivOver_iff (ZMod 2)
  rw [hdef]
  have hgraph : ∀ H : (Fin n → ZMod 2) → (Fin m → ZMod 2),
      {(x, H x) | x : Fin n → ZMod 2} = graphSet H := fun H ↦ by
    ext p
    simp [graphSet]
  simp_rw [hgraph]

/-- An affine permutation $\mathcal{A}$ of $\mathbb{F}_2^n \times \mathbb{F}_2^m$ is *admissible
for $F$* if $\mathcal{A}(\mathrm{graph}(F))$ is the graph of some function $G$. -/
def IsAdmissibleAffine {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))) : Prop :=
  ∃ G : (Fin n → ZMod 2) → (Fin m → ZMod 2), 𝒜 '' graphSet F = graphSet G

lemma isAdmissibleAffine_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))) :
    IsAdmissibleAffine F 𝒜 ↔
      ∃ G : (Fin n → ZMod 2) → (Fin m → ZMod 2), 𝒜 '' graphSet F = graphSet G :=
  Iff.rfl

/-- CCZ-equivalence is reflexive. -/
@[refl]
theorem isCCZEquiv_refl {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsCCZEquiv F F :=
  Function.IsCCZEquivOver.refl F

/-- CCZ-equivalence is symmetric. -/
@[symm]
theorem IsCCZEquiv.symm {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (h : IsCCZEquiv F G) : IsCCZEquiv G F :=
  Function.IsCCZEquivOver.symm h

/-- CCZ-equivalence is transitive. -/
@[trans]
theorem IsCCZEquiv.trans {n m : ℕ} {F G H : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (hFG : IsCCZEquiv F G) (hGH : IsCCZEquiv G H) : IsCCZEquiv F H :=
  Function.IsCCZEquivOver.trans hFG hGH

/-- Every pair of EA-equivalent functions is CCZ-equivalent. -/
theorem IsExtendedAffineEquiv.isCCZEquiv {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) :
    IsCCZEquiv F G :=
  Function.IsEAEquivOver.isCCZEquivOver h

lemma graphSet_equiv_of_image_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (h𝒜 : 𝒜 '' graphSet F = graphSet G) :
    ∃ e : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2),
      ∀ x, 𝒜 (x, F x) = (e x, G (e x)) := by
  have hfwd : ∀ x, G (𝒜 (x, F x)).1 = (𝒜 (x, F x)).2 := fun x ↦ by
    have hx : 𝒜 (x, F x) ∈ graphSet G := h𝒜 ▸ ⟨(x, F x), mem_graphSet_iff F _ |>.mpr rfl, rfl⟩
    exact (mem_graphSet_iff G _).mp hx
  have hbwd : ∀ y, F (𝒜.symm (y, G y)).1 = (𝒜.symm (y, G y)).2 := fun y ↦ by
    have hy : (y, G y) ∈ 𝒜 '' graphSet F := h𝒜.symm ▸ (mem_graphSet_iff G _).mpr rfl
    rcases hy with ⟨p, hp, hpq⟩
    have hp' : 𝒜.symm (y, G y) = p := 𝒜.symm_apply_eq.mpr hpq.symm
    rw [hp']
    exact (mem_graphSet_iff F _).mp hp
  refine ⟨⟨fun x ↦ (𝒜 (x, F x)).1, fun y ↦ (𝒜.symm (y, G y)).1, fun x ↦ ?_, fun y ↦ ?_⟩, ?_⟩
  · have hp : ((𝒜 (x, F x)).1, G (𝒜 (x, F x)).1) = 𝒜 (x, F x) := Prod.ext rfl (hfwd x)
    dsimp only
    rw [hp, 𝒜.symm_apply_apply]
  · have hp : ((𝒜.symm (y, G y)).1, F (𝒜.symm (y, G y)).1) = 𝒜.symm (y, G y) :=
      Prod.ext rfl (hbwd y)
    dsimp only
    rw [hp, 𝒜.apply_symm_apply]
  · intro x
    exact Prod.ext rfl (hfwd x).symm

/-- Binary linear code $\mathcal{C}_F$ associated to $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$,
generated by the all-ones vector, the coordinate functionals $x_i$, and the output coordinates
$F_j(x)$. -/
def assocCode {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    TauCeti.LinearCode (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2)
    (({fun _ ↦ (1 : ZMod 2)} ∪ Set.range fun i : Fin n ↦ fun x : Fin n → ZMod 2 ↦ x i) ∪
      Set.range fun j : Fin m ↦ fun x : Fin n → ZMod 2 ↦ F x j)

lemma mem_assocCode_iff {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (w : (Fin n → ZMod 2) → ZMod 2) :
    w ∈ assocCode F ↔
      ∃ (c : ZMod 2) (u : Fin n → ZMod 2) (v : Fin m → ZMod 2),
        w = fun x ↦ c + dotProduct u x + dotProduct v (F x) := by
  constructor
  · intro hw
    rw [assocCode] at hw
    refine Submodule.span_induction (p := fun w _ ↦
        ∃ (c : ZMod 2) (u : Fin n → ZMod 2) (v : Fin m → ZMod 2),
          w = fun x ↦ c + dotProduct u x + dotProduct v (F x)) ?_ ?_ ?_ ?_ hw
    · rintro g ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩)
      · rw [Set.mem_singleton_iff] at hg; subst hg; exact ⟨1, 0, 0, by ext x; simp⟩
      · exact ⟨0, Pi.single i 1, 0, by ext x; simp⟩
      · exact ⟨0, 0, Pi.single j 1, by ext x; simp⟩
    · exact ⟨0, 0, 0, by ext x; simp⟩
    · rintro _ _ _ _ ⟨c₁, u₁, v₁, rfl⟩ ⟨c₂, u₂, v₂, rfl⟩
      exact ⟨c₁ + c₂, u₁ + u₂, v₁ + v₂, by ext x; simp only [Pi.add_apply, add_dotProduct]; ring⟩
    · rintro k _ _ ⟨c, u, v, rfl⟩
      exact ⟨k * c, k • u, k • v,
        by ext x; simp only [Pi.smul_apply, smul_eq_mul, smul_dotProduct]; ring⟩
  · rintro ⟨c, u, v, rfl⟩
    have hc : (fun _ : Fin n → ZMod 2 ↦ c) ∈ assocCode F := by
      have h1 : (fun _ : Fin n → ZMod 2 ↦ (1 : ZMod 2)) ∈ assocCode F :=
        Submodule.subset_span (Or.inl (Or.inl rfl))
      simpa [Pi.smul_def, smul_eq_mul] using Submodule.smul_mem (assocCode F) c h1
    have hu : (fun x : Fin n → ZMod 2 ↦ dotProduct u x) ∈ assocCode F := by
      have hsum : (fun x : Fin n → ZMod 2 ↦ dotProduct u x) =
          ∑ i : Fin n, u i • (fun x : Fin n → ZMod 2 ↦ x i) := by
        ext x; simp [dotProduct, Finset.sum_apply, smul_eq_mul]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
    have hv : (fun x : Fin n → ZMod 2 ↦ dotProduct v (F x)) ∈ assocCode F := by
      have hsum : (fun x : Fin n → ZMod 2 ↦ dotProduct v (F x)) =
          ∑ j : Fin m, v j • (fun x : Fin n → ZMod 2 ↦ F x j) := by
        ext x; simp [dotProduct, Finset.sum_apply, smul_eq_mul]
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
    exact Submodule.add_mem _ (Submodule.add_mem _ hc hu) hv

/-- CCZ-equivalent vectorial Boolean functions yield permutation-equivalent associated linear
codes $\mathcal{C}_F$ and $\mathcal{C}_G$. -/
theorem isCCZEquiv_imp_codePermutationEquivalent {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsCCZEquiv F G) :
    TauCeti.IsPermutationEquivalent (assocCode F) (assocCode G) := by
  rcases (isCCZEquiv_def F G).mp h with ⟨𝒜, h𝒜⟩
  obtain ⟨e, he⟩ := graphSet_equiv_of_image_eq h𝒜
  rw [TauCeti.isPermutationEquivalent_iff]
  refine ⟨e, ?_⟩
  ext w; rw [Submodule.mem_map]; constructor
  · rintro ⟨w', hw', rfl⟩
    rw [mem_assocCode_iff] at hw' ⊢
    rcases hw' with ⟨c, u, v, rfl⟩
    let p := prodTransposeEquiv 𝒜.symm.linear (u, v)
    let c' : ZMod 2 := c + prodDot (u, v) (𝒜.symm 0)
    refine ⟨c', p.1, p.2, ?_⟩
    ext y; rw [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    have hpair : (e.symm y, F (e.symm y)) = 𝒜.symm (y, G y) := by
      have hy : 𝒜 (e.symm y, F (e.symm y)) = (y, G y) := by rw [he (e.symm y), e.apply_symm_apply]
      exact (𝒜.symm_apply_eq.mpr hy.symm).symm
    have hdec := AffineEquiv.apply_eq_linear_add 𝒜.symm (y, G y)
    have h1 : e.symm y = (𝒜.symm.linear (y, G y)).1 + (𝒜.symm 0).1 :=
      congrArg Prod.fst (hpair.trans hdec)
    have h2 : F (e.symm y) = (𝒜.symm.linear (y, G y)).2 + (𝒜.symm 0).2 :=
      congrArg Prod.snd (hpair.trans hdec)
    have hdot := prodDot_left_prodTransposeEquiv 𝒜.symm.linear (u, v) (y, G y)
    dsimp only [c', p]
    rw [h2, h1, dotProduct_add, dotProduct_add]
    simp only [prodDot_def] at hdot ⊢
    calc c + (u ⬝ᵥ (𝒜.symm.linear (y, G y)).1 + u ⬝ᵥ (𝒜.symm 0).1) +
          (v ⬝ᵥ (𝒜.symm.linear (y, G y)).2 + v ⬝ᵥ (𝒜.symm 0).2)
        = c + (u ⬝ᵥ (𝒜.symm 0).1 + v ⬝ᵥ (𝒜.symm 0).2) +
            (u ⬝ᵥ (𝒜.symm.linear (y, G y)).1 + v ⬝ᵥ (𝒜.symm.linear (y, G y)).2) := by ring
      _ = _ := by rw [hdot]; ring
  · intro hw
    rw [mem_assocCode_iff] at hw
    rcases hw with ⟨c, u, v, rfl⟩
    let p := prodTransposeEquiv 𝒜.linear (u, v)
    let c' : ZMod 2 := c + prodDot (u, v) (𝒜 0)
    refine ⟨fun x ↦ c' + prodDot p (x, F x),
      (mem_assocCode_iff F _).mpr ⟨c', p.1, p.2, by ext x; simp [prodDot_def, add_assoc]⟩, ?_⟩
    ext y; rw [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    have hpair : (y, G y) = 𝒜 (e.symm y, F (e.symm y)) := by
      rw [he (e.symm y), e.apply_symm_apply]
    have hdec := AffineEquiv.apply_eq_linear_add 𝒜 (e.symm y, F (e.symm y))
    have h1 : y = (𝒜.linear (e.symm y, F (e.symm y))).1 + (𝒜 0).1 :=
      congrArg Prod.fst (hpair.trans hdec)
    have h2 : G y = (𝒜.linear (e.symm y, F (e.symm y))).2 + (𝒜 0).2 :=
      congrArg Prod.snd (hpair.trans hdec)
    have hdot := prodDot_left_prodTransposeEquiv 𝒜.linear (u, v) (e.symm y, F (e.symm y))
    have hu := congrArg (u ⬝ᵥ ·) h1
    have hv := congrArg (v ⬝ᵥ ·) h2
    rw [hu, hv, dotProduct_add, dotProduct_add, ← hdot]
    dsimp only [c']; simp only [prodDot_def]; ring

end CCZAndCodeEquivalence

section DifferentialProperties

/-- The discrete derivative $\Delta_a F(x) = F(x + a) + F(x)$ of $F : \mathbb{F}_2^n \to
\mathbb{F}_2^m$ in direction $a \in \mathbb{F}_2^n$. -/
abbrev derivVec {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (a x : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  BooleanFunction.firstDeriv a F x

lemma derivVec_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    derivVec F = fun a x ↦ F (x + a) + F x :=
  rfl

lemma derivVec_apply {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (a x : Fin n → ZMod 2) :
    derivVec F a x = F (x + a) + F x :=
  rfl

lemma derivVec_zero {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (x : Fin n → ZMod 2) :
    derivVec F 0 x = 0 := by
  rw [derivVec_apply, add_zero, add_self_zmod2]

/-- Entry $\delta_F(a, b) = \#\{x \in \mathbb{F}_2^n \mid F(x + a) + F(x) = b\}$ of the difference
distribution table (DDT) of $F$. -/
abbrev ddtEntry {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (a : Fin n → ZMod 2) (b : Fin m → ZMod 2) : ℕ :=
  BooleanFunction.differentialCount F a b

lemma ddtEntry_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (a : Fin n → ZMod 2) (b : Fin m → ZMod 2) :
    ddtEntry F a b = #{x : Fin n → ZMod 2 | derivVec F a x = b} :=
  rfl

lemma ddtEntry_zero_zero {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    ddtEntry F 0 0 = 2 ^ n := by
  rw [ddtEntry_def]
  have huniv : (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ derivVec F 0 x = 0) = Finset.univ := by
    ext x
    simp [derivVec_apply, add_self_zmod2]
  rw [huniv, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma ddtEntry_zero_of_ne {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    {b : Fin m → ZMod 2} (hb : b ≠ 0) :
    ddtEntry F 0 b = 0 := by
  rw [ddtEntry_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  rw [derivVec_zero]
  exact hb.symm

lemma sum_ddtEntry_over_target {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (a : Fin n → ZMod 2) :
    ∑ b : Fin m → ZMod 2, ddtEntry F a b = 2 ^ n := by
  simp only [ddtEntry_def]
  have hpart : (∑ b : Fin m → ZMod 2,
      #(Finset.univ.filter fun x : Fin n → ZMod 2 ↦ derivVec F a x = b)) =
      #(Finset.univ : Finset (Fin n → ZMod 2)) := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨derivVec F a x, rfl⟩⟩
    · intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
  rw [hpart, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- For every nonzero $a$, every DDT entry $\delta_F(a, b)$ is even because $x \mapsto x + a$ is a
fixed-point-free involution on $\{x \mid \Delta_a F(x) = b\}$. -/
theorem even_ddtEntry_of_ne_zero {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    {a : Fin n → ZMod 2} (ha : a ≠ 0) (b : Fin m → ZMod 2) :
    Even (ddtEntry F a b) :=
  BooleanFunction.even_differentialCount F ha b

/-- The differential uniformity $\delta(F) = \max_{a \neq 0, b} \delta_F(a, b)$. -/
abbrev diffUniformity {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : ℕ :=
  BooleanFunction.differentialUniformity F

lemma diffUniformity_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    diffUniformity F =
      (Finset.univ.filter fun a : Fin n → ZMod 2 ↦ a ≠ 0).sup fun a ↦
        Finset.univ.sup fun b : Fin m → ZMod 2 ↦ ddtEntry F a b :=
  BooleanFunction.differentialUniformity_def F

lemma ddtEntry_le_diffUniformity {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    {a : Fin n → ZMod 2} (ha : a ≠ 0) (b : Fin m → ZMod 2) :
    ddtEntry F a b ≤ diffUniformity F := by
  rw [diffUniformity_def]
  have ha_mem : a ∈ Finset.univ.filter fun a : Fin n → ZMod 2 ↦ a ≠ 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
  have hb_le : ddtEntry F a b ≤ Finset.univ.sup fun b' : Fin m → ZMod 2 ↦ ddtEntry F a b' :=
    Finset.le_sup (f := fun b' : Fin m → ZMod 2 ↦ ddtEntry F a b') (Finset.mem_univ b)
  exact hb_le.trans (Finset.le_sup (f := fun a' : Fin n → ZMod 2 ↦
    Finset.univ.sup fun b' : Fin m → ZMod 2 ↦ ddtEntry F a' b') ha_mem)

lemma diffUniformity_le_iff {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (k : ℕ) :
    diffUniformity F ≤ k ↔ ∀ a ≠ 0, ∀ b, ddtEntry F a b ≤ k := by
  rw [diffUniformity_def, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sup_le_iff]
  exact ⟨fun h a ha b ↦ h a ha b trivial, fun h a ha b _ ↦ h a ha b⟩

/-- Differential spectrum of $F$: the multiset
$[\delta_F(a, b) \mid a \neq 0, b \in \mathbb{F}_2^m]$ excluding $a = 0$. -/
def diffSpectrum {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Multiset ℕ :=
  ((Finset.univ.filter (· ≠ (0 : Fin n → ZMod 2))) ×ˢ
    (Finset.univ : Finset (Fin m → ZMod 2))).val.map fun p ↦ ddtEntry F p.1 p.2

lemma diffSpectrum_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    diffSpectrum F =
      ((Finset.univ.filter (· ≠ (0 : Fin n → ZMod 2))) ×ˢ
        (Finset.univ : Finset (Fin m → ZMod 2))).val.map fun p ↦ ddtEntry F p.1 p.2 :=
  rfl

/-- Full DDT multiplicity $\mathcal{D}_{\mathrm{dist}}(F)[k] = \#\{(a, b) \in \mathbb{F}_2^n \times
\mathbb{F}_2^m \mid \delta_F(a, b) = k\}$ across all pairs including $a = 0$. -/
def fullDdtMult {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (k : ℕ) : ℕ :=
  #((Finset.univ ×ˢ Finset.univ : Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2))).filter
    fun p ↦ ddtEntry F p.1 p.2 = k)

lemma fullDdtMult_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (k : ℕ) :
    fullDdtMult F k =
      #((Finset.univ ×ˢ Finset.univ : Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2))).filter
        fun p ↦ ddtEntry F p.1 p.2 = k) :=
  rfl

/-- General lower bound on differential uniformity: $2^{n-m} \le \delta(F)$ whenever $1 \le n$ and
$m \le n$. -/
theorem two_pow_le_diffUniformity {n m : ℕ}
    (hn : 1 ≤ n) (hmn : m ≤ n) (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    2 ^ (n - m) ≤ diffUniformity F := by
  let a₀ : Fin n → ZMod 2 := Pi.single ⟨0, hn⟩ 1
  have ha₀ : a₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hn⟩
    simp [a₀] at h0
  have hsum : ∑ b : Fin m → ZMod 2, ddtEntry F a₀ b = 2 ^ n := sum_ddtEntry_over_target F a₀
  have hle : ∑ _b : Fin m → ZMod 2, diffUniformity F ≥ 2 ^ n := by
    rw [← hsum]
    exact Finset.sum_le_sum fun b _ ↦ ddtEntry_le_diffUniformity F ha₀ b
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    smul_eq_mul] at hle
  have hsplit : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hsplit] at hle
  exact Nat.le_of_mul_le_mul_left hle (pow_pos (by decide : 0 < 2) m)

/-- Universal APN lower bound: for any $1 \le n$, every function $F : \mathbb{F}_2^n \to
\mathbb{F}_2^m$ satisfies $2 \le \delta(F)$. -/
theorem two_le_diffUniformity {n m : ℕ} (hn : 1 ≤ n)
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    2 ≤ diffUniformity F := by
  let a₀ : Fin n → ZMod 2 := Pi.single ⟨0, hn⟩ 1
  have ha₀ : a₀ ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hn⟩
    simp [a₀] at h0
  have hsum : ∑ b : Fin m → ZMod 2, ddtEntry F a₀ b = 2 ^ n := sum_ddtEntry_over_target F a₀
  have hex : ∃ b, 0 < ddtEntry F a₀ b := by
    by_contra hall
    push Not at hall
    have h0 : ∑ b : Fin m → ZMod 2, ddtEntry F a₀ b = 0 :=
      Finset.sum_eq_zero fun b _ ↦ Nat.eq_zero_of_le_zero (hall b)
    rw [h0] at hsum
    exact (pow_ne_zero n (by decide : 2 ≠ 0)) hsum.symm
  rcases hex with ⟨b₀, hb₀⟩
  have heven : Even (ddtEntry F a₀ b₀) := even_ddtEntry_of_ne_zero F ha₀ b₀
  rcases heven with ⟨k, hk⟩
  have h2 : 2 ≤ ddtEntry F a₀ b₀ := by omega
  exact h2.trans (ddtEntry_le_diffUniformity F ha₀ b₀)

/-- A function $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$ is *Perfect Nonlinear* (PN / bent) if
$\delta(F) = 2^{n-m}$. Note that when $n \ge 1$ and $m > n$, $\delta(F) \ge 2 > 1 = 2^{n-m}$, and
when $n = 0$, $\delta(F) = 0 \neq 1$, so this equality holds only when $1 \le n$ and $m \le n$. -/
def IsPerfectNonlinear {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  diffUniformity F = 2 ^ (n - m)

lemma isPerfectNonlinear_iff {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsPerfectNonlinear F ↔ diffUniformity F = 2 ^ (n - m) :=
  Iff.rfl

private lemma ddtEntry_eq_diffTableCount {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (a : Fin n → ZMod 2) (b : Fin m → ZMod 2) :
    ddtEntry F a b = Function.diffTableCount F a b := by
  rw [ddtEntry, BooleanFunction.differentialCount_def, Function.diffTableCount_eq_card_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    Function.addDeriv_eq_add add_self_zmod2]

lemma diffUniformity_eq_function_differentialUniformity {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    diffUniformity F = Function.differentialUniformity F := by
  refine le_antisymm ?_ ?_
  · rw [diffUniformity_le_iff]
    intro a ha b
    rw [ddtEntry_eq_diffTableCount]
    exact Function.le_differentialUniformity F ha b
  · refine Function.differentialUniformity_le fun a ha b ↦ ?_
    rw [← ddtEntry_eq_diffTableCount]
    exact ddtEntry_le_diffUniformity F ha b

/-- A function $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$ is *Almost Perfect Nonlinear* (APN) if
$\delta(F) = 2$. -/
def IsAlmostPerfectNonlinear {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Prop :=
  Function.IsAPN F

lemma isAlmostPerfectNonlinear_iff {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsAlmostPerfectNonlinear F ↔ diffUniformity F = 2 := by
  rw [IsAlmostPerfectNonlinear, Function.isAPN_iff, Function.isDiffUniform_iff,
    diffUniformity_eq_function_differentialUniformity]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    by_contra hnot
    have hsub : Subsingleton (Fin n → ZMod 2) := not_nontrivial_iff_subsingleton.mp hnot
    have h0 := Function.differentialUniformity_eq_zero_of_subsingleton F
    omega

/-- A function $F : \mathbb{F}_2^n \to \mathbb{F}_2^m$ ($n \ge 1$) is APN if and only if
every nonzero-direction DDT entry satisfies $\delta_F(a, b) \le 2$. -/
theorem isAlmostPerfectNonlinear_iff_ddtEntry_le_two {n m : ℕ} (hn : 1 ≤ n)
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsAlmostPerfectNonlinear F ↔ ∀ a ≠ 0, ∀ b, ddtEntry F a b ≤ 2 := by
  rw [isAlmostPerfectNonlinear_iff, ← diffUniformity_le_iff]
  exact ⟨fun h ↦ le_of_eq h, fun h ↦ le_antisymm h (two_le_diffUniformity hn F)⟩

/-- Pairwise derivative equation characterization of APN functions ($n \ge 1$):
$F$ is APN if and only if $\Delta_a F(x) = \Delta_a F(y) \implies x = y \lor x = y + a$
for every $a \neq 0$. -/
theorem isAlmostPerfectNonlinear_iff_forall_ne_zero_derivVec_eq {n m : ℕ} (hn : 1 ≤ n)
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    IsAlmostPerfectNonlinear F ↔
      ∀ a ≠ 0, ∀ x y : Fin n → ZMod 2,
        derivVec F a x = derivVec F a y → x = y ∨ x = y + a := by
  rw [isAlmostPerfectNonlinear_iff_ddtEntry_le_two hn]
  constructor
  · intro h a ha x y hxy
    by_contra hne
    push Not at hne
    rcases hne with ⟨hne1, hne2⟩
    have hya_ne : y + a ≠ y := fun heq ↦
      ha (by simpa using add_left_cancel (a := y) (heq.trans (add_zero y).symm))
    have hx_mem : x ∈ Finset.univ.filter (fun z ↦ derivVec F a z = derivVec F a y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
    have hy_mem : y ∈ Finset.univ.filter (fun z ↦ derivVec F a z = derivVec F a y) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hya_mem : y + a ∈ Finset.univ.filter (fun z ↦ derivVec F a z = derivVec F a y) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [derivVec_apply]
      rw [add_assoc, add_self_zmod2, add_zero, add_comm]
    have hcard : 3 ≤ ddtEntry F a (derivVec F a y) := by
      rw [ddtEntry_def]
      have hsub : ({x, y, y + a} : Finset (Fin n → ZMod 2)) ⊆
          Finset.univ.filter (fun z ↦ derivVec F a z = derivVec F a y) := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hx_mem
        · rcases Finset.mem_insert.mp hz' with rfl | hz''
          · exact hy_mem
          · rw [Finset.mem_singleton] at hz''
            subst hz''
            exact hya_mem
      have h3 : #({x, y, y + a} : Finset (Fin n → ZMod 2)) = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · exact Finset.notMem_singleton.mpr hya_ne.symm
        · simp [hne1, hne2]
      exact h3 ▸ Finset.card_le_card hsub
    exact absurd (h a ha (derivVec F a y)) (by omega)
  · intro h a ha b
    classical
    by_cases hne : (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ derivVec F a x = b).Nonempty
    · obtain ⟨y, hy⟩ := hne
      rw [Finset.mem_filter] at hy
      rw [ddtEntry_def]
      have hsub : (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ derivVec F a x = b) ⊆
          ({y, y + a} : Finset (Fin n → ZMod 2)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rcases h a ha x y (hx.2.trans hy.2.symm) with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [ddtEntry_def, hne, Finset.card_empty]
      omega

end DifferentialProperties

section WalshAndCCZInvariance

/-- Integer sign character $\sigma \colon \mathbb{F}_2 \to \{-1, 1\}$ sending $0 \mapsto 1$ and
$1 \mapsto -1$. -/
abbrev signZMod2 (c : ZMod 2) : ℤ :=
  BooleanFunction.zmod2SignInt c

lemma signZMod2_def (c : ZMod 2) : signZMod2 c = if c = 0 then 1 else -1 :=
  rfl

lemma signZMod2_zero : signZMod2 0 = 1 :=
  BooleanFunction.zmod2SignInt_zero

lemma signZMod2_one : signZMod2 1 = -1 :=
  BooleanFunction.zmod2SignInt_one

lemma signZMod2_add (a b : ZMod 2) : signZMod2 (a + b) = signZMod2 a * signZMod2 b :=
  BooleanFunction.zmod2SignInt_add a b

lemma natAbs_signZMod2 (c : ZMod 2) : (signZMod2 c).natAbs = 1 := by
  rcases zmod2_cases c with rfl | rfl <;> decide

lemma signZMod2_cast_eq_zmod2Sign (c : ZMod 2) : (signZMod2 c : ℝ) = zmod2Sign c :=
  BooleanFunction.cast_zmod2SignInt c

/-- Walsh transform $W_F(a, b) = \sum_{x \in \mathbb{F}_2^n} (-1)^{a \cdot x + b \cdot F(x)} \in
\mathbb{Z}$. -/
abbrev walshTransform {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (a : Fin n → ZMod 2) (b : Fin m → ZMod 2) : ℤ :=
  BooleanFunction.walshHadamardInt (fun x ↦ dotProduct b (F x)) a

lemma walshTransform_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (a : Fin n → ZMod 2) (b : Fin m → ZMod 2) :
    walshTransform F a b =
      ∑ x : Fin n → ZMod 2, signZMod2 (dotProduct a x + dotProduct b (F x)) := by
  change BooleanFunction.walshHadamardInt (fun x ↦ dotProduct b (F x)) a = _
  rw [BooleanFunction.walshHadamardInt_def]
  exact Finset.sum_congr rfl fun x _ ↦ congrArg signZMod2 (add_comm _ _)

/-- Compatibility between integer Walsh transform and `BooleanFunction.walshFourier` on component
functions. -/
theorem walshTransform_cast_eq_walshFourier {n m : ℕ}
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (a : Fin n → ZMod 2) (b : Fin m → ZMod 2) :
    (walshTransform F a b : ℝ) =
      (2 ^ n : ℝ) *
        walshFourier (fun x : Fin n → ZMod 2 ↦ zmod2Sign (dotProduct b (F x)))
          (dotProductDualEquiv n a) := by
  rw [walshTransform_def, walshFourier_apply, Int.cast_sum]
  simp_rw [dotProductDualEquiv_apply]
  have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 ^ n : ℝ) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_cast
  rw [hcard, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [signZMod2_cast_eq_zmod2Sign, add_comm, zmod2Sign_add]

/-- Signed Walsh spectrum $[W_F(a, b) \mid (a, b) \in \mathbb{F}_2^n \times \mathbb{F}_2^m]$. -/
def walshSpectrum {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Multiset ℤ :=
  ((Finset.univ : Finset (Fin n → ZMod 2)) ×ˢ (Finset.univ : Finset (Fin m → ZMod 2))).val.map
    fun p ↦ walshTransform F p.1 p.2

lemma walshSpectrum_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    walshSpectrum F =
      ((Finset.univ : Finset (Fin n → ZMod 2)) ×ˢ
        (Finset.univ : Finset (Fin m → ZMod 2))).val.map fun p ↦ walshTransform F p.1 p.2 :=
  rfl

/-- Extended Walsh spectrum $[|W_F(a, b)| \mid (a, b) \in \mathbb{F}_2^n \times \mathbb{F}_2^m]$. -/
def extendedWalshSpectrum {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) : Multiset ℕ :=
  (walshSpectrum F).map Int.natAbs

lemma extendedWalshSpectrum_def {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    extendedWalshSpectrum F = (walshSpectrum F).map Int.natAbs :=
  rfl

private lemma univ_val_map_equiv {α : Type*} [Fintype α] (e : α ≃ α) :
    (Finset.univ : Finset α).val.map e = (Finset.univ : Finset α).val := by
  have h : (Finset.univ : Finset α).map e.toEmbedding = Finset.univ := Finset.map_univ_equiv e
  have hv := congrArg Finset.val h
  rwa [Finset.map_val] at hv

private lemma full_ddt_multiset_eq_of_graphSet {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (h𝒜 : 𝒜 '' graphSet F = graphSet G) :
    ((Finset.univ ×ˢ Finset.univ :
        Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2))).val.map fun p ↦ ddtEntry G p.1 p.2) =
      ((Finset.univ ×ˢ Finset.univ :
        Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2))).val.map fun p ↦ ddtEntry F p.1 p.2) := by
  obtain ⟨e, he⟩ := graphSet_equiv_of_image_eq h𝒜
  let P : Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2)) := Finset.univ ×ˢ Finset.univ
  have hP : P = Finset.univ := Finset.univ_product_univ
  have hpair : ∀ (a : Fin n → ZMod 2) (b : Fin m → ZMod 2),
      ddtEntry G a b = ddtEntry F (𝒜.symm.linear (a, b)).1 (𝒜.symm.linear (a, b)).2 := by
    intro a b
    rw [ddtEntry_def, ddtEntry_def]
    refine Finset.card_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_)
      (fun _ _ _ _ heq ↦ e.symm.injective heq) (fun x hx ↦ ?_)
    · rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hp1 : 𝒜.symm (y, G y) = (e.symm y, F (e.symm y)) :=
        𝒜.symm_apply_eq.mpr (by rw [he (e.symm y), e.apply_symm_apply])
      have hp2 : 𝒜.symm (y + a, G (y + a)) = (e.symm (y + a), F (e.symm (y + a))) :=
        𝒜.symm_apply_eq.mpr (by rw [he (e.symm (y + a)), e.apply_symm_apply])
      have hsum : ((y + a, G (y + a)) : (Fin n → ZMod 2) × (Fin m → ZMod 2)) + (y, G y) =
          (a, b) := by
        ext i
        · change y i + a i + y i = a i
          rw [add_right_comm, add_self_zmod2, zero_add]
        · change G (y + a) i + G y i = b i
          exact congrFun hy.2 i
      have hlin : (e.symm (y + a), F (e.symm (y + a))) + (e.symm y, F (e.symm y)) =
          𝒜.symm.linear (a, b) := by
        have hdec1 := AffineEquiv.apply_eq_linear_add 𝒜.symm (y + a, G (y + a))
        have hdec2 := AffineEquiv.apply_eq_linear_add 𝒜.symm (y, G y)
        rw [← hp2, ← hp1, hdec1, hdec2]
        have hstep : 𝒜.symm.linear (y + a, G (y + a)) + 𝒜.symm 0 +
            (𝒜.symm.linear (y, G y) + 𝒜.symm 0) =
            𝒜.symm.linear (y + a, G (y + a)) + 𝒜.symm.linear (y, G y) := by
          abel_nf
          simp [two_smul, add_self_zmod2]
        rw [hstep, ← map_add, hsum]
      have hfst : e.symm (y + a) = e.symm y + (𝒜.symm.linear (a, b)).1 := by
        have hf : e.symm (y + a) + e.symm y = (𝒜.symm.linear (a, b)).1 := congrArg Prod.fst hlin
        have hf2 := congrArg (· + e.symm y) hf
        rwa [add_assoc, add_self_zmod2, add_zero, add_comm (𝒜.symm.linear (a, b)).1] at hf2
      have hsnd : F (e.symm (y + a)) + F (e.symm y) = (𝒜.symm.linear (a, b)).2 :=
        congrArg Prod.snd hlin
      rwa [hfst] at hsnd
    · rw [Finset.mem_filter] at hx
      refine ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply x⟩
      have hs : (x + (𝒜.symm.linear (a, b)).1, F (x + (𝒜.symm.linear (a, b)).1)) +
          (x, F x) = 𝒜.symm.linear (a, b) := by
        ext i
        · change x i + (𝒜.symm.linear (a, b)).1 i + x i = (𝒜.symm.linear (a, b)).1 i
          rw [add_right_comm, add_self_zmod2, zero_add]
        · change derivVec F (𝒜.symm.linear (a, b)).1 x i = (𝒜.symm.linear (a, b)).2 i
          exact congrFun hx.2 i
      have hlin : 𝒜.linear (x + (𝒜.symm.linear (a, b)).1,
            F (x + (𝒜.symm.linear (a, b)).1)) + 𝒜.linear (x, F x) = (a, b) := by
        rw [← map_add, hs]
        exact 𝒜.linear.apply_symm_apply (a, b)
      have hdec : 𝒜 (x + (𝒜.symm.linear (a, b)).1, F (x + (𝒜.symm.linear (a, b)).1)) +
          𝒜 (x, F x) = (a, b) := by
        have hdec1 := AffineEquiv.apply_eq_linear_add 𝒜
          (x + (𝒜.symm.linear (a, b)).1, F (x + (𝒜.symm.linear (a, b)).1))
        have hdec2 := AffineEquiv.apply_eq_linear_add 𝒜 (x, F x)
        rw [hdec1, hdec2]
        have hstep : 𝒜.linear (x + (𝒜.symm.linear (a, b)).1,
              F (x + (𝒜.symm.linear (a, b)).1)) + 𝒜 0 + (𝒜.linear (x, F x) + 𝒜 0) =
            𝒜.linear (x + (𝒜.symm.linear (a, b)).1, F (x + (𝒜.symm.linear (a, b)).1)) +
              𝒜.linear (x, F x) := by
          abel_nf
          simp [two_smul, add_self_zmod2]
        rw [hstep, hlin]
      rw [he, he] at hdec
      have hfst : e (x + (𝒜.symm.linear (a, b)).1) = e x + a := by
        have hf : e (x + (𝒜.symm.linear (a, b)).1) + e x = a := congrArg Prod.fst hdec
        have hf2 := congrArg (· + e x) hf
        rwa [add_assoc, add_self_zmod2, add_zero, add_comm a (e x)] at hf2
      have hsnd : G (e (x + (𝒜.symm.linear (a, b)).1)) + G (e x) = b := congrArg Prod.snd hdec
      rwa [hfst] at hsnd
  have h1 : (P.val.map fun p ↦ ddtEntry G p.1 p.2) =
      P.val.map (fun p ↦ ddtEntry F (𝒜.symm.linear p).1 (𝒜.symm.linear p).2) := by
    congr 1; ext p; exact hpair p.1 p.2
  have hbij : P.val.map (𝒜.symm.linear : _ → _) = P.val := by
    rw [hP]
    exact univ_val_map_equiv 𝒜.symm.linear.toEquiv
  have hcmp : (P.val.map fun p ↦ ddtEntry F (𝒜.symm.linear p).1 (𝒜.symm.linear p).2) =
      (P.val.map (𝒜.symm.linear : _ → _)).map fun p ↦ ddtEntry F p.1 p.2 :=
    (Multiset.map_map (fun p : (Fin n → ZMod 2) × (Fin m → ZMod 2) ↦ ddtEntry F p.1 p.2)
      (𝒜.symm.linear : _ → _) P.val).symm
  rw [h1, hcmp, hbij]

/-- CCZ-equivalence preserves full DDT entry multiplicities. -/
theorem IsCCZEquiv.fullDdtMult_eq {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (h : IsCCZEquiv F G) (k : ℕ) : fullDdtMult F k = fullDdtMult G k := by
  rcases (isCCZEquiv_def F G).mp h with ⟨𝒜, h𝒜⟩
  have hfull := full_ddt_multiset_eq_of_graphSet h𝒜
  have hcnt_eq : ∀ H : (Fin n → ZMod 2) → (Fin m → ZMod 2),
      fullDdtMult H k =
        Multiset.count k ((Finset.univ ×ˢ Finset.univ :
          Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2))).val.map fun p ↦ ddtEntry H p.1 p.2) := by
    intro H
    rw [fullDdtMult_def, Multiset.count_map]
    change Multiset.card ((Finset.univ ×ˢ Finset.univ :
      Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2))).filter
        (fun p ↦ ddtEntry H p.1 p.2 = k)).val = _
    rw [Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun _ _ ↦ eq_comm
  rw [hcnt_eq F, hcnt_eq G, hfull]

/-- CCZ-equivalence preserves the differential spectrum. -/
theorem IsCCZEquiv.diffSpectrum_eq {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (h : IsCCZEquiv F G) : diffSpectrum F = diffSpectrum G := by
  rcases (isCCZEquiv_def F G).mp h with ⟨𝒜, h𝒜⟩
  have hfull := full_ddt_multiset_eq_of_graphSet h𝒜
  let P : Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2)) := Finset.univ ×ˢ Finset.univ
  let Q : Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
    (Finset.univ.filter (· ≠ (0 : Fin n → ZMod 2))) ×ˢ Finset.univ
  let R : Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2)) :=
    {(0 : Fin n → ZMod 2)} ×ˢ Finset.univ
  have hdisj : Disjoint Q R := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Q, R, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at h1 h2
    exact h1.1 h2.1
  have hP : P = Q.disjUnion R hdisj := by
    ext ⟨a, b⟩
    simp only [P, Q, R, Finset.disjUnion_eq_union, Finset.mem_union, Finset.mem_product,
      Finset.mem_univ, Finset.mem_filter, Finset.mem_singleton, true_and, and_true]
    exact (iff_true_intro (ne_or_eq a 0)).symm
  have hsplit : ∀ H : (Fin n → ZMod 2) → (Fin m → ZMod 2),
      (P.val.map fun p ↦ ddtEntry H p.1 p.2) =
        diffSpectrum H + (R.val.map fun p ↦ ddtEntry H p.1 p.2) := fun H ↦ by
    rw [hP, Finset.disjUnion_val, Multiset.map_add, diffSpectrum_def]
  have hR_eq : (R.val.map fun p ↦ ddtEntry G p.1 p.2) =
      (R.val.map fun p ↦ ddtEntry F p.1 p.2) := by
    refine Multiset.map_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_val] at hp
    simp only [R, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true] at hp
    rw [hp]
    by_cases hb : p.2 = 0
    · rw [hb, ddtEntry_zero_zero, ddtEntry_zero_zero]
    · rw [ddtEntry_zero_of_ne G hb, ddtEntry_zero_of_ne F hb]
  rw [hsplit G, hsplit F, hR_eq] at hfull
  exact (_root_.add_right_cancel hfull).symm

/-- CCZ-equivalence preserves differential uniformity. -/
theorem IsCCZEquiv.diffUniformity_eq {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (h : IsCCZEquiv F G) : diffUniformity F = diffUniformity G := by
  have hsp := h.diffSpectrum_eq
  have hmem : ∀ (H : (Fin n → ZMod 2) → (Fin m → ZMod 2))
      (a : Fin n → ZMod 2) (b : Fin m → ZMod 2), a ≠ 0 →
      ddtEntry H a b ∈ diffSpectrum H := fun H a b ha ↦ by
    rw [diffSpectrum_def, Multiset.mem_map]
    exact ⟨(a, b), Finset.mem_val.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, Finset.mem_univ b⟩), rfl⟩
  have hle_iff : ∀ (H : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (c : ℕ),
      diffUniformity H ≤ c ↔ ∀ k ∈ diffSpectrum H, k ≤ c := fun H c ↦ by
    rw [diffUniformity_le_iff H c]
    constructor
    · intro hle k hk
      rw [diffSpectrum_def, Multiset.mem_map] at hk
      rcases hk with ⟨⟨a, b⟩, hab, rfl⟩
      exact hle a (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_val.mp hab)).1).2 b
    · intro hk a ha b
      exact hk _ (hmem H a b ha)
  exact le_antisymm
    ((hle_iff F (diffUniformity G)).mpr fun k hk ↦ (hle_iff G (diffUniformity G)).mp le_rfl k
      (hsp ▸ hk))
    ((hle_iff G (diffUniformity F)).mpr fun k hk ↦ (hle_iff F (diffUniformity F)).mp le_rfl k
      (hsp.symm ▸ hk))

/-- CCZ-equivalence preserves Perfect Nonlinearity. -/
theorem IsCCZEquiv.isPerfectNonlinear_iff {n m : ℕ} {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    (h : IsCCZEquiv F G) : IsPerfectNonlinear F ↔ IsPerfectNonlinear G := by
  rw [Papers.arxiv_2103_00078.isPerfectNonlinear_iff,
    Papers.arxiv_2103_00078.isPerfectNonlinear_iff, h.diffUniformity_eq]

/-- CCZ-equivalence preserves Almost Perfect Nonlinearity. -/
theorem IsCCZEquiv.isAlmostPerfectNonlinear_iff {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsCCZEquiv F G) :
    IsAlmostPerfectNonlinear F ↔ IsAlmostPerfectNonlinear G :=
  Function.IsCCZEquivOver.isAPN_iff h

/-- Extended-affine equivalence preserves the differential spectrum. -/
theorem IsExtendedAffineEquiv.diffSpectrum_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) :
    diffSpectrum F = diffSpectrum G :=
  h.isCCZEquiv.diffSpectrum_eq

/-- Extended-affine equivalence preserves differential uniformity. -/
theorem IsExtendedAffineEquiv.diffUniformity_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) :
    diffUniformity F = diffUniformity G :=
  h.isCCZEquiv.diffUniformity_eq

/-- Extended-affine equivalence preserves full DDT entry multiplicities. -/
theorem IsExtendedAffineEquiv.fullDdtMult_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) (k : ℕ) :
    fullDdtMult F k = fullDdtMult G k :=
  h.isCCZEquiv.fullDdtMult_eq k

/-- Extended-affine equivalence preserves Perfect Nonlinearity. -/
theorem IsExtendedAffineEquiv.isPerfectNonlinear_iff {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) :
    IsPerfectNonlinear F ↔ IsPerfectNonlinear G :=
  h.isCCZEquiv.isPerfectNonlinear_iff

/-- Extended-affine equivalence preserves Almost Perfect Nonlinearity. -/
theorem IsExtendedAffineEquiv.isAlmostPerfectNonlinear_iff {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) :
    IsAlmostPerfectNonlinear F ↔ IsAlmostPerfectNonlinear G :=
  h.isCCZEquiv.isAlmostPerfectNonlinear_iff

/-- Exact Walsh transform transformation law under an affine graph isomorphism $\mathcal{A}$. -/
theorem walshTransform_of_graphSet_image_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)}
    {𝒜 : ((Fin n → ZMod 2) × (Fin m → ZMod 2)) ≃ᵃ[ZMod 2]
      ((Fin n → ZMod 2) × (Fin m → ZMod 2))}
    (h𝒜 : 𝒜 '' graphSet F = graphSet G)
    (u : Fin n → ZMod 2) (v : Fin m → ZMod 2) :
    walshTransform G u v =
      signZMod2 (prodDot (u, v) (𝒜 0)) *
        walshTransform F (prodTransposeEquiv 𝒜.linear (u, v)).1
          (prodTransposeEquiv 𝒜.linear (u, v)).2 := by
  obtain ⟨e, he⟩ := graphSet_equiv_of_image_eq h𝒜
  rw [walshTransform_def, walshTransform_def, Finset.mul_sum]
  rw [← Fintype.sum_equiv e (fun x ↦ signZMod2 (dotProduct u (e x) + dotProduct v (G (e x))))
    (fun y ↦ signZMod2 (dotProduct u y + dotProduct v (G y))) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hdec : (e x, G (e x)) = 𝒜.linear (x, F x) + 𝒜 0 := by
    rw [← he x, AffineEquiv.apply_eq_linear_add 𝒜]
  have hfst : e x = (𝒜.linear (x, F x)).1 + (𝒜 0).1 := congrArg Prod.fst hdec
  have hsnd : G (e x) = (𝒜.linear (x, F x)).2 + (𝒜 0).2 := congrArg Prod.snd hdec
  have hexp : dotProduct u (e x) + dotProduct v (G (e x)) =
      prodDot (u, v) (𝒜 0) + prodDot (prodTransposeEquiv 𝒜.linear (u, v)) (x, F x) := by
    have hdot := prodDot_left_prodTransposeEquiv 𝒜.linear (u, v) (x, F x)
    have hxy : dotProduct u (e x) + dotProduct v (G (e x)) =
        dotProduct u ((𝒜.linear (x, F x)).1 + (𝒜 0).1) +
          dotProduct v ((𝒜.linear (x, F x)).2 + (𝒜 0).2) := by
      rw [← hfst, ← hsnd]
    have hduv : u ⬝ᵥ (𝒜.linear (x, F x)).1 + v ⬝ᵥ (𝒜.linear (x, F x)).2 =
        prodDot (u, v) (𝒜.linear (x, F x)) := (prodDot_def (u, v) _).symm
    have hduv0 : u ⬝ᵥ (𝒜 0).1 + v ⬝ᵥ (𝒜 0).2 =
        prodDot (u, v) (𝒜 0) := (prodDot_def (u, v) _).symm
    rw [hxy, dotProduct_add, dotProduct_add]
    have hcomm : (u ⬝ᵥ (𝒜.linear (x, F x)).1 + u ⬝ᵥ (𝒜 0).1) +
          (v ⬝ᵥ (𝒜.linear (x, F x)).2 + v ⬝ᵥ (𝒜 0).2) =
        (u ⬝ᵥ (𝒜 0).1 + v ⬝ᵥ (𝒜 0).2) +
          (u ⬝ᵥ (𝒜.linear (x, F x)).1 + v ⬝ᵥ (𝒜.linear (x, F x)).2) := by
      ring
    rw [hcomm, hduv, hduv0, hdot]
  rw [hexp, signZMod2_add, prodDot_def, prodDot_def]

/-- CCZ-equivalence preserves the extended Walsh spectrum. -/
theorem IsCCZEquiv.extendedWalshSpectrum_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsCCZEquiv F G) :
    extendedWalshSpectrum F = extendedWalshSpectrum G := by
  rcases (isCCZEquiv_def F G).mp h with ⟨𝒜, h𝒜⟩
  let P : Finset ((Fin n → ZMod 2) × (Fin m → ZMod 2)) := Finset.univ ×ˢ Finset.univ
  have hP : P = Finset.univ := Finset.univ_product_univ
  let E := prodTransposeEquiv 𝒜.linear
  have h1 : extendedWalshSpectrum G =
      P.val.map fun p ↦ (walshTransform F (E p).1 (E p).2).natAbs := by
    rw [extendedWalshSpectrum_def, walshSpectrum_def, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ ↦ ?_
    change (walshTransform G p.1 p.2).natAbs = _
    rw [walshTransform_of_graphSet_image_eq h𝒜 p.1 p.2, Int.natAbs_mul, natAbs_signZMod2, one_mul]
  have hbij : P.val.map (E : _ → _) = P.val := by
    rw [hP]
    exact univ_val_map_equiv E.toEquiv
  have hcmp : (P.val.map fun p ↦ (walshTransform F (E p).1 (E p).2).natAbs) =
      (P.val.map (E : _ → _)).map fun p ↦ (walshTransform F p.1 p.2).natAbs :=
    (Multiset.map_map (fun p : (Fin n → ZMod 2) × (Fin m → ZMod 2) ↦
      (walshTransform F p.1 p.2).natAbs) (E : _ → _) P.val).symm
  rw [h1, hcmp, hbij, extendedWalshSpectrum_def, walshSpectrum_def, Multiset.map_map]
  rfl

/-- Extended-affine equivalence preserves the extended Walsh spectrum. -/
theorem IsExtendedAffineEquiv.extendedWalshSpectrum_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsExtendedAffineEquiv F G) :
    extendedWalshSpectrum F = extendedWalshSpectrum G :=
  h.isCCZEquiv.extendedWalshSpectrum_eq

/-- Affine equivalence preserves the extended Walsh spectrum. -/
theorem IsAffineEquiv.extendedWalshSpectrum_eq {n m : ℕ}
    {F G : (Fin n → ZMod 2) → (Fin m → ZMod 2)} (h : IsAffineEquiv F G) :
    extendedWalshSpectrum F = extendedWalshSpectrum G :=
  h.isExtendedAffineEquiv.extendedWalshSpectrum_eq

end WalshAndCCZInvariance

end Papers.arxiv_2103_00078
