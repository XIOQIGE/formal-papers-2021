module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolfas Dargys, Arturas Acus, "Exponentials
   of general multivector (MV) in 3D Clifford algebras", arXiv:2104.01905,
   https://arxiv.org/abs/2104.01905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01905.Determinant
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Algebra Isomorphisms for `Cl(1, 2)`, `Cl⁺(1, 3)`, and `Cl⁺(3, 1)` with `Cl(3, 0)`

Formalizes Section 4 equivalences `Cl(1, 2) ≃ₐ[ℝ] Cl(3, 0)` (`cl12ToCl30Iso1`, `cl12ToCl30Iso2`,
repaired `cl30ToCl12Iso2Repaired`) and Section 8.2 even-subalgebra equivalences (Tables 1–4)
`Cl⁺(1, 3) ≃ₐ[ℝ] Cl(3, 0)` (`cl13EvenToCl30Iso2`, repaired `cl13EvenToCl30Iso1Repaired`) and
`Cl⁺(3, 1) ≃ₐ[ℝ] Cl(3, 0)` (`cl31EvenToCl30Iso1`, repaired `cl31EvenToCl30Iso2Repaired`),
with generator images and `NormedSpace.exp` compatibility (`map_exp_algHom`).
-/

public section

open CliffordAlgebra TauCeti

namespace Papers.arxiv_2104_01905

/-! ### 1. Linear Lift and 3D Basis Helpers -/

/-- Linear map `(Fin 3 → ℝ) →ₗ[ℝ] A` sending `x` to `x 0 • v₁ + x 1 • v₂ + x 2 • v₃`. -/
def clVecLin {A : Type*} [Ring A] [Algebra ℝ A] (v₁ v₂ v₃ : A) : (Fin 3 → ℝ) →ₗ[ℝ] A where
  toFun x := x 0 • v₁ + x 1 • v₂ + x 2 • v₃
  map_add' x y := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]
theorem clVecLin_def {A : Type*} [Ring A] [Algebra ℝ A] (v₁ v₂ v₃ : A) (x : Fin 3 → ℝ) :
    clVecLin v₁ v₂ v₃ x = x 0 • v₁ + x 1 • v₂ + x 2 • v₃ := by unfold clVecLin; rfl
@[simp] theorem clVecLin_apply {A : Type*} [Ring A] [Algebra ℝ A] (v₁ v₂ v₃ : A)
    (x : Fin 3 → ℝ) : clVecLin v₁ v₂ v₃ x = x 0 • v₁ + x 1 • v₂ + x 2 • v₃ :=
  clVecLin_def v₁ v₂ v₃ x

private noncomputable def cl3dLift (p q : ℕ) (hpq : p + q = 3) {A : Type*} [Ring A] [Algebra ℝ A]
    (v₁ v₂ v₃ : A) (hs : v₁ * v₁ = algebraMap ℝ A (sigWeight₀ p q hpq) ∧
      v₂ * v₂ = algebraMap ℝ A (sigWeight₁ p q hpq) ∧
      v₃ * v₃ = algebraMap ℝ A (sigWeight₂ p q hpq) ∧
      v₂ * v₁ = -(v₁ * v₂) ∧ v₃ * v₁ = -(v₁ * v₃) ∧ v₃ * v₂ = -(v₂ * v₃)) :
    CliffordAlgebra (realCliffordForm p q) →ₐ[ℝ] A :=
  let π : (Fin (p + q) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x i => x (i.cast hpq.symm), map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl }
  CliffordAlgebra.lift (realCliffordForm p q) ⟨(clVecLin v₁ v₂ v₃).comp π, fun x => by
    have hq : realCliffordForm p q x = sigWeight₀ p q hpq * (π x 0 * π x 0) +
        sigWeight₁ p q hpq * (π x 1 * π x 1) + sigWeight₂ p q hpq * (π x 2 * π x 2) := by
      rw [realCliffordForm_apply, ← Fintype.sum_equiv (Fin.castOrderIso hpq.symm).toEquiv
        (fun j : Fin 3 => realCliffordWeight p q (j.cast hpq.symm) * (π x j * π x j))
        (fun i : Fin (p + q) => realCliffordWeight p q i * (x i * x i)) (fun _ => rfl),
        Fin.sum_univ_three, ← sigWeight₀_def, ← sigWeight₁_def, ← sigWeight₂_def]
    change (_ • v₁ + _ • v₂ + _ • v₃) * (_ • v₁ + _ • v₂ + _ • v₃) =
      algebraMap ℝ A (realCliffordForm p q x)
    rw [hq]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hs.1, hs.2.1,
      hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2, Algebra.algebraMap_eq_smul_one,
      smul_add, smul_neg]; module⟩

section
variable {p q : ℕ} {hpq : p + q = 3} {A : Type*} [Ring A] [Algebra ℝ A] {v₁ v₂ v₃ : A}
  {hs : v₁ * v₁ = algebraMap ℝ A (sigWeight₀ p q hpq) ∧
    v₂ * v₂ = algebraMap ℝ A (sigWeight₁ p q hpq) ∧
    v₃ * v₃ = algebraMap ℝ A (sigWeight₂ p q hpq) ∧
    v₂ * v₁ = -(v₁ * v₂) ∧ v₃ * v₁ = -(v₁ * v₃) ∧ v₃ * v₂ = -(v₂ * v₃)}
private lemma cl3dLift_basis (i : Fin 3) :
    cl3dLift p q hpq v₁ v₂ v₃ hs (basisVec p q hpq i) = ![v₁, v₂, v₃] i := by
  rw [basisVec_def, cl3dLift, CliffordAlgebra.lift_ι_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    clVecLin_apply, Pi.single_apply, (Fin.cast_injective hpq.symm).eq_iff]
  fin_cases i <;> simp
private lemma cl3dLift_e₁ : cl3dLift p q hpq v₁ v₂ v₃ hs (e₁ p q hpq) = v₁ :=
  e₁_def p q hpq ▸ cl3dLift_basis 0
private lemma cl3dLift_e₂ : cl3dLift p q hpq v₁ v₂ v₃ hs (e₂ p q hpq) = v₂ :=
  e₂_def p q hpq ▸ cl3dLift_basis 1
private lemma cl3dLift_e₃ : cl3dLift p q hpq v₁ v₂ v₃ hs (e₃ p q hpq) = v₃ :=
  e₃_def p q hpq ▸ cl3dLift_basis 2
end

private lemma algHom_ext_3d (p q : ℕ) (hpq : p + q = 3) {A : Type*} [Ring A] [Algebra ℝ A]
    {f : A →ₐ[ℝ] CliffordAlgebra (realCliffordForm p q)}
    {g : CliffordAlgebra (realCliffordForm p q) →ₐ[ℝ] A}
    (he1 : f (g (e₁ p q hpq)) = e₁ p q hpq) (he2 : f (g (e₂ p q hpq)) = e₂ p q hpq)
    (he3 : f (g (e₃ p q hpq)) = e₃ p q hpq) : f.comp g = AlgHom.id ℝ _ := by
  apply CliffordAlgebra.hom_ext; apply (Pi.basisFun ℝ (Fin (p + q))).ext; intro ⟨k, hk⟩
  simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, Pi.basisFun_apply,
    AlgHom.comp_apply, AlgHom.id_apply]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    [simpa [e₁_def, basisVec_def, Fin.cast] using he1;
     simpa [e₂_def, basisVec_def, Fin.cast] using he2;
     simpa [e₃_def, basisVec_def, Fin.cast] using he3]
section
variable (p q : ℕ) {h : p + q = 3}
private lemma e₁_mk : e₁ p q h = mkMV p q h 0 1 0 0 0 0 0 0 := by simp [mkMV_def]
private lemma e₂_mk : e₂ p q h = mkMV p q h 0 0 1 0 0 0 0 0 := by simp [mkMV_def]
private lemma e₃_mk : e₃ p q h = mkMV p q h 0 0 0 1 0 0 0 0 := by simp [mkMV_def]
private lemma e₁₂_mk : e₁₂ p q h = mkMV p q h 0 0 0 0 1 0 0 0 := by simp [mkMV_def]
private lemma e₁₃_mk : e₁₃ p q h = mkMV p q h 0 0 0 0 0 1 0 0 := by simp [mkMV_def]
private lemma e₂₃_mk : e₂₃ p q h = mkMV p q h 0 0 0 0 0 0 1 0 := by simp [mkMV_def]
private lemma I_mk : pseudoscalarI p q h = mkMV p q h 0 0 0 0 0 0 0 1 := by simp [mkMV_def]
end

/-! ### 2. Equivalences `Cl(1, 2) ≃ₐ[ℝ] Cl(3, 0)` -/

/-- First algebra homomorphism `Cl(1, 2) →ₐ[ℝ] Cl(3, 0)` (`e₁ ↦ e₁`, `e₂ ↦ e₁₃`, `e₃ ↦ e₁₂`). -/
noncomputable def cl12ToCl30Hom1 :
    CliffordAlgebra (realCliffordForm 1 2) →ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  cl3dLift 1 2 rfl (e₁ 3 0 rfl) (e₁₃ 3 0 rfl) (e₁₂ 3 0 rfl)
    ⟨by rw [e₁_sq, sigWeight_12.1, sigWeight_30.1],
     by rw [e₁₃_sq, sigWeight_12.2.1, sigWeight_30.1, sigWeight_30.2.2]; norm_num,
     by rw [e₁₂_sq, sigWeight_12.2.2, sigWeight_30.1, sigWeight_30.2.1]; norm_num,
     by rw [e₁_mk, e₁₃_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp,
     by rw [e₁_mk, e₁₂_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp,
     by rw [e₁₃_mk, e₁₂_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp⟩

/-- First algebra equivalence `Cl(1, 2) ≃ₐ[ℝ] Cl(3, 0)` (`e₂ ↔ e₁₃`, `e₃ ↔ e₁₂`). -/
noncomputable def cl12ToCl30Iso1 :
    CliffordAlgebra (realCliffordForm 1 2) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  let inv := cl3dLift 3 0 rfl (e₁ 1 2 rfl) (e₁₃ 1 2 rfl) (e₁₂ 1 2 rfl)
    ⟨by rw [e₁_sq, sigWeight_30.1, sigWeight_12.1],
     by rw [e₁₃_sq, sigWeight_30.2.1, sigWeight_12.1, sigWeight_12.2.2]; norm_num,
     by rw [e₁₂_sq, sigWeight_30.2.2, sigWeight_12.1, sigWeight_12.2.1]; norm_num,
     by rw [e₁_mk, e₁₃_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp,
     by rw [e₁_mk, e₁₂_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp,
     by rw [e₁₃_mk, e₁₂_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp⟩
  AlgEquiv.ofAlgHom cl12ToCl30Hom1 inv
    (algHom_ext_3d 3 0 rfl
      (by dsimp [inv]; rw [cl3dLift_e₁, cl12ToCl30Hom1, cl3dLift_e₁])
      (by dsimp [inv]; rw [cl3dLift_e₂, e₁₃_def, map_mul, cl12ToCl30Hom1, cl3dLift_e₁, cl3dLift_e₃,
            e₁_mk, e₁₂_mk, e₂_mk, mkMV_mul]; simp [sigWeight_30.1])
      (by dsimp [inv]; rw [cl3dLift_e₃, e₁₂_def, map_mul, cl12ToCl30Hom1, cl3dLift_e₁, cl3dLift_e₂,
            e₁_mk, e₁₃_mk, e₃_mk, mkMV_mul]; simp [sigWeight_30.1]))
    (algHom_ext_3d 1 2 rfl
      (by rw [cl12ToCl30Hom1, cl3dLift_e₁]; dsimp [inv]; rw [cl3dLift_e₁])
      (by rw [cl12ToCl30Hom1, cl3dLift_e₂, e₁₃_def, map_mul]; dsimp [inv]
          rw [cl3dLift_e₁, cl3dLift_e₃, e₁_mk, e₁₂_mk, e₂_mk, mkMV_mul]; simp [sigWeight_12.1])
      (by rw [cl12ToCl30Hom1, cl3dLift_e₃, e₁₂_def, map_mul]; dsimp [inv]
          rw [cl3dLift_e₁, cl3dLift_e₂, e₁_mk, e₁₃_mk, e₃_mk, mkMV_mul]; simp [sigWeight_12.1]))
@[simp] theorem cl12ToCl30Iso1_e₁ : cl12ToCl30Iso1 (e₁ 1 2 rfl) = e₁ 3 0 rfl := by
  rw [cl12ToCl30Iso1, AlgEquiv.ofAlgHom_apply, cl12ToCl30Hom1, cl3dLift_e₁]
@[simp] theorem cl12ToCl30Iso1_e₂ : cl12ToCl30Iso1 (e₂ 1 2 rfl) = e₁₃ 3 0 rfl := by
  rw [cl12ToCl30Iso1, AlgEquiv.ofAlgHom_apply, cl12ToCl30Hom1, cl3dLift_e₂]
@[simp] theorem cl12ToCl30Iso1_e₃ : cl12ToCl30Iso1 (e₃ 1 2 rfl) = e₁₂ 3 0 rfl := by
  rw [cl12ToCl30Iso1, AlgEquiv.ofAlgHom_apply, cl12ToCl30Hom1, cl3dLift_e₃]
@[simp] theorem cl12ToCl30Iso1_e₁₂ : cl12ToCl30Iso1 (e₁₂ 1 2 rfl) = e₃ 3 0 rfl := by
  rw [e₁₂_def]; simp [e₁_mk 3 0, e₁₃_mk 3 0, e₃_mk 3 0, mkMV_mul 3 0 rfl, sigWeight_30.1]
@[simp] theorem cl12ToCl30Iso1_e₁₃ : cl12ToCl30Iso1 (e₁₃ 1 2 rfl) = e₂ 3 0 rfl := by
  rw [e₁₃_def]; simp [e₁_mk 3 0, e₁₂_mk 3 0, e₂_mk 3 0, mkMV_mul 3 0 rfl, sigWeight_30.1]
@[simp] theorem cl12ToCl30Iso1_e₂₃ : cl12ToCl30Iso1 (e₂₃ 1 2 rfl) = e₂₃ 3 0 rfl := by
  rw [e₂₃_def]; simp [e₁₃_mk 3 0, e₁₂_mk 3 0, e₂₃_mk 3 0, mkMV_mul 3 0 rfl, sigWeight_30.1]
@[simp] theorem cl12ToCl30Iso1_I :
    cl12ToCl30Iso1 (pseudoscalarI 1 2 rfl) = pseudoscalarI 3 0 rfl := by
  rw [pseudoscalarI_def, ← e₁₂_def]; simp [e₃_mk 3 0, e₁₂_mk 3 0, I_mk 3 0, mkMV_mul 3 0 rfl]

/-- Second algebra homomorphism `Cl(1, 2) →ₐ[ℝ] Cl(3, 0)` (`e₁ ↦ e₂`, `e₂ ↦ e₂₃`, `e₃ ↦ e₁₂`). -/
noncomputable def cl12ToCl30Hom2 :
    CliffordAlgebra (realCliffordForm 1 2) →ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  cl3dLift 1 2 rfl (e₂ 3 0 rfl) (e₂₃ 3 0 rfl) (e₁₂ 3 0 rfl)
    ⟨by rw [e₂_sq, sigWeight_12.1, sigWeight_30.2.1],
     by rw [e₂₃_sq, sigWeight_12.2.1, sigWeight_30.2.1, sigWeight_30.2.2]; norm_num,
     by rw [e₁₂_sq, sigWeight_12.2.2, sigWeight_30.1, sigWeight_30.2.1]; norm_num,
     by rw [e₂_mk, e₂₃_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp,
     by rw [e₂_mk, e₁₂_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp,
     by rw [e₂₃_mk, e₁₂_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp⟩

/-- Second algebra equivalence `Cl(1, 2) ≃ₐ[ℝ] Cl(3, 0)` (`e₁ ↦ e₂`, `e₂ ↦ e₂₃`, `e₃ ↦ e₁₂`). -/
noncomputable def cl12ToCl30Iso2 :
    CliffordAlgebra (realCliffordForm 1 2) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  let inv := cl3dLift 3 0 rfl (-e₁₃ 1 2 rfl) (e₁ 1 2 rfl) (e₁₂ 1 2 rfl)
    ⟨by rw [neg_mul_neg, e₁₃_sq, sigWeight_30.1, sigWeight_12.1, sigWeight_12.2.2]; norm_num,
     by rw [e₁_sq, sigWeight_30.2.1, sigWeight_12.1],
     by rw [e₁₂_sq, sigWeight_30.2.2, sigWeight_12.1, sigWeight_12.2.1]; norm_num,
     by rw [mul_neg, neg_mul, neg_neg, e₁_mk, e₁₃_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp,
     by rw [mul_neg, neg_mul, neg_neg, e₁₂_mk, e₁₃_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp,
     by rw [e₁_mk, e₁₂_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp⟩
  AlgEquiv.ofAlgHom cl12ToCl30Hom2 inv
    (algHom_ext_3d 3 0 rfl
      (by dsimp [inv]; rw [cl3dLift_e₁, map_neg, e₁₃_def, map_mul, cl12ToCl30Hom2, cl3dLift_e₁,
            cl3dLift_e₃, e₂_mk, e₁₂_mk, e₁_mk, mkMV_mul, mkMV_neg]; simp [sigWeight_30.2.1])
      (by dsimp [inv]; rw [cl3dLift_e₂, cl12ToCl30Hom2, cl3dLift_e₁])
      (by dsimp [inv]; rw [cl3dLift_e₃, e₁₂_def, map_mul, cl12ToCl30Hom2, cl3dLift_e₁, cl3dLift_e₂,
            e₂_mk, e₂₃_mk, e₃_mk, mkMV_mul]; simp [sigWeight_30.2.1]))
    (algHom_ext_3d 1 2 rfl
      (by rw [cl12ToCl30Hom2, cl3dLift_e₁]; dsimp [inv]; rw [cl3dLift_e₂])
      (by rw [cl12ToCl30Hom2, cl3dLift_e₂, e₂₃_def, map_mul]; dsimp [inv]
          rw [cl3dLift_e₂, cl3dLift_e₃, e₁_mk, e₁₂_mk, e₂_mk, mkMV_mul]; simp [sigWeight_12.1])
      (by rw [cl12ToCl30Hom2, cl3dLift_e₃, e₁₂_def, map_mul]; dsimp [inv]
          rw [cl3dLift_e₁, cl3dLift_e₂, neg_mul, e₁₃_mk, e₁_mk, e₃_mk, mkMV_mul, mkMV_neg]
          simp [sigWeight_12.1]))
@[simp] theorem cl12ToCl30Iso2_e₁ : cl12ToCl30Iso2 (e₁ 1 2 rfl) = e₂ 3 0 rfl := by
  rw [cl12ToCl30Iso2, AlgEquiv.ofAlgHom_apply, cl12ToCl30Hom2, cl3dLift_e₁]
@[simp] theorem cl12ToCl30Iso2_e₂ : cl12ToCl30Iso2 (e₂ 1 2 rfl) = e₂₃ 3 0 rfl := by
  rw [cl12ToCl30Iso2, AlgEquiv.ofAlgHom_apply, cl12ToCl30Hom2, cl3dLift_e₂]
@[simp] theorem cl12ToCl30Iso2_e₃ : cl12ToCl30Iso2 (e₃ 1 2 rfl) = e₁₂ 3 0 rfl := by
  rw [cl12ToCl30Iso2, AlgEquiv.ofAlgHom_apply, cl12ToCl30Hom2, cl3dLift_e₃]
@[simp] theorem cl12ToCl30Iso2_e₁₂ : cl12ToCl30Iso2 (e₁₂ 1 2 rfl) = e₃ 3 0 rfl := by
  rw [e₁₂_def]; simp [e₂_mk 3 0, e₂₃_mk 3 0, e₃_mk 3 0, mkMV_mul 3 0 rfl, sigWeight_30.2.1]
@[simp] theorem cl12ToCl30Iso2_e₁₃ : cl12ToCl30Iso2 (e₁₃ 1 2 rfl) = -e₁ 3 0 rfl := by
  rw [e₁₃_def]; simp [e₂_mk 3 0, e₁₂_mk 3 0, e₁_mk 3 0, mkMV_mul 3 0 rfl, mkMV_neg 3 0 rfl,
    sigWeight_30.2.1]
@[simp] theorem cl12ToCl30Iso2_e₂₃ : cl12ToCl30Iso2 (e₂₃ 1 2 rfl) = -e₁₃ 3 0 rfl := by
  rw [e₂₃_def]; simp [e₂₃_mk 3 0, e₁₂_mk 3 0, e₁₃_mk 3 0, mkMV_mul 3 0 rfl, mkMV_neg 3 0 rfl,
    sigWeight_30.2.1]
@[simp] theorem cl12ToCl30Iso2_I :
    cl12ToCl30Iso2 (pseudoscalarI 1 2 rfl) = pseudoscalarI 3 0 rfl := by
  rw [pseudoscalarI_def, ← e₁₂_def]; simp [e₃_mk 3 0, e₁₂_mk 3 0, I_mk 3 0, mkMV_mul 3 0 rfl]

private noncomputable def swap13Hom :
    CliffordAlgebra (realCliffordForm 3 0) →ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  cl3dLift 3 0 rfl (e₃ 3 0 rfl) (e₂ 3 0 rfl) (e₁ 3 0 rfl)
    ⟨by rw [e₃_sq, sigWeight_30.1, sigWeight_30.2.2], by rw [e₂_sq],
     by rw [e₁_sq, sigWeight_30.2.2, sigWeight_30.1],
     by rw [e₂_mk, e₃_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp,
     by rw [e₁_mk, e₃_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp,
     by rw [e₁_mk, e₂_mk, mkMV_mul, mkMV_mul, mkMV_neg]; simp⟩
private noncomputable def swap13 :
    CliffordAlgebra (realCliffordForm 3 0) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  have hid : swap13Hom.comp swap13Hom = AlgHom.id ℝ _ := algHom_ext_3d 3 0 rfl
    (by rw [swap13Hom, cl3dLift_e₁, cl3dLift_e₃])
    (by rw [swap13Hom, cl3dLift_e₂, cl3dLift_e₂])
    (by rw [swap13Hom, cl3dLift_e₃, cl3dLift_e₁])
  AlgEquiv.ofAlgHom swap13Hom swap13Hom hid hid

/-- Sign-repaired algebra equivalence `Cl(3, 0) ≃ₐ[ℝ] Cl(1, 2)` mapping
`e₁ ↦ e₁₂`, `e₂ ↦ e₁₃`, `e₃ ↦ e₁` (`e₁₂ ↦ -e₂₃`, `e₁₃ ↦ -e₂`, `e₂₃ ↦ -e₃`, `I ↦ -I`). -/
noncomputable def cl30ToCl12Iso2Repaired :
    CliffordAlgebra (realCliffordForm 3 0) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 1 2) :=
  swap13.trans cl12ToCl30Iso1.symm
@[simp] theorem cl30ToCl12Iso2Repaired_e₁ : cl30ToCl12Iso2Repaired (e₁ 3 0 rfl) = e₁₂ 1 2 rfl := by
  change cl12ToCl30Iso1.symm (swap13Hom (e₁ 3 0 rfl)) = _
  rw [swap13Hom, cl3dLift_e₁, cl12ToCl30Iso1.symm_apply_eq, cl12ToCl30Iso1_e₁₂]
@[simp] theorem cl30ToCl12Iso2Repaired_e₂ : cl30ToCl12Iso2Repaired (e₂ 3 0 rfl) = e₁₃ 1 2 rfl := by
  change cl12ToCl30Iso1.symm (swap13Hom (e₂ 3 0 rfl)) = _
  rw [swap13Hom, cl3dLift_e₂, cl12ToCl30Iso1.symm_apply_eq, cl12ToCl30Iso1_e₁₃]
@[simp] theorem cl30ToCl12Iso2Repaired_e₃ : cl30ToCl12Iso2Repaired (e₃ 3 0 rfl) = e₁ 1 2 rfl := by
  change cl12ToCl30Iso1.symm (swap13Hom (e₃ 3 0 rfl)) = _
  rw [swap13Hom, cl3dLift_e₃, cl12ToCl30Iso1.symm_apply_eq, cl12ToCl30Iso1_e₁]
@[simp] theorem cl30ToCl12Iso2Repaired_e₁₂ :
    cl30ToCl12Iso2Repaired (e₁₂ 3 0 rfl) = -e₂₃ 1 2 rfl := by
  rw [e₁₂_def]; simp [e₁₂_mk 1 2, e₁₃_mk 1 2, e₂₃_mk 1 2, mkMV_mul 1 2 rfl, mkMV_neg 1 2 rfl,
    sigWeight_12.1]
@[simp] theorem cl30ToCl12Iso2Repaired_e₁₃ :
    cl30ToCl12Iso2Repaired (e₁₃ 3 0 rfl) = -e₂ 1 2 rfl := by
  rw [e₁₃_def]; simp [e₁₂_mk 1 2, e₁_mk 1 2, e₂_mk 1 2, mkMV_mul 1 2 rfl, mkMV_neg 1 2 rfl,
    sigWeight_12.1]
@[simp] theorem cl30ToCl12Iso2Repaired_e₂₃ :
    cl30ToCl12Iso2Repaired (e₂₃ 3 0 rfl) = -e₃ 1 2 rfl := by
  rw [e₂₃_def]; simp [e₁₃_mk 1 2, e₁_mk 1 2, e₃_mk 1 2, mkMV_mul 1 2 rfl, mkMV_neg 1 2 rfl,
    sigWeight_12.1]
@[simp] theorem cl30ToCl12Iso2Repaired_I :
    cl30ToCl12Iso2Repaired (pseudoscalarI 3 0 rfl) = -pseudoscalarI 1 2 rfl := by
  rw [pseudoscalarI_def, ← e₁₂_def]; simp [e₂₃_mk 1 2, e₁_mk 1 2, I_mk 1 2, mkMV_mul 1 2 rfl]

private lemma cl3d_exp {p₁ q₁ p₂ q₂ : ℕ}
    (e : CliffordAlgebra (realCliffordForm p₁ q₁) ≃ₐ[ℝ]
      CliffordAlgebra (realCliffordForm p₂ q₂))
    (x : CliffordAlgebra (realCliffordForm p₁ q₁)) :
    e (NormedSpace.exp x) = NormedSpace.exp (e x) :=
  let _ : NormedAlgebra ℚ (CliffordAlgebra (realCliffordForm p₂ q₂)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  map_exp_algHom e.toAlgHom x
theorem cl12ToCl30Iso1_exp (x : CliffordAlgebra (realCliffordForm 1 2)) :
    cl12ToCl30Iso1 (NormedSpace.exp x) = NormedSpace.exp (cl12ToCl30Iso1 x) := cl3d_exp _ x
theorem cl12ToCl30Iso1_symm_exp (x : CliffordAlgebra (realCliffordForm 3 0)) :
    cl12ToCl30Iso1.symm (NormedSpace.exp x) = NormedSpace.exp (cl12ToCl30Iso1.symm x) :=
  cl3d_exp _ x
theorem cl12ToCl30Iso2_exp (x : CliffordAlgebra (realCliffordForm 1 2)) :
    cl12ToCl30Iso2 (NormedSpace.exp x) = NormedSpace.exp (cl12ToCl30Iso2 x) := cl3d_exp _ x
theorem cl12ToCl30Iso2_symm_exp (x : CliffordAlgebra (realCliffordForm 3 0)) :
    cl12ToCl30Iso2.symm (NormedSpace.exp x) = NormedSpace.exp (cl12ToCl30Iso2.symm x) :=
  cl3d_exp _ x
theorem cl30ToCl12Iso2Repaired_exp (x : CliffordAlgebra (realCliffordForm 3 0)) :
    cl30ToCl12Iso2Repaired (NormedSpace.exp x) = NormedSpace.exp (cl30ToCl12Iso2Repaired x) :=
  cl3d_exp _ x
theorem cl30ToCl12Iso2Repaired_symm_exp (x : CliffordAlgebra (realCliffordForm 1 2)) :
    cl30ToCl12Iso2Repaired.symm (NormedSpace.exp x) =
      NormedSpace.exp (cl30ToCl12Iso2Repaired.symm x) := cl3d_exp _ x

/-! ### 3. Even-Subalgebra Generators and 4D Lift Helpers -/

private noncomputable def b4 (p q : ℕ) (hpq : p + q = 4) (i j : Fin 4) :
    even (realCliffordForm p q) :=
  (even.ι (realCliffordForm p q)).bilin
    (Pi.single (i.cast hpq.symm) 1) (Pi.single (j.cast hpq.symm) 1)
/-- Basis bivector `e_{(i+1)(j+1)}` in `Cl⁺(1, 3)`. -/
noncomputable def e13_ij (i j : Fin 4) : even (realCliffordForm 1 3) := b4 1 3 rfl i j
theorem e13_ij_def (i j : Fin 4) : e13_ij i j = (even.ι (realCliffordForm 1 3)).bilin
    (Pi.single i 1) (Pi.single j 1) := by unfold e13_ij b4; rfl
/-- Pseudoscalar `e₁₂₃₄ = e₁₂ e₃₄` in `Cl⁺(1, 3)`. -/
noncomputable def e13_1234 : even (realCliffordForm 1 3) := e13_ij 0 1 * e13_ij 2 3
theorem e13_1234_def : e13_1234 = e13_ij 0 1 * e13_ij 2 3 := by unfold e13_1234; rfl
/-- Basis bivector `e_{(i+1)(j+1)}` in `Cl⁺(3, 1)`. -/
noncomputable def e31_ij (i j : Fin 4) : even (realCliffordForm 3 1) := b4 3 1 rfl i j
theorem e31_ij_def (i j : Fin 4) : e31_ij i j = (even.ι (realCliffordForm 3 1)).bilin
    (Pi.single i 1) (Pi.single j 1) := by unfold e31_ij b4; rfl
/-- Pseudoscalar `e₁₂₃₄ = e₁₂ e₃₄` in `Cl⁺(3, 1)`. -/
noncomputable def e31_1234 : even (realCliffordForm 3 1) := e31_ij 0 1 * e31_ij 2 3
theorem e31_1234_def : e31_1234 = e31_ij 0 1 * e31_ij 2 3 := by unfold e31_1234; rfl

section
variable {p q : ℕ} (hpq : p + q = 4)
private noncomputable def bVec4 (i : Fin 4) : CliffordAlgebra (realCliffordForm p q) :=
  ι (realCliffordForm p q) (Pi.single (i.cast hpq.symm) 1)
private lemma bVec4_sq (i : Fin 4) : bVec4 hpq i * bVec4 hpq i =
    algebraMap ℝ _ (realCliffordWeight p q (i.cast hpq.symm)) := by
  rw [bVec4, ι_sq_scalar, realCliffordForm_apply_single, one_pow, mul_one]
private lemma bVec4_swap {i j : Fin 4} (hij : i ≠ j) :
    bVec4 hpq i * bVec4 hpq j = -(bVec4 hpq j * bVec4 hpq i) := by
  have hsum := ι_mul_ι_add_swap (Q := realCliffordForm p q)
    (Pi.single (i.cast hpq.symm) (1 : ℝ)) (Pi.single (j.cast hpq.symm) (1 : ℝ))
  rw [(isOrtho_realCliffordForm_single (p := p) (q := q)
    (fun h => hij (Fin.cast_injective _ h)) 1 1).polar_eq_zero, map_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum
private lemma even_ι_bilin_swap {i j : Fin 4} (hij : i ≠ j) :
    b4 p q hpq i j = -b4 p q hpq j i := Subtype.ext (bVec4_swap hpq hij)
private lemma even_algHom_ext_4d {f : even (realCliffordForm p q) →ₐ[ℝ] even (realCliffordForm p q)}
    (h : ∀ i j : Fin 4, i < j → f (b4 p q hpq i j) = b4 p q hpq i j) : f = AlgHom.id ℝ _ := by
  apply even.algHom_ext; apply EvenHom.ext
  refine (Pi.basisFun ℝ (Fin (p + q))).ext fun i => (Pi.basisFun ℝ (Fin (p + q))).ext fun j => ?_
  simp only [EvenHom.compr₂_bilin, LinearMap.compr₂_apply, AlgHom.toLinearMap_apply,
    Pi.basisFun_apply, AlgHom.id_apply]
  change f (b4 p q hpq (i.cast hpq) (j.cast hpq)) = b4 p q hpq (i.cast hpq) (j.cast hpq)
  rcases lt_trichotomy (i.cast hpq) (j.cast hpq) with hab | hab | hab
  · exact h _ _ hab
  · obtain rfl : i = j := Fin.cast_injective _ hab
    rw [b4, Fin.cast_cast, Fin.cast_eq_self, EvenHom.contract, AlgHom.commutes]
  · rw [even_ι_bilin_swap hpq hab.ne', map_neg, h _ _ hab]
end

private lemma ι30_vec (a b c : ℝ) :
    ι (realCliffordForm 3 0) ![a, b, c] = a • e₁ 3 0 rfl + b • e₂ 3 0 rfl + c • e₃ 3 0 rfl := by
  rw [show (![a, b, c] : Fin 3 → ℝ) = a • Pi.single 0 1 + b • Pi.single 1 1 + c • Pi.single 2 1 by
    ext k; fin_cases k <;> simp, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [e₁_def, e₂_def, e₃_def, basisVec_def]; rfl
private noncomputable def permVec3 {p q : ℕ} (hpq : p + q = 4) (i₁ i₂ i₃ : Fin 4) :
    (Fin (p + q) → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun m := ![m (i₁.cast hpq.symm), m (i₂.cast hpq.symm), m (i₃.cast hpq.symm)]
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl
private noncomputable def negCoord {p q : ℕ} (hpq : p + q = 4) (t : Fin 4) :
    (Fin (p + q) → ℝ) →ₗ[ℝ] ℝ where
  toFun m := -m (t.cast hpq.symm); map_add' _ _ := neg_add _ _
  map_smul' _ _ := by simp [smul_eq_mul]

private noncomputable def even4BasisVec (p q : ℕ) (hpq : p + q = 4) (t : Fin 4) (sgn : ℝ)
    (k : Fin 4) : even (realCliffordForm p q) := sgn • b4 p q hpq k t
private lemma even4BasisVec_mul {p q : ℕ} (hpq : p + q = 4) {t : Fin 4} {sgn : ℝ}
    (hsgn : sgn * sgn = 1) (htw : realCliffordWeight p q (t.cast hpq.symm) = -sgn)
    {a b : Fin 4} (hb : b ≠ t) :
    even4BasisVec p q hpq t sgn a * even4BasisVec p q hpq t sgn b = sgn • b4 p q hpq a b := by
  apply Subtype.ext
  change (sgn • (bVec4 hpq a * bVec4 hpq t)) * (sgn • (bVec4 hpq b * bVec4 hpq t)) =
    sgn • (bVec4 hpq a * bVec4 hpq b)
  rw [smul_mul_smul_comm, hsgn, one_smul, mul_assoc (bVec4 hpq a), ← mul_assoc (bVec4 hpq t),
    bVec4_swap hpq hb.symm, neg_mul, mul_neg, mul_assoc (bVec4 hpq b), bVec4_sq, htw, map_neg,
    mul_neg, mul_neg, neg_neg, ← mul_assoc, ← Algebra.commutes, ← Algebra.smul_def]

section
variable {p q : ℕ} (hpq : p + q = 4) (t : Fin 4) (sgn : ℝ) (hsgn : sgn * sgn = 1)
  (htw : realCliffordWeight p q (t.cast hpq.symm) = -sgn)
  (hkw : ∀ k : Fin 4, k ≠ t → realCliffordWeight p q (k.cast hpq.symm) = sgn)
  (i₁ i₂ i₃ : Fin 4) (hd : i₁ ≠ t ∧ i₂ ≠ t ∧ i₃ ≠ t ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃)
  (hexh : ∀ k : Fin 4, k = t ∨ k = i₁ ∨ k = i₂ ∨ k = i₃)

include htw hkw hd hexh in
private lemma form4_perm (m : Fin (p + q) → ℝ) : realCliffordForm p q m = sgn *
    (realCliffordForm 3 0 (permVec3 hpq i₁ i₂ i₃ m) - negCoord hpq t m * negCoord hpq t m) := by
  have hs := Fintype.sum_equiv (Fin.castOrderIso hpq.symm).toEquiv (fun k : Fin 4 =>
    realCliffordWeight p q (k.cast hpq.symm) * (m (k.cast hpq.symm) * m (k.cast hpq.symm)))
    (fun i : Fin (p + q) => realCliffordWeight p q i * (m i * m i)) (fun _ => rfl)
  rw [realCliffordForm_apply, realCliffordForm_apply, ← hs, Fin.sum_univ_three]
  change ∑ k ∈ (Finset.univ : Finset (Fin 4)), _ = _
  rw [show (Finset.univ : Finset (Fin 4)) = {t, i₁, i₂, i₃} by ext k; simpa [or_assoc] using hexh k,
    Finset.sum_insert (by simp [hd.1.symm, hd.2.1.symm, hd.2.2.1.symm]),
    Finset.sum_insert (by simp [hd.2.2.2.1, hd.2.2.2.2.1]), Finset.sum_pair hd.2.2.2.2.2,
    htw, hkw _ hd.1, hkw _ hd.2.1, hkw _ hd.2.2.1, realCliffordWeight_of_lt (by decide),
    realCliffordWeight_of_lt (by decide), realCliffordWeight_of_lt (by decide)]
  simp only [permVec3, negCoord, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

private noncomputable def even4PermHom :
    even (realCliffordForm p q) →ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  let π := permVec3 hpq i₁ i₂ i₃; let ρ := negCoord hpq t
  let f := sgn • ((Algebra.lmul ℝ (CliffordAlgebra (realCliffordForm 3 0))).toLinearMap.comp <|
      (ι (realCliffordForm 3 0)).comp π + (Algebra.linearMap ℝ _).comp ρ).compl₂
    ((ι (realCliffordForm 3 0)).comp π - (Algebra.linearMap ℝ _).comp ρ)
  have hf (m n) : f m n = sgn • ((ι _ (π m) + algebraMap ℝ _ (ρ m)) *
      (ι _ (π n) - algebraMap ℝ _ (ρ n))) := rfl
  have hmid (m) (s : ℝ) : (ι (realCliffordForm 3 0) (π m) + algebraMap ℝ _ s) *
      (ι (realCliffordForm 3 0) (π m) - algebraMap ℝ _ s) =
      algebraMap ℝ _ (realCliffordForm 3 0 (π m) - s * s) := by
    rw [mul_sub, add_mul, add_mul, Algebra.commutes, ι_sq_scalar, ← map_mul, map_sub]; abel
  have fp := form4_perm hpq t sgn htw hkw i₁ i₂ i₃ hd hexh
  even.lift (realCliffordForm p q)
    { bilin := f, contract := fun m => by rw [hf, hmid, Algebra.smul_def, ← map_mul, ← fp]
      contract_mid := fun m₁ m₂ m₃ => by
        have h' := hmid m₂ (-ρ m₂)
        simp only [map_neg, sub_neg_eq_add, neg_mul, mul_neg, neg_neg, ← sub_eq_add_neg] at h'
        rw [hf, hf, hf, smul_mul_smul_comm, hsgn, one_smul, mul_assoc, ← mul_assoc (_ - _), h',
          ← Algebra.smul_def, mul_smul_comm, fp, smul_smul, mul_comm _ sgn, ← mul_assoc sgn,
          hsgn, one_mul] }

private lemma even4PermHom_vec (j : Fin 3) :
    even4PermHom hpq t sgn hsgn htw hkw i₁ i₂ i₃ hd hexh
        (even4BasisVec p q hpq t sgn (![i₁, i₂, i₃] j)) = basisVec 3 0 rfl j := by
  rw [even4BasisVec, b4, map_smul, even4PermHom, even.lift_ι]
  change sgn • (sgn • ((ι (realCliffordForm 3 0) _ + algebraMap ℝ _ _) *
    (ι (realCliffordForm 3 0) _ - algebraMap ℝ _ _))) = _
  rw [smul_smul, hsgn, one_smul]
  fin_cases j <;> simp [permVec3, negCoord, ι30_vec, (Fin.cast_injective hpq.symm).eq_iff,
    e₁_def, e₂_def, e₃_def, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.1.symm,
    hd.2.2.2.2.1, hd.2.2.2.2.1.symm, hd.2.2.2.2.2, hd.2.2.2.2.2.symm]

private noncomputable def mkEven4PermIso :
    even (realCliffordForm p q) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  let f := even4PermHom hpq t sgn hsgn htw hkw i₁ i₂ i₃ hd hexh
  let v := even4BasisVec p q hpq t sgn
  have hsq {k : Fin 4} (hk : k ≠ t) : v k * v k = 1 := by
    rw [even4BasisVec_mul hpq hsgn htw hk]; apply Subtype.ext
    change sgn • (bVec4 hpq k * bVec4 hpq k) = 1
    rw [bVec4_sq, hkw k hk, Algebra.smul_def, ← map_mul, hsgn, map_one]
  have hac {a b : Fin 4} (ha : a ≠ t) (hb : b ≠ t) (hab : a ≠ b) : v b * v a = -(v a * v b) := by
    rw [even4BasisVec_mul hpq hsgn htw ha, even4BasisVec_mul hpq hsgn htw hb,
      even_ι_bilin_swap hpq hab.symm, smul_neg]
  let g := cl3dLift 3 0 rfl (v i₁) (v i₂) (v i₃)
    ⟨by rw [hsq hd.1, sigWeight_30.1, map_one], by rw [hsq hd.2.1, sigWeight_30.2.1, map_one],
     by rw [hsq hd.2.2.1, sigWeight_30.2.2, map_one],
     hac hd.1 hd.2.1 hd.2.2.2.1, hac hd.1 hd.2.2.1 hd.2.2.2.2.1, hac hd.2.1 hd.2.2.1 hd.2.2.2.2.2⟩
  have ha := even4PermHom_vec hpq t sgn hsgn htw hkw i₁ i₂ i₃ hd hexh
  have hb (j : Fin 3) : f (g (basisVec 3 0 rfl j)) = basisVec 3 0 rfl j := by
    dsimp only [g]; rw [cl3dLift_basis]; fin_cases j <;> [exact ha 0; exact ha 1; exact ha 2]
  AlgEquiv.ofAlgHom f g
    (algHom_ext_3d 3 0 rfl (e₁_def _ _ _ ▸ hb 0) (e₂_def _ _ _ ▸ hb 1) (e₃_def _ _ _ ▸ hb 2))
    (even_algHom_ext_4d hpq fun i j hij => by
      have hgf {k : Fin 4} (hk : k ≠ t) : g (f (v k)) = v k := by
        have h' (m : Fin 3) : g (f (v (![i₁, i₂, i₃] m))) = v (![i₁, i₂, i₃] m) := by
          rw [ha]; dsimp only [g]; rw [cl3dLift_basis m]; fin_cases m <;> rfl
        rcases hexh k with rfl | rfl | rfl | rfl <;>
          [exact absurd rfl hk; exact h' 0; exact h' 1; exact h' 2]
      have hv (k : Fin 4) : b4 p q hpq k t = sgn • v k := by
        dsimp only [v]; rw [even4BasisVec, smul_smul, hsgn, one_smul]
      rcases eq_or_ne i t with rfl | hit
      · rw [even_ι_bilin_swap hpq hij.ne, hv, map_neg, map_smul, AlgHom.comp_apply, hgf hij.ne']
      · rcases eq_or_ne j t with rfl | hjt
        · rw [hv, map_smul, AlgHom.comp_apply, hgf hit]
        · rw [show b4 p q hpq i j = sgn • (v i * v j) by
              rw [even4BasisVec_mul hpq hsgn htw hjt, smul_smul, hsgn, one_smul],
            map_smul, map_mul, AlgHom.comp_apply, AlgHom.comp_apply, hgf hit, hgf hjt])
private lemma mkEven4PermIso_apply (x : even (realCliffordForm p q)) :
    mkEven4PermIso hpq t sgn hsgn htw hkw i₁ i₂ i₃ hd hexh x =
      even4PermHom hpq t sgn hsgn htw hkw i₁ i₂ i₃ hd hexh x := rfl
end

/-! ### 4. Equivalences `Cl⁺(1, 3) ≃ₐ[ℝ] Cl(3, 0)` -/

private lemma cl13_w0 : realCliffordWeight 1 3 ((0 : Fin 4).cast rfl) = -(-1) := by
  rw [Fin.cast_refl, realCliffordWeight_of_lt (by decide), neg_neg]
private lemma cl13_wk (k : Fin 4) (hk : k ≠ 0) : realCliffordWeight 1 3 (k.cast rfl) = -1 :=
  realCliffordWeight_of_le (Nat.pos_of_ne_zero (fun h => hk (Fin.ext h)))
private lemma e13_ij_0_eq {k : Fin 4} (hk : k ≠ 0) :
    e13_ij 0 k = even4BasisVec 1 3 rfl 0 (-1) k := by
  apply Subtype.ext; change bVec4 rfl 0 * bVec4 rfl k = (-1 : ℝ) • (bVec4 rfl k * bVec4 rfl 0)
  rw [bVec4_swap rfl hk.symm, neg_one_smul]
private lemma e13_neg_mul_0 {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    e13_ij i j = -(e13_ij 0 i * e13_ij 0 j) := by
  rw [e13_ij_0_eq hi, e13_ij_0_eq hj,
    even4BasisVec_mul rfl (by norm_num) cl13_w0 hj, neg_one_smul, neg_neg]; rfl
private lemma cl13_vec (i₁ i₂ i₃ : Fin 4) {hd hexh} (j : Fin 3) :
    mkEven4PermIso rfl 0 (-1) (by norm_num) cl13_w0 cl13_wk i₁ i₂ i₃ hd hexh
      (e13_ij 0 (![i₁, i₂, i₃] j)) = basisVec 3 0 rfl j := by
  rw [mkEven4PermIso_apply, e13_ij_0_eq (by fin_cases j <;> simp [hd.1, hd.2.1, hd.2.2.1])]
  exact even4PermHom_vec rfl 0 (-1) (by norm_num) cl13_w0 cl13_wk i₁ i₂ i₃ hd hexh j

/-- Algebra equivalence `Cl⁺(1, 3) ≃ₐ[ℝ] Cl(3, 0)` mapping
`e₁₂ ↦ e₃`, `e₁₃ ↦ e₂`, `e₁₄ ↦ e₁`, `e₂₃ ↦ e₂₃`, `e₂₄ ↦ e₁₃`, `e₃₄ ↦ e₁₂`, `e₁₂₃₄ ↦ I`. -/
noncomputable def cl13EvenToCl30Iso2 :
    even (realCliffordForm 1 3) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  mkEven4PermIso rfl 0 (-1) (by norm_num) cl13_w0 cl13_wk 3 2 1 (by decide)
    (fun k => by fin_cases k <;> decide)
@[simp] theorem cl13EvenToCl30Iso2_e12 : cl13EvenToCl30Iso2 (e13_ij 0 1) = e₃ 3 0 rfl := by
  rw [cl13EvenToCl30Iso2, e₃_def]; exact cl13_vec 3 2 1 2
@[simp] theorem cl13EvenToCl30Iso2_e13 : cl13EvenToCl30Iso2 (e13_ij 0 2) = e₂ 3 0 rfl := by
  rw [cl13EvenToCl30Iso2, e₂_def]; exact cl13_vec 3 2 1 1
@[simp] theorem cl13EvenToCl30Iso2_e14 : cl13EvenToCl30Iso2 (e13_ij 0 3) = e₁ 3 0 rfl := by
  rw [cl13EvenToCl30Iso2, e₁_def]; exact cl13_vec 3 2 1 0
@[simp] theorem cl13EvenToCl30Iso2_e23 : cl13EvenToCl30Iso2 (e13_ij 1 2) = e₂₃ 3 0 rfl := by
  rw [e13_neg_mul_0 (by decide) (by decide)]; simp [e₃_mul_e₂ 3 0 rfl]
@[simp] theorem cl13EvenToCl30Iso2_e24 : cl13EvenToCl30Iso2 (e13_ij 1 3) = e₁₃ 3 0 rfl := by
  rw [e13_neg_mul_0 (by decide) (by decide)]; simp [e₃_mul_e₁ 3 0 rfl]
@[simp] theorem cl13EvenToCl30Iso2_e34 : cl13EvenToCl30Iso2 (e13_ij 2 3) = e₁₂ 3 0 rfl := by
  rw [e13_neg_mul_0 (by decide) (by decide)]; simp [e₂_mul_e₁ 3 0 rfl]
@[simp] theorem cl13EvenToCl30Iso2_e1234 :
    cl13EvenToCl30Iso2 e13_1234 = pseudoscalarI 3 0 rfl := by
  rw [e13_1234_def]; simp [e₃_mk 3 0, e₁₂_mk 3 0, I_mk 3 0, mkMV_mul 3 0 rfl]

/-- Sign-repaired algebra equivalence `Cl⁺(1, 3) ≃ₐ[ℝ] Cl(3, 0)` mapping
`e₁₂ ↦ e₁`, `e₁₃ ↦ e₂`, `e₁₄ ↦ e₃`, `e₂₃ ↦ -e₁₂`, `e₂₄ ↦ -e₁₃`, `e₃₄ ↦ -e₂₃`, `e₁₂₃₄ ↦ -I`. -/
noncomputable def cl13EvenToCl30Iso1Repaired :
    even (realCliffordForm 1 3) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  mkEven4PermIso rfl 0 (-1) (by norm_num) cl13_w0 cl13_wk 1 2 3 (by decide)
    (fun k => by fin_cases k <;> decide)
@[simp] theorem cl13EvenToCl30Iso1Repaired_e12 :
    cl13EvenToCl30Iso1Repaired (e13_ij 0 1) = e₁ 3 0 rfl := by
  rw [cl13EvenToCl30Iso1Repaired, e₁_def]; exact cl13_vec 1 2 3 0
@[simp] theorem cl13EvenToCl30Iso1Repaired_e13 :
    cl13EvenToCl30Iso1Repaired (e13_ij 0 2) = e₂ 3 0 rfl := by
  rw [cl13EvenToCl30Iso1Repaired, e₂_def]; exact cl13_vec 1 2 3 1
@[simp] theorem cl13EvenToCl30Iso1Repaired_e14 :
    cl13EvenToCl30Iso1Repaired (e13_ij 0 3) = e₃ 3 0 rfl := by
  rw [cl13EvenToCl30Iso1Repaired, e₃_def]; exact cl13_vec 1 2 3 2
@[simp] theorem cl13EvenToCl30Iso1Repaired_e23 :
    cl13EvenToCl30Iso1Repaired (e13_ij 1 2) = -e₁₂ 3 0 rfl := by
  rw [e13_neg_mul_0 (by decide) (by decide)]; simp [e₁₂_def]
@[simp] theorem cl13EvenToCl30Iso1Repaired_e24 :
    cl13EvenToCl30Iso1Repaired (e13_ij 1 3) = -e₁₃ 3 0 rfl := by
  rw [e13_neg_mul_0 (by decide) (by decide)]; simp [e₁₃_def]
@[simp] theorem cl13EvenToCl30Iso1Repaired_e34 :
    cl13EvenToCl30Iso1Repaired (e13_ij 2 3) = -e₂₃ 3 0 rfl := by
  rw [e13_neg_mul_0 (by decide) (by decide)]; simp [e₂₃_def]
@[simp] theorem cl13EvenToCl30Iso1Repaired_e1234 :
    cl13EvenToCl30Iso1Repaired e13_1234 = -pseudoscalarI 3 0 rfl := by
  rw [e13_1234_def]; simp [e₁_mk 3 0, e₂₃_mk 3 0, I_mk 3 0, mkMV_mul 3 0 rfl]

/-! ### 5. Equivalences `Cl⁺(3, 1) ≃ₐ[ℝ] Cl(3, 0)` -/

private lemma cl31_w3 : realCliffordWeight 3 1 ((3 : Fin 4).cast rfl) = -1 := by
  rw [Fin.cast_refl, realCliffordWeight_of_le (by decide)]
private lemma cl31_wk (k : Fin 4) (hk : k ≠ 3) : realCliffordWeight 3 1 (k.cast rfl) = 1 :=
  realCliffordWeight_of_lt (by change k.val < 3; have : k.val ≠ 3 := fun h => hk (Fin.ext h); omega)
private lemma e31_ij_3_eq (k : Fin 4) : e31_ij k 3 = even4BasisVec 3 1 rfl 3 1 k := by
  rw [e31_ij_def, even4BasisVec, one_smul]; rfl
private lemma e31_mul_3 {i j : Fin 4} (hj : j ≠ 3) : e31_ij i 3 * e31_ij j 3 = e31_ij i j := by
  rw [e31_ij_3_eq, e31_ij_3_eq, even4BasisVec_mul rfl (by norm_num) cl31_w3 hj, one_smul]; rfl
private lemma cl31_vec (i₁ i₂ i₃ : Fin 4) {hd hexh} (j : Fin 3) :
    mkEven4PermIso rfl 3 1 (by norm_num) cl31_w3 cl31_wk i₁ i₂ i₃ hd hexh
      (e31_ij (![i₁, i₂, i₃] j) 3) = basisVec 3 0 rfl j := by
  rw [mkEven4PermIso_apply, e31_ij_3_eq]
  exact even4PermHom_vec rfl 3 1 (by norm_num) cl31_w3 cl31_wk i₁ i₂ i₃ hd hexh j

/-- First algebra equivalence `Cl⁺(3, 1) ≃ₐ[ℝ] Cl(3, 0)` mapping
`e₁₄ ↦ e₁`, `e₂₄ ↦ e₂`, `e₃₄ ↦ e₃`, `e₁₂ ↦ e₁₂`, `e₁₃ ↦ e₁₃`, `e₂₃ ↦ e₂₃`, `e₁₂₃₄ ↦ I`. -/
noncomputable def cl31EvenToCl30Iso1 :
    even (realCliffordForm 3 1) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  mkEven4PermIso rfl 3 1 (by norm_num) cl31_w3 cl31_wk 0 1 2 (by decide)
    (fun k => by fin_cases k <;> decide)
@[simp] theorem cl31EvenToCl30Iso1_e14 : cl31EvenToCl30Iso1 (e31_ij 0 3) = e₁ 3 0 rfl := by
  rw [cl31EvenToCl30Iso1, e₁_def]; exact cl31_vec 0 1 2 0
@[simp] theorem cl31EvenToCl30Iso1_e24 : cl31EvenToCl30Iso1 (e31_ij 1 3) = e₂ 3 0 rfl := by
  rw [cl31EvenToCl30Iso1, e₂_def]; exact cl31_vec 0 1 2 1
@[simp] theorem cl31EvenToCl30Iso1_e34 : cl31EvenToCl30Iso1 (e31_ij 2 3) = e₃ 3 0 rfl := by
  rw [cl31EvenToCl30Iso1, e₃_def]; exact cl31_vec 0 1 2 2
@[simp] theorem cl31EvenToCl30Iso1_e12 : cl31EvenToCl30Iso1 (e31_ij 0 1) = e₁₂ 3 0 rfl := by
  rw [← e31_mul_3 (by decide : (1 : Fin 4) ≠ 3)]; simp [e₁₂_def]
@[simp] theorem cl31EvenToCl30Iso1_e13 : cl31EvenToCl30Iso1 (e31_ij 0 2) = e₁₃ 3 0 rfl := by
  rw [← e31_mul_3 (by decide : (2 : Fin 4) ≠ 3)]; simp [e₁₃_def]
@[simp] theorem cl31EvenToCl30Iso1_e23 : cl31EvenToCl30Iso1 (e31_ij 1 2) = e₂₃ 3 0 rfl := by
  rw [← e31_mul_3 (by decide : (2 : Fin 4) ≠ 3)]; simp [e₂₃_def]
@[simp] theorem cl31EvenToCl30Iso1_e1234 :
    cl31EvenToCl30Iso1 e31_1234 = pseudoscalarI 3 0 rfl := by
  rw [e31_1234_def]; simp [e₁₂_mk 3 0, e₃_mk 3 0, I_mk 3 0, mkMV_mul 3 0 rfl]

/-- Sign-repaired algebra equivalence `Cl⁺(3, 1) ≃ₐ[ℝ] Cl(3, 0)` mapping
`e₁₄ ↦ e₃`, `e₂₄ ↦ e₂`, `e₃₄ ↦ e₁`, `e₁₂ ↦ -e₂₃`, `e₁₃ ↦ -e₁₃`, `e₂₃ ↦ -e₁₂`, `e₁₂₃₄ ↦ -I`. -/
noncomputable def cl31EvenToCl30Iso2Repaired :
    even (realCliffordForm 3 1) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  mkEven4PermIso rfl 3 1 (by norm_num) cl31_w3 cl31_wk 2 1 0 (by decide)
    (fun k => by fin_cases k <;> decide)
@[simp] theorem cl31EvenToCl30Iso2Repaired_e14 :
    cl31EvenToCl30Iso2Repaired (e31_ij 0 3) = e₃ 3 0 rfl := by
  rw [cl31EvenToCl30Iso2Repaired, e₃_def]; exact cl31_vec 2 1 0 2
@[simp] theorem cl31EvenToCl30Iso2Repaired_e24 :
    cl31EvenToCl30Iso2Repaired (e31_ij 1 3) = e₂ 3 0 rfl := by
  rw [cl31EvenToCl30Iso2Repaired, e₂_def]; exact cl31_vec 2 1 0 1
@[simp] theorem cl31EvenToCl30Iso2Repaired_e34 :
    cl31EvenToCl30Iso2Repaired (e31_ij 2 3) = e₁ 3 0 rfl := by
  rw [cl31EvenToCl30Iso2Repaired, e₁_def]; exact cl31_vec 2 1 0 0
@[simp] theorem cl31EvenToCl30Iso2Repaired_e12 :
    cl31EvenToCl30Iso2Repaired (e31_ij 0 1) = -e₂₃ 3 0 rfl := by
  rw [← e31_mul_3 (by decide : (1 : Fin 4) ≠ 3)]; simp [e₃_mul_e₂ 3 0 rfl]
@[simp] theorem cl31EvenToCl30Iso2Repaired_e13 :
    cl31EvenToCl30Iso2Repaired (e31_ij 0 2) = -e₁₃ 3 0 rfl := by
  rw [← e31_mul_3 (by decide : (2 : Fin 4) ≠ 3)]; simp [e₃_mul_e₁ 3 0 rfl]
@[simp] theorem cl31EvenToCl30Iso2Repaired_e23 :
    cl31EvenToCl30Iso2Repaired (e31_ij 1 2) = -e₁₂ 3 0 rfl := by
  rw [← e31_mul_3 (by decide : (2 : Fin 4) ≠ 3)]; simp [e₂_mul_e₁ 3 0 rfl]
@[simp] theorem cl31EvenToCl30Iso2Repaired_e1234 :
    cl31EvenToCl30Iso2Repaired e31_1234 = -pseudoscalarI 3 0 rfl := by
  rw [e31_1234_def]; simp [e₂₃_mk 3 0, e₁_mk 3 0, I_mk 3 0, mkMV_mul 3 0 rfl]

/-! ### 6. `NormedSpace.exp` Compatibility for `Cl⁺(1, 3)` and `Cl⁺(3, 1)` -/

private lemma even_val_symm_exp {p q : ℕ}
    (φ : even (realCliffordForm p q) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0))
    (x : CliffordAlgebra (realCliffordForm 3 0)) :
    (φ.symm (NormedSpace.exp x) : CliffordAlgebra (realCliffordForm p q)) =
      NormedSpace.exp (φ.symm x : CliffordAlgebra (realCliffordForm p q)) :=
  let _ : NormedAlgebra ℚ (CliffordAlgebra (realCliffordForm p q)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  map_exp_algHom ((even (realCliffordForm p q)).val.comp φ.symm.toAlgHom) x
private lemma even_exp_coe {p q : ℕ}
    (φ : even (realCliffordForm p q) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0))
    (y : even (realCliffordForm p q)) :
    NormedSpace.exp (y : CliffordAlgebra (realCliffordForm p q)) =
      (φ.symm (NormedSpace.exp (φ y)) : CliffordAlgebra (realCliffordForm p q)) := by
  simpa using (even_val_symm_exp φ (φ y)).symm
theorem cl13EvenToCl30Iso2_symm_exp (x : CliffordAlgebra (realCliffordForm 3 0)) :
    (cl13EvenToCl30Iso2.symm (NormedSpace.exp x) : CliffordAlgebra (realCliffordForm 1 3)) =
      NormedSpace.exp ↑(cl13EvenToCl30Iso2.symm x) := even_val_symm_exp _ x
theorem exp_coe_cl13EvenToCl30Iso2 (y : even (realCliffordForm 1 3)) :
    NormedSpace.exp (y : CliffordAlgebra (realCliffordForm 1 3)) =
      ↑(cl13EvenToCl30Iso2.symm (NormedSpace.exp (cl13EvenToCl30Iso2 y))) := even_exp_coe _ y
theorem cl13EvenToCl30Iso1Repaired_symm_exp (x : CliffordAlgebra (realCliffordForm 3 0)) :
    (cl13EvenToCl30Iso1Repaired.symm (NormedSpace.exp x) :
        CliffordAlgebra (realCliffordForm 1 3)) =
      NormedSpace.exp ↑(cl13EvenToCl30Iso1Repaired.symm x) := even_val_symm_exp _ x
theorem exp_coe_cl13EvenToCl30Iso1Repaired (y : even (realCliffordForm 1 3)) :
    NormedSpace.exp (y : CliffordAlgebra (realCliffordForm 1 3)) =
      ↑(cl13EvenToCl30Iso1Repaired.symm (NormedSpace.exp (cl13EvenToCl30Iso1Repaired y))) :=
  even_exp_coe _ y
theorem cl31EvenToCl30Iso1_symm_exp (x : CliffordAlgebra (realCliffordForm 3 0)) :
    (cl31EvenToCl30Iso1.symm (NormedSpace.exp x) : CliffordAlgebra (realCliffordForm 3 1)) =
      NormedSpace.exp ↑(cl31EvenToCl30Iso1.symm x) := even_val_symm_exp _ x
theorem exp_coe_cl31EvenToCl30Iso1 (y : even (realCliffordForm 3 1)) :
    NormedSpace.exp (y : CliffordAlgebra (realCliffordForm 3 1)) =
      ↑(cl31EvenToCl30Iso1.symm (NormedSpace.exp (cl31EvenToCl30Iso1 y))) := even_exp_coe _ y
theorem cl31EvenToCl30Iso2Repaired_symm_exp (x : CliffordAlgebra (realCliffordForm 3 0)) :
    (cl31EvenToCl30Iso2Repaired.symm (NormedSpace.exp x) :
        CliffordAlgebra (realCliffordForm 3 1)) =
      NormedSpace.exp ↑(cl31EvenToCl30Iso2Repaired.symm x) := even_val_symm_exp _ x
theorem exp_coe_cl31EvenToCl30Iso2Repaired (y : even (realCliffordForm 3 1)) :
    NormedSpace.exp (y : CliffordAlgebra (realCliffordForm 3 1)) =
      ↑(cl31EvenToCl30Iso2Repaired.symm (NormedSpace.exp (cl31EvenToCl30Iso2Repaired y))) :=
  even_exp_coe _ y

end Papers.arxiv_2104_01905
