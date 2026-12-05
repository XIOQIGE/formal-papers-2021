module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel D. Bustamante, Pauline Mellon, M.
   Victoria Velasco, "Determining when an algebra is an evolution algebra", arXiv:2102.04493
   (v1), https://arxiv.org/abs/2102.04493, DOI: https://doi.org/10.3390/math8081349. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04493.Characterization

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3 Examples: Baric, Annihilator-Quotient, and Mendelian Algebras

Formalization of Section 3 (L805–1140) of Bustamante, Mellon, and Velasco (`arXiv:2102.04493v1`),
verified under standard Lean axioms:

- **Example `` (L805–856)**: `Alg1`, `alg1Weight`, `alg1_isBaric`, `alg1CongrMat`,
  `alg1_isEvolutionAlgebra`, `alg1NaturalBasis`, `alg1_isNaturalBasis_naturalBasis`.
- **Remark `` (L858–882)**: `nota2Block_not_commute`, `alg1MStruct_complex_sdc`,
  `nota2MStruct_not_sdc`, `AlgNota2`, `algNota2_annihilator`, `algNota2_not_isEvolutionAlgebra`,
  `algNota2AnnihilatorQuotientEquiv`, `algNota2_annihilatorQuotient_isEvolutionAlgebra`,
  `exists_not_isEvolutionAlgebra_annihilatorQuotient_isEvolutionAlgebra`.
- **Example `` (L884–948)**: `MendelianAlg`, `mendelian_isBaric`,
  `mendelianMStruct_zero_inv`, `mendelianMStruct_zero_inv_mul_one`,
  `mendelian_quot_hasEigenvalue_iff`, `mendelian_quot_finrank_eigenspace`,
  `mendelian_quot_not_isDiagonalizable`, `mendelian_complex_not_isEvolutionAlgebra`,
  `mendelian_real_not_isEvolutionAlgebra`.
- **Example `` (L952–1102)**: `DeformedMendelianAlg`, `deformedMendelian_isBaric`,
  `deformedMendelianCongrMat_sim`, `deformedMendelianCongrMat_congr_zero`,
  `deformedMendelianCongrMat_congr_one`, `deformedMendelianNaturalBasis`,
  `deformedMendelian_complex_isEvolutionAlgebra_iff`,
  `deformedMendelian_real_isEvolutionAlgebra_iff`.
- **Unlabelled 3D Example (L1104–1140)**: `DeformedMendelian3DAlg`,
  `deformedMendelian3D_annihilator`, `deformedMendelian3DCongrMat_congr_isDiag`,
  `deformedMendelian3D_isEvolutionAlgebra_of_ne_zero`,
  `deformedMendelian3DZeroAnnihilatorQuotientEquiv`,
  `deformedMendelian3D_real_isEvolutionAlgebra_iff`,
  `deformedMendelian3D_complex_isEvolutionAlgebra_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_04493

open Matrix PaperLib

/-! ### Private algebraic helpers -/

private lemma stdBasis_mul_toFun {ι K : Type*} [Fintype ι] [CommRing K]
    {M : ι → Matrix ι ι K} {hM : ∀ k, (M k).IsSymm} (i j k : ι) :
    (AlgOfSymmMStruct.stdBasis M hM i * AlgOfSymmMStruct.stdBasis M hM j).toFun k = M k i j := by
  rw [← AlgOfSymmMStruct.stdBasis_repr_apply, ← mStructMatrix_apply,
    AlgOfSymmMStruct.mStructMatrix_stdBasis]

private lemma isUnit_det_of_mul_eq_one {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    {A B : Matrix n n K} (hAB : A * B = 1) (hBA : B * A = 1) : IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det A).mp ⟨⟨A, B, hAB, hBA⟩, rfl⟩

private lemma inv_eq_of_mul_eq_one {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    {A B : Matrix n n K} (hAB : A * B = 1) (hBA : B * A = 1) : A⁻¹ = B := by
  have hdet := isUnit_det_of_mul_eq_one hAB hBA
  calc A⁻¹ = (B * A) * A⁻¹ := by rw [hBA, Matrix.one_mul]
    _ = B * (A * A⁻¹) := Matrix.mul_assoc B A A⁻¹
    _ = B := by rw [Matrix.mul_nonsing_inv A hdet, Matrix.mul_one]

private lemma span_last_eq_span_ge_two {K A : Type*} [CommRing K] [AddCommGroup A] [Module K A]
    (b : Module.Basis (Fin 3) K A) :
    Submodule.span K ({b 2} : Set A) = Submodule.span K {x | ∃ i : Fin 3, 2 ≤ i.1 ∧ b i = x} := by
  congr 1; ext x; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨2, le_rfl, h.symm⟩, fun ⟨i, hi, hx⟩ ↦ ?_⟩
  fin_cases i
  · simp at hi
  · simp at hi
  · exact hx.symm

private lemma annihilator_eq_span_last_of_padZeroBlock {K : Type*} [Field K]
    {M3 : Fin 3 → Matrix (Fin 3) (Fin 3) K} {hM : ∀ k, (M3 k).IsSymm}
    {Mtilde : Fin 3 → Matrix (Fin 2) (Fin 2) K}
    (hblock : ∀ k, M3 k = Matrix.padZeroBlock (by decide : 2 ≤ 3) (Mtilde k))
    (hdet : IsUnit (Mtilde 0).det) :
    NonAssocAlgebra.annihilator K (AlgOfSymmMStruct M3 hM) =
      Submodule.span K ({AlgOfSymmMStruct.stdBasis M3 hM 2} : Set (AlgOfSymmMStruct M3 hM)) := by
  let b := AlgOfSymmMStruct.stdBasis M3 hM
  ext x; rw [mem_annihilator_iff_mem_iInf_ker b x, Submodule.mem_iInf, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ k ↦ ?_⟩
  · have h0 : M3 0 *ᵥ x.toFun = 0 := by
      simpa [b, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        AlgOfSymmMStruct.mStructMatrix_stdBasis, AlgOfSymmMStruct.stdBasis_repr_apply] using hx 0
    let v : Fin 2 → K := fun i ↦ x.toFun (Fin.castLE (by decide : 2 ≤ 3) i)
    have hv : Mtilde 0 *ᵥ v = 0 := by
      ext i; have h0i := congrFun h0 (Fin.castLE (by decide : 2 ≤ 3) i)
      fin_cases i <;> simpa [hblock 0, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_two, Matrix.padZeroBlock_apply] using h0i
    have hv0 : v = 0 := by
      have hmul := congrArg ((Mtilde 0)⁻¹ *ᵥ ·) hv
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
    refine ⟨x.toFun 2, ?_⟩; ext k; fin_cases k
    · simpa [b, v] using (congrFun hv0 0).symm
    · simpa [b, v] using (congrFun hv0 1).symm
    · simp
  · subst hc; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      AlgOfSymmMStruct.mStructMatrix_stdBasis, hblock k]
    ext i; fin_cases i <;>
      simp [b, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.padZeroBlock_apply]

private lemma annihilator_ne_bot_of_eq_span_basis {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] (b : Module.Basis (Fin 3) K A)
    (hAnn : NonAssocAlgebra.annihilator K A = Submodule.span K {b 2}) :
    NonAssocAlgebra.annihilator K A ≠ ⊥ := fun hbot ↦ by
  rw [hAnn] at hbot
  have hmem : b 2 ∈ (⊥ : Submodule K A) := hbot ▸ Submodule.subset_span (Set.mem_singleton (b 2))
  rw [Submodule.mem_bot] at hmem; exact b.ne_zero 2 hmem

private noncomputable def padZeroBlockAnnihilatorQuotientEquiv {K : Type*} [Field K]
    {M3 : Fin 3 → Matrix (Fin 3) (Fin 3) K} {hM3 : ∀ k, (M3 k).IsSymm}
    {Mtilde : Fin 3 → Matrix (Fin 2) (Fin 2) K}
    {M2 : Fin 2 → Matrix (Fin 2) (Fin 2) K} {hM2 : ∀ k, (M2 k).IsSymm}
    (hblock : ∀ k, M3 k = Matrix.padZeroBlock (by decide : 2 ≤ 3) (Mtilde k))
    (hagree : ∀ k : Fin 2, Mtilde (Fin.castLE (by decide : 2 ≤ 3) k) = M2 k)
    (hdet : IsUnit (Mtilde 0).det) :
    AnnihilatorQuotient K (AlgOfSymmMStruct M3 hM3) ≃ₙₐ[K] AlgOfSymmMStruct M2 hM2 := by
  let Ann := NonAssocAlgebra.annihilator K (AlgOfSymmMStruct M3 hM3)
  let hAnnI := annihilator_isTwoSidedIdealSubmodule K (AlgOfSymmMStruct M3 hM3)
  have hAnn : Ann = Submodule.span K {AlgOfSymmMStruct.stdBasis M3 hM3 2} :=
    annihilator_eq_span_last_of_padZeroBlock hblock hdet
  let φ : AlgOfSymmMStruct M3 hM3 →ₙₐ[K] AlgOfSymmMStruct M2 hM2 :=
    { toFun := fun x ↦ ⟨fun i ↦ x.toFun (Fin.castLE (by decide : 2 ≤ 3) i)⟩
      map_zero' := by ext i; rfl
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl
      map_mul' := fun x y ↦ by
        ext i; change x.toFun ⬝ᵥ (M3 (Fin.castLE (by decide : 2 ≤ 3) i) *ᵥ y.toFun) =
          (fun a ↦ x.toFun (Fin.castLE (by decide : 2 ≤ 3) a)) ⬝ᵥ
            (M2 i *ᵥ fun b ↦ y.toFun (Fin.castLE (by decide : 2 ≤ 3) b))
        rw [hblock, ← hagree i]; fin_cases i <;>
          simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two,
            Matrix.padZeroBlock_apply] }
  have hker : ∀ x : AlgOfSymmMStruct M3 hM3, φ x = 0 ↔ x ∈ Ann := fun x ↦ by
    rw [hAnn, Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ⟨x.toFun 2, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    · ext k; fin_cases k
      · simpa [φ] using (congrArg (fun z : AlgOfSymmMStruct M2 hM2 ↦ z.toFun 0) hx).symm
      · simpa [φ] using (congrArg (fun z : AlgOfSymmMStruct M2 hM2 ↦ z.toFun 1) hx).symm
      · simp
    · subst hc; ext i; fin_cases i <;> simp [φ]
  let toFun : AnnihilatorQuotient K (AlgOfSymmMStruct M3 hM3) → AlgOfSymmMStruct M2 hM2 :=
    fun q ↦ Quotient.liftOn' q.toQuot φ fun a b hab ↦ by
      rw [Submodule.quotientRel_def] at hab
      have h0 : φ (a - b) = 0 := (hker (a - b)).mpr hab
      rwa [map_sub, sub_eq_zero] at h0
  have htoFun : ∀ a, toFun (IdealQuotient.mk Ann hAnnI a) = φ a := fun a ↦ by
    change Quotient.liftOn' (IdealQuotient.mk Ann hAnnI a).toQuot φ _ = φ a
    rw [IdealQuotient.mk_toQuot]; rfl
  refine
    { toFun := toFun
      invFun := fun y ↦ IdealQuotient.mk Ann hAnnI ⟨![y.toFun 0, y.toFun 1, 0]⟩
      left_inv := fun q ↦ by
        rcases IdealQuotient.mk_surjective Ann hAnnI q with ⟨a, rfl⟩
        rw [htoFun, IdealQuotient.mk_eq_mk_iff, ← hker, map_sub, sub_eq_zero]
        ext i; fin_cases i <;> rfl
      right_inv := fun y ↦ by rw [htoFun]; ext i; fin_cases i <;> rfl
      map_add' := fun q₁ q₂ ↦ by
        rcases IdealQuotient.mk_surjective Ann hAnnI q₁ with ⟨a, rfl⟩
        rcases IdealQuotient.mk_surjective Ann hAnnI q₂ with ⟨b, rfl⟩
        rw [← map_add (IdealQuotient.mk Ann hAnnI), htoFun, htoFun, htoFun, map_add]
      map_mul' := fun q₁ q₂ ↦ by
        rcases IdealQuotient.mk_surjective Ann hAnnI q₁ with ⟨a, rfl⟩
        rcases IdealQuotient.mk_surjective Ann hAnnI q₂ with ⟨b, rfl⟩
        rw [← map_mul (IdealQuotient.mk Ann hAnnI), htoFun, htoFun, htoFun, map_mul]
      map_smul' := fun r q ↦ by
        rcases IdealQuotient.mk_surjective Ann hAnnI q with ⟨a, rfl⟩
        rw [← map_smul (IdealQuotient.mk Ann hAnnI), htoFun, htoFun, map_smul] }

/-! ### 1. Example `` (two-dimensional baric evolution algebra) -/

section ExampleAlg1
variable (K : Type*)

section CommRingAlg1
variable [CommRing K]

/-- The m-structure matrices of Example ``: `M₁ = I₂`, `M₂ = !![0, 1; 1, 0]`. -/
def alg1MStruct : Fin 2 → Matrix (Fin 2) (Fin 2) K
  | 0 => !![1, 0; 0, 1] | 1 => !![0, 1; 1, 0]
theorem alg1MStruct_def :
    alg1MStruct K = fun k : Fin 2 ↦ match k with
      | 0 => !![1, 0; 0, 1] | 1 => !![0, 1; 1, 0] := (rfl)
@[simp] theorem alg1MStruct_zero : alg1MStruct K 0 = !![1, 0; 0, 1] := (rfl)
@[simp] theorem alg1MStruct_one : alg1MStruct K 1 = !![0, 1; 1, 0] := (rfl)
/-- The m-structure matrices of Example `` are symmetric. -/
theorem alg1MStruct_isSymm (k : Fin 2) : (alg1MStruct K k).IsSymm := by
  fin_cases k <;> apply Matrix.IsSymm.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The two-dimensional baric algebra `A` of Example ``. -/
abbrev Alg1 := AlgOfSymmMStruct (alg1MStruct K) (alg1MStruct_isSymm K)
/-- Standard basis `{e₁, e₂}` of `Alg1 K`. -/
noncomputable abbrev alg1Basis : Module.Basis (Fin 2) K (Alg1 K) :=
  AlgOfSymmMStruct.stdBasis (alg1MStruct K) (alg1MStruct_isSymm K)

/-- Multiplication table of `Alg1 K`: `e₁^2 = e₁`. -/
theorem alg1_mul_zero_zero : alg1Basis K 0 * alg1Basis K 0 = alg1Basis K 0 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp
/-- Multiplication table of `Alg1 K`: `e₁ * e₂ = e₂`. -/
theorem alg1_mul_zero_one : alg1Basis K 0 * alg1Basis K 1 = alg1Basis K 1 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp
/-- Multiplication table of `Alg1 K`: `e₂ * e₁ = e₂`. -/
theorem alg1_mul_one_zero : alg1Basis K 1 * alg1Basis K 0 = alg1Basis K 1 := by
  rw [mul_comm]; exact alg1_mul_zero_one K
/-- Multiplication table of `Alg1 K`: `e₂^2 = e₁`. -/
theorem alg1_mul_one_one : alg1Basis K 1 * alg1Basis K 1 = alg1Basis K 0 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp

/-- Explicit weight homomorphism `ξ(α e₁ + β e₂) = α + β` for Example ``. -/
def alg1Weight : Alg1 K →ₙₐ[K] K where
  toFun x := x.toFun 0 + x.toFun 1
  map_zero' := by simp
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring
  map_mul' _ _ := by
    simp only [AlgOfSymmMStruct.mul_toFun, alg1MStruct_zero, alg1MStruct_one, dotProduct,
      Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
@[simp] theorem alg1Weight_apply (x : Alg1 K) : alg1Weight K x = x.toFun 0 + x.toFun 1 := (rfl)
/-- The algebra of Example `` is baric. -/
theorem alg1_isBaric [Nontrivial K] : IsBaric K (Alg1 K) := by
  rw [isBaric_iff]; refine ⟨alg1Weight K, fun h0 ↦ ?_⟩
  have h1 := congrArg (fun f : Alg1 K →ₙₐ[K] K ↦ f (alg1Basis K 0)) h0; simp at h1

/-- The explicit congruence matrix `P = !![1, 1; 1, -1]` of Example ``. -/
def alg1CongrMat : Matrix (Fin 2) (Fin 2) K := !![1, 1; 1, -1]
theorem alg1CongrMat_def : alg1CongrMat K = !![1, 1; 1, -1] := (rfl)
/-- Determinant of `P` in Example ``: `det P = -2`. -/
theorem alg1CongrMat_det : (alg1CongrMat K).det = -2 := by
  rw [alg1CongrMat_def, Matrix.det_fin_two]; simp; ring
/-- First congruence identity in Example ``: `Pᵀ M₁ P = !![2, 0; 0, 2]`. -/
theorem alg1CongrMat_congr_zero :
    (alg1CongrMat K)ᵀ * alg1MStruct K 0 * alg1CongrMat K = !![2, 0; 0, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [alg1CongrMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
/-- Second congruence identity in Example ``: `Pᵀ M₂ P = !![2, 0; 0, -2]`. -/
theorem alg1CongrMat_congr_one :
    (alg1CongrMat K)ᵀ * alg1MStruct K 1 * alg1CongrMat K = !![2, 0; 0, -2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [alg1CongrMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
end CommRingAlg1

section FieldAlg1
variable [Field K] [Invertible (2 : K)]

/-- **Example ``**: over any field with `2` invertible, `Alg1 K` is an evolution
algebra (via Theorem ``). -/
theorem alg1_isEvolutionAlgebra : EvolutionAlgebra.IsEvolutionAlgebra K (Alg1 K) := by
  rw [isEvolutionAlgebra_iff_sdc (alg1Basis K),
    Matrix.isSimultaneouslyDiagonalizableByCongruence_iff]
  have h2 : (2 : K) ≠ 0 := fun h ↦ by have := mul_invOf_self (2 : K); simp [h] at this
  let Pinv : Matrix (Fin 2) (Fin 2) K := ⅟(2 : K) • alg1CongrMat K
  have hmul : alg1CongrMat K * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pinv, alg1CongrMat, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h2] <;> ring
  have hmul' : Pinv * alg1CongrMat K = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pinv, alg1CongrMat, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h2] <;> ring
  refine ⟨⟨alg1CongrMat K, Pinv, hmul, hmul'⟩, fun k ↦ if k = 0 then ![2, 2] else ![2, -2],
    fun k ↦ ?_⟩
  rw [mStructMatrices_apply, AlgOfSymmMStruct.mStructMatrix_stdBasis]
  fin_cases k
  · change (alg1CongrMat K)ᵀ * alg1MStruct K 0 * alg1CongrMat K = Matrix.diagonal ![2, 2]
    rw [alg1CongrMat_congr_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · change (alg1CongrMat K)ᵀ * alg1MStruct K 1 * alg1CongrMat K = Matrix.diagonal ![2, -2]
    rw [alg1CongrMat_congr_one]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit natural basis `ẽ₁ = e₁ - e₂`, `ẽ₂ = e₁ + e₂` of `Alg1 K`. -/
noncomputable def alg1NaturalBasis : Module.Basis (Fin 2) K (Alg1 K) :=
  have h2 : (2 : K) ≠ 0 := fun h ↦ by have := mul_invOf_self (2 : K); simp [h] at this
  let Q : Matrix (Fin 2) (Fin 2) K := !![1, 1; -1, 1]
  let Qinv : Matrix (Fin 2) (Fin 2) K := ⅟(2 : K) • !![1, -1; 1, 1]
  have h1 : Q * Qinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h2] <;> ring
  have h2' : Qinv * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h2] <;> ring
  basisOfUnit (alg1Basis K) ⟨Q, Qinv, h1, h2'⟩

theorem alg1NaturalBasis_zero : alg1NaturalBasis K 0 = alg1Basis K 0 - alg1Basis K 1 := by
  simp [alg1NaturalBasis, Fin.sum_univ_two, sub_eq_add_neg]
theorem alg1NaturalBasis_one : alg1NaturalBasis K 1 = alg1Basis K 0 + alg1Basis K 1 := by
  simp [alg1NaturalBasis, Fin.sum_univ_two]
/-- In `Alg1 K`, `ẽ₁ * ẽ₂ = (e₁ - e₂)(e₁ + e₂) = 0`. -/
theorem alg1NaturalBasis_mul_zero_one : alg1NaturalBasis K 0 * alg1NaturalBasis K 1 = 0 := by
  rw [alg1NaturalBasis_zero, alg1NaturalBasis_one, sub_mul, mul_add, mul_add, alg1_mul_zero_zero,
    alg1_mul_zero_one, alg1_mul_one_zero, alg1_mul_one_one]; abel
/-- `alg1NaturalBasis K` is a natural basis of `Alg1 K`. -/
theorem alg1_isNaturalBasis_naturalBasis :
    EvolutionAlgebra.IsNaturalBasis (alg1NaturalBasis K) := by
  intro i j hij; fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact alg1NaturalBasis_mul_zero_one K
  · rw [mul_comm]; exact alg1NaturalBasis_mul_zero_one K
  · exact absurd rfl hij
end FieldAlg1
end ExampleAlg1

/-! ### 2. Remark `` (non-evolution algebra with evolution annihilator quotient) -/

section RemarkNota2

/-- The three `2 × 2` blocks of Remark ``: `M₁ = I`, `M₂`, `M₃ = diag(1, -1)`. -/
def nota2Block : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1] | 1 => !![0, 1; 1, 0] | 2 => !![1, 0; 0, -1]
theorem nota2Block_def :
    nota2Block = fun k : Fin 3 ↦ match k with
      | 0 => !![1, 0; 0, 1] | 1 => !![0, 1; 1, 0] | 2 => !![1, 0; 0, -1] := (rfl)
@[simp] theorem nota2Block_zero : nota2Block 0 = !![1, 0; 0, 1] := (rfl)
@[simp] theorem nota2Block_one : nota2Block 1 = !![0, 1; 1, 0] := (rfl)
@[simp] theorem nota2Block_two : nota2Block 2 = !![1, 0; 0, -1] := (rfl)

private lemma nota2Block_zero_eq_one : nota2Block 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- In Remark ``, `M₁⁻¹ M₂` and `M₁⁻¹ M₃` do not commute. -/
theorem nota2Block_not_commute :
    ((nota2Block 0)⁻¹ * nota2Block 1) * ((nota2Block 0)⁻¹ * nota2Block 2) ≠
      ((nota2Block 0)⁻¹ * nota2Block 2) * ((nota2Block 0)⁻¹ * nota2Block 1) := by
  have hinv : (nota2Block 0)⁻¹ = 1 := by
    rw [nota2Block_zero_eq_one]; exact inv_eq_of_mul_eq_one (Matrix.one_mul 1) (Matrix.one_mul 1)
  rw [hinv, Matrix.one_mul, Matrix.one_mul]; intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01

/-- The `3 × 3` block-padded m-structure matrices `M_k ⊕ 0` of Remark ``. -/
def nota2MStruct : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  fun k ↦ Matrix.padZeroBlock (by decide : 2 ≤ 3) (nota2Block k)
theorem nota2MStruct_def :
    nota2MStruct = fun k ↦ Matrix.padZeroBlock (by decide : 2 ≤ 3) (nota2Block k) := (rfl)
@[simp] theorem nota2MStruct_apply (k : Fin 3) :
    nota2MStruct k = Matrix.padZeroBlock (by decide : 2 ≤ 3) (nota2Block k) := (rfl)
/-- The m-structure matrices of Remark `` are symmetric. -/
theorem nota2MStruct_isSymm (k : Fin 3) : (nota2MStruct k).IsSymm := by
  apply Matrix.IsSymm.ext; intro i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Matrix.padZeroBlock_apply]

/-- The complex m-structure matrices `M₁, M₂` of Example `` are SDC. -/
theorem alg1MStruct_complex_sdc :
    Matrix.IsSimultaneouslyDiagonalizableByCongruence (alg1MStruct ℂ) := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  have h := (isEvolutionAlgebra_iff_sdc (alg1Basis ℂ)).mp (alg1_isEvolutionAlgebra ℂ)
  have hfun : mStructMatrices (alg1Basis ℂ) = alg1MStruct ℂ :=
    funext fun k ↦ by rw [mStructMatrices_apply, AlgOfSymmMStruct.mStructMatrix_stdBasis]
  rwa [hfun] at h

/-- The three `3 × 3` matrices `M₁ ⊕ 0, M₂ ⊕ 0, M₃ ⊕ 0` of Remark `` are not SDC. -/
theorem nota2MStruct_not_sdc : ¬Matrix.IsSimultaneouslyDiagonalizableByCongruence nota2MStruct := by
  have hker : (⨅ k : Fin 3, LinearMap.ker (nota2Block k).mulVecLin) = ⊥ := by
    rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_iInf] at hv
    have h0 : nota2Block 0 *ᵥ v = 0 := by
      simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hv 0
    rw [nota2Block_zero_eq_one, Matrix.one_mulVec] at h0; rw [Submodule.mem_bot]; exact h0
  rw [nota2MStruct_def, Matrix.isSimultaneouslyDiagonalizableByCongruence_padZeroBlock_iff _ hker]
  have hSymm : ∀ k : Fin 3, (nota2Block k).IsSymm := fun k ↦ by
    fin_cases k <;> apply Matrix.IsSymm.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl
  have hpen : Matrix.linearPencil nota2Block (Pi.single 0 (1 : ℂ)) = nota2Block 0 :=
    Matrix.linearPencil_single nota2Block 0
  have hdet : IsUnit (Matrix.linearPencil nota2Block (Pi.single 0 (1 : ℂ))).det := by
    rw [hpen, nota2Block_zero_eq_one, Matrix.det_one]; exact isUnit_one
  rw [Matrix.isSimultaneouslyDiagonalizableByCongruence_iff_diag_commute_of_isUnit_det hSymm hdet]
  rintro ⟨_, hcomm⟩; have h12 := hcomm 1 2; rw [hpen] at h12; exact nota2Block_not_commute h12

/-- The three-dimensional complex algebra `Ã` of Remark ``. -/
abbrev AlgNota2 := AlgOfSymmMStruct nota2MStruct nota2MStruct_isSymm
/-- Standard basis `{e₁, e₂, e₃}` of `AlgNota2`. -/
noncomputable abbrev algNota2Basis : Module.Basis (Fin 3) ℂ AlgNota2 :=
  AlgOfSymmMStruct.stdBasis nota2MStruct nota2MStruct_isSymm

/-- Multiplication table of `AlgNota2`: `e₁^2 = e₁ + e₃`. -/
theorem algNota2_mul_zero_zero :
    algNota2Basis 0 * algNota2Basis 0 = algNota2Basis 0 + algNota2Basis 2 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [Matrix.padZeroBlock_apply]
/-- Multiplication table of `AlgNota2`: `e₂^2 = e₁ - e₃`. -/
theorem algNota2_mul_one_one :
    algNota2Basis 1 * algNota2Basis 1 = algNota2Basis 0 - algNota2Basis 2 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [Matrix.padZeroBlock_apply]
/-- Multiplication table of `AlgNota2`: `e₃^2 = 0`. -/
theorem algNota2_mul_two_two : algNota2Basis 2 * algNota2Basis 2 = 0 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [Matrix.padZeroBlock_apply]
/-- Multiplication table of `AlgNota2`: `e₁ * e₂ = e₂`. -/
theorem algNota2_mul_zero_one : algNota2Basis 0 * algNota2Basis 1 = algNota2Basis 1 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [Matrix.padZeroBlock_apply]
/-- Multiplication table of `AlgNota2`: `e₁ * e₃ = 0`. -/
theorem algNota2_mul_zero_two : algNota2Basis 0 * algNota2Basis 2 = 0 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [Matrix.padZeroBlock_apply]
/-- Multiplication table of `AlgNota2`: `e₂ * e₃ = 0`. -/
theorem algNota2_mul_one_two : algNota2Basis 1 * algNota2Basis 2 = 0 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [Matrix.padZeroBlock_apply]

/-- In Remark ``, `Ann(Ã) = ℂ e₃`. -/
theorem algNota2_annihilator :
    NonAssocAlgebra.annihilator ℂ AlgNota2 = Submodule.span ℂ {algNota2Basis 2} :=
  annihilator_eq_span_last_of_padZeroBlock nota2MStruct_apply
    (by rw [nota2Block_zero_eq_one, Matrix.det_one]; exact isUnit_one)
/-- The annihilator of `AlgNota2` is nonzero. -/
theorem algNota2_annihilator_ne_bot : NonAssocAlgebra.annihilator ℂ AlgNota2 ≠ ⊥ :=
  annihilator_ne_bot_of_eq_span_basis algNota2Basis algNota2_annihilator

/-- **Remark ``**: `AlgNota2` is not an evolution algebra (by Theorem ``).
-/
theorem algNota2_not_isEvolutionAlgebra : ¬EvolutionAlgebra.IsEvolutionAlgebra ℂ AlgNota2 := by
  have hAnn : NonAssocAlgebra.annihilator ℂ AlgNota2 =
      Submodule.span ℂ {x | ∃ i : Fin 3, 2 ≤ i.1 ∧ algNota2Basis i = x} := by
    rw [algNota2_annihilator, span_last_eq_span_ge_two]
  have hblock : ∀ k : Fin 3, mStructMatrix algNota2Basis k =
      Matrix.padZeroBlock (by decide : 2 ≤ 3) (nota2Block k) := fun k ↦ by
    rw [AlgOfSymmMStruct.mStructMatrix_stdBasis, nota2MStruct_apply]
  rw [isEvolutionAlgebra_iff_sdc_block algNota2Basis (by decide : 2 ≤ 3) hAnn hblock]
  intro hsdc; apply nota2MStruct_not_sdc; rw [nota2MStruct_def]
  exact (Matrix.isSimultaneouslyDiagonalizableByCongruence_padZeroBlock_iff _
    (iInf_ker_block_eq_bot algNota2Basis (by decide : 2 ≤ 3) hAnn hblock)).mpr hsdc

/-- Explicit non-unital `ℂ`-algebra equivalence `AlgNota2 / Ann(AlgNota2) ≃ₙₐ[ℂ] Alg1 ℂ`. -/
noncomputable def algNota2AnnihilatorQuotientEquiv :
    AnnihilatorQuotient ℂ AlgNota2 ≃ₙₐ[ℂ] Alg1 ℂ :=
  padZeroBlockAnnihilatorQuotientEquiv nota2MStruct_apply (fun k ↦ by fin_cases k <;> rfl)
    (by rw [nota2Block_zero_eq_one, Matrix.det_one]; exact isUnit_one)

/-- The annihilator quotient `AlgNota2 / Ann(AlgNota2)` is an evolution algebra. -/
theorem algNota2_annihilatorQuotient_isEvolutionAlgebra :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ (AnnihilatorQuotient ℂ AlgNota2) := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  exact (EvolutionAlgebra.isEvolutionAlgebra_congr algNota2AnnihilatorQuotientEquiv).mpr
    (alg1_isEvolutionAlgebra ℂ)

/-- **Remark `` / `` converse witness**: a finite-dimensional
commutative complex algebra with nonzero annihilator which is not an evolution algebra, yet whose
annihilator quotient `A / Ann(A)` is an evolution algebra. -/
theorem exists_not_isEvolutionAlgebra_annihilatorQuotient_isEvolutionAlgebra :
    ∃ (A : Type) (_ : NonUnitalNonAssocCommRing A) (_ : Module ℂ A)
      (_ : IsScalarTower ℂ A A) (_ : SMulCommClass ℂ A A),
      FiniteDimensional ℂ A ∧ NonAssocAlgebra.annihilator ℂ A ≠ ⊥ ∧
      ¬EvolutionAlgebra.IsEvolutionAlgebra ℂ A ∧
      EvolutionAlgebra.IsEvolutionAlgebra ℂ (AnnihilatorQuotient ℂ A) :=
  ⟨AlgNota2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    algNota2_annihilator_ne_bot, algNota2_not_isEvolutionAlgebra,
    algNota2_annihilatorQuotient_isEvolutionAlgebra⟩
end RemarkNota2

/-! ### 3. Example `` (gametic algebra for simple Mendelian inheritance) -/

section ExampleMendelian
section GeneralMendelian
variable (K : Type*) [Field K]

/-- The m-structure matrices of simple Mendelian inheritance (Example ``). -/
def mendelianMStruct : Fin 2 → Matrix (Fin 2) (Fin 2) K
  | 0 => !![1, 1 / 2; 1 / 2, 0] | 1 => !![0, 1 / 2; 1 / 2, 1]
theorem mendelianMStruct_def :
    mendelianMStruct K = fun k : Fin 2 ↦ match k with
      | 0 => !![1, 1 / 2; 1 / 2, 0] | 1 => !![0, 1 / 2; 1 / 2, 1] := (rfl)
@[simp] theorem mendelianMStruct_zero : mendelianMStruct K 0 = !![1, 1 / 2; 1 / 2, 0] := (rfl)
@[simp] theorem mendelianMStruct_one : mendelianMStruct K 1 = !![0, 1 / 2; 1 / 2, 1] := (rfl)
/-- The m-structure matrices of `MendelianAlg K` are symmetric. -/
theorem mendelianMStruct_isSymm (k : Fin 2) : (mendelianMStruct K k).IsSymm := by
  fin_cases k <;> apply Matrix.IsSymm.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The gametic algebra `A₀` for simple Mendelian inheritance (Example ``). -/
abbrev MendelianAlg := AlgOfSymmMStruct (mendelianMStruct K) (mendelianMStruct_isSymm K)
/-- Standard basis `{e₁, e₂}` of `MendelianAlg K`. -/
noncomputable abbrev mendelianBasis : Module.Basis (Fin 2) K (MendelianAlg K) :=
  AlgOfSymmMStruct.stdBasis (mendelianMStruct K) (mendelianMStruct_isSymm K)

/-- Multiplication table of `MendelianAlg K`: `e₁^2 = e₁`. -/
theorem mendelian_mul_zero_zero : mendelianBasis K 0 * mendelianBasis K 0 = mendelianBasis K 0 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp
/-- Multiplication table of `MendelianAlg K`: `e₁ * e₂ = (1 / 2) • (e₁ + e₂)`. -/
theorem mendelian_mul_zero_one :
    mendelianBasis K 0 * mendelianBasis K 1 =
      (1 / 2 : K) • (mendelianBasis K 0 + mendelianBasis K 1) := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp
/-- Multiplication table of `MendelianAlg K`: `e₂^2 = e₂`. -/
theorem mendelian_mul_one_one : mendelianBasis K 1 * mendelianBasis K 1 = mendelianBasis K 1 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp

variable [CharZero K]
/-- `MendelianAlg K` is a baric algebra with weight `ξ(e₁) = ξ(e₂) = 1`. -/
theorem mendelian_isBaric : IsBaric K (MendelianAlg K) := by
  refine AlgOfSymmMStruct.isBaric_of_weight (fun _ ↦ (1 : K)) ⟨0, one_ne_zero⟩ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
/-- Explicit inverse `M₁⁻¹ = !![0, 2; 2, -4]` in Example ``. -/
theorem mendelianMStruct_zero_inv : (mendelianMStruct K 0)⁻¹ = !![0, 2; 2, -4] := by
  refine inv_eq_of_mul_eq_one ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
/-- Explicit product `M₁⁻¹ * M₂ = !![1, 2; -2, -3]` in Example ``. -/
theorem mendelianMStruct_zero_inv_mul_one :
    (mendelianMStruct K 0)⁻¹ * mendelianMStruct K 1 = !![1, 2; -2, -3] := by
  rw [mendelianMStruct_zero_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
end GeneralMendelian

/-- The unique eigenvalue of `M₁⁻¹ M₂ = !![1, 2; -2, -3]` over `ℂ` is `-1`. -/
theorem mendelian_quot_hasEigenvalue_iff (μ : ℂ) :
    Module.End.HasEigenvalue
        (((mendelianMStruct ℂ 0)⁻¹ * mendelianMStruct ℂ 1).mulVecLin) μ ↔ μ = -1 := by
  rw [mendelianMStruct_zero_inv_mul_one, Module.End.hasEigenvalue_iff]
  refine ⟨fun hne ↦ ?_, fun hμ hbot ↦ ?_⟩
  · obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have h0 : v 0 + 2 * v 1 = μ * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv_mem 0
    have h1 : -2 * v 0 - 3 * v 1 = μ * v 1 := by
      have := congrFun hv_mem 1
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul] at this
      linear_combination this
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hv0 (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hsq : (μ + 1) ^ 2 = 0 := hv_ne.elim
      (fun h ↦ (mul_eq_zero.mp (show (μ + 1) ^ 2 * v 0 = 0 by
        linear_combination -(μ + 3) * h0 - 2 * h1)).resolve_right h)
      (fun h ↦ (mul_eq_zero.mp (show (μ + 1) ^ 2 * v 1 = 0 by
        linear_combination 2 * h0 + (1 - μ) * h1)).resolve_right h)
    linear_combination sq_eq_zero_iff.mp hsq
  · subst hμ; let v : Fin 2 → ℂ := ![1, -1]
    have hv : v ∈ Module.End.eigenspace (!![(1 : ℂ), 2; -2, -3]).mulVecLin (-1) := by
      rw [Module.End.mem_eigenspace_iff]
      ext i; fin_cases i <;> (simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num)
    rw [hbot, Submodule.mem_bot] at hv; have h0 := congrFun hv 0; simp [v] at h0

/-- The eigenspace of `M₁⁻¹ M₂` for the eigenvalue `-1` has dimension `1`. -/
theorem mendelian_quot_finrank_eigenspace :
    Module.finrank ℂ (Module.End.eigenspace
      (((mendelianMStruct ℂ 0)⁻¹ * mendelianMStruct ℂ 1).mulVecLin) (-1)) = 1 := by
  rw [mendelianMStruct_zero_inv_mul_one]
  let v : Fin 2 → ℂ := ![1, -1]
  have hv0 : v ≠ 0 := fun h ↦ by have := congrFun h 0; simp [v] at this
  have heq : Module.End.eigenspace (!![(1 : ℂ), 2; -2, -3]).mulVecLin (-1) =
      Submodule.span ℂ ({v} : Set (Fin 2 → ℂ)) := by
    ext x; rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
    refine ⟨fun hx ↦ ⟨x 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    · have h0 : x 0 + 2 * x 1 = -x 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hx 0
      ext i; fin_cases i
      · simp [v]
      · simp [v]; linear_combination (-1 / 2 : ℂ) * h0
    · subst hc; ext i; fin_cases i <;>
        (simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
  rw [heq, finrank_span_singleton hv0]

/-- In Example ``, `M₁⁻¹ M₂` is not diagonalizable by similarity over `ℂ`. -/
theorem mendelian_quot_not_isDiagonalizable :
    ¬((mendelianMStruct ℂ 0)⁻¹ * mendelianMStruct ℂ 1).IsDiagonalizable := by
  rw [mendelianMStruct_zero_inv_mul_one]; intro hdiag
  have hshift := (Matrix.isDiagonalizable_add_smul_one_iff (!![(1 : ℂ), 2; -2, -3]) 1).mpr hdiag
  have hnil : IsNilpotent (!![(1 : ℂ), 2; -2, -3] + (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    refine ⟨2, ?_⟩; rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  have h00 := congrFun (congrFun (hshift.eq_zero_of_isNilpotent hnil) 0) 0; simp at h00

/-- **Example ``** (complex case): `MendelianAlg ℂ` is not an evolution algebra
(by Corollary ``). -/
theorem mendelian_complex_not_isEvolutionAlgebra :
    ¬EvolutionAlgebra.IsEvolutionAlgebra ℂ (MendelianAlg ℂ) := by
  have hdet : IsUnit (mStructMatrix (mendelianBasis ℂ) 0).det := by
    rw [AlgOfSymmMStruct.mStructMatrix_stdBasis]
    refine isUnit_det_of_mul_eq_one (B := !![0, 2; 2, -4]) ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [isEvolutionAlgebra_iff_of_isUnit_det_mStructMatrix (mendelianBasis ℂ) hdet]
  rintro ⟨hdiag, _⟩
  have h1 := hdiag 1; simp only [AlgOfSymmMStruct.mStructMatrix_stdBasis] at h1
  exact mendelian_quot_not_isDiagonalizable h1

/-- **Example ``** (real case): `MendelianAlg ℝ` is not an evolution algebra
(via Corollary ``). -/
theorem mendelian_real_not_isEvolutionAlgebra :
    ¬EvolutionAlgebra.IsEvolutionAlgebra ℝ (MendelianAlg ℝ) := by
  intro hR; rw [isEvolutionAlgebra_real_iff_sdc_real_matrix (mendelianBasis ℝ)] at hR
  rcases hR with ⟨P, d, hP⟩; apply mendelian_complex_not_isEvolutionAlgebra
  rw [isEvolutionAlgebra_iff_sdc (mendelianBasis ℂ),
    Matrix.isSimultaneouslyDiagonalizableByCongruence_iff]
  have hmap_mul : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.map Complex.ofReal * B.map Complex.ofReal = (A * B).map Complex.ofReal := fun A B ↦ by
    ext i j; simp [Matrix.mul_apply, Complex.ofReal_mul]
  refine ⟨⟨(P : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal,
    (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal,
    by rw [hmap_mul, Units.mul_inv]; ext i j; fin_cases i <;> fin_cases j <;> simp,
    by rw [hmap_mul, Units.inv_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩,
    d, fun k ↦ ?_⟩
  rw [mStructMatrices_apply, AlgOfSymmMStruct.mStructMatrix_stdBasis]
  have hmap : (mendelianMStruct ℝ k).map Complex.ofReal = mendelianMStruct ℂ k := by
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  simpa [hmap] using hP k
end ExampleMendelian

/-! ### 4. Example `` (deformed Mendelian inheritance) -/

section ExampleDeformedMendelian

/-- The change-of-basis matrix `P(ε) = !![1, 1; -1, 2ε - 1]` of Example ``. -/
def deformedMendelianCongrMat (K : Type*) [CommRing K] (ε : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 1; -1, 2 * ε - 1]
theorem deformedMendelianCongrMat_def (K : Type*) [CommRing K] (ε : K) :
    deformedMendelianCongrMat K ε = !![1, 1; -1, 2 * ε - 1] := (rfl)
/-- Determinant of `P(ε)`: `det P(ε) = 2ε`. -/
theorem deformedMendelianCongrMat_det (K : Type*) [CommRing K] (ε : K) :
    (deformedMendelianCongrMat K ε).det = 2 * ε := by
  rw [deformedMendelianCongrMat_def, Matrix.det_fin_two]; simp

section GeneralDeformed
variable (K : Type*) [Field K]

/-- The m-structure matrices of the deformed Mendelian algebra `A_ε` (Example ``). -/
def deformedMendelianMStruct (ε : K) : Fin 2 → Matrix (Fin 2) (Fin 2) K
  | 0 => !![1 - ε, 1 / 2; 1 / 2, 0] | 1 => !![ε, 1 / 2; 1 / 2, 1]
theorem deformedMendelianMStruct_def (ε : K) :
    deformedMendelianMStruct K ε = fun k : Fin 2 ↦ match k with
      | 0 => !![1 - ε, 1 / 2; 1 / 2, 0] | 1 => !![ε, 1 / 2; 1 / 2, 1] := (rfl)
@[simp] theorem deformedMendelianMStruct_zero (ε : K) :
    deformedMendelianMStruct K ε 0 = !![1 - ε, 1 / 2; 1 / 2, 0] := (rfl)
@[simp] theorem deformedMendelianMStruct_one (ε : K) :
    deformedMendelianMStruct K ε 1 = !![ε, 1 / 2; 1 / 2, 1] := (rfl)
/-- The m-structure matrices of `DeformedMendelianAlg K ε` are symmetric. -/
theorem deformedMendelianMStruct_isSymm (ε : K) (k : Fin 2) :
    (deformedMendelianMStruct K ε k).IsSymm := by
  fin_cases k <;> apply Matrix.IsSymm.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The deformed Mendelian algebra `A_ε` (Example ``). -/
abbrev DeformedMendelianAlg (ε : K) :=
  AlgOfSymmMStruct (deformedMendelianMStruct K ε) (deformedMendelianMStruct_isSymm K ε)
/-- Standard basis `{e₁, e₂}` of `DeformedMendelianAlg K ε`. -/
noncomputable abbrev deformedMendelianBasis (ε : K) :
    Module.Basis (Fin 2) K (DeformedMendelianAlg K ε) :=
  AlgOfSymmMStruct.stdBasis (deformedMendelianMStruct K ε) (deformedMendelianMStruct_isSymm K ε)

/-- At `ε = 0`, `deformedMendelianMStruct K 0` coincides with `mendelianMStruct K`. -/
theorem deformedMendelianMStruct_zero_param :
    deformedMendelianMStruct K 0 = mendelianMStruct K := by
  funext k; fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- Multiplication table of `DeformedMendelianAlg K ε`: `e₁^2 = (1 - ε) e₁ + ε e₂`. -/
theorem deformedMendelian_mul_zero_zero (ε : K) :
    deformedMendelianBasis K ε 0 * deformedMendelianBasis K ε 0 =
      (1 - ε) • deformedMendelianBasis K ε 0 + ε • deformedMendelianBasis K ε 1 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp
/-- Multiplication table of `DeformedMendelianAlg K ε`: `e₁ * e₂ = (1 / 2) • (e₁ + e₂)`. -/
theorem deformedMendelian_mul_zero_one (ε : K) :
    deformedMendelianBasis K ε 0 * deformedMendelianBasis K ε 1 =
      (1 / 2 : K) • (deformedMendelianBasis K ε 0 + deformedMendelianBasis K ε 1) := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp
/-- Multiplication table of `DeformedMendelianAlg K ε`: `e₂^2 = e₂`. -/
theorem deformedMendelian_mul_one_one (ε : K) :
    deformedMendelianBasis K ε 1 * deformedMendelianBasis K ε 1 =
      deformedMendelianBasis K ε 1 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp

/-- Determinant of `M₁(ε)`: `det M₁(ε) = -1/4`. -/
theorem deformedMendelianMStruct_zero_det (ε : K) :
    (deformedMendelianMStruct K ε 0).det = -(1 / 4 : K) := by
  rw [deformedMendelianMStruct_zero, Matrix.det_fin_two]
  simp only [one_div, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, mul_zero, zero_sub, neg_inj]
  rw [← mul_inv]; norm_num

variable [CharZero K]
/-- `DeformedMendelianAlg K ε` is baric with weight `ξ(e₁) = ξ(e₂) = 1` for every `ε`. -/
theorem deformedMendelian_isBaric (ε : K) : IsBaric K (DeformedMendelianAlg K ε) := by
  refine AlgOfSymmMStruct.isBaric_of_weight (fun _ ↦ (1 : K)) ⟨0, one_ne_zero⟩ fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
/-- `M₁(ε)` is invertible for every `ε`. -/
theorem deformedMendelianMStruct_zero_isUnit_det (ε : K) :
    IsUnit (deformedMendelianMStruct K ε 0).det := by
  rw [deformedMendelianMStruct_zero_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)

private lemma deformedMendelianMStruct_zero_inv (ε : K) :
    (deformedMendelianMStruct K ε 0)⁻¹ = !![0, 2; 2, 4 * ε - 4] := by
  refine inv_eq_of_mul_eq_one ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Explicit product `M₁(ε)⁻¹ M₂(ε) = !![1, 2; 4ε - 2, 4ε - 3]` in Example ``. -/
theorem deformedMendelianMStruct_zero_inv_mul_one (ε : K) :
    (deformedMendelianMStruct K ε 0)⁻¹ * deformedMendelianMStruct K ε 1 =
      !![1, 2; 4 * ε - 2, 4 * ε - 3] := by
  rw [deformedMendelianMStruct_zero_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private noncomputable def deformedMendelianCongrUnit {ε : K} (hε : ε ≠ 0) :
    (Matrix (Fin 2) (Fin 2) K)ˣ :=
  let Pinv : Matrix (Fin 2) (Fin 2) K :=
    !![(2 * ε - 1) / (2 * ε), -(1 / (2 * ε)); 1 / (2 * ε), 1 / (2 * ε)]
  have h2ε : (2 : K) * ε ≠ 0 := mul_ne_zero two_ne_zero hε
  ⟨deformedMendelianCongrMat K ε, Pinv,
    by ext i j; fin_cases i <;> fin_cases j <;>
        simp [deformedMendelianCongrMat, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [h2ε] <;> ring,
    by ext i j; fin_cases i <;> fin_cases j <;>
        simp [deformedMendelianCongrMat, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp [h2ε] <;> ring⟩

/-- Similarity diagonalization `P(ε)⁻¹ (M₁(ε)⁻¹ M₂(ε)) P(ε) = diag(-1, 4ε - 1)` for `ε ≠ 0`. -/
theorem deformedMendelianCongrMat_sim {ε : K} (hε : ε ≠ 0) :
    (deformedMendelianCongrMat K ε)⁻¹ *
        ((deformedMendelianMStruct K ε 0)⁻¹ * deformedMendelianMStruct K ε 1) *
        deformedMendelianCongrMat K ε =
      Matrix.diagonal ![-1, 4 * ε - 1] := by
  have hinv : (deformedMendelianCongrMat K ε)⁻¹ =
      (↑(deformedMendelianCongrUnit K hε)⁻¹ : Matrix (Fin 2) (Fin 2) K) :=
    inv_eq_of_mul_eq_one (deformedMendelianCongrUnit K hε).mul_inv
      (deformedMendelianCongrUnit K hε).inv_mul
  have h2ε : (2 : K) * ε ≠ 0 := mul_ne_zero two_ne_zero hε
  rw [hinv, deformedMendelianMStruct_zero_inv_mul_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [deformedMendelianCongrUnit, deformedMendelianCongrMat, Matrix.mul_apply,
      Fin.sum_univ_two] <;> field_simp [h2ε] <;> ring

/-- First congruence identity: `P(ε)ᵀ M₁(ε) P(ε) = diag(-ε, ε)`. -/
theorem deformedMendelianCongrMat_congr_zero (ε : K) :
    (deformedMendelianCongrMat K ε)ᵀ * deformedMendelianMStruct K ε 0 *
        deformedMendelianCongrMat K ε = Matrix.diagonal ![-ε, ε] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [deformedMendelianCongrMat, Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- Second congruence identity: `P(ε)ᵀ M₂(ε) P(ε) = diag(ε, ε (4ε - 1))`. -/
theorem deformedMendelianCongrMat_congr_one (ε : K) :
    (deformedMendelianCongrMat K ε)ᵀ * deformedMendelianMStruct K ε 1 *
        deformedMendelianCongrMat K ε = Matrix.diagonal ![ε, ε * (4 * ε - 1)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [deformedMendelianCongrMat, Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- Explicit natural basis `{e₁ - e₂, e₁ + (2ε - 1) e₂}` of `DeformedMendelianAlg K ε` for `ε ≠ 0`.
-/
noncomputable def deformedMendelianNaturalBasis {ε : K} (hε : ε ≠ 0) :
    Module.Basis (Fin 2) K (DeformedMendelianAlg K ε) :=
  basisOfUnit (deformedMendelianBasis K ε) (deformedMendelianCongrUnit K hε)
theorem deformedMendelianNaturalBasis_zero {ε : K} (hε : ε ≠ 0) :
    deformedMendelianNaturalBasis K hε 0 =
      deformedMendelianBasis K ε 0 - deformedMendelianBasis K ε 1 := by
  simp [deformedMendelianNaturalBasis, deformedMendelianCongrUnit, deformedMendelianCongrMat,
    Fin.sum_univ_two, sub_eq_add_neg]
theorem deformedMendelianNaturalBasis_one {ε : K} (hε : ε ≠ 0) :
    deformedMendelianNaturalBasis K hε 1 =
      deformedMendelianBasis K ε 0 + (2 * ε - 1) • deformedMendelianBasis K ε 1 := by
  simp [deformedMendelianNaturalBasis, deformedMendelianCongrUnit, deformedMendelianCongrMat,
    Fin.sum_univ_two]
/-- For `ε ≠ 0`, `deformedMendelianNaturalBasis K hε` is a natural basis of `A_ε`. -/
theorem deformedMendelian_isNaturalBasis_naturalBasis {ε : K} (hε : ε ≠ 0) :
    EvolutionAlgebra.IsNaturalBasis (deformedMendelianNaturalBasis K hε) := by
  rw [deformedMendelianNaturalBasis, isNaturalBasis_basisOfUnit_iff]
  intro k; rw [AlgOfSymmMStruct.mStructMatrix_stdBasis]
  fin_cases k
  · change ((deformedMendelianCongrMat K ε)ᵀ * deformedMendelianMStruct K ε 0 *
      deformedMendelianCongrMat K ε).IsDiag
    rw [deformedMendelianCongrMat_congr_zero]; exact Matrix.isDiag_diagonal _
  · change ((deformedMendelianCongrMat K ε)ᵀ * deformedMendelianMStruct K ε 1 *
      deformedMendelianCongrMat K ε).IsDiag
    rw [deformedMendelianCongrMat_congr_one]; exact Matrix.isDiag_diagonal _
end GeneralDeformed

/-- For `0 < ε ≤ 1`, all entries of the real deformed Mendelian matrices are nonnegative. -/
theorem deformedMendelianMStruct_nonneg {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (k i j : Fin 2) :
    0 ≤ deformedMendelianMStruct ℝ ε k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp <;> linarith

private noncomputable def deformedMendelianZeroEquiv (K : Type*) [Field K] :
    DeformedMendelianAlg K 0 ≃ₙₐ[K] MendelianAlg K where
  toFun x := ⟨x.toFun⟩; invFun y := ⟨y.toFun⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  map_mul' x y := by
    ext k; change x.toFun ⬝ᵥ (deformedMendelianMStruct K 0 k *ᵥ y.toFun) =
      x.toFun ⬝ᵥ (mendelianMStruct K k *ᵥ y.toFun)
    congr 2; exact congrFun (deformedMendelianMStruct_zero_param K) k

/-- **Example ``** (complex case): `DeformedMendelianAlg ℂ ε` is an evolution
algebra iff `ε ≠ 0`. -/
theorem deformedMendelian_complex_isEvolutionAlgebra_iff (ε : ℂ) :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ (DeformedMendelianAlg ℂ ε) ↔ ε ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun hε ↦ EvolutionAlgebra.IsEvolutionAlgebra.of_basis
    (deformedMendelianNaturalBasis ℂ hε) (deformedMendelian_isNaturalBasis_naturalBasis ℂ hε)⟩
  subst h0; exact mendelian_complex_not_isEvolutionAlgebra
    ((EvolutionAlgebra.isEvolutionAlgebra_congr (deformedMendelianZeroEquiv ℂ)).mp h)

/-- **Example ``** (real case): `DeformedMendelianAlg ℝ ε` is an evolution algebra
iff `ε ≠ 0`. -/
theorem deformedMendelian_real_isEvolutionAlgebra_iff (ε : ℝ) :
    EvolutionAlgebra.IsEvolutionAlgebra ℝ (DeformedMendelianAlg ℝ ε) ↔ ε ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun hε ↦ EvolutionAlgebra.IsEvolutionAlgebra.of_basis
    (deformedMendelianNaturalBasis ℝ hε) (deformedMendelian_isNaturalBasis_naturalBasis ℝ hε)⟩
  subst h0; exact mendelian_real_not_isEvolutionAlgebra
    ((EvolutionAlgebra.isEvolutionAlgebra_congr (deformedMendelianZeroEquiv ℝ)).mp h)
end ExampleDeformedMendelian

/-! ### 5. Unlabelled 3D deformed Mendelian example with nonzero annihilator -/

section ExampleDeformedMendelian3D

/-- The `3 × 3` congruence matrix `P(ε) ⊕ I₁` of the 3D deformed Mendelian example. -/
def deformedMendelian3DCongrMat (K : Type*) [CommRing K] (ε : K) : Matrix (Fin 3) (Fin 3) K :=
  !![1, 1, 0; -1, 2 * ε - 1, 0; 0, 0, 1]
theorem deformedMendelian3DCongrMat_def (K : Type*) [CommRing K] (ε : K) :
    deformedMendelian3DCongrMat K ε = !![1, 1, 0; -1, 2 * ε - 1, 0; 0, 0, 1] := (rfl)

section GeneralDeformed3D
variable (K : Type*) [Field K]

/-- The three `2 × 2` blocks `(M₁(ε), M₂(ε), -M₂(ε))` of the 3D deformed Mendelian example. -/
def deformedMendelian3DBlock (ε : K) : Fin 3 → Matrix (Fin 2) (Fin 2) K
  | 0 => deformedMendelianMStruct K ε 0 | 1 => deformedMendelianMStruct K ε 1
  | 2 => -deformedMendelianMStruct K ε 1
theorem deformedMendelian3DBlock_def (ε : K) :
    deformedMendelian3DBlock K ε = fun k : Fin 3 ↦ match k with
      | 0 => deformedMendelianMStruct K ε 0 | 1 => deformedMendelianMStruct K ε 1
      | 2 => -deformedMendelianMStruct K ε 1 := (rfl)
@[simp] theorem deformedMendelian3DBlock_zero (ε : K) :
    deformedMendelian3DBlock K ε 0 = deformedMendelianMStruct K ε 0 := (rfl)
@[simp] theorem deformedMendelian3DBlock_one (ε : K) :
    deformedMendelian3DBlock K ε 1 = deformedMendelianMStruct K ε 1 := (rfl)
@[simp] theorem deformedMendelian3DBlock_two (ε : K) :
    deformedMendelian3DBlock K ε 2 = -deformedMendelianMStruct K ε 1 := (rfl)

/-- The `3 × 3` m-structure matrices `M₁(ε) ⊕ 0`, `M₂(ε) ⊕ 0`, `(-M₂(ε)) ⊕ 0`. -/
def deformedMendelian3DMStruct (ε : K) : Fin 3 → Matrix (Fin 3) (Fin 3) K :=
  fun k ↦ Matrix.padZeroBlock (by decide : 2 ≤ 3) (deformedMendelian3DBlock K ε k)
theorem deformedMendelian3DMStruct_def (ε : K) :
    deformedMendelian3DMStruct K ε =
      fun k ↦ Matrix.padZeroBlock (by decide : 2 ≤ 3) (deformedMendelian3DBlock K ε k) := (rfl)
@[simp] theorem deformedMendelian3DMStruct_apply (ε : K) (k : Fin 3) :
    deformedMendelian3DMStruct K ε k =
      Matrix.padZeroBlock (by decide : 2 ≤ 3) (deformedMendelian3DBlock K ε k) := (rfl)
/-- The m-structure matrices of `DeformedMendelian3DAlg K ε` are symmetric. -/
theorem deformedMendelian3DMStruct_isSymm (ε : K) (k : Fin 3) :
    (deformedMendelian3DMStruct K ε k).IsSymm := by
  apply Matrix.IsSymm.ext; intro i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [Matrix.padZeroBlock_apply]

/-- The three-dimensional deformed Mendelian algebra with nonzero annihilator. -/
abbrev DeformedMendelian3DAlg (ε : K) :=
  AlgOfSymmMStruct (deformedMendelian3DMStruct K ε) (deformedMendelian3DMStruct_isSymm K ε)
/-- Standard basis `{e₁, e₂, e₃}` of `DeformedMendelian3DAlg K ε`. -/
noncomputable abbrev deformedMendelian3DBasis (ε : K) :
    Module.Basis (Fin 3) K (DeformedMendelian3DAlg K ε) :=
  AlgOfSymmMStruct.stdBasis (deformedMendelian3DMStruct K ε)
    (deformedMendelian3DMStruct_isSymm K ε)

/-- Multiplication table of `DeformedMendelian3DAlg K ε`: `e₁^2 = (1-ε)e₁ + εe₂ - εe₃`. -/
theorem deformedMendelian3D_mul_zero_zero (ε : K) :
    deformedMendelian3DBasis K ε 0 * deformedMendelian3DBasis K ε 0 =
      (1 - ε) • deformedMendelian3DBasis K ε 0 + ε • deformedMendelian3DBasis K ε 1 -
        ε • deformedMendelian3DBasis K ε 2 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [Matrix.padZeroBlock_apply]
/-- Multiplication table of `DeformedMendelian3DAlg K ε`: `e₂^2 = e₂ - e₃`. -/
theorem deformedMendelian3D_mul_one_one (ε : K) :
    deformedMendelian3DBasis K ε 1 * deformedMendelian3DBasis K ε 1 =
      deformedMendelian3DBasis K ε 1 - deformedMendelian3DBasis K ε 2 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [Matrix.padZeroBlock_apply]
/-- Multiplication table of `DeformedMendelian3DAlg K ε`: `e₃^2 = 0`. -/
theorem deformedMendelian3D_mul_two_two (ε : K) :
    deformedMendelian3DBasis K ε 2 * deformedMendelian3DBasis K ε 2 = 0 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [Matrix.padZeroBlock_apply]
/-- Multiplication table of `DeformedMendelian3DAlg K ε`: `e₁ * e₂ = (1/2)•(e₁ + e₂ - e₃)`. -/
theorem deformedMendelian3D_mul_zero_one (ε : K) :
    deformedMendelian3DBasis K ε 0 * deformedMendelian3DBasis K ε 1 =
      (1 / 2 : K) • (deformedMendelian3DBasis K ε 0 + deformedMendelian3DBasis K ε 1 -
        deformedMendelian3DBasis K ε 2) := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [Matrix.padZeroBlock_apply]
/-- Multiplication table of `DeformedMendelian3DAlg K ε`: `e₁ * e₃ = 0`. -/
theorem deformedMendelian3D_mul_zero_two (ε : K) :
    deformedMendelian3DBasis K ε 0 * deformedMendelian3DBasis K ε 2 = 0 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [Matrix.padZeroBlock_apply]
/-- Multiplication table of `DeformedMendelian3DAlg K ε`: `e₂ * e₃ = 0`. -/
theorem deformedMendelian3D_mul_one_two (ε : K) :
    deformedMendelian3DBasis K ε 1 * deformedMendelian3DBasis K ε 2 = 0 := by
  ext k; rw [stdBasis_mul_toFun]; fin_cases k <;> simp [Matrix.padZeroBlock_apply]

variable [CharZero K]
/-- The annihilator of `DeformedMendelian3DAlg K ε` is `K e₃`. -/
theorem deformedMendelian3D_annihilator (ε : K) :
    NonAssocAlgebra.annihilator K (DeformedMendelian3DAlg K ε) =
      Submodule.span K {deformedMendelian3DBasis K ε 2} :=
  annihilator_eq_span_last_of_padZeroBlock (deformedMendelian3DMStruct_apply K ε)
    (deformedMendelianMStruct_zero_isUnit_det K ε)
/-- The annihilator of `DeformedMendelian3DAlg K ε` is nonzero. -/
theorem deformedMendelian3D_annihilator_ne_bot (ε : K) :
    NonAssocAlgebra.annihilator K (DeformedMendelian3DAlg K ε) ≠ ⊥ :=
  annihilator_ne_bot_of_eq_span_basis (deformedMendelian3DBasis K ε)
    (deformedMendelian3D_annihilator K ε)

/-- `Pᵀ M_k(B̂) P` is diagonal for every `k ∈ Fin 3`. -/
theorem deformedMendelian3DCongrMat_congr_isDiag (ε : K) (k : Fin 3) :
    ((deformedMendelian3DCongrMat K ε)ᵀ * deformedMendelian3DMStruct K ε k *
      deformedMendelian3DCongrMat K ε).IsDiag := by
  intro i j hij
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij
          | simp [deformedMendelian3DCongrMat, Matrix.mul_apply, Fin.sum_univ_three,
              Matrix.padZeroBlock_apply]
  all_goals ring

/-- For every `ε ≠ 0`, `DeformedMendelian3DAlg K ε` is an evolution algebra (via `P₂(ε) ⊕ I₁`). -/
theorem deformedMendelian3D_isEvolutionAlgebra_of_ne_zero {ε : K} (hε : ε ≠ 0) :
    EvolutionAlgebra.IsEvolutionAlgebra K (DeformedMendelian3DAlg K ε) := by
  have h2ε : (2 : K) * ε ≠ 0 := mul_ne_zero two_ne_zero hε
  let Pinv : Matrix (Fin 3) (Fin 3) K :=
    !![(2 * ε - 1) / (2 * ε), -(1 / (2 * ε)), 0; 1 / (2 * ε), 1 / (2 * ε), 0; 0, 0, 1]
  let P : (Matrix (Fin 3) (Fin 3) K)ˣ :=
    ⟨deformedMendelian3DCongrMat K ε, Pinv,
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [deformedMendelian3DCongrMat, Pinv, Matrix.mul_apply, Fin.sum_univ_three] <;>
          field_simp [h2ε] <;> ring,
      by ext i j; fin_cases i <;> fin_cases j <;>
          simp [deformedMendelian3DCongrMat, Pinv, Matrix.mul_apply, Fin.sum_univ_three] <;>
          field_simp [h2ε] <;> ring⟩
  refine EvolutionAlgebra.IsEvolutionAlgebra.of_basis
    (basisOfUnit (deformedMendelian3DBasis K ε) P) ?_
  rw [isNaturalBasis_basisOfUnit_iff]; intro k
  rw [AlgOfSymmMStruct.mStructMatrix_stdBasis]
  exact deformedMendelian3DCongrMat_congr_isDiag K ε k

/-- At `ε = 0`, `DeformedMendelian3DAlg K 0 / Ann` is isomorphic to `MendelianAlg K`. -/
noncomputable def deformedMendelian3DZeroAnnihilatorQuotientEquiv :
    AnnihilatorQuotient K (DeformedMendelian3DAlg K 0) ≃ₙₐ[K] MendelianAlg K :=
  padZeroBlockAnnihilatorQuotientEquiv (deformedMendelian3DMStruct_apply K 0)
    (fun k ↦ by
      fin_cases k
      · exact congrFun (deformedMendelianMStruct_zero_param K) 0
      · exact congrFun (deformedMendelianMStruct_zero_param K) 1)
    (deformedMendelianMStruct_zero_isUnit_det K 0)
end GeneralDeformed3D

/-- At `ε = 0`, `DeformedMendelian3DAlg ℝ 0` is not an evolution algebra. -/
theorem deformedMendelian3D_real_not_isEvolutionAlgebra_zero :
    ¬EvolutionAlgebra.IsEvolutionAlgebra ℝ (DeformedMendelian3DAlg ℝ 0) := fun h ↦
  mendelian_real_not_isEvolutionAlgebra
    ((EvolutionAlgebra.isEvolutionAlgebra_congr
      (deformedMendelian3DZeroAnnihilatorQuotientEquiv ℝ)).mp
      (isEvolutionAlgebra_idealQuotient (annihilator_isTwoSidedIdealSubmodule ℝ _) h))
/-- At `ε = 0`, `DeformedMendelian3DAlg ℂ 0` is not an evolution algebra. -/
theorem deformedMendelian3D_complex_not_isEvolutionAlgebra_zero :
    ¬EvolutionAlgebra.IsEvolutionAlgebra ℂ (DeformedMendelian3DAlg ℂ 0) := fun h ↦
  mendelian_complex_not_isEvolutionAlgebra
    ((EvolutionAlgebra.isEvolutionAlgebra_congr
      (deformedMendelian3DZeroAnnihilatorQuotientEquiv ℂ)).mp
      (isEvolutionAlgebra_annihilatorQuotient_of_isEvolutionAlgebra h))
/-- **Unlabelled 3D Example** (real case): `DeformedMendelian3DAlg ℝ ε` is an evolution algebra
iff `ε ≠ 0`. -/
theorem deformedMendelian3D_real_isEvolutionAlgebra_iff (ε : ℝ) :
    EvolutionAlgebra.IsEvolutionAlgebra ℝ (DeformedMendelian3DAlg ℝ ε) ↔ ε ≠ 0 :=
  ⟨fun h h0 ↦ by subst h0; exact deformedMendelian3D_real_not_isEvolutionAlgebra_zero h,
   deformedMendelian3D_isEvolutionAlgebra_of_ne_zero ℝ⟩
/-- **Unlabelled 3D Example** (complex case): `DeformedMendelian3DAlg ℂ ε` is an evolution algebra
iff `ε ≠ 0`. -/
theorem deformedMendelian3D_complex_isEvolutionAlgebra_iff (ε : ℂ) :
    EvolutionAlgebra.IsEvolutionAlgebra ℂ (DeformedMendelian3DAlg ℂ ε) ↔ ε ≠ 0 :=
  ⟨fun h h0 ↦ by subst h0; exact deformedMendelian3D_complex_not_isEvolutionAlgebra_zero h,
   deformedMendelian3D_isEvolutionAlgebra_of_ne_zero ℂ⟩
end ExampleDeformedMendelian3D

end Papers.arxiv_2102_04493
