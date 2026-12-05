module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jobir Adashev, Ivan Kaygorodov, Abror
   Khudoyberdiyev, Aloberdi Sattarov, "The algebraic and geometric classification of nilpotent
   left-symmetric algebras", arXiv:2106.00336, https://arxiv.org/abs/2106.00336, DOI:
   https://doi.org/10.1016/j.geomphys.2021.104287. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_00336.CentralExtensionsHigh
public import Papers.arxiv_2106_00336.CentralExtensionsLow
public import Papers.arxiv_2106_00336.CentralExtensionsParam
public import Papers.arxiv_2106_00336.CentralExtensionsParam05

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pairwise Distinctness and Exact Coincidences for Theorem A

Complements `ClassificationA.lean` (`arXiv:2106.00336`) by proving:
1. All 24 families `L^4_{01}`–`L^4_{24}` belong to `nilpotentLeftSymmVariety ℂ 4` and are
   non-isomorphic to every algebra in `nilpotentNovikovVariety ℂ 4`.
2. Pairwise separation of the 3D bases `L^{3*}_{01}`, `L^{3*}_{02}`, `L^{3*}_{03}`,
   `L^{3*}_{04}(λ)`, `L^{3*}_{05}`, and `L^{3*}_{06}(λ)`, plus full parameter invariance on
   `L^{3*}_{04}(λ)` and `L^{3*}_{06}(λ)`.
3. Lifting base separation across `AnnihilatorQuotient`, intra-orbit separation of
   `L^4_{11}(1/4)`–`L^4_{14}(1/4)`, and the complete isomorphism classification among all 24
   non-Novikov families (recording `L^4_{13}(1/4) = L^4_{15}(1/4)`,
   `L^4_{14}(1/4) = L^4_{16}(1/4)`, and `L^4_{21}(-α) ≅ L^4_{21}(α)`).

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety
open scoped Papers.arxiv_2106_00336

public section

/-! ### 1. Separation from Novikov Algebras and Membership Summary -/

section NonNovikovSummary

/-- No algebra outside `nilpotentNovikovVariety ℂ 4` can be isomorphic to one inside it. -/
theorem not_isomorphic_of_not_mem_nilpotentNovikovVariety {c d : AlgStruct ℂ 4}
    (hc : c ∉ nilpotentNovikovVariety ℂ 4) (hd : d ∈ nilpotentNovikovVariety ℂ 4) :
    ¬ Isomorphic c d := by
  rintro ⟨g, rfl⟩
  exact hc ((isInvariant_nilpotentNovikovVariety g c).mp hd)

/-- Indexed model enumeration for the 24 non-Novikov families in Theorem A. -/
inductive NonNovikovFamily : Type where
  | L01 | L02 | L03 | L04 | L05 | L06 | L07 | L08 | L09 | L10
  | L11 (lam : ℂ) (hlam : lam ≠ 0)
  | L12 (lam : ℂ) (hlam : lam ≠ 0)
  | L13 (lam : ℂ) (hlam : lam ≠ 0)
  | L14 (lam : ℂ) (hlam : lam ≠ 0)
  | L15 (lam : ℂ) (hlam : lam ≠ 0)
  | L16 (lam : ℂ) (hlam : lam ≠ 0)
  | L17 (alpha : ℂ)
  | L18 | L19 | L20
  | L21 (alpha : ℂ)
  | L22 (alpha : ℂ)
  | L23 (lam alpha : ℂ)
  | L24 (lam : ℂ) (h0 : lam ≠ 0) (h1 : lam ≠ 1)

/-- The `AlgStruct ℂ 4` model associated with each `NonNovikovFamily` index. -/
noncomputable def NonNovikovFamily.toAlgStruct : NonNovikovFamily → AlgStruct ℂ 4
  | .L01 => L4_01 | .L02 => L4_02 | .L03 => L4_03 | .L04 => L4_04
  | .L05 => L4_05 | .L06 => L4_06 | .L07 => L4_07 | .L08 => L4_08
  | .L09 => L4_09 | .L10 => L4_10
  | .L11 lam _ => L4_11 lam | .L12 lam _ => L4_12 lam
  | .L13 lam _ => L4_13 lam | .L14 lam _ => L4_14 lam
  | .L15 lam _ => L4_15 lam | .L16 lam _ => L4_16 lam
  | .L17 alpha => L4_17 alpha
  | .L18 => L4_18 | .L19 => L4_19 | .L20 => L4_20
  | .L21 alpha => L4_21 alpha
  | .L22 alpha => L4_22 alpha
  | .L23 lam alpha => L4_23 lam alpha
  | .L24 lam _ _ => L4_24 lam

/-- Every model in Theorem A lies in `nilpotentLeftSymmVariety ℂ 4` and is not Novikov. -/
theorem nonNovikovFamily_mem_and_not_novikov (f : NonNovikovFamily) :
    f.toAlgStruct ∈ nilpotentLeftSymmVariety ℂ 4 ∧
      f.toAlgStruct ∉ nilpotentNovikovVariety ℂ 4 := by
  cases f with
  | L01 => exact ⟨L4_01_mem_nilpotentLeftSymmVariety, L4_01_not_mem_nilpotentNovikovVariety⟩
  | L02 => exact ⟨L4_02_mem_nilpotentLeftSymmVariety, L4_02_not_mem_nilpotentNovikovVariety⟩
  | L03 => exact ⟨L4_03_mem_nilpotentLeftSymmVariety, L4_03_not_mem_nilpotentNovikovVariety⟩
  | L04 => exact ⟨L4_04_mem_nilpotentLeftSymmVariety, L4_04_not_mem_nilpotentNovikovVariety⟩
  | L05 => exact ⟨L4_05_mem_nilpotentLeftSymmVariety, L4_05_not_mem_nilpotentNovikovVariety⟩
  | L06 => exact ⟨L4_06_mem_nilpotentLeftSymmVariety, L4_06_not_mem_nilpotentNovikovVariety⟩
  | L07 => exact ⟨L4_07_mem_nilpotentLeftSymmVariety, L4_07_not_mem_nilpotentNovikovVariety⟩
  | L08 => exact ⟨L4_08_mem_nilpotentLeftSymmVariety, L4_08_not_mem_nilpotentNovikovVariety⟩
  | L09 => exact ⟨L4_09_mem_nilpotentLeftSymmVariety, L4_09_not_mem_nilpotentNovikovVariety⟩
  | L10 => exact ⟨L4_10_mem_nilpotentLeftSymmVariety, L4_10_not_mem_nilpotentNovikovVariety⟩
  | L11 lam h =>
    exact ⟨L4_11_mem_nilpotentLeftSymmVariety lam, L4_11_not_mem_nilpotentNovikovVariety h⟩
  | L12 lam h =>
    exact ⟨L4_12_mem_nilpotentLeftSymmVariety lam, L4_12_not_mem_nilpotentNovikovVariety h⟩
  | L13 lam h =>
    exact ⟨L4_13_mem_nilpotentLeftSymmVariety lam, L4_13_not_mem_nilpotentNovikovVariety h⟩
  | L14 lam h =>
    exact ⟨L4_14_mem_nilpotentLeftSymmVariety lam, L4_14_not_mem_nilpotentNovikovVariety h⟩
  | L15 lam h =>
    exact ⟨L4_15_mem_nilpotentLeftSymmVariety lam, L4_15_not_mem_nilpotentNovikovVariety h⟩
  | L16 lam h =>
    exact ⟨L4_16_mem_nilpotentLeftSymmVariety lam, L4_16_not_mem_nilpotentNovikovVariety h⟩
  | L17 a => exact ⟨L4_17_mem_nilpotentLeftSymmVariety a, L4_17_not_mem_nilpotentNovikovVariety a⟩
  | L18 => exact ⟨L4_18_mem_nilpotentLeftSymmVariety, L4_18_not_mem_nilpotentNovikovVariety⟩
  | L19 => exact ⟨L4_19_mem_nilpotentLeftSymmVariety, L4_19_not_mem_nilpotentNovikovVariety⟩
  | L20 => exact ⟨L4_20_mem_nilpotentLeftSymmVariety, L4_20_not_mem_nilpotentNovikovVariety⟩
  | L21 a => exact ⟨L4_21_mem_nilpotentLeftSymmVariety a, L4_21_not_mem_nilpotentNovikovVariety a⟩
  | L22 a => exact ⟨L4_22_mem_nilpotentLeftSymmVariety a, L4_22_not_mem_nilpotentNovikovVariety a⟩
  | L23 l a =>
    exact ⟨L4_23_mem_nilpotentLeftSymmVariety l a, L4_23_not_mem_nilpotentNovikovVariety l a⟩
  | L24 l h0 h1 =>
    exact ⟨L4_24_mem_nilpotentLeftSymmVariety l, L4_24_not_mem_nilpotentNovikovVariety h0 h1⟩

/-- Every non-Novikov model in Theorem A is non-isomorphic to every nilpotent Novikov algebra. -/
theorem nonNovikovFamily_not_isomorphic_novikov (f : NonNovikovFamily) {d : AlgStruct ℂ 4}
    (hd : d ∈ nilpotentNovikovVariety ℂ 4) : ¬ Isomorphic f.toAlgStruct d :=
  not_isomorphic_of_not_mem_nilpotentNovikovVariety
    (nonNovikovFamily_mem_and_not_novikov f).2 hd

end NonNovikovSummary

/-! ### 2. 3D Base Separation and Parameter Invariance -/

section BaseSeparation

private lemma basisElem_ne_zero {n : ℕ} {c : AlgStruct ℂ n} (i : Fin n) :
    c.basisElem i ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun v : c.Alg ↦ v.val i) h
  simp at h1

private lemma finrank_annihilator_of_algEquiv {A B : Type*}
    [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NonUnitalNonAssocRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (e : A ≃ₙₐ[ℂ] B) :
    Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ A) =
      Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ B) := by
  rw [← NonAssocAlgebra.annihilator_map e,
    LinearEquiv.finrank_map_eq (NonAssocAlgebra.toLinearEquiv e)]

private lemma L3s_01_finrank_annihilator :
    Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ L3s_01.Alg) = 2 := by
  rw [L3s_01_annihilator]
  have hli : LinearIndependent ℂ ![L3s_01.basisElem 1, L3s_01.basisElem 2] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h1 := congrArg (fun v : L3s_01.Alg ↦ v.val 1) hg
    have h2 := congrArg (fun v : L3s_01.Alg ↦ v.val 2) hg
    simp only [Fin.sum_univ_two, LinearMap.BilinAlg.add_val, LinearMap.BilinAlg.smul_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, AlgStruct.basisElem_val, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, LinearMap.BilinAlg.zero_val, Pi.zero_apply] at h1 h2
    fin_cases i
    · simpa using h1
    · simpa using h2
  have hspan : Submodule.span ℂ {L3s_01.basisElem 1, L3s_01.basisElem 2} =
      Submodule.span ℂ (Set.range ![L3s_01.basisElem 1, L3s_01.basisElem 2]) := by
    congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]; tauto
  rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_annihilator_span_singleton {c : AlgStruct ℂ 3}
    (h : NonAssocAlgebra.annihilator ℂ c.Alg = Submodule.span ℂ {c.basisElem 2}) :
    Module.finrank ℂ (NonAssocAlgebra.annihilator ℂ c.Alg) = 1 := by
  rw [h, finrank_span_singleton (basisElem_ne_zero 2)]

private lemma L3s_02_step2 :
    ∀ x y z : L3s_02.Alg, (x * y) * z = 0 ∧ x * (y * z) = 0 := fun x y z ↦ by
  constructor <;> ext k <;> fin_cases k <;>
    simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]

private lemma L3s_03_step2 :
    ∀ x y z : L3s_03.Alg, (x * y) * z = 0 ∧ x * (y * z) = 0 := fun x y z ↦ by
  constructor <;> ext k <;> fin_cases k <;>
    simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]

private lemma L3s_04_step2 (lam : ℂ) :
    ∀ x y z : (L3s_04 lam).Alg, (x * y) * z = 0 ∧ x * (y * z) = 0 := fun x y z ↦ by
  constructor <;> ext k <;> fin_cases k <;>
    simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]

private lemma L3s_05_right_zero : ∀ x y z : L3s_05.Alg, x * (y * z) = 0 := fun x y z ↦ by
  ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]

private lemma L3s_05_not_step2 :
    ¬ (∀ x y z : L3s_05.Alg, (x * y) * z = 0 ∧ x * (y * z) = 0) := by
  intro h
  have h1 := congrArg (fun v : L3s_05.Alg ↦ v.val 2)
    (h (L3s_05.basisElem 0) (L3s_05.basisElem 0) (L3s_05.basisElem 0)).1
  simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three] at h1

private lemma L3s_06_not_right_zero (lam : ℂ) :
    ¬ (∀ x y z : (L3s_06 lam).Alg, x * (y * z) = 0) := by
  intro h
  have h1 := congrArg (fun v : (L3s_06 lam).Alg ↦ v.val 2)
    (h ((L3s_06 lam).basisElem 0) ((L3s_06 lam).basisElem 0) ((L3s_06 lam).basisElem 0))
  simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three] at h1

private lemma L3s_02_comm : ∀ x y : L3s_02.Alg, x * y = y * x := fun x y ↦ by
  ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]; ring

private lemma L3s_03_not_comm : ¬ (∀ x y : L3s_03.Alg, x * y = y * x) := by
  intro h
  have h1 := congrArg (fun v : L3s_03.Alg ↦ v.val 2)
    (h (L3s_03.basisElem 0) (L3s_03.basisElem 1))
  simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three] at h1
  norm_num at h1

private lemma L3s_04_not_comm (lam : ℂ) : ¬ (∀ x y : (L3s_04 lam).Alg, x * y = y * x) := by
  intro h
  have h1 := congrArg (fun v : (L3s_04 lam).Alg ↦ v.val 2)
    (h ((L3s_04 lam).basisElem 0) ((L3s_04 lam).basisElem 1))
  simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three] at h1

private lemma L3s_03_alt : ∀ x : L3s_03.Alg, x * x = 0 := fun x ↦ by
  ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]; ring

private lemma L3s_04_not_alt (lam : ℂ) : ¬ (∀ x : (L3s_04 lam).Alg, x * x = 0) := by
  intro h
  have h1 := congrArg (fun v : (L3s_04 lam).Alg ↦ v.val 2) (h ((L3s_04 lam).basisElem 1))
  simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three] at h1

private lemma step2_congr {A B : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [NonUnitalNonAssocRing B] [Module ℂ B] (e : A ≃ₙₐ[ℂ] B)
    (h : ∀ x y z : A, (x * y) * z = 0 ∧ x * (y * z) = 0) :
    ∀ x y z : B, (x * y) * z = 0 ∧ x * (y * z) = 0 := fun x y z ↦ by
  have hx := h (e.symm x) (e.symm y) (e.symm z)
  exact ⟨e.symm.injective (by simp only [map_mul, map_zero]; exact hx.1),
    e.symm.injective (by simp only [map_mul, map_zero]; exact hx.2)⟩

private lemma right_zero_congr {A B : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [NonUnitalNonAssocRing B] [Module ℂ B] (e : A ≃ₙₐ[ℂ] B)
    (h : ∀ x y z : A, x * (y * z) = 0) : ∀ x y z : B, x * (y * z) = 0 := fun x y z ↦
  e.symm.injective (by simp only [map_mul, map_zero]; exact h (e.symm x) (e.symm y) (e.symm z))

private lemma comm_congr {A B : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [NonUnitalNonAssocRing B] [Module ℂ B] (e : A ≃ₙₐ[ℂ] B)
    (h : ∀ x y : A, x * y = y * x) : ∀ x y : B, x * y = y * x := fun x y ↦
  e.symm.injective (by simp only [map_mul]; exact h (e.symm x) (e.symm y))

private lemma alt_congr {A B : Type*} [NonUnitalNonAssocRing A] [Module ℂ A]
    [NonUnitalNonAssocRing B] [Module ℂ B] (e : A ≃ₙₐ[ℂ] B)
    (h : ∀ x : A, x * x = 0) : ∀ x : B, x * x = 0 := fun x ↦
  e.symm.injective (by simp only [map_mul, map_zero]; exact h (e.symm x))

/-- Parameter invariance for `L^{3*}_{04}(λ)`: `L^{3*}_{04}(λ₁) ≅ L^{3*}_{04}(λ₂)` iff
`λ₁ = λ₂`. -/
theorem L3s_04_isomorphic_iff (lam₁ lam₂ : ℂ) :
    Isomorphic (L3s_04 lam₁) (L3s_04 lam₂) ↔ lam₁ = lam₂ := by
  refine ⟨fun hiso ↦ ?_, fun h ↦ h ▸ Isomorphic.refl _⟩
  obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
  set u := e ((L3s_04 lam₁).basisElem 0)
  set v := e ((L3s_04 lam₁).basisElem 1)
  have hb01 : (L3s_04 lam₁).basisElem 0 * (L3s_04 lam₁).basisElem 1 = 0 := by
    ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
  have hb10 : (L3s_04 lam₁).basisElem 1 * (L3s_04 lam₁).basisElem 0 =
      (L3s_04 lam₁).basisElem 2 := by
    ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
  have hb00 : (L3s_04 lam₁).basisElem 0 * (L3s_04 lam₁).basisElem 0 =
      lam₁ • ((L3s_04 lam₁).basisElem 1 * (L3s_04 lam₁).basisElem 0) := by
    rw [hb10]; ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
  have hb11 : (L3s_04 lam₁).basisElem 1 * (L3s_04 lam₁).basisElem 1 =
      (L3s_04 lam₁).basisElem 1 * (L3s_04 lam₁).basisElem 0 := by
    rw [hb10]; ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
  have huv : (u * v).val 2 = 0 := by
    have h0 := congrArg e hb01; rw [map_mul, map_zero] at h0
    simpa [u, v] using congrArg (fun x : (L3s_04 lam₂).Alg ↦ x.val 2) h0
  have huu : (u * u).val 2 = lam₁ * (v * u).val 2 := by
    have h0 := congrArg e hb00; rw [map_mul, map_smul, map_mul] at h0
    simpa [u, v] using congrArg (fun x : (L3s_04 lam₂).Alg ↦ x.val 2) h0
  have hvv : (v * v).val 2 = (v * u).val 2 := by
    have h0 := congrArg e hb11; rw [map_mul, map_mul] at h0
    simpa [u, v] using congrArg (fun x : (L3s_04 lam₂).Alg ↦ x.val 2) h0
  have hvu_ne : (v * u).val 2 ≠ 0 := fun hz ↦ by
    have hmul0 : v * u = 0 := by
      ext k; fin_cases k
      · simp [LinearMap.BilinAlg.mul_val]
      · simp [LinearMap.BilinAlg.mul_val]
      · exact hz
    have h0 : (L3s_04 lam₁).basisElem 2 = 0 := e.injective <| by
      simpa [u, v, ← hb10] using hmul0
    exact basisElem_ne_zero 2 h0
  have hpoly : ∀ x y : (L3s_04 lam₂).Alg,
      (x * x).val 2 * (y * y).val 2 - (x * y).val 2 * (y * x).val 2 =
        lam₂ * ((y * x).val 2 - (x * y).val 2) ^ 2 := fun x y ↦ by
    simp [LinearMap.BilinAlg.mul_val, AlgStruct.toBilinMap_apply, Fin.sum_univ_three]
    ring
  have hEq := hpoly u v
  rw [huv, huu, hvv] at hEq
  have hw2 : ((v * u).val 2) ^ 2 ≠ 0 := pow_ne_zero 2 hvu_ne
  exact mul_right_cancel₀ hw2 (by linear_combination hEq)

/-- Parameter invariance for `L^{3*}_{06}(λ)`: `L^{3*}_{06}(λ₁) ≅ L^{3*}_{06}(λ₂)` iff
`λ₁ = λ₂`. -/
theorem L3s_06_isomorphic_iff (lam₁ lam₂ : ℂ) :
    Isomorphic (L3s_06 lam₁) (L3s_06 lam₂) ↔ lam₁ = lam₂ := by
  refine ⟨fun hiso ↦ ?_, fun h ↦ h ▸ Isomorphic.refl _⟩
  obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
  have hlaw (l : ℂ) (x y z : (L3s_06 l).Alg) : (x * y) * z = l • (x * (y * z)) := by
    ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]; ring
  set u := e ((L3s_06 lam₁).basisElem 0)
  have he1 : (u * u) * u = lam₁ • (u * (u * u)) := by
    have h0 := congrArg e (hlaw lam₁ ((L3s_06 lam₁).basisElem 0)
      ((L3s_06 lam₁).basisElem 0) ((L3s_06 lam₁).basisElem 0))
    simpa [u] using h0
  have hne : u * (u * u) ≠ 0 := fun h0 ↦ by
    have hb : (L3s_06 lam₁).basisElem 2 = 0 := e.injective <| by
      have hmul : (L3s_06 lam₁).basisElem 0 *
          ((L3s_06 lam₁).basisElem 0 * (L3s_06 lam₁).basisElem 0) =
          (L3s_06 lam₁).basisElem 2 := by
        ext k; fin_cases k <;> simp [LinearMap.BilinAlg.mul_val, Fin.sum_univ_three]
      simpa [u, ← hmul] using h0
    exact basisElem_ne_zero 2 hb
  have hsub : (lam₁ - lam₂) • (u * (u * u)) = 0 := by
    rw [sub_smul, ← he1, ← hlaw lam₂ u u u, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)

/-- Distinct 3D bases among `{L^{3*}_{01}, ..., L^{3*}_{06}(λ)}` are never isomorphic. -/
inductive Base3DKind where
  | b01 | b02 | b03 | b04 (lam : ℂ) | b05 | b06 (lam : ℂ)

/-- Map `Base3DKind` to `AlgStruct ℂ 3`. -/
def Base3DKind.toAlgStruct : Base3DKind → AlgStruct ℂ 3
  | .b01 => L3s_01 | .b02 => L3s_02 | .b03 => L3s_03
  | .b04 lam => L3s_04 lam | .b05 => L3s_05 | .b06 lam => L3s_06 lam

/-- Exact isomorphism criterion for `Base3DKind`. -/
theorem base3DKind_isomorphic_iff (k₁ k₂ : Base3DKind) :
    Isomorphic k₁.toAlgStruct k₂.toAlgStruct ↔ k₁ = k₂ := by
  refine ⟨fun hiso ↦ ?_, fun h ↦ h ▸ Isomorphic.refl _⟩
  obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp hiso
  cases k₁ <;> cases k₂
  all_goals dsimp [Base3DKind.toAlgStruct] at e
  · rfl
  · exfalso; have h := finrank_annihilator_of_algEquiv e
    rw [L3s_01_finrank_annihilator, finrank_annihilator_span_singleton (L3s_02_annihilator)] at h
    omega
  · exfalso; have h := finrank_annihilator_of_algEquiv e
    rw [L3s_01_finrank_annihilator, finrank_annihilator_span_singleton (L3s_03_annihilator)] at h
    omega
  · exfalso; have h := finrank_annihilator_of_algEquiv e
    rw [L3s_01_finrank_annihilator,
      finrank_annihilator_span_singleton (L3s_04_annihilator _)] at h
    omega
  · exfalso; have h := finrank_annihilator_of_algEquiv e
    rw [L3s_01_finrank_annihilator, finrank_annihilator_span_singleton (L3s_05_annihilator)] at h
    omega
  · exfalso; have h := finrank_annihilator_of_algEquiv e
    rw [L3s_01_finrank_annihilator,
      finrank_annihilator_span_singleton (L3s_06_annihilator _)] at h
    omega
  · exfalso; have h := finrank_annihilator_of_algEquiv e
    rw [finrank_annihilator_span_singleton (L3s_02_annihilator), L3s_01_finrank_annihilator] at h
    omega
  · rfl
  · exact absurd (comm_congr e L3s_02_comm) L3s_03_not_comm
  · exact absurd (comm_congr e L3s_02_comm) (L3s_04_not_comm _)
  · exact absurd (step2_congr e L3s_02_step2) L3s_05_not_step2
  · exact absurd (fun x y z ↦ (step2_congr e L3s_02_step2 x y z).2) (L3s_06_not_right_zero _)
  · exfalso; have h := finrank_annihilator_of_algEquiv e
    rw [finrank_annihilator_span_singleton (L3s_03_annihilator), L3s_01_finrank_annihilator] at h
    omega
  · exact absurd (comm_congr e.symm L3s_02_comm) L3s_03_not_comm
  · rfl
  · exact absurd (alt_congr e L3s_03_alt) (L3s_04_not_alt _)
  · exact absurd (step2_congr e L3s_03_step2) L3s_05_not_step2
  · exact absurd (fun x y z ↦ (step2_congr e L3s_03_step2 x y z).2) (L3s_06_not_right_zero _)
  · exfalso; have h := finrank_annihilator_of_algEquiv e
    rw [finrank_annihilator_span_singleton (L3s_04_annihilator _),
      L3s_01_finrank_annihilator] at h
    omega
  · exact absurd (comm_congr e.symm L3s_02_comm) (L3s_04_not_comm _)
  · exact absurd (alt_congr e.symm L3s_03_alt) (L3s_04_not_alt _)
  · congr 1; exact (L3s_04_isomorphic_iff _ _).mp (isomorphic_iff_nonempty_algEquiv.mpr ⟨e⟩)
  · exact absurd (step2_congr e (L3s_04_step2 _)) L3s_05_not_step2
  · exact absurd (fun x y z ↦ (step2_congr e (L3s_04_step2 _) x y z).2)
      (L3s_06_not_right_zero _)
  · exfalso; have h := finrank_annihilator_of_algEquiv e
    rw [finrank_annihilator_span_singleton (L3s_05_annihilator), L3s_01_finrank_annihilator] at h
    omega
  · exact absurd (step2_congr e.symm L3s_02_step2) L3s_05_not_step2
  · exact absurd (step2_congr e.symm L3s_03_step2) L3s_05_not_step2
  · exact absurd (step2_congr e.symm (L3s_04_step2 _)) L3s_05_not_step2
  · rfl
  · exact absurd (right_zero_congr e L3s_05_right_zero) (L3s_06_not_right_zero _)
  · exfalso; have h := finrank_annihilator_of_algEquiv e
    rw [finrank_annihilator_span_singleton (L3s_06_annihilator _),
      L3s_01_finrank_annihilator] at h
    omega
  · exact absurd (fun x y z ↦ (step2_congr e.symm L3s_02_step2 x y z).2)
      (L3s_06_not_right_zero _)
  · exact absurd (fun x y z ↦ (step2_congr e.symm L3s_03_step2 x y z).2)
      (L3s_06_not_right_zero _)
  · exact absurd (fun x y z ↦ (step2_congr e.symm (L3s_04_step2 _) x y z).2)
      (L3s_06_not_right_zero _)
  · exact absurd (right_zero_congr e.symm L3s_05_right_zero) (L3s_06_not_right_zero _)
  · congr 1; exact (L3s_06_isomorphic_iff _ _).mp (isomorphic_iff_nonempty_algEquiv.mpr ⟨e⟩)

end BaseSeparation

/-! ### 3. Lifting Base Separation and `λ = 1/4` Separation -/

section ModelDistinctness

private lemma annEquiv_of_nonNovikovRep
    {b : AlgStruct ℂ 3} {m m' : AlgStruct ℂ 4}
    {W : Grassmannian ℂ 1 (SecondCohomology ℂ b.Alg ℂ)}
    {r : cocycles ℂ b.Alg ℂ}
    (hgood : W ∈ goodGrassmannian ℂ b.Alg 1)
    (hsub : W.submodule = Submodule.span ℂ {cohomMk ℂ b.Alg ℂ r})
    (E : CentralExtension r.1 ≃ₙₐ[ℂ] m'.Alg) (hm : m' = m) :
    Nonempty (AnnihilatorQuotient ℂ m.Alg ≃ₙₐ[ℂ] b.Alg) := by
  subst hm
  have hAnn : NonAssocAlgebra.annihilator ℂ b.Alg ⊓ annihilatorBilin ℂ r.1 = ⊥ := by
    rw [inf_comm, ← iInf_const (ι := Fin 1) (a := annihilatorBilin ℂ r.1)]
    change (⨅ _ : Fin 1, annihilatorBilin ℂ r.1) ⊓ NonAssocAlgebra.annihilator ℂ b.Alg = ⊥
    rw [← cohomAnnihilator_span_eq, Set.range_unique, ← hsub]
    exact mem_goodGrassmannian_iff.mp hgood
  exact ⟨equivAnnihilatorQuotientOfCentralExtension hAnn E.symm⟩

private noncomputable def annihilatorQuotient_equiv_of_algEquiv {A B : Type*}
    [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NonUnitalNonAssocRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (e : A ≃ₙₐ[ℂ] B) : AnnihilatorQuotient ℂ A ≃ₙₐ[ℂ] AnnihilatorQuotient ℂ B :=
  AnnihilatorQuotient.equivOfSurjective ℂ A
    ((AnnihilatorQuotient.mkAlgHom ℂ B).comp e.toNonUnitalAlgHom)
    (AnnihilatorQuotient.mkAlgHom_surjective.comp e.surjective) fun x ↦ by
      change AnnihilatorQuotient.mkAlgHom ℂ B (e x) = 0 ↔ _
      rw [AnnihilatorQuotient.mkAlgHom_eq_zero_iff, ← NonAssocAlgebra.annihilator_map e]
      exact ⟨fun h ↦ by rcases Submodule.mem_map.mp h with ⟨y, hy, hyx⟩
                        exact e.injective hyx ▸ hy,
        Submodule.mem_map_of_mem⟩

/-- Underlying 3D base kind for each `NonNovikovFamily`. -/
def NonNovikovFamily.baseKind : NonNovikovFamily → Base3DKind
  | .L01 | .L02 | .L03 | .L04 => .b01
  | .L05 | .L06 | .L07 | .L08 => .b02
  | .L09 | .L10 => .b03
  | .L11 lam _ | .L12 lam _ | .L13 lam _ | .L14 lam _ | .L15 lam _ | .L16 lam _ => .b04 lam
  | .L17 _ | .L18 | .L19 | .L20 | .L21 _ => .b05
  | .L22 _ => .b06 0
  | .L23 lam _ | .L24 lam _ _ => .b06 lam

private lemma nonNovikovFamily_annQuot (f : NonNovikovFamily) :
    Nonempty (AnnihilatorQuotient ℂ f.toAlgStruct.Alg ≃ₙₐ[ℂ] f.baseKind.toAlgStruct.Alg) := by
  cases f with
  | L01 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_01.Alg 1) ▸ Or.inr (L3s_01_W_mem 0))
        (L3s_01_W_submodule 0) (L3s_01_centralExtension_equiv_model 0) (L3s_01_model_apply 0)
  | L02 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_01.Alg 1) ▸ Or.inr (L3s_01_W_mem 1))
        (L3s_01_W_submodule 1) (L3s_01_centralExtension_equiv_model 1) (L3s_01_model_apply 1)
  | L03 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_01.Alg 1) ▸ Or.inr (L3s_01_W_mem 2))
        (L3s_01_W_submodule 2) (L3s_01_centralExtension_equiv_model 2) (L3s_01_model_apply 2)
  | L04 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_01.Alg 1) ▸ Or.inr (L3s_01_W_mem 3))
        (L3s_01_W_submodule 3) (L3s_01_centralExtension_equiv_model 3) (L3s_01_model_apply 3)
  | L05 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_02.Alg 1) ▸ Or.inr (L3s_02_W_mem 0))
        (L3s_02_W_submodule 0) (L3s_02_centralExtension_equiv_model 0) (L3s_02_model_apply 0)
  | L06 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_02.Alg 1) ▸ Or.inr (L3s_02_W_mem 1))
        (L3s_02_W_submodule 1) (L3s_02_centralExtension_equiv_model 1) (L3s_02_model_apply 1)
  | L07 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_02.Alg 1) ▸ Or.inr (L3s_02_W_mem 2))
        (L3s_02_W_submodule 2) (L3s_02_centralExtension_equiv_model 2) (L3s_02_model_apply 2)
  | L08 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_02.Alg 1) ▸ Or.inr (L3s_02_W_mem 3))
        (L3s_02_W_submodule 3) (L3s_02_centralExtension_equiv_model 3) (L3s_02_model_apply 3)
  | L09 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_03.Alg 1) ▸ Or.inr (L3s_03_W_mem 0))
        (L3s_03_W_submodule 0) (L3s_03_centralExtension_equiv_model 0) (L3s_03_model_apply 0)
  | L10 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_03.Alg 1) ▸ Or.inr (L3s_03_W_mem 1))
        (L3s_03_W_submodule 1) (L3s_03_centralExtension_equiv_model 1) (L3s_03_model_apply 1)
  | L11 lam h =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ (L3s_04 lam).Alg 1) ▸
          Or.inr (L3s_04_W_mem h 0))
        (L3s_04_W_submodule h 0) (L3s_04_centralExtension_equiv_model lam 0)
        (L3s_04_model_apply lam 0)
  | L12 lam h =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ (L3s_04 lam).Alg 1) ▸
          Or.inr (L3s_04_W_mem h 1))
        (L3s_04_W_submodule h 1) (L3s_04_centralExtension_equiv_model lam 1)
        (L3s_04_model_apply lam 1)
  | L13 lam h =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ (L3s_04 lam).Alg 1) ▸
          Or.inr (L3s_04_W_mem h 2))
        (L3s_04_W_submodule h 2) (L3s_04_centralExtension_equiv_model lam 2)
        (L3s_04_model_apply lam 2)
  | L14 lam h =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ (L3s_04 lam).Alg 1) ▸
          Or.inr (L3s_04_W_mem h 3))
        (L3s_04_W_submodule h 3) (L3s_04_centralExtension_equiv_model lam 3)
        (L3s_04_model_apply lam 3)
  | L15 lam h =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ (L3s_04 lam).Alg 1) ▸
          Or.inr (L3s_04_W_mem h 4))
        (L3s_04_W_submodule h 4) (L3s_04_centralExtension_equiv_model lam 4)
        (L3s_04_model_apply lam 4)
  | L16 lam h =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ (L3s_04 lam).Alg 1) ▸
          Or.inr (L3s_04_W_mem h 5))
        (L3s_04_W_submodule h 5) (L3s_04_centralExtension_equiv_model lam 5)
        (L3s_04_model_apply lam 5)
  | L17 a =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_05.Alg 1) ▸ Or.inr (L3s_05_W17_mem a))
        (L3s_05_W17_submodule a) (L3s_05_centralExtension_equiv_L4_17 a) rfl
  | L18 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_05.Alg 1) ▸ Or.inr L3s_05_W18_mem)
        L3s_05_W18_submodule L3s_05_centralExtension_equiv_L4_18 rfl
  | L19 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_05.Alg 1) ▸ Or.inr L3s_05_W19_mem)
        L3s_05_W19_submodule L3s_05_centralExtension_equiv_L4_19 rfl
  | L20 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_05.Alg 1) ▸ Or.inr L3s_05_W20_mem)
        L3s_05_W20_submodule L3s_05_centralExtension_equiv_L4_20 rfl
  | L21 a =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ L3s_05.Alg 1) ▸ Or.inr (L3s_05_W21_mem a))
        (L3s_05_W21_submodule a) (L3s_05_centralExtension_equiv_L4_21 a) rfl
  | L22 a =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ (L3s_06 0).Alg 1) ▸
          Or.inr (L3s_06_W22_mem a))
        (L3s_06_W22_submodule a) (L3s_06_centralExtension_equiv_L4_22 a) rfl
  | L23 l a =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ (L3s_06 l).Alg 1) ▸
          Or.inr (L3s_06_W23_mem l a))
        (L3s_06_W23_submodule l a) (L3s_06_centralExtension_equiv_L4_23 l a) rfl
  | L24 l h0 h1 =>
      exact annEquiv_of_nonNovikovRep
        ((novikovGoodGrassmannian_union_nonNovikov ℂ (L3s_06 l).Alg 1) ▸
          Or.inr (L3s_06_W24_mem h0 h1))
        (L3s_06_W24_submodule h0 h1) (L3s_06_centralExtension_equiv_L4_24 l) rfl

/-- Any isomorphism between two 4D Theorem A models forces their 3D bases to be equal. -/
theorem baseKind_eq_of_isomorphic {f₁ f₂ : NonNovikovFamily}
    (h : Isomorphic f₁.toAlgStruct f₂.toAlgStruct) : f₁.baseKind = f₂.baseKind := by
  obtain ⟨e⟩ := isomorphic_iff_nonempty_algEquiv.mp h
  obtain ⟨E₁⟩ := nonNovikovFamily_annQuot f₁
  obtain ⟨E₂⟩ := nonNovikovFamily_annQuot f₂
  exact (base3DKind_isomorphic_iff _ _).mp <| isomorphic_iff_nonempty_algEquiv.mpr
    ⟨E₁.symm.trans ((annihilatorQuotient_equiv_of_algEquiv e).trans E₂)⟩

private lemma L3s_04_quarter_invariants {i j : Fin 4}
    (horb : cohomOrbit ℂ (L3s_04 (1 / 4 : ℂ)).Alg 1
        (L3s_04_W (by norm_num : (1 / 4 : ℂ) ≠ 0) ⟨i.1, by omega⟩) =
      cohomOrbit ℂ (L3s_04 (1 / 4 : ℂ)).Alg 1
        (L3s_04_W (by norm_num : (1 / 4 : ℂ) ≠ 0) ⟨j.1, by omega⟩)) :
    let αi := L3s_04_paperCoords (1 / 4) (L3s_04_rep (1 / 4) ⟨i.1, by omega⟩).1
    let αj := L3s_04_paperCoords (1 / 4) (L3s_04_rep (1 / 4) ⟨j.1, by omega⟩).1
    (αi 3 ^ 2 - αi 3 * αi 4 + (1 / 4) * αi 4 ^ 2 = 0 ↔
      αj 3 ^ 2 - αj 3 * αj 4 + (1 / 4) * αj 4 ^ 2 = 0) ∧
    (αi 3 = 0 → αj 3 = 0 → (αi 0 = 0 ↔ αj 0 = 0)) ∧
    (αi 0 = 0 → αi 1 = 0 → αj 0 = 0 → αj 1 = 0 →
      (αi 2 * αi 3 * (αi 3 - (1 / 4) * αi 4) = 0 ↔
        αj 2 * αj 3 * (αj 3 - (1 / 4) * αj 4) = 0)) := by
  have hq : (1 / 4 : ℂ) ≠ 0 := by norm_num
  set ri := L3s_04_rep (1 / 4) ⟨i.1, by omega⟩
  set rj := L3s_04_rep (1 / 4) ⟨j.1, by omega⟩
  have hri : cohomMk ℂ (L3s_04 (1 / 4)).Alg ℂ ri ≠ 0 := by
    intro h
    have hco := congrArg (L3s_04_cohomEquiv (1 / 4)) h
    rw [L3s_04_cohomEquiv_mk, map_zero] at hco
    have hp : L3s_04_paperCoords (1 / 4) ri.1 = 0 := by
      ext k; fin_cases k <;>
        simp [L3s_04_paperCoords_apply, congrFun hco 0, congrFun hco 1, congrFun hco 2,
          congrFun hco 3, congrFun hco 4]
    have hrep := L3s_04_paperCoords_rep hq ⟨i.1, by omega⟩
    dsimp only [ri] at hp
    rw [hrep] at hp
    have h4 := congrFun hp 4
    fin_cases i <;> simp at h4
  obtain ⟨φ, hφ⟩ := (cohomOrbit_eq_iff _ _).mp horb
  have hmem : cohomAction φ (cohomMk ℂ (L3s_04 (1 / 4)).Alg ℂ ri) ∈
      (L3s_04_W hq ⟨j.1, by omega⟩).submodule := by
    rw [← hφ, cohomGrassmannAction_submodule]
    exact Submodule.mem_map_of_mem
      ((L3s_04_W_submodule hq ⟨i.1, by omega⟩) ▸ Submodule.subset_span rfl)
  rw [L3s_04_W_submodule, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨a, ha_act⟩
  have ha : a ≠ 0 := fun h0 ↦ hri ((cohomAction (V := ℂ) φ).injective
    (by rw [← ha_act, h0, zero_smul, map_zero]))
  obtain ⟨x, y, z, t, hdet, rfl⟩ := L3s_04_aut_characterization (1 / 4) φ
  have hco := congrArg (L3s_04_cohomEquiv (1 / 4)) ha_act.symm
  rw [map_smul, L3s_04_cohomEquiv_mk, cohomAction_mk, L3s_04_cohomEquiv_mk] at hco
  have hp : L3s_04_paperCoords (1 / 4)
      (cocycleAction (L3s_04_aut (1 / 4) x y z t hdet) ri).1 =
      a • L3s_04_paperCoords (1 / 4) rj.1 := by
    have h0 := congrFun hco 0; have h1 := congrFun hco 1; have h2 := congrFun hco 2
    have h3 := congrFun hco 3; have h4 := congrFun hco 4
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2 h3 h4
    ext k; fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
        L3s_04_paperCoords_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, h0, h1, h2, h3, h4] <;> ring
  rw [L3s_04_paperCoords_cocycleAction hq] at hp
  set αi := L3s_04_paperCoords (1 / 4) ri.1; set αj := L3s_04_paperCoords (1 / 4) rj.1
  set w := x ^ 2 - x * y + (1 / 4 : ℂ) * y ^ 2
  have h0 := (congrFun hp 0).symm; have h1 := (congrFun hp 1).symm
  have h2 := (congrFun hp 2).symm; have h3 := (congrFun hp 3).symm
  have h4 := (congrFun hp 4).symm
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · have hm : a ^ 2 * (αj 3 ^ 2 - αj 3 * αj 4 + (1 / 4) * αj 4 ^ 2) =
        w ^ 3 * (αi 3 ^ 2 - αi 3 * αi 4 + (1 / 4) * αi 4 ^ 2) := by
      rw [show a ^ 2 * (αj 3 ^ 2 - αj 3 * αj 4 + (1 / 4) * αj 4 ^ 2) =
        (a * αj 3) ^ 2 - (a * αj 3) * (a * αj 4) + (1 / 4) * (a * αj 4) ^ 2 by ring, h3, h4]
      dsimp only [w]; ring
    exact ⟨fun hi ↦ mul_left_cancel₀ (pow_ne_zero 2 ha) (by rw [hm, hi, mul_zero]; ring),
      fun hj ↦ mul_left_cancel₀ (pow_ne_zero 3 hdet) (by rw [← hm, hj, mul_zero, mul_zero])⟩
  · intro hi3 hj3
    rw [hi3, hj3, zero_mul, mul_zero, zero_sub] at h3
    have h4mul : (αi 4 * (1 / 4) * y) * w = 0 := by dsimp only [w]; linear_combination h3
    have hy : y = 0 := by
      have hi4 : αi 4 ≠ 0 := by
        dsimp only [αi, ri]; rw [L3s_04_paperCoords_rep hq]; fin_cases i <;> norm_num
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h4mul).resolve_right hdet)).resolve_left
        (mul_ne_zero hi4 (by norm_num))
    have hx : x ≠ 0 := fun hx0 ↦ hdet (by simp [w, hx0, hy])
    have h0' : a * αj 0 = x ^ 2 * αi 0 := by rw [h0, hi3, hy]; ring
    exact ⟨fun hi ↦ (mul_eq_zero.mp (by rw [h0', hi, mul_zero])).resolve_left ha,
      fun hj ↦ (mul_eq_zero.mp (by rw [← h0', hj, mul_zero])).resolve_left (pow_ne_zero 2 hx)⟩
  · intro hi0 hi1 hj0 hj1
    have hm : a ^ 3 * (αj 2 * αj 3 * (αj 3 - (1 / 4) * αj 4)) =
        w ^ 4 * (αi 2 * αi 3 * (αi 3 - (1 / 4) * αi 4)) := by
      rw [show a ^ 3 * (αj 2 * αj 3 * (αj 3 - (1 / 4) * αj 4)) =
          (a * αj 3 - (1 / 4) * (a * αj 4)) *
            ((a * αj 2) * (a * αj 3) - (a * αj 0) * (a * αj 4)) -
            (a * αj 1) * (a * αj 3) ^ 2 by rw [hj0, hj1]; ring, h0, h1, h2, h3, h4, hi0, hi1]
      dsimp only [w]; ring
    exact ⟨fun hi ↦ mul_left_cancel₀ (pow_ne_zero 3 ha) (by rw [hm, hi, mul_zero]; ring),
      fun hj ↦ mul_left_cancel₀ (pow_ne_zero 4 hdet) (by rw [← hm, hj, mul_zero, mul_zero])⟩

/-- At `λ = 1/4`, the four models `L^4_{11}(1/4)`, `L^4_{12}(1/4)`, `L^4_{13}(1/4)`, and
`L^4_{14}(1/4)` are pairwise non-isomorphic. -/
theorem L3s_04_quarter_models_pairwise_not_isomorphic :
    Pairwise fun i j : Fin 4 ↦
      ¬ Isomorphic (L3s_04_model (1 / 4) ⟨i.1, by omega⟩)
        (L3s_04_model (1 / 4) ⟨j.1, by omega⟩) := by
  have hq : (1 / 4 : ℂ) ≠ 0 := by norm_num
  intro i j hij
  apply not_isomorphic_of_cohomOrbit_ne (L3s_04_rep (1 / 4)) (L3s_04_W hq)
    (L3s_04_W_submodule hq)
    (fun k ↦ (novikovGoodGrassmannian_union_nonNovikov ℂ (L3s_04 (1 / 4)).Alg 1) ▸
      Or.inr (L3s_04_W_mem hq k))
    (L3s_04_model (1 / 4)) (fun k ↦ ⟨L3s_04_centralExtension_equiv_model (1 / 4) k⟩)
  intro horb
  obtain ⟨hQ, h01, hI3⟩ := L3s_04_quarter_invariants horb
  have hg0 : Complex.sqrt (1 - 4 * (1 / 4 : ℂ)) = 0 := by norm_num
  have hrep (k : Fin 6) :
      L3s_04_paperCoords (1 / 4) (L3s_04_rep (1 / 4) k).1 = match k with
        | 0 => ![0, 0, 0, 0, 1]
        | 1 => ![1, 0, 0, 0, 1]
        | 2 => ![0, 0, 0, 1 / 2, 1]
        | 3 => ![0, 0, 1, 1 / 2, 1]
        | 4 => ![0, 0, 0, 1 / 2, 1]
        | 5 => ![0, 0, 1, 1 / 2, 1] := by
    have hr := L3s_04_paperCoords_rep hq k
    dsimp only at hr
    rw [hg0] at hr
    fin_cases k <;> rw [hr] <;> ext m <;> fin_cases m <;> norm_num
  fin_cases i <;> fin_cases j <;>
    dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at hQ h01 hI3 <;>
    simp only [hrep, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hQ h01 hI3
  · exact absurd rfl hij
  · exact absurd ((h01 trivial trivial).mp trivial) one_ne_zero
  · norm_num at hQ
  · norm_num at hQ
  · exact absurd ((h01 trivial trivial).mpr trivial) one_ne_zero
  · exact absurd rfl hij
  · norm_num at hQ
  · norm_num at hQ
  · norm_num at hQ
  · norm_num at hQ
  · exact absurd rfl hij
  · have hc := (hI3 trivial trivial trivial trivial).mp (by norm_num); norm_num at hc
  · norm_num at hQ
  · norm_num at hQ
  · have hc := (hI3 trivial trivial trivial trivial).mpr (by norm_num); norm_num at hc
  · exact absurd rfl hij

private lemma L3s_04_model_isomorphic_iff {lam : ℂ} (hlam : lam ≠ 0) (i j : Fin 6) :
    Isomorphic (L3s_04_model lam i) (L3s_04_model lam j) ↔
      i = j ∨ lam = 1 / 4 ∧ ((i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
        (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3)) := by
  by_cases hl4 : lam = 1 / 4
  · subst hl4
    let idx : Fin 6 → Fin 4 := ![0, 1, 2, 3, 2, 3]
    have hq42 : L3s_04_model (1 / 4) 4 = L3s_04_model (1 / 4) 2 := by
      simpa [L3s_04_model_apply] using L3s_04_quarter_pairs_eq.2.2.1.symm
    have hq53 : L3s_04_model (1 / 4) 5 = L3s_04_model (1 / 4) 3 := by
      simpa [L3s_04_model_apply] using L3s_04_quarter_pairs_eq.2.2.2.symm
    have hred (k : Fin 6) :
        L3s_04_model (1 / 4) k = L3s_04_model (1 / 4) ⟨(idx k).1, by omega⟩ := by
      fin_cases k
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hq42
      · exact hq53
    rw [hred i, hred j]
    by_cases hij : idx i = idx j
    · have heq : (⟨(idx i).1, by omega⟩ : Fin 6) = ⟨(idx j).1, by omega⟩ :=
        Fin.ext (by simp [hij])
      refine iff_of_true (by rw [heq]; exact Isomorphic.refl _) ?_
      fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢
    · refine iff_of_false (L3s_04_quarter_models_pairwise_not_isomorphic hij) ?_
      fin_cases i <;> fin_cases j <;> simp [idx] at hij ⊢
  · constructor
    · intro hiso; by_contra hne
      have hij : i ≠ j := fun h ↦ hne (Or.inl h)
      exact L3s_04_models_pairwise_not_isomorphic hlam hl4 hij hiso
    · rintro (rfl | ⟨hl, _⟩)
      · exact Isomorphic.refl _
      · exact absurd hl hl4

private def Base3DKind.groupIdx : Base3DKind → Fin 6
  | .b01 => 0
  | .b02 => 1
  | .b03 => 2
  | .b04 _ => 3
  | .b05 => 4
  | .b06 _ => 5

private def nonNovikovMatch : NonNovikovFamily → NonNovikovFamily → Prop
  | .L01, .L01 | .L02, .L02 | .L03, .L03 | .L04, .L04
  | .L05, .L05 | .L06, .L06 | .L07, .L07 | .L08, .L08
  | .L09, .L09 | .L10, .L10 | .L18, .L18 | .L19, .L19 | .L20, .L20 => True
  | .L11 l₁ _, .L11 l₂ _ | .L12 l₁ _, .L12 l₂ _
  | .L13 l₁ _, .L13 l₂ _ | .L14 l₁ _, .L14 l₂ _
  | .L15 l₁ _, .L15 l₂ _ | .L16 l₁ _, .L16 l₂ _
  | .L24 l₁ _ _, .L24 l₂ _ _ => l₁ = l₂
  | .L13 l₁ _, .L15 l₂ _ | .L15 l₁ _, .L13 l₂ _
  | .L14 l₁ _, .L16 l₂ _ | .L16 l₁ _, .L14 l₂ _ => l₁ = 1 / 4 ∧ l₂ = 1 / 4
  | .L17 a₁, .L17 a₂ | .L22 a₁, .L22 a₂ => a₁ = a₂
  | .L21 a₁, .L21 a₂ => a₁ ^ 2 = a₂ ^ 2
  | .L23 l₁ a₁, .L23 l₂ a₂ => l₁ = l₂ ∧ a₁ = a₂
  | _, _ => False

private lemma groupIdx_eq_of_nonNovikovMatch {f₁ f₂ : NonNovikovFamily}
    (h : nonNovikovMatch f₁ f₂) : f₁.baseKind.groupIdx = f₂.baseKind.groupIdx := by
  cases f₁ with
  | L01 => cases f₂ <;> first | rfl | exact False.elim h
  | L02 => cases f₂ <;> first | rfl | exact False.elim h
  | L03 => cases f₂ <;> first | rfl | exact False.elim h
  | L04 => cases f₂ <;> first | rfl | exact False.elim h
  | L05 => cases f₂ <;> first | rfl | exact False.elim h
  | L06 => cases f₂ <;> first | rfl | exact False.elim h
  | L07 => cases f₂ <;> first | rfl | exact False.elim h
  | L08 => cases f₂ <;> first | rfl | exact False.elim h
  | L09 => cases f₂ <;> first | rfl | exact False.elim h
  | L10 => cases f₂ <;> first | rfl | exact False.elim h
  | L11 _ _ => cases f₂ <;> first | rfl | exact False.elim h
  | L12 _ _ => cases f₂ <;> first | rfl | exact False.elim h
  | L13 _ _ => cases f₂ <;> first | rfl | exact False.elim h
  | L14 _ _ => cases f₂ <;> first | rfl | exact False.elim h
  | L15 _ _ => cases f₂ <;> first | rfl | exact False.elim h
  | L16 _ _ => cases f₂ <;> first | rfl | exact False.elim h
  | L17 _ => cases f₂ <;> first | rfl | exact False.elim h
  | L18 => cases f₂ <;> first | rfl | exact False.elim h
  | L19 => cases f₂ <;> first | rfl | exact False.elim h
  | L20 => cases f₂ <;> first | rfl | exact False.elim h
  | L21 _ => cases f₂ <;> first | rfl | exact False.elim h
  | L22 _ => cases f₂ <;> first | rfl | exact False.elim h
  | L23 _ _ => cases f₂ <;> first | rfl | exact False.elim h
  | L24 _ _ _ => cases f₂ <;> first | rfl | exact False.elim h

private lemma L3s_04_pair_isomorphic_iff {lam₁ lam₂ : ℂ} (h1 : lam₁ ≠ 0) (i j : Fin 6)
    (hl : Isomorphic (L3s_04_model lam₁ i) (L3s_04_model lam₂ j) → lam₁ = lam₂) :
    Isomorphic (L3s_04_model lam₁ i) (L3s_04_model lam₂ j) ↔
      lam₁ = lam₂ ∧ (i = j ∨ lam₁ = 1 / 4 ∧ ((i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
        (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3))) := by
  constructor
  · intro h
    have heq := hl h
    subst heq
    exact ⟨rfl, (L3s_04_model_isomorphic_iff h1 i j).mp h⟩
  · rintro ⟨rfl, h | ⟨rfl, h⟩⟩
    · rw [h]; exact Isomorphic.refl _
    · have hq42 : L3s_04_model (1 / 4) 4 = L3s_04_model (1 / 4) 2 := by
        simpa [L3s_04_model_apply] using L3s_04_quarter_pairs_eq.2.2.1.symm
      have hq53 : L3s_04_model (1 / 4) 5 = L3s_04_model (1 / 4) 3 := by
        simpa [L3s_04_model_apply] using L3s_04_quarter_pairs_eq.2.2.2.symm
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hq42]; exact Isomorphic.refl _
      · rw [hq42]; exact Isomorphic.refl _
      · rw [hq53]; exact Isomorphic.refl _
      · rw [hq53]; exact Isomorphic.refl _

private lemma L4_01_eq_model : L4_01 = L3s_01_model 0 := (L3s_01_model_apply 0).symm
private lemma L4_02_eq_model : L4_02 = L3s_01_model 1 := (L3s_01_model_apply 1).symm
private lemma L4_03_eq_model : L4_03 = L3s_01_model 2 := (L3s_01_model_apply 2).symm
private lemma L4_04_eq_model : L4_04 = L3s_01_model 3 := (L3s_01_model_apply 3).symm
private lemma L4_05_eq_model : L4_05 = L3s_02_model 0 := (L3s_02_model_apply 0).symm
private lemma L4_06_eq_model : L4_06 = L3s_02_model 1 := (L3s_02_model_apply 1).symm
private lemma L4_07_eq_model : L4_07 = L3s_02_model 2 := (L3s_02_model_apply 2).symm
private lemma L4_08_eq_model : L4_08 = L3s_02_model 3 := (L3s_02_model_apply 3).symm
private lemma L4_09_eq_model : L4_09 = L3s_03_model 0 := (L3s_03_model_apply 0).symm
private lemma L4_10_eq_model : L4_10 = L3s_03_model 1 := (L3s_03_model_apply 1).symm
private lemma L4_11_eq_model (lam : ℂ) : L4_11 lam = L3s_04_model lam 0 :=
  (L3s_04_model_apply lam 0).symm
private lemma L4_12_eq_model (lam : ℂ) : L4_12 lam = L3s_04_model lam 1 :=
  (L3s_04_model_apply lam 1).symm
private lemma L4_13_eq_model (lam : ℂ) : L4_13 lam = L3s_04_model lam 2 :=
  (L3s_04_model_apply lam 2).symm
private lemma L4_14_eq_model (lam : ℂ) : L4_14 lam = L3s_04_model lam 3 :=
  (L3s_04_model_apply lam 3).symm
private lemma L4_15_eq_model (lam : ℂ) : L4_15 lam = L3s_04_model lam 4 :=
  (L3s_04_model_apply lam 4).symm
private lemma L4_16_eq_model (lam : ℂ) : L4_16 lam = L3s_04_model lam 5 :=
  (L3s_04_model_apply lam 5).symm

private lemma iso_group0 {f₁ f₂ : NonNovikovFamily}
    (h₁ : f₁.baseKind.groupIdx = 0) (h₂ : f₂.baseKind.groupIdx = 0) :
    Isomorphic f₁.toAlgStruct f₂.toAlgStruct ↔ nonNovikovMatch f₁ f₂ := by
  have hmem {f : NonNovikovFamily} (h : f.baseKind.groupIdx = 0) :
      f = .L01 ∨ f = .L02 ∨ f = .L03 ∨ f = .L04 := by
    cases f <;> simp_all [NonNovikovFamily.baseKind, Base3DKind.groupIdx]
  rcases hmem h₁ with rfl | rfl | rfl | rfl <;>
    rcases hmem h₂ with rfl | rfl | rfl | rfl <;>
    dsimp [NonNovikovFamily.toAlgStruct, nonNovikovMatch]
  all_goals try exact ⟨fun _ ↦ trivial, fun _ ↦ Isomorphic.refl _⟩
  all_goals
    simp only [L4_01_eq_model, L4_02_eq_model, L4_03_eq_model, L4_04_eq_model]
    exact ⟨fun h ↦ L3s_01_models_pairwise_not_isomorphic (by decide) h, False.elim⟩

private lemma iso_group1 {f₁ f₂ : NonNovikovFamily}
    (h₁ : f₁.baseKind.groupIdx = 1) (h₂ : f₂.baseKind.groupIdx = 1) :
    Isomorphic f₁.toAlgStruct f₂.toAlgStruct ↔ nonNovikovMatch f₁ f₂ := by
  have hmem {f : NonNovikovFamily} (h : f.baseKind.groupIdx = 1) :
      f = .L05 ∨ f = .L06 ∨ f = .L07 ∨ f = .L08 := by
    cases f <;> simp_all [NonNovikovFamily.baseKind, Base3DKind.groupIdx]
  rcases hmem h₁ with rfl | rfl | rfl | rfl <;>
    rcases hmem h₂ with rfl | rfl | rfl | rfl <;>
    dsimp [NonNovikovFamily.toAlgStruct, nonNovikovMatch]
  all_goals try exact ⟨fun _ ↦ trivial, fun _ ↦ Isomorphic.refl _⟩
  all_goals
    simp only [L4_05_eq_model, L4_06_eq_model, L4_07_eq_model, L4_08_eq_model]
    exact ⟨fun h ↦ L3s_02_models_pairwise_not_isomorphic (by decide) h, False.elim⟩

private lemma iso_group2 {f₁ f₂ : NonNovikovFamily}
    (h₁ : f₁.baseKind.groupIdx = 2) (h₂ : f₂.baseKind.groupIdx = 2) :
    Isomorphic f₁.toAlgStruct f₂.toAlgStruct ↔ nonNovikovMatch f₁ f₂ := by
  have hmem {f : NonNovikovFamily} (h : f.baseKind.groupIdx = 2) :
      f = .L09 ∨ f = .L10 := by
    cases f <;> simp_all [NonNovikovFamily.baseKind, Base3DKind.groupIdx]
  rcases hmem h₁ with rfl | rfl <;>
    rcases hmem h₂ with rfl | rfl <;>
    dsimp [NonNovikovFamily.toAlgStruct, nonNovikovMatch]
  all_goals try exact ⟨fun _ ↦ trivial, fun _ ↦ Isomorphic.refl _⟩
  all_goals
    simp only [L4_09_eq_model, L4_10_eq_model]
    exact ⟨fun h ↦ L3s_03_models_pairwise_not_isomorphic (by decide) h, False.elim⟩

private def group3Param : NonNovikovFamily → ℂ
  | .L11 l _ | .L12 l _ | .L13 l _ | .L14 l _ | .L15 l _ | .L16 l _ => l
  | _ => 0

private def group3Idx : NonNovikovFamily → Fin 6
  | .L11 _ _ => 0 | .L12 _ _ => 1 | .L13 _ _ => 2
  | .L14 _ _ => 3 | .L15 _ _ => 4 | .L16 _ _ => 5
  | _ => 0

private lemma group3_spec {f : NonNovikovFamily} (hf : f.baseKind.groupIdx = 3) :
    f.toAlgStruct = L3s_04_model (group3Param f) (group3Idx f) ∧
      f.baseKind = .b04 (group3Param f) ∧ group3Param f ≠ 0 := by
  cases f <;> simp only [NonNovikovFamily.baseKind, Base3DKind.groupIdx] at hf
  all_goals try exact absurd hf (by decide)
  · exact ⟨L4_11_eq_model _, rfl, ‹_›⟩
  · exact ⟨L4_12_eq_model _, rfl, ‹_›⟩
  · exact ⟨L4_13_eq_model _, rfl, ‹_›⟩
  · exact ⟨L4_14_eq_model _, rfl, ‹_›⟩
  · exact ⟨L4_15_eq_model _, rfl, ‹_›⟩
  · exact ⟨L4_16_eq_model _, rfl, ‹_›⟩

private lemma L3s_04_match_equiv {lam₁ lam₂ : ℂ} (i j : Fin 6) :
    (lam₁ = lam₂ ∧ (i = j ∨ lam₁ = 1 / 4 ∧ ((i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
      (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3)))) ↔
      (if i = j then lam₁ = lam₂
       else if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨ (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3) then
         lam₁ = 1 / 4 ∧ lam₂ = 1 / 4
       else False) := by
  split_ifs with hij hq
  · subst hij; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Or.inl rfl⟩⟩
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(h2.resolve_left hij).1, h1 ▸ (h2.resolve_left hij).1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1.trans h2.symm, Or.inr ⟨h1, hq⟩⟩⟩
  · exact ⟨fun ⟨_, h2⟩ ↦ h2.elim hij fun ⟨_, h3⟩ ↦ hq h3, False.elim⟩

private lemma iso_group3 {f₁ f₂ : NonNovikovFamily}
    (h₁ : f₁.baseKind.groupIdx = 3) (h₂ : f₂.baseKind.groupIdx = 3) :
    Isomorphic f₁.toAlgStruct f₂.toAlgStruct ↔ nonNovikovMatch f₁ f₂ := by
  obtain ⟨hs₁, hb₁, hp₁⟩ := group3_spec h₁
  obtain ⟨hs₂, hb₂, _⟩ := group3_spec h₂
  have hl : Isomorphic (L3s_04_model (group3Param f₁) (group3Idx f₁))
      (L3s_04_model (group3Param f₂) (group3Idx f₂)) → group3Param f₁ = group3Param f₂ := by
    intro hiso
    rw [← hs₁, ← hs₂] at hiso
    exact Base3DKind.b04.inj (hb₁ ▸ hb₂ ▸ baseKind_eq_of_isomorphic hiso)
  rw [hs₁, hs₂, L3s_04_pair_isomorphic_iff hp₁ (group3Idx f₁) (group3Idx f₂) hl,
    L3s_04_match_equiv]
  cases f₁ <;> simp only [NonNovikovFamily.baseKind, Base3DKind.groupIdx] at h₁
  all_goals try exact absurd h₁ (by decide)
  all_goals cases f₂ <;> simp only [NonNovikovFamily.baseKind, Base3DKind.groupIdx] at h₂
  all_goals try exact absurd h₂ (by decide)
  all_goals
    dsimp [nonNovikovMatch, group3Param, group3Idx]
    exact Iff.rfl

private lemma iso_group4 {f₁ f₂ : NonNovikovFamily}
    (h₁ : f₁.baseKind.groupIdx = 4) (h₂ : f₂.baseKind.groupIdx = 4) :
    Isomorphic f₁.toAlgStruct f₂.toAlgStruct ↔ nonNovikovMatch f₁ f₂ := by
  have hmem {f : NonNovikovFamily} (h : f.baseKind.groupIdx = 4) :
      (∃ a, f = .L17 a) ∨ f = .L18 ∨ f = .L19 ∨ f = .L20 ∨ (∃ a, f = .L21 a) := by
    cases f <;> simp_all [NonNovikovFamily.baseKind, Base3DKind.groupIdx]
  rcases hmem h₁ with ⟨a₁, rfl⟩ | rfl | rfl | rfl | ⟨a₁, rfl⟩ <;>
    rcases hmem h₂ with ⟨a₂, rfl⟩ | rfl | rfl | rfl | ⟨a₂, rfl⟩ <;>
    dsimp [NonNovikovFamily.toAlgStruct, nonNovikovMatch]
  · exact ⟨fun h ↦ by_contra fun hne ↦ L3s_05_models_pairwise_not_isomorphic.1 hne h,
      fun h ↦ h ▸ Isomorphic.refl _⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.1 _ h), False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.1 _ h), False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.1 _ h), False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.1 _ _ h),
      False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.1 _ h.symm), False.elim⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ Isomorphic.refl _⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.1 h), False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.2.1 h), False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.2.2.1 _ h),
      False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.1 _ h.symm), False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.1 h.symm),
      False.elim⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ Isomorphic.refl _⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.2.2.2.1 h),
      False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.2.2.2.2.1 _ h),
      False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.1 _ h.symm),
      False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.2.1 h.symm),
      False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.2.2.2.1 h.symm),
      False.elim⟩
  · exact ⟨fun _ ↦ trivial, fun _ ↦ Isomorphic.refl _⟩
  · exact ⟨fun h ↦ False.elim
        (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.2.2.2.2.2.1 _ h),
      False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.1 _ _ h.symm),
      False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.2.2.1 _ h.symm),
      False.elim⟩
  · exact ⟨fun h ↦ False.elim (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.2.2.2.2.1 _ h.symm),
      False.elim⟩
  · exact ⟨fun h ↦ False.elim
        (L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.2.2.2.2.2.1 _ h.symm),
      False.elim⟩
  · refine ⟨fun h ↦ by_contra fun hsq ↦
        L3s_05_models_pairwise_not_isomorphic.2.2.2.2.2.2.2.2.2.2.2 hsq h, fun h ↦ ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
    · exact Isomorphic.refl _
    · exact L4_21_neg_isomorphic _

private lemma iso_group5 {f₁ f₂ : NonNovikovFamily}
    (h₁ : f₁.baseKind.groupIdx = 5) (h₂ : f₂.baseKind.groupIdx = 5) :
    Isomorphic f₁.toAlgStruct f₂.toAlgStruct ↔ nonNovikovMatch f₁ f₂ := by
  have hb (h : Isomorphic f₁.toAlgStruct f₂.toAlgStruct) : f₁.baseKind = f₂.baseKind :=
    baseKind_eq_of_isomorphic h
  cases f₁ <;> simp only [NonNovikovFamily.baseKind, Base3DKind.groupIdx] at h₁
  all_goals try exact absurd h₁ (by decide)
  all_goals cases f₂ <;> simp only [NonNovikovFamily.baseKind, Base3DKind.groupIdx] at h₂
  all_goals try exact absurd h₂ (by decide)
  all_goals
    dsimp [NonNovikovFamily.toAlgStruct, NonNovikovFamily.baseKind, nonNovikovMatch] at hb ⊢
  · exact ⟨fun h ↦ by_contra fun hne ↦ L3s_06_models_pairwise_not_isomorphic.2.1 hne h,
      fun h ↦ h ▸ Isomorphic.refl _⟩
  · exact ⟨fun h ↦ by
      have hi := Base3DKind.b06.inj (hb h)
      subst hi; exact False.elim (L3s_06_models_pairwise_not_isomorphic.2.2.1 _ _ h), False.elim⟩
  · exact ⟨fun h ↦ by
      have hi := Base3DKind.b06.inj (hb h)
      exact absurd hi.symm ‹_›, False.elim⟩
  · exact ⟨fun h ↦ by
      have hi := Base3DKind.b06.inj (hb h)
      subst hi; exact False.elim (L3s_06_models_pairwise_not_isomorphic.2.2.1 _ _ h.symm),
      False.elim⟩
  · refine ⟨fun h ↦ ?_, fun ⟨hl, ha⟩ ↦ hl ▸ ha ▸ Isomorphic.refl _⟩
    have hi := Base3DKind.b06.inj (hb h)
    subst hi
    exact ⟨rfl, by_contra fun hne ↦ L3s_06_models_pairwise_not_isomorphic.1 hne h⟩
  · exact ⟨fun h ↦ by
      have hi := Base3DKind.b06.inj (hb h)
      subst hi
      exact False.elim (L3s_06_models_pairwise_not_isomorphic.2.2.2 ‹_› ‹_› _ h), False.elim⟩
  · exact ⟨fun h ↦ by
      have hi := Base3DKind.b06.inj (hb h)
      exact absurd hi ‹_›, False.elim⟩
  · exact ⟨fun h ↦ by
      have hi := Base3DKind.b06.inj (hb h)
      subst hi
      exact False.elim (L3s_06_models_pairwise_not_isomorphic.2.2.2 ‹_› ‹_› _ h.symm),
      False.elim⟩
  · exact ⟨fun h ↦ Base3DKind.b06.inj (hb h), fun h ↦ h ▸ Isomorphic.refl _⟩

/-- **Complete Isomorphism Classification of Non-Novikov Models in Theorem A**: identifies
exactly which pairs among the 24 non-Novikov families are isomorphic (recording the coincidences
`L^4_{13}(1/4) = L^4_{15}(1/4)`, `L^4_{14}(1/4) = L^4_{16}(1/4)`, and `L^4_{21}(-α) ≅ L^4_{21}(α)`
and proving all other pairs are non-isomorphic). -/
theorem nonNovikovFamily_isomorphic_iff (f₁ f₂ : NonNovikovFamily) :
    Isomorphic f₁.toAlgStruct f₂.toAlgStruct ↔
      match f₁, f₂ with
      | .L01, .L01 | .L02, .L02 | .L03, .L03 | .L04, .L04
      | .L05, .L05 | .L06, .L06 | .L07, .L07 | .L08, .L08
      | .L09, .L09 | .L10, .L10 | .L18, .L18 | .L19, .L19 | .L20, .L20 => True
      | .L11 l₁ _, .L11 l₂ _ | .L12 l₁ _, .L12 l₂ _
      | .L13 l₁ _, .L13 l₂ _ | .L14 l₁ _, .L14 l₂ _
      | .L15 l₁ _, .L15 l₂ _ | .L16 l₁ _, .L16 l₂ _
      | .L24 l₁ _ _, .L24 l₂ _ _ => l₁ = l₂
      | .L13 l₁ _, .L15 l₂ _ | .L15 l₁ _, .L13 l₂ _
      | .L14 l₁ _, .L16 l₂ _ | .L16 l₁ _, .L14 l₂ _ => l₁ = 1 / 4 ∧ l₂ = 1 / 4
      | .L17 a₁, .L17 a₂ | .L22 a₁, .L22 a₂ => a₁ = a₂
      | .L21 a₁, .L21 a₂ => a₁ ^ 2 = a₂ ^ 2
      | .L23 l₁ a₁, .L23 l₂ a₂ => l₁ = l₂ ∧ a₁ = a₂
      | _, _ => False := by
  change Isomorphic f₁.toAlgStruct f₂.toAlgStruct ↔ nonNovikovMatch f₁ f₂
  by_cases hg : f₁.baseKind.groupIdx = f₂.baseKind.groupIdx
  · obtain ⟨k, hk1⟩ : ∃ k : Fin 6, f₁.baseKind.groupIdx = k := ⟨_, rfl⟩
    have hk2 : f₂.baseKind.groupIdx = k := hg.symm.trans hk1
    fin_cases k
    · exact iso_group0 hk1 hk2
    · exact iso_group1 hk1 hk2
    · exact iso_group2 hk1 hk2
    · exact iso_group3 hk1 hk2
    · exact iso_group4 hk1 hk2
    · exact iso_group5 hk1 hk2
  · exact ⟨fun h ↦ False.elim (hg (congrArg Base3DKind.groupIdx (baseKind_eq_of_isomorphic h))),
      fun hm ↦ False.elim (hg (groupIdx_eq_of_nonNovikovMatch hm))⟩

end ModelDistinctness

end

end Papers.arxiv_2106_00336
