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

public import PaperLib.Algebra.AlgebraVariety.BorelStability
public import Papers.arxiv_2106_00336.Models

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Borel Stability, Derivation Dimensions, and Table A Degenerations (Rows 1–12)

Formalization of Section 2.2 (Lemma `gmain`), derivation Lie algebra dimensions of
`L^4_{12}(\lambda)`, `L^4_{21}(\alpha)`, and `L^4_{23}(\lambda, \alpha)`, and Table A
degenerations Rows 1–12 from `arXiv:2106.00336`, including printed-formula errata counterexamples
and repairs for Rows 1, 2 (`\lambda = 0`), and 3, plus Row 10 via `L^4_{16,g}`.

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety
open scoped Matrix

public section

/-! ### 1. Borel Stability Lemma (Section 2.2, Lemma `gmain`) -/

section BorelStability

/-- **Borel Stability for Family Degenerations** (`main.tex`, Lemma `gmain`): if `B` is a Borel
subgroup of `GL_n(K)` and `R ⊆ AlgStruct K n` is Zariski-closed and `B`-stable, then any algebra
`d` in the Zariski closure of the orbits of `{μ a | a ∈ I}` whose members are isomorphic to
elements of `R` is itself isomorphic to an element of `R`. -/
theorem borelStability_degeneration {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {ι : Type*}
    {B : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)} (hB : IsBorelSubgroup B)
    {R : Set (AlgStruct K n)} (hR : IsZariskiClosed R)
    (hstab : ∀ b ∈ B, ∀ c ∈ R, conjAction b c ∈ R) {μ : ι → AlgStruct K n} {I : Set ι}
    {d : AlgStruct K n} (hdeg : FamilyDegeneratesTo μ I d)
    (hμ : ∀ a ∈ I, ∃ c' ∈ R, Isomorphic (μ a) c') : ∃ c ∈ R, Isomorphic d c :=
  hdeg.exists_mem_of_borelStable hB hR hstab hμ

end BorelStability

/-! ### 2. Derivation Lie Algebra Dimensions (`L4_12`, `L4_21`, `L4_23`) -/

section DerivationDimensions

private lemma derivSys_mulVec_apply (c : AlgStruct ℂ 4) (v : Fin 4 × Fin 4 → ℂ)
    (i j k : Fin 4) :
    (derivationSystemMatrix c *ᵥ v) (i, j, k) =
      ∑ r : Fin 4, v (k, r) * c (i, j, r) -
        ∑ r : Fin 4, v (r, i) * c (r, j, k) -
        ∑ r : Fin 4, v (r, j) * c (i, r, k) :=
  derivationSystemMatrix_mulVec c (Matrix.of fun p q ↦ v (p, q)) i j k

private lemma mem_ker_derivSys_L4_12_iff {lam : ℂ} (hlam : lam ≠ 0) (v : Fin 4 × Fin 4 → ℂ) :
    v ∈ LinearMap.ker (derivationSystemMatrix (L4_12 lam)).mulVecLin ↔
      v (0, 0) = 0 ∧ v (0, 1) = 0 ∧ v (0, 2) = 0 ∧ v (0, 3) = 0 ∧
      v (1, 0) = 0 ∧ v (1, 1) = 0 ∧ v (1, 2) = 0 ∧ v (1, 3) = 0 ∧
      v (2, 0) = 0 ∧ v (2, 1) = 0 ∧ v (2, 2) = 0 ∧ v (2, 3) = 0 ∧
      v (3, 2) = 0 ∧ v (3, 3) = 0 := by
  constructor
  · intro hv
    have hk (i j k : Fin 4) : (derivationSystemMatrix (L4_12 lam) *ᵥ v) (i, j, k) = 0 :=
      congrFun (LinearMap.mem_ker.mp hv) (i, j, k)
    have h032 := hk 0 3 2; have h033 := hk 0 3 3; have h303 := hk 3 0 3
    have h022 := hk 0 2 2; have h023 := hk 0 2 3; have h223 := hk 2 2 3
    have h213 := hk 2 1 3; have h002 := hk 0 0 2; have h003 := hk 0 0 3
    have h102 := hk 1 0 2; have h103 := hk 1 0 3; have h113 := hk 1 1 3
    have h013 := hk 0 1 3; have h123 := hk 1 2 3
    simp only [Fin.isValue, derivSys_mulVec_apply, L4_12_apply, Fin.reduceEq, false_and,
      and_false, ↓reduceIte, zero_ne_one, and_self, mul_zero, Finset.sum_const_zero, and_true,
      sub_self, true_and, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, zero_sub, neg_eq_zero,
      mul_one, sub_zero] at h032 h033 h303 h022 h023
    simp only [Fin.isValue, derivSys_mulVec_apply, L4_12_apply, Fin.reduceEq, false_and,
      and_self, ↓reduceIte, true_and, and_false, mul_zero, Finset.sum_const_zero, and_true,
      mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, zero_sub, one_ne_zero, zero_ne_one,
      Fin.sum_univ_four, add_zero] at h223 h213 h002 h003 h102
    simp only [Fin.isValue, derivSys_mulVec_apply, L4_12_apply, one_ne_zero, true_and, false_and,
      ↓reduceIte, zero_ne_one, and_self, and_false, Fin.reduceEq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, and_true] at h103 h113 h013 h123
    have hv03 : v (0, 3) = 0 := (mul_eq_zero.mp h032).resolve_right hlam
    have hv13 : v (1, 3) = 0 := h033
    have hv23 : v (2, 3) = 0 := (mul_eq_zero.mp h303).resolve_right hlam
    have hv02 : v (0, 2) = 0 := (mul_eq_zero.mp h022).resolve_right hlam
    have hv12 : v (1, 2) = 0 := by linear_combination -h223 - lam * hv02
    have hv10 : v (1, 0) = 0 := by linear_combination -h023 - hv12
    have hv01 : v (0, 1) = 0 :=
      (mul_eq_zero.mp (by linear_combination -h213 - hv02)).resolve_left hlam
    have hv22 : v (2, 2) = 2 * v (0, 0) := by
      have hmul : lam * (v (2, 2) - 2 * v (0, 0)) = 0 := by linear_combination h002 + hv10
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hlam)
    have hv11 : v (1, 1) = v (0, 0) := by
      linear_combination -h102 + hv22 - lam * hv01 - hv10
    have hv00 : v (0, 0) = 0 := by linear_combination h013 - h123 - hv22
    have hv32_eq_20 : v (3, 2) = v (2, 0) := by
      have hmul : lam * (v (3, 2) - v (2, 0)) = 0 := by linear_combination h003 + hv10
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hlam)
    have hv21 : v (2, 1) = 0 := by
      have hmul : lam * v (2, 1) = 0 := by linear_combination -h103 + hv32_eq_20
      exact (mul_eq_zero.mp hmul).resolve_left hlam
    have hv32 : v (3, 2) = 0 := by linear_combination h113 + hv01 + hv21
    have hv20 : v (2, 0) = 0 := by linear_combination -hv32_eq_20 + hv32
    have hv33 : v (3, 3) = 0 := by linear_combination h013 + 2 * hv00 + hv11
    exact ⟨hv00, hv01, hv02, hv03, hv10, by linear_combination hv11 + hv00, hv12, hv13,
      hv20, hv21, by linear_combination hv22 + 2 * hv00, hv23, hv32, hv33⟩
  · rintro ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h32, h33⟩
    rw [LinearMap.mem_ker]
    ext ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [derivSys_mulVec_apply, Fin.sum_univ_four, h00, h01, h02, h03, h10, h11, h12, h13,
        h20, h21, h22, h23, h32, h33]

/-- For every `lam ≠ 0`, `L4_12 lam` has a 2-dimensional derivation Lie algebra. -/
theorem finrank_derivationLieAlgebra_L4_12 {lam : ℂ} (h : lam ≠ 0) :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (L4_12 lam).Alg) = 2 := by
  let e : LinearMap.ker (derivationSystemMatrix (L4_12 lam)).mulVecLin ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v ↦ ![v.1 (3, 0), v.1 (3, 1)]
      invFun := fun x ↦ ⟨fun pq ↦ if pq = (3, 0) then x 0 else if pq = (3, 1) then x 1 else 0,
        (mem_ker_derivSys_L4_12_iff h _).mpr (by simp)⟩
      left_inv := fun v ↦ by
        obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h32, h33⟩ :=
          (mem_ker_derivSys_L4_12_iff h v.1).mp v.2
        ext ⟨p, q⟩
        fin_cases p <;> fin_cases q <;>
          simp [h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h32, h33]
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
  rw [(derivationLieAlgebraEquivKer (L4_12 lam)).finrank_eq, e.finrank_eq,
    Module.finrank_fin_fun]

private lemma mem_ker_derivSys_L4_21_iff (alpha : ℂ) (v : Fin 4 × Fin 4 → ℂ) :
    v ∈ LinearMap.ker (derivationSystemMatrix (L4_21 alpha)).mulVecLin ↔
      v (0, 0) = 0 ∧ v (0, 1) = 0 ∧ v (0, 2) = 0 ∧ v (0, 3) = 0 ∧
      v (1, 0) = 0 ∧ v (1, 1) = 0 ∧ v (1, 2) = 0 ∧ v (1, 3) = 0 ∧
      v (2, 1) = 0 ∧ v (2, 2) = 0 ∧ v (2, 3) = 0 ∧
      v (3, 1) = 0 ∧ v (3, 2) = v (2, 0) ∧ v (3, 3) = 0 := by
  constructor
  · intro hv
    have hk (i j k : Fin 4) : (derivationSystemMatrix (L4_21 alpha) *ᵥ v) (i, j, k) = 0 :=
      congrFun (LinearMap.mem_ker.mp hv) (i, j, k)
    have h031 := hk 0 3 1; have h133 := hk 1 3 3; have h033 := hk 0 3 3
    have h223 := hk 2 2 3; have h112 := hk 1 1 2; have h213 := hk 2 1 3
    have h113 := hk 1 1 3; have h001 := hk 0 0 1; have h002 := hk 0 0 2
    have h003 := hk 0 0 3; have h102 := hk 1 0 2; have h103 := hk 1 0 3
    have h013 := hk 0 1 3; have h123 := hk 1 2 3
    simp only [Fin.isValue, derivSys_mulVec_apply, L4_21_apply, Fin.reduceEq, false_and,
      and_false, ↓reduceIte, zero_ne_one, and_self, mul_zero, Finset.sum_const_zero, and_true,
      sub_self, true_and, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, zero_sub,
      neg_eq_zero, one_ne_zero, Fin.sum_univ_four, zero_add, add_zero, neg_add_rev, mul_neg,
      sub_neg_eq_add, neg_add_cancel_right] at h031 h133 h033 h223 h112
    simp only [Fin.isValue, derivSys_mulVec_apply, L4_21_apply, Fin.reduceEq, one_ne_zero,
      false_and, and_self, ↓reduceIte, true_and, and_false, mul_zero, Finset.sum_const_zero,
      and_true, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, zero_sub, mul_neg,
      sub_neg_eq_add, zero_ne_one, sub_zero, Fin.sum_univ_four, zero_add, add_zero,
      add_sub_add_right_eq_sub] at h213 h113 h001 h002 h003
    simp only [Fin.isValue, derivSys_mulVec_apply, L4_21_apply, one_ne_zero, true_and, false_and,
      ↓reduceIte, zero_ne_one, and_self, Fin.reduceEq, and_false, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, and_true, mul_neg, sub_neg_eq_add, Fin.sum_univ_four,
      zero_add, add_zero] at h102 h103 h013 h123
    have hv03 : v (0, 3) = 0 := h031
    have hv23 : v (2, 3) = 0 := h133
    have hv13 : v (1, 3) = 0 := by linear_combination -h033 - alpha * hv23
    have hv12 : v (1, 2) = 0 := h223
    have hv01 : v (0, 1) = 0 := h112
    have hv02 : v (0, 2) = 0 := by linear_combination -h213 + alpha * hv01
    have hv21 : v (2, 1) = 0 := by linear_combination -h113 - hv01
    have hv11 : v (1, 1) = 2 * v (0, 0) := by linear_combination h001
    have hv10 : v (1, 0) = 0 := by linear_combination -h002 + hv21
    have hv22 : v (2, 2) = 3 * v (0, 0) := by linear_combination h102 + hv11
    have hv00 : v (0, 0) = 0 := by
      linear_combination (h013 - h123 - hv22 + alpha * (hv21 - hv01)) / 2
    have hv31 : v (3, 1) = 0 := by linear_combination h003 + hv10
    have hv32 : v (3, 2) = v (2, 0) := by linear_combination h103 - alpha * hv21
    have hv33 : v (3, 3) = 0 := by linear_combination h013 + 3 * hv00 + hv11 + alpha * hv21
    exact ⟨hv00, hv01, hv02, hv03, hv10, by linear_combination hv11 + 2 * hv00, hv12, hv13,
      hv21, by linear_combination hv22 + 3 * hv00, hv23, hv31, hv32, hv33⟩
  · rintro ⟨h00, h01, h02, h03, h10, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩
    rw [LinearMap.mem_ker]
    ext ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [derivSys_mulVec_apply, Fin.sum_univ_four, h00, h01, h02, h03, h10, h11, h12, h13,
        h21, h22, h23, h31, h32, h33]

/-- For every `alpha : ℂ`, `L4_21 alpha` has a 2-dimensional derivation Lie algebra. -/
theorem finrank_derivationLieAlgebra_L4_21 (alpha : ℂ) :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (L4_21 alpha).Alg) = 2 := by
  let e : LinearMap.ker (derivationSystemMatrix (L4_21 alpha)).mulVecLin ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v ↦ ![v.1 (2, 0), v.1 (3, 0)]
      invFun := fun x ↦ ⟨fun pq ↦
          if pq = (2, 0) ∨ pq = (3, 2) then x 0 else if pq = (3, 0) then x 1 else 0,
        (mem_ker_derivSys_L4_21_iff alpha _).mpr (by simp)⟩
      left_inv := fun v ↦ by
        obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ :=
          (mem_ker_derivSys_L4_21_iff alpha v.1).mp v.2
        ext ⟨p, q⟩
        fin_cases p <;> fin_cases q <;>
          simp [h00, h01, h02, h03, h10, h11, h12, h13, h21, h22, h23, h31, h32, h33]
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
  rw [(derivationLieAlgebraEquivKer (L4_21 alpha)).finrank_eq, e.finrank_eq,
    Module.finrank_fin_fun]

private lemma mem_ker_derivSys_L4_23_iff (lam alpha : ℂ) (v : Fin 4 × Fin 4 → ℂ) :
    v ∈ LinearMap.ker (derivationSystemMatrix (L4_23 lam alpha)).mulVecLin ↔
      v (0, 1) = 0 ∧ v (0, 2) = 0 ∧ v (0, 3) = 0 ∧ v (1, 2) = 0 ∧ v (1, 3) = 0 ∧
      v (2, 3) = 0 ∧ v (1, 1) = 2 * v (0, 0) ∧ v (2, 2) = 3 * v (0, 0) ∧
      v (3, 3) = 4 * v (0, 0) ∧ v (2, 1) = (lam + 1) * v (1, 0) ∧
      v (3, 1) = 2 * alpha * v (2, 0) ∧
      v (3, 2) = (lam * alpha + 1 + (lam + 1) * ((2 - lam) * alpha + 1)) * v (1, 0) ∧
      lam * ((lam - lam ^ 2) * alpha + lam + 3) * v (1, 0) = 0 := by
  constructor
  · intro hv
    have hk (i j k : Fin 4) : (derivationSystemMatrix (L4_23 lam alpha) *ᵥ v) (i, j, k) = 0 :=
      congrFun (LinearMap.mem_ker.mp hv) (i, j, k)
    have h000 := hk 0 0 0; have h010 := hk 0 1 0; have h011 := hk 0 1 1
    have h031 := hk 0 3 1; have h032 := hk 0 3 2; have h033 := hk 0 3 3
    have h303 := hk 3 0 3; have h001 := hk 0 0 1; have h002 := hk 0 0 2
    have h003 := hk 0 0 3; have h012 := hk 0 1 2; have h013 := hk 0 1 3
    have h113 := hk 1 1 3; have h203 := hk 2 0 3; have h103 := hk 1 0 3
    simp only [Fin.isValue, derivSys_mulVec_apply, L4_23_apply, true_and, zero_ne_one, false_and,
      and_false, ↓reduceIte, Fin.reduceEq, and_self, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, sub_zero, one_ne_zero, and_true,
      sub_self, zero_sub, neg_eq_zero] at h000 h010 h011 h031 h032
    simp only [Fin.isValue, derivSys_mulVec_apply, L4_23_apply, Fin.reduceEq, false_and,
      and_false, ↓reduceIte, zero_ne_one, and_self, mul_zero, Finset.sum_const_zero, and_true,
      sub_self, true_and, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, zero_sub, neg_eq_zero,
      sub_zero, mul_one] at h033 h303 h001 h002 h003
    simp only [Fin.isValue, derivSys_mulVec_apply, L4_23_apply, one_ne_zero, false_and,
      and_false, ↓reduceIte, true_and, Fin.reduceEq, zero_ne_one, and_self, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, and_true] at h012 h013 h113 h203 h103
    have hv01 : v (0, 1) = 0 := h000
    have hv02 : v (0, 2) = 0 := h010
    have hv12 : v (1, 2) = 0 := by linear_combination h011 + hv01
    have hv03 : v (0, 3) = 0 := h031
    have hv13 : v (1, 3) = 0 := h032
    have hv23 : v (2, 3) = 0 := by
      have hcomb : 2 * alpha * v (2, 3) = 0 := by linear_combination h033 + h303
      by_cases ha : alpha = 0
      · rw [ha] at h303; linear_combination -h303
      · exact (mul_eq_zero.mp hcomb).resolve_left (mul_ne_zero two_ne_zero ha)
    have hv11 : v (1, 1) = 2 * v (0, 0) := by linear_combination h001
    have hv22 : v (2, 2) = 3 * v (0, 0) := by linear_combination h012 + hv11
    have hv33 : v (3, 3) = 4 * v (0, 0) := by
      have h2 : 2 * (v (3, 3) - 4 * v (0, 0)) = 0 := by
        linear_combination h113 - h203 + (lam * alpha + 1) * (2 * hv11) -
          (lam * alpha - 1) * hv22
      linear_combination h2 / 2
    have hv21 : v (2, 1) = (lam + 1) * v (1, 0) := by linear_combination h002
    have hv31 : v (3, 1) = 2 * alpha * v (2, 0) := by linear_combination h003
    have hv32 :
        v (3, 2) = (lam * alpha + 1 + (lam + 1) * ((2 - lam) * alpha + 1)) * v (1, 0) := by
      linear_combination h013 + ((2 - lam) * alpha + 1) * hv21
    have hv10 : lam * ((lam - lam ^ 2) * alpha + lam + 3) * v (1, 0) = 0 := by
      linear_combination h103 - lam * hv32 + (lam * alpha - 1) * hv21
    exact ⟨hv01, hv02, hv03, hv12, hv13, hv23, hv11, hv22, hv33, hv21, hv31, hv32, hv10⟩
  · rintro ⟨h01, h02, h03, h12, h13, h23, h11, h22, h33, h21, h31, h32, h10⟩
    rw [LinearMap.mem_ker]
    ext ⟨i, j, k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVecBilin_apply, derivSys_mulVec_apply,
        L4_23_apply, true_and, zero_ne_one, false_and, and_false, ↓reduceIte, Fin.reduceEq,
        and_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, h01,
        Finset.sum_const_zero, sub_self, Pi.zero_apply, Fin.mk_one, h11, and_true,
        Fin.reduceFinMk, h21, h31, one_ne_zero, h02, h12, h22, h32, h03, zero_mul, h13, h23,
        h33] <;>
      (first | exact (by linear_combination h10) | ring)

private noncomputable def L4_23_basisVec (alpha : ℂ) (x : Fin 3 → ℂ) : Fin 4 × Fin 4 → ℂ
  | (0, 0) => x 0
  | (1, 1) => 2 * x 0
  | (2, 2) => 3 * x 0
  | (3, 3) => 4 * x 0
  | (3, 0) => x 1
  | (2, 0) => x 2
  | (3, 1) => 2 * alpha * x 2
  | _ => 0

/-- Every algebra `L4_23 lam alpha` has derivation Lie algebra of dimension at least `3`,
witnessed by `D₁ = diag(1, 2, 3, 4)`, `D₂ : e₁ ↦ e₄`, and `D₃ : e₁ ↦ e₃, e₂ ↦ 2 α e₄`. -/
theorem three_le_finrank_derivationLieAlgebra_L4_23 (lam alpha : ℂ) :
    3 ≤ Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (L4_23 lam alpha).Alg) := by
  let f : (Fin 3 → ℂ) →ₗ[ℂ] LinearMap.ker (derivationSystemMatrix (L4_23 lam alpha)).mulVecLin :=
    { toFun := fun x ↦ ⟨L4_23_basisVec alpha x,
        (mem_ker_derivSys_L4_23_iff lam alpha _).mpr (by simp [L4_23_basisVec])⟩
      map_add' := fun x y ↦ by
        ext ⟨p, q⟩
        fin_cases p <;> fin_cases q <;> simp [L4_23_basisVec, mul_add]
      map_smul' := fun r x ↦ by
        ext ⟨p, q⟩
        fin_cases p <;> fin_cases q <;> simp [L4_23_basisVec] <;> ring }
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hval := congrArg Subtype.val hxy
    ext i
    fin_cases i
    · simpa [f, L4_23_basisVec] using congrFun hval (0, 0)
    · simpa [f, L4_23_basisVec] using congrFun hval (3, 0)
    · simpa [f, L4_23_basisVec] using congrFun hval (2, 0)
  have hle := f.finrank_le_finrank_of_injective hinj
  rw [(derivationLieAlgebraEquivKer (L4_23 lam alpha)).finrank_eq]
  simpa [Module.finrank_fin_fun] using hle

/-- Away from the locus `lam * ((lam - lam ^ 2) * alpha + lam + 3) = 0`, `L4_23 lam alpha` has
derivation dimension `3`. -/
theorem finrank_derivationLieAlgebra_L4_23_eq_three {lam alpha : ℂ}
    (h : lam * ((lam - lam ^ 2) * alpha + lam + 3) ≠ 0) :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (L4_23 lam alpha).Alg) = 3 := by
  let e : LinearMap.ker (derivationSystemMatrix (L4_23 lam alpha)).mulVecLin ≃ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun v ↦ ![v.1 (0, 0), v.1 (3, 0), v.1 (2, 0)]
      invFun := fun x ↦ ⟨L4_23_basisVec alpha x,
        (mem_ker_derivSys_L4_23_iff lam alpha _).mpr (by simp [L4_23_basisVec])⟩
      left_inv := fun v ↦ by
        obtain ⟨h01, h02, h03, h12, h13, h23, h11, h22, h33, h21, h31, h32, h10⟩ :=
          (mem_ker_derivSys_L4_23_iff lam alpha v.1).mp v.2
        have hv10 : v.1 (1, 0) = 0 := (mul_eq_zero.mp h10).resolve_left h
        ext ⟨p, q⟩
        fin_cases p <;> fin_cases q <;>
          simp [L4_23_basisVec, h01, h02, h03, h12, h13, h23, h11, h22, h33, h21, h31, h32, hv10]
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp [L4_23_basisVec]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
  rw [(derivationLieAlgebraEquivKer (L4_23 lam alpha)).finrank_eq, e.finrank_eq,
    Module.finrank_fin_fun]

/-- `L4_23 2 0` has derivation dimension `3`. -/
theorem finrank_derivationLieAlgebra_L4_23_two_zero :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (L4_23 2 0).Alg) = 3 :=
  finrank_derivationLieAlgebra_L4_23_eq_three (by norm_num)

/-- Erratum witness (`main.tex:1225`): on the exceptional locus
`lam * ((lam - lam ^ 2) * alpha + lam + 3) = 0`, `L4_23 lam alpha` has derivation dimension `4`,
not `3` (e.g. `L4_23 0 0` has derivation dimension `4`). -/
theorem finrank_derivationLieAlgebra_L4_23_eq_four {lam alpha : ℂ}
    (h : lam * ((lam - lam ^ 2) * alpha + lam + 3) = 0) :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (L4_23 lam alpha).Alg) = 4 := by
  let invVec (x : Fin 4 → ℂ) : Fin 4 × Fin 4 → ℂ
    | (0, 0) => x 0
    | (1, 1) => 2 * x 0
    | (2, 2) => 3 * x 0
    | (3, 3) => 4 * x 0
    | (3, 0) => x 1
    | (2, 0) => x 2
    | (3, 1) => 2 * alpha * x 2
    | (1, 0) => x 3
    | (2, 1) => (lam + 1) * x 3
    | (3, 2) => (lam * alpha + 1 + (lam + 1) * ((2 - lam) * alpha + 1)) * x 3
    | _ => 0
  let e : LinearMap.ker (derivationSystemMatrix (L4_23 lam alpha)).mulVecLin ≃ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun v ↦ ![v.1 (0, 0), v.1 (3, 0), v.1 (2, 0), v.1 (1, 0)]
      invFun := fun x ↦ ⟨invVec x, (mem_ker_derivSys_L4_23_iff lam alpha _).mpr (by
        simp [invVec, h])⟩
      left_inv := fun v ↦ by
        obtain ⟨h01, h02, h03, h12, h13, h23, h11, h22, h33, h21, h31, h32, _⟩ :=
          (mem_ker_derivSys_L4_23_iff lam alpha v.1).mp v.2
        ext ⟨p, q⟩
        fin_cases p <;> fin_cases q <;>
          simp [invVec, h01, h02, h03, h12, h13, h23, h11, h22, h33, h21, h31, h32]
      right_inv := fun x ↦ by ext i; fin_cases i <;> simp [invVec]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
  rw [(derivationLieAlgebraEquivKer (L4_23 lam alpha)).finrank_eq, e.finrank_eq,
    Module.finrank_fin_fun]

/-- `L4_23 0 0` has derivation dimension `4` (counterexample to the unqualified `= 3` claim at
`main.tex:1225`). -/
theorem finrank_derivationLieAlgebra_L4_23_zero_zero :
    Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ (L4_23 0 0).Alg) = 4 :=
  finrank_derivationLieAlgebra_L4_23_eq_four (by norm_num)

end DerivationDimensions

/-! ### 3. Degenerations Rows 1–12 (`main.tex:1239-1270`), Errata Counterexamples & Repairs -/

section Degenerations

private lemma familyDegeneratesTo_of_diagonal {α : Type*} {n : ℕ}
    {μ : α → AlgStruct ℂ n} {I : Set α} {c : AlgStruct ℂ n}
    (f : ℂ → α) (d : ℂ → Fin n → ℂ)
    (hvalid : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, f t ∈ I ∧ ∀ i : Fin n, d t i ≠ 0)
    (htend : ∀ i j k : Fin n, Filter.Tendsto
      (fun t ↦ d t i * d t j * (d t k)⁻¹ * μ (f t) (i, j, k))
      (nhdsWithin 0 {0}ᶜ) (nhds (c (i, j, k)))) :
    FamilyDegeneratesTo μ I c := by
  refine familyDegeneratesTo_of_basisMul_tendsto (f := f) (a := fun t ↦ Matrix.diagonal (d t)) ?_
    (fun t (ijk : Fin n × Fin n × Fin n) ↦
      d t ijk.1 * d t ijk.2.1 * (d t ijk.2.2)⁻¹ * μ (f t) ijk) ?_ htend
  · filter_upwards [hvalid] with t ⟨hf, hd⟩
    exact ⟨hf, by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i⟩
  · filter_upwards [hvalid] with t ⟨_, hd⟩ i j
    ext m
    simp only [AlgStruct.toBilinMap_apply, Matrix.diagonal_apply, ite_mul, mul_ite, mul_zero,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq',
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hm0 := hd m
    field_simp [hm0]

private lemma degeneratesTo_of_diagonal {n : ℕ} {c₁ c₂ : AlgStruct ℂ n} (d : ℂ → Fin n → ℂ)
    (hvalid : ∀ᶠ t in nhdsWithin 0 {0}ᶜ, ∀ i : Fin n, d t i ≠ 0)
    (htend : ∀ i j k : Fin n, Filter.Tendsto
      (fun t ↦ d t i * d t j * (d t k)⁻¹ * c₁ (i, j, k))
      (nhdsWithin 0 {0}ᶜ) (nhds (c₂ (i, j, k)))) :
    DegeneratesTo c₁ c₂ :=
  (familyDegeneratesTo_singleton_iff (μ := fun _ : Unit ↦ c₁) (a := ())).mp
    (familyDegeneratesTo_of_diagonal (fun _ ↦ ()) d
      (by filter_upwards [hvalid] with t ht using ⟨Set.mem_singleton (), ht⟩) htend)

private lemma tendsto_id_nhdsWithin_zero :
    Filter.Tendsto (fun t : ℂ ↦ t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto

private lemma zpow_tendsto_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    Filter.Tendsto (fun t : ℂ ↦ t ^ m) (nhdsWithin 0 {0}ᶜ)
      (nhds (if m = 0 then (1 : ℂ) else 0)) := by
  have h := tendsto_id_nhdsWithin_zero.zpow₀ m (Or.inr hm)
  split_ifs with hm0
  · simp [hm0]
  · simpa [zero_zpow m hm0] using h

private lemma degeneratesTo_of_zpow_diagonal {c₁ c₂ : AlgStruct ℂ 4} (w : Fin 4 → ℤ)
    (hw : ∀ i j k : Fin 4, c₁ (i, j, k) ≠ 0 →
      0 ≤ w i + w j - w k ∧
        (if w i + w j - w k = 0 then c₁ (i, j, k) else 0) = c₂ (i, j, k))
    (hzero : ∀ i j k : Fin 4, c₁ (i, j, k) = 0 → c₂ (i, j, k) = 0) :
    DegeneratesTo c₁ c₂ := by
  refine degeneratesTo_of_diagonal (fun t i ↦ t ^ w i) ?_ (fun i j k ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0) i
    exact zpow_ne_zero _ ht
  · by_cases hc1 : c₁ (i, j, k) = 0
    · simp only [hc1, mul_zero, hzero i j k hc1]
      exact tendsto_const_nhds
    · obtain ⟨hnn, heq⟩ := hw i j k hc1
      have hfun : (fun t : ℂ ↦ t ^ w i * t ^ w j * (t ^ w k)⁻¹ * c₁ (i, j, k)) =ᶠ[nhdsWithin 0 {0}ᶜ]
          (fun t : ℂ ↦ t ^ (w i + w j - w k) * c₁ (i, j, k)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        rw [← zpow_add₀ ht, ← zpow_neg, ← zpow_add₀ ht, sub_eq_add_neg]
      refine Filter.Tendsto.congr' hfun.symm ?_
      rw [← heq]
      simpa [ite_mul, zero_mul] using (zpow_tendsto_of_nonneg hnn).mul_const (c₁ (i, j, k))

/-! #### Row 1 (`main.tex:1240-1243`): `L4_12(*) → N4_20(α)` -/

/-- Printed parametrized basis for Row 1 (`main.tex:1240-1243`), which swaps `E₁^t` and `E₂^t`
relative to `N^4_{20}(\alpha)`. -/
noncomputable def row1_printed_basis (alpha t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![ ![1 / (alpha * t - alpha * t ^ 2), 1 / (alpha * (t - 1)),
        (1 + alpha - 2 * t - alpha * t) / (alpha ^ 2 * (t - 1) * t ^ 2), 0],
     ![0, 1 / (alpha * (t - 1)), 1 / (alpha ^ 2 * t - alpha ^ 2 * t ^ 2), 0],
     ![0, 0, 1 / (alpha ^ 2 * (t - 1) * t), -(1 + alpha) / (alpha ^ 3 * (t - 1) * t ^ 2)],
     ![0, 0, 0, 1 / (alpha ^ 3 * (t - 1) ^ 2 * t)] ]

theorem row1_printed_basis_def (alpha t : ℂ) :
    row1_printed_basis alpha t =
      ![ ![1 / (alpha * t - alpha * t ^ 2), 1 / (alpha * (t - 1)),
            (1 + alpha - 2 * t - alpha * t) / (alpha ^ 2 * (t - 1) * t ^ 2), 0],
         ![0, 1 / (alpha * (t - 1)), 1 / (alpha ^ 2 * t - alpha ^ 2 * t ^ 2), 0],
         ![0, 0, 1 / (alpha ^ 2 * (t - 1) * t), -(1 + alpha) / (alpha ^ 3 * (t - 1) * t ^ 2)],
         ![0, 0, 0, 1 / (alpha ^ 3 * (t - 1) ^ 2 * t)] ] := by rfl

@[simp] theorem row1_printed_basis_apply (alpha t : ℂ) (i j : Fin 4) :
    row1_printed_basis alpha t i j =
      (![ ![1 / (alpha * t - alpha * t ^ 2), 1 / (alpha * (t - 1)),
            (1 + alpha - 2 * t - alpha * t) / (alpha ^ 2 * (t - 1) * t ^ 2), 0],
         ![0, 1 / (alpha * (t - 1)), 1 / (alpha ^ 2 * t - alpha ^ 2 * t ^ 2), 0],
         ![0, 0, 1 / (alpha ^ 2 * (t - 1) * t), -(1 + alpha) / (alpha ^ 3 * (t - 1) * t ^ 2)],
         ![0, 0, 0, 1 / (alpha ^ 3 * (t - 1) ^ 2 * t)] ] : Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

/-- Erratum counterexample for Row 1 (`main.tex:1240-1243`): for every `alpha : ℂ` (e.g.
`alpha = 3`), the printed basis `row1_printed_basis alpha` fails to define an eventually
parametrized basis for `L4_12(t) → N4_20 alpha`. -/
theorem not_eventuallyIsFamilyParametrizedBasis_row1_printed (alpha : ℂ) :
    ¬ EventuallyIsFamilyParametrizedBasis L4_12 {lam | lam ≠ 0} (N4_20 alpha)
      id (row1_printed_basis alpha) := by
  intro h
  rcases eventuallyIsFamilyParametrizedBasis_iff.mp h with ⟨hvalid, htend⟩
  by_cases ha : alpha = 0
  · subst ha
    have hdet0 : ∀ t : ℂ, (row1_printed_basis 0 t).det = 0 := fun t ↦ by
      rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp)]
      simp [Fin.prod_univ_four]
    obtain ⟨t, ht, _⟩ := (hvalid.and self_mem_nhdsWithin).exists
    exact ht.2 (hdet0 t)
  · have ht1 : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, t - 1 ≠ 0 :=
      eventually_nhdsWithin_of_eventually_nhds
        ((continuous_id.sub continuous_const).continuousAt.eventually_ne (by norm_num))
    have h012 : Filter.Tendsto
        (fun t ↦ paramBasisStruct (L4_12 t) (row1_printed_basis alpha) t (0, 1, 2))
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa using htend 0 1 2
    have hcoord : (fun t ↦ paramBasisStruct (L4_12 t) (row1_printed_basis alpha) t (0, 1, 2))
        =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t ↦ t / (t - 1)) := by
      filter_upwards [self_mem_nhdsWithin, hvalid, ht1] with t (ht0 : t ≠ 0) ⟨_, hdet⟩ ht1'
      obtain ⟨c, hc⟩ : ∃ c, c = paramBasisStruct (L4_12 t) (row1_printed_basis alpha) t :=
        ⟨_, rfl⟩
      have hmul := toBilinMap_paramBasis (c₁ := L4_12 t) hdet 0 1
      rw [← hc] at hmul
      have h0 := congrFun hmul 0
      have h1 := congrFun hmul 1
      have h2 := congrFun hmul 2
      simp only [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, L4_12_apply,
        row1_printed_basis_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
        at h0 h1 h2
      norm_num at h0 h1 h2
      have hc0 : c (0, 1, 0) = 0 := by
        have hp : 1 / (alpha * t - alpha * t ^ 2) ≠ 0 :=
          div_ne_zero one_ne_zero (by
            have hfac : alpha * t - alpha * t ^ 2 = alpha * t * (1 - t) := by ring
            rw [hfac]
            exact mul_ne_zero (mul_ne_zero ha ht0)
              (sub_ne_zero.mpr (fun heq ↦ ht1' (by linear_combination -heq))))
        exact h0.resolve_right (by simpa using hp)
      rw [hc0, zero_mul, zero_add] at h1
      have hc1 : c (0, 1, 1) = 0 := by
        have hp : 1 / (alpha * (t - 1)) ≠ 0 :=
          div_ne_zero one_ne_zero (mul_ne_zero ha ht1')
        exact (mul_eq_zero.mp h1.symm).resolve_right (by simpa using hp)
      rw [hc0, hc1, zero_mul, zero_mul, zero_add, zero_add] at h2
      rw [← hc]
      field_simp [ha, ht0, ht1'] at h2 ⊢
      linear_combination -h2
    have hlim0 : Filter.Tendsto (fun t : ℂ ↦ t / (t - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℂ ↦ t / (t - 1)) 0 := by fun_prop (disch := norm_num)
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    exact zero_ne_one (tendsto_nhds_unique hlim0 (h012.congr' hcoord))

/-- Repaired parametrized basis for Row 1 (swapping `E₁^t` and `E₂^t` from `main.tex:1241-1242`). -/
noncomputable def row1_repaired_basis (alpha t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![ ![0, 1 / (alpha * (t - 1)), 1 / (alpha ^ 2 * t - alpha ^ 2 * t ^ 2), 0],
     ![1 / (alpha * t - alpha * t ^ 2), 1 / (alpha * (t - 1)),
        (1 + alpha - 2 * t - alpha * t) / (alpha ^ 2 * (t - 1) * t ^ 2), 0],
     ![0, 0, 1 / (alpha ^ 2 * (t - 1) * t), -(1 + alpha) / (alpha ^ 3 * (t - 1) * t ^ 2)],
     ![0, 0, 0, 1 / (alpha ^ 3 * (t - 1) ^ 2 * t)] ]

theorem row1_repaired_basis_def (alpha t : ℂ) :
    row1_repaired_basis alpha t =
      ![ ![0, 1 / (alpha * (t - 1)), 1 / (alpha ^ 2 * t - alpha ^ 2 * t ^ 2), 0],
         ![1 / (alpha * t - alpha * t ^ 2), 1 / (alpha * (t - 1)),
            (1 + alpha - 2 * t - alpha * t) / (alpha ^ 2 * (t - 1) * t ^ 2), 0],
         ![0, 0, 1 / (alpha ^ 2 * (t - 1) * t), -(1 + alpha) / (alpha ^ 3 * (t - 1) * t ^ 2)],
         ![0, 0, 0, 1 / (alpha ^ 3 * (t - 1) ^ 2 * t)] ] := by rfl

@[simp] theorem row1_repaired_basis_apply (alpha t : ℂ) (i j : Fin 4) :
    row1_repaired_basis alpha t i j =
      (![ ![0, 1 / (alpha * (t - 1)), 1 / (alpha ^ 2 * t - alpha ^ 2 * t ^ 2), 0],
         ![1 / (alpha * t - alpha * t ^ 2), 1 / (alpha * (t - 1)),
            (1 + alpha - 2 * t - alpha * t) / (alpha ^ 2 * (t - 1) * t ^ 2), 0],
         ![0, 0, 1 / (alpha ^ 2 * (t - 1) * t), -(1 + alpha) / (alpha ^ 3 * (t - 1) * t ^ 2)],
         ![0, 0, 0, 1 / (alpha ^ 3 * (t - 1) ^ 2 * t)] ] : Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

private lemma row1_repaired_basis_det_ne_zero {a t : ℂ} (ha : a ≠ 0) (ht0 : t ≠ 0)
    (ht1 : t - 1 ≠ 0) : (row1_repaired_basis a t).det ≠ 0 := by
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    (row1_repaired_basis a t).submatrix (Equiv.swap (0 : Fin 4) 1) id
  have hperm := Matrix.det_permute (Equiv.swap (0 : Fin 4) 1) (row1_repaired_basis a t)
  have hMup : M.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [M, Equiv.swap_apply_def]
  have hMdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hMup, Fin.prod_univ_four]
    have h1t : 1 - t ≠ 0 := fun h ↦ ht1 (by linear_combination -h)
    have hm : a * t - a * t ^ 2 = a * t * (1 - t) := by ring
    simp only [M, Matrix.submatrix_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1),
      id_eq, row1_repaired_basis_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three]
    rw [hm]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero ha ht0) h1t)
    · exact div_ne_zero one_ne_zero (mul_ne_zero ha ht1)
    · exact div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) ht1) ht0)
    · exact div_ne_zero one_ne_zero
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 2 ht1)) ht0)
  intro h0
  rw [h0, mul_zero] at hperm
  exact hMdet hperm

private noncomputable def row1Struct (a t : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 2, t / (t - 1)), (0, 0, 3, a), (0, 1, 2, 1), (0, 2, 3, 1),
    (1, 0, 2, t / (t - 1)), (1, 1, 2, t / (t - 1)), (1, 1, 3, 1), (1, 2, 3, 1), (2, 1, 3, -1)]

private lemma row1Struct_apply (a t : ℂ) (i j k : Fin 4) :
    row1Struct a t (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then t / (t - 1) else if i = 0 ∧ j = 0 ∧ k = 3 then a
      else if i = 0 ∧ j = 1 ∧ k = 2 then 1 else if i = 0 ∧ j = 2 ∧ k = 3 then 1
      else if i = 1 ∧ j = 0 ∧ k = 2 then t / (t - 1)
      else if i = 1 ∧ j = 1 ∧ k = 2 then t / (t - 1) else if i = 1 ∧ j = 1 ∧ k = 3 then 1
      else if i = 1 ∧ j = 2 ∧ k = 3 then 1 else if i = 2 ∧ j = 1 ∧ k = 3 then -1 else 0 := by
  rw [row1Struct, mkAlgStruct_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

private lemma row1_repaired_basis_mul {a t : ℂ} (ha : a ≠ 0) (ht0 : t ≠ 0) (ht1 : t - 1 ≠ 0)
    (i j : Fin 4) :
    (L4_12 t).toBilinMap (row1_repaired_basis a t i) (row1_repaired_basis a t j) =
      ∑ k, row1Struct a t (i, j, k) • row1_repaired_basis a t k := by
  have h1t : 1 - t ≠ 0 := fun h ↦ ht1 (by linear_combination -h)
  ext m
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
      AlgStruct.toBilinMap_apply, row1_repaired_basis_apply, L4_12_apply, row1Struct_apply,
      Fin.sum_univ_four, Finset.sum_apply, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ite_smul, one_smul, zero_smul,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, one_ne_zero, zero_ne_one,
      and_self, and_true, true_and, and_false, false_and, ↓reduceIte, ite_self, mul_ite, mul_one,
      mul_zero, zero_mul, zero_add, add_zero, neg_add_rev, one_div, mul_inv_rev] <;>
    field_simp [ha, ht0, ht1, h1t] <;>
    ring

/-- **Row 1** (`main.tex:1240-1243`, repaired): `L^4_{12}(λ)_{λ ≠ 0} → N^4_{20}(α)` for all
`alpha : ℂ`. -/
theorem familyDegeneratesTo_L4_12_N4_20 (alpha : ℂ) :
    FamilyDegeneratesTo L4_12 {lam | lam ≠ 0} (N4_20 alpha) := by
  have ht1 : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, t - 1 ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_id.sub continuous_const).continuousAt.eventually_ne (by norm_num))
  by_cases ha : alpha = 0
  · subst ha
    refine familyDegeneratesTo_of_basisMul_tendsto (f := id)
      (a := fun t ↦ row1_repaired_basis t t) ?_ (fun t ↦ row1Struct t t) ?_ (fun i j k ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin, ht1] with t (ht0 : t ≠ 0) ht1'
      exact ⟨ht0, row1_repaired_basis_det_ne_zero ht0 ht0 ht1'⟩
    · filter_upwards [self_mem_nhdsWithin, ht1] with t (ht0 : t ≠ 0) ht1' i j
      exact row1_repaired_basis_mul ht0 ht0 ht1' i j
    · have hdiv : Filter.Tendsto (fun t : ℂ ↦ t / (t - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          (by have : ContinuousAt (fun t : ℂ ↦ t / (t - 1)) 0 := by fun_prop (disch := norm_num)
              simpa using this.tendsto)
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [row1Struct_apply, N4_20_apply, tendsto_id_nhdsWithin_zero, hdiv]
  · refine familyDegeneratesTo_of_basisMul_tendsto (f := id)
      (a := fun t ↦ row1_repaired_basis alpha t) ?_ (fun t ↦ row1Struct alpha t) ?_
      (fun i j k ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin, ht1] with t (ht0 : t ≠ 0) ht1'
      exact ⟨ht0, row1_repaired_basis_det_ne_zero ha ht0 ht1'⟩
    · filter_upwards [self_mem_nhdsWithin, ht1] with t (ht0 : t ≠ 0) ht1' i j
      exact row1_repaired_basis_mul ha ht0 ht1' i j
    · have hdiv : Filter.Tendsto (fun t : ℂ ↦ t / (t - 1)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          (by have : ContinuousAt (fun t : ℂ ↦ t / (t - 1)) 0 := by fun_prop (disch := norm_num)
              simpa using this.tendsto)
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [row1Struct_apply, N4_20_apply, hdiv]

/-- Corollary of Row 1: `N^4_{20}(α)` belongs to `zariskiClosure ℂ (orbitUnion L4_12 Set.univ)`. -/
theorem N4_20_mem_zariskiClosure_orbitUnion_L4_12 (alpha : ℂ) :
    N4_20 alpha ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  familyDegeneratesTo_def.mp
    ((familyDegeneratesTo_L4_12_N4_20 alpha).mono (Set.subset_univ _))

/-! #### Row 2 (`main.tex:1244-1246`): `L4_23(*) → N4_22(λ)` -/

/-- Printed parametrized basis for Row 2 (`main.tex:1244-1246`), valid for `lam ≠ 0` but
failing at `lam = 0` (`E₄^t = -t² e₄` yields `e₁ e₃ → 4 e₄ ≠ 2 e₄`). -/
noncomputable def row2_printed_basis (lam t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![t, t ^ 2, t ^ 3, -(2 * t ^ 3) / (2 * t + lam)]

theorem row2_printed_basis_def (lam t : ℂ) :
    row2_printed_basis lam t = Matrix.diagonal ![t, t ^ 2, t ^ 3, -(2 * t ^ 3) / (2 * t + lam)] :=
  by rfl

@[simp] theorem row2_printed_basis_apply (lam t : ℂ) (i j : Fin 4) :
    row2_printed_basis lam t i j =
      Matrix.diagonal ![t, t ^ 2, t ^ 3, -(2 * t ^ 3) / (2 * t + lam)] i j := by rfl

/-- Erratum counterexample for Row 2 at `lam = 0` (`main.tex:1244-1246`): the printed basis
`row2_printed_basis 0` yields structure constant `4 - 2 t² → 4 ≠ 2 = N4_22 0 (0, 2, 3)`. -/
theorem not_eventuallyIsFamilyParametrizedBasis_row2_printed_zero :
    ¬ EventuallyIsFamilyParametrizedBasis (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ
      (N4_22 0) (fun t ↦ (t, -(2 + t) / t ^ 2)) (row2_printed_basis 0) := by
  intro h
  rcases eventuallyIsFamilyParametrizedBasis_iff.mp h with ⟨hvalid, htend⟩
  have h023 : Filter.Tendsto
      (fun t ↦ paramBasisStruct (L4_23 t (-(2 + t) / t ^ 2)) (row2_printed_basis 0) t (0, 2, 3))
      (nhdsWithin 0 {0}ᶜ) (nhds 2) := by
    simpa using htend 0 2 3
  have hcoord :
      (fun t ↦ paramBasisStruct (L4_23 t (-(2 + t) / t ^ 2)) (row2_printed_basis 0) t (0, 2, 3))
        =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t ↦ 4 - 2 * t ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, hvalid] with t (ht0 : t ≠ 0) ⟨_, hdet⟩
    obtain ⟨c, hc⟩ : ∃ c,
        c = paramBasisStruct (L4_23 t (-(2 + t) / t ^ 2)) (row2_printed_basis 0) t := ⟨_, rfl⟩
    have hmul := toBilinMap_paramBasis (c₁ := L4_23 t (-(2 + t) / t ^ 2)) hdet 0 2
    rw [← hc] at hmul
    have h3 := congrFun hmul 3
    simp only [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, L4_23_apply,
      row2_printed_basis_apply, Matrix.diagonal_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h3
    have h3' : t * t ^ 3 * ((2 - t) * (-(2 + t) / t ^ 2) + 1) =
        c (0, 2, 3) * (-(2 * t ^ 3) / (2 * t + 0)) := by
      simpa using h3
    have ht2 : -(t ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 ht0)
    rw [← hc]
    apply mul_right_cancel₀ ht2
    calc c (0, 2, 3) * -(t ^ 2)
        = c (0, 2, 3) * (-(2 * t ^ 3) / (2 * t + 0)) := by field_simp [ht0]; ring
      _ = t * t ^ 3 * ((2 - t) * (-(2 + t) / t ^ 2) + 1) := h3'.symm
      _ = (4 - 2 * t ^ 2) * -(t ^ 2) := by field_simp [ht0]; ring
  have hlim4 : Filter.Tendsto (fun t : ℂ ↦ 4 - 2 * t ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 4) := by
    have hc : ContinuousAt (fun t : ℂ ↦ 4 - 2 * t ^ 2) 0 := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
  exact (by norm_num : (4 : ℂ) ≠ 2) (tendsto_nhds_unique hlim4 (h023.congr' hcoord))

/-- Repaired diagonal basis for Row 2 at `lam = 0` (`E₄^t = -2 t² e₄`). -/
noncomputable def row2_repaired_basis_zero (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![t, t ^ 2, t ^ 3, -2 * t ^ 2]

theorem row2_repaired_basis_zero_def (t : ℂ) :
    row2_repaired_basis_zero t = Matrix.diagonal ![t, t ^ 2, t ^ 3, -2 * t ^ 2] := by rfl

@[simp] theorem row2_repaired_basis_zero_apply (t : ℂ) (i j : Fin 4) :
    row2_repaired_basis_zero t i j =
      Matrix.diagonal ![t, t ^ 2, t ^ 3, -2 * t ^ 2] i j := by rfl

/-- **Row 2** (`main.tex:1244-1246`, repaired at `lam = 0`): `L^4_{23}(*, *) → N^4_{22}(λ)` for
all `lam : ℂ`. -/
theorem familyDegeneratesTo_L4_23_N4_22 (lam : ℂ) :
    FamilyDegeneratesTo (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ (N4_22 lam) := by
  by_cases hlam : lam = 0
  · subst hlam
    refine familyDegeneratesTo_of_diagonal
      (f := fun t ↦ (t, -(2 + t) / t ^ 2)) (d := fun t ↦ ![t, t ^ 2, t ^ 3, -2 * t ^ 2]) ?_
      (fun i j k ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
      refine ⟨Set.mem_univ _, fun i ↦ ?_⟩
      fin_cases i <;> simp [ht0]
    · have h023 : Filter.Tendsto (fun t : ℂ ↦
          -(t * t ^ 3 * ((t ^ 2)⁻¹ * 2⁻¹) * ((2 - t) * ((-t + -2) / t ^ 2) + 1)))
          (nhdsWithin 0 {0}ᶜ) (nhds 2) := by
        have hcon : (fun t : ℂ ↦
            -(t * t ^ 3 * ((t ^ 2)⁻¹ * 2⁻¹) * ((2 - t) * ((-t + -2) / t ^ 2) + 1)))
            =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t : ℂ ↦ 2 - t ^ 2) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
          field_simp [ht0]; ring
        refine Filter.Tendsto.congr' hcon.symm ?_
        have hc : ContinuousAt (fun t : ℂ ↦ 2 - t ^ 2) 0 := by fun_prop
        simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
      have h102 : Filter.Tendsto (fun t : ℂ ↦ t ^ 2 * t * (t ^ 3)⁻¹ * t)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hcon : (fun t : ℂ ↦ t ^ 2 * t * (t ^ 3)⁻¹ * t)
            =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t : ℂ ↦ t) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
          field_simp [ht0]
        exact Filter.Tendsto.congr' hcon.symm tendsto_id_nhdsWithin_zero
      have h113 : Filter.Tendsto (fun t : ℂ ↦
          -(t ^ 2 * t ^ 2 * ((t ^ 2)⁻¹ * 2⁻¹) * (t * ((-t + -2) / t ^ 2) + 1)))
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hcon : (fun t : ℂ ↦
            -(t ^ 2 * t ^ 2 * ((t ^ 2)⁻¹ * 2⁻¹) * (t * ((-t + -2) / t ^ 2) + 1)))
            =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t : ℂ ↦ t) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
          field_simp [ht0]; ring
        exact Filter.Tendsto.congr' hcon.symm tendsto_id_nhdsWithin_zero
      have h203 : Filter.Tendsto (fun t : ℂ ↦
          -(t ^ 3 * t * ((t ^ 2)⁻¹ * 2⁻¹) * (t * ((-t + -2) / t ^ 2) - 1)))
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hcon : (fun t : ℂ ↦
            -(t ^ 3 * t * ((t ^ 2)⁻¹ * 2⁻¹) * (t * ((-t + -2) / t ^ 2) - 1)))
            =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t : ℂ ↦ t * (t + 1)) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
          field_simp [ht0]; ring
        refine Filter.Tendsto.congr' hcon.symm ?_
        have hc : ContinuousAt (fun t : ℂ ↦ t * (t + 1)) 0 := by fun_prop
        simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
      have h11 : Filter.Tendsto (fun t : ℂ ↦ t * t * (t ^ 2)⁻¹)
          (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        have hcon : (fun t : ℂ ↦ t * t * (t ^ 2)⁻¹) =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
          field_simp [ht0]
        exact tendsto_const_nhds.congr' hcon.symm
      have h12 : Filter.Tendsto (fun t : ℂ ↦ t * t ^ 2 * (t ^ 3)⁻¹)
          (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        have hcon : (fun t : ℂ ↦ t * t ^ 2 * (t ^ 3)⁻¹)
            =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
          field_simp [ht0]
        exact tendsto_const_nhds.congr' hcon.symm
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [L4_23_apply, N4_22_apply, h023, h102, h113, h203, h11, h12]
  · have htl : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, t + lam ≠ 0 :=
      eventually_nhdsWithin_of_eventually_nhds
        ((continuous_id.add continuous_const).continuousAt.eventually_ne (by simpa using hlam))
    have h2tl : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, 2 * t + lam ≠ 0 :=
      eventually_nhdsWithin_of_eventually_nhds
        (((continuous_const.mul continuous_id).add continuous_const).continuousAt.eventually_ne
          (by simpa using hlam))
    refine familyDegeneratesTo_of_diagonal
      (f := fun t ↦ (t + lam, -(2 + t) / (t ^ 2 + t * lam)))
      (d := fun t ↦ ![t, t ^ 2, t ^ 3, -(2 * t ^ 3) / (2 * t + lam)]) ?_ (fun i j k ↦ ?_)
    · filter_upwards [self_mem_nhdsWithin, h2tl] with t (ht0 : t ≠ 0) h2t
      refine ⟨Set.mem_univ _, fun i ↦ ?_⟩
      fin_cases i <;> simp [ht0, h2t]
    · have h001 : Filter.Tendsto (fun t : ℂ ↦ t * t * (t ^ 2)⁻¹)
          (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        have hcon : (fun t : ℂ ↦ t * t * (t ^ 2)⁻¹) =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
          field_simp [ht0]
        exact tendsto_const_nhds.congr' hcon.symm
      have h012 : Filter.Tendsto (fun t : ℂ ↦ t * t ^ 2 * (t ^ 3)⁻¹)
          (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        have hcon : (fun t : ℂ ↦ t * t ^ 2 * (t ^ 3)⁻¹)
            =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
          field_simp [ht0]
        exact tendsto_const_nhds.congr' hcon.symm
      have h023 : Filter.Tendsto (fun t : ℂ ↦
          t * t ^ 3 * ((2 * t + lam) / -(2 * t ^ 3)) *
            ((2 - (t + lam)) * ((-t + -2) / (t ^ 2 + t * lam)) + 1))
          (nhdsWithin 0 {0}ᶜ) (nhds (2 - lam)) := by
        have hcon : (fun t : ℂ ↦
            t * t ^ 3 * ((2 * t + lam) / -(2 * t ^ 3)) *
              ((2 - (t + lam)) * ((-t + -2) / (t ^ 2 + t * lam)) + 1))
            =ᶠ[nhdsWithin 0 {0}ᶜ]
            (fun t : ℂ ↦ -(2 * t + lam) * (lam * t + lam + t ^ 2 - 2) / (t + lam)) := by
          filter_upwards [self_mem_nhdsWithin, htl, h2tl] with t (ht0 : t ≠ 0) htl' h2tl'
          have hfac : t ^ 2 + t * lam = t * (t + lam) := by ring
          rw [hfac]
          field_simp [ht0, htl', h2tl']
          ring
        refine Filter.Tendsto.congr' hcon.symm ?_
        have hc : ContinuousAt
            (fun t : ℂ ↦ -(2 * t + lam) * (lam * t + lam + t ^ 2 - 2) / (t + lam)) 0 := by
          fun_prop (disch := simpa using hlam)
        convert tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto using 2
        field_simp [hlam]; ring
      have h102 : Filter.Tendsto (fun t : ℂ ↦ t ^ 2 * t * (t ^ 3)⁻¹ * (t + lam))
          (nhdsWithin 0 {0}ᶜ) (nhds lam) := by
        have hcon : (fun t : ℂ ↦ t ^ 2 * t * (t ^ 3)⁻¹ * (t + lam))
            =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t : ℂ ↦ t + lam) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
          field_simp [ht0]
        refine Filter.Tendsto.congr' hcon.symm ?_
        have hc : ContinuousAt (fun t : ℂ ↦ t + lam) 0 := by fun_prop
        simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
      have h113 : Filter.Tendsto (fun t : ℂ ↦
          t ^ 2 * t ^ 2 * ((2 * t + lam) / -(2 * t ^ 3)) *
            ((t + lam) * ((-t + -2) / (t ^ 2 + t * lam)) + 1))
          (nhdsWithin 0 {0}ᶜ) (nhds lam) := by
        have hcon : (fun t : ℂ ↦
            t ^ 2 * t ^ 2 * ((2 * t + lam) / -(2 * t ^ 3)) *
              ((t + lam) * ((-t + -2) / (t ^ 2 + t * lam)) + 1))
            =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t : ℂ ↦ lam + 2 * t) := by
          filter_upwards [self_mem_nhdsWithin, htl, h2tl] with t (ht0 : t ≠ 0) htl' h2tl'
          have hfac : t ^ 2 + t * lam = t * (t + lam) := by ring
          rw [hfac]
          field_simp [ht0, htl', h2tl']
          ring
        refine Filter.Tendsto.congr' hcon.symm ?_
        have hc : ContinuousAt (fun t : ℂ ↦ lam + 2 * t) 0 := by fun_prop
        simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
      have h203 : Filter.Tendsto (fun t : ℂ ↦
          t ^ 3 * t * ((2 * t + lam) / -(2 * t ^ 3)) *
            ((t + lam) * ((-t + -2) / (t ^ 2 + t * lam)) - 1))
          (nhdsWithin 0 {0}ᶜ) (nhds lam) := by
        have hcon : (fun t : ℂ ↦
            t ^ 3 * t * ((2 * t + lam) / -(2 * t ^ 3)) *
              ((t + lam) * ((-t + -2) / (t ^ 2 + t * lam)) - 1))
            =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t : ℂ ↦ (lam + 2 * t) * (t + 1)) := by
          filter_upwards [self_mem_nhdsWithin, htl, h2tl] with t (ht0 : t ≠ 0) htl' h2tl'
          have hfac : t ^ 2 + t * lam = t * (t + lam) := by ring
          rw [hfac]
          field_simp [ht0, htl', h2tl']
          ring
        refine Filter.Tendsto.congr' hcon.symm ?_
        have hc : ContinuousAt (fun t : ℂ ↦ (lam + 2 * t) * (t + 1)) 0 := by fun_prop
        simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [L4_23_apply, N4_22_apply, h001, h012, h023, h102, h113, h203]

/-! #### Row 3 (`main.tex:1247-1249`): `L4_21(*) → L4_01` -/

/-- Printed parametrized basis for Row 3 (`main.tex:1247-1249`), whose `(0, 0, 1)` structure
constant equals `t⁻²` and diverges as `t → 0`. -/
def row3_printed_basis (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![ ![1, t ^ 2, 1 - 2 * t ^ 2 + t ^ 3, 0],
     ![0, t ^ 2, t ^ 2, t],
     ![0, 0, t, 1 - t ^ 2 + t ^ 3],
     ![0, 0, 0, t ^ 3] ]

theorem row3_printed_basis_def (t : ℂ) :
    row3_printed_basis t =
      ![ ![1, t ^ 2, 1 - 2 * t ^ 2 + t ^ 3, 0],
         ![0, t ^ 2, t ^ 2, t],
         ![0, 0, t, 1 - t ^ 2 + t ^ 3],
         ![0, 0, 0, t ^ 3] ] := by rfl

@[simp] theorem row3_printed_basis_apply (t : ℂ) (i j : Fin 4) :
    row3_printed_basis t i j =
      (![ ![1, t ^ 2, 1 - 2 * t ^ 2 + t ^ 3, 0],
         ![0, t ^ 2, t ^ 2, t],
         ![0, 0, t, 1 - t ^ 2 + t ^ 3],
         ![0, 0, 0, t ^ 3] ] : Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

/-- Erratum counterexample for Row 3 (`main.tex:1247-1249`): the printed basis fails to converge
to `L4_01` because its `(0, 0, 1)` structure constant is `t⁻²`. -/
theorem not_eventuallyIsFamilyParametrizedBasis_row3_printed :
    ¬ EventuallyIsFamilyParametrizedBasis L4_21 Set.univ L4_01
      (fun t ↦ -t) row3_printed_basis := by
  intro h
  rcases eventuallyIsFamilyParametrizedBasis_iff.mp h with ⟨hvalid, htend⟩
  have h001 : Filter.Tendsto
      (fun t ↦ paramBasisStruct (L4_21 (-t)) row3_printed_basis t (0, 0, 1))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    simpa using htend 0 0 1
  have hmul_one : (fun t : ℂ ↦ t ^ 2 *
      paramBasisStruct (L4_21 (-t)) row3_printed_basis t (0, 0, 1))
      =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin, hvalid] with t (ht0 : t ≠ 0) ⟨_, hdet⟩
    obtain ⟨c, hc⟩ : ∃ c, c = paramBasisStruct (L4_21 (-t)) row3_printed_basis t := ⟨_, rfl⟩
    have hmul := toBilinMap_paramBasis (c₁ := L4_21 (-t)) hdet 0 0
    rw [← hc] at hmul
    have h0 := congrFun hmul 0
    have h1 := congrFun hmul 1
    simp only [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, L4_21_apply,
      row3_printed_basis_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      at h0 h1
    norm_num at h0 h1
    have hc0 : c (0, 0, 0) = 0 := by linear_combination -h0
    rw [hc0, zero_mul, zero_add] at h1
    rw [← hc]
    linear_combination -h1
  have ht2 : Filter.Tendsto (fun t : ℂ ↦ t ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hc : ContinuousAt (fun t : ℂ ↦ t ^ 2) 0 := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
  have h0_eq_1 := tendsto_nhds_unique ((ht2.mul h001).congr' hmul_one) tendsto_const_nhds
  norm_num at h0_eq_1

/-- Repaired upper-triangular basis for Row 3 (`L4_21(-t) → L4_01`). -/
def row3_repaired_basis (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![ ![t, t ^ 2, 0, 0],
     ![0, t ^ 2, t ^ 3, t ^ 3],
     ![0, 0, t, 0],
     ![0, 0, 0, t ^ 3] ]

theorem row3_repaired_basis_def (t : ℂ) :
    row3_repaired_basis t =
      ![ ![t, t ^ 2, 0, 0],
         ![0, t ^ 2, t ^ 3, t ^ 3],
         ![0, 0, t, 0],
         ![0, 0, 0, t ^ 3] ] := by rfl

@[simp] theorem row3_repaired_basis_apply (t : ℂ) (i j : Fin 4) :
    row3_repaired_basis t i j =
      (![ ![t, t ^ 2, 0, 0],
         ![0, t ^ 2, t ^ 3, t ^ 3],
         ![0, 0, t, 0],
         ![0, 0, 0, t ^ 3] ] : Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

/-- **Row 3** (`main.tex:1247-1249`, repaired): `L^4_{21}(*) → L^4_{01}`. -/
theorem familyDegeneratesTo_L4_21_L4_01 :
    FamilyDegeneratesTo L4_21 Set.univ L4_01 := by
  let cₜ (t : ℂ) : AlgStruct ℂ 4 :=
    mkAlgStruct ℂ 4 [(0, 0, 1, 1), (0, 1, 3, 1), (1, 0, 2, t ^ 2), (1, 0, 3, t ^ 2),
      (1, 1, 3, t ^ 2), (1, 2, 3, 1), (2, 0, 3, 1)]
  have hcₜ_apply (t : ℂ) (i j k : Fin 4) :
      cₜ t (i, j, k) =
        if i = 0 ∧ j = 0 ∧ k = 1 then 1 else if i = 0 ∧ j = 1 ∧ k = 3 then 1
        else if i = 1 ∧ j = 0 ∧ k = 2 then t ^ 2 else if i = 1 ∧ j = 0 ∧ k = 3 then t ^ 2
        else if i = 1 ∧ j = 1 ∧ k = 3 then t ^ 2 else if i = 1 ∧ j = 2 ∧ k = 3 then 1
        else if i = 2 ∧ j = 0 ∧ k = 3 then 1 else 0 := by
    dsimp only [cₜ]; rw [mkAlgStruct_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp
  refine familyDegeneratesTo_of_basisMul_tendsto (f := fun t ↦ -t)
    (a := row3_repaired_basis) ?_ cₜ ?_ (fun i j k ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
    refine ⟨Set.mem_univ _, ?_⟩
    have hup : (row3_repaired_basis t).IsUpperTriangular := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
    rw [Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_four]
    simp [ht0]
  · filter_upwards [self_mem_nhdsWithin] with t _ i j
    ext m
    fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, hcₜ_apply] <;> ring
  · have ht2 : Filter.Tendsto (fun t : ℂ ↦ t ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℂ ↦ t ^ 2) 0 := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [hcₜ_apply, L4_01_apply, ht2]

/-! #### Rows 4–9 and 11–12 (`main.tex:1250-1269`) -/

/-- **Row 4** (`main.tex:1250-1251`): `L^4_{01} → L^4_{02}`. -/
theorem degeneratesTo_L4_01_L4_02 : DegeneratesTo L4_01 L4_02 :=
  degeneratesTo_of_zpow_diagonal ![0, 0, -1, -1]
    (fun i j k _ ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)

/-- **Row 5** (`main.tex:1252-1253`): `L^4_{01} → L^4_{03}`. -/
theorem degeneratesTo_L4_01_L4_03 : DegeneratesTo L4_01 L4_03 :=
  degeneratesTo_of_zpow_diagonal ![-1, -2, -1, -3]
    (fun i j k _ ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)

/-- **Row 6** (`main.tex:1254-1255`): `L^4_{01} → L^4_{04}`. -/
theorem degeneratesTo_L4_01_L4_04 : DegeneratesTo L4_01 L4_04 :=
  degeneratesTo_of_zpow_diagonal ![-1, -2, -2, -4]
    (fun i j k _ ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)

/-- **Row 7** (`main.tex:1256-1257`): `L^4_{06} → L^4_{05}`. -/
theorem degeneratesTo_L4_06_L4_05 : DegeneratesTo L4_06 L4_05 :=
  degeneratesTo_of_zpow_diagonal ![-1, -1, -2, -3]
    (fun i j k _ ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)

/-- **Row 8** (`main.tex:1258-1259`): `L^4_{12}(λ)_{λ ≠ 0} → L^4_{06}`. -/
theorem familyDegeneratesTo_L4_12_L4_06 :
    FamilyDegeneratesTo L4_12 {lam | lam ≠ 0} L4_06 := by
  refine familyDegeneratesTo_of_diagonal
    (f := fun t ↦ (t ^ 2)⁻¹) (d := fun t ↦ ![t ^ 3, t ^ 2, t ^ 4, t ^ 5]) ?_ (fun i j k ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
    refine ⟨inv_ne_zero (pow_ne_zero 2 ht0), fun i ↦ ?_⟩
    fin_cases i <;> simp [ht0]
  · have h1 : Filter.Tendsto (fun t : ℂ ↦ t ^ 3 * t ^ 3 * (t ^ 4)⁻¹ * (t ^ 2)⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦ t ^ 3 * t ^ 3 * (t ^ 4)⁻¹ * (t ^ 2)⁻¹)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact tendsto_const_nhds.congr' hcon.symm
    have h2 : Filter.Tendsto (fun t : ℂ ↦ t ^ 3 * t ^ 2 * (t ^ 5)⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦ t ^ 3 * t ^ 2 * (t ^ 5)⁻¹)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact tendsto_const_nhds.congr' hcon.symm
    have h3 : Filter.Tendsto (fun t : ℂ ↦ t ^ 2 * t ^ 3 * (t ^ 4)⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hcon : (fun t : ℂ ↦ t ^ 2 * t ^ 3 * (t ^ 4)⁻¹)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t : ℂ ↦ t) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact Filter.Tendsto.congr' hcon.symm tendsto_id_nhdsWithin_zero
    have h4 : Filter.Tendsto (fun t : ℂ ↦ t ^ 2 * t ^ 2 * (t ^ 4)⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦ t ^ 2 * t ^ 2 * (t ^ 4)⁻¹)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact tendsto_const_nhds.congr' hcon.symm
    have h5 : Filter.Tendsto (fun t : ℂ ↦ t ^ 2 * t ^ 4 * (t ^ 5)⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hcon : (fun t : ℂ ↦ t ^ 2 * t ^ 4 * (t ^ 5)⁻¹)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t : ℂ ↦ t) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact Filter.Tendsto.congr' hcon.symm tendsto_id_nhdsWithin_zero
    have h6 : Filter.Tendsto (fun t : ℂ ↦ t ^ 4 * t ^ 3 * (t ^ 5)⁻¹ * (t ^ 2)⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦ t ^ 4 * t ^ 3 * (t ^ 5)⁻¹ * (t ^ 2)⁻¹)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact tendsto_const_nhds.congr' hcon.symm
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [L4_12_apply, L4_06_apply, h1, h2, h3, h4, h5, h6]

/-- **Row 9** (`main.tex:1260-1261`): `L^4_{08} → L^4_{07}`. -/
theorem degeneratesTo_L4_08_L4_07 : DegeneratesTo L4_08 L4_07 :=
  degeneratesTo_of_zpow_diagonal ![-1, -1, -2, -3]
    (fun i j k _ ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)

/-- **Row 11** (`main.tex:1266-1267`): `L^4_{10} → L^4_{09}`. -/
theorem degeneratesTo_L4_10_L4_09 : DegeneratesTo L4_10 L4_09 :=
  degeneratesTo_of_zpow_diagonal ![-1, 0, -1, -2]
    (fun i j k _ ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)

/-- **Row 12** (`main.tex:1268-1269`): `L^4_{23}(*, *) → L^4_{10}`. -/
theorem familyDegeneratesTo_L4_23_L4_10 :
    FamilyDegeneratesTo (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ L4_10 := by
  have ht1 : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, t - 1 ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_id.sub continuous_const).continuousAt.eventually_ne (by norm_num))
  refine familyDegeneratesTo_of_diagonal
    (f := fun t ↦ (-1, (1 + t) / (1 - t)))
    (d := fun t ↦ ![t, t, t ^ 2, 2 * t ^ 3 / (t - 1)]) ?_ (fun i j k ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin, ht1] with t (ht0 : t ≠ 0) ht1'
    refine ⟨Set.mem_univ _, fun i ↦ ?_⟩
    fin_cases i <;> simp [ht0, ht1']
  · have h012 : Filter.Tendsto (fun t : ℂ ↦ t * t * (t ^ 2)⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦ t * t * (t ^ 2)⁻¹) =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact tendsto_const_nhds.congr' hcon.symm
    have h023 : Filter.Tendsto (fun t : ℂ ↦
        t * t ^ 2 * ((t - 1) / (2 * t ^ 3)) * ((2 + 1) * ((1 + t) / (1 - t)) + 1))
        (nhdsWithin 0 {0}ᶜ) (nhds (-2)) := by
      have hcon : (fun t : ℂ ↦
          t * t ^ 2 * ((t - 1) / (2 * t ^ 3)) * ((2 + 1) * ((1 + t) / (1 - t)) + 1))
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t : ℂ ↦ -(t + 2)) := by
        filter_upwards [self_mem_nhdsWithin, ht1] with t (ht0 : t ≠ 0) ht1'
        have h1t : 1 - t ≠ 0 := fun h ↦ ht1' (by linear_combination -h)
        field_simp [ht0, ht1', h1t]; ring
      refine Filter.Tendsto.congr' hcon.symm ?_
      have hc : ContinuousAt (fun t : ℂ ↦ -(t + 2)) 0 := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    have h113 : Filter.Tendsto (fun t : ℂ ↦
        t * t * ((t - 1) / (2 * t ^ 3)) * (-((1 + t) / (1 - t)) + 1))
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦
          t * t * ((t - 1) / (2 * t ^ 3)) * (-((1 + t) / (1 - t)) + 1))
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin, ht1] with t (ht0 : t ≠ 0) ht1'
        have h1t : 1 - t ≠ 0 := fun h ↦ ht1' (by linear_combination -h)
        field_simp [ht0, ht1', h1t]; ring
      exact tendsto_const_nhds.congr' hcon.symm
    have h203 : Filter.Tendsto (fun t : ℂ ↦
        t ^ 2 * t * ((t - 1) / (2 * t ^ 3)) * (-((1 + t) / (1 - t)) - 1))
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦
          t ^ 2 * t * ((t - 1) / (2 * t ^ 3)) * (-((1 + t) / (1 - t)) - 1))
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin, ht1] with t (ht0 : t ≠ 0) ht1'
        have h1t : 1 - t ≠ 0 := fun h ↦ ht1' (by linear_combination -h)
        field_simp [ht0, ht1', h1t]; ring
      exact tendsto_const_nhds.congr' hcon.symm
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [L4_23_apply, L4_10_apply, tendsto_id_nhdsWithin_zero, h012, h023, h113, h203]

/-! #### Row 10 (`main.tex:1263-1265`): `L4_16_g → L4_08` and `L4_16(*) → L4_08` -/

/-- Printed parametrized basis for Row 10 (`main.tex:1263-1265`). -/
noncomputable def row10_basis (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let p := Complex.I + t
  let q := 2 * Complex.I + t
  let r := t ^ 2 + 2 * Complex.I * t - 2
  ![ ![2 * t ^ 3 * (2 * Complex.I + 2 * t - Complex.I * t ^ 2) / (p ^ 2 * q ^ 3),
        Complex.I * t ^ 3 * r / (p ^ 2 * q ^ 3),
        -Complex.I * t ^ 4 * r ^ 2 / (p ^ 4 * q ^ 4), 0],
     ![0, -t ^ 2 * r / (t ^ 2 + 3 * Complex.I * t - 2) ^ 2, 0, 0],
     ![0, 0, t ^ 4 * r ^ 2 / (p ^ 4 * q ^ 4), t ^ 4 * r ^ 2 / (p ^ 4 * q ^ 4)],
     ![0, 0, 0, -2 * t ^ 4 * r ^ 3 / (p ^ 5 * q ^ 6)] ]

theorem row10_basis_def (t : ℂ) :
    row10_basis t =
      let p := Complex.I + t
      let q := 2 * Complex.I + t
      let r := t ^ 2 + 2 * Complex.I * t - 2
      ![ ![2 * t ^ 3 * (2 * Complex.I + 2 * t - Complex.I * t ^ 2) / (p ^ 2 * q ^ 3),
            Complex.I * t ^ 3 * r / (p ^ 2 * q ^ 3),
            -Complex.I * t ^ 4 * r ^ 2 / (p ^ 4 * q ^ 4), 0],
         ![0, -t ^ 2 * r / (t ^ 2 + 3 * Complex.I * t - 2) ^ 2, 0, 0],
         ![0, 0, t ^ 4 * r ^ 2 / (p ^ 4 * q ^ 4), t ^ 4 * r ^ 2 / (p ^ 4 * q ^ 4)],
         ![0, 0, 0, -2 * t ^ 4 * r ^ 3 / (p ^ 5 * q ^ 6)] ] := by rfl

@[simp] theorem row10_basis_apply (t : ℂ) (i j : Fin 4) :
    row10_basis t i j =
      let p := Complex.I + t
      let q := 2 * Complex.I + t
      let r := t ^ 2 + 2 * Complex.I * t - 2
      (![ ![2 * t ^ 3 * (2 * Complex.I + 2 * t - Complex.I * t ^ 2) / (p ^ 2 * q ^ 3),
            Complex.I * t ^ 3 * r / (p ^ 2 * q ^ 3),
            -Complex.I * t ^ 4 * r ^ 2 / (p ^ 4 * q ^ 4), 0],
         ![0, -t ^ 2 * r / (t ^ 2 + 3 * Complex.I * t - 2) ^ 2, 0, 0],
         ![0, 0, t ^ 4 * r ^ 2 / (p ^ 4 * q ^ 4), t ^ 4 * r ^ 2 / (p ^ 4 * q ^ 4)],
         ![0, 0, 0, -2 * t ^ 4 * r ^ 3 / (p ^ 5 * q ^ 6)] ] : Matrix (Fin 4) (Fin 4) ℂ) i j := by
  rfl

private noncomputable def row10Struct (t : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4 [(0, 0, 2, 1), (0, 1, 2, -Complex.I * t / (2 * Complex.I + t)), (0, 1, 3, 1),
    (0, 2, 3, -Complex.I * t), (1, 0, 2, Complex.I * t / (2 * Complex.I + t)),
    (1, 0, 3, -t ^ 2 / (t ^ 2 + 2 * Complex.I * t - 2)), (1, 1, 2, 1), (1, 2, 3, t),
    (2, 0, 3, 1), (2, 1, 3, Complex.I)]

private lemma row10Struct_apply (t : ℂ) (i j k : Fin 4) :
    row10Struct t (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then 1
      else if i = 0 ∧ j = 1 ∧ k = 2 then -Complex.I * t / (2 * Complex.I + t)
      else if i = 0 ∧ j = 1 ∧ k = 3 then 1
      else if i = 0 ∧ j = 2 ∧ k = 3 then -Complex.I * t
      else if i = 1 ∧ j = 0 ∧ k = 2 then Complex.I * t / (2 * Complex.I + t)
      else if i = 1 ∧ j = 0 ∧ k = 3 then -t ^ 2 / (t ^ 2 + 2 * Complex.I * t - 2)
      else if i = 1 ∧ j = 1 ∧ k = 2 then 1
      else if i = 1 ∧ j = 2 ∧ k = 3 then t
      else if i = 2 ∧ j = 0 ∧ k = 3 then 1
      else if i = 2 ∧ j = 1 ∧ k = 3 then Complex.I else 0 := by
  rw [row10Struct, mkAlgStruct_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

private lemma row10_basis_mul_coord {t : ℂ} (ht0 : t ≠ 0) (hp : Complex.I + t ≠ 0)
    (hq : 2 * Complex.I + t ≠ 0) {i j : Fin 4} (hi : i < 3) (hj : j < 3) (m : Fin 4) :
    (L4_16_g ((t + 2 * Complex.I) / t)).toBilinMap (row10_basis t i) (row10_basis t j) m =
      (∑ k, row10Struct t (i, j, k) • row10_basis t k) m := by
  have hfac : t ^ 2 + 3 * Complex.I * t - 2 = (Complex.I + t) * (2 * Complex.I + t) := by
    ring_nf; simp [Complex.I_sq]; ring
  have hq2 : Complex.I * 2 + t ≠ 0 := fun h0 ↦ hq (by linear_combination h0)
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hI2]; norm_num
  have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4]; ring
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, hI4, hI2]; norm_num
  have hI7 : Complex.I ^ 7 = -Complex.I := by rw [pow_succ, hI6]; ring
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
      AlgStruct.toBilinMap_apply, row10_basis_apply, L4_16_g_apply, L4_16_param_apply,
      row10Struct_apply, hfac, Fin.sum_univ_four, Finset.sum_apply, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      ite_smul, one_smul, zero_smul, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, one_ne_zero, zero_ne_one, and_self, and_true, true_and, and_false,
      false_and, ↓reduceIte, ite_self, mul_ite, mul_one, mul_zero, zero_mul, zero_add,
      add_zero] <;>
    field_simp [ht0, hp, hq, hq2] <;>
    ring_nf <;>
    simp only [hI2, hI3, hI4, hI5, hI6, hI7] <;>
    ring

private lemma row10_basis_mul {t : ℂ} (ht0 : t ≠ 0) (hp : Complex.I + t ≠ 0)
    (hq : 2 * Complex.I + t ≠ 0) (i j : Fin 4) :
    (L4_16_g ((t + 2 * Complex.I) / t)).toBilinMap (row10_basis t i) (row10_basis t j) =
      ∑ k, row10Struct t (i, j, k) • row10_basis t k := by
  by_cases hi : i < 3
  · by_cases hj : j < 3
    · exact funext (row10_basis_mul_coord ht0 hp hq hi hj)
    · have hj3 : j = 3 := by omega
      subst hj3
      ext m
      simp [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, row10Struct_apply]
  · have hi3 : i = 3 := by omega
    subst hi3
    ext m
    simp [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, row10Struct_apply]

/-- **Row 10 (branch-cut-free form)**: `L^4_{16,g}` degenerates to `L^4_{08}`. -/
theorem familyDegeneratesTo_L4_16_g_L4_08 :
    FamilyDegeneratesTo L4_16_g Set.univ L4_08 := by
  have hp : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, Complex.I + t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.add continuous_id).continuousAt.eventually_ne (by simp))
  have hq : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, 2 * Complex.I + t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.add continuous_id).continuousAt.eventually_ne (by simp))
  have hr : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, t ^ 2 + 2 * Complex.I * t - 2 ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  refine familyDegeneratesTo_of_basisMul_tendsto (f := fun t ↦ (t + 2 * Complex.I) / t)
    (a := row10_basis) ?_ row10Struct ?_ (fun i j k ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin, hp, hq, hr] with t (ht0 : t ≠ 0) hp' hq' hr'
    refine ⟨Set.mem_univ _, ?_⟩
    have hpq : t ^ 2 + 3 * Complex.I * t - 2 ≠ 0 := by
      have hfac : t ^ 2 + 3 * Complex.I * t - 2 = (Complex.I + t) * (2 * Complex.I + t) := by
        ring_nf; simp [Complex.I_sq]; ring
      rw [hfac]
      exact mul_ne_zero hp' hq'
    have hnum : 2 * Complex.I + 2 * t - Complex.I * t ^ 2 ≠ 0 := by
      have hfac : 2 * Complex.I + 2 * t - Complex.I * t ^ 2 =
          -Complex.I * (t ^ 2 + 2 * Complex.I * t - 2) := by
        ring_nf; simp [Complex.I_sq]
      rw [hfac]
      exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hr'
    have hup : (row10_basis t).IsUpperTriangular := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
    rw [Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_four]
    simp only [row10_basis_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 ht0)) hnum)
        (mul_ne_zero (pow_ne_zero 2 hp') (pow_ne_zero 3 hq'))
    · exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ht0)) hr')
        (pow_ne_zero 2 hpq)
    · exact div_ne_zero (mul_ne_zero (pow_ne_zero 4 ht0) (pow_ne_zero 2 hr'))
        (mul_ne_zero (pow_ne_zero 4 hp') (pow_ne_zero 4 hq'))
    · exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (pow_ne_zero 4 ht0))
          (pow_ne_zero 3 hr'))
        (mul_ne_zero (pow_ne_zero 5 hp') (pow_ne_zero 6 hq'))
  · filter_upwards [self_mem_nhdsWithin, hp, hq] with t (ht0 : t ≠ 0) hp' hq' i j
    exact row10_basis_mul ht0 hp' hq' i j
  · have hq0 : Filter.Tendsto (fun t : ℂ ↦ -(Complex.I * t) / (2 * Complex.I + t))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℂ ↦ -(Complex.I * t) / (2 * Complex.I + t)) 0 := by
        fun_prop (disch := simp)
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    have hq1 : Filter.Tendsto (fun t : ℂ ↦ Complex.I * t / (2 * Complex.I + t))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℂ ↦ Complex.I * t / (2 * Complex.I + t)) 0 := by
        fun_prop (disch := simp)
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    have hr0 : Filter.Tendsto (fun t : ℂ ↦ -t ^ 2 / (t ^ 2 + 2 * Complex.I * t - 2))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℂ ↦ -t ^ 2 / (t ^ 2 + 2 * Complex.I * t - 2)) 0 := by
        fun_prop (disch := norm_num)
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    have hlin : Filter.Tendsto (fun t : ℂ ↦ -(Complex.I * t)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℂ ↦ -(Complex.I * t)) 0 := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [row10Struct_apply, L4_08_apply, hq0, hq1, hr0, hlin, tendsto_id_nhdsWithin_zero]

/-- **Row 10** (`main.tex:1263-1265`): `L^4_{16}(λ)_{λ ≠ 0} → L^4_{08}` via Zariski density of
the right half-plane locus `{g : ℂ | 0 < g.re ∧ g ≠ 1}` where `L^4_{16,g}(g) = L^4_{16}((1-g²)/4)`.
-/
theorem familyDegeneratesTo_L4_16_L4_08 :
    FamilyDegeneratesTo L4_16 {lam | lam ≠ 0} L4_08 := by
  let S : Set (Unit → ℂ) := {x | 0 < (x ()).re ∧ x () ≠ 1}
  have hS_eq : S = Set.univ.pi (fun _ : Unit ↦ {g : ℂ | 0 < g.re ∧ g ≠ 1}) := by
    ext x; exact ⟨fun h _ _ ↦ h, fun h ↦ h () (Set.mem_univ ())⟩
  have hS_inf : ({g : ℂ | 0 < g.re ∧ g ≠ 1}).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ)) (fun a b hab ↦ ?_) (fun n ↦ ?_)
    · have : (a + 2 : ℕ) = b + 2 := Nat.cast_injective hab
      omega
    · refine ⟨by simp only [Complex.natCast_re]; positivity, ?_⟩
      intro h1
      have : (n + 2 : ℕ) = 1 := Nat.cast_injective (by simpa using h1)
      omega
  have hvan : MvPolynomial.vanishingIdeal ℂ S = ⊥ := by
    rw [hS_eq]
    exact MvPolynomial.vanishingIdeal_pi_eq_bot (fun _ ↦ hS_inf)
  have hS_dense : MvPolynomial.zariskiClosure ℂ S = Set.univ := by
    rw [MvPolynomial.zariskiClosure_apply, hvan, MvPolynomial.zeroLocus_bot, Set.top_eq_univ]
  have hmem_poly : L4_08 ∈ MvPolynomial.zariskiClosure ℂ
      (orbitUnion (polyFamily L4_16_g_poly) Set.univ) := by
    have heq : (polyFamily L4_16_g_poly : (Unit → ℂ) → AlgStruct ℂ 4) = fun x ↦ L4_16_g (x ()) :=
      funext fun x ↦ polyFamily_L4_16_g_poly x
    have hsub : orbitUnion L4_16_g Set.univ ⊆ orbitUnion (polyFamily L4_16_g_poly) Set.univ := by
      rintro c hc
      rcases mem_orbitUnion_iff.mp hc with ⟨g, _, hc⟩
      exact mem_orbitUnion_iff.mpr ⟨fun _ ↦ g, Set.mem_univ _, by simpa [heq] using hc⟩
    exact (MvPolynomial.zariskiClosure ℂ).monotone hsub
      (familyDegeneratesTo_def.mp familyDegeneratesTo_L4_16_g_L4_08)
  have hclos : MvPolynomial.zariskiClosure ℂ (orbitUnion (polyFamily L4_16_g_poly) Set.univ) ⊆
      MvPolynomial.zariskiClosure ℂ (orbitUnion (polyFamily L4_16_g_poly) S) := by
    refine ((MvPolynomial.zariskiClosure ℂ).isClosed_closure _).closure_le_iff.mpr fun c hc ↦ ?_
    rcases mem_orbitUnion_iff.mp hc with ⟨x₀, _, g, rfl⟩
    let Pg : (Fin 4 × Fin 4 × Fin 4) → MvPolynomial Unit ℂ := fun ijk ↦
      ∑ a, ∑ b, ∑ r,
        MvPolynomial.C (g.val ijk.2.2 r * (g⁻¹).val a ijk.1 * (g⁻¹).val b ijk.2.1) *
          L4_16_g_poly (a, b, r)
    have hPg (x : Unit → ℂ) :
        (fun ijk ↦ MvPolynomial.aeval x (Pg ijk)) = conjAction g (polyFamily L4_16_g_poly x) := by
      ext ⟨i, j, k⟩
      simp only [Pg, map_sum, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply, ← polyFamily_apply, conjAction_apply]
    have hx₀ : x₀ ∈ MvPolynomial.zariskiClosure ℂ S := by
      rw [hS_dense]; exact Set.mem_univ x₀
    have himg := MvPolynomial.image_zariskiClosure_subset_zariskiClosure_image Pg S ⟨x₀, hx₀, rfl⟩
    dsimp only at himg; rw [hPg x₀] at himg
    refine (MvPolynomial.zariskiClosure ℂ).monotone ?_ himg
    rintro _ ⟨x, hx, rfl⟩; exact mem_orbitUnion_iff.mpr ⟨x, hx, g, (hPg x).symm⟩
  have hsub_L16 : orbitUnion (polyFamily L4_16_g_poly) S ⊆ orbitUnion L4_16 {lam | lam ≠ 0} := by
    rintro c hc
    rcases mem_orbitUnion_iff.mp hc with ⟨x, ⟨hre, hne1⟩, hc⟩
    have h1g : 1 + x () ≠ 0 := fun h0 ↦ by
      have hre0 := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
      linarith
    have hlam0 : (1 - x () ^ 2) / 4 ≠ 0 := by
      have hfac : 1 - x () ^ 2 = (1 - x ()) * (1 + x ()) := by ring
      refine div_ne_zero ?_ (by norm_num)
      rw [hfac]
      exact mul_ne_zero (sub_ne_zero.mpr hne1.symm) h1g
    rw [polyFamily_L4_16_g_poly, L4_16_g_eq_L4_16 hre] at hc
    exact mem_orbitUnion_iff.mpr ⟨(1 - x () ^ 2) / 4, hlam0, hc⟩
  rw [familyDegeneratesTo_def]
  exact (MvPolynomial.zariskiClosure ℂ).monotone hsub_L16 (hclos hmem_poly)

/-- Explicit membership formulation of Row 10 (`L^4_{08}` in the Zariski closure of `L^4_{16}`). -/
theorem L4_08_mem_zariskiClosure_orbitUnion_L4_16 :
    L4_08 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_16 {lam | lam ≠ 0}) :=
  familyDegeneratesTo_def.mp familyDegeneratesTo_L4_16_L4_08

end Degenerations

end

end Papers.arxiv_2106_00336
