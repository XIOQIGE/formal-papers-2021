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

public import Papers.arxiv_2106_00336.DegenerationsMid

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Table A Degenerations (Rows 19–23), Errata Repairs, and Closure Exhaustion

Formalization of Table A degenerations Rows 19–23 from `arXiv:2106.00336`, including printed
basis errata counterexamples and verified repairs for Rows 19, 22, and 23, together with the
exhaustion lemma placing all 24 non-Novikov 4D nilpotent LSA families and both 4D Novikov components
into `Cl(L^4_{12}) ∪ Cl(L^4_{21}) ∪ Cl(L^4_{23})`.

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety
open scoped Matrix

public section

/-! ### 1. Shared Degeneration Helpers -/

section Helpers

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

private lemma tendsto_nhdsWithin_zero_of_eq {p : ℂ → ℂ} {c : ℂ}
    (hp : ContinuousAt p 0) (hc : p 0 = c) :
    Filter.Tendsto p (nhdsWithin 0 {0}ᶜ) (nhds c) :=
  hc ▸ tendsto_nhdsWithin_of_tendsto_nhds hp.tendsto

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

private lemma exists_paramBasisStruct_mul_coords {c₁ : AlgStruct ℂ 4}
    {B : ℂ → Matrix (Fin 4) (Fin 4) ℂ} {t : ℂ} (hdet : (B t).det ≠ 0) (i j : Fin 4) :
    ∃ c : AlgStruct ℂ 4, c = paramBasisStruct c₁ B t ∧
      c₁.toBilinMap (B t i) (B t j) 0 = (∑ k : Fin 4, c (i, j, k) • B t k) 0 ∧
      c₁.toBilinMap (B t i) (B t j) 1 = (∑ k : Fin 4, c (i, j, k) • B t k) 1 ∧
      c₁.toBilinMap (B t i) (B t j) 2 = (∑ k : Fin 4, c (i, j, k) • B t k) 2 ∧
      c₁.toBilinMap (B t i) (B t j) 3 = (∑ k : Fin 4, c (i, j, k) • B t k) 3 := by
  refine ⟨paramBasisStruct c₁ B t, rfl, ?_⟩
  have hmul := toBilinMap_paramBasis (c₁ := c₁) hdet i j
  exact ⟨congrFun hmul 0, congrFun hmul 1, congrFun hmul 2, congrFun hmul 3⟩

private lemma L4_23_upperTri_mul {lam alpha s023 s102 s113 s203 b01 b12 b13 b23 b33 : ℂ}
    {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : B = ![![1, b01, 0, 0],
                ![0, 1, b12, b13],
                ![0, 0, 1, b23],
                ![0, 0, 0, b33]])
    {S : AlgStruct ℂ 4}
    (hS : ∀ i j k : Fin 4, S (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1
      else if i = 0 ∧ j = 1 ∧ k = 2 then 1
      else if i = 0 ∧ j = 2 ∧ k = 3 then s023
      else if i = 1 ∧ j = 0 ∧ k = 2 then s102
      else if i = 1 ∧ j = 0 ∧ k = 3 then 1
      else if i = 1 ∧ j = 1 ∧ k = 3 then s113
      else if i = 2 ∧ j = 0 ∧ k = 3 then s203
      else 0)
    (h00_2 : (1 + lam) * b01 = b12)
    (h00_3 : (lam * alpha + 1) * b01 ^ 2 = b13)
    (h01_3 : ((2 - lam) * alpha + 1) * b12 + (lam * alpha + 1) * b01 = b23)
    (h02_3 : (2 - lam) * alpha + 1 = s023 * b33)
    (h10_2 : lam = s102)
    (h10_3 : (lam * alpha - 1) * b12 + (lam * alpha + 1) * b01 = s102 * b23 + b33)
    (h11_3 : lam * alpha + 1 = s113 * b33)
    (h20_3 : lam * alpha - 1 = s203 * b33)
    (i j : Fin 4) :
    (L4_23 lam alpha).toBilinMap (B i) (B j) = ∑ k, S (i, j, k) • B k := by
  have solve_eq : ∀ {a b c d : ℂ}, a = b → a - b = c - d → c = d :=
    fun h1 h2 ↦ sub_eq_zero.mp (h2.symm.trans (sub_eq_zero.mpr h1))
  subst hB
  ext m
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
      AlgStruct.toBilinMap_apply, L4_23_apply, hS,
      Fin.sum_univ_four, Finset.sum_apply, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ite_smul, one_smul, zero_smul,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, one_ne_zero, zero_ne_one,
      and_self, and_true, true_and, and_false, false_and, ↓reduceIte, ite_self, mul_ite, mul_one,
      mul_zero, zero_mul, zero_add, add_zero]
  all_goals first
    | exact solve_eq h00_2 (by ring1)
    | exact solve_eq h00_3 (by ring1)
    | exact solve_eq h01_3 (by ring1)
    | exact solve_eq h02_3 (by ring1)
    | exact solve_eq h10_2 (by ring1)
    | exact solve_eq h10_3 (by ring1)
    | exact solve_eq h11_3 (by ring1)
    | exact solve_eq h20_3 (by ring1)

end Helpers

/-! ### 2. Table A Degenerations Rows 19–23 (`main.tex:1310-1338`) -/

section Degenerations

/-! #### Row 19 (`main.tex:1310-1312`): `L4_21(*) → L4_18`, Erratum & Repair -/

/-- Printed parametrized basis for Row 19 (`main.tex:1310-1312`), which yields constant
`(0, 2, 3)` structure constant `-3 ≠ -1 = L4_18 (0, 2, 3)` and `(0, 1, 3)` blowing up as
`-1 / t`. -/
noncomputable def row19_printed_basis (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![ ![-t * (2 + t) / (1 + t), -t * (2 + t) / (1 + t) ^ 2, 0, 0],
     ![0, t ^ 2 * (2 + t) ^ 2 / (1 + t) ^ 2, -t ^ 2 * (2 + t) ^ 2 / (1 + t) ^ 3,
       -t ^ 2 * (2 + t) ^ 2 / (1 + t) ^ 3],
     ![0, 0, -t ^ 3 * (2 + t) ^ 3 / (1 + t) ^ 3, -2 * t ^ 3 * (2 + t) ^ 3 / (1 + t) ^ 5],
     ![0, 0, 0, -t ^ 4 * (2 + t) ^ 4 / (1 + t) ^ 5] ]

theorem row19_printed_basis_def (t : ℂ) :
    row19_printed_basis t =
      ![ ![-t * (2 + t) / (1 + t), -t * (2 + t) / (1 + t) ^ 2, 0, 0],
         ![0, t ^ 2 * (2 + t) ^ 2 / (1 + t) ^ 2, -t ^ 2 * (2 + t) ^ 2 / (1 + t) ^ 3,
           -t ^ 2 * (2 + t) ^ 2 / (1 + t) ^ 3],
         ![0, 0, -t ^ 3 * (2 + t) ^ 3 / (1 + t) ^ 3, -2 * t ^ 3 * (2 + t) ^ 3 / (1 + t) ^ 5],
         ![0, 0, 0, -t ^ 4 * (2 + t) ^ 4 / (1 + t) ^ 5] ] := by rfl

@[simp] theorem row19_printed_basis_apply (t : ℂ) (i j : Fin 4) :
    row19_printed_basis t i j =
      (![ ![-t * (2 + t) / (1 + t), -t * (2 + t) / (1 + t) ^ 2, 0, 0],
          ![0, t ^ 2 * (2 + t) ^ 2 / (1 + t) ^ 2, -t ^ 2 * (2 + t) ^ 2 / (1 + t) ^ 3,
            -t ^ 2 * (2 + t) ^ 2 / (1 + t) ^ 3],
          ![0, 0, -t ^ 3 * (2 + t) ^ 3 / (1 + t) ^ 3, -2 * t ^ 3 * (2 + t) ^ 3 / (1 + t) ^ 5],
          ![0, 0, 0, -t ^ 4 * (2 + t) ^ 4 / (1 + t) ^ 5] ] : Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

/-- Erratum counterexample for Row 19 (`main.tex:1310-1312`): the printed basis gives constant
`(0, 2, 3)` structure constant `-3` instead of `L4_18 (0, 2, 3) = -1`. -/
theorem not_eventuallyIsFamilyParametrizedBasis_row19_printed :
    ¬ EventuallyIsFamilyParametrizedBasis L4_21 Set.univ L4_18
      (fun t ↦ 2 / (1 + t)) row19_printed_basis := by
  intro h
  rcases eventuallyIsFamilyParametrizedBasis_iff.mp h with ⟨hvalid, htend⟩
  have h1t : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, 1 + t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  have h2t : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, 2 + t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  have h023 : Filter.Tendsto
      (fun t ↦ paramBasisStruct (L4_21 (2 / (1 + t))) row19_printed_basis t (0, 2, 3))
      (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
    simpa using htend 0 2 3
  have hconst :
      (fun t ↦ paramBasisStruct (L4_21 (2 / (1 + t))) row19_printed_basis t (0, 2, 3))
        =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (-3 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin, hvalid, h1t, h2t] with t (ht0 : t ≠ 0) ⟨_, hdet⟩ h1' h2'
    obtain ⟨c, hc, h0, h1, h2, h3⟩ :=
      exists_paramBasisStruct_mul_coords (c₁ := L4_21 (2 / (1 + t))) hdet 0 2
    simp only [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, L4_21_apply,
      row19_printed_basis_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    have hc0 : c (0, 2, 0) = 0 := by simpa [ht0, h1', h2'] using h0
    rw [hc0, zero_mul, zero_add] at h1
    have hc1 : c (0, 2, 1) = 0 := by
      apply mul_right_cancel₀
        (div_ne_zero (mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 h2')) (pow_ne_zero 2 h1'))
      linear_combination -h1
    rw [hc1, zero_mul, zero_add] at h2
    have hc2 : c (0, 2, 2) = 0 := by
      apply mul_right_cancel₀
        (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 ht0)) (pow_ne_zero 3 h2'))
          (pow_ne_zero 3 h1'))
      linear_combination -h2
    rw [hc1, hc2, zero_mul, zero_mul, zero_add, zero_add] at h3
    rw [← hc]
    apply mul_right_cancel₀
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 ht0)) (pow_ne_zero 4 h2'))
        (pow_ne_zero 5 h1'))
    field_simp [h1'] at h3 ⊢
    linear_combination -h3
  have hcontra := tendsto_nhds_unique (h023.congr' hconst) tendsto_const_nhds
  norm_num at hcontra

/-- Repaired upper-triangular basis for Row 19 (`L^4_{21}(2/(1+t)) → L^4_{18}`). -/
noncomputable def row19_repaired_basis (t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![ ![-2 * t, 2 * t, 0, 0],
     ![0, 4 * t ^ 2, -4 * t ^ 2, -4 * t ^ 2],
     ![0, 0, -8 * t ^ 3, -16 * t ^ 3 / (1 + t)],
     ![0, 0, 0, -16 * t ^ 4] ]

theorem row19_repaired_basis_def (t : ℂ) :
    row19_repaired_basis t =
      ![ ![-2 * t, 2 * t, 0, 0],
         ![0, 4 * t ^ 2, -4 * t ^ 2, -4 * t ^ 2],
         ![0, 0, -8 * t ^ 3, -16 * t ^ 3 / (1 + t)],
         ![0, 0, 0, -16 * t ^ 4] ] := by rfl

@[simp] theorem row19_repaired_basis_apply (t : ℂ) (i j : Fin 4) :
    row19_repaired_basis t i j =
      (![ ![-2 * t, 2 * t, 0, 0],
          ![0, 4 * t ^ 2, -4 * t ^ 2, -4 * t ^ 2],
          ![0, 0, -8 * t ^ 3, -16 * t ^ 3 / (1 + t)],
          ![0, 0, 0, -16 * t ^ 4] ] : Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

private noncomputable def row19Struct (t : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4
    [(0, 0, 1, 1), (0, 1, 3, 1 / (t + 1)), (0, 2, 3, (t - 1) / (t + 1)),
     (1, 0, 2, 1), (1, 1, 3, 1), (1, 2, 3, 2 * t), (2, 0, 3, 2 / (t + 1))]

private lemma row19Struct_apply (t : ℂ) (i j k : Fin 4) :
    row19Struct t (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1
      else if i = 0 ∧ j = 1 ∧ k = 3 then 1 / (t + 1)
      else if i = 0 ∧ j = 2 ∧ k = 3 then (t - 1) / (t + 1)
      else if i = 1 ∧ j = 0 ∧ k = 2 then 1
      else if i = 1 ∧ j = 1 ∧ k = 3 then 1
      else if i = 1 ∧ j = 2 ∧ k = 3 then 2 * t
      else if i = 2 ∧ j = 0 ∧ k = 3 then 2 / (t + 1)
      else 0 := by
  rw [row19Struct, mkAlgStruct_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- **Row 19** (`main.tex:1310-1312`, repaired): `L^4_{21}(*) → L^4_{18}`. -/
theorem familyDegeneratesTo_L4_21_L4_18 :
    FamilyDegeneratesTo L4_21 Set.univ L4_18 := by
  have h1t : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, 1 + t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  refine familyDegeneratesTo_of_basisMul_tendsto (f := fun t ↦ 2 / (1 + t))
    (a := row19_repaired_basis) ?_ row19Struct ?_ (fun i j k ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
    refine ⟨Set.mem_univ _, ?_⟩
    have hup : (row19_repaired_basis t).IsUpperTriangular := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
    rw [Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_four]
    simp [ht0]
  · filter_upwards [self_mem_nhdsWithin, h1t] with t _ h1' i j
    have h1t' : t + 1 ≠ 0 := fun h ↦ h1' (by linear_combination h)
    ext m
    fin_cases i <;> fin_cases j <;> fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
        AlgStruct.toBilinMap_apply, row19_repaired_basis_apply, L4_21_apply, row19Struct_apply,
        Fin.sum_univ_four, Finset.sum_apply, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ite_smul, one_smul, zero_smul,
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, one_ne_zero, zero_ne_one,
        and_self, and_true, true_and, and_false, false_and, ↓reduceIte, ite_self, mul_ite, mul_one,
        mul_zero, zero_mul, zero_add, add_zero] <;>
      field_simp [h1', h1t'] <;>
      ring
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
        one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte,
        row19Struct_apply, L4_18_apply]
    all_goals first
      | exact tendsto_const_nhds
      | exact tendsto_nhdsWithin_zero_of_eq (by fun_prop (disch := norm_num)) (by norm_num)

/-! #### Row 20 (`main.tex:1313-1314`): `L4_20 → L4_19` -/

/-- **Row 20** (`main.tex:1313-1314`): `L^4_{20} → L^4_{19}`. -/
theorem degeneratesTo_L4_20_L4_19 : DegeneratesTo L4_20 L4_19 :=
  degeneratesTo_of_zpow_diagonal ![-1, -2, -3, -5]
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)

/-! #### Row 21 (`main.tex:1315-1316`): `L4_21(*) → L4_20` -/

/-- **Row 21** (`main.tex:1315-1316`): `L^4_{21}(*) → L^4_{20}`. -/
theorem familyDegeneratesTo_L4_21_L4_20 :
    FamilyDegeneratesTo L4_21 Set.univ L4_20 := by
  refine familyDegeneratesTo_of_diagonal (f := fun t ↦ t⁻¹)
    (d := fun t ↦ ![t⁻¹, (t ^ 2)⁻¹, (t ^ 3)⁻¹, (t ^ 5)⁻¹]) ?_ (fun i j k ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
    refine ⟨Set.mem_univ _, fun i ↦ ?_⟩
    fin_cases i <;> simp [ht0]
  · have h1 : Filter.Tendsto (fun t : ℂ ↦ t⁻¹ * t⁻¹ * t ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦ t⁻¹ * t⁻¹ * t ^ 2)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact tendsto_const_nhds.congr' hcon.symm
    have h2 : Filter.Tendsto (fun t : ℂ ↦ t⁻¹ * (t ^ 2)⁻¹ * t ^ 5)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hcon : (fun t : ℂ ↦ t⁻¹ * (t ^ 2)⁻¹ * t ^ 5)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t : ℂ ↦ t ^ 2) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      refine Filter.Tendsto.congr' hcon.symm ?_
      have hc : ContinuousAt (fun t : ℂ ↦ t ^ 2) 0 := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    have h3 : Filter.Tendsto (fun t : ℂ ↦ t⁻¹ * (t ^ 3)⁻¹ * t ^ 5 * t⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦ t⁻¹ * (t ^ 3)⁻¹ * t ^ 5 * t⁻¹)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact tendsto_const_nhds.congr' hcon.symm
    have h4 : Filter.Tendsto (fun t : ℂ ↦ (t ^ 2)⁻¹ * t⁻¹ * t ^ 3)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦ (t ^ 2)⁻¹ * t⁻¹ * t ^ 3)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact tendsto_const_nhds.congr' hcon.symm
    have h5 : Filter.Tendsto (fun t : ℂ ↦ (t ^ 2)⁻¹ * (t ^ 3)⁻¹ * t ^ 5)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦ (t ^ 2)⁻¹ * (t ^ 3)⁻¹ * t ^ 5)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact tendsto_const_nhds.congr' hcon.symm
    have h6 : Filter.Tendsto (fun t : ℂ ↦ (t ^ 3)⁻¹ * t⁻¹ * t ^ 5 * t⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦ (t ^ 3)⁻¹ * t⁻¹ * t ^ 5 * t⁻¹)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact tendsto_const_nhds.congr' hcon.symm
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [L4_21_apply, L4_20_apply, h1, h2, h3, h4, h5, h6]

/-! #### Row 22 (`main.tex:1318-1320`): `L4_23(*, *) → L4_22(α)`, Erratum & Repair -/

/-- Printed parametrized basis for Row 22 (`main.tex:1318-1320`), whose `-` sign on the `e₄`
component of `E₂^t` makes the `(0, 0, 3)` structure constant diverge as `t⁻²`. -/
noncomputable def row22_printed_basis (alpha t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let den := t * (6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha))
  ![ ![1, -(2 - t) / den, 0, 0],
     ![0, 1, -(2 - t) * (1 + t) / den, -(2 - t) * (2 + t * (2 * alpha - 1)) / den ^ 2],
     ![0, 0, 1, -(4 * t * alpha + 4 * (1 + alpha) - t ^ 2 * (1 + 2 * alpha)) / den],
     ![0, 0, 0, 1] ]

theorem row22_printed_basis_def (alpha t : ℂ) :
    row22_printed_basis alpha t =
      let den := t * (6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha))
      ![ ![1, -(2 - t) / den, 0, 0],
         ![0, 1, -(2 - t) * (1 + t) / den, -(2 - t) * (2 + t * (2 * alpha - 1)) / den ^ 2],
         ![0, 0, 1, -(4 * t * alpha + 4 * (1 + alpha) - t ^ 2 * (1 + 2 * alpha)) / den],
         ![0, 0, 0, 1] ] := by rfl

@[simp] theorem row22_printed_basis_apply (alpha t : ℂ) (i j : Fin 4) :
    row22_printed_basis alpha t i j =
      (let den := t * (6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha))
       ![ ![1, -(2 - t) / den, 0, 0],
          ![0, 1, -(2 - t) * (1 + t) / den, -(2 - t) * (2 + t * (2 * alpha - 1)) / den ^ 2],
          ![0, 0, 1, -(4 * t * alpha + 4 * (1 + alpha) - t ^ 2 * (1 + 2 * alpha)) / den],
          ![0, 0, 0, 1] ] : Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

/-- Erratum counterexample for Row 22 (`main.tex:1318-1320`): for every `alpha : ℂ`, the
printed basis fails because its `(0, 0, 3)` structure constant blows up as `2 / (9 t²)`. -/
theorem not_eventuallyIsFamilyParametrizedBasis_row22_printed (alpha : ℂ) :
    ¬ EventuallyIsFamilyParametrizedBasis (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ
      (L4_22 alpha) (fun t ↦ (t, 2 * alpha / (2 - t))) (row22_printed_basis alpha) := by
  intro h
  rcases eventuallyIsFamilyParametrizedBasis_iff.mp h with ⟨hvalid, htend⟩
  have h2t : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, 2 - t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  have hq : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ,
      6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha) ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  have h003 : Filter.Tendsto
      (fun t ↦ paramBasisStruct (L4_23 t (2 * alpha / (2 - t)))
        (row22_printed_basis alpha) t (0, 0, 3))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using htend 0 0 3
  have hmul_eq :
      (fun t ↦ t ^ 2 * paramBasisStruct (L4_23 t (2 * alpha / (2 - t)))
        (row22_printed_basis alpha) t (0, 0, 3))
        =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun t ↦ 2 * (2 - t) * (2 + t * (2 * alpha - 1)) /
          (6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha)) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, hvalid, h2t, hq] with t (ht0 : t ≠ 0) ⟨_, hdet⟩ h2t' hq'
    obtain ⟨c, hc, h0, h1, h2, h3⟩ :=
      exists_paramBasisStruct_mul_coords (c₁ := L4_23 t (2 * alpha / (2 - t))) hdet 0 0
    simp only [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, L4_23_apply,
      row22_printed_basis_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    have hc0 : c (0, 0, 0) = 0 := by linear_combination -h0
    rw [hc0, zero_mul, zero_add] at h1
    have hc1 : c (0, 0, 1) = 1 := by
      have hmul1 : c (0, 0, 1) - 1 = 0 := by linear_combination -h1
      exact sub_eq_zero.mp hmul1
    rw [hc1, one_mul] at h2
    have hc2 : c (0, 0, 2) = 0 := by
      field_simp [ht0, hq'] at h2
      have hmul2 : t * c (0, 0, 2) = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp hmul2).resolve_left ht0
    simp only [hc1, hc2, one_mul, zero_mul, add_zero] at h3
    rw [← hc]
    have hq_norm : 6 - t + t * 2 * alpha - t ^ 2 * (1 + 2 * alpha) ≠ 0 :=
      fun h ↦ hq' (by linear_combination h)
    field_simp [ht0, h2t', hq', hq_norm] at h3 ⊢
    apply mul_left_cancel₀ h2t'
    linear_combination -h3
  have hlim0 : Filter.Tendsto
      (fun t : ℂ ↦ t ^ 2 * paramBasisStruct (L4_23 t (2 * alpha / (2 - t)))
        (row22_printed_basis alpha) t (0, 0, 3))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have ht2 : Filter.Tendsto (fun t : ℂ ↦ t ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℂ ↦ t ^ 2) 0 := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    simpa using ht2.mul h003
  have hlim29 : Filter.Tendsto
      (fun t : ℂ ↦ 2 * (2 - t) * (2 + t * (2 * alpha - 1)) /
        (6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha)) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (2 / 9)) := by
    have hc : ContinuousAt
        (fun t : ℂ ↦ 2 * (2 - t) * (2 + t * (2 * alpha - 1)) /
          (6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha)) ^ 2) 0 := by
      fun_prop (disch := norm_num)
    convert tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto using 2
    norm_num
  have hcontra := tendsto_nhds_unique (hlim0.congr' hmul_eq) hlim29
  norm_num at hcontra

/-- Repaired unit upper-triangular basis for Row 22 (sign flip `+` on the `e₄` component of
`E₂^t`). -/
noncomputable def row22_repaired_basis (alpha t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let den := t * (6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha))
  ![ ![1, -(2 - t) / den, 0, 0],
     ![0, 1, -(2 - t) * (1 + t) / den, (2 - t) * (2 + t * (2 * alpha - 1)) / den ^ 2],
     ![0, 0, 1, -(4 * t * alpha + 4 * (1 + alpha) - t ^ 2 * (1 + 2 * alpha)) / den],
     ![0, 0, 0, 1] ]

theorem row22_repaired_basis_def (alpha t : ℂ) :
    row22_repaired_basis alpha t =
      let den := t * (6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha))
      ![ ![1, -(2 - t) / den, 0, 0],
         ![0, 1, -(2 - t) * (1 + t) / den, (2 - t) * (2 + t * (2 * alpha - 1)) / den ^ 2],
         ![0, 0, 1, -(4 * t * alpha + 4 * (1 + alpha) - t ^ 2 * (1 + 2 * alpha)) / den],
         ![0, 0, 0, 1] ] := by rfl

@[simp] theorem row22_repaired_basis_apply (alpha t : ℂ) (i j : Fin 4) :
    row22_repaired_basis alpha t i j =
      (let den := t * (6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha))
       ![ ![1, -(2 - t) / den, 0, 0],
          ![0, 1, -(2 - t) * (1 + t) / den, (2 - t) * (2 + t * (2 * alpha - 1)) / den ^ 2],
          ![0, 0, 1, -(4 * t * alpha + 4 * (1 + alpha) - t ^ 2 * (1 + 2 * alpha)) / den],
          ![0, 0, 0, 1] ] : Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

private noncomputable def row22Struct (alpha t : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4
    [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 2 * alpha + 1), (1, 0, 2, t), (1, 0, 3, 1),
     (1, 1, 3, -(2 * alpha * t - t + 2) / (t - 2)),
     (2, 0, 3, -(2 * alpha * t + t - 2) / (t - 2))]

private lemma row22Struct_apply (alpha t : ℂ) (i j k : Fin 4) :
    row22Struct alpha t (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1
      else if i = 0 ∧ j = 1 ∧ k = 2 then 1
      else if i = 0 ∧ j = 2 ∧ k = 3 then 2 * alpha + 1
      else if i = 1 ∧ j = 0 ∧ k = 2 then t
      else if i = 1 ∧ j = 0 ∧ k = 3 then 1
      else if i = 1 ∧ j = 1 ∧ k = 3 then -(2 * alpha * t - t + 2) / (t - 2)
      else if i = 2 ∧ j = 0 ∧ k = 3 then -(2 * alpha * t + t - 2) / (t - 2)
      else 0 := by
  rw [row22Struct, mkAlgStruct_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- **Row 22** (`main.tex:1318-1320`, repaired): `L^4_{23}(*, *) → L^4_{22}(α)`. -/
theorem familyDegeneratesTo_L4_23_L4_22 (alpha : ℂ) :
    FamilyDegeneratesTo (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ (L4_22 alpha) := by
  have h2t : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, 2 - t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  have hq : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ,
      6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha) ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  refine familyDegeneratesTo_of_basisMul_tendsto (f := fun t ↦ (t, 2 * alpha / (2 - t)))
    (a := row22_repaired_basis alpha) ?_ (row22Struct alpha) ?_ (fun i j k ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t _
    refine ⟨Set.mem_univ _, ?_⟩
    have hup : (row22_repaired_basis alpha t).IsUpperTriangular := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
    rw [Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_four]
    simp
  · filter_upwards [self_mem_nhdsWithin, h2t, hq] with t (ht0 : t ≠ 0) h2t' hq' i j
    have ht2' : t - 2 ≠ 0 := fun h ↦ h2t' (by linear_combination -h)
    have hden' : t * (6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha)) ≠ 0 :=
      mul_ne_zero ht0 hq'
    refine L4_23_upperTri_mul (row22_repaired_basis_def alpha t) (row22Struct_apply alpha t)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j
    · ring
    · field_simp [h2t', hden']; ring
    · field_simp [h2t', hden']; ring
    · field_simp [h2t']
    · rfl
    · set Q := 6 - t + 2 * t * alpha - t ^ 2 * (1 + 2 * alpha)
      have hQ : Q ≠ 0 := hq'
      field_simp [ht0, h2t', hQ]
      dsimp [Q]
      ring
    · field_simp [h2t', ht2']; ring
    · field_simp [h2t', ht2']; ring
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
        one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte,
        row22Struct_apply, L4_22_apply]
    all_goals first
      | exact tendsto_const_nhds
      | exact tendsto_id_nhdsWithin_zero
      | exact tendsto_nhdsWithin_zero_of_eq (by fun_prop (disch := norm_num)) (by norm_num)

/-! #### Row 23 (`main.tex:1326-1337`): `L4_23(*, *) → L4_24(λ)`, Erratum & Repair -/

/-- Printed parametrized basis for Row 23 (`main.tex:1326-1337`), which fails even at `λ = 2`
where `(0, 0, 3)` converges to `-57 / 169 ≠ 0` (and also has a spurious `λ - 3` pole). -/
noncomputable def row23_printed_basis (lam t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let den0 := t ^ 2 * (3 + lam) - t * (3 - 9 * lam - 2 * lam ^ 2) -
    lam * (3 - 6 * lam - lam ^ 2)
  let den := 2 * t * (lam - 3) * den0
  let e12 := (2 * t ^ 3 * (lam ^ 2 - 9) + 2 * t ^ 2 * (9 - 21 * lam + 3 * lam ^ 2 + lam ^ 3) +
    t * (3 + 13 * lam - 16 * lam ^ 2 + 4 * lam ^ 3) + 2 * (lam - 3)) / den
  let e23 := (2 * t ^ 3 * (lam ^ 2 - 9) + t ^ 2 * (21 - 29 * lam - 10 * lam ^ 2 + 6 * lam ^ 3) -
    t * (3 - 18 * lam + 3 * lam ^ 2 + 12 * lam ^ 3 - 4 * lam ^ 4) -
    2 * (3 + 2 * lam - lam ^ 2)) / den
  let p7 := -2 * t ^ 7 * (3 + lam) ^ 3 * (21 - 13 * lam + 2 * lam ^ 2)
  let p6 := 2 * t ^ 6 * (3 + lam) ^ 2 * (153 - 387 * lam + 115 * lam ^ 2 + 23 * lam ^ 3 -
    8 * lam ^ 4)
  let p5 := -2 * t ^ 5 * (1134 - 4806 * lam + 3789 * lam ^ 2 + 2280 * lam ^ 3 - 894 * lam ^ 4 -
    284 * lam ^ 5 + 51 * lam ^ 6 + 10 * lam ^ 7)
  let p4 := 2 * t ^ 4 * (324 - 2700 * lam + 5085 * lam ^ 2 - 1647 * lam ^ 3 - 2218 * lam ^ 4 +
    802 * lam ^ 5 + 141 * lam ^ 6 - 39 * lam ^ 7 - 4 * lam ^ 8)
  let p3 := -t ^ 3 * (27 + 999 * lam - 3591 * lam ^ 2 + 2941 * lam ^ 3 + 368 * lam ^ 4 -
    1372 * lam ^ 5 + 432 * lam ^ 6 + 20 * lam ^ 7 - 16 * lam ^ 8)
  let p2 := 2 * t ^ 2 * (54 + 117 * lam - 201 * lam ^ 2 + 63 * lam ^ 3 + 231 * lam ^ 4 +
    28 * lam ^ 5 - 228 * lam ^ 6 + 112 * lam ^ 7 - 16 * lam ^ 8)
  let p1 := 4 * t * (27 - 27 * lam - 93 * lam ^ 2 + 51 * lam ^ 3 + 66 * lam ^ 4 - 48 * lam ^ 5 +
    8 * lam ^ 6)
  let p0 := 8 * (lam - 3) ^ 2 * lam * (1 + lam)
  let e24 := (p0 + p7 + p6 + p1 + p5 + p3 + p4 + p2) /
    (4 * t ^ 2 * lam * (lam - 1) * (lam - 3) ^ 2 * den0 ^ 2)
  let e34 := -(t ^ 3 * (3 + lam) ^ 2 * (4 * lam - 13) +
    t ^ 2 * (144 - 189 * lam - 94 * lam ^ 2 + 19 * lam ^ 3 + 8 * lam ^ 4) -
    2 * t * (9 - 69 * lam + 11 * lam ^ 2 + 37 * lam ^ 3 - 12 * lam ^ 4) -
    12 * (3 + 2 * lam - lam ^ 2)) /
    (2 * t * lam * (t + lam) * (3 - 4 * lam + lam ^ 2) * (3 - 6 * lam - lam ^ 2 - t * (3 + lam)))
  ![ ![1, e12, 0, 0],
     ![0, 1, e23, e24],
     ![0, 0, 1, e34],
     ![0, 0, 0, (2 * (lam - 3) + t * (3 + lam)) / (2 * lam * (3 - 4 * lam + lam ^ 2))] ]

theorem row23_printed_basis_def (lam t : ℂ) :
    row23_printed_basis lam t =
      let den0 := t ^ 2 * (3 + lam) - t * (3 - 9 * lam - 2 * lam ^ 2) -
        lam * (3 - 6 * lam - lam ^ 2)
      let den := 2 * t * (lam - 3) * den0
      let e12 := (2 * t ^ 3 * (lam ^ 2 - 9) +
        2 * t ^ 2 * (9 - 21 * lam + 3 * lam ^ 2 + lam ^ 3) +
        t * (3 + 13 * lam - 16 * lam ^ 2 + 4 * lam ^ 3) + 2 * (lam - 3)) / den
      let e23 := (2 * t ^ 3 * (lam ^ 2 - 9) +
        t ^ 2 * (21 - 29 * lam - 10 * lam ^ 2 + 6 * lam ^ 3) -
        t * (3 - 18 * lam + 3 * lam ^ 2 + 12 * lam ^ 3 - 4 * lam ^ 4) -
        2 * (3 + 2 * lam - lam ^ 2)) / den
      let p7 := -2 * t ^ 7 * (3 + lam) ^ 3 * (21 - 13 * lam + 2 * lam ^ 2)
      let p6 := 2 * t ^ 6 * (3 + lam) ^ 2 * (153 - 387 * lam + 115 * lam ^ 2 + 23 * lam ^ 3 -
        8 * lam ^ 4)
      let p5 := -2 * t ^ 5 * (1134 - 4806 * lam + 3789 * lam ^ 2 + 2280 * lam ^ 3 -
        894 * lam ^ 4 - 284 * lam ^ 5 + 51 * lam ^ 6 + 10 * lam ^ 7)
      let p4 := 2 * t ^ 4 * (324 - 2700 * lam + 5085 * lam ^ 2 - 1647 * lam ^ 3 -
        2218 * lam ^ 4 + 802 * lam ^ 5 + 141 * lam ^ 6 - 39 * lam ^ 7 - 4 * lam ^ 8)
      let p3 := -t ^ 3 * (27 + 999 * lam - 3591 * lam ^ 2 + 2941 * lam ^ 3 + 368 * lam ^ 4 -
        1372 * lam ^ 5 + 432 * lam ^ 6 + 20 * lam ^ 7 - 16 * lam ^ 8)
      let p2 := 2 * t ^ 2 * (54 + 117 * lam - 201 * lam ^ 2 + 63 * lam ^ 3 + 231 * lam ^ 4 +
        28 * lam ^ 5 - 228 * lam ^ 6 + 112 * lam ^ 7 - 16 * lam ^ 8)
      let p1 := 4 * t * (27 - 27 * lam - 93 * lam ^ 2 + 51 * lam ^ 3 + 66 * lam ^ 4 -
        48 * lam ^ 5 + 8 * lam ^ 6)
      let p0 := 8 * (lam - 3) ^ 2 * lam * (1 + lam)
      let e24 := (p0 + p7 + p6 + p1 + p5 + p3 + p4 + p2) /
        (4 * t ^ 2 * lam * (lam - 1) * (lam - 3) ^ 2 * den0 ^ 2)
      let e34 := -(t ^ 3 * (3 + lam) ^ 2 * (4 * lam - 13) +
        t ^ 2 * (144 - 189 * lam - 94 * lam ^ 2 + 19 * lam ^ 3 + 8 * lam ^ 4) -
        2 * t * (9 - 69 * lam + 11 * lam ^ 2 + 37 * lam ^ 3 - 12 * lam ^ 4) -
        12 * (3 + 2 * lam - lam ^ 2)) /
        (2 * t * lam * (t + lam) * (3 - 4 * lam + lam ^ 2) *
          (3 - 6 * lam - lam ^ 2 - t * (3 + lam)))
      ![ ![1, e12, 0, 0],
         ![0, 1, e23, e24],
         ![0, 0, 1, e34],
         ![0, 0, 0, (2 * (lam - 3) + t * (3 + lam)) / (2 * lam * (3 - 4 * lam + lam ^ 2))] ] := by
  rfl

@[simp] theorem row23_printed_basis_apply (lam t : ℂ) (i j : Fin 4) :
    row23_printed_basis lam t i j =
      (let den0 := t ^ 2 * (3 + lam) - t * (3 - 9 * lam - 2 * lam ^ 2) -
         lam * (3 - 6 * lam - lam ^ 2)
       let den := 2 * t * (lam - 3) * den0
       let e12 := (2 * t ^ 3 * (lam ^ 2 - 9) +
         2 * t ^ 2 * (9 - 21 * lam + 3 * lam ^ 2 + lam ^ 3) +
         t * (3 + 13 * lam - 16 * lam ^ 2 + 4 * lam ^ 3) + 2 * (lam - 3)) / den
       let e23 := (2 * t ^ 3 * (lam ^ 2 - 9) +
         t ^ 2 * (21 - 29 * lam - 10 * lam ^ 2 + 6 * lam ^ 3) -
         t * (3 - 18 * lam + 3 * lam ^ 2 + 12 * lam ^ 3 - 4 * lam ^ 4) -
         2 * (3 + 2 * lam - lam ^ 2)) / den
       let p7 := -2 * t ^ 7 * (3 + lam) ^ 3 * (21 - 13 * lam + 2 * lam ^ 2)
       let p6 := 2 * t ^ 6 * (3 + lam) ^ 2 * (153 - 387 * lam + 115 * lam ^ 2 + 23 * lam ^ 3 -
         8 * lam ^ 4)
       let p5 := -2 * t ^ 5 * (1134 - 4806 * lam + 3789 * lam ^ 2 + 2280 * lam ^ 3 -
         894 * lam ^ 4 - 284 * lam ^ 5 + 51 * lam ^ 6 + 10 * lam ^ 7)
       let p4 := 2 * t ^ 4 * (324 - 2700 * lam + 5085 * lam ^ 2 - 1647 * lam ^ 3 -
         2218 * lam ^ 4 + 802 * lam ^ 5 + 141 * lam ^ 6 - 39 * lam ^ 7 - 4 * lam ^ 8)
       let p3 := -t ^ 3 * (27 + 999 * lam - 3591 * lam ^ 2 + 2941 * lam ^ 3 + 368 * lam ^ 4 -
         1372 * lam ^ 5 + 432 * lam ^ 6 + 20 * lam ^ 7 - 16 * lam ^ 8)
       let p2 := 2 * t ^ 2 * (54 + 117 * lam - 201 * lam ^ 2 + 63 * lam ^ 3 + 231 * lam ^ 4 +
         28 * lam ^ 5 - 228 * lam ^ 6 + 112 * lam ^ 7 - 16 * lam ^ 8)
       let p1 := 4 * t * (27 - 27 * lam - 93 * lam ^ 2 + 51 * lam ^ 3 + 66 * lam ^ 4 -
         48 * lam ^ 5 + 8 * lam ^ 6)
       let p0 := 8 * (lam - 3) ^ 2 * lam * (1 + lam)
       let e24 := (p0 + p7 + p6 + p1 + p5 + p3 + p4 + p2) /
         (4 * t ^ 2 * lam * (lam - 1) * (lam - 3) ^ 2 * den0 ^ 2)
       let e34 := -(t ^ 3 * (3 + lam) ^ 2 * (4 * lam - 13) +
         t ^ 2 * (144 - 189 * lam - 94 * lam ^ 2 + 19 * lam ^ 3 + 8 * lam ^ 4) -
         2 * t * (9 - 69 * lam + 11 * lam ^ 2 + 37 * lam ^ 3 - 12 * lam ^ 4) -
         12 * (3 + 2 * lam - lam ^ 2)) /
         (2 * t * lam * (t + lam) * (3 - 4 * lam + lam ^ 2) *
           (3 - 6 * lam - lam ^ 2 - t * (3 + lam)))
       ![ ![1, e12, 0, 0],
          ![0, 1, e23, e24],
          ![0, 0, 1, e34],
          ![0, 0, 0, (2 * (lam - 3) + t * (3 + lam)) / (2 * lam * (3 - 4 * lam + lam ^ 2))] ] :
        Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

private lemma row23_printed_entry_01 (t : ℂ) :
    row23_printed_basis 2 t 0 1 =
      (10 * t ^ 3 + 26 * t ^ 2 + 3 * t + 2) / (2 * t * (t + 2) * (5 * t + 13)) := by
  rw [row23_printed_basis_apply]
  norm_num
  rw [show 2 * t * (t + 2) * (5 * t + 13) = 2 * t * (t ^ 2 * 5 + t * 23 + 26) by ring,
    div_neg, ← neg_div]
  congr 1; ring

private lemma row23_printed_entry_12 (t : ℂ) :
    row23_printed_basis 2 t 1 2 =
      (10 * t ^ 3 + 29 * t ^ 2 + 11 * t + 6) / (2 * t * (t + 2) * (5 * t + 13)) := by
  rw [row23_printed_basis_apply]
  norm_num
  rw [show 2 * t * (t + 2) * (5 * t + 13) = 2 * t * (t ^ 2 * 5 + t * 23 + 26) by ring,
    div_neg, ← neg_div]
  congr 1; ring

private lemma row23_printed_entry_13 (t : ℂ) :
    row23_printed_basis 2 t 1 3 =
      (-750 * t ^ 7 - 5250 * t ^ 6 - 12140 * t ^ 5 - 9456 * t ^ 4 + 715 * t ^ 3 + 456 * t ^ 2 +
        164 * t + 48) / (8 * t ^ 2 * (t + 2) ^ 2 * (5 * t + 13) ^ 2) := by
  rw [row23_printed_basis_apply]; norm_num; ring

private lemma row23_printed_entry_23 (t : ℂ) :
    row23_printed_basis 2 t 2 3 =
      (125 * t ^ 3 + 330 * t ^ 2 + 38 * t + 36) / (4 * t * (t + 2) * (5 * t + 13)) := by
  rw [row23_printed_basis_apply]; norm_num; ring

private lemma row23_printed_entry_33 (t : ℂ) :
    row23_printed_basis 2 t 3 3 = (2 - 5 * t) / 4 := by
  rw [row23_printed_basis_apply]; norm_num; ring

/-- Erratum counterexample for Row 23 (`main.tex:1326-1337`): at `λ = 2`, the printed basis
yields `(0, 0, 3)` structure constant `(715 t + 456) / ((t + 2)² (5 t - 2) (5 t + 13)²)` which
converges to `-57 / 169 ≠ 0 = L4_24 2 (0, 0, 3)`. -/
theorem not_eventuallyIsFamilyParametrizedBasis_row23_printed :
    ¬ EventuallyIsFamilyParametrizedBasis (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ
      (L4_24 2) (fun t ↦ (t + 2, (3 + (2 : ℂ)) / ((2 - 1) * 2)))
      (row23_printed_basis 2) := by
  intro h
  rcases eventuallyIsFamilyParametrizedBasis_iff.mp h with ⟨hvalid, htend⟩
  have ht2 : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, t + 2 ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  have h5t13 : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, 5 * t + 13 ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  have h25t : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, 2 - 5 * t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  have h003 : Filter.Tendsto
      (fun t ↦ paramBasisStruct (L4_23 (t + 2) ((3 + (2 : ℂ)) / ((2 - 1) * 2)))
        (row23_printed_basis 2) t (0, 0, 3))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using htend 0 0 3
  have hcoord :
      (fun t ↦ paramBasisStruct (L4_23 (t + 2) ((3 + (2 : ℂ)) / ((2 - 1) * 2)))
        (row23_printed_basis 2) t (0, 0, 3))
        =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun t ↦ (715 * t + 456) / ((t + 2) ^ 2 * (5 * t - 2) * (5 * t + 13) ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin, hvalid, ht2, h5t13, h25t] with
      t (ht0 : t ≠ 0) ⟨_, hdet⟩ ht2' h5t13' h25t'
    obtain ⟨c, hc, h0, h1, h2, h3⟩ := exists_paramBasisStruct_mul_coords
      (c₁ := L4_23 (t + 2) ((3 + (2 : ℂ)) / ((2 - 1) * 2))) hdet 0 0
    simp only [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, L4_23_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero,
      mul_one, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, zero_ne_one,
      one_ne_zero, add_zero, zero_add] at h0 h1 h2 h3
    have hz10 : row23_printed_basis 2 t 1 0 = 0 := by rw [row23_printed_basis_apply]; rfl
    have hz20 : row23_printed_basis 2 t 2 0 = 0 := by rw [row23_printed_basis_apply]; rfl
    have hz21 : row23_printed_basis 2 t 2 1 = 0 := by rw [row23_printed_basis_apply]; rfl
    have hz30 : row23_printed_basis 2 t 3 0 = 0 := by rw [row23_printed_basis_apply]; rfl
    have hz31 : row23_printed_basis 2 t 3 1 = 0 := by rw [row23_printed_basis_apply]; rfl
    have hz32 : row23_printed_basis 2 t 3 2 = 0 := by rw [row23_printed_basis_apply]; rfl
    have ho00 : row23_printed_basis 2 t 0 0 = 1 := by rw [row23_printed_basis_apply]; rfl
    have ho11 : row23_printed_basis 2 t 1 1 = 1 := by rw [row23_printed_basis_apply]; rfl
    have ho22 : row23_printed_basis 2 t 2 2 = 1 := by rw [row23_printed_basis_apply]; rfl
    have hz02 : row23_printed_basis 2 t 0 2 = 0 := by rw [row23_printed_basis_apply]; rfl
    have hz03 : row23_printed_basis 2 t 0 3 = 0 := by rw [row23_printed_basis_apply]; rfl
    simp only [ho00, ho11, ho22, hz02, hz03, hz10, hz20, hz21, hz30, hz31, hz32,
      row23_printed_entry_01, row23_printed_entry_12, row23_printed_entry_13,
      row23_printed_entry_23, row23_printed_entry_33] at h0 h1 h2 h3
    have hc0 : c (0, 0, 0) = 0 := by linear_combination -h0
    rw [hc0, zero_mul, zero_add] at h1
    have hc1 : c (0, 0, 1) = 1 := by linear_combination -h1
    rw [hc0, hc1, zero_mul, one_mul, zero_add] at h2
    have hc2 : c (0, 0, 2) = t := by
      set D := 2 * t * (t + 2) * (5 * t + 13)
      have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht0) ht2') h5t13'
      field_simp [hD] at h2
      apply mul_right_cancel₀ hD
      dsimp [D] at h2 ⊢
      linear_combination -h2
    simp only [hc0, hc1, hc2, zero_mul, mul_zero, one_mul, zero_add, add_zero] at h3
    rw [← hc]
    have hc3_step : c (0, 0, 3) * ((2 - 5 * t) / 4) =
        (10 * t ^ 3 + 26 * t ^ 2 + 3 * t + 2) / (2 * t * (t + 2) * (5 * t + 13)) *
          ((10 * t ^ 3 + 26 * t ^ 2 + 3 * t + 2) / (2 * t * (t + 2) * (5 * t + 13))) *
          ((t + 2) * ((3 + (2 : ℂ)) / ((2 - 1) * 2)) + 1) -
        (-750 * t ^ 7 - 5250 * t ^ 6 - 12140 * t ^ 5 - 9456 * t ^ 4 + 715 * t ^ 3 +
          456 * t ^ 2 + 164 * t + 48) / (8 * t ^ 2 * (t + 2) ^ 2 * (5 * t + 13) ^ 2) -
        t * ((125 * t ^ 3 + 330 * t ^ 2 + 38 * t + 36) /
          (4 * t * (t + 2) * (5 * t + 13))) := by
      linear_combination -h3
    have hdiv : c (0, 0, 3) * ((2 - 5 * t) / 4) =
        (715 * t + 456) / ((t + 2) ^ 2 * (5 * t - 2) * (5 * t + 13) ^ 2) *
          ((2 - 5 * t) / 4) := by
      rw [hc3_step]
      set P := 5 * t + 13
      set Q := 5 * t - 2
      have hP : P ≠ 0 := h5t13'
      have hQ : Q ≠ 0 := fun h ↦ h25t' (by linear_combination -h)
      field_simp [ht0, ht2', hP, hQ]
      dsimp [P, Q]
      ring
    exact mul_right_cancel₀ (div_ne_zero h25t' (by norm_num)) hdiv
  have hlim : Filter.Tendsto
      (fun t : ℂ ↦ (715 * t + 456) / ((t + 2) ^ 2 * (5 * t - 2) * (5 * t + 13) ^ 2))
      (nhdsWithin 0 {0}ᶜ) (nhds (-57 / 169)) := by
    have hc : ContinuousAt
        (fun t : ℂ ↦ (715 * t + 456) / ((t + 2) ^ 2 * (5 * t - 2) * (5 * t + 13) ^ 2)) 0 := by
      fun_prop (disch := norm_num)
    convert tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto using 2
    norm_num
  have hcontra := tendsto_nhds_unique (h003.congr' hcoord) hlim
  norm_num at hcontra

/-- Repaired pole-free upper-triangular basis for Row 23 (`L^4_{23}(λ+t, (3+λ)/(λ(λ-1))) →
L^4_{24}(λ)` for all `λ ∉ {0, 1}`). -/
noncomputable def row23_repaired_basis (lam t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a := (3 + lam) / (lam * (lam - 1))
  let mu := lam + t
  let y := -1 / (mu * (lam * (lam - 1) * (mu + 3) - (3 + lam) * mu * (mu - 1)))
  ![ ![1, y, 0, 0],
     ![0, 1, y * (1 + mu), y ^ 2 * (a * mu + 1)],
     ![0, 0, 1, y * (-a * mu ^ 2 + 2 * a * mu + 2 * a + mu + 2)],
     ![0, 0, 0, 1 / (lam * (lam - 1))] ]

theorem row23_repaired_basis_def (lam t : ℂ) :
    row23_repaired_basis lam t =
      let a := (3 + lam) / (lam * (lam - 1))
      let mu := lam + t
      let y := -1 / (mu * (lam * (lam - 1) * (mu + 3) - (3 + lam) * mu * (mu - 1)))
      ![ ![1, y, 0, 0],
         ![0, 1, y * (1 + mu), y ^ 2 * (a * mu + 1)],
         ![0, 0, 1, y * (-a * mu ^ 2 + 2 * a * mu + 2 * a + mu + 2)],
         ![0, 0, 0, 1 / (lam * (lam - 1))] ] := by rfl

@[simp] theorem row23_repaired_basis_apply (lam t : ℂ) (i j : Fin 4) :
    row23_repaired_basis lam t i j =
      (let a := (3 + lam) / (lam * (lam - 1))
       let mu := lam + t
       let y := -1 / (mu * (lam * (lam - 1) * (mu + 3) - (3 + lam) * mu * (mu - 1)))
       ![ ![1, y, 0, 0],
          ![0, 1, y * (1 + mu), y ^ 2 * (a * mu + 1)],
          ![0, 0, 1, y * (-a * mu ^ 2 + 2 * a * mu + 2 * a + mu + 2)],
          ![0, 0, 0, 1 / (lam * (lam - 1))] ] : Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

private noncomputable def row23Struct (lam t : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4
    [(0, 0, 1, 1), (0, 1, 2, 1), (0, 2, 3, 2 * (3 - lam) - (lam + 3) * t),
     (1, 0, 2, lam + t), (1, 0, 3, 1), (1, 1, 3, 2 * lam * (lam + 1) + (lam + 3) * t),
     (2, 0, 3, 4 * lam + (lam + 3) * t)]

private lemma row23Struct_apply (lam t : ℂ) (i j k : Fin 4) :
    row23Struct lam t (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 1 then 1
      else if i = 0 ∧ j = 1 ∧ k = 2 then 1
      else if i = 0 ∧ j = 2 ∧ k = 3 then 2 * (3 - lam) - (lam + 3) * t
      else if i = 1 ∧ j = 0 ∧ k = 2 then lam + t
      else if i = 1 ∧ j = 0 ∧ k = 3 then 1
      else if i = 1 ∧ j = 1 ∧ k = 3 then 2 * lam * (lam + 1) + (lam + 3) * t
      else if i = 2 ∧ j = 0 ∧ k = 3 then 4 * lam + (lam + 3) * t
      else 0 := by
  rw [row23Struct, mkAlgStruct_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

private lemma row23_repaired_basis_mul {lam t : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1)
    (hmu : lam + t ≠ 0) (hlin : lam ^ 2 + 6 * lam - 3 + (lam + 3) * t ≠ 0) (ht0 : t ≠ 0)
    (i j : Fin 4) :
    (L4_23 (lam + t) ((3 + lam) / (lam * (lam - 1)))).toBilinMap
        (row23_repaired_basis lam t i) (row23_repaired_basis lam t j) =
      ∑ k, row23Struct lam t (i, j, k) • row23_repaired_basis lam t k := by
  have h1' : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hden : lam * (lam - 1) * (lam + t + 3) - (3 + lam) * (lam + t) * (lam + t - 1) ≠ 0 := by
    have hfac : lam * (lam - 1) * (lam + t + 3) - (3 + lam) * (lam + t) * (lam + t - 1) =
        -t * (lam ^ 2 + 6 * lam - 3 + (lam + 3) * t) := by ring
    rw [hfac]
    exact mul_ne_zero (neg_ne_zero.mpr ht0) hlin
  refine L4_23_upperTri_mul (row23_repaired_basis_def lam t) (row23Struct_apply lam t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j
  · ring
  · ring
  · ring
  · field_simp [h0, h1']; ring
  · rfl
  · set Q := lam * (lam - 1) * (lam + t + 3) - (3 + lam) * (lam + t) * (lam + t - 1)
    have hQ : Q ≠ 0 := hden
    field_simp [h0, h1', hmu, hQ]
    dsimp [Q]
    ring
  · field_simp [h0, h1']; ring
  · field_simp [h0, h1']; ring

/-- **Row 23** (`main.tex:1326-1337`, repaired): for `lam ≠ 0` and `lam ≠ 1`,
`L^4_{23}(*, *) → L^4_{24}(λ)`. -/
theorem familyDegeneratesTo_L4_23_L4_24 {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    FamilyDegeneratesTo (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ (L4_24 lam) := by
  have h1' : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hmu : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, lam + t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by simpa using h0))
  have hlin : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ,
      lam ^ 2 + 6 * lam - 3 + (lam + 3) * t ≠ 0 := by
    by_cases hq : lam ^ 2 + 6 * lam - 3 = 0
    · filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
      have hl3 : lam + 3 ≠ 0 := fun h ↦ by
        have hlam3 : lam = -3 := by linear_combination h
        rw [hlam3] at hq
        norm_num at hq
      rw [hq, zero_add]
      exact mul_ne_zero hl3 ht0
    · exact eventually_nhdsWithin_of_eventually_nhds
        (ContinuousAt.eventually_ne (by fun_prop) (by simpa using hq))
  refine familyDegeneratesTo_of_basisMul_tendsto
    (f := fun t ↦ (lam + t, (3 + lam) / (lam * (lam - 1))))
    (a := row23_repaired_basis lam) ?_ (row23Struct lam) ?_ (fun i j k ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with t _
    refine ⟨Set.mem_univ _, ?_⟩
    have hup : (row23_repaired_basis lam t).IsUpperTriangular := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp
    rw [Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_four]
    simp [h0, h1']
  · filter_upwards [self_mem_nhdsWithin, hmu, hlin] with t (ht0 : t ≠ 0) hmu' hlin' i j
    exact row23_repaired_basis_mul h0 h1 hmu' hlin' ht0 i j
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
        one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte,
        row23Struct_apply, L4_24_apply]
    all_goals first
      | exact tendsto_const_nhds
      | exact tendsto_nhdsWithin_zero_of_eq (by fun_prop) (by ring)

end Degenerations

/-! ### 3. Orbit-Closure Exhaustion for All 4D Models
(`Cl(L^4_{12}) ∪ Cl(L^4_{21}) ∪ Cl(L^4_{23})`) -/

section ClosureExhaustion

private lemma mem_zariskiClosure_orbitUnion_trans {α : Type*} {μ : α → AlgStruct ℂ 4} {I : Set α}
    {c₁ c₂ : AlgStruct ℂ 4} (h₁ : c₁ ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion μ I))
    (hdeg : DegeneratesTo c₁ c₂) :
    c₂ ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion μ I) :=
  familyDegeneratesTo_def.mp ((familyDegeneratesTo_def.mpr h₁).trans_degeneratesTo hdeg)

/-- `L^4_{01}` lies in `Cl(L^4_{21})`. -/
theorem L4_01_mem_zariskiClosure_orbitUnion_L4_21 :
    L4_01 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) :=
  familyDegeneratesTo_def.mp familyDegeneratesTo_L4_21_L4_01

/-- `L^4_{02}` lies in `Cl(L^4_{21})`. -/
theorem L4_02_mem_zariskiClosure_orbitUnion_L4_21 :
    L4_02 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) :=
  mem_zariskiClosure_orbitUnion_trans L4_01_mem_zariskiClosure_orbitUnion_L4_21
    degeneratesTo_L4_01_L4_02

/-- `L^4_{03}` lies in `Cl(L^4_{21})`. -/
theorem L4_03_mem_zariskiClosure_orbitUnion_L4_21 :
    L4_03 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) :=
  mem_zariskiClosure_orbitUnion_trans L4_01_mem_zariskiClosure_orbitUnion_L4_21
    degeneratesTo_L4_01_L4_03

/-- `L^4_{04}` lies in `Cl(L^4_{21})`. -/
theorem L4_04_mem_zariskiClosure_orbitUnion_L4_21 :
    L4_04 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) :=
  mem_zariskiClosure_orbitUnion_trans L4_01_mem_zariskiClosure_orbitUnion_L4_21
    degeneratesTo_L4_01_L4_04

/-- `L^4_{06}` lies in `Cl(L^4_{12})`. -/
theorem L4_06_mem_zariskiClosure_orbitUnion_L4_12 :
    L4_06 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  familyDegeneratesTo_def.mp (familyDegeneratesTo_L4_12_L4_06.mono (Set.subset_univ _))

/-- `L^4_{05}` lies in `Cl(L^4_{12})`. -/
theorem L4_05_mem_zariskiClosure_orbitUnion_L4_12 :
    L4_05 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  mem_zariskiClosure_orbitUnion_trans L4_06_mem_zariskiClosure_orbitUnion_L4_12
    degeneratesTo_L4_06_L4_05

/-- `L^4_{07}` lies in `Cl(L^4_{12})`. -/
theorem L4_07_mem_zariskiClosure_orbitUnion_L4_12 :
    L4_07 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  mem_zariskiClosure_orbitUnion_trans L4_08_mem_zariskiClosure_orbitUnion_L4_12
    degeneratesTo_L4_08_L4_07

/-- `L^4_{10}` lies in `Cl(L^4_{23})`. -/
theorem L4_10_mem_zariskiClosure_orbitUnion_L4_23 :
    L4_10 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) :=
  familyDegeneratesTo_def.mp familyDegeneratesTo_L4_23_L4_10

/-- `L^4_{09}` lies in `Cl(L^4_{23})`. -/
theorem L4_09_mem_zariskiClosure_orbitUnion_L4_23 :
    L4_09 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) :=
  mem_zariskiClosure_orbitUnion_trans L4_10_mem_zariskiClosure_orbitUnion_L4_23
    degeneratesTo_L4_10_L4_09

/-- `L^4_{12}(λ)` lies in `Cl(L^4_{12})` for every `lam : ℂ`. -/
theorem L4_12_mem_zariskiClosure_orbitUnion_L4_12 (lam : ℂ) :
    L4_12 lam ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  familyDegeneratesTo_def.mp (FamilyDegeneratesTo.self_of_mem (Set.mem_univ lam))

/-- `L^4_{11}(λ)` lies in `Cl(L^4_{12})` for every `lam : ℂ`. -/
theorem L4_11_mem_zariskiClosure_orbitUnion_L4_12 (lam : ℂ) :
    L4_11 lam ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  mem_zariskiClosure_orbitUnion_trans (L4_12_mem_zariskiClosure_orbitUnion_L4_12 lam)
    (degeneratesTo_L4_12_L4_11 lam)

/-- `L^4_{14}(λ)` lies in `Cl(L^4_{12})` for every `lam ≠ 0`. -/
theorem L4_14_mem_zariskiClosure_orbitUnion_L4_12 {lam : ℂ} (hlam : lam ≠ 0) :
    L4_14 lam ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  familyDegeneratesTo_def.mp ((familyDegeneratesTo_L4_12_L4_14 hlam).mono (Set.subset_univ _))

/-- `L^4_{13}(λ)` lies in `Cl(L^4_{12})` for every `lam ≠ 0`. -/
theorem L4_13_mem_zariskiClosure_orbitUnion_L4_12 {lam : ℂ} (hlam : lam ≠ 0) :
    L4_13 lam ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  mem_zariskiClosure_orbitUnion_trans (L4_14_mem_zariskiClosure_orbitUnion_L4_12 hlam)
    (degeneratesTo_L4_14_L4_13 lam)

/-- `L^4_{16}(λ)` lies in `Cl(L^4_{12})` for every `lam ≠ 0`. -/
theorem L4_16_mem_zariskiClosure_orbitUnion_L4_12 {lam : ℂ} (hlam : lam ≠ 0) :
    L4_16 lam ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  familyDegeneratesTo_def.mp ((familyDegeneratesTo_L4_12_L4_16 hlam).mono (Set.subset_univ _))

/-- `L^4_{15}(λ)` lies in `Cl(L^4_{12})` for every `lam ≠ 0`. -/
theorem L4_15_mem_zariskiClosure_orbitUnion_L4_12 {lam : ℂ} (hlam : lam ≠ 0) :
    L4_15 lam ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  mem_zariskiClosure_orbitUnion_trans (L4_16_mem_zariskiClosure_orbitUnion_L4_12 hlam)
    (degeneratesTo_L4_16_L4_15 lam)

/-- `L^4_{17}(α)` lies in `Cl(L^4_{23})` for every `alpha : ℂ`. -/
theorem L4_17_mem_zariskiClosure_orbitUnion_L4_23 (alpha : ℂ) :
    L4_17 alpha ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) :=
  familyDegeneratesTo_def.mp (familyDegeneratesTo_L4_23_L4_17 alpha)

/-- `L^4_{18}` lies in `Cl(L^4_{21})`. -/
theorem L4_18_mem_zariskiClosure_orbitUnion_L4_21 :
    L4_18 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) :=
  familyDegeneratesTo_def.mp familyDegeneratesTo_L4_21_L4_18

/-- `L^4_{20}` lies in `Cl(L^4_{21})`. -/
theorem L4_20_mem_zariskiClosure_orbitUnion_L4_21 :
    L4_20 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) :=
  familyDegeneratesTo_def.mp familyDegeneratesTo_L4_21_L4_20

/-- `L^4_{19}` lies in `Cl(L^4_{21})`. -/
theorem L4_19_mem_zariskiClosure_orbitUnion_L4_21 :
    L4_19 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) :=
  mem_zariskiClosure_orbitUnion_trans L4_20_mem_zariskiClosure_orbitUnion_L4_21
    degeneratesTo_L4_20_L4_19

/-- `L^4_{21}(α)` lies in `Cl(L^4_{21})` for every `alpha : ℂ`. -/
theorem L4_21_mem_zariskiClosure_orbitUnion_L4_21 (alpha : ℂ) :
    L4_21 alpha ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) :=
  familyDegeneratesTo_def.mp (FamilyDegeneratesTo.self_of_mem (Set.mem_univ alpha))

/-- `L^4_{22}(α)` lies in `Cl(L^4_{23})` for every `alpha : ℂ`. -/
theorem L4_22_mem_zariskiClosure_orbitUnion_L4_23 (alpha : ℂ) :
    L4_22 alpha ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) :=
  familyDegeneratesTo_def.mp (familyDegeneratesTo_L4_23_L4_22 alpha)

/-- `L^4_{23}(λ, α)` lies in `Cl(L^4_{23})` for all `lam alpha : ℂ`. -/
theorem L4_23_mem_zariskiClosure_orbitUnion_L4_23 (lam alpha : ℂ) :
    L4_23 lam alpha ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) :=
  familyDegeneratesTo_def.mp (FamilyDegeneratesTo.self_of_mem (Set.mem_univ (lam, alpha)))

/-- `L^4_{24}(λ)` lies in `Cl(L^4_{23})` for all `lam ≠ 0, lam ≠ 1`. -/
theorem L4_24_mem_zariskiClosure_orbitUnion_L4_23 {lam : ℂ} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    L4_24 lam ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) :=
  familyDegeneratesTo_def.mp (familyDegeneratesTo_L4_23_L4_24 h0 h1)

/-- `N^4_{22}(λ)` lies in `Cl(L^4_{23})` for every `lam : ℂ`. -/
theorem N4_22_mem_zariskiClosure_orbitUnion_L4_23 (lam : ℂ) :
    N4_22 lam ∈
      MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) :=
  familyDegeneratesTo_def.mp (familyDegeneratesTo_L4_23_N4_22 lam)

/-- The Novikov orbit closure `Cl(N^4_{20})` is contained in `Cl(L^4_{12})`. -/
theorem zariskiClosure_orbitUnion_N4_20_subset_L4_12 :
    MvPolynomial.zariskiClosure ℂ (orbitUnion N4_20 Set.univ) ⊆
      MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) := by
  refine ((MvPolynomial.zariskiClosure ℂ).isClosed_closure _).closure_le_iff.mpr fun d hd ↦ ?_
  rcases mem_orbitUnion_iff.mp hd with ⟨alpha, _, g, rfl⟩
  exact conjAction_mem_zariskiClosure_orbitUnion g
    (N4_20_mem_zariskiClosure_orbitUnion_L4_12 alpha)

/-- The Novikov orbit closure `Cl(N^4_{22})` is contained in `Cl(L^4_{23})`. -/
theorem zariskiClosure_orbitUnion_N4_22_subset_L4_23 :
    MvPolynomial.zariskiClosure ℂ (orbitUnion N4_22 Set.univ) ⊆
      MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) := by
  refine ((MvPolynomial.zariskiClosure ℂ).isClosed_closure _).closure_le_iff.mpr fun d hd ↦ ?_
  rcases mem_orbitUnion_iff.mp hd with ⟨lam, _, g, rfl⟩
  exact conjAction_mem_zariskiClosure_orbitUnion g (N4_22_mem_zariskiClosure_orbitUnion_L4_23 lam)

/-- Invariance of the union `Cl(L^4_{12}) ∪ Cl(L^4_{21}) ∪ Cl(L^4_{23})` under isomorphism. -/
theorem mem_threeComponentClosure_of_isomorphic {c d : AlgStruct ℂ 4} (hiso : Isomorphic c d)
    (hd : d ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) ∪
      MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) ∪
      MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ)) :
    c ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) ∪
      MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) ∪
      MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) := by
  rcases hd with (hd12 | hd21) | hd23
  · exact Or.inl (Or.inl (familyDegeneratesTo_def.mp
      ((FamilyDegeneratesTo.congr_right hiso).mpr (familyDegeneratesTo_def.mpr hd12))))
  · exact Or.inl (Or.inr (familyDegeneratesTo_def.mp
      ((FamilyDegeneratesTo.congr_right hiso).mpr (familyDegeneratesTo_def.mpr hd21))))
  · exact Or.inr (familyDegeneratesTo_def.mp
      ((FamilyDegeneratesTo.congr_right hiso).mpr (familyDegeneratesTo_def.mpr hd23)))

/-- **Exhaustion Lemma**: every algebra isomorphic to any of the 24 non-Novikov 4D nilpotent
LSA models `L^4_{01}`–`L^4_{24}` (`λ ≠ 0` on `L^4_{11}`–`L^4_{16}`, `λ ∉ {0, 1}` on `L^4_{24}`)
or to the Novikov models `N^4_{20}(α)` or `N^4_{22}(λ)` belongs to
`Cl(L^4_{12}) ∪ Cl(L^4_{21}) ∪ Cl(L^4_{23})`. -/
theorem nonNovikovModels_subset_closure {c : AlgStruct ℂ 4}
    (hc : Isomorphic c L4_01 ∨ Isomorphic c L4_02 ∨ Isomorphic c L4_03 ∨
      Isomorphic c L4_04 ∨ Isomorphic c L4_05 ∨ Isomorphic c L4_06 ∨
      Isomorphic c L4_07 ∨ Isomorphic c L4_08 ∨ Isomorphic c L4_09 ∨
      Isomorphic c L4_10 ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Isomorphic c (L4_11 lam)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Isomorphic c (L4_12 lam)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Isomorphic c (L4_13 lam)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Isomorphic c (L4_14 lam)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Isomorphic c (L4_15 lam)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ Isomorphic c (L4_16 lam)) ∨
      (∃ alpha : ℂ, Isomorphic c (L4_17 alpha)) ∨
      Isomorphic c L4_18 ∨ Isomorphic c L4_19 ∨ Isomorphic c L4_20 ∨
      (∃ alpha : ℂ, Isomorphic c (L4_21 alpha)) ∨
      (∃ alpha : ℂ, Isomorphic c (L4_22 alpha)) ∨
      (∃ lam alpha : ℂ, Isomorphic c (L4_23 lam alpha)) ∨
      (∃ lam : ℂ, lam ≠ 0 ∧ lam ≠ 1 ∧ Isomorphic c (L4_24 lam)) ∨
      (∃ alpha : ℂ, Isomorphic c (N4_20 alpha)) ∨
      (∃ lam : ℂ, Isomorphic c (N4_22 lam))) :
    c ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) ∪
      MvPolynomial.zariskiClosure ℂ (orbitUnion L4_21 Set.univ) ∪
      MvPolynomial.zariskiClosure ℂ (orbitUnion (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ) := by
  rcases hc with h | h | h | h | h | h | h | h | h | h |
      ⟨lam, _, h⟩ | ⟨lam, _, h⟩ | ⟨lam, hne, h⟩ | ⟨lam, hne, h⟩ | ⟨lam, hne, h⟩ |
      ⟨lam, hne, h⟩ | ⟨alpha, h⟩ | h | h | h | ⟨alpha, h⟩ | ⟨alpha, h⟩ |
      ⟨lam, alpha, h⟩ | ⟨lam, h0, h1, h⟩ | ⟨alpha, h⟩ | ⟨lam, h⟩
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inr L4_01_mem_zariskiClosure_orbitUnion_L4_21))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inr L4_02_mem_zariskiClosure_orbitUnion_L4_21))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inr L4_03_mem_zariskiClosure_orbitUnion_L4_21))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inr L4_04_mem_zariskiClosure_orbitUnion_L4_21))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inl L4_05_mem_zariskiClosure_orbitUnion_L4_12))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inl L4_06_mem_zariskiClosure_orbitUnion_L4_12))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inl L4_07_mem_zariskiClosure_orbitUnion_L4_12))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inl L4_08_mem_zariskiClosure_orbitUnion_L4_12))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inr L4_09_mem_zariskiClosure_orbitUnion_L4_23)
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inr L4_10_mem_zariskiClosure_orbitUnion_L4_23)
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inl (L4_11_mem_zariskiClosure_orbitUnion_L4_12 lam)))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inl (L4_12_mem_zariskiClosure_orbitUnion_L4_12 lam)))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inl (L4_13_mem_zariskiClosure_orbitUnion_L4_12 hne)))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inl (L4_14_mem_zariskiClosure_orbitUnion_L4_12 hne)))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inl (L4_15_mem_zariskiClosure_orbitUnion_L4_12 hne)))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inl (L4_16_mem_zariskiClosure_orbitUnion_L4_12 hne)))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inr (L4_17_mem_zariskiClosure_orbitUnion_L4_23 alpha))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inr L4_18_mem_zariskiClosure_orbitUnion_L4_21))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inr L4_19_mem_zariskiClosure_orbitUnion_L4_21))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inr L4_20_mem_zariskiClosure_orbitUnion_L4_21))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inr (L4_21_mem_zariskiClosure_orbitUnion_L4_21 alpha)))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inr (L4_22_mem_zariskiClosure_orbitUnion_L4_23 alpha))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inr (L4_23_mem_zariskiClosure_orbitUnion_L4_23 lam alpha))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inr (L4_24_mem_zariskiClosure_orbitUnion_L4_23 h0 h1))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inl (Or.inl (N4_20_mem_zariskiClosure_orbitUnion_L4_12 alpha)))
  · exact mem_threeComponentClosure_of_isomorphic h
      (Or.inr (N4_22_mem_zariskiClosure_orbitUnion_L4_23 lam))

end ClosureExhaustion

end

end Papers.arxiv_2106_00336

