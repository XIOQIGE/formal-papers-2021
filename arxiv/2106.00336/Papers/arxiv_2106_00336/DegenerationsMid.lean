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

public import Papers.arxiv_2106_00336.DegenerationsLow

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Table A Degenerations (Rows 13–18), Errata Repairs, and `L^4_{12}` Closure Equivalence

Formalization of the Zariski closure equivalence
`Cl(L^4_{12}(λ)_{λ ≠ 0}) = Cl(L^4_{12}(λ)_{λ ∈ ℂ})` and Table A degenerations Rows 13–18
from `arXiv:2106.00336`, including printed-formula errata counterexamples and verified repairs
for Rows 15 and 17 (with Row 17 deduced from Row 15 via
`L^4_{16,param}(λ, g) = L^4_{14,param}(λ, -g)`
and chained with Row 10 to place `L^4_{08}` in `Cl(L^4_{12})`).

Results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2106_00336

open AlgebraVariety
open scoped Matrix

public section

/-! ### 1. Shared Degeneration Helpers & Zariski Closure Equivalence for `L^4_{12}` -/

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

private lemma familyDegeneratesTo_trans {α β : Type*}
    {μ₁ : α → AlgStruct ℂ 4} {I₁ : Set α}
    {μ₂ : β → AlgStruct ℂ 4} {I₂ : Set β} {c : AlgStruct ℂ 4}
    (h₁₂ : ∀ b ∈ I₂, FamilyDegeneratesTo μ₁ I₁ (μ₂ b))
    (h₂c : FamilyDegeneratesTo μ₂ I₂ c) :
    FamilyDegeneratesTo μ₁ I₁ c := by
  rw [familyDegeneratesTo_def] at h₂c ⊢
  refine ((MvPolynomial.zariskiClosure ℂ).isClosed_closure _).closure_le_iff.mpr ?_ h₂c
  intro d hd
  rcases mem_orbitUnion_iff.mp hd with ⟨b, hb, g, rfl⟩
  exact conjAction_mem_zariskiClosure_orbitUnion g
    ((familyDegeneratesTo_def.mp (h₁₂ b hb)))

private lemma tendsto_zero_mul_div {g : ℂ → ℂ} (hg : ContinuousAt g 0) :
    Filter.Tendsto g (nhdsWithin 0 {0}ᶜ) (nhds (g 0)) :=
  tendsto_nhdsWithin_of_tendsto_nhds hg.tendsto

/-- Zariski closure equivalence for `L^4_{12}`: omitting `λ = 0` leaves the orbit-union closure
unchanged (`Cl(L^4_{12}(λ)_{λ ≠ 0}) = Cl(L^4_{12}(λ)_{λ ∈ ℂ})`). -/
theorem zariskiClosure_orbitUnion_L4_12_ne_zero :
    MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 {lam | lam ≠ 0}) =
      MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) := by
  have hS : orbitUnion (polyFamily L4_12_poly)
      {x : Unit → ℂ | MvPolynomial.aeval x (MvPolynomial.X () : MvPolynomial Unit ℂ) ≠ 0} =
      orbitUnion L4_12 {lam | lam ≠ 0} := by
    ext c
    simp only [mem_orbitUnion_iff, MvPolynomial.aeval_X, polyFamily_L4_12_poly]
    exact ⟨fun ⟨x, hx, hc⟩ ↦ ⟨x (), hx, hc⟩,
      fun ⟨lam, hlam, hc⟩ ↦ ⟨fun _ ↦ lam, hlam, hc⟩⟩
  have hU : orbitUnion (polyFamily L4_12_poly) Set.univ = orbitUnion L4_12 Set.univ := by
    ext c
    simp only [mem_orbitUnion_iff, Set.mem_univ, true_and, polyFamily_L4_12_poly]
    exact ⟨fun ⟨x, hc⟩ ↦ ⟨x (), hc⟩, fun ⟨lam, hc⟩ ↦ ⟨fun _ ↦ lam, hc⟩⟩
  rw [← hS, ← hU]
  exact zariskiClosure_orbitUnion_polyFamily_aeval_ne_zero L4_12_poly (MvPolynomial.X_ne_zero ())

end Helpers

/-! ### 2. Table A Degenerations Rows 13–18 (`main.tex:1270-1309`) -/

section Degenerations

/-! #### Row 13 (`main.tex:1270-1271`): `L4_12(λ) → L4_11(λ)` -/

/-- **Row 13** (`main.tex:1270-1271`): `L^4_{12}(λ) → L^4_{11}(λ)` for every `lam : ℂ`. -/
theorem degeneratesTo_L4_12_L4_11 (lam : ℂ) : DegeneratesTo (L4_12 lam) (L4_11 lam) :=
  degeneratesTo_of_zpow_diagonal ![-1, -1, -2, -3]
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)

/-! #### Row 14 (`main.tex:1272-1273`): `L4_14(λ) → L4_13(λ)` -/

/-- **Row 14 (parametric form)**: `L^4_{14,param}(λ, g) → L^4_{13,param}(λ, g)` for all
`lam g : ℂ`. -/
theorem degeneratesTo_L4_14_param_L4_13_param (lam g : ℂ) :
    DegeneratesTo (L4_14_param lam g) (L4_13_param lam g) :=
  degeneratesTo_of_zpow_diagonal ![-1, -1, -2, -3]
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)

/-- **Row 14** (`main.tex:1272-1273`): `L^4_{14}(λ) → L^4_{13}(λ)` for every `lam : ℂ`. -/
theorem degeneratesTo_L4_14_L4_13 (lam : ℂ) : DegeneratesTo (L4_14 lam) (L4_13 lam) := by
  rw [L4_14_def, L4_13_def]
  exact degeneratesTo_L4_14_param_L4_13_param lam _

/-! #### Row 15 (`main.tex:1275-1284`): `L4_12(*) → L4_14(λ)`, Erratum & Repair -/

/-- Printed parametrized basis for Row 15 (`main.tex:1278-1284`), which fails at `λ = -2, γ = 3`
(where `(0, 1, 2)` blows up as `1 / t`). -/
noncomputable def row15_printed_basis (lam gamma t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let den1 := 4 * lam ^ 3 * (t + lam) ^ 2 * (t * (1 + gamma) - (1 - gamma) * lam)
  let num1 := t ^ 2 * (t + lam) * (1 + gamma) ^ 4 +
    4 * lam ^ 2 * (1 + gamma) ^ 2 * (t * (1 - 3 * lam) - lam ^ 2) + 32 * t ^ 2 * lam ^ 3
  let den2 := 2 * lam ^ 3 * (1 - gamma) * (t + lam) ^ 2 *
    (t * (1 - gamma) - (1 + gamma) * lam)
  let num2 := t ^ 2 * (2 * t * (1 - gamma) ^ 4 -
    lam * (1 - 6 * gamma ^ 2 + 8 * gamma ^ 3 - 3 * gamma ^ 4 - 32 * lam ^ 2)) +
    (1 - gamma) ^ 2 * lam ^ 2 * (t * (5 + 2 * gamma + gamma ^ 2 - 12 * lam) - 4 * lam ^ 2)
  ![ ![-t * (1 + gamma) ^ 2 / (2 * lam ^ 2), t * (1 + gamma) / lam, t * num1 / den1, 0],
     ![-t * (1 - gamma) / lam ^ 2,
       2 * t * ((1 - gamma) * (lam ^ 2 - t) + t * lam * (3 - gamma)) / (lam ^ 3 * (1 - gamma)),
       t * num2 / den2, 0],
     ![0, 0, t ^ 3 * (1 + gamma) ^ 4 / (4 * lam ^ 5),
       -t ^ 3 * (1 + gamma) ^ 3 * (t * (t + lam) * (1 + gamma) ^ 2 +
         4 * lam ^ 2 * (1 - lam - t)) / (8 * lam ^ 6 * (t + lam) ^ 2)],
     ![0, 0, 0, t ^ 4 * (1 + gamma) ^ 5 / (8 * lam ^ 7)] ]

theorem row15_printed_basis_def (lam gamma t : ℂ) :
    row15_printed_basis lam gamma t =
      let den1 := 4 * lam ^ 3 * (t + lam) ^ 2 * (t * (1 + gamma) - (1 - gamma) * lam)
      let num1 := t ^ 2 * (t + lam) * (1 + gamma) ^ 4 +
        4 * lam ^ 2 * (1 + gamma) ^ 2 * (t * (1 - 3 * lam) - lam ^ 2) + 32 * t ^ 2 * lam ^ 3
      let den2 := 2 * lam ^ 3 * (1 - gamma) * (t + lam) ^ 2 *
        (t * (1 - gamma) - (1 + gamma) * lam)
      let num2 := t ^ 2 * (2 * t * (1 - gamma) ^ 4 -
        lam * (1 - 6 * gamma ^ 2 + 8 * gamma ^ 3 - 3 * gamma ^ 4 - 32 * lam ^ 2)) +
        (1 - gamma) ^ 2 * lam ^ 2 * (t * (5 + 2 * gamma + gamma ^ 2 - 12 * lam) - 4 * lam ^ 2)
      ![ ![-t * (1 + gamma) ^ 2 / (2 * lam ^ 2), t * (1 + gamma) / lam, t * num1 / den1, 0],
         ![-t * (1 - gamma) / lam ^ 2,
           2 * t * ((1 - gamma) * (lam ^ 2 - t) + t * lam * (3 - gamma)) /
             (lam ^ 3 * (1 - gamma)),
           t * num2 / den2, 0],
         ![0, 0, t ^ 3 * (1 + gamma) ^ 4 / (4 * lam ^ 5),
           -t ^ 3 * (1 + gamma) ^ 3 * (t * (t + lam) * (1 + gamma) ^ 2 +
             4 * lam ^ 2 * (1 - lam - t)) / (8 * lam ^ 6 * (t + lam) ^ 2)],
         ![0, 0, 0, t ^ 4 * (1 + gamma) ^ 5 / (8 * lam ^ 7)] ] := by rfl

@[simp] theorem row15_printed_basis_apply (lam gamma t : ℂ) (i j : Fin 4) :
    row15_printed_basis lam gamma t i j =
      (let den1 := 4 * lam ^ 3 * (t + lam) ^ 2 * (t * (1 + gamma) - (1 - gamma) * lam)
       let num1 := t ^ 2 * (t + lam) * (1 + gamma) ^ 4 +
         4 * lam ^ 2 * (1 + gamma) ^ 2 * (t * (1 - 3 * lam) - lam ^ 2) + 32 * t ^ 2 * lam ^ 3
       let den2 := 2 * lam ^ 3 * (1 - gamma) * (t + lam) ^ 2 *
         (t * (1 - gamma) - (1 + gamma) * lam)
       let num2 := t ^ 2 * (2 * t * (1 - gamma) ^ 4 -
         lam * (1 - 6 * gamma ^ 2 + 8 * gamma ^ 3 - 3 * gamma ^ 4 - 32 * lam ^ 2)) +
         (1 - gamma) ^ 2 * lam ^ 2 * (t * (5 + 2 * gamma + gamma ^ 2 - 12 * lam) - 4 * lam ^ 2)
       ![ ![-t * (1 + gamma) ^ 2 / (2 * lam ^ 2), t * (1 + gamma) / lam, t * num1 / den1, 0],
          ![-t * (1 - gamma) / lam ^ 2,
            2 * t * ((1 - gamma) * (lam ^ 2 - t) + t * lam * (3 - gamma)) /
              (lam ^ 3 * (1 - gamma)),
            t * num2 / den2, 0],
          ![0, 0, t ^ 3 * (1 + gamma) ^ 4 / (4 * lam ^ 5),
            -t ^ 3 * (1 + gamma) ^ 3 * (t * (t + lam) * (1 + gamma) ^ 2 +
              4 * lam ^ 2 * (1 - lam - t)) / (8 * lam ^ 6 * (t + lam) ^ 2)],
          ![0, 0, 0, t ^ 4 * (1 + gamma) ^ 5 / (8 * lam ^ 7)] ] :
        Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

private lemma row15_printed_entry_00 (t : ℂ) :
    row15_printed_basis (-2) 3 t 0 0 = -2 * t := by
  rw [row15_printed_basis_apply]; norm_num; ring

private lemma row15_printed_entry_01 (t : ℂ) :
    row15_printed_basis (-2) 3 t 0 1 = -2 * t := by
  rw [row15_printed_basis_apply]; norm_num; ring

private lemma row15_printed_entry_10 (t : ℂ) :
    row15_printed_basis (-2) 3 t 1 0 = t / 2 := by
  rw [row15_printed_basis_apply]; norm_num; ring

private lemma row15_printed_entry_11 (t : ℂ) :
    row15_printed_basis (-2) 3 t 1 1 = t * (t - 4) / 4 := by
  rw [row15_printed_basis_apply]; norm_num; ring

private lemma row15_printed_entry_22 (t : ℂ) :
    row15_printed_basis (-2) 3 t 2 2 = -2 * t ^ 3 := by
  rw [row15_printed_basis_apply]; norm_num; ring

private lemma row15_printed_entry_03 (t : ℂ) :
    row15_printed_basis (-2) 3 t 0 3 = 0 := by rw [row15_printed_basis_apply]; rfl
private lemma row15_printed_entry_13 (t : ℂ) :
    row15_printed_basis (-2) 3 t 1 3 = 0 := by rw [row15_printed_basis_apply]; rfl
private lemma row15_printed_entry_20 (t : ℂ) :
    row15_printed_basis (-2) 3 t 2 0 = 0 := by rw [row15_printed_basis_apply]; rfl
private lemma row15_printed_entry_21 (t : ℂ) :
    row15_printed_basis (-2) 3 t 2 1 = 0 := by rw [row15_printed_basis_apply]; rfl
private lemma row15_printed_entry_30 (t : ℂ) :
    row15_printed_basis (-2) 3 t 3 0 = 0 := by rw [row15_printed_basis_apply]; rfl
private lemma row15_printed_entry_31 (t : ℂ) :
    row15_printed_basis (-2) 3 t 3 1 = 0 := by rw [row15_printed_basis_apply]; rfl
private lemma row15_printed_entry_32 (t : ℂ) :
    row15_printed_basis (-2) 3 t 3 2 = 0 := by rw [row15_printed_basis_apply]; rfl

/-- Erratum counterexample for Row 15 (`main.tex:1275-1284`): at `λ = -2, γ = 3`, the printed
basis yields `(0, 1, 2)` structure constant `3 (t - 2) / (4 t)`, which diverges as `t → 0`
instead of converging to `L4_14 (-2) (0, 1, 2) = 0`. -/
theorem not_eventuallyIsFamilyParametrizedBasis_row15_printed :
    ¬ EventuallyIsFamilyParametrizedBasis L4_12 {lam | lam ≠ 0} (L4_14 (-2))
      (fun t ↦ t + (-2)) (row15_printed_basis (-2) 3) := by
  intro h
  rcases eventuallyIsFamilyParametrizedBasis_iff.mp h with ⟨hvalid, htend⟩
  have ht6 : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, t - 6 ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_id.sub continuous_const).continuousAt.eventually_ne (by norm_num))
  have h012 : Filter.Tendsto
      (fun t ↦ paramBasisStruct (L4_12 (t + (-2))) (row15_printed_basis (-2) 3) t (0, 1, 2))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using htend 0 1 2
  have hmul_eq :
      (fun t ↦ 4 * t * paramBasisStruct (L4_12 (t + (-2)))
        (row15_printed_basis (-2) 3) t (0, 1, 2))
        =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t ↦ 3 * (t - 2)) := by
    filter_upwards [self_mem_nhdsWithin, hvalid, ht6] with t (ht0 : t ≠ 0) ⟨_, hdet⟩ ht6'
    obtain ⟨c, hc⟩ : ∃ c,
        c = paramBasisStruct (L4_12 (t + (-2))) (row15_printed_basis (-2) 3) t := ⟨_, rfl⟩
    have hmul := toBilinMap_paramBasis (c₁ := L4_12 (t + (-2))) hdet 0 1
    rw [← hc] at hmul
    have h0 := congrFun hmul 0
    have h1 := congrFun hmul 1
    have h2 := congrFun hmul 2
    simp only [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, L4_12_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero,
      mul_one, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, zero_ne_one,
      one_ne_zero, add_zero] at h0 h1 h2
    simp only [row15_printed_entry_00, row15_printed_entry_01, row15_printed_entry_10,
      row15_printed_entry_11, row15_printed_entry_20, row15_printed_entry_21,
      row15_printed_entry_22, row15_printed_entry_30, row15_printed_entry_31,
      row15_printed_entry_32] at h0 h1 h2
    have hc1 : c (0, 1, 1) = 0 := by
      have hsub : c (0, 1, 1) * (t * (t - 6) / 4) = 0 := by linear_combination h0 - h1
      exact (mul_eq_zero.mp hsub).resolve_right
        (div_ne_zero (mul_ne_zero ht0 ht6') (by norm_num))
    have hc0 : c (0, 1, 0) = 0 := by
      rw [hc1, mul_zero, add_zero] at h0
      have hneg : c (0, 1, 0) * (-2 * t) = 0 := by linear_combination -h0
      exact (mul_eq_zero.mp hneg).resolve_right (mul_ne_zero (by norm_num) ht0)
    rw [hc0, hc1, mul_zero, zero_mul, zero_add, add_zero] at h2
    rw [← hc]
    have hmul2 : (4 * t * c (0, 1, 2) - 3 * (t - 2)) * (-t ^ 2 / 2) = 0 := by
      linear_combination -h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul2).resolve_right
      (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ht0)) (by norm_num)))
  have hlim0 : Filter.Tendsto
      (fun t : ℂ ↦ 4 * t * paramBasisStruct (L4_12 (t + (-2)))
        (row15_printed_basis (-2) 3) t (0, 1, 2))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h4t : Filter.Tendsto (fun t : ℂ ↦ 4 * t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℂ ↦ (4 : ℂ)) _ (nhds 4)).mul
        tendsto_id_nhdsWithin_zero
    simpa using h4t.mul h012
  have hlim6 : Filter.Tendsto (fun t : ℂ ↦ 3 * (t - 2)) (nhdsWithin 0 {0}ᶜ) (nhds (-6)) := by
    have hc : ContinuousAt (fun t : ℂ ↦ 3 * (t - 2)) 0 := by fun_prop
    convert tendsto_zero_mul_div hc using 2
    norm_num
  have hcontra := tendsto_nhds_unique (hlim0.congr' hmul_eq) hlim6
  norm_num at hcontra

/-- Repaired quadratic parametrized basis for Row 15
(`L^4_{12}(λ(t)) → L^4_{14,param}((1-g²)/4, g)`). -/
noncomputable def row15_repaired_basis (g t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let m := -8 / (g + 1) ^ 2
  let b13 := -2 * (g ^ 4 + 8 * g ^ 3 * t + 4 * g ^ 3 + 16 * g ^ 2 * t ^ 2 +
    16 * g ^ 2 * t + 6 * g ^ 2 + 32 * g * t ^ 2 + 24 * g * t + 4 * g +
    80 * t ^ 2 + 16 * t + 1) / ((g - 1) * (g + 1) ^ 3)
  let b23 := -4 * (g ^ 3 + 3 * g ^ 2 + 8 * g * t + 3 * g + 32 * t ^ 2 + 8 * t + 1) /
    ((g - 1) * (g + 1) ^ 3)
  let b34 := -8 * (-g ^ 4 - 4 * g ^ 3 * t - 2 * g ^ 3 - 4 * g ^ 2 * t - 4 * g ^ 2 +
    32 * g * t ^ 2 - 12 * g * t - 6 * g - 96 * t ^ 2 - 12 * t - 3) / (g + 1) ^ 4
  ![ ![m * t * (-(1 + g) - 4 * t), m * t * ((1 - g ^ 2) / 2), m * t * b13, 0],
     ![m * t * (-2), m * t * (1 - g), m * t * b23, 0],
     ![0, 0, m ^ 2 * t ^ 3 * (4 * (g - 1)), m ^ 2 * t ^ 3 * b34],
     ![0, 0, 0, m ^ 3 * t ^ 4 * (4 * (g - 1))] ]

theorem row15_repaired_basis_def (g t : ℂ) :
    row15_repaired_basis g t =
      let m := -8 / (g + 1) ^ 2
      let b13 := -2 * (g ^ 4 + 8 * g ^ 3 * t + 4 * g ^ 3 + 16 * g ^ 2 * t ^ 2 +
        16 * g ^ 2 * t + 6 * g ^ 2 + 32 * g * t ^ 2 + 24 * g * t + 4 * g +
        80 * t ^ 2 + 16 * t + 1) / ((g - 1) * (g + 1) ^ 3)
      let b23 := -4 * (g ^ 3 + 3 * g ^ 2 + 8 * g * t + 3 * g + 32 * t ^ 2 + 8 * t + 1) /
        ((g - 1) * (g + 1) ^ 3)
      let b34 := -8 * (-g ^ 4 - 4 * g ^ 3 * t - 2 * g ^ 3 - 4 * g ^ 2 * t - 4 * g ^ 2 +
        32 * g * t ^ 2 - 12 * g * t - 6 * g - 96 * t ^ 2 - 12 * t - 3) / (g + 1) ^ 4
      ![ ![m * t * (-(1 + g) - 4 * t), m * t * ((1 - g ^ 2) / 2), m * t * b13, 0],
         ![m * t * (-2), m * t * (1 - g), m * t * b23, 0],
         ![0, 0, m ^ 2 * t ^ 3 * (4 * (g - 1)), m ^ 2 * t ^ 3 * b34],
         ![0, 0, 0, m ^ 3 * t ^ 4 * (4 * (g - 1))] ] := by rfl

@[simp] theorem row15_repaired_basis_apply (g t : ℂ) (i j : Fin 4) :
    row15_repaired_basis g t i j =
      (let m := -8 / (g + 1) ^ 2
       let b13 := -2 * (g ^ 4 + 8 * g ^ 3 * t + 4 * g ^ 3 + 16 * g ^ 2 * t ^ 2 +
         16 * g ^ 2 * t + 6 * g ^ 2 + 32 * g * t ^ 2 + 24 * g * t + 4 * g +
         80 * t ^ 2 + 16 * t + 1) / ((g - 1) * (g + 1) ^ 3)
       let b23 := -4 * (g ^ 3 + 3 * g ^ 2 + 8 * g * t + 3 * g + 32 * t ^ 2 + 8 * t + 1) /
         ((g - 1) * (g + 1) ^ 3)
       let b34 := -8 * (-g ^ 4 - 4 * g ^ 3 * t - 2 * g ^ 3 - 4 * g ^ 2 * t - 4 * g ^ 2 +
         32 * g * t ^ 2 - 12 * g * t - 6 * g - 96 * t ^ 2 - 12 * t - 3) / (g + 1) ^ 4
       ![ ![m * t * (-(1 + g) - 4 * t), m * t * ((1 - g ^ 2) / 2), m * t * b13, 0],
          ![m * t * (-2), m * t * (1 - g), m * t * b23, 0],
          ![0, 0, m ^ 2 * t ^ 3 * (4 * (g - 1)), m ^ 2 * t ^ 3 * b34],
          ![0, 0, 0, m ^ 3 * t ^ 4 * (4 * (g - 1))] ] : Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

private noncomputable def row15Struct (g t : ℂ) : AlgStruct ℂ 4 :=
  mkAlgStruct ℂ 4
    [(0, 0, 2, (-g ^ 2 + 4 * g * t + 16 * t ^ 2 + 4 * t + 1) / 4),
     (0, 0, 3, -8 * t * (2 * g ^ 2 * t + g ^ 2 + 4 * g * t ^ 2 - 12 * t ^ 2 - 2 * t - 1) /
       ((g - 1) * (g + 1) ^ 2)),
     (0, 1, 2, 2 * t),
     (0, 1, 3, -4 * t * (g ^ 2 + 4 * g * t + 2 * g - 12 * t + 1) / ((g - 1) * (g + 1) ^ 2)),
     (0, 2, 3, -(g - 1) * (g + 1) / 2),
     (1, 0, 2, 2 * t + 1),
     (1, 0, 3, -2 * t * (-g ^ 3 + g ^ 2 + 16 * g * t + 5 * g - 16 * t - 13) /
       ((g - 1) * (g + 1) ^ 2)),
     (1, 1, 2, 1),
     (1, 1, 3, 1 - 16 * t / (g + 1) ^ 2),
     (1, 2, 3, 1 - g),
     (2, 0, 3, -(g - 1) * (-g + 4 * t - 1) * (g + 4 * t + 1) / 4),
     (2, 1, 3, -(g - 1) * (-g + 4 * t - 1) / 2)]

private lemma row15Struct_apply (g t : ℂ) (i j k : Fin 4) :
    row15Struct g t (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then (-g ^ 2 + 4 * g * t + 16 * t ^ 2 + 4 * t + 1) / 4
      else if i = 0 ∧ j = 0 ∧ k = 3 then
        -8 * t * (2 * g ^ 2 * t + g ^ 2 + 4 * g * t ^ 2 - 12 * t ^ 2 - 2 * t - 1) /
          ((g - 1) * (g + 1) ^ 2)
      else if i = 0 ∧ j = 1 ∧ k = 2 then 2 * t
      else if i = 0 ∧ j = 1 ∧ k = 3 then
        -4 * t * (g ^ 2 + 4 * g * t + 2 * g - 12 * t + 1) / ((g - 1) * (g + 1) ^ 2)
      else if i = 0 ∧ j = 2 ∧ k = 3 then -(g - 1) * (g + 1) / 2
      else if i = 1 ∧ j = 0 ∧ k = 2 then 2 * t + 1
      else if i = 1 ∧ j = 0 ∧ k = 3 then
        -2 * t * (-g ^ 3 + g ^ 2 + 16 * g * t + 5 * g - 16 * t - 13) / ((g - 1) * (g + 1) ^ 2)
      else if i = 1 ∧ j = 1 ∧ k = 2 then 1
      else if i = 1 ∧ j = 1 ∧ k = 3 then 1 - 16 * t / (g + 1) ^ 2
      else if i = 1 ∧ j = 2 ∧ k = 3 then 1 - g
      else if i = 2 ∧ j = 0 ∧ k = 3 then -(g - 1) * (-g + 4 * t - 1) * (g + 4 * t + 1) / 4
      else if i = 2 ∧ j = 1 ∧ k = 3 then -(g - 1) * (-g + 4 * t - 1) / 2
      else 0 := by
  rw [row15Struct, mkAlgStruct_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

private lemma blockUpper2x1x1_det (b00 b01 b02 b10 b11 b12 b22 b23 b33 : ℂ) :
    Matrix.det (![![b00, b01, b02, 0],
                  ![b10, b11, b12, 0],
                  ![0, 0, b22, b23],
                  ![0, 0, 0, b33]] : Matrix (Fin 4) (Fin 4) ℂ) =
      (b00 * b11 - b01 * b10) * b22 * b33 := by
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    ![![b00, b01, b02, 0], ![b10, b11, b12, 0], ![0, 0, b22, b23], ![0, 0, 0, b33]]
  change M.det = _
  rw [Matrix.det_fin_four]
  simp only [M, Fin.isValue, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

private lemma L4_12_blockUpper_mul {lam s002 s003 s012 s013 s023 s102 s103 s112 s113 s123 s203
    s213 b00 b01 b02 b10 b11 b12 b22 b23 b33 : ℂ} {B : Matrix (Fin 4) (Fin 4) ℂ}
    (hB : B = ![![b00, b01, b02, 0],
                ![b10, b11, b12, 0],
                ![0, 0, b22, b23],
                ![0, 0, 0, b33]])
    {S : AlgStruct ℂ 4}
    (hS : ∀ i j k : Fin 4, S (i, j, k) =
      if i = 0 ∧ j = 0 ∧ k = 2 then s002
      else if i = 0 ∧ j = 0 ∧ k = 3 then s003
      else if i = 0 ∧ j = 1 ∧ k = 2 then s012
      else if i = 0 ∧ j = 1 ∧ k = 3 then s013
      else if i = 0 ∧ j = 2 ∧ k = 3 then s023
      else if i = 1 ∧ j = 0 ∧ k = 2 then s102
      else if i = 1 ∧ j = 0 ∧ k = 3 then s103
      else if i = 1 ∧ j = 1 ∧ k = 2 then s112
      else if i = 1 ∧ j = 1 ∧ k = 3 then s113
      else if i = 1 ∧ j = 2 ∧ k = 3 then s123
      else if i = 2 ∧ j = 0 ∧ k = 3 then s203
      else if i = 2 ∧ j = 1 ∧ k = 3 then s213
      else 0)
    (h00_2 : lam * b00 * b00 + b01 * b00 + b01 * b01 = s002 * b22)
    (h00_3 : b00 * b01 + b01 * b02 + lam * b02 * b00 = s002 * b23 + s003 * b33)
    (h01_2 : lam * b00 * b10 + b01 * b10 + b01 * b11 = s012 * b22)
    (h01_3 : b00 * b11 + b01 * b12 + lam * b02 * b10 = s012 * b23 + s013 * b33)
    (h02_3 : b01 * b22 = s023 * b33)
    (h10_2 : lam * b10 * b00 + b11 * b00 + b11 * b01 = s102 * b22)
    (h10_3 : b10 * b01 + b11 * b02 + lam * b12 * b00 = s102 * b23 + s103 * b33)
    (h11_2 : lam * b10 * b10 + b11 * b10 + b11 * b11 = s112 * b22)
    (h11_3 : b10 * b11 + b11 * b12 + lam * b12 * b10 = s112 * b23 + s113 * b33)
    (h12_3 : b11 * b22 = s123 * b33)
    (h20_3 : lam * b22 * b00 = s203 * b33)
    (h21_3 : lam * b22 * b10 = s213 * b33)
    (i j : Fin 4) :
    (L4_12 lam).toBilinMap (B i) (B j) = ∑ k, S (i, j, k) • B k := by
  have solve_eq : ∀ {a b c d : ℂ}, a = b → a - b = c - d → c = d :=
    fun h1 h2 ↦ sub_eq_zero.mp (h2.symm.trans (sub_eq_zero.mpr h1))
  subst hB
  ext m
  fin_cases i <;> fin_cases j <;> fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
      AlgStruct.toBilinMap_apply, L4_12_apply, hS,
      Fin.sum_univ_four, Finset.sum_apply, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ite_smul, zero_smul,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, one_ne_zero, zero_ne_one,
      and_self, and_true, true_and, and_false, false_and, ↓reduceIte, ite_self, mul_ite, mul_one,
      mul_zero, zero_mul, zero_add, add_zero]
  all_goals first
    | exact solve_eq h00_2 (by ring1)
    | exact solve_eq h00_3 (by ring1)
    | exact solve_eq h01_2 (by ring1)
    | exact solve_eq h01_3 (by ring1)
    | exact solve_eq h02_3 (by ring1)
    | exact solve_eq h10_2 (by ring1)
    | exact solve_eq h10_3 (by ring1)
    | exact solve_eq h11_2 (by ring1)
    | exact solve_eq h11_3 (by ring1)
    | exact solve_eq h12_3 (by ring1)
    | exact solve_eq h20_3 (by ring1)
    | exact solve_eq h21_3 (by ring1)

private lemma row15_repaired_basis_mul {g t : ℂ} (hg1 : g ≠ 1) (hgn1 : g ≠ -1) (i j : Fin 4) :
    (L4_12 ((1 - g ^ 2) / 4 + (g - 1) * t)).toBilinMap
        (row15_repaired_basis g t i) (row15_repaired_basis g t j) =
      ∑ k, row15Struct g t (i, j, k) • row15_repaired_basis g t k := by
  have hg1' : g - 1 ≠ 0 := sub_ne_zero.mpr hg1
  have hgn1' : g + 1 ≠ 0 := fun h0 ↦ hgn1 (by linear_combination h0)
  refine L4_12_blockUpper_mul (row15_repaired_basis_def g t) (row15Struct_apply g t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ i j <;>
    field_simp [hg1', hgn1'] <;>
    ring

/-- **Row 15 (parametric form, repaired)**: for `g ≠ 1` and `g ≠ -1`,
`L^4_{12}(λ)_{λ ≠ 0} → L^4_{14,param}((1 - g²)/4, g)`. -/
theorem familyDegeneratesTo_L4_12_L4_14_param {g : ℂ} (hg1 : g ≠ 1) (hgn1 : g ≠ -1) :
    FamilyDegeneratesTo L4_12 {lam | lam ≠ 0} (L4_14_param ((1 - g ^ 2) / 4) g) := by
  have hg1' : g - 1 ≠ 0 := sub_ne_zero.mpr hg1
  have hgn1' : g + 1 ≠ 0 := fun h0 ↦ hgn1 (by linear_combination h0)
  have hlam0 : (1 - g ^ 2) / 4 ≠ 0 := by
    have hfac : (1 - g ^ 2) / 4 = -((g - 1) * (g + 1)) / 4 := by ring
    rw [hfac]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hg1' hgn1')) (by norm_num)
  have hl_ne : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, (1 - g ^ 2) / 4 + (g - 1) * t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((ContinuousAt.eventually_ne (by fun_prop) (by simpa using hlam0)))
  refine familyDegeneratesTo_of_basisMul_tendsto
    (f := fun t ↦ (1 - g ^ 2) / 4 + (g - 1) * t)
    (a := row15_repaired_basis g) ?_ (row15Struct g) ?_ (fun i j k ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin, hl_ne] with t (ht0 : t ≠ 0) hl'
    refine ⟨hl', ?_⟩
    have hdet : (row15_repaired_basis g t).det =
        64 * (-8 / (g + 1) ^ 2) ^ 7 * (g - 1) ^ 3 * t ^ 10 := by
      rw [row15_repaired_basis_def, blockUpper2x1x1_det]
      ring
    rw [hdet]
    have hm : (-8 / (g + 1) ^ 2 : ℂ) ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hgn1')
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 7 hm))
      (pow_ne_zero 3 hg1')) (pow_ne_zero 10 ht0)
  · filter_upwards [self_mem_nhdsWithin] with t _ i j
    exact row15_repaired_basis_mul hg1 hgn1 i j
  · have hlim : ∀ {p : ℂ → ℂ} {c : ℂ}, ContinuousAt p 0 → p 0 = c →
        Filter.Tendsto p (nhdsWithin 0 {0}ᶜ) (nhds c) :=
      fun hp hc ↦ hc ▸ tendsto_nhdsWithin_of_tendsto_nhds hp.tendsto
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
        one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte,
        row15Struct_apply, L4_14_param_apply]
    all_goals first
      | exact tendsto_const_nhds
      | exact hlim
          (by fun_prop (disch := first | norm_num | exact pow_ne_zero 2 hgn1' |
            exact mul_ne_zero hg1' (pow_ne_zero 2 hgn1')))
          (by ring)

/-- **Row 15** (`main.tex:1275-1284`, repaired): for every `lam ≠ 0`,
`L^4_{12}(λ)_{λ ≠ 0} → L^4_{14}(λ)`. -/
theorem familyDegeneratesTo_L4_12_L4_14 {lam : ℂ} (hlam : lam ≠ 0) :
    FamilyDegeneratesTo L4_12 {lam | lam ≠ 0} (L4_14 lam) := by
  obtain ⟨g, hg⟩ : ∃ g, g = Complex.sqrt (1 - 4 * lam) := ⟨_, rfl⟩
  have hg_sq : g ^ 2 = 1 - 4 * lam := by rw [hg]; exact Complex.sq_sqrt (1 - 4 * lam)
  have hlam_eq : (1 - g ^ 2) / 4 = lam := by linear_combination -hg_sq / 4
  have h1g2 : 1 - g ^ 2 ≠ 0 := fun h0 ↦ hlam (by rw [← hlam_eq, h0]; norm_num)
  have hg1 : g ≠ 1 := fun h ↦ h1g2 (by rw [h]; norm_num)
  have hgn1 : g ≠ -1 := fun h ↦ h1g2 (by rw [h]; norm_num)
  rw [L4_14_def, ← hg, ← hlam_eq]
  exact familyDegeneratesTo_L4_12_L4_14_param hg1 hgn1

/-! #### Row 16 (`main.tex:1288-1289`): `L4_16(λ) → L4_15(λ)` -/

/-- **Row 16 (parametric form)**: `L^4_{16,param}(λ, g) → L^4_{15,param}(λ, g)` for all
`lam g : ℂ`. -/
theorem degeneratesTo_L4_16_param_L4_15_param (lam g : ℂ) :
    DegeneratesTo (L4_16_param lam g) (L4_15_param lam g) :=
  degeneratesTo_of_zpow_diagonal ![-1, -1, -2, -3]
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)
    (fun i j k h ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all)

/-- **Row 16** (`main.tex:1288-1289`): `L^4_{16}(λ) → L^4_{15}(λ)` for every `lam : ℂ`. -/
theorem degeneratesTo_L4_16_L4_15 (lam : ℂ) : DegeneratesTo (L4_16 lam) (L4_15 lam) := by
  rw [L4_16_def, L4_15_def]
  exact degeneratesTo_L4_16_param_L4_15_param lam _

/-! #### Row 17 (`main.tex:1291-1302`): `L4_12(*) → L4_16(λ)`, `L4_08`, and Erratum -/

/-- Sign-negation symmetry between `L4_16_param` and `L4_14_param`:
`L4_16_param lam g = L4_14_param lam (-g)`. -/
theorem L4_16_param_eq_L4_14_param_neg (lam g : ℂ) :
    L4_16_param lam g = L4_14_param lam (-g) := by
  ext ⟨i, j, k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
      one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte,
      L4_16_param_apply, L4_14_param_apply] <;>
    ring

/-- Sign-negation symmetry between `L4_16_g` and `L4_14_g`:
`L4_16_g g = L4_14_g (-g)`. -/
theorem L4_16_g_eq_L4_14_g_neg (g : ℂ) : L4_16_g g = L4_14_g (-g) := by
  rw [L4_16_g_def, L4_14_g_def, L4_16_param_eq_L4_14_param_neg]; ring_nf

/-- **Row 17 (`L^4_{16,g}` form, via Row 15 and `g ↦ -g`)**: for `g ≠ 1` and `g ≠ -1`,
`L^4_{12}(λ)_{λ ≠ 0} → L^4_{16,g}(g)`. -/
theorem familyDegeneratesTo_L4_12_L4_16_g {g : ℂ} (hg : g ≠ 1) (hg' : g ≠ -1) :
    FamilyDegeneratesTo L4_12 {lam | lam ≠ 0} (L4_16_g g) := by
  rw [L4_16_g_eq_L4_14_g_neg, L4_14_g_def]
  exact familyDegeneratesTo_L4_12_L4_14_param
    (fun h ↦ hg' (by linear_combination -h)) (fun h ↦ hg (by linear_combination -h))

/-- **Row 17** (`main.tex:1291-1302`, via Row 15 and `g ↦ -g`): for every `lam ≠ 0`,
`L^4_{12}(λ)_{λ ≠ 0} → L^4_{16}(λ)`. -/
theorem familyDegeneratesTo_L4_12_L4_16 {lam : ℂ} (hlam : lam ≠ 0) :
    FamilyDegeneratesTo L4_12 {lam | lam ≠ 0} (L4_16 lam) := by
  obtain ⟨g, hg⟩ : ∃ g, g = Complex.sqrt (1 - 4 * lam) := ⟨_, rfl⟩
  have hg_sq : g ^ 2 = 1 - 4 * lam := by rw [hg]; exact Complex.sq_sqrt (1 - 4 * lam)
  have hlam_eq : (1 - (-g) ^ 2) / 4 = lam := by linear_combination -hg_sq / 4
  have h1g2 : 1 - (-g) ^ 2 ≠ 0 := fun h0 ↦ hlam (by rw [← hlam_eq, h0]; norm_num)
  have hng1 : -g ≠ 1 := fun h ↦ h1g2 (by rw [h]; norm_num)
  have hngn1 : -g ≠ -1 := fun h ↦ h1g2 (by rw [h]; norm_num)
  rw [L4_16_def, ← hg, L4_16_param_eq_L4_14_param_neg, ← hlam_eq]
  exact familyDegeneratesTo_L4_12_L4_14_param hng1 hngn1

/-- Transitive degeneration combining Row 17 (`L^4_{12} → L^4_{16}`) and Row 10
(`L^4_{16} → L^4_{08}`): `L^4_{08}` lies in `Cl(L^4_{12})`. -/
theorem L4_08_mem_zariskiClosure_orbitUnion_L4_12 :
    L4_08 ∈ MvPolynomial.zariskiClosure ℂ (orbitUnion L4_12 Set.univ) :=
  familyDegeneratesTo_def.mp
    ((familyDegeneratesTo_trans (fun _ hlam ↦ familyDegeneratesTo_L4_12_L4_16 hlam)
      familyDegeneratesTo_L4_16_L4_08).mono (Set.subset_univ _))

/-- Printed parametrized basis for Row 17 (`main.tex:1294-1301`), which fails at `λ = -2, γ = 3`
(where `(0, 0, 3)` converges to `8 ≠ 0` and `(1, 1, 3)` diverges as `1 / t`). -/
noncomputable def row17_printed_basis (lam gamma t : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let den1 := 4 * lam ^ 3 * (t + lam) ^ 2 * (t * (1 - gamma) - (1 + gamma) * lam)
  let num1 := t ^ 2 * (t + lam) * (1 - gamma) ^ 4 +
    4 * lam ^ 2 * (1 - gamma) ^ 2 * (t * (1 - 3 * lam) - lam ^ 2) + 32 * t ^ 2 * lam ^ 3
  let den2 := 2 * lam ^ 3 * (1 - gamma) * (t + lam) ^ 2 *
    (t * (1 - gamma) - (1 + gamma) * lam)
  let num2 := t ^ 2 * (2 * t * (1 - gamma) ^ 4 -
    lam * (1 - 6 * gamma ^ 2 + 8 * gamma ^ 3 - 3 * gamma ^ 4 - 32 * lam ^ 2)) +
    (1 - gamma) ^ 2 * lam ^ 2 * (t * (5 + 2 * gamma + gamma ^ 2 - 12 * lam) - 4 * lam ^ 2)
  ![ ![-t * (1 - gamma) ^ 2 / (2 * lam ^ 2), t * (1 - gamma) / lam, t * num1 / den1, 0],
     ![-t * (1 - gamma) / lam ^ 2,
       2 * t * ((1 - gamma) * (lam ^ 2 - t) + t * lam * (3 - gamma)) / (lam ^ 3 * (1 - gamma)),
       t * num2 / den2, 0],
     ![0, 0, t ^ 3 * (1 - gamma) ^ 4 / (4 * lam ^ 5),
       -t ^ 3 * (1 - gamma) ^ 3 * (t * (t + lam) * (1 - gamma) ^ 2 +
         4 * lam ^ 2 * (1 - lam - t)) / (8 * lam ^ 6 * (t + lam) ^ 2)],
     ![0, 0, 0, t ^ 4 * (1 - gamma) ^ 5 / (8 * lam ^ 7)] ]

theorem row17_printed_basis_def (lam gamma t : ℂ) :
    row17_printed_basis lam gamma t =
      let den1 := 4 * lam ^ 3 * (t + lam) ^ 2 * (t * (1 - gamma) - (1 + gamma) * lam)
      let num1 := t ^ 2 * (t + lam) * (1 - gamma) ^ 4 +
        4 * lam ^ 2 * (1 - gamma) ^ 2 * (t * (1 - 3 * lam) - lam ^ 2) + 32 * t ^ 2 * lam ^ 3
      let den2 := 2 * lam ^ 3 * (1 - gamma) * (t + lam) ^ 2 *
        (t * (1 - gamma) - (1 + gamma) * lam)
      let num2 := t ^ 2 * (2 * t * (1 - gamma) ^ 4 -
        lam * (1 - 6 * gamma ^ 2 + 8 * gamma ^ 3 - 3 * gamma ^ 4 - 32 * lam ^ 2)) +
        (1 - gamma) ^ 2 * lam ^ 2 * (t * (5 + 2 * gamma + gamma ^ 2 - 12 * lam) - 4 * lam ^ 2)
      ![ ![-t * (1 - gamma) ^ 2 / (2 * lam ^ 2), t * (1 - gamma) / lam, t * num1 / den1, 0],
         ![-t * (1 - gamma) / lam ^ 2,
           2 * t * ((1 - gamma) * (lam ^ 2 - t) + t * lam * (3 - gamma)) /
             (lam ^ 3 * (1 - gamma)),
           t * num2 / den2, 0],
         ![0, 0, t ^ 3 * (1 - gamma) ^ 4 / (4 * lam ^ 5),
           -t ^ 3 * (1 - gamma) ^ 3 * (t * (t + lam) * (1 - gamma) ^ 2 +
             4 * lam ^ 2 * (1 - lam - t)) / (8 * lam ^ 6 * (t + lam) ^ 2)],
         ![0, 0, 0, t ^ 4 * (1 - gamma) ^ 5 / (8 * lam ^ 7)] ] := by rfl

@[simp] theorem row17_printed_basis_apply (lam gamma t : ℂ) (i j : Fin 4) :
    row17_printed_basis lam gamma t i j =
      (let den1 := 4 * lam ^ 3 * (t + lam) ^ 2 * (t * (1 - gamma) - (1 + gamma) * lam)
       let num1 := t ^ 2 * (t + lam) * (1 - gamma) ^ 4 +
         4 * lam ^ 2 * (1 - gamma) ^ 2 * (t * (1 - 3 * lam) - lam ^ 2) + 32 * t ^ 2 * lam ^ 3
       let den2 := 2 * lam ^ 3 * (1 - gamma) * (t + lam) ^ 2 *
         (t * (1 - gamma) - (1 + gamma) * lam)
       let num2 := t ^ 2 * (2 * t * (1 - gamma) ^ 4 -
         lam * (1 - 6 * gamma ^ 2 + 8 * gamma ^ 3 - 3 * gamma ^ 4 - 32 * lam ^ 2)) +
         (1 - gamma) ^ 2 * lam ^ 2 * (t * (5 + 2 * gamma + gamma ^ 2 - 12 * lam) - 4 * lam ^ 2)
       ![ ![-t * (1 - gamma) ^ 2 / (2 * lam ^ 2), t * (1 - gamma) / lam, t * num1 / den1, 0],
          ![-t * (1 - gamma) / lam ^ 2,
            2 * t * ((1 - gamma) * (lam ^ 2 - t) + t * lam * (3 - gamma)) /
              (lam ^ 3 * (1 - gamma)),
            t * num2 / den2, 0],
          ![0, 0, t ^ 3 * (1 - gamma) ^ 4 / (4 * lam ^ 5),
            -t ^ 3 * (1 - gamma) ^ 3 * (t * (t + lam) * (1 - gamma) ^ 2 +
              4 * lam ^ 2 * (1 - lam - t)) / (8 * lam ^ 6 * (t + lam) ^ 2)],
          ![0, 0, 0, t ^ 4 * (1 - gamma) ^ 5 / (8 * lam ^ 7)] ] :
        Matrix (Fin 4) (Fin 4) ℂ) i j := by rfl

private lemma row17_printed_entry_00 (t : ℂ) :
    row17_printed_basis (-2) 3 t 0 0 = -t / 2 := by
  rw [row17_printed_basis_apply]; norm_num; ring

private lemma row17_printed_entry_01 (t : ℂ) :
    row17_printed_basis (-2) 3 t 0 1 = t := by
  rw [row17_printed_basis_apply]; norm_num

private lemma row17_printed_entry_02 {t : ℂ} (ht2 : t - 2 ≠ 0) (ht4 : 8 - 2 * t ≠ 0) :
    row17_printed_basis (-2) 3 t 0 2 =
      -t * (16 * t ^ 3 - 288 * t ^ 2 + 448 * t - 256) / (32 * (8 - 2 * t) * (t - 2) ^ 2) := by
  rw [row17_printed_basis_apply]
  norm_num
  have ht2' : t + -2 ≠ 0 := fun h ↦ ht2 (by linear_combination h)
  have ht4' : -(t * 2) + 8 ≠ 0 := fun h ↦ ht4 (by linear_combination h)
  have h8t2 : 8 - t * 2 ≠ 0 := fun h ↦ ht4 (by linear_combination h)
  field_simp [ht2, ht4, ht2', ht4', h8t2]
  ring

private lemma row17_printed_entry_10 (t : ℂ) :
    row17_printed_basis (-2) 3 t 1 0 = t / 2 := by
  rw [row17_printed_basis_apply]; norm_num; ring

private lemma row17_printed_entry_11 (t : ℂ) :
    row17_printed_basis (-2) 3 t 1 1 = t * (t - 4) / 4 := by
  rw [row17_printed_basis_apply]; norm_num; ring

private lemma row17_printed_entry_22 (t : ℂ) :
    row17_printed_basis (-2) 3 t 2 2 = -t ^ 3 / 8 := by
  rw [row17_printed_basis_apply]; norm_num; ring

private lemma row17_printed_entry_23 {t : ℂ} (ht2 : t - 2 ≠ 0) :
    row17_printed_basis (-2) 3 t 2 3 =
      t ^ 3 * (4 * t ^ 2 - 24 * t + 48) / (64 * (t - 2) ^ 2) := by
  rw [row17_printed_basis_apply]
  norm_num
  have ht2' : t + -2 ≠ 0 := fun h ↦ ht2 (by linear_combination h)
  field_simp [ht2, ht2']
  ring

private lemma row17_printed_entry_33 (t : ℂ) :
    row17_printed_basis (-2) 3 t 3 3 = t ^ 4 / 32 := by
  rw [row17_printed_basis_apply]; norm_num; ring

private lemma row17_printed_entry_03 (t : ℂ) :
    row17_printed_basis (-2) 3 t 0 3 = 0 := by rw [row17_printed_basis_apply]; rfl
private lemma row17_printed_entry_13 (t : ℂ) :
    row17_printed_basis (-2) 3 t 1 3 = 0 := by rw [row17_printed_basis_apply]; rfl
private lemma row17_printed_entry_20 (t : ℂ) :
    row17_printed_basis (-2) 3 t 2 0 = 0 := by rw [row17_printed_basis_apply]; rfl
private lemma row17_printed_entry_21 (t : ℂ) :
    row17_printed_basis (-2) 3 t 2 1 = 0 := by rw [row17_printed_basis_apply]; rfl
private lemma row17_printed_entry_30 (t : ℂ) :
    row17_printed_basis (-2) 3 t 3 0 = 0 := by rw [row17_printed_basis_apply]; rfl
private lemma row17_printed_entry_31 (t : ℂ) :
    row17_printed_basis (-2) 3 t 3 1 = 0 := by rw [row17_printed_basis_apply]; rfl
private lemma row17_printed_entry_32 (t : ℂ) :
    row17_printed_basis (-2) 3 t 3 2 = 0 := by rw [row17_printed_basis_apply]; rfl

/-- Erratum counterexample for Row 17 (`main.tex:1291-1302`): at `λ = -2, γ = 3`, the printed
basis yields `(0, 0, 3)` structure constant `32 / (t - 2)² → 8 ≠ 0 = L4_16 (-2) (0, 0, 3)`. -/
theorem not_eventuallyIsFamilyParametrizedBasis_row17_printed :
    ¬ EventuallyIsFamilyParametrizedBasis L4_12 {lam | lam ≠ 0} (L4_16 (-2))
      (fun t ↦ t + (-2)) (row17_printed_basis (-2) 3) := by
  intro h
  rcases eventuallyIsFamilyParametrizedBasis_iff.mp h with ⟨hvalid, htend⟩
  have ht2 : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, t - 2 ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_id.sub continuous_const).continuousAt.eventually_ne (by norm_num))
  have ht4 : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, 8 - 2 * t ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_ne
        (by norm_num))
  have h003 : Filter.Tendsto
      (fun t ↦ paramBasisStruct (L4_12 (t + (-2))) (row17_printed_basis (-2) 3) t (0, 0, 3))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    simpa using htend 0 0 3
  have hcoord :
      (fun t ↦ paramBasisStruct (L4_12 (t + (-2))) (row17_printed_basis (-2) 3) t (0, 0, 3))
        =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t ↦ 32 / (t - 2) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, hvalid, ht2, ht4] with
      t (ht0 : t ≠ 0) ⟨_, hdet⟩ ht2' ht4'
    obtain ⟨c, hc⟩ : ∃ c,
        c = paramBasisStruct (L4_12 (t + (-2))) (row17_printed_basis (-2) 3) t := ⟨_, rfl⟩
    have hmul := toBilinMap_paramBasis (c₁ := L4_12 (t + (-2))) hdet 0 0
    rw [← hc] at hmul
    have h0 := congrFun hmul 0
    have h1 := congrFun hmul 1
    have h2 := congrFun hmul 2
    have h3 := congrFun hmul 3
    simp only [AlgStruct.toBilinMap_apply, Fin.sum_univ_four, L4_12_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero,
      mul_one, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, zero_ne_one,
      one_ne_zero, add_zero, zero_add] at h0 h1 h2 h3
    simp only [row17_printed_entry_00, row17_printed_entry_01, row17_printed_entry_02 ht2' ht4',
      row17_printed_entry_03, row17_printed_entry_10, row17_printed_entry_11,
      row17_printed_entry_13, row17_printed_entry_20, row17_printed_entry_21,
      row17_printed_entry_22, row17_printed_entry_23 ht2', row17_printed_entry_30,
      row17_printed_entry_31, row17_printed_entry_32, row17_printed_entry_33] at h0 h1 h2 h3
    have hc1 : c (0, 0, 1) = 0 := by
      have hsub : c (0, 0, 1) * (t ^ 2 / 4) = 0 := by linear_combination -2 * h0 - h1
      exact (mul_eq_zero.mp hsub).resolve_right
        (div_ne_zero (pow_ne_zero 2 ht0) (by norm_num))
    have hc0 : c (0, 0, 0) = 0 := by
      rw [hc1, mul_zero, add_zero] at h0
      have hneg : c (0, 0, 0) * (-t / 2) = 0 := by linear_combination -h0
      exact (mul_eq_zero.mp hneg).resolve_right (div_ne_zero (neg_ne_zero.mpr ht0) (by norm_num))
    have hc2 : c (0, 0, 2) = -2 := by
      rw [hc0, hc1, zero_mul, zero_add, zero_mul, zero_add] at h2
      have hmul : (c (0, 0, 2) + 2) * (-t ^ 3 / 8) = 0 := by linear_combination -h2
      exact add_eq_zero_iff_eq_neg.mp ((mul_eq_zero.mp hmul).resolve_right
        (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 ht0)) (by norm_num)))
    rw [hc0, hc1, hc2, zero_mul, zero_add] at h3
    rw [← hc]
    have hc3_mul : c (0, 0, 3) * (t ^ 4 / 32) =
        -t / 2 * t + t * (-t * (16 * t ^ 3 - 288 * t ^ 2 + 448 * t - 256) /
          (32 * (8 - 2 * t) * (t - 2) ^ 2)) +
          -t * (16 * t ^ 3 - 288 * t ^ 2 + 448 * t - 256) /
            (32 * (8 - 2 * t) * (t - 2) ^ 2) * (-t / 2) * (t + -2) -
          -2 * (t ^ 3 * (4 * t ^ 2 - 24 * t + 48) / (64 * (t - 2) ^ 2)) := by
      linear_combination -h3
    have hdiv : c (0, 0, 3) * (t ^ 4 / 32) = 32 / (t - 2) ^ 2 * (t ^ 4 / 32) := by
      rw [hc3_mul]
      have h8t2 : 8 - t * 2 ≠ 0 := fun h ↦ ht4' (by linear_combination h)
      field_simp [ht0, ht2', ht4', h8t2]
      ring
    exact mul_right_cancel₀ (div_ne_zero (pow_ne_zero 4 ht0) (by norm_num)) hdiv
  have hlim8 : Filter.Tendsto (fun t : ℂ ↦ 32 / (t - 2) ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 8) := by
    have hc : ContinuousAt (fun t : ℂ ↦ 32 / (t - 2) ^ 2) 0 := by fun_prop (disch := norm_num)
    convert tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto using 2
    norm_num
  have hcontra := tendsto_nhds_unique (h003.congr' hcoord) hlim8
  norm_num at hcontra

/-! #### Row 18 (`main.tex:1307-1309`): `L4_23(*, *) → L4_17(α)` -/

/-- **Row 18** (`main.tex:1307-1309`): `L^4_{23}(*, *) → L^4_{17}(α)` for every `alpha : ℂ`. -/
theorem familyDegeneratesTo_L4_23_L4_17 (alpha : ℂ) :
    FamilyDegeneratesTo (fun p : ℂ × ℂ ↦ L4_23 p.1 p.2) Set.univ (L4_17 alpha) := by
  have hden : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, 1 + t ^ 3 * (alpha - 1) ≠ 0 :=
    eventually_nhdsWithin_of_eventually_nhds
      (ContinuousAt.eventually_ne (by fun_prop) (by norm_num))
  refine familyDegeneratesTo_of_diagonal
    (f := fun t ↦ ((t ^ 3)⁻¹, (t ^ 3 - t ^ 6 * (alpha - 1)) / (1 + t ^ 3 * (alpha - 1))))
    (d := fun t ↦ ![t, t ^ 2, 1, 2 * t ^ 4 / (1 + t ^ 3 * (alpha - 1))])
    ?_ (fun i j k ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin, hden] with t (ht0 : t ≠ 0) hden'
    refine ⟨Set.mem_univ _, fun i ↦ ?_⟩
    fin_cases i <;> simp [ht0, hden']
  · have h001 : Filter.Tendsto (fun t : ℂ ↦ t * t * (t ^ 2)⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦ t * t * (t ^ 2)⁻¹) =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact tendsto_const_nhds.congr' hcon.symm
    have h012 : Filter.Tendsto (fun t : ℂ ↦ t * t ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℂ ↦ t * t ^ 2) 0 := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    have h023 : Filter.Tendsto (fun t : ℂ ↦
        t * ((1 + t ^ 3 * (alpha - 1)) / (2 * t ^ 4)) *
          ((2 - (t ^ 3)⁻¹) * ((t ^ 3 - t ^ 6 * (alpha - 1)) / (1 + t ^ 3 * (alpha - 1))) + 1))
        (nhdsWithin 0 {0}ᶜ) (nhds alpha) := by
      have hcon : (fun t : ℂ ↦
          t * ((1 + t ^ 3 * (alpha - 1)) / (2 * t ^ 4)) *
            ((2 - (t ^ 3)⁻¹) * ((t ^ 3 - t ^ 6 * (alpha - 1)) / (1 + t ^ 3 * (alpha - 1))) + 1))
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t ↦ -alpha * t ^ 3 + alpha + t ^ 3) := by
        filter_upwards [self_mem_nhdsWithin, hden] with t (ht0 : t ≠ 0) hden'
        field_simp [ht0, hden']
        ring
      refine Filter.Tendsto.congr' hcon.symm ?_
      have hc : ContinuousAt (fun t : ℂ ↦ -alpha * t ^ 3 + alpha + t ^ 3) 0 := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto
    have h102 : Filter.Tendsto (fun t : ℂ ↦ t ^ 2 * t * (t ^ 3)⁻¹)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦ t ^ 2 * t * (t ^ 3)⁻¹)
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
        field_simp [ht0]
      exact tendsto_const_nhds.congr' hcon.symm
    have h113 : Filter.Tendsto (fun t : ℂ ↦
        t ^ 2 * t ^ 2 * ((1 + t ^ 3 * (alpha - 1)) / (2 * t ^ 4)) *
          ((t ^ 3)⁻¹ * ((t ^ 3 - t ^ 6 * (alpha - 1)) / (1 + t ^ 3 * (alpha - 1))) + 1))
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      have hcon : (fun t : ℂ ↦
          t ^ 2 * t ^ 2 * ((1 + t ^ 3 * (alpha - 1)) / (2 * t ^ 4)) *
            ((t ^ 3)⁻¹ * ((t ^ 3 - t ^ 6 * (alpha - 1)) / (1 + t ^ 3 * (alpha - 1))) + 1))
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ (1 : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin, hden] with t (ht0 : t ≠ 0) hden'
        field_simp [ht0, hden']
        ring
      exact tendsto_const_nhds.congr' hcon.symm
    have h203 : Filter.Tendsto (fun t : ℂ ↦
        t * ((1 + t ^ 3 * (alpha - 1)) / (2 * t ^ 4)) *
          ((t ^ 3)⁻¹ * ((t ^ 3 - t ^ 6 * (alpha - 1)) / (1 + t ^ 3 * (alpha - 1))) - 1))
        (nhdsWithin 0 {0}ᶜ) (nhds (1 - alpha)) := by
      have hcon : (fun t : ℂ ↦
          t * ((1 + t ^ 3 * (alpha - 1)) / (2 * t ^ 4)) *
            ((t ^ 3)⁻¹ * ((t ^ 3 - t ^ 6 * (alpha - 1)) / (1 + t ^ 3 * (alpha - 1))) - 1))
          =ᶠ[nhdsWithin 0 {0}ᶜ] (fun _ ↦ 1 - alpha) := by
        filter_upwards [self_mem_nhdsWithin, hden] with t (ht0 : t ≠ 0) hden'
        field_simp [ht0, hden']
        ring
      exact tendsto_const_nhds.congr' hcon.symm
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq,
        one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte,
        L4_23_apply, L4_17_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, mul_zero, mul_one, one_mul, inv_one, inv_div]
    all_goals first
      | exact tendsto_const_nhds
      | exact h001
      | exact h012
      | exact h023
      | exact h102
      | exact h113
      | exact h203

end Degenerations

end

end Papers.arxiv_2106_00336
