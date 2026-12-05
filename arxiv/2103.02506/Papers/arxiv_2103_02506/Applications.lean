module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Michael Lingzhi Li,
   "Stochastic Cutting Planes for Data-Driven Optimization", arXiv:2103.02506,
   https://arxiv.org/abs/2103.02506. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.Optimization.SupportVectorMachine.Basic
public import PaperLib.Probability.Concentration.RidgeLeverage
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2103_02506.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2 and Section 4 Applications: Sparse Regression, SVM, and SSKP

Formalizes Section 2.2 and Section 4 formulations from
`Stochastic_Cutting_Planes.tex` (`arXiv:2103.02506`):
sparse linear regression (`\eqref{eq:sparse_reg_orig}`, `\eqref{eq:sparse_reg}`,
`\eqref{eq:fullsparsereg}`), binary SVM (`\eqref{eq:svm}`), static stochastic knapsack
(`\eqref{eq:sskp}`, `\eqref{eq:reformobj}`–`\eqref{eq:reformcons}`), and refutation of
`\label{lem:sparsereg}`.

## Main declarations

* `Papers.«arxiv-2103.02506».sparse_reg_woodbury_identity`,
  `sparse_reg_quadratic_form_woodbury`, `sparseRegZ`, `sparseRegGram`, `sparseRegDualObj`,
  `sparseRegGramReal`, `sparseRegDualObjReal`, `sparseRegDualObj_real`,
  `sparseRegGramReal_posDef`, `sparseRegDualObj_convexOn_nonneg`,
  `not_sparseRegDualObj_convexOn_univ`, `sparseRegPrimalObj`, `ridge_dual_primal_eq`,
  `sparse_reg_ridge_reformulation`.
* `Papers.«arxiv-2103.02506».svmHingeLoss`, `svmHingeLoss_eq_max`, `svmObj`,
  `svmObj_eq_svmPrimalObj`, `svmActiveSubgrad`, `svm_hinge_max_eq`,
  `svm_hinge_subgradient_valid`, `svmHingeLoss_convexOn`, `svmObj_convexOn`,
  `not_svm_hinge_subgradient_literal`.
* `Papers.«arxiv-2103.02506».sskpCost`, `sskpCostSubgrad`, `sskpObj`, `sskpLinearObj`,
  `IsSSKPLinearFeasible`, `sskp_linear_reformulation_eq`, `sskp_cost_subgradient_valid`,
  `sskpCost_convexOn`.
* `Papers.«arxiv-2103.02506».sparseRegMINLO`, `sparseRegMINLO_assCompact`,
  `sparseRegMINLO_f_univ`, `not_lem_sparsereg_literal`, `not_lem_sparsereg_unbounded_y`.

## Source correspondence

* `Stochastic_Cutting_Planes.tex`: Section 2.2 (`\eqref{eq:sparse_reg_orig}`,
  `\eqref{eq:sparse_reg}`, `\label{lem:sparsereg}`), Appendix A (`\eqref{eq:fullsparsereg}`),
  Section 4.2 (`\label{subsec:svm}`, `\eqref{eq:svm}`), and Section 4.3 (`\label{subsec:sskp}`,
  `\eqref{eq:sskp}`, `\eqref{eq:reformobj}`–`\eqref{eq:reformcons}`).

## Formalization notes

* `Stochastic_Cutting_Planes.tex:317`: claims global convexity in `z` for `\eqref{eq:sparse_reg}`,
  whereas `I_N + γ ∑ z_i X_i X_iᵀ` can become singular for negative `z_i`, so convexity holds on
  the nonnegative orthant `{z | ∀ i, 0 ≤ z i}`.
* `Stochastic_Cutting_Planes.tex:464`: writes `+N⁻¹ ∑ c_i y_i x_i` (missing `-`; line 458
  writes `w` for `θ`).
* `Stochastic_Cutting_Planes.tex:516` (`\eqref{eq:reformobj}`): writes `z_j` for auxiliary
  `x_j` (line 514 writes `ℝⁿ` for `ℝᴺ`).
* `Stochastic_Cutting_Planes.tex:840` (`\eqref{eq:fullsparsereg}`): omits transposes on the
  rightmost `X_z` and `V` factors.
* `\label{lem:sparsereg}` fails under `AssRandom` and under `y`-independent `AssRandomRepaired`.
-/

public section

namespace Papers.arxiv_2103_02506

open Finset MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix

/-! ### 1. Sparse Linear Regression (`eq:sparse_reg_orig`, `eq:sparse_reg`, `eq:fullsparsereg`) -/

section SparseRegression

/-- Woodbury matrix inversion identity (`\eqref{eq:fullsparsereg}`): for `0 < γ`,
`(I_N + γ V Vᵀ)⁻¹ = I_N - V (γ⁻¹ I_k + Vᵀ V)⁻¹ Vᵀ`. -/
theorem sparse_reg_woodbury_identity {N k : ℕ} (V : Matrix (Fin N) (Fin k) ℝ) {γ : ℝ}
    (hγ : 0 < γ) :
    ((1 : Matrix (Fin N) (Fin N) ℝ) + γ • (V * Vᵀ))⁻¹ =
      (1 : Matrix (Fin N) (Fin N) ℝ) -
        V * (γ⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) + Vᵀ * V)⁻¹ * Vᵀ := by
  have hW := Matrix.PosDef.woodbury_inv_eq_sub'
    (Matrix.PosDef.one : (1 : Matrix (Fin N) (Fin N) ℝ).PosDef)
    (Matrix.PosDef.one.smul hγ : (γ • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef) V
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hW
  have hQinv : (γ • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = γ⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) :=
    Matrix.inv_eq_right_inv (by simp [smul_smul, hγ.ne'])
  have hV : V * (γ • (1 : Matrix (Fin k) (Fin k) ℝ)) * Vᵀ = γ • (V * Vᵀ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  simpa only [hV, hQinv, inv_one, Matrix.one_mul, Matrix.mul_one] using hW

/-- Woodbury quadratic-form identity (`\eqref{eq:fullsparsereg}`): for `0 < γ`,
`yᵀ (I_N + γ V Vᵀ)⁻¹ y = yᵀ y - (Vᵀ y)ᵀ (γ⁻¹ I_k + Vᵀ V)⁻¹ (Vᵀ y)`. -/
theorem sparse_reg_quadratic_form_woodbury {N k : ℕ} (V : Matrix (Fin N) (Fin k) ℝ)
    (y : Fin N → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    y ⬝ᵥ (((1 : Matrix (Fin N) (Fin N) ℝ) + γ • (V * Vᵀ))⁻¹ *ᵥ y) =
      y ⬝ᵥ y -
        (Vᵀ *ᵥ y) ⬝ᵥ ((γ⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) + Vᵀ * V)⁻¹ *ᵥ (Vᵀ *ᵥ y)) := by
  rw [sparse_reg_woodbury_identity V hγ, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Binary `k`-sparse support set `𝒵 = {z ∈ {0, 1}^p | ∑ i, z i = k}` (`\eqref{eq:sparse_reg}`). -/
def sparseRegZ (p k : ℕ) : Finset (Fin p → ℤ) :=
  (Fintype.piFinset fun _ : Fin p ↦ ({0, 1} : Finset ℤ)).filter
    fun z ↦ ∑ i : Fin p, z i = (k : ℤ)

/-- Definitional unfolding of `sparseRegZ`. -/
lemma sparseRegZ_def (p k : ℕ) :
    sparseRegZ p k = (Fintype.piFinset fun _ : Fin p ↦ ({0, 1} : Finset ℤ)).filter
      fun z ↦ ∑ i : Fin p, z i = (k : ℤ) := by rfl

@[simp, grind =]
lemma mem_sparseRegZ_iff {p k : ℕ} {z : Fin p → ℤ} :
    z ∈ sparseRegZ p k ↔ (∀ i : Fin p, z i = 0 ∨ z i = 1) ∧ ∑ i : Fin p, z i = (k : ℤ) := by
  simp [sparseRegZ_def, Fintype.mem_piFinset]

/-- Nonemptiness of `sparseRegZ p k` whenever `k ≤ p`. -/
lemma nonempty_sparseRegZ {p k : ℕ} (hk : k ≤ p) : (sparseRegZ p k).Nonempty := by
  obtain ⟨S, _, hScard⟩ := Finset.exists_superset_card_eq (s := (∅ : Finset (Fin p)))
    (by simp) (by simpa using hk)
  exact ⟨fun i ↦ if i ∈ S then 1 else 0,
    mem_sparseRegZ_iff.mpr ⟨fun i ↦ by split_ifs <;> simp, by simp [hScard]⟩⟩

/-- Regularized sparse-regression Gram matrix `I_N + γ ∑ i, z_i X_i X_iᵀ`
(`\eqref{eq:sparse_reg}`). -/
noncomputable def sparseRegGram {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (γ : ℝ)
    (z : Fin p → ℤ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) +
    γ • ∑ i : Fin p, (z i : ℝ) • Matrix.vecMulVec (fun r ↦ X r i) (fun r ↦ X r i)

/-- Definitional unfolding of `sparseRegGram`. -/
lemma sparseRegGram_def {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (γ : ℝ) (z : Fin p → ℤ) :
    sparseRegGram X γ z = (1 : Matrix (Fin N) (Fin N) ℝ) +
      γ • ∑ i : Fin p, (z i : ℝ) • Matrix.vecMulVec (fun r ↦ X r i) (fun r ↦ X r i) := by rfl

/-- Dual sparse-regression objective `(1 / N) yᵀ (I_N + γ ∑ i, z_i X_i X_iᵀ)⁻¹ y`
(`\eqref{eq:sparse_reg}`). -/
noncomputable def sparseRegDualObj {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (γ : ℝ) (z : Fin p → ℤ) : ℝ :=
  (N : ℝ)⁻¹ * (y ⬝ᵥ ((sparseRegGram X γ z)⁻¹ *ᵥ y))

/-- Definitional unfolding of `sparseRegDualObj`. -/
lemma sparseRegDualObj_def {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (γ : ℝ) (z : Fin p → ℤ) :
    sparseRegDualObj X y γ z = (N : ℝ)⁻¹ * (y ⬝ᵥ ((sparseRegGram X γ z)⁻¹ *ᵥ y)) := by rfl

/-- Primal sparse-regression objective `(1 / N) (‖y - X β‖₂² + γ⁻¹ ‖β‖₂²)`
(`\eqref{eq:sparse_reg_orig}`). -/
noncomputable def sparseRegPrimalObj {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (γ : ℝ) (β : Fin p → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ((y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β) + γ⁻¹ * (β ⬝ᵥ β))

/-- Definitional unfolding of `sparseRegPrimalObj`. -/
lemma sparseRegPrimalObj_def {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (γ : ℝ) (β : Fin p → ℝ) :
    sparseRegPrimalObj X y γ β =
      (N : ℝ)⁻¹ * ((y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β) + γ⁻¹ * (β ⬝ᵥ β)) := by rfl

private lemma dotProduct_sub_eq_ridgeObj_mul_two {N k : ℕ} (V : Matrix (Fin N) (Fin k) ℝ)
    (y : Fin N → ℝ) (γ : ℝ) (α : Fin k → ℝ) :
    (y - V *ᵥ α) ⬝ᵥ (y - V *ᵥ α) + γ⁻¹ * (α ⬝ᵥ α) = 2 * Matrix.ridgeObj V y γ⁻¹ α := by
  rw [Matrix.ridgeObj_def, show y - V *ᵥ α = -(V *ᵥ α - y) by abel,
    neg_dotProduct, dotProduct_neg, neg_neg]
  ring

/-- Variational primal-dual identity for ridge regression via `Matrix.isMinOn_ridgeObj`:
for `0 < γ`, `yᵀ (I_N + γ V Vᵀ)⁻¹ y` equals the global minimum of `‖y - V α‖₂² + γ⁻¹ ‖α‖₂²`,
attained at `(Matrix.ridgeGram V γ⁻¹)⁻¹ *ᵥ (Vᵀ *ᵥ y)`. -/
theorem ridge_dual_primal_eq {N k : ℕ} (V : Matrix (Fin N) (Fin k) ℝ) (y : Fin N → ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    let αStar := (Matrix.ridgeGram V γ⁻¹)⁻¹ *ᵥ (Vᵀ *ᵥ y)
    y ⬝ᵥ (((1 : Matrix (Fin N) (Fin N) ℝ) + γ • (V * Vᵀ))⁻¹ *ᵥ y) =
        (y - V *ᵥ αStar) ⬝ᵥ (y - V *ᵥ αStar) + γ⁻¹ * (αStar ⬝ᵥ αStar) ∧
      IsMinOn (fun α ↦ (y - V *ᵥ α) ⬝ᵥ (y - V *ᵥ α) + γ⁻¹ * (α ⬝ᵥ α)) Set.univ αStar := by
  intro αStar
  have hlam : 0 < γ⁻¹ := inv_pos.mpr hγ
  have hGα : Matrix.ridgeGram V γ⁻¹ *ᵥ αStar = Vᵀ *ᵥ y := by
    dsimp only [αStar]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.posDef_ridgeGram V hlam).isUnit),
      Matrix.one_mulVec]
  refine ⟨?_, fun α _ ↦ ?_⟩
  · rw [sparse_reg_quadratic_form_woodbury V y hγ, add_comm (γ⁻¹ • 1) (Vᵀ * V),
      ← Matrix.ridgeGram_def]
    have h1 : y ⬝ᵥ (V *ᵥ αStar) = (Vᵀ *ᵥ y) ⬝ᵥ αStar := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have h2 : (V *ᵥ αStar) ⬝ᵥ y = (Vᵀ *ᵥ y) ⬝ᵥ αStar := (dotProduct_comm _ _).trans h1
    have h3 : (V *ᵥ αStar) ⬝ᵥ (V *ᵥ αStar) + γ⁻¹ * (αStar ⬝ᵥ αStar) = (Vᵀ *ᵥ y) ⬝ᵥ αStar := by
      rw [← Matrix.dotProduct_transpose_mulVec V αStar (V *ᵥ αStar), Matrix.mulVec_mulVec,
        ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add,
        show (Vᵀ * V) *ᵥ αStar + γ⁻¹ • αStar = Matrix.ridgeGram V γ⁻¹ *ᵥ αStar by
          rw [Matrix.ridgeGram_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            add_comm],
        hGα, dotProduct_comm]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h1, h2]; linarith
  · change (y - V *ᵥ αStar) ⬝ᵥ (y - V *ᵥ αStar) + γ⁻¹ * (αStar ⬝ᵥ αStar) ≤
      (y - V *ᵥ α) ⬝ᵥ (y - V *ᵥ α) + γ⁻¹ * (α ⬝ᵥ α)
    rw [dotProduct_sub_eq_ridgeObj_mul_two, dotProduct_sub_eq_ridgeObj_mul_two]
    exact mul_le_mul_of_nonneg_left (Matrix.isMinOn_ridgeObj V y hlam trivial) (by norm_num)

private noncomputable def subCols {N p k : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) {S : Finset (Fin p)}
    (e : Fin k ≃ S) : Matrix (Fin N) (Fin k) ℝ := fun r j ↦ X r (e j).1

private lemma sparseRegGram_eq_subCols {N p k : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (γ : ℝ)
    {z : Fin p → ℤ} (hz : ∀ i, z i = 0 ∨ z i = 1)
    {S : Finset (Fin p)} (hS : S = Finset.univ.filter fun i ↦ z i = 1) (e : Fin k ≃ S) :
    sparseRegGram X γ z =
      (1 : Matrix (Fin N) (Fin N) ℝ) + γ • (subCols X e * (subCols X e)ᵀ) := by
  rw [sparseRegGram_def]; congr 2
  have hmul : subCols X e * (subCols X e)ᵀ =
      ∑ j : Fin k, Matrix.vecMulVec (fun r ↦ X r (e j).1) (fun r ↦ X r (e j).1) := by
    ext r s; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, subCols]
  rw [hmul, Equiv.sum_comp e fun s : S ↦ Matrix.vecMulVec (fun r ↦ X r s.1) (fun r ↦ X r s.1),
    Finset.sum_coe_sort S fun i ↦ Matrix.vecMulVec (fun r ↦ X r i) (fun r ↦ X r i), hS,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by rcases hz i with hi | hi <;> simp [hi]

private lemma card_support_eq_of_mem_sparseRegZ {p k : ℕ} {z : Fin p → ℤ}
    (hz : z ∈ sparseRegZ p k) : (Finset.univ.filter fun i : Fin p ↦ z i = 1).card = k := by
  rw [mem_sparseRegZ_iff] at hz
  have hsum : ∑ i : Fin p, z i = ∑ i : Fin p, if z i = 1 then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rcases hz.1 i with hi | hi <;> simp [hi]
  rw [hsum, Finset.sum_boole] at hz; omega

private lemma subCols_mulVec_and_dot {N p k : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    {S : Finset (Fin p)} (e : Fin k ≃ S) {β : Fin p → ℝ} (hsupp : ∀ i, i ∉ S → β i = 0) :
    X *ᵥ β = subCols X e *ᵥ (fun j ↦ β (e j).1) ∧
      β ⬝ᵥ β = (fun j ↦ β (e j).1) ⬝ᵥ (fun j ↦ β (e j).1) := by
  have hsum_eq : ∀ f : Fin p → ℝ, (∀ i, i ∉ S → f i = 0) →
      ∑ i : Fin p, f i = ∑ j : Fin k, f (e j).1 := fun f hf ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ hf i hi),
      ← Finset.sum_coe_sort S f, Equiv.sum_comp e fun s : S ↦ f s.1]
  refine ⟨funext fun r ↦ ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, subCols]
    exact hsum_eq (fun i ↦ X r i * β i) fun i hi ↦ by simp [hsupp i hi]
  · simp only [dotProduct]; exact hsum_eq (fun i ↦ β i * β i) fun i hi ↦ by simp [hsupp i hi]

/-- **Exact equivalence between `‖β‖₀ ≤ k` primal (`\eqref{eq:sparse_reg_orig}`) and
`z ∈ sparseRegZ p k` dual (`\eqref{eq:sparse_reg}`)** for `0 < N`, `0 < γ`, and `k ≤ p`. -/
theorem sparse_reg_ridge_reformulation {N p k : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (y : Fin N → ℝ) {γ : ℝ} (hN : 0 < N) (hγ : 0 < γ) (hk : k ≤ p) :
    let P : Set (Fin p → ℝ) := {β | (Finset.univ.filter fun i ↦ β i ≠ 0).card ≤ k}
    sInf (sparseRegPrimalObj X y γ '' P) =
        sInf (sparseRegDualObj X y γ '' (sparseRegZ p k : Set (Fin p → ℤ))) ∧
      (∀ β ∈ P, ∃ z ∈ sparseRegZ p k, sparseRegDualObj X y γ z ≤ sparseRegPrimalObj X y γ β) ∧
      (∀ z ∈ sparseRegZ p k, ∃ β ∈ P, sparseRegPrimalObj X y γ β = sparseRegDualObj X y γ z) ∧
      (∃ zStar ∈ sparseRegZ p k, ∃ βStar ∈ P,
        IsMinOn (sparseRegDualObj X y γ) (sparseRegZ p k) zStar ∧
        IsMinOn (sparseRegPrimalObj X y γ) P βStar ∧
        sparseRegPrimalObj X y γ βStar = sparseRegDualObj X y γ zStar) := by
  classical
  intro P
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  have hP_to_D : ∀ β ∈ P, ∃ z ∈ sparseRegZ p k,
      sparseRegDualObj X y γ z ≤ sparseRegPrimalObj X y γ β := by
    intro β hβ
    obtain ⟨S, hsupp_S, hScard⟩ :=
      Finset.exists_superset_card_eq hβ (by simpa using hk : k ≤ Fintype.card (Fin p))
    let z : Fin p → ℤ := fun i ↦ if i ∈ S then 1 else 0
    have hz_mem : z ∈ sparseRegZ p k := mem_sparseRegZ_iff.mpr
      ⟨fun i ↦ by dsimp only [z]; split_ifs <;> simp, by simp [z, hScard]⟩
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    have hGram := sparseRegGram_eq_subCols X γ (mem_sparseRegZ_iff.mp hz_mem).1
      (by ext i; simp [z]) e
    obtain ⟨hXv, hbb⟩ := subCols_mulVec_and_dot X e fun i hi ↦ by
      by_contra hne; exact hi (hsupp_S (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
    have hridge := ridge_dual_primal_eq (subCols X e) y hγ
    refine ⟨z, hz_mem, ?_⟩
    rw [sparseRegDualObj_def, sparseRegPrimalObj_def, hGram, hXv, hbb]
    exact mul_le_mul_of_nonneg_left (hridge.1 ▸ hridge.2 (Set.mem_univ _)) hNpos.le
  have hD_to_P : ∀ z ∈ sparseRegZ p k, ∃ β ∈ P,
      sparseRegPrimalObj X y γ β = sparseRegDualObj X y γ z := by
    intro z hz
    set S := Finset.univ.filter fun i : Fin p ↦ z i = 1
    have hScard : S.card = k := card_support_eq_of_mem_sparseRegZ hz
    let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    have hGram := sparseRegGram_eq_subCols X γ (mem_sparseRegZ_iff.mp hz).1 rfl e
    let αStar := (Matrix.ridgeGram (subCols X e) γ⁻¹)⁻¹ *ᵥ ((subCols X e)ᵀ *ᵥ y)
    let β : Fin p → ℝ := fun i ↦ if hi : i ∈ S then αStar (e.symm ⟨i, hi⟩) else 0
    have hβ_mem : β ∈ P := (Finset.card_le_card fun i hi ↦ by
      by_contra hiS; exact (Finset.mem_filter.mp hi).2 (by simp [β, hiS])).trans_eq hScard
    obtain ⟨hXv, hbb⟩ := subCols_mulVec_and_dot X e (β := β) fun i hi ↦ by
      dsimp only [β]; split_ifs; rfl
    have hα_eq : (fun j ↦ β (e j).1) = αStar := funext fun j ↦ by simp [β, (e j).2]
    refine ⟨β, hβ_mem, ?_⟩
    rw [sparseRegPrimalObj_def, sparseRegDualObj_def, hGram, hXv, hbb, hα_eq,
      ← (ridge_dual_primal_eq (subCols X e) y hγ).1]
  have hP_nonneg : ∀ β : Fin p → ℝ, 0 ≤ sparseRegPrimalObj X y γ β := fun β ↦ by
    rw [sparseRegPrimalObj_def]
    exact mul_nonneg hNpos.le (add_nonneg (dotProduct_self_star_nonneg _)
      (mul_nonneg (inv_pos.mpr hγ).le (dotProduct_self_star_nonneg _)))
  obtain ⟨z₀, hz₀⟩ := nonempty_sparseRegZ hk
  have hP_bdd : BddBelow (sparseRegPrimalObj X y γ '' P) :=
    ⟨0, by rintro _ ⟨β, _, rfl⟩; exact hP_nonneg β⟩
  have hD_bdd : BddBelow (sparseRegDualObj X y γ '' (sparseRegZ p k : Set (Fin p → ℤ))) :=
    ⟨0, by rintro _ ⟨z, hz, rfl⟩; obtain ⟨β, _, heq⟩ := hD_to_P z hz; exact heq ▸ hP_nonneg β⟩
  have hInf : sInf (sparseRegPrimalObj X y γ '' P) =
      sInf (sparseRegDualObj X y γ '' (sparseRegZ p k : Set (Fin p → ℤ))) := le_antisymm
    (le_csInf ⟨_, z₀, hz₀, rfl⟩ fun _ ⟨z, hz, h⟩ ↦
      h ▸ let ⟨β, hβ, heq⟩ := hD_to_P z hz; heq ▸ csInf_le hP_bdd ⟨β, hβ, rfl⟩)
    (le_csInf ⟨_, 0, by simp [P], rfl⟩ fun _ ⟨β, hβ, h⟩ ↦
      h ▸ let ⟨z, hz, hle⟩ := hP_to_D β hβ; (csInf_le hD_bdd ⟨z, hz, rfl⟩).trans hle)
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ :=
    Finset.exists_min_image (sparseRegZ p k) (sparseRegDualObj X y γ) ⟨z₀, hz₀⟩
  obtain ⟨βStar, hβStar_mem, hβStar_eq⟩ := hD_to_P zStar hzStar_mem
  refine ⟨hInf, hP_to_D, hD_to_P, ⟨zStar, hzStar_mem, βStar, hβStar_mem, hzStar_min,
    fun β hβ ↦ ?_, hβStar_eq⟩⟩
  obtain ⟨z, hz, hle⟩ := hP_to_D β hβ; exact hβStar_eq.symm ▸ (hzStar_min z hz).trans hle

/-- Real-relaxed regularized sparse-regression Gram matrix `I_N + γ ∑ i, z_i X_i X_iᵀ`
(`\eqref{eq:sparse_reg}`). -/
noncomputable def sparseRegGramReal {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (γ : ℝ)
    (z : Fin p → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + γ • ∑ i : Fin p, z i • Matrix.vecMulVec (fun r ↦ X r i) (fun r ↦ X r i)

/-- Definitional unfolding of `sparseRegGramReal`. -/
lemma sparseRegGramReal_def {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (γ : ℝ) (z : Fin p → ℝ) :
    sparseRegGramReal X γ z =
      1 + γ • ∑ i : Fin p, z i • Matrix.vecMulVec (fun r ↦ X r i) (fun r ↦ X r i) := by rfl

/-- Real-relaxed dual sparse-regression objective
`(1 / N) yᵀ (I_N + γ ∑ i, z_i X_i X_iᵀ)⁻¹ y` (`\eqref{eq:sparse_reg}`). -/
noncomputable def sparseRegDualObjReal {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (γ : ℝ) (z : Fin p → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * (y ⬝ᵥ ((sparseRegGramReal X γ z)⁻¹ *ᵥ y))

/-- Definitional unfolding of `sparseRegDualObjReal`. -/
lemma sparseRegDualObjReal_def {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (γ : ℝ) (z : Fin p → ℝ) :
    sparseRegDualObjReal X y γ z =
      (N : ℝ)⁻¹ * (y ⬝ᵥ ((sparseRegGramReal X γ z)⁻¹ *ᵥ y)) := by rfl

/-- The discrete dual objective `sparseRegDualObj` agrees with its real relaxation
`sparseRegDualObjReal` on integer vectors `z : Fin p → ℤ`. -/
theorem sparseRegDualObj_real {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (γ : ℝ) (z : Fin p → ℤ) :
    sparseRegDualObj X y γ z = sparseRegDualObjReal X y γ (fun i ↦ (z i : ℝ)) := by rfl

/-- For `0 ≤ γ` and `z ≥ 0` entrywise, `sparseRegGramReal X γ z` is positive definite. -/
theorem sparseRegGramReal_posDef {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {z : Fin p → ℝ} (hz : ∀ i, 0 ≤ z i) : (sparseRegGramReal X γ z).PosDef := by
  rw [sparseRegGramReal_def]
  refine Matrix.PosDef.one.add_posSemidef <|
    (Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_).smul hγ
  simpa only [Pi.star_def, star_trivial] using
    (Matrix.posSemidef_vecMulVec_self_star (fun r ↦ X r i)).smul (hz i)

private lemma posDef_quad_variational_le {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    (y w : Fin N → ℝ) : 2 * (y ⬝ᵥ w) - w ⬝ᵥ (G *ᵥ w) ≤ y ⬝ᵥ (G⁻¹ *ᵥ y) := by
  let u : Fin N → ℝ := G⁻¹ *ᵥ y
  have hGu : G *ᵥ u = y := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit), Matrix.one_mulVec]
  have hsymm : u ⬝ᵥ (G *ᵥ w) = y ⬝ᵥ w := by
    have hGt : Gᵀ = G := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGt, hGu]
  have hnn : 0 ≤ (w - u) ⬝ᵥ (G *ᵥ (w - u)) := by
    simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg (w - u)
  rw [Matrix.mulVec_sub, hGu, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm,
    dotProduct_comm w y, dotProduct_comm u y] at hnn
  linarith

private lemma posDef_quad_variational_eq {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef)
    (y : Fin N → ℝ) :
    let w : Fin N → ℝ := G⁻¹ *ᵥ y
    y ⬝ᵥ (G⁻¹ *ᵥ y) = 2 * (y ⬝ᵥ w) - w ⬝ᵥ (G *ᵥ w) := by
  intro w
  have hGw : G *ᵥ w = y := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit), Matrix.one_mulVec]
  rw [hGw, dotProduct_comm w y]; ring

private lemma sparseRegGramReal_add_smul {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (γ : ℝ)
    (z₁ z₂ : Fin p → ℝ) {a b : ℝ} (hab : a + b = 1) :
    sparseRegGramReal X γ (a • z₁ + b • z₂) =
      a • sparseRegGramReal X γ z₁ + b • sparseRegGramReal X γ z₂ := by
  rw [sparseRegGramReal_def, sparseRegGramReal_def, sparseRegGramReal_def]
  ext r s
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin p, (a * z₁ i + b * z₂ i) * (X r i * X s i) =
      a * ∑ i : Fin p, z₁ i * (X r i * X s i) + b * ∑ i : Fin p, z₂ i * (X r i * X s i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; split_ifs <;> [linear_combination -hab; ring]

/-- **Convexity of the real-relaxed dual sparse-regression objective** (`\eqref{eq:sparse_reg}`)
on the nonnegative orthant `{z : Fin p → ℝ | ∀ i, 0 ≤ z i}` for `0 < N` and `0 ≤ γ`.
(`Stochastic_Cutting_Planes.tex:317` claims global convexity, whereas `I_N + γ ∑ z_i X_i X_iᵀ`
can become singular for negative `z_i`.) -/
theorem sparseRegDualObj_convexOn_nonneg {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (y : Fin N → ℝ) {γ : ℝ} (hN : 0 < N) (hγ : 0 ≤ γ) :
    ConvexOn ℝ {z : Fin p → ℝ | ∀ i, 0 ≤ z i} (sparseRegDualObjReal X y γ) := by
  refine ⟨fun z₁ hz₁ z₂ hz₂ a b ha hb _ i ↦ add_nonneg (mul_nonneg ha (hz₁ i))
      (mul_nonneg hb (hz₂ i)), fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  have hNpos : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_pos.mpr hN).le
  let z : Fin p → ℝ := a • z₁ + b • z₂
  have hG₁ : (sparseRegGramReal X γ z₁).PosDef := sparseRegGramReal_posDef X hγ hz₁
  have hG₂ : (sparseRegGramReal X γ z₂).PosDef := sparseRegGramReal_posDef X hγ hz₂
  have hG : (sparseRegGramReal X γ z).PosDef := sparseRegGramReal_posDef X hγ fun i ↦
    add_nonneg (mul_nonneg ha (hz₁ i)) (mul_nonneg hb (hz₂ i))
  let w : Fin N → ℝ := (sparseRegGramReal X γ z)⁻¹ *ᵥ y
  have heq := posDef_quad_variational_eq hG y
  have hmul : w ⬝ᵥ (sparseRegGramReal X γ z *ᵥ w) =
      a * (w ⬝ᵥ (sparseRegGramReal X γ z₁ *ᵥ w)) +
        b * (w ⬝ᵥ (sparseRegGramReal X γ z₂ *ᵥ w)) := by
    rw [sparseRegGramReal_add_smul X γ z₁ z₂ hab, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (posDef_quad_variational_le hG₁ y w) ha
  have h2 := mul_le_mul_of_nonneg_left (posDef_quad_variational_le hG₂ y w) hb
  have hcomb : y ⬝ᵥ ((sparseRegGramReal X γ z)⁻¹ *ᵥ y) ≤
      a * (y ⬝ᵥ ((sparseRegGramReal X γ z₁)⁻¹ *ᵥ y)) +
        b * (y ⬝ᵥ ((sparseRegGramReal X γ z₂)⁻¹ *ᵥ y)) := by
    rw [heq, hmul]
    linarith [show a * (2 * (y ⬝ᵥ w)) + b * (2 * (y ⬝ᵥ w)) = 2 * (y ⬝ᵥ w) by
      rw [← add_mul, hab, one_mul]]
  rw [sparseRegDualObjReal_def, sparseRegDualObjReal_def, sparseRegDualObjReal_def]
  have hscaled := mul_le_mul_of_nonneg_left hcomb hNpos
  change (N : ℝ)⁻¹ * (y ⬝ᵥ ((sparseRegGramReal X γ z)⁻¹ *ᵥ y)) ≤
    a * ((N : ℝ)⁻¹ * (y ⬝ᵥ ((sparseRegGramReal X γ z₁)⁻¹ *ᵥ y))) +
      b * ((N : ℝ)⁻¹ * (y ⬝ᵥ ((sparseRegGramReal X γ z₂)⁻¹ *ᵥ y)))
  linarith

/-- **Counterexample to global convexity of `\eqref{eq:sparse_reg}` outside the nonnegative
orthant**: for `N = 1, p = 1, γ = 1, X = 1, y = 1`, `sparseRegGramReal X 1 (fun _ ↦ -1) = 0`
is singular (non-invertible), and `sparseRegDualObjReal X y 1` fails Jensen's midpoint
inequality on nonsingular negative `z₀ = fun _ ↦ -3 / 2` and `z₁ = 0`. -/
theorem not_sparseRegDualObj_convexOn_univ :
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : Fin 1 → ℝ := fun _ ↦ 1
    ¬ IsUnit (sparseRegGramReal X 1 (fun _ ↦ -1)) ∧
      ¬ ConvexOn ℝ Set.univ (sparseRegDualObjReal X y 1) := by
  intro X y
  have hgram : ∀ t : ℝ, sparseRegGramReal X 1 (fun _ ↦ t) =
      (1 + t) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun t ↦ by
    rw [sparseRegGramReal_def]
    ext a b
    fin_cases a; fin_cases b
    simp [X, Matrix.vecMulVec_apply]
  refine ⟨?_, ?_⟩
  · rw [hgram (-1), show (1 + (-1 : ℝ)) = 0 by norm_num, zero_smul]
    exact not_isUnit_zero
  · intro hconv
    have heval : ∀ t : ℝ, 1 + t ≠ 0 →
        sparseRegDualObjReal X y 1 (fun _ ↦ t) = (1 + t)⁻¹ := fun t ht ↦ by
      rw [sparseRegDualObjReal_def, hgram t]
      have hinv : ((1 + t) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
          (1 + t)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, mul_inv_cancel₀ ht,
          one_smul]
      rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [y, dotProduct]
    let z₀ : Fin 1 → ℝ := fun _ ↦ -3 / 2
    let z₁ : Fin 1 → ℝ := fun _ ↦ 0
    have hj := hconv.2 (Set.mem_univ z₀) (Set.mem_univ z₁)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hmid : (1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • z₁ = fun _ ↦ (-3 / 4 : ℝ) := by
      ext i; simp [z₀, z₁]; ring
    rw [hmid, heval (-3 / 4) (by norm_num), heval (-3 / 2) (by norm_num),
      heval 0 (by norm_num)] at hj
    simp only [smul_eq_mul] at hj
    norm_num at hj

end SparseRegression

private lemma convexOn_of_subgradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (hg : ∀ u v : E, f u + ⟪g u, v - u⟫_ℝ ≤ f v) :
    ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  let w : E := a • u + b • v
  have h1 := mul_le_mul_of_nonneg_left (hg w u) ha
  have h2 := mul_le_mul_of_nonneg_left (hg w v) hb
  have hsum : a • (u - w) + b • (v - w) = 0 := by
    simp only [w, smul_sub, sub_add_sub_comm]
    rw [← add_smul, hab, one_smul, sub_self]
  have hinner : a * ⟪g w, u - w⟫_ℝ + b * ⟪g w, v - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hsum, inner_zero_right]
  have hfw : a * f w + b * f w = f w := by rw [← add_mul, hab, one_mul]
  change f w ≤ a * f u + b * f v
  linarith

/-! ### 2. Support Vector Machines (`eq:svm`) -/

section SupportVectorMachines

/-- Empirical hinge loss `R(θ) = N⁻¹ ∑ i, Optimization.hingeLoss (y_i * svmScore θ 0 x_i)`
(`\eqref{eq:svm}`), built directly on `Optimization.hingeLoss` and `Optimization.svmScore`. -/
noncomputable def svmHingeLoss {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : Fin N → E) (y : Fin N → ℝ) (θ : E) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, Optimization.hingeLoss (y i * Optimization.svmScore θ 0 (x i))

/-- Definitional unfolding of `svmHingeLoss`. -/
lemma svmHingeLoss_def {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Fin N → E) (y : Fin N → ℝ) (θ : E) :
    svmHingeLoss x y θ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, Optimization.hingeLoss (y i * Optimization.svmScore θ 0 (x i)) := by
  rfl

/-- Explicit `max` expansion `N⁻¹ ∑ i, max (1 - y_i ⟪θ, x_i⟫_ℝ) 0` of `svmHingeLoss`. -/
lemma svmHingeLoss_eq_max {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Fin N → E) (y : Fin N → ℝ) (θ : E) :
    svmHingeLoss x y θ = (N : ℝ)⁻¹ * ∑ i : Fin N, max (1 - y i * ⟪θ, x i⟫_ℝ) 0 := by
  simp only [svmHingeLoss_def, Optimization.hingeLoss_def, Optimization.svmScore_apply, add_zero,
    max_comm]

/-- `ℓ₂`-regularized binary SVM objective `(1 / 2) ‖θ‖² + C R(θ)` (`\eqref{eq:svm}`). -/
noncomputable def svmObj {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : ℝ) (x : Fin N → E) (y : Fin N → ℝ) (θ : E) : ℝ :=
  (1 / 2 : ℝ) * ‖θ‖ ^ 2 + C * svmHingeLoss x y θ

/-- Definitional unfolding of `svmObj`. -/
lemma svmObj_def {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : ℝ) (x : Fin N → E) (y : Fin N → ℝ) (θ : E) :
    svmObj C x y θ = (1 / 2 : ℝ) * ‖θ‖ ^ 2 + C * svmHingeLoss x y θ := by rfl

/-- Exact bridge relating `svmObj C x y θ` to the canonical zero-bias soft-margin primal objective
`Optimization.svmPrimalObj (C / N) x y (θ, 0)`. -/
theorem svmObj_eq_svmPrimalObj {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (C : ℝ) (x : Fin N → E) (y : Fin N → ℝ) (θ : E) :
    svmObj C x y θ = Optimization.svmPrimalObj (C / (N : ℝ)) x y (θ, 0) := by
  rw [svmObj_def, svmHingeLoss_def, Optimization.svmPrimalObj_pair]
  ring

/-- Valid active-margin subgradient `-N⁻¹ ∑ i, c_i y_i x_i` of `svmHingeLoss` at `θ`, where
`c_i = 1` if `y_i ⟪θ, x_i⟫_ℝ < 1` and `0` otherwise (fixing the `+` typo at line 464). -/
noncomputable def svmActiveSubgrad {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : Fin N → E) (y : Fin N → ℝ) (θ : E) : E :=
  -((N : ℝ)⁻¹ • ∑ i : Fin N, (if y i * ⟪θ, x i⟫_ℝ < 1 then (1 : ℝ) else 0) • (y i • x i))

/-- Definitional unfolding of `svmActiveSubgrad`. -/
lemma svmActiveSubgrad_def {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Fin N → E) (y : Fin N → ℝ) (θ : E) :
    svmActiveSubgrad x y θ =
      -((N : ℝ)⁻¹ • ∑ i : Fin N,
        (if y i * ⟪θ, x i⟫_ℝ < 1 then (1 : ℝ) else 0) • (y i • x i)) := by rfl

/-- Variational maximum reformulation of `svmHingeLoss`:
`R(θ) = max_{c ∈ {0, 1}^N} (N⁻¹ ∑ c_i - N⁻¹ ∑ c_i y_i ⟪θ, x_i⟫_ℝ)`. -/
theorem svm_hinge_max_eq {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Fin N → E) (y : Fin N → ℝ) (θ : E) :
    svmHingeLoss x y θ =
      (Fintype.piFinset fun _ : Fin N ↦ ({0, 1} : Finset ℤ)).sup'
        (Finset.Nonempty.piFinset_const ⟨0, by simp⟩)
        fun c ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (c i : ℝ) -
          (N : ℝ)⁻¹ * ∑ i : Fin N, (c i : ℝ) * y i * ⟪θ, x i⟫_ℝ := by
  let B := Fintype.piFinset fun _ : Fin N ↦ ({0, 1} : Finset ℤ)
  have hB : B.Nonempty := Finset.Nonempty.piFinset_const ⟨0, by simp⟩
  let cStar : Fin N → ℤ := fun i ↦ if y i * ⟪θ, x i⟫_ℝ < 1 then 1 else 0
  have hcStar : cStar ∈ B :=
    Fintype.mem_piFinset.mpr fun i ↦ by dsimp only [cStar]; split_ifs <;> simp
  have heval : ∀ c : Fin N → ℤ, (N : ℝ)⁻¹ * ∑ i : Fin N, (c i : ℝ) -
      (N : ℝ)⁻¹ * ∑ i : Fin N, (c i : ℝ) * y i * ⟪θ, x i⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (c i : ℝ) * (1 - y i * ⟪θ, x i⟫_ℝ) := fun c ↦ by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
  refine le_antisymm ?_ (Finset.sup'_le hB _ fun c hc ↦ ?_)
  · have hcStar_eq : svmHingeLoss x y θ = (N : ℝ)⁻¹ * ∑ i : Fin N, (cStar i : ℝ) -
        (N : ℝ)⁻¹ * ∑ i : Fin N, (cStar i : ℝ) * y i * ⟪θ, x i⟫_ℝ := by
      rw [heval, svmHingeLoss_eq_max]
      refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      dsimp only [cStar]
      split_ifs with hlt
      · simp [max_eq_left (sub_pos.mpr hlt).le]
      · simp [max_eq_right (sub_nonpos.mpr (not_lt.mp hlt))]
    rw [hcStar_eq]
    exact Finset.le_sup' (fun c ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (c i : ℝ) -
      (N : ℝ)⁻¹ * ∑ i : Fin N, (c i : ℝ) * y i * ⟪θ, x i⟫_ℝ) hcStar
  · rw [heval, svmHingeLoss_eq_max]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
    rcases Finset.mem_insert.mp (Fintype.mem_piFinset.mp hc i) with hi0 | hi1
    · simp [hi0]
    · simp [Finset.mem_singleton.mp hi1]

/-- **Subgradient validity for SVM hinge loss**: `svmActiveSubgrad x y θ` is a valid global
convex subgradient of `svmHingeLoss x y` at every `θ`. -/
theorem svm_hinge_subgradient_valid {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : Fin N → E) (y : Fin N → ℝ) (θ θ' : E) :
    svmHingeLoss x y θ + ⟪svmActiveSubgrad x y θ, θ' - θ⟫_ℝ ≤ svmHingeLoss x y θ' := by
  rw [svmHingeLoss_eq_max, svmHingeLoss_eq_max, svmActiveSubgrad_def]
  have hinner : ⟪-((N : ℝ)⁻¹ • ∑ i : Fin N,
      (if y i * ⟪θ, x i⟫_ℝ < 1 then (1 : ℝ) else 0) • (y i • x i)), θ' - θ⟫_ℝ =
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        -(if y i * ⟪θ, x i⟫_ℝ < 1 then (1 : ℝ) else 0) * (y i * ⟪θ' - θ, x i⟫_ℝ) := by
    rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real, sum_inner, ← neg_mul,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_comm (x i) (θ' - θ)]
    ring
  rw [hinner, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  split_ifs with hlt
  · rw [max_eq_left (sub_pos.mpr hlt).le, inner_sub_left,
      show (1 - y i * ⟪θ, x i⟫_ℝ) + -1 * (y i * (⟪θ', x i⟫_ℝ - ⟪θ, x i⟫_ℝ)) =
        1 - y i * ⟪θ', x i⟫_ℝ by ring]
    exact le_max_left _ _
  · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hlt))]; simp

/-- Global convexity of the SVM empirical hinge loss `svmHingeLoss x y` (`\eqref{eq:svm}`),
derived directly from `Optimization.convexOn_hingeLoss`. -/
theorem svmHingeLoss_convexOn {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : Fin N → E) (y : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (svmHingeLoss x y) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [svmHingeLoss_def, smul_eq_mul]
  rw [mul_left_comm a (N : ℝ)⁻¹, mul_left_comm b (N : ℝ)⁻¹, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hm : y i * Optimization.svmScore (a • θ₁ + b • θ₂) 0 (x i) =
      a • (y i * Optimization.svmScore θ₁ 0 (x i)) +
        b • (y i * Optimization.svmScore θ₂ 0 (x i)) := by
    simp only [Optimization.svmScore_apply, add_zero, inner_add_left, real_inner_smul_left,
      smul_eq_mul]
    ring
  rw [hm]
  simpa [smul_eq_mul] using
    Optimization.convexOn_hingeLoss.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Global convexity of the `ℓ₂`-regularized SVM objective `svmObj C x y` for `0 ≤ C`
(`\eqref{eq:svm}`), derived directly from `Optimization.convexOn_svmPrimalObj`. -/
theorem svmObj_convexOn {N : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} (hC : 0 ≤ C) (x : Fin N → E) (y : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (svmObj C x y) := by
  have hconv := Optimization.convexOn_svmPrimalObj (ι := Fin N)
    (div_nonneg hC (Nat.cast_nonneg N)) x y
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [svmObj_eq_svmPrimalObj]
  simpa [Prod.smul_mk, smul_eq_mul, mul_zero, add_zero] using
    hconv.2 (Set.mem_univ (θ₁, (0 : ℝ))) (Set.mem_univ (θ₂, (0 : ℝ))) ha hb hab

/-- **Refutation of the literal SVM subgradient sign (`Stochastic_Cutting_Planes.tex:464`)**:
`+N⁻¹ ∑ c_i y_i x_i` violates the convex subgradient inequality even on `N = 1`, `d = 1`. -/
theorem not_svm_hinge_subgradient_literal :
    ¬ ∀ (N d : ℕ), 0 < N → 0 < d →
      ∀ (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
        (θ θ' : EuclideanSpace ℝ (Fin d)),
        (∀ i, y i = 1 ∨ y i = -1) →
        let gLit : EuclideanSpace ℝ (Fin d) :=
          (N : ℝ)⁻¹ • ∑ i : Fin N,
            (if y i * ⟪θ, x i⟫_ℝ < 1 then (1 : ℝ) else 0) • (y i • x i)
        svmHingeLoss x y θ + ⟪gLit, θ' - θ⟫_ℝ ≤ svmHingeLoss x y θ' := by
  intro h
  let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
  let θ' : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hspec := h 1 1 Nat.one_pos Nat.one_pos x (fun _ ↦ 1) 0 θ' (fun _ ↦ Or.inl rfl)
  have h1 : ⟪(0 : EuclideanSpace ℝ (Fin 1)), x 0⟫_ℝ = 0 := inner_zero_left _
  have h2 : ⟪θ', x 0⟫_ℝ = 1 := by rw [PiLp.inner_apply]; simp [θ', x]
  have h3 : ⟪x 0, θ'⟫_ℝ = 1 := (real_inner_comm θ' (x 0)).trans h2
  dsimp only at hspec
  simp only [svmHingeLoss_eq_max, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, one_smul, sub_zero, h1, h2] at hspec
  split_ifs at hspec with h0
  · rw [one_smul, h3] at hspec; norm_num at hspec
  · norm_num at h0

end SupportVectorMachines

/-! ### 3. Static Stochastic Knapsack Problem (`eq:sskp`, `eq:reformobj`–`eq:reformcons`) -/

section SSKP

/-- Sample-average excess-resource penalty cost `C(z) = (c / N) ∑ j, max (⟪W j, z⟫_ℝ - q) 0`. -/
noncomputable def sskpCost {N k : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin k)) (q c : ℝ)
    (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (c / (N : ℝ)) * ∑ j : Fin N, max (⟪W j, z⟫_ℝ - q) 0

/-- Definitional unfolding of `sskpCost`. -/
lemma sskpCost_def {N k : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin k)) (q c : ℝ)
    (z : EuclideanSpace ℝ (Fin k)) :
    sskpCost W q c z = (c / (N : ℝ)) * ∑ j : Fin N, max (⟪W j, z⟫_ℝ - q) 0 := by rfl

/-- Subgradient `(c / N) ∑ j, 1{⟪W j, z⟫_ℝ - q ≥ 0} W j` of `sskpCost` on
`EuclideanSpace ℝ (Fin k)`. -/
noncomputable def sskpCostSubgrad {N k : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin k)) (q c : ℝ)
    (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  (c / (N : ℝ)) • ∑ j : Fin N, (if 0 ≤ ⟪W j, z⟫_ℝ - q then (1 : ℝ) else 0) • W j

/-- Definitional unfolding of `sskpCostSubgrad`. -/
lemma sskpCostSubgrad_def {N k : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin k)) (q c : ℝ)
    (z : EuclideanSpace ℝ (Fin k)) :
    sskpCostSubgrad W q c z =
      (c / (N : ℝ)) • ∑ j : Fin N, (if 0 ≤ ⟪W j, z⟫_ℝ - q then (1 : ℝ) else 0) • W j := by rfl

/-- Sample-average approximation objective of SSKP (`\eqref{eq:sskp}`). -/
noncomputable def sskpObj {N k : ℕ} (r : Fin k → ℝ) (W : Fin N → EuclideanSpace ℝ (Fin k))
    (q c : ℝ) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (∑ i : Fin k, r i * z i) - sskpCost W q c z

/-- Definitional unfolding of `sskpObj`. -/
lemma sskpObj_def {N k : ℕ} (r : Fin k → ℝ) (W : Fin N → EuclideanSpace ℝ (Fin k))
    (q c : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    sskpObj r W q c z = (∑ i : Fin k, r i * z i) - sskpCost W q c z := by rfl

/-- Linearized SSKP objective `\eqref{eq:reformobj}` with auxiliary variables `x : Fin N → ℝ`
(fixing the `z_j` typo in `Stochastic_Cutting_Planes.tex:516`). -/
noncomputable def sskpLinearObj {N k : ℕ} (r : Fin k → ℝ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin k, r i * z i) - (c / (N : ℝ)) * ∑ j : Fin N, x j

/-- Definitional unfolding of `sskpLinearObj`. -/
lemma sskpLinearObj_def {N k : ℕ} (r : Fin k → ℝ) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (x : Fin N → ℝ) :
    sskpLinearObj r c z x = (∑ i : Fin k, r i * z i) - (c / (N : ℝ)) * ∑ j : Fin N, x j := by
  rfl

/-- Feasibility predicate for linearized SSKP (`\eqref{eq:reformobj}`–`\eqref{eq:reformcons}`):
`z ∈ {0, 1}^k`, `0 ≤ x j`, and `⟪W j, z⟫_ℝ - q ≤ x j` for all `j : Fin N`. -/
def IsSSKPLinearFeasible {N k : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin k)) (q : ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (x : Fin N → ℝ) : Prop :=
  (∀ i : Fin k, z i = 0 ∨ z i = 1) ∧ (∀ j : Fin N, 0 ≤ x j ∧ ⟪W j, z⟫_ℝ - q ≤ x j)

/-- Definitional unfolding of `IsSSKPLinearFeasible`. -/
lemma isSSKPLinearFeasible_def {N k : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin k)) (q : ℝ)
    (z : EuclideanSpace ℝ (Fin k)) (x : Fin N → ℝ) :
    IsSSKPLinearFeasible W q z x = ((∀ i : Fin k, z i = 0 ∨ z i = 1) ∧
      (∀ j : Fin N, 0 ≤ x j ∧ ⟪W j, z⟫_ℝ - q ≤ x j)) := by rfl

@[simp, grind =]
lemma isSSKPLinearFeasible_iff {N k : ℕ} {W : Fin N → EuclideanSpace ℝ (Fin k)} {q : ℝ}
    {z : EuclideanSpace ℝ (Fin k)} {x : Fin N → ℝ} :
    IsSSKPLinearFeasible W q z x ↔
      (∀ i : Fin k, z i = 0 ∨ z i = 1) ∧ (∀ j : Fin N, 0 ≤ x j ∧ ⟪W j, z⟫_ℝ - q ≤ x j) := by rfl

/-- **Equivalence between SSKP (`\eqref{eq:sskp}`) and its linear reformulation
(`\eqref{eq:reformobj}`–`\eqref{eq:reformcons}`)** for `0 ≤ c`: exact supremum equality,
dominance, exact attainment, and maximizer correspondence. -/
theorem sskp_linear_reformulation_eq {N k : ℕ} (r : Fin k → ℝ)
    (W : Fin N → EuclideanSpace ℝ (Fin k)) (q : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    let ZBin : Set (EuclideanSpace ℝ (Fin k)) := {z | ∀ i : Fin k, z i = 0 ∨ z i = 1}
    let FSet : Set (EuclideanSpace ℝ (Fin k) × (Fin N → ℝ)) :=
      {p | IsSSKPLinearFeasible W q p.1 p.2}
    sSup ((fun p : EuclideanSpace ℝ (Fin k) × (Fin N → ℝ) ↦
        sskpLinearObj r c p.1 p.2) '' FSet) = sSup (sskpObj r W q c '' ZBin) ∧
      (∀ z x, IsSSKPLinearFeasible W q z x → sskpLinearObj r c z x ≤ sskpObj r W q c z) ∧
      (∀ z ∈ ZBin, ∃ x, IsSSKPLinearFeasible W q z x ∧
        sskpLinearObj r c z x = sskpObj r W q c z) ∧
      (∃ zStar ∈ ZBin, ∃ xStar, IsSSKPLinearFeasible W q zStar xStar ∧
        IsMaxOn (sskpObj r W q c) ZBin zStar ∧
        IsMaxOn (fun p ↦ sskpLinearObj r c p.1 p.2) FSet (zStar, xStar) ∧
        sskpLinearObj r c zStar xStar = sskpObj r W q c zStar) := by
  intro ZBin FSet
  have hdom : ∀ z x, IsSSKPLinearFeasible W q z x →
      sskpLinearObj r c z x ≤ sskpObj r W q c z := fun z x hfeas ↦ by
    rw [sskpLinearObj_def, sskpObj_def, sskpCost_def]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
      max_le (hfeas.2 j).2 (hfeas.2 j).1) (div_nonneg hc (Nat.cast_nonneg N))) _
  have hex : ∀ z ∈ ZBin, ∃ x, IsSSKPLinearFeasible W q z x ∧
      sskpLinearObj r c z x = sskpObj r W q c z := fun z hz ↦
    ⟨fun j ↦ max (⟪W j, z⟫_ℝ - q) 0,
      isSSKPLinearFeasible_iff.mpr ⟨hz, fun j ↦ ⟨le_max_right _ _, le_max_left _ _⟩⟩,
      by simp [sskpLinearObj_def, sskpObj_def, sskpCost_def]⟩
  let ZFin : Finset (EuclideanSpace ℝ (Fin k)) :=
    (Fintype.piFinset fun _ : Fin k ↦ ({0, 1} : Finset ℝ)).image (WithLp.toLp 2)
  have hZFin_eq : (ZFin : Set (EuclideanSpace ℝ (Fin k))) = ZBin := by
    ext z
    simp only [Finset.mem_coe, Finset.mem_image, ZFin, Fintype.mem_piFinset,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq, ZBin]
    exact ⟨fun ⟨w, hw, hwz⟩ i ↦ hwz ▸ hw i, fun hz ↦ ⟨fun i ↦ z i, hz, by ext i; rfl⟩⟩
  obtain ⟨zStar, hzStar_fin, hzStar_max⟩ := Finset.exists_max_image ZFin (sskpObj r W q c)
    ((Finset.Nonempty.piFinset_const ⟨0, by simp⟩).image (WithLp.toLp 2))
  have hzStar_mem : zStar ∈ ZBin := hZFin_eq ▸ hzStar_fin
  have hzStar_isMax : IsMaxOn (sskpObj r W q c) ZBin zStar := fun z hz ↦
    hzStar_max z (by rw [← Finset.mem_coe, hZFin_eq]; exact hz)
  obtain ⟨xStar, hxStar_feas, hxStar_eq⟩ := hex zStar hzStar_mem
  have hp_isMax : IsMaxOn (fun p ↦ sskpLinearObj r c p.1 p.2) FSet (zStar, xStar) :=
    fun ⟨z, x⟩ hzx ↦ (hdom z x hzx).trans ((hzStar_isMax hzx.1).trans_eq hxStar_eq.symm)
  have hZ_bdd : BddAbove (sskpObj r W q c '' ZBin) :=
    ⟨sskpObj r W q c zStar, by rintro _ ⟨z, hz, rfl⟩; exact hzStar_isMax hz⟩
  have hF_bdd : BddAbove ((fun p : EuclideanSpace ℝ (Fin k) × (Fin N → ℝ) ↦
      sskpLinearObj r c p.1 p.2) '' FSet) :=
    ⟨sskpLinearObj r c zStar xStar, by rintro _ ⟨⟨z, x⟩, hzx, rfl⟩; exact hp_isMax hzx⟩
  have hSup : sSup ((fun p : EuclideanSpace ℝ (Fin k) × (Fin N → ℝ) ↦
      sskpLinearObj r c p.1 p.2) '' FSet) = sSup (sskpObj r W q c '' ZBin) := le_antisymm
    (csSup_le ⟨_, (zStar, xStar), hxStar_feas, rfl⟩ fun _ ⟨⟨z, x⟩, hzx, h⟩ ↦
      h ▸ (hdom z x hzx).trans (le_csSup hZ_bdd ⟨z, hzx.1, rfl⟩))
    (csSup_le ⟨_, zStar, hzStar_mem, rfl⟩ fun _ ⟨z, hz, h⟩ ↦
      h ▸ let ⟨x, hzx, heq⟩ := hex z hz; heq ▸ le_csSup hF_bdd ⟨(z, x), hzx, rfl⟩)
  exact ⟨hSup, hdom, hex,
    ⟨zStar, hzStar_mem, xStar, hxStar_feas, hzStar_isMax, hp_isMax, hxStar_eq⟩⟩

/-- **Subgradient validity for the SSKP cost function**: for `0 ≤ c`, `sskpCostSubgrad W q c z`
is a valid global convex subgradient of `sskpCost W q c` on `EuclideanSpace ℝ (Fin k)`. -/
theorem sskp_cost_subgradient_valid {N k : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin k)) (q : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (z z' : EuclideanSpace ℝ (Fin k)) :
    sskpCost W q c z + ⟪sskpCostSubgrad W q c z, z' - z⟫_ℝ ≤ sskpCost W q c z' := by
  rw [sskpCost_def, sskpCost_def, sskpCostSubgrad_def]
  have hinner : ⟪(c / (N : ℝ)) • ∑ j : Fin N,
      (if 0 ≤ ⟪W j, z⟫_ℝ - q then (1 : ℝ) else 0) • W j, z' - z⟫_ℝ =
      (c / (N : ℝ)) * ∑ j : Fin N,
        (if 0 ≤ ⟪W j, z⟫_ℝ - q then (1 : ℝ) else 0) * ⟪W j, z' - z⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real, sum_inner]
    simp_rw [inner_smul_left, RCLike.conj_to_real]
  rw [hinner, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
    (div_nonneg hc (Nat.cast_nonneg N))
  split_ifs with hnn
  · rw [max_eq_left hnn, one_mul, inner_sub_right,
      show (⟪W j, z⟫_ℝ - q) + (⟪W j, z'⟫_ℝ - ⟪W j, z⟫_ℝ) = ⟪W j, z'⟫_ℝ - q by ring]
    exact le_max_left _ _
  · rw [max_eq_right (not_le.mp hnn).le, zero_mul, add_zero]; exact le_max_right _ _

/-- Global convexity of the SSKP excess-resource penalty cost `sskpCost W q c` for `0 ≤ c`
(`\eqref{eq:sskp}`). -/
theorem sskpCost_convexOn {N k : ℕ} (W : Fin N → EuclideanSpace ℝ (Fin k)) (q : ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (sskpCost W q c) :=
  convexOn_of_subgradient (sskpCost W q c) (sskpCostSubgrad W q c)
    (sskp_cost_subgradient_valid W q hc)

end SSKP

/-! ### 4. Sparse Regression `DataDrivenMINLO` and Disproof of Literal `lem:sparsereg` -/

section SparseRegRefutation

/-- Data-driven MINLO formulation (`DataDrivenMINLO p 0 N 0`) of sparse linear regression
(`\eqref{eq:sparse_reg}`, `\eqref{eq:fullsparsereg}`), with `Z = sparseRegZ p k` and `Θ = {0}`. -/
noncomputable def sparseRegMINLO {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (γ : ℝ) (k n : ℕ) : DataDrivenMINLO p 0 N 0 where
  Z := sparseRegZ p k
  Theta := {(0 : EuclideanSpace ℝ (Fin 0))}
  f := fun S u ↦
    let yS : S → ℝ := fun r ↦ y r.1
    let GramS : Matrix S S ℝ := (1 : Matrix S S ℝ) + γ • ∑ i : Fin p,
      u (Fin.castAdd 0 i) • Matrix.vecMulVec (fun r : S ↦ X r.1 i) (fun r : S ↦ X r.1 i)
    (S.card : ℝ)⁻¹ * (yS ⬝ᵥ (GramS⁻¹ *ᵥ yS))
  g := Fin.elim0
  n := n

/-- Definitional unfolding of `sparseRegMINLO`. -/
lemma sparseRegMINLO_def {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (γ : ℝ) (k n : ℕ) :
    sparseRegMINLO X y γ k n =
      { Z := sparseRegZ p k, Theta := {(0 : EuclideanSpace ℝ (Fin 0))}
        f := fun S u ↦
          let yS : S → ℝ := fun r ↦ y r.1
          let GramS : Matrix S S ℝ := (1 : Matrix S S ℝ) + γ • ∑ i : Fin p,
            u (Fin.castAdd 0 i) • Matrix.vecMulVec (fun r : S ↦ X r.1 i) (fun r : S ↦ X r.1 i)
          (S.card : ℝ)⁻¹ * (yS ⬝ᵥ (GramS⁻¹ *ᵥ yS))
        g := Fin.elim0, n := n } := by rfl

/-- Compactness assumption (`AssCompact`) holds trivially for `sparseRegMINLO` since `Θ = {0}`. -/
lemma sparseRegMINLO_assCompact {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (γ : ℝ) (k n : ℕ) : AssCompact (sparseRegMINLO X y γ k n) := by
  rw [assCompact_iff, sparseRegMINLO_def]; exact isCompact_singleton

/-- Full-data objective equivalence: `(sparseRegMINLO X y γ k n).f Finset.univ` equals
`sparseRegDualObj X y γ z`. -/
lemma sparseRegMINLO_f_univ {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ) (y : Fin N → ℝ)
    (γ : ℝ) (k n : ℕ) (z : Fin p → ℤ) (θ : EuclideanSpace ℝ (Fin 0)) :
    (sparseRegMINLO X y γ k n).f Finset.univ (joinState z θ) = sparseRegDualObj X y γ z := by
  classical
  rw [sparseRegMINLO_def, sparseRegDualObj_def]; dsimp only
  simp only [Finset.card_univ, Fintype.card_fin, joinState_castAdd]; congr 1
  let e : ↥(Finset.univ : Finset (Fin N)) ≃ Fin N :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hGram : (1 : Matrix (Finset.univ : Finset (Fin N)) (Finset.univ : Finset (Fin N)) ℝ) +
      γ • ∑ i : Fin p, (z i : ℝ) • Matrix.vecMulVec (fun r : Finset.univ ↦ X r.1 i)
        (fun r : Finset.univ ↦ X r.1 i) =
      Matrix.reindex e.symm e.symm (sparseRegGram X γ z) := by
    ext r s
    simp [sparseRegGram_def, Matrix.reindex_apply, Matrix.one_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, e]
  rw [hGram, Matrix.inv_reindex]
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, e]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Equiv.sum_comp e.symm]; rfl

private lemma sparseRegMINLO_zero_f {N p : ℕ} (y : Fin N → ℝ) (γ : ℝ) (k n : ℕ)
    (T : Finset (Fin N)) (u : EuclideanSpace ℝ (Fin (p + 0))) :
    (sparseRegMINLO (0 : Matrix (Fin N) (Fin p) ℝ) y γ k n).f T u =
      (T.card : ℝ)⁻¹ * ∑ r ∈ T, y r ^ 2 := by
  rw [sparseRegMINLO_def]; dsimp only
  have hzero : ∑ i : Fin p, u (Fin.castAdd 0 i) •
      Matrix.vecMulVec (fun r : T ↦ (0 : Matrix (Fin N) (Fin p) ℝ) r.1 i)
        (fun r : T ↦ (0 : Matrix (Fin N) (Fin p) ℝ) r.1 i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by ext r s; simp [Matrix.vecMulVec_apply]
  rw [hzero, smul_zero, add_zero, inv_one, Matrix.one_mulVec]; congr 1
  simp only [dotProduct, sq]; exact Finset.sum_coe_sort T (fun r ↦ y r * y r)

private lemma sparseRegMINLO_zero_fin2_props (c : ℝ) :
    let P := sparseRegMINLO (0 : Matrix (Fin 2) (Fin 1) ℝ) ![0, c] 1 1 1
    AssConvexity P ∧ AssCompact P ∧ P.Z.Nonempty ∧ P.Theta.Nonempty ∧
      (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ P.Z ∧ (0 : EuclideanSpace ℝ (Fin 0)) ∈ P.Theta ∧
      P.n = 1 := by
  intro P
  have hZ : P.Z = sparseRegZ 1 1 := by dsimp only [P]; rw [sparseRegMINLO_def]
  have hT : P.Theta = {(0 : EuclideanSpace ℝ (Fin 0))} := by
    dsimp only [P]; rw [sparseRegMINLO_def]
  have hconv : AssConvexity P := by
    rw [assConvexity_iff]
    have hf : P.f Finset.univ =
        fun _ ↦ ((Finset.univ : Finset (Fin 2)).card : ℝ)⁻¹ * ∑ r : Fin 2, ![0, c] r ^ 2 :=
      funext fun u ↦ sparseRegMINLO_zero_f ![0, c] 1 1 1 Finset.univ u
    rw [hf]; exact ⟨differentiable_const _, convexOn_const _ convex_univ, fun j ↦ j.elim0⟩
  exact ⟨hconv, sparseRegMINLO_assCompact _ _ 1 1 1,
    hZ ▸ nonempty_sparseRegZ (p := 1) (k := 1) le_rfl, ⟨0, hT ▸ Set.mem_singleton 0⟩,
    hZ ▸ mem_sparseRegZ_iff.mpr ⟨fun _ ↦ Or.inr rfl, by simp⟩, hT ▸ Set.mem_singleton 0,
    by dsimp only [P]; rw [sparseRegMINLO_def]⟩

private lemma sparseRegMINLO_zero_fin2_false {c ε B : ℝ} (hε : ε < 1) (hB : B < c ^ 2 / 2)
    (hprob : 1 - ε ≤ (uniformSubsetMeasure (Fin 2) 1).real
      {S | |(sparseRegMINLO (0 : Matrix (Fin 2) (Fin 1) ℝ) ![0, c] 1 1 1).f S
          (joinState (fun _ : Fin 1 ↦ (1 : ℤ)) 0) -
        (sparseRegMINLO (0 : Matrix (Fin 2) (Fin 1) ℝ) ![0, c] 1 1 1).f Finset.univ
          (joinState (fun _ : Fin 1 ↦ (1 : ℤ)) 0)| ≤ B}) : False := by
  let P := sparseRegMINLO (0 : Matrix (Fin 2) (Fin 1) ℝ) ![0, c] 1 1 1
  let z₀ : Fin 1 → ℤ := fun _ ↦ 1
  have hdiff : ∀ S ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1,
      |P.f S (joinState z₀ 0) - P.f Finset.univ (joinState z₀ 0)| = c ^ 2 / 2 := fun S hS ↦ by
    have hcard : S.card = 1 := (Finset.mem_powersetCard.mp hS).2
    have huniv : P.f Finset.univ (joinState z₀ 0) = c ^ 2 / 2 := by
      rw [sparseRegMINLO_zero_f, Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two]
      norm_num; ring
    rw [huniv, sparseRegMINLO_zero_f, hcard, Nat.cast_one, inv_one, one_mul]
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    fin_cases a
    · simp only [Finset.sum_singleton, Fin.zero_eta, Matrix.cons_val_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub, abs_neg]
      exact abs_of_nonneg (by positivity)
    · simp only [Finset.sum_singleton, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show c ^ 2 - c ^ 2 / 2 = c ^ 2 / 2 by ring]; exact abs_of_nonneg (by positivity)
  have hinter :
      {S | |P.f S (joinState z₀ 0) - P.f Finset.univ (joinState z₀ 0)| ≤ B} ∩
        ((Finset.univ : Finset (Fin 2)).powersetCard 1 : Set (Finset (Fin 2))) = ∅ := by
    ext S; simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hle hSn
    have := hdiff S hSn
    change |P.f S (joinState z₀ 0) - P.f Finset.univ (joinState z₀ 0)| ≤ B at hle
    linarith
  have hzero : (uniformSubsetMeasure (Fin 2) 1).real
      {S | |P.f S (joinState z₀ 0) - P.f Finset.univ (joinState z₀ 0)| ≤ B} = 0 := by
    rw [Measure.real_def, uniformSubsetMeasure_def,
      ← ProbabilityTheory.uniformOn_inter_self
        ((Finset.univ : Finset (Fin 2)).powersetCard 1).finite_toSet,
      Set.inter_comm, hinter, measure_empty, ENNReal.toReal_zero]
  rw [hzero] at hprob; linarith

/-- **Refutation of literal `\label{lem:sparsereg}`**: on `N = 2, p = 1, k = 1, n = 1, γ = 1`,
`X = 0, y = ![0, 1]`, all standing assumptions hold, yet `AssRandom P M M'` fails for every
`M M' : ℝ`. -/
theorem not_lem_sparsereg_literal :
    let P : DataDrivenMINLO 1 0 2 0 :=
      sparseRegMINLO (0 : Matrix (Fin 2) (Fin 1) ℝ) ![0, 1] 1 1 1
    AssConvexity P ∧ AssCompact P ∧ P.Z.Nonempty ∧ P.Theta.Nonempty ∧
      ∀ M M' : ℝ, ¬ AssRandom P M M' := by
  intro P
  obtain ⟨hc, hcp, hZ, hT, hz₀, hθ₀, hn⟩ := sparseRegMINLO_zero_fin2_props 1
  refine ⟨hc, hcp, hZ, hT, fun M M' hrand ↦ ?_⟩
  rw [assRandom_iff] at hrand
  let ε : ℝ := Real.exp (-(1 / (16 * (M ^ 2 + 1))))
  have hε1 : ε < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hbound : M * Real.sqrt (Real.log (1 / ε) / (P.n : ℝ)) < (1 : ℝ) ^ 2 / 2 := by
    rw [hn, Nat.cast_one, div_one, one_div, Real.log_inv, Real.log_exp, neg_neg]
    by_cases hM : M ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hM (Real.sqrt_nonneg _)).trans_lt (by norm_num)
    · have hsq : (M * Real.sqrt (1 / (16 * (M ^ 2 + 1)))) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_one_div, div_lt_iff₀ (by positivity)]
        nlinarith
      nlinarith [mul_nonneg (not_le.mp hM).le (Real.sqrt_nonneg (1 / (16 * (M ^ 2 + 1))))]
  have hprob := (hrand _ hz₀ 0 hθ₀ ε (Real.exp_pos _) hε1).1
  rw [hn] at hprob; exact sparseRegMINLO_zero_fin2_false hε1 hbound hprob

/-- **Refutation of uniform-in-`y` concentration for `\label{lem:sparsereg}`**: even under
`AssRandomRepaired`, no fixed `y`-independent constants `M, M'` work for all `y : Fin 2 → ℝ`. -/
theorem not_lem_sparsereg_unbounded_y (M M' : ℝ) :
    ∃ y : Fin 2 → ℝ,
      let P : DataDrivenMINLO 1 0 2 0 :=
        sparseRegMINLO (0 : Matrix (Fin 2) (Fin 1) ℝ) y 1 1 1
      AssConvexity P ∧ AssCompact P ∧ P.Z.Nonempty ∧ P.Theta.Nonempty ∧
        ¬ AssRandomRepaired P M M' := by
  let A : ℝ := |M| * Real.sqrt (Real.log 4) + 1
  let c : ℝ := 2 * A
  let P : DataDrivenMINLO 1 0 2 0 := sparseRegMINLO (0 : Matrix (Fin 2) (Fin 1) ℝ) ![0, c] 1 1 1
  obtain ⟨hc, hcp, hZ, hT, hz₀, hθ₀, hn⟩ := sparseRegMINLO_zero_fin2_props c
  refine ⟨![0, c], hc, hcp, hZ, hT, fun hrand ↦ ?_⟩
  rw [assRandomRepaired_iff] at hrand
  have hc_bound : M * Real.sqrt (Real.log (2 / (1 / 2 : ℝ)) / (P.n : ℝ)) < c ^ 2 / 2 := by
    rw [hn, Nat.cast_one, div_one, show (2 : ℝ) / (1 / 2 : ℝ) = 4 by norm_num]
    have hA : 1 ≤ A := by
      dsimp only [A]; linarith [mul_nonneg (abs_nonneg M) (Real.sqrt_nonneg (Real.log 4))]
    have hM_le : M * Real.sqrt (Real.log 4) < A := by
      dsimp only [A]
      linarith [mul_le_mul_of_nonneg_right (le_abs_self M) (Real.sqrt_nonneg (Real.log 4))]
    have hc2 : A ≤ c ^ 2 / 2 := by dsimp only [c]; nlinarith
    linarith
  have hprob := (hrand _ hz₀ 0 hθ₀ (1 / 2) (by norm_num) (by norm_num)).1
  rw [hn] at hprob; exact sparseRegMINLO_zero_fin2_false (by norm_num) hc_bound hprob

end SparseRegRefutation

end Papers.arxiv_2103_02506
