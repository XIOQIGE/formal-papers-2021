/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Anthony Man-Cho So,
   "Linear Convergence of a Proximal Alternating Minimization Method with Extrapolation for
   $\ell_1$-Norm Principal Component Analysis", arXiv:2107.07107,
   https://arxiv.org/abs/2107.07107. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Matrix.StiefelCanonicalGrad
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Optimization.VariationalAnalysis.NormalCone

/-!
# Definitions for L1-PCA, Its Two-Block Reformulation, and PAMe

This module formalizes the basic sets, sign multivalued map, objective functions, criticality
notions, and algorithm definitions for $\ell_1$-norm Principal Component Analysis
(`arXiv:2107.07107`, Sections 1–3).
-/

public section

noncomputable section

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace Papers.arxiv_2107_07107

/-! ### 1. Sign Matrices and the Binary Set $\mathcal{B}(n, K)$ -/

/-- The finite discrete set $\mathcal{B}(m, n)$ of real $m \times n$ matrices with entries in
$\{-1, 1\}$. -/
@[expose] def signMatrixSet (m n : Type*) : Set (Matrix m n ℝ) :=
  {P : Matrix m n ℝ | ∀ i j, P i j = 1 ∨ P i j = -1}

theorem signMatrixSet_def (m n : Type*) :
    signMatrixSet m n = {P : Matrix m n ℝ | ∀ i j, P i j = 1 ∨ P i j = -1} := rfl

@[simp]
theorem mem_signMatrixSet_iff {m n : Type*} {P : Matrix m n ℝ} :
    P ∈ signMatrixSet m n ↔ ∀ i j, P i j = 1 ∨ P i j = -1 := Iff.rfl

theorem signMatrixSet_nonempty (m n : Type*) : (signMatrixSet m n).Nonempty :=
  ⟨Matrix.of fun _ _ ↦ 1, fun _ _ ↦ Or.inl rfl⟩

theorem finite_signMatrixSet (m n : Type*) [Finite m] [Finite n] :
    (signMatrixSet m n).Finite := by
  have hsub : signMatrixSet m n ⊆
      Set.pi Set.univ fun _ : m ↦ Set.pi Set.univ fun _ : n ↦ ({1, -1} : Set ℝ) := by
    intro P hP i _ j _
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hP i j
  exact (Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦
    (Set.finite_singleton (-1 : ℝ)).insert (1 : ℝ)).subset hsub

theorem isCompact_signMatrixSet (m n : Type*) [Finite m] [Finite n] :
    IsCompact (signMatrixSet m n) :=
  (finite_signMatrixSet m n).isCompact

theorem isClosed_signMatrixSet (m n : Type*) [Finite m] [Finite n] :
    IsClosed (signMatrixSet m n) :=
  (isCompact_signMatrixSet m n).isClosed

theorem frobenius_norm_sq_of_mem_signMatrixSet {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m n ℝ} (hP : P ∈ signMatrixSet m n) :
    ‖P‖ ^ 2 = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) := by
  have hsq : ∀ i j, P i j ^ 2 = 1 := fun i j ↦ by
    rcases hP i j with h | h <;> simp [h]
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [← sq, hsq]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem norm_sub_ge_two_of_mem_signMatrixSet {m n : Type*} [Fintype m] [Fintype n]
    {P₁ P₂ : Matrix m n ℝ} (hP₁ : P₁ ∈ signMatrixSet m n) (hP₂ : P₂ ∈ signMatrixSet m n)
    (hne : P₁ ≠ P₂) : 2 ≤ ‖P₁ - P₂‖ := by
  have hex : ∃ i j, P₁ i j ≠ P₂ i j := by
    by_contra! hall
    exact hne (Matrix.ext fun i j ↦ hall i j)
  rcases hex with ⟨i, j, hij⟩
  have hdiff : 2 ≤ |P₁ i j - P₂ i j| := by
    rcases hP₁ i j with h1 | h1 <;> rcases hP₂ i j with h2 | h2 <;> simp_all <;> norm_num
  have hle : |P₁ i j - P₂ i j| ≤ ‖P₁ - P₂‖ := by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm (P₁ - P₂) i j
  exact hdiff.trans hle

theorem eq_of_mem_signMatrixSet_of_norm_sub_lt_two {m n : Type*} [Fintype m] [Fintype n]
    {P₁ P₂ : Matrix m n ℝ} (hP₁ : P₁ ∈ signMatrixSet m n) (hP₂ : P₂ ∈ signMatrixSet m n)
    (hlt : ‖P₁ - P₂‖ < 2) : P₁ = P₂ := by
  by_contra hne
  linarith [norm_sub_ge_two_of_mem_signMatrixSet hP₁ hP₂ hne]

theorem innerFrechetNormalCone_signMatrixSet {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m n ℝ} (hP : P ∈ signMatrixSet m n) :
    VariationalAnalysis.innerFrechetNormalCone (signMatrixSet m n) P = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true, VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
  refine ⟨hP, fun ε hε ↦ ⟨2, by norm_num, fun Q hQ hlt ↦ ?_⟩⟩
  have hPQ : Q = P := (eq_of_mem_signMatrixSet_of_norm_sub_lt_two hP hQ
    (by simpa [norm_sub_rev] using hlt)).symm
  subst hPQ
  simp

theorem innerLimitingNormalCone_signMatrixSet {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m n ℝ} (hP : P ∈ signMatrixSet m n) :
    VariationalAnalysis.innerLimitingNormalCone (signMatrixSet m n) P = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  rw [← innerFrechetNormalCone_signMatrixSet hP]
  exact VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _

theorem limitingNormalCone_signMatrixSet {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m n ℝ} (hP : P ∈ signMatrixSet m n) :
    VariationalAnalysis.limitingNormalCone (signMatrixSet m n) P = Set.univ := by
  ext ξ
  simp only [Set.mem_univ, iff_true]
  refine VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone _ _ ?_
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos]
  refine ⟨hP, fun ε hε ↦ ⟨2, by norm_num, fun Q hQ hlt ↦ ?_⟩⟩
  have hPQ : Q = P := (eq_of_mem_signMatrixSet_of_norm_sub_lt_two hP hQ
    (by simpa [norm_sub_rev] using hlt)).symm
  subst hPQ
  simp

/-- Scalar set-valued sign map used in the subdifferential of $x \mapsto -|x|$:
$\{a / |a|\}$ for $a \neq 0$, and $\{-1, 1\}$ for $a = 0$. -/
@[expose] def sgnScalar (a : ℝ) : Set ℝ :=
  if a = 0 then {-1, 1} else {a / |a|}

theorem sgnScalar_def (a : ℝ) :
    sgnScalar a = if a = 0 then {-1, 1} else {a / |a|} := rfl

@[simp]
theorem mem_sgnScalar_iff {a x : ℝ} :
    x ∈ sgnScalar a ↔ (a = 0 → x = -1 ∨ x = 1) ∧ (0 < a → x = 1) ∧ (a < 0 → x = -1) := by
  unfold sgnScalar
  by_cases ha : a = 0
  · subst ha
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  · have hneq : a ≠ 0 := ha
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · have hdiv : a / |a| = -1 := by rw [abs_of_neg hlt, div_neg, div_self hlt.ne]
      simp [hneq, hlt, hdiv, not_lt.2 hlt.le]
    · exact absurd rfl hneq
    · have hdiv : a / |a| = 1 := by rw [abs_of_pos hgt, div_self hgt.ne']
      simp [hneq, hgt, hdiv, not_lt.2 hgt.le]

@[simp]
theorem sgnScalar_zero : sgnScalar 0 = {-1, 1} := by simp [sgnScalar]

theorem sgnScalar_of_pos {a : ℝ} (ha : 0 < a) : sgnScalar a = {1} := by
  ext x; simp [ha, ha.ne', not_lt.2 ha.le]

theorem sgnScalar_of_neg {a : ℝ} (ha : a < 0) : sgnScalar a = {-1} := by
  ext x; simp [ha, ha.ne, not_lt.2 ha.le]

theorem mem_sgnScalar_pm_one {a x : ℝ} (hx : x ∈ sgnScalar a) : x = 1 ∨ x = -1 := by
  rw [mem_sgnScalar_iff] at hx
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · exact Or.inr (hx.2.2 hlt)
  · exact (hx.1 rfl).symm
  · exact Or.inl (hx.2.1 hgt)

theorem sgnScalar_nonempty (a : ℝ) : (sgnScalar a).Nonempty := by
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · exact ⟨-1, by simp [hlt, hlt.ne, not_lt.2 hlt.le]⟩
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp [hgt, hgt.ne', not_lt.2 hgt.le]⟩

theorem mem_sgnScalar_iff_isMinOn_pm_one {c x : ℝ} (hx : x = 1 ∨ x = -1) :
    x ∈ sgnScalar c ↔ ∀ y : ℝ, (y = 1 ∨ y = -1) → -x * c ≤ -y * c := by
  rw [mem_sgnScalar_iff]
  constructor
  · intro h y hy
    rcases lt_trichotomy c 0 with hlt | rfl | hgt
    · rw [h.2.2 hlt]
      rcases hy with rfl | rfl <;> linarith
    · simp
    · rw [h.2.1 hgt]
      rcases hy with rfl | rfl <;> linarith
  · intro hmin
    refine ⟨fun _ ↦ hx.symm, fun hgt ↦ ?_, fun hlt ↦ ?_⟩
    · rcases hx with rfl | rfl
      · rfl
      · linarith [hmin 1 (Or.inl rfl)]
    · rcases hx with rfl | rfl
      · linarith [hmin (-1) (Or.inr rfl)]
      · rfl

theorem sgnScalar_add_div_subset_of_lt {p c α : ℝ} (hp : p = 1 ∨ p = -1) (hα : 0 < α)
    (hlt : c ≠ 0 → α < |c|) : sgnScalar (p + c / α) ⊆ sgnScalar c := by
  intro x hx
  have hx_pm : x = -1 ∨ x = 1 := (mem_sgnScalar_pm_one hx).symm
  rw [mem_sgnScalar_iff] at hx ⊢
  refine ⟨fun _ ↦ hx_pm, fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hlt' : α < c := by simpa [abs_of_pos hc] using hlt hc.ne'
    have h1 : 1 < c / α := (one_lt_div hα).2 hlt'
    have hpos : 0 < p + c / α := by rcases hp with rfl | rfl <;> linarith
    exact hx.2.1 hpos
  · have hlt' : α < -c := by simpa [abs_of_neg hc] using hlt hc.ne
    have h1 : c / α < -1 := by rw [div_lt_iff₀ hα]; linarith
    have hneg : p + c / α < 0 := by rcases hp with rfl | rfl <;> linarith
    exact hx.2.2 hneg

theorem mem_sgnScalar_add_div_of_mem {p c α : ℝ} (hp : p ∈ sgnScalar c) (hα : 0 < α) :
    p ∈ sgnScalar (p + c / α) := by
  have hpm := mem_sgnScalar_pm_one hp
  rw [mem_sgnScalar_iff] at hp ⊢
  refine ⟨fun _ ↦ hpm.symm, fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · rcases lt_trichotomy c 0 with hc | rfl | hc
    · have hp1 : p = -1 := hp.2.2 hc
      have hdiv : c / α < 0 := div_neg_of_neg_of_pos hc hα
      linarith
    · rw [zero_div, add_zero] at hpos
      rcases hpm with rfl | rfl <;> linarith
    · exact hp.2.1 hc
  · rcases lt_trichotomy c 0 with hc | rfl | hc
    · exact hp.2.2 hc
    · rw [zero_div, add_zero] at hneg
      rcases hpm with rfl | rfl <;> linarith
    · have hp1 : p = 1 := hp.2.1 hc
      have hdiv : 0 < c / α := div_pos hc hα
      linarith

/-- Entrywise set-valued sign map on real matrices. -/
@[expose] def sgnMatrix {m n : Type*} (A : Matrix m n ℝ) : Set (Matrix m n ℝ) :=
  {P : Matrix m n ℝ | ∀ i j, P i j ∈ sgnScalar (A i j)}

theorem sgnMatrix_def {m n : Type*} (A : Matrix m n ℝ) :
    sgnMatrix A = {P : Matrix m n ℝ | ∀ i j, P i j ∈ sgnScalar (A i j)} := rfl

@[simp]
theorem mem_sgnMatrix_iff {m n : Type*} {A P : Matrix m n ℝ} :
    P ∈ sgnMatrix A ↔ ∀ i j, P i j ∈ sgnScalar (A i j) := Iff.rfl

theorem sgnMatrix_subset_signMatrixSet {m n : Type*} (A : Matrix m n ℝ) :
    sgnMatrix A ⊆ signMatrixSet m n := fun _ hP i j ↦ mem_sgnScalar_pm_one (hP i j)

theorem sgnMatrix_nonempty {m n : Type*} (A : Matrix m n ℝ) : (sgnMatrix A).Nonempty := by
  choose f hf using fun i j ↦ sgnScalar_nonempty (A i j)
  exact ⟨Matrix.of f, fun i j ↦ hf i j⟩

theorem sgnMatrix_add_smul_subset_of_lt {m n : Type*} {P A : Matrix m n ℝ} {α : ℝ}
    (hP : P ∈ signMatrixSet m n) (hα : 0 < α) (hlt : ∀ i j, A i j ≠ 0 → α < |A i j|) :
    sgnMatrix (P + (1 / α) • A) ⊆ sgnMatrix A := by
  intro S hS i j
  have hij : S i j ∈ sgnScalar (P i j + A i j / α) := by
    simpa [one_div, smul_eq_mul, div_eq_mul_inv, mul_comm] using hS i j
  exact sgnScalar_add_div_subset_of_lt (hP i j) hα (hlt i j) hij

theorem mem_sgnMatrix_add_smul_of_mem {m n : Type*} {P A : Matrix m n ℝ} {α : ℝ}
    (hP : P ∈ sgnMatrix A) (hα : 0 < α) :
    P ∈ sgnMatrix (P + (1 / α) • A) := by
  intro i j
  simpa [one_div, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    mem_sgnScalar_add_div_of_mem (hP i j) hα

/-! ### 2. L1-PCA Objectives, LO-OC Objective, and Product Spaces -/

/-- Entrywise $\ell_1$-norm $\|A\|_1 = \sum_{i, j} |A_{ij}|$. -/
@[expose] def l1NormMatrix {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, |A i j|

theorem l1NormMatrix_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    l1NormMatrix A = ∑ i, ∑ j, |A i j| := rfl

@[simp]
theorem l1NormMatrix_apply {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    l1NormMatrix A = ∑ i, ∑ j, |A i j| := rfl

theorem l1NormMatrix_eq_iSup_inner {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    l1NormMatrix A = ⨆ P : signMatrixSet m n, ⟪P.1, A⟫_ℝ := by
  have hle : ∀ P : signMatrixSet m n, ⟪P.1, A⟫_ℝ ≤ l1NormMatrix A := fun P ↦ by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, l1NormMatrix_apply]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rcases P.2 i j with h | h <;> simp [h, le_abs_self, neg_le_abs]
  obtain ⟨P₀, hP₀⟩ := sgnMatrix_nonempty A
  have hP₀_mem : P₀ ∈ signMatrixSet m n := sgnMatrix_subset_signMatrixSet A hP₀
  have heq : ⟪P₀, A⟫_ℝ = l1NormMatrix A := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, l1NormMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy (A i j) 0 with hlt | heq0 | hgt
    · rw [(mem_sgnScalar_iff.1 (hP₀ i j)).2.2 hlt, abs_of_neg hlt]; ring
    · rw [heq0, abs_zero, mul_zero]
    · rw [(mem_sgnScalar_iff.1 (hP₀ i j)).2.1 hgt, abs_of_pos hgt, one_mul]
  have : Nonempty (signMatrixSet m n) := ⟨⟨P₀, hP₀_mem⟩⟩
  have hbdd : BddAbove (Set.range fun P : signMatrixSet m n ↦ ⟪P.1, A⟫_ℝ) :=
    ⟨l1NormMatrix A, by rintro _ ⟨P, rfl⟩; exact hle P⟩
  refine le_antisymm ?_ (ciSup_le hle)
  exact heq ▸ le_ciSup hbdd ⟨P₀, hP₀_mem⟩

theorem continuous_l1NormMatrix {m n : Type*} [Fintype m] [Fintype n] :
    Continuous (l1NormMatrix (m := m) (n := n)) := by
  unfold l1NormMatrix
  have hcoord : ∀ i j, Continuous fun A : Matrix m n ℝ ↦ A i j := fun i j ↦
    (continuous_apply j).comp (continuous_apply i)
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact continuous_abs.comp (hcoord i j)

/-- Extended-real objective $\ell(\mathbf{Q}) = -\|\mathbf{X}^\top \mathbf{Q}\|_1 +
\delta_{\mathrm{St}(d, K)}(\mathbf{Q})$ of Problem `(3)`. -/
@[expose] def l1PcaObj {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Q : Matrix (Fin d) (Fin K) ℝ) : EReal :=
  ((-l1NormMatrix (Xᵀ * Q) : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Q

theorem l1PcaObj_def {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Q : Matrix (Fin d) (Fin K) ℝ) :
    l1PcaObj X Q = ((-l1NormMatrix (Xᵀ * Q) : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Q := rfl

@[simp]
theorem l1PcaObj_ne_bot {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Q : Matrix (Fin d) (Fin K) ℝ) : l1PcaObj X Q ≠ ⊥ := by
  unfold l1PcaObj
  exact EReal.add_ne_bot_iff.2
    ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩

@[simp]
theorem l1PcaObj_ne_top_iff {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Q : Matrix (Fin d) (Fin K) ℝ} :
    l1PcaObj X Q ≠ ⊤ ↔ Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) := by
  by_cases hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)
  · simp [l1PcaObj_def, hQ]
  · simp [l1PcaObj_def, hQ]

theorem l1PcaObj_eq_coe_of_mem {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    l1PcaObj X Q = ((-l1NormMatrix (Xᵀ * Q) : ℝ) : EReal) := by
  rw [l1PcaObj_def, VariationalAnalysis.charIndicator_of_mem hQ, add_zero]

theorem l1PcaObj_toReal_of_mem {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Q : Matrix (Fin d) (Fin K) ℝ} (hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    (l1PcaObj X Q).toReal = -l1NormMatrix (Xᵀ * Q) := by
  rw [l1PcaObj_eq_coe_of_mem X hQ, EReal.toReal_coe]

theorem l1PcaObj_eq_iInf {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Q : Matrix (Fin d) (Fin K) ℝ) :
    l1PcaObj X Q = ⨅ P : signMatrixSet (Fin n) (Fin K),
      (((-⟪P.1, Xᵀ * Q⟫_ℝ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Q) := by
  have : Nonempty (signMatrixSet (Fin n) (Fin K)) :=
    ⟨⟨_, (signMatrixSet_nonempty _ _).choose_spec⟩⟩
  by_cases hQ : Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)
  · obtain ⟨P₀, hP₀⟩ := sgnMatrix_nonempty (Xᵀ * Q)
    have hP₀_mem : P₀ ∈ signMatrixSet (Fin n) (Fin K) := sgnMatrix_subset_signMatrixSet _ hP₀
    have hP₀eq : ⟪P₀, Xᵀ * Q⟫_ℝ = l1NormMatrix (Xᵀ * Q) := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul, l1NormMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy ((Xᵀ * Q) i j) 0 with hlt | heq0 | hgt
      · rw [(mem_sgnScalar_iff.1 (hP₀ i j)).2.2 hlt, abs_of_neg hlt]; ring
      · rw [heq0, abs_zero, mul_zero]
      · rw [(mem_sgnScalar_iff.1 (hP₀ i j)).2.1 hgt, abs_of_pos hgt, one_mul]
    have hle : ∀ P : signMatrixSet (Fin n) (Fin K), -l1NormMatrix (Xᵀ * Q) ≤ -⟪P.1, Xᵀ * Q⟫_ℝ :=
      fun P ↦ neg_le_neg (by
        rw [Matrix.frobenius_real_inner_eq_sum_mul, l1NormMatrix_apply]
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rcases P.2 i j with h | h <;> simp [h, le_abs_self, neg_le_abs])
    have hinfE : ((-l1NormMatrix (Xᵀ * Q) : ℝ) : EReal) =
        ⨅ P : signMatrixSet (Fin n) (Fin K), ((-⟪P.1, Xᵀ * Q⟫_ℝ : ℝ) : EReal) :=
      le_antisymm (le_iInf fun P ↦ EReal.coe_le_coe_iff.2 (hle P))
        (iInf_le_of_le ⟨P₀, hP₀_mem⟩ (EReal.coe_le_coe_iff.2 (by rw [hP₀eq])))
    simp only [l1PcaObj_def, VariationalAnalysis.charIndicator_of_mem hQ, add_zero, hinfE]
  · simp [l1PcaObj_def, VariationalAnalysis.charIndicator_of_notMem hQ]

/-- Ambient Hilbert product space $\mathbb{R}^{n \times K} \times \mathbb{R}^{d \times K}$
equipped with the $L^2$ Frobenius product norm. -/
abbrev l1PcaBlockSpace (n d K : ℕ) :=
  WithLp 2 (Matrix (Fin n) (Fin K) ℝ × Matrix (Fin d) (Fin K) ℝ)

/-- Extended-real two-block objective $h(\mathbf{P}, \mathbf{Q}) = -\langle \mathbf{P},
\mathbf{X}^\top \mathbf{Q} \rangle + \delta_{\mathcal{B}(n, K)}(\mathbf{P}) +
\delta_{\mathrm{St}(d, K)}(\mathbf{Q})$ of Problem `(5)`. -/
@[expose] def l1PcaBlockObj {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z : l1PcaBlockSpace n d K) : EReal :=
  ((-⟪Z.fst, Xᵀ * Z.snd⟫_ℝ : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (signMatrixSet (Fin n) (Fin K)) Z.fst +
    VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Z.snd

theorem l1PcaBlockObj_def {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z : l1PcaBlockSpace n d K) :
    l1PcaBlockObj X Z = ((-⟪Z.fst, Xᵀ * Z.snd⟫_ℝ : ℝ) : EReal) +
      VariationalAnalysis.charIndicator (signMatrixSet (Fin n) (Fin K)) Z.fst +
      VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Z.snd := rfl

@[simp]
theorem l1PcaBlockObj_ne_bot {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Z : l1PcaBlockSpace n d K) : l1PcaBlockObj X Z ≠ ⊥ := by
  unfold l1PcaBlockObj
  refine EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _,
    VariationalAnalysis.charIndicator_ne_bot _ _⟩, VariationalAnalysis.charIndicator_ne_bot _ _⟩

@[simp]
theorem l1PcaBlockObj_ne_top_iff {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z : l1PcaBlockSpace n d K} :
    l1PcaBlockObj X Z ≠ ⊤ ↔
      Z.fst ∈ signMatrixSet (Fin n) (Fin K) ∧
      Z.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) := by
  by_cases hP : Z.fst ∈ signMatrixSet (Fin n) (Fin K) <;>
    by_cases hQ : Z.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)
  · simp [l1PcaBlockObj_def, hP, hQ]
  · simp [l1PcaBlockObj_def, hP, hQ]
  · simp [l1PcaBlockObj_def, hP]
  · simp [l1PcaBlockObj_def, hP]

theorem l1PcaBlockObj_eq_coe_of_mem {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z : l1PcaBlockSpace n d K} (hP : Z.fst ∈ signMatrixSet (Fin n) (Fin K))
    (hQ : Z.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    l1PcaBlockObj X Z = ((-⟪Z.fst, Xᵀ * Z.snd⟫_ℝ : ℝ) : EReal) := by
  rw [l1PcaBlockObj_def, VariationalAnalysis.charIndicator_of_mem hP,
    VariationalAnalysis.charIndicator_of_mem hQ, add_zero, add_zero]

theorem l1PcaBlockObj_toReal_of_mem {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Z : l1PcaBlockSpace n d K} (hP : Z.fst ∈ signMatrixSet (Fin n) (Fin K))
    (hQ : Z.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    (l1PcaBlockObj X Z).toReal = -⟪Z.fst, Xᵀ * Z.snd⟫_ℝ := by
  rw [l1PcaBlockObj_eq_coe_of_mem X hP hQ, EReal.toReal_coe]

/-- Ambient Hilbert product space for the PAMe potential $\Psi_\beta(\mathbf{P}, \mathbf{Q},
\mathbf{Q}')$. -/
abbrev pamePotentialSpace (n d K : ℕ) :=
  WithLp 2 (l1PcaBlockSpace n d K × Matrix (Fin d) (Fin K) ℝ)

/-- Potential function $\Psi_\beta(\mathbf{P}, \mathbf{Q}, \mathbf{Q}') =
h(\mathbf{P}, \mathbf{Q}) + \frac{\beta}{2}\|\mathbf{Q} - \mathbf{Q}'\|_F^2$. -/
@[expose] def pamePotential {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (β : ℝ)
    (C : pamePotentialSpace n d K) : EReal :=
  l1PcaBlockObj X C.fst + (((β / 2) * ‖C.fst.snd - C.snd‖ ^ 2 : ℝ) : EReal)

theorem pamePotential_def {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (β : ℝ)
    (C : pamePotentialSpace n d K) :
    pamePotential X β C =
      l1PcaBlockObj X C.fst + (((β / 2) * ‖C.fst.snd - C.snd‖ ^ 2 : ℝ) : EReal) := rfl

@[simp]
theorem pamePotential_ne_bot {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (β : ℝ)
    (C : pamePotentialSpace n d K) : pamePotential X β C ≠ ⊥ := by
  unfold pamePotential
  exact EReal.add_ne_bot_iff.2 ⟨l1PcaBlockObj_ne_bot X C.fst, EReal.coe_ne_bot _⟩

@[simp]
theorem pamePotential_ne_top_iff {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (β : ℝ)
    {C : pamePotentialSpace n d K} :
    pamePotential X β C ≠ ⊤ ↔
      C.fst.fst ∈ signMatrixSet (Fin n) (Fin K) ∧
      C.fst.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) := by
  by_cases hP : C.fst.fst ∈ signMatrixSet (Fin n) (Fin K) <;>
    by_cases hQ : C.fst.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)
  · rw [pamePotential_def, l1PcaBlockObj_eq_coe_of_mem X hP hQ, ← EReal.coe_add]
    simp only [hP, hQ, and_self, iff_true]
    exact EReal.coe_ne_top _
  · rw [pamePotential_def, l1PcaBlockObj_def, VariationalAnalysis.charIndicator_of_mem hP,
      VariationalAnalysis.charIndicator_of_notMem hQ, add_zero, EReal.coe_add_top,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    simp [hP, hQ]
  · rw [pamePotential_def, l1PcaBlockObj_def, VariationalAnalysis.charIndicator_of_notMem hP,
      EReal.coe_add_top, EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    simp [hP]
  · rw [pamePotential_def, l1PcaBlockObj_def, VariationalAnalysis.charIndicator_of_notMem hP,
      VariationalAnalysis.charIndicator_of_notMem hQ, EReal.coe_add_top, EReal.top_add_top,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    simp [hP]

theorem pamePotential_toReal_of_mem {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (β : ℝ)
    {C : pamePotentialSpace n d K} (hP : C.fst.fst ∈ signMatrixSet (Fin n) (Fin K))
    (hQ : C.fst.snd ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K)) :
    (pamePotential X β C).toReal =
      -⟪C.fst.fst, Xᵀ * C.fst.snd⟫_ℝ + (β / 2) * ‖C.fst.snd - C.snd‖ ^ 2 := by
  rw [pamePotential_def, l1PcaBlockObj_eq_coe_of_mem X hP hQ, ← EReal.coe_add, EReal.toReal_coe]

/-- Linear optimization over the Stiefel manifold `(LO-OC)`:
$g(\mathbf{Q}) = \langle \mathbf{A}, \mathbf{Q} \rangle +
\delta_{\mathrm{St}(m, n)}(\mathbf{Q})$. -/
@[expose] def loocObj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A Q : Matrix m n ℝ) : EReal :=
  (⟪A, Q⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet m n) Q

theorem loocObj_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A Q : Matrix m n ℝ) :
    loocObj A Q =
      (⟪A, Q⟫_ℝ : EReal) + VariationalAnalysis.charIndicator (Matrix.stiefelMatrixSet m n) Q :=
  rfl

@[simp]
theorem loocObj_ne_bot {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A Q : Matrix m n ℝ) : loocObj A Q ≠ ⊥ := by
  unfold loocObj
  exact EReal.add_ne_bot_iff.2
    ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot _ _⟩

@[simp]
theorem loocObj_ne_top_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A Q : Matrix m n ℝ) : loocObj A Q ≠ ⊤ ↔ Q ∈ Matrix.stiefelMatrixSet m n := by
  by_cases hQ : Q ∈ Matrix.stiefelMatrixSet m n
  · simp [loocObj_def, hQ]
  · simp [loocObj_def, hQ]

/-! ### 3. Criticality and PAMe Sequence Predicates -/

/-- A point $\mathbf{Q} \in \mathrm{St}(d, K)$ is a critical point of $\ell$ (Problem `(3)`) if
$\mathbf{0} \in -\mathbf{X}\,\mathrm{sgn}(\mathbf{X}^\top \mathbf{Q}) +
\mathcal{N}_{\mathrm{St}(d, K)}(\mathbf{Q})$. -/
@[expose] def IsCriticalL1PCA {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Q : Matrix (Fin d) (Fin K) ℝ) : Prop :=
  Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
    ∃ P ∈ sgnMatrix (Xᵀ * Q),
      X * P ∈ VariationalAnalysis.innerLimitingNormalCone
        (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Q

theorem isCriticalL1PCA_def {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    (Q : Matrix (Fin d) (Fin K) ℝ) :
    IsCriticalL1PCA X Q =
      (Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
        ∃ P ∈ sgnMatrix (Xᵀ * Q),
          X * P ∈ VariationalAnalysis.innerLimitingNormalCone
            (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Q) := rfl

theorem isCriticalL1PCA_iff_exists_add_eq_zero {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ)
    {Q : Matrix (Fin d) (Fin K) ℝ} :
    IsCriticalL1PCA X Q ↔
      Q ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
      ∃ P ∈ sgnMatrix (Xᵀ * Q),
        ∃ N ∈ VariationalAnalysis.innerLimitingNormalCone
          (Matrix.stiefelMatrixSet (Fin d) (Fin K)) Q,
          -(X * P) + N = 0 := by
  refine and_congr_right fun _ ↦ exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    exact ⟨X * P, h, by simp⟩
  · rintro ⟨N, hN, heq⟩
    have hNeq : N = X * P := by rw [← sub_zero N, ← heq]; abel
    simpa [hNeq] using hN

/-- Previous iterate $\mathbf{Q}^{k-1}$ with the initialization $\mathbf{Q}^{-1} = \mathbf{Q}^0$. -/
@[expose] def pamePrevQ {d K : ℕ} (Q : ℕ → Matrix (Fin d) (Fin K) ℝ) :
    ℕ → Matrix (Fin d) (Fin K) ℝ
  | 0 => Q 0
  | k + 1 => Q k

@[simp]
theorem pamePrevQ_zero {d K : ℕ} (Q : ℕ → Matrix (Fin d) (Fin K) ℝ) : pamePrevQ Q 0 = Q 0 := rfl

@[simp]
theorem pamePrevQ_succ {d K : ℕ} (Q : ℕ → Matrix (Fin d) (Fin K) ℝ) (k : ℕ) :
    pamePrevQ Q (k + 1) = Q k := rfl

/-- Triplet state $\mathbf{C}^k = (\mathbf{P}^k, \mathbf{Q}^k, \mathbf{Q}^{k-1})$ for PAMe. -/
@[expose] def pameState {d n K : ℕ} (P : ℕ → Matrix (Fin n) (Fin K) ℝ)
    (Q : ℕ → Matrix (Fin d) (Fin K) ℝ) (k : ℕ) : pamePotentialSpace n d K :=
  WithLp.toLp 2 (WithLp.toLp 2 (P k, Q k), pamePrevQ Q k)

@[simp]
theorem pameState_fst_fst {d n K : ℕ} (P : ℕ → Matrix (Fin n) (Fin K) ℝ)
    (Q : ℕ → Matrix (Fin d) (Fin K) ℝ) (k : ℕ) :
    (pameState P Q k).fst.fst = P k := rfl

@[simp]
theorem pameState_fst_snd {d n K : ℕ} (P : ℕ → Matrix (Fin n) (Fin K) ℝ)
    (Q : ℕ → Matrix (Fin d) (Fin K) ℝ) (k : ℕ) :
    (pameState P Q k).fst.snd = Q k := rfl

@[simp]
theorem pameState_snd {d n K : ℕ} (P : ℕ → Matrix (Fin n) (Fin K) ℝ)
    (Q : ℕ → Matrix (Fin d) (Fin K) ℝ) (k : ℕ) :
    (pameState P Q k).snd = pamePrevQ Q k := rfl

/-- Algorithm 1 (PAMe for L1-PCA): closed-form sign update on $\mathbf{P}$ with extrapolated
$\mathbf{E}^k = \mathbf{Q}^k + \gamma_k (\mathbf{Q}^k - \mathbf{Q}^{k-1})$ and thin-SVD
Procrustes update on $\mathbf{Q}$. -/
@[expose] def IsPAMeSeq {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (α β γ : ℕ → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin K) ℝ) (Q : ℕ → Matrix (Fin d) (Fin K) ℝ) : Prop :=
  P 0 ∈ signMatrixSet (Fin n) (Fin K) ∧
  Q 0 ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
  ∀ k : ℕ, 0 < α k ∧ 0 < β k ∧ 0 ≤ γ k ∧ γ k < 1 ∧
    let E : Matrix (Fin d) (Fin K) ℝ := Q k + γ k • (Q k - pamePrevQ Q k)
    P (k + 1) ∈ sgnMatrix (P k + (1 / α k) • (Xᵀ * E)) ∧
    ∃ (U : Matrix (Fin d) (Fin K) ℝ) (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ),
      U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ V * Vᵀ = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      Q k + (1 / β k) • (X * P (k + 1)) = U * Matrix.diagonal σ * Vᵀ ∧
      Q (k + 1) = U * Vᵀ

theorem isPAMeSeq_def {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (α β γ : ℕ → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin K) ℝ) (Q : ℕ → Matrix (Fin d) (Fin K) ℝ) :
    IsPAMeSeq X α β γ P Q =
      (P 0 ∈ signMatrixSet (Fin n) (Fin K) ∧
      Q 0 ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
      ∀ k : ℕ, 0 < α k ∧ 0 < β k ∧ 0 ≤ γ k ∧ γ k < 1 ∧
        let E : Matrix (Fin d) (Fin K) ℝ := Q k + γ k • (Q k - pamePrevQ Q k)
        P (k + 1) ∈ sgnMatrix (P k + (1 / α k) • (Xᵀ * E)) ∧
        ∃ (U : Matrix (Fin d) (Fin K) ℝ) (V : Matrix (Fin K) (Fin K) ℝ) (σ : Fin K → ℝ),
          U.IsOrthonormalCols ∧ V.IsOrthonormalCols ∧ V * Vᵀ = 1 ∧ (∀ i, 0 ≤ σ i) ∧
          Q k + (1 / β k) • (X * P (k + 1)) = U * Matrix.diagonal σ * Vᵀ ∧
          Q (k + 1) = U * Vᵀ) := rfl

/-- Variational form of PAMe (Equations `(8)` and `(7)`): exact proximal block subproblem
minimizations over $\mathcal{B}(n, K)$ and $\mathrm{St}(d, K)$. -/
@[expose] def IsPAMeVarSeq {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (α β γ : ℕ → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin K) ℝ) (Q : ℕ → Matrix (Fin d) (Fin K) ℝ) : Prop :=
  P 0 ∈ signMatrixSet (Fin n) (Fin K) ∧
  Q 0 ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
  ∀ k : ℕ, 0 < α k ∧ 0 < β k ∧ 0 ≤ γ k ∧ γ k < 1 ∧
    let E : Matrix (Fin d) (Fin K) ℝ := Q k + γ k • (Q k - pamePrevQ Q k)
    P (k + 1) ∈ signMatrixSet (Fin n) (Fin K) ∧
    (∀ P' ∈ signMatrixSet (Fin n) (Fin K),
      -⟪P (k + 1), Xᵀ * E⟫_ℝ + (α k / 2) * ‖P (k + 1) - P k‖ ^ 2 ≤
        -⟪P', Xᵀ * E⟫_ℝ + (α k / 2) * ‖P' - P k‖ ^ 2) ∧
    Q (k + 1) ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
    (∀ Q' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K),
      -⟪P (k + 1), Xᵀ * Q (k + 1)⟫_ℝ + (β k / 2) * ‖Q (k + 1) - Q k‖ ^ 2 ≤
        -⟪P (k + 1), Xᵀ * Q'⟫_ℝ + (β k / 2) * ‖Q' - Q k‖ ^ 2)

theorem isPAMeVarSeq_def {d n K : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (α β γ : ℕ → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin K) ℝ) (Q : ℕ → Matrix (Fin d) (Fin K) ℝ) :
    IsPAMeVarSeq X α β γ P Q =
      (P 0 ∈ signMatrixSet (Fin n) (Fin K) ∧
      Q 0 ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
      ∀ k : ℕ, 0 < α k ∧ 0 < β k ∧ 0 ≤ γ k ∧ γ k < 1 ∧
        let E : Matrix (Fin d) (Fin K) ℝ := Q k + γ k • (Q k - pamePrevQ Q k)
        P (k + 1) ∈ signMatrixSet (Fin n) (Fin K) ∧
        (∀ P' ∈ signMatrixSet (Fin n) (Fin K),
          -⟪P (k + 1), Xᵀ * E⟫_ℝ + (α k / 2) * ‖P (k + 1) - P k‖ ^ 2 ≤
            -⟪P', Xᵀ * E⟫_ℝ + (α k / 2) * ‖P' - P k‖ ^ 2) ∧
        Q (k + 1) ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K) ∧
        (∀ Q' ∈ Matrix.stiefelMatrixSet (Fin d) (Fin K),
          -⟪P (k + 1), Xᵀ * Q (k + 1)⟫_ℝ + (β k / 2) * ‖Q (k + 1) - Q k‖ ^ 2 ≤
            -⟪P (k + 1), Xᵀ * Q'⟫_ℝ + (β k / 2) * ‖Q' - Q k‖ ^ 2)) := rfl

end Papers.arxiv_2107_07107
