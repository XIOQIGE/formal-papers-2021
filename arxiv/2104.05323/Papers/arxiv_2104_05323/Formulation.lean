module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Tichavsky, "Characterization of
   Decomposition of Matrix Multiplication Tensors", arXiv:2104.05323,
   https://arxiv.org/abs/2104.05323. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2104_05323.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# New Formulation of CP Decomposition, Frobenius Equivalence, and ALS Normal Equations

This module formalizes Section 3, Section 4.3, and Appendices A, B, and D of Petr Tichavsky,
*Characterization of Decomposition of Matrix Multiplication Tensors* (`arXiv:2104.05323`).

## Main results

* `isCPDecomp_iff_mulVec`: equivalence between `[[A, B, C]] = T_{PQS}` and the bilinear
  evaluation identity `vec(XY) = C((Aᵀ vec(Xᵀ)) ⊙ (Bᵀ vec(Yᵀ)))` (eq. (169)).
* `lemma1_gaussian_expectation`: Gaussian expectation formula for `φ(A, B, C)` under i.i.d.
  `N(0, 1)` entries (Lemma 1, eq. (192), Appendix A).
* `lemma2_cpCriterion_eq_frobSq`: exact identity `φ(A, B, C) = ‖T_{PQS} - [[A, B, C]]‖_F²`
  (Lemma 2, eq. (226), Appendix B), with its three constituent identities and eq. (243).
* `proposition1_nonneg`, `proposition1_eq_zero_iff`: nonnegativity of `φ(A, B, C)` and
  characterization of equality as `[[A, B, C]] = T_{PQS}` (Proposition 1, eq. (211)).
* `auxF_eq_mmMat3_mul_khatriRao`, `auxG_posSemidef`, `lemma3_isMin_iff`, `lemma3_minimizer`:
  MTTKRP identity `F = T_{(3)}(B ⊙ A)`, positive semidefiniteness of `G`, normal equations, and
  closed-form ALS update `C_hat = F G⁻¹` when `G` is invertible (Lemma 3, eqs. (250), (255),
  (261), Appendix D), plus a witness `auxG_not_always_posDef` showing `G` can be singular.
* `augCriterion_quadratic_form`, `augSystemMat_posSemidef`, `augSystemMat_posDef_of_auxG_posDef`,
  `lemma4_isMin_iff`, `lemma4_minimizer`: quadratic expansion and closed-form minimizer for the
  signature-constrained ALS step (Lemma 4, eqs. (411), (420)–(421), Appendix D).
-/

public section

namespace Papers.arxiv_2104_05323

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker

/-! ### Bilinear Evaluation Equivalence (Section 2, eq. (169)) -/

section BilinearEval

/-- A triple `(A, B, C)` is a CP decomposition of `T_{PQS}` if and only if
`vec(X * Y) = C *ᵥ ((Aᵀ *ᵥ vec(Xᵀ)) * (Bᵀ *ᵥ vec(Yᵀ)))` for all matrices `X, Y` (eq. (169)). -/
theorem isCPDecomp_iff_mulVec {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    IsCPDecomp A B C ↔
      ∀ (X : Matrix (Fin P) (Fin Q) K) (Y : Matrix (Fin Q) (Fin S) K),
        vecMat (X * Y) = C *ᵥ ((Aᵀ *ᵥ vecMat Xᵀ) * (Bᵀ *ᵥ vecMat Yᵀ)) := by
  rw [isCPDecomp_iff]
  constructor
  · intro h X Y
    funext ⟨s, p⟩
    have hmul :
        (C *ᵥ ((Aᵀ *ᵥ vecMat Xᵀ) * (Bᵀ *ᵥ vecMat Yᵀ))) (s, p) =
          ∑ α : Fin P × Fin Q, ∑ β : Fin Q × Fin S,
            (∑ r : Fin R, A α r * B β r * C (s, p) r) * X α.1 α.2 * Y β.1 β.2 := by
      simp only [Matrix.mulVec, dotProduct, Pi.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      trans (∑ r : Fin R, ∑ α : Fin P × Fin Q, ∑ β : Fin Q × Fin S,
          A α r * B β r * C (s, p) r * X α.1 α.2 * Y β.1 β.2)
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ⟨p₀, q₀⟩ _ ↦ Finset.sum_congr rfl fun ⟨q₁, s₁⟩ _ ↦ by
          simp only [vecMat_apply, Matrix.transpose_apply]; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_comm]
    rw [hmul, vecMat_apply, Matrix.mul_apply]
    have hterm :
        ∀ (α : Fin P × Fin Q) (β : Fin Q × Fin S),
          (∑ r : Fin R, A α r * B β r * C (s, p) r) * X α.1 α.2 * Y β.1 β.2 =
            if α.1 = p ∧ α.2 = β.1 ∧ β.2 = s then X α.1 α.2 * Y β.1 β.2 else 0 := by
      intro ⟨p₀, q₀⟩ ⟨q₁, s₁⟩
      rw [h p₀ p q₀ q₁ s₁ s]
      split_ifs <;> simp
    simp_rw [hterm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro s₁ _ hs₁; simp [hs₁]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      · intro q₁ _ hq₁; simp [Ne.symm hq₁]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · intro p₀ _ hp₀; simp [hp₀]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · intro h p p' q q' s s'
    have hsp := congrFun (h (Matrix.single p q (1 : K)) (Matrix.single q' s (1 : K))) (s', p')
    have hL : vecMat (Matrix.single p q (1 : K) * Matrix.single q' s (1 : K)) (s', p') =
        if p = p' ∧ q = q' ∧ s = s' then 1 else 0 := by
      rw [vecMat_apply, Matrix.mul_apply]
      by_cases hpp : p = p'
      · subst hpp
        rw [Finset.sum_eq_single q]
        · by_cases hqq : q = q' <;> by_cases hss : s = s' <;>
            simp [hqq, hss, eq_comm]
        · intro k _ hkq
          simp [Ne.symm hkq]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      · simp [hpp]
    have hR1 : ∀ r, (Aᵀ *ᵥ vecMat (Matrix.single p q (1 : K))ᵀ) r = A (p, q) r := by
      intro r
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, vecMat_apply,
        Matrix.single_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp
        · intro k _ hkq; simp [Ne.symm hkq]
        · intro hq; exact absurd (Finset.mem_univ q) hq
      · intro k _ hkp; simp [Ne.symm hkp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have hR2 : ∀ r, (Bᵀ *ᵥ vecMat (Matrix.single q' s (1 : K))ᵀ) r = B (q', s) r := by
      intro r
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, vecMat_apply,
        Matrix.single_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single q']
      · rw [Finset.sum_eq_single s]
        · simp
        · intro k _ hks; simp [Ne.symm hks]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      · intro k _ hkq'; simp [Ne.symm hkq']
      · intro hq'; exact absurd (Finset.mem_univ q') hq'
    rw [← hL, hsp, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Pi.mul_apply, hR1, hR2]
    ring

end BilinearEval

/-! ### Lemma 2 and Proposition 1 (Section 3 & Appendix B) -/

section Lemma2AndProp1

/-- The squared Frobenius norm of the matrix multiplication tensor `T_{PQS}` equals `P * Q * S`
(Appendix B, eq. (236)). -/
theorem tensorFrobSq_mmTensor (K : Type*) [CommSemiring K] (P Q S : ℕ) :
    tensorFrobSq (mmTensor K P Q S) = ((P * Q * S : ℕ) : K) := by
  rw [tensorFrobSq_eq]
  simp_rw [mmTensor_apply, Fintype.sum_prod_type]
  have hinner :
      ∀ (p : Fin P) (q : Fin Q),
        ∑ q' : Fin Q, ∑ s : Fin S, ∑ s' : Fin S, ∑ p' : Fin P,
          (if p = p' ∧ q = q' ∧ s = s' then (1 : K) else 0) *
            (if p = p' ∧ q = q' ∧ s = s' then 1 else 0) = (S : K) := by
    intro p q
    rw [Finset.sum_eq_single q]
    · trans (∑ _s : Fin S, (1 : K))
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single p]
          · simp
          · intro p' _ hpp'; simp [Ne.symm hpp']
          · intro hp; exact absurd (Finset.mem_univ p) hp
        · intro s' _ hss'; simp [Ne.symm hss']
        · intro hs; exact absurd (Finset.mem_univ s) hs
      · simp
    · intro q' _ hqq'; simp [Ne.symm hqq']
    · intro hq; exact absurd (Finset.mem_univ q) hq
  simp_rw [hinner]
  simp [mul_comm, mul_left_comm]

/-- The Frobenius inner product `⟨T_{PQS}, [[A, B, C]]⟩` equals `tr(Fᵀ C)`
(Appendix B, eq. (236)). -/
theorem tensorInner_mmTensor_cpTensor {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    tensorInner (mmTensor K P Q S) (cpTensor A B C) =
      Matrix.trace ((auxF A B)ᵀ * C) := by
  rw [tensorInner_eq]
  simp_rw [mmTensor_apply, cpTensor_apply, Fintype.sum_prod_type]
  have hcollapse :
      ∀ (p : Fin P) (q : Fin Q),
        ∑ q' : Fin Q, ∑ s : Fin S, ∑ s' : Fin S, ∑ p' : Fin P,
          (if p = p' ∧ q = q' ∧ s = s' then (1 : K) else 0) *
            (∑ r : Fin R, A (p, q) r * B (q', s) r * C (s', p') r) =
        ∑ s : Fin S, ∑ r : Fin R, A (p, q) r * B (q, s) r * C (s, p) r := by
    intro p q
    rw [Finset.sum_eq_single q]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single p]
        · simp
        · intro p' _ hpp'; simp [Ne.symm hpp']
        · intro hp; exact absurd (Finset.mem_univ p) hp
      · intro s' _ hss'; simp [Ne.symm hss']
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · intro q' _ hqq'; simp [Ne.symm hqq']
    · intro hq; exact absurd (Finset.mem_univ q) hq
  simp_rw [hcollapse]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, auxF_apply, Finset.sum_mul]
  calc
    (∑ p : Fin P, ∑ q : Fin Q, ∑ s : Fin S, ∑ r : Fin R,
        A (p, q) r * B (q, s) r * C (s, p) r)
      = ∑ p : Fin P, ∑ s : Fin S, ∑ q : Fin Q, ∑ r : Fin R,
          A (p, q) r * B (q, s) r * C (s, p) r :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ s : Fin S, ∑ p : Fin P, ∑ q : Fin Q, ∑ r : Fin R,
          A (p, q) r * B (q, s) r * C (s, p) r := Finset.sum_comm
    _ = ∑ s : Fin S, ∑ p : Fin P, ∑ r : Fin R, ∑ q : Fin Q,
          A (p, q) r * B (q, s) r * C (s, p) r :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ s : Fin S, ∑ r : Fin R, ∑ p : Fin P, ∑ q : Fin Q,
          A (p, q) r * B (q, s) r * C (s, p) r :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ r : Fin R, ∑ s : Fin S, ∑ p : Fin P, ∑ q : Fin Q,
          A (p, q) r * B (q, s) r * C (s, p) r := Finset.sum_comm

/-- Gram–Hadamard factorization `G(A, B) = (B ⊙ A)ᵀ * (B ⊙ A)` via
`PaperLib`'s `Matrix.transpose_khatriRao_mul_khatriRao`. -/
theorem auxG_eq_transpose_khatriRao_mul {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K) :
    auxG A B = (B.khatriRao A)ᵀ * (B.khatriRao A) := by
  rw [Matrix.transpose_khatriRao_mul_khatriRao]
  ext r₁ r₂
  simp only [auxG_apply, Matrix.of_apply, mul_comm]

/-- Symmetry of the auxiliary Gram–Hadamard matrix `G(A, B)`. -/
theorem auxG_transpose {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K) :
    (auxG A B)ᵀ = auxG A B := by
  rw [auxG_eq_transpose_khatriRao_mul, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The squared Frobenius norm `‖[[A, B, C]]‖_F²` equals `tr(C G Cᵀ)`
(Appendix B, eq. (237)). -/
theorem tensorFrobSq_cpTensor {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    tensorFrobSq (cpTensor A B C) = Matrix.trace (C * auxG A B * Cᵀ) := by
  rw [tensorFrobSq_eq, auxG_eq_transpose_khatriRao_mul]
  have h1 :
      Matrix.trace (C * ((B.khatriRao A)ᵀ * (B.khatriRao A)) * Cᵀ) =
        ∑ γ : Fin S × Fin P, ∑ β : Fin Q × Fin S, ∑ α : Fin P × Fin Q,
          cpMat3 A B C γ (β, α) * cpMat3 A B C γ (β, α) := by
    have hmul :
        C * ((B.khatriRao A)ᵀ * (B.khatriRao A)) * Cᵀ =
          cpMat3 A B C * (cpMat3 A B C)ᵀ := by
      rw [cpMat3_eq, Matrix.transpose_mul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [hmul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type]
  rw [h1]
  have hmatch :
      ∀ (α : Fin P × Fin Q) (β : Fin Q × Fin S) (γ : Fin S × Fin P),
        cpTensor A B C α β γ = cpMat3 A B C γ (β, α) := by
    intro α β γ
    simp only [cpTensor_apply, cpMat3_apply]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hmatch]
  rw [Finset.sum_comm]
  trans (∑ β : Fin Q × Fin S, ∑ γ : Fin S × Fin P, ∑ α : Fin P × Fin Q,
      cpMat3 A B C γ (β, α) * cpMat3 A B C γ (β, α))
  · refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm
  · exact Finset.sum_comm

/-- **Lemma 2** (eq. (226)): the quadratic criterion `φ(A, B, C)` equals the squared Frobenius
fitting error `‖T_{PQS} - [[A, B, C]]‖_F²`. -/
theorem lemma2_cpCriterion_eq_frobSq {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    cpCriterion A B C =
      tensorFrobSq (fun α β γ ↦ mmTensor K P Q S α β γ - cpTensor A B C α β γ) := by
  rw [cpCriterion_eq, ← tensorFrobSq_mmTensor K P Q S,
    ← tensorInner_mmTensor_cpTensor A B C, ← tensorFrobSq_cpTensor A B C]
  simp only [tensorFrobSq_eq, tensorInner_eq, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
    Finset.sum_congr rfl fun γ _ ↦ by ring

/-- Consequence of Lemma 2 (eq. (243)): if `[[A, B, C]] = T_{PQS}`, then
`tr(Fᵀ C) = tr(C G Cᵀ) = P * Q * S`. -/
theorem trace_eq_of_isCPDecomp {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    {A : Matrix (Fin P × Fin Q) (Fin R) K}
    {B : Matrix (Fin Q × Fin S) (Fin R) K}
    {C : Matrix (Fin S × Fin P) (Fin R) K}
    (h : IsCPDecomp A B C) :
    Matrix.trace ((auxF A B)ᵀ * C) = ((P * Q * S : ℕ) : K) ∧
      Matrix.trace (C * auxG A B * Cᵀ) = ((P * Q * S : ℕ) : K) := by
  rw [isCPDecomp_iff_cpTensor_eq] at h
  constructor
  · rw [← tensorInner_mmTensor_cpTensor, h, tensorInner_eq, ← tensorFrobSq_eq]
    exact tensorFrobSq_mmTensor K P Q S
  · rw [← tensorFrobSq_cpTensor, h]
    exact tensorFrobSq_mmTensor K P Q S

/-- **Proposition 1 (Part 1, eq. (211))**: for any factor matrices `A, B, C` over a linearly
ordered commutative ring (in particular `ℝ` or `ℚ`), `φ(A, B, C) ≥ 0`. -/
theorem proposition1_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    0 ≤ cpCriterion A B C := by
  rw [lemma2_cpCriterion_eq_frobSq, tensorFrobSq_eq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_self_nonneg _

/-- **Proposition 1 (Part 2, eq. (211))**: equality `φ(A, B, C) = 0` holds if and only if
`[[A, B, C]] = T_{PQS}`. -/
theorem proposition1_eq_zero_iff {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    cpCriterion A B C = 0 ↔ IsCPDecomp A B C := by
  rw [lemma2_cpCriterion_eq_frobSq, tensorFrobSq_eq, isCPDecomp_iff_cpTensor_eq]
  have hsum :
      (∑ α : Fin P × Fin Q, ∑ β : Fin Q × Fin S, ∑ γ : Fin S × Fin P,
        (mmTensor K P Q S α β γ - cpTensor A B C α β γ) *
          (mmTensor K P Q S α β γ - cpTensor A B C α β γ)) = 0 ↔
      ∀ α β γ, mmTensor K P Q S α β γ - cpTensor A B C α β γ = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)]
    simp only [Finset.mem_univ, true_implies]
    constructor
    · intro h α β γ
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).mp (h α) β (Finset.mem_univ β)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        mul_self_nonneg _)).mp h1 γ (Finset.mem_univ γ)
      exact mul_self_eq_zero.mp h2
    · intro h α
      refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
      rw [h α β γ, zero_mul]
  rw [hsum]
  constructor
  · intro h
    funext α β γ
    exact (sub_eq_zero.mp (h α β γ)).symm
  · intro h α β γ
    rw [h, sub_self]

end Lemma2AndProp1

/-! ### Lemma 1: Gaussian Expectation Formula (Section 3 & Appendix A) -/

section Lemma1Gaussian

/-- The product probability measure of i.i.d. standard normal `N(0, 1)` entries for pairs of
random matrices `(X, Y)` of sizes `P × Q` and `Q × S` (encoded as `vec(Xᵀ)` and `vec(Yᵀ)`). -/
noncomputable def stdGaussianMatrixMeasure (P Q S : ℕ) :
    Measure ((Fin P × Fin Q → ℝ) × (Fin Q × Fin S → ℝ)) :=
  (Measure.pi fun _ : Fin P × Fin Q ↦ gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin Q × Fin S ↦ gaussianReal 0 1)

private lemma integrable_id_gaussian01 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl

private lemma integrable_sq_gaussian01 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  have h2 : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have hmul : Integrable (fun x : ℝ ↦ x * x) (gaussianReal 0 1) := h2.integrable_mul h2
  simpa [pow_two] using hmul

private lemma integral_sq_gaussian01 : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa [integral_id_gaussianReal] using hvar

private lemma integrable_coord_mul_pi {ι : Type*} [Fintype ι] (a b : ι) :
    Integrable (fun x : ι → ℝ ↦ x a * x b)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  classical
  by_cases hab : a = b
  · subst hab
    have hEq :
        (fun x : ι → ℝ ↦ x a * x a) =
          (fun x : ι → ℝ ↦ ∏ i : ι, (if i = a then (fun t : ℝ ↦ t ^ 2) else fun _ ↦ 1) (x i)) := by
      funext x
      rw [Finset.prod_eq_single a]
      · simp [pow_two]
      · intro i _ hia; simp [hia]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hEq]
    refine Integrable.fintype_prod fun i ↦ ?_
    split_ifs
    · exact integrable_sq_gaussian01
    · exact integrable_const 1
  · have hEq :
        (fun x : ι → ℝ ↦ x a * x b) =
          (fun x : ι → ℝ ↦ ∏ i : ι,
            (if i = a then (fun t : ℝ ↦ t) else if i = b then (fun t : ℝ ↦ t) else fun _ ↦ 1)
              (x i)) := by
      funext x
      have hsub : ({a, b} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_pair hab]
        simp [Ne.symm hab]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hi.1, hi.2]
    rw [hEq]
    refine Integrable.fintype_prod fun i ↦ ?_
    split_ifs
    · exact integrable_id_gaussian01
    · exact integrable_id_gaussian01
    · exact integrable_const 1

private lemma integral_coord_mul_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    ∫ x : ι → ℝ, x a * x b ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab
    have hEq :
        (fun x : ι → ℝ ↦ x a * x a) =
          (fun x : ι → ℝ ↦ ∏ i : ι, (if i = a then (fun t : ℝ ↦ t ^ 2) else fun _ ↦ 1) (x i)) := by
      funext x
      rw [Finset.prod_eq_single a]
      · simp [pow_two]
      · intro i _ hia; simp [hia]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hEq, integral_fintype_prod_eq_prod]
    rw [Finset.prod_eq_single a]
    · simp [integral_sq_gaussian01]
    · intro i _ hia; simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · have hEq :
        (fun x : ι → ℝ ↦ x a * x b) =
          (fun x : ι → ℝ ↦ ∏ i : ι,
            (if i = a then (fun t : ℝ ↦ t) else if i = b then (fun t : ℝ ↦ t) else fun _ ↦ 1)
              (x i)) := by
      funext x
      have hsub : ({a, b} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_pair hab]
        simp [Ne.symm hab]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hi.1, hi.2]
    rw [hEq, integral_fintype_prod_eq_prod]
    simp only [hab, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp [integral_id_gaussianReal]

private lemma integrable_quad_monomial {P Q S : ℕ}
    (α₁ α₂ : Fin P × Fin Q) (β₁ β₂ : Fin Q × Fin S) :
    Integrable (fun xy : (Fin P × Fin Q → ℝ) × (Fin Q × Fin S → ℝ) ↦
      (xy.1 α₁ * xy.1 α₂) * (xy.2 β₁ * xy.2 β₂)) (stdGaussianMatrixMeasure P Q S) :=
  (integrable_coord_mul_pi α₁ α₂).mul_prod (integrable_coord_mul_pi β₁ β₂)

private lemma integral_quad_monomial {P Q S : ℕ}
    (α₁ α₂ : Fin P × Fin Q) (β₁ β₂ : Fin Q × Fin S) :
    ∫ xy : (Fin P × Fin Q → ℝ) × (Fin Q × Fin S → ℝ),
      (xy.1 α₁ * xy.1 α₂) * (xy.2 β₁ * xy.2 β₂) ∂(stdGaussianMatrixMeasure P Q S) =
      (if α₁ = α₂ then (1 : ℝ) else 0) * (if β₁ = β₂ then 1 else 0) := by
  rw [stdGaussianMatrixMeasure,
    integral_prod_mul (f := fun x : Fin P × Fin Q → ℝ ↦ x α₁ * x α₂)
      (g := fun y : Fin Q × Fin S → ℝ ↦ y β₁ * y β₂),
    integral_coord_mul_pi, integral_coord_mul_pi]

/-- **Lemma 1** (eq. (192), Appendix A): for random matrices `X ∈ ℝ^{P×Q}` and `Y ∈ ℝ^{Q×S}`
with i.i.d. `N(0, 1)` entries, the expected squared Euclidean error of approximating `vec(XY)` by
`C((Aᵀ vec(Xᵀ)) ⊙ (Bᵀ vec(Yᵀ)))` equals `φ(A, B, C) = PQS - 2 tr(Fᵀ C) + tr(C G Cᵀ)`. -/
theorem lemma1_gaussian_expectation {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) ℝ)
    (B : Matrix (Fin Q × Fin S) (Fin R) ℝ)
    (C : Matrix (Fin S × Fin P) (Fin R) ℝ) :
    ∫ xy : (Fin P × Fin Q → ℝ) × (Fin Q × Fin S → ℝ),
      (∑ γ : Fin S × Fin P,
        (vecMat (Matrix.of (fun p q ↦ xy.1 (p, q)) * Matrix.of (fun q s ↦ xy.2 (q, s))) γ -
          (C *ᵥ ((Aᵀ *ᵥ xy.1) * (Bᵀ *ᵥ xy.2))) γ) ^ 2)
      ∂(stdGaussianMatrixMeasure P Q S) = cpCriterion A B C := by
  let Δ : Cslib.Tensor ℝ (Fin P × Fin Q) (Fin Q × Fin S) (Fin S × Fin P) :=
    fun α β γ ↦ mmTensor ℝ P Q S α β γ - cpTensor A B C α β γ
  have hpoint :
      ∀ (xy : (Fin P × Fin Q → ℝ) × (Fin Q × Fin S → ℝ)) (γ : Fin S × Fin P),
        vecMat (Matrix.of (fun p q ↦ xy.1 (p, q)) * Matrix.of (fun q s ↦ xy.2 (q, s))) γ -
          (C *ᵥ ((Aᵀ *ᵥ xy.1) * (Bᵀ *ᵥ xy.2))) γ =
        ∑ α : Fin P × Fin Q, ∑ β : Fin Q × Fin S, Δ α β γ * (xy.1 α * xy.2 β) := by
    intro ⟨x, y⟩ ⟨s, p⟩
    have hz :
        vecMat (Matrix.of (fun p' q' ↦ x (p', q')) * Matrix.of (fun q' s' ↦ y (q', s'))) (s, p) =
          ∑ α : Fin P × Fin Q, ∑ β : Fin Q × Fin S,
            mmTensor ℝ P Q S α β (s, p) * (x α * y β) := by
      simp only [vecMat_apply, Matrix.mul_apply, Matrix.of_apply, mmTensor_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_eq_single s]
          · simp
          · intro s' _ hs'; simp [hs']
          · intro hs; exact absurd (Finset.mem_univ s) hs
        · intro q' _ hq'; simp [Ne.symm hq']
        · intro hq; exact absurd (Finset.mem_univ q) hq
      · intro p' _ hp'; simp [hp']
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have hcp :
        (C *ᵥ ((Aᵀ *ᵥ x) * (Bᵀ *ᵥ y))) (s, p) =
          ∑ α : Fin P × Fin Q, ∑ β : Fin Q × Fin S,
            cpTensor A B C α β (s, p) * (x α * y β) := by
      simp only [Matrix.mulVec, dotProduct, Pi.mul_apply, Matrix.transpose_apply, cpTensor_apply,
        Finset.mul_sum, Finset.sum_mul]
      trans (∑ r : Fin R, ∑ α : Fin P × Fin Q, ∑ β : Fin Q × Fin S,
          A α r * B β r * C (s, p) r * (x α * y β))
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_comm]
    rw [hz, hcp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ by
      simp only [Δ]
      ring
  have hsq :
      ∀ (xy : (Fin P × Fin Q → ℝ) × (Fin Q × Fin S → ℝ)),
        (∑ γ : Fin S × Fin P,
          (vecMat (Matrix.of (fun p q ↦ xy.1 (p, q)) * Matrix.of (fun q s ↦ xy.2 (q, s))) γ -
            (C *ᵥ ((Aᵀ *ᵥ xy.1) * (Bᵀ *ᵥ xy.2))) γ) ^ 2) =
        ∑ γ : Fin S × Fin P, ∑ α₁ : Fin P × Fin Q, ∑ β₁ : Fin Q × Fin S,
          ∑ α₂ : Fin P × Fin Q, ∑ β₂ : Fin Q × Fin S,
            (Δ α₁ β₁ γ * Δ α₂ β₂ γ) * ((xy.1 α₁ * xy.1 α₂) * (xy.2 β₁ * xy.2 β₂)) := by
    intro xy
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [hpoint xy γ, pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β₂ _ ↦ by ring
  simp_rw [hsq]
  have hint :
      ∀ (γ : Fin S × Fin P) (α₁ : Fin P × Fin Q) (β₁ : Fin Q × Fin S)
        (α₂ : Fin P × Fin Q) (β₂ : Fin Q × Fin S),
        Integrable (fun xy : (Fin P × Fin Q → ℝ) × (Fin Q × Fin S → ℝ) ↦
          (Δ α₁ β₁ γ * Δ α₂ β₂ γ) * ((xy.1 α₁ * xy.1 α₂) * (xy.2 β₁ * xy.2 β₂)))
          (stdGaussianMatrixMeasure P Q S) :=
    fun γ α₁ β₁ α₂ β₂ ↦ (integrable_quad_monomial α₁ α₂ β₁ β₂).const_mul _
  rw [MeasureTheory.integral_finsetSum _ fun γ _ ↦
    integrable_finsetSum _ fun α₁ _ ↦
      integrable_finsetSum _ fun β₁ _ ↦
        integrable_finsetSum _ fun α₂ _ ↦
          integrable_finsetSum _ fun β₂ _ ↦ hint γ α₁ β₁ α₂ β₂]
  have hterm :
      ∀ γ : Fin S × Fin P,
        (∫ xy, ∑ α₁ : Fin P × Fin Q, ∑ β₁ : Fin Q × Fin S,
          ∑ α₂ : Fin P × Fin Q, ∑ β₂ : Fin Q × Fin S,
            (Δ α₁ β₁ γ * Δ α₂ β₂ γ) * ((xy.1 α₁ * xy.1 α₂) * (xy.2 β₁ * xy.2 β₂))
            ∂(stdGaussianMatrixMeasure P Q S)) =
        ∑ α : Fin P × Fin Q, ∑ β : Fin Q × Fin S, Δ α β γ * Δ α β γ := by
    intro γ
    rw [MeasureTheory.integral_finsetSum _ fun α₁ _ ↦
      integrable_finsetSum _ fun β₁ _ ↦
        integrable_finsetSum _ fun α₂ _ ↦
          integrable_finsetSum _ fun β₂ _ ↦ hint γ α₁ β₁ α₂ β₂]
    refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun β₁ _ ↦
      integrable_finsetSum _ fun α₂ _ ↦
        integrable_finsetSum _ fun β₂ _ ↦ hint γ α₁ β₁ α₂ β₂]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun α₂ _ ↦
      integrable_finsetSum _ fun β₂ _ ↦ hint γ α₁ β₁ α₂ β₂]
    rw [Finset.sum_eq_single α₁]
    · rw [MeasureTheory.integral_finsetSum _ fun β₂ _ ↦ hint γ α₁ β₁ α₁ β₂]
      rw [Finset.sum_eq_single β₁]
      · rw [integral_const_mul, integral_quad_monomial]
        simp
      · intro β₂ _ hβ₂
        rw [integral_const_mul, integral_quad_monomial]
        simp [Ne.symm hβ₂]
      · intro hβ; exact absurd (Finset.mem_univ β₁) hβ
    · intro α₂ _ hα₂
      rw [MeasureTheory.integral_finsetSum _ fun β₂ _ ↦ hint γ α₁ β₁ α₂ β₂]
      refine Finset.sum_eq_zero fun β₂ _ ↦ ?_
      rw [integral_const_mul, integral_quad_monomial]
      simp [Ne.symm hα₂]
    · intro hα; exact absurd (Finset.mem_univ α₁) hα
  simp_rw [hterm]
  rw [lemma2_cpCriterion_eq_frobSq, tensorFrobSq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm

end Lemma1Gaussian

/-! ### Lemma 3: MTTKRP Identity and Closed-Form ALS Update (Section 3 & Appendix D) -/

section Lemma3ALS

/-- Equation (261): the auxiliary matrix `F(A, B)` coincides with the matricized tensor times
Khatri–Rao product (MTTKRP) `T_{(3)} (B ⊙ A)`. -/
theorem auxF_eq_mmMat3_mul_khatriRao {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K) :
    auxF A B = mmMat3 K P Q S * (B.khatriRao A) := by
  ext ⟨s, p⟩ r
  simp only [auxF_apply, Matrix.mul_apply, mmMat3_apply, mmTensor_apply, Matrix.khatriRao_apply,
    Fintype.sum_prod_type]
  have h1 :
      ∀ (q : Fin Q),
        (∑ s' : Fin S, ∑ p' : Fin P, ∑ q' : Fin Q,
          (if p' = p ∧ q' = q ∧ s' = s then (1 : K) else 0) *
            (B (q, s') r * A (p', q') r)) =
        A (p, q) r * B (q, s) r := by
    intro q
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp [mul_comm]
        · intro q' _ hq'; simp [hq']
        · intro hq; exact absurd (Finset.mem_univ q) hq
      · intro p' _ hp'; simp [hp']
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro s' _ hs'; simp [hs']
    · intro hs; exact absurd (Finset.mem_univ s) hs
  exact (Finset.sum_congr rfl fun q _ ↦ (h1 q).symm)

/-- The Gram–Hadamard matrix `G(A, B) = (B ⊙ A)ᵀ (B ⊙ A)` is always positive semidefinite
over `ℝ`. -/
theorem auxG_posSemidef {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) ℝ)
    (B : Matrix (Fin Q × Fin S) (Fin R) ℝ) :
    (auxG A B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, auxG_transpose]
  · simp only [star_trivial]
    rw [auxG_eq_transpose_khatriRao_mul, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
      Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Nonnegativity of the quadratic trace `tr(D G Dᵀ) ≥ 0` for any `D`. -/
theorem trace_mul_auxG_mul_transpose_nonneg {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) ℝ)
    (B : Matrix (Fin Q × Fin S) (Fin R) ℝ)
    (D : Matrix (Fin S × Fin P) (Fin R) ℝ) :
    0 ≤ Matrix.trace (D * auxG A B * Dᵀ) := by
  rw [← tensorFrobSq_cpTensor A B D, tensorFrobSq_eq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_self_nonneg _

/-- Quadratic expansion of `φ(A, B, C + D)` around `C`. -/
theorem cpCriterion_add {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C D : Matrix (Fin S × Fin P) (Fin R) K) :
    cpCriterion A B (C + D) =
      cpCriterion A B C + 2 * Matrix.trace ((C * auxG A B - auxF A B)ᵀ * D) +
        Matrix.trace (D * auxG A B * Dᵀ) := by
  have hsym : Matrix.trace (D * auxG A B * Cᵀ) = Matrix.trace (C * auxG A B * Dᵀ) := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, auxG_transpose, Matrix.mul_assoc]
  have hcross : Matrix.trace ((C * auxG A B)ᵀ * D) = Matrix.trace (C * auxG A B * Dᵀ) := by
    rw [Matrix.trace_mul_comm, ← Matrix.trace_transpose, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  simp only [cpCriterion_eq, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_add,
    Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, hsym, hcross]
  ring

/-- **Lemma 3 (Normal Equations Characterization)**: a matrix `C_hat` globally minimizes
`C ↦ φ(A, B, C)` over `ℝ` if and only if it satisfies the normal equations `C_hat G = F`. -/
theorem lemma3_isMin_iff {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) ℝ)
    (B : Matrix (Fin Q × Fin S) (Fin R) ℝ)
    (C_hat : Matrix (Fin S × Fin P) (Fin R) ℝ) :
    (∀ C, cpCriterion A B C_hat ≤ cpCriterion A B C) ↔ C_hat * auxG A B = auxF A B := by
  constructor
  · intro hmin
    set M := C_hat * auxG A B - auxF A B
    have hzero : Matrix.trace (Mᵀ * M) = 0 := by
      by_contra hne
      have hpos : 0 < Matrix.trace (Mᵀ * M) := by
        refine lt_of_le_of_ne ?_ (Ne.symm hne)
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      set q := Matrix.trace (M * auxG A B * Mᵀ)
      have hq : 0 ≤ q := trace_mul_auxG_mul_transpose_nonneg A B M
      let t : ℝ := -Matrix.trace (Mᵀ * M) / (q + 1)
      have hstep := hmin (C_hat + t • M)
      rw [cpCriterion_add] at hstep
      have hlin : Matrix.trace (Mᵀ * (t • M)) = t * Matrix.trace (Mᵀ * M) := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have hquad : Matrix.trace ((t • M) * auxG A B * (t • M)ᵀ) = t ^ 2 * q := by
        simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, q]
        ring
      rw [hlin, hquad] at hstep
      have hneg : 2 * (t * Matrix.trace (Mᵀ * M)) + t ^ 2 * q < 0 := by
        have hden : 0 < q + 1 := by linarith
        have hcalc :
            2 * (t * Matrix.trace (Mᵀ * M)) + t ^ 2 * q =
              -(Matrix.trace (Mᵀ * M) ^ 2) * (q + 2) / (q + 1) ^ 2 := by
          simp only [t]
          field_simp
          ring
        rw [hcalc]
        exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      linarith
    have hM0 : M = 0 := by
      ext i j
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] at hzero
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _).mp hzero j (Finset.mem_univ j)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        mul_self_nonneg _).mp h1 i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp h2
    exact sub_eq_zero.mp hM0
  · intro heq C
    have hC : C = C_hat + (C - C_hat) := by abel
    rw [hC, cpCriterion_add, heq, sub_self, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.trace_zero, mul_zero, add_zero]
    linarith [trace_mul_auxG_mul_transpose_nonneg A B (C - C_hat)]

/-- **Lemma 3** (eqs. (250) and (255), Appendix D): when `G(A, B)` is invertible (equivalently
positive definite), `C_hat = F G⁻¹ = T_{(3)}(B ⊙ A) G⁻¹` is the unique global minimizer of
`C ↦ φ(A, B, C)`. -/
theorem lemma3_minimizer {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) ℝ)
    (B : Matrix (Fin Q × Fin S) (Fin R) ℝ)
    (hG : IsUnit (auxG A B).det) :
    let C_hat := auxF A B * (auxG A B)⁻¹
    (∀ C, cpCriterion A B C_hat ≤ cpCriterion A B C) ∧
      (∀ C, (∀ C', cpCriterion A B C ≤ cpCriterion A B C') → C = C_hat) ∧
      C_hat = mmMat3 ℝ P Q S * (B.khatriRao A) * (auxG A B)⁻¹ := by
  intro C_hat
  have hmul : C_hat * auxG A B = auxF A B := by
    simp only [C_hat, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG, Matrix.mul_one]
  refine ⟨(lemma3_isMin_iff A B C_hat).mpr hmul, ?_, ?_⟩
  · intro C hC
    have hCG := (lemma3_isMin_iff A B C).mp hC
    calc C = C * (auxG A B * (auxG A B)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hG, Matrix.mul_one]
      _ = (C * auxG A B) * (auxG A B)⁻¹ := by rw [Matrix.mul_assoc]
      _ = C_hat := by rw [hCG]
  · simp only [C_hat, auxF_eq_mmMat3_mul_khatriRao]

/-- Witness for Formalization Notes: `G(A, B)` is always positive semidefinite but need not be
positive definite (nor invertible), even for nonzero factor matrices `A, B` of size `4 × 2`. -/
theorem auxG_not_always_posDef :
    ∃ (A : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ),
      A ≠ 0 ∧ B ≠ 0 ∧ (auxG A B).det = 0 ∧ ¬ (auxG A B).PosDef := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let B : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hG : auxG A B = Matrix.of fun _ _ ↦ (16 : ℝ) := by
    ext r₁ r₂
    simp only [auxG_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, A, B,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h (0, 0)) 0
    simp [A] at this
  · intro h
    have := congrFun (congrFun h (0, 0)) 0
    simp [B] at this
  · rw [hG, Matrix.det_fin_two]
    norm_num
  · intro hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![1, -1]) (by
      intro h; have := congrFun h 0; norm_num at this)
    rw [hG] at hpos
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hpos

end Lemma3ALS

/-! ### Lemma 4: Signature-Augmented Least-Squares Minimizer (Section 4.3 & Appendix D) -/

section Lemma4Augmented

/-- Vectorized quadratic identity `tr(C G Cᵀ) = (vec C)ᵀ (G ⊗ I_{PS}) (vec C)`
(Appendix D, eq. (716)). -/
theorem trace_mul_auxG_mul_transpose_eq_kronecker {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    Matrix.trace (C * auxG A B * Cᵀ) =
      vecMat C ⬝ᵥ
        ((auxG A B ⊗ₖ (1 : Matrix (Fin S × Fin P) (Fin S × Fin P) K)) *ᵥ vecMat C) := by
  have hinner :
      ∀ (r₁ : Fin R) (sp₁ : Fin S × Fin P),
        ∑ r₂ : Fin R, ∑ sp₂ : Fin S × Fin P,
          auxG A B r₁ r₂ * (1 : Matrix (Fin S × Fin P) (Fin S × Fin P) K) sp₁ sp₂ * C sp₂ r₂ =
        ∑ r₂ : Fin R, auxG A B r₁ r₂ * C sp₁ r₂ := by
    intro r₁ sp₁
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [Finset.sum_eq_single sp₁]
    · simp
    · intro sp₂ _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ sp₁) hmem
  have hRHS :
      vecMat C ⬝ᵥ
          ((auxG A B ⊗ₖ (1 : Matrix (Fin S × Fin P) (Fin S × Fin P) K)) *ᵥ vecMat C) =
        ∑ r₁ : Fin R, ∑ sp₁ : Fin S × Fin P,
          C sp₁ r₁ * ∑ r₂ : Fin R, auxG A B r₁ r₂ * C sp₁ r₂ := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun sp₁ _ ↦ ?_
    rw [vecMat_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, vecMat_apply]
    rw [hinner r₁ sp₁]
  rw [hRHS]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  trans (∑ sp₁ : Fin S × Fin P, ∑ r₁ : Fin R, ∑ r₂ : Fin R,
      C sp₁ r₁ * auxG A B r₁ r₂ * C sp₁ r₂)
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Vectorized quadratic identity for the signature penalty term (Appendix D, eq. (741)):
`∑ r, w_r s_r² = (vec C)ᵀ diag(vec F) (diag(w) ⊗ 1_{PS,PS}) diag(vec F) (vec C)`. -/
theorem sum_weight_mul_signature_sq_eq {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    (w : Fin R → K) :
    (∑ r : Fin R, w r * signature A B C r ^ 2) =
      vecMat C ⬝ᵥ
        ((Matrix.diagonal (vecMat (auxF A B)) *
          (Matrix.diagonal w ⊗ₖ onesMat (Fin S × Fin P) (Fin S × Fin P) K) *
          Matrix.diagonal (vecMat (auxF A B))) *ᵥ vecMat C) := by
  have hRHS :
      vecMat C ⬝ᵥ
          ((Matrix.diagonal (vecMat (auxF A B)) *
            (Matrix.diagonal w ⊗ₖ onesMat (Fin S × Fin P) (Fin S × Fin P) K) *
            Matrix.diagonal (vecMat (auxF A B))) *ᵥ vecMat C) =
        ∑ r : Fin R, ∑ sp₁ : Fin S × Fin P,
          C sp₁ r *
            (auxF A B sp₁ r *
              (w r * ∑ sp₂ : Fin S × Fin P, auxF A B sp₂ r * C sp₂ r)) := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun sp₁ _ ↦ ?_
    rw [vecMat_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
      vecMat_apply]
    congr 1
    congr 1
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r]
    · simp only [Matrix.mul_diagonal, Matrix.kroneckerMap_apply, Matrix.diagonal_apply_eq,
        onesMat_apply, mul_one, vecMat_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · intro r₂ _ hr₂
      refine Finset.sum_eq_zero fun sp₂ _ ↦ ?_
      simp [Matrix.mul_diagonal, Matrix.kroneckerMap_apply, Ne.symm hr₂]
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  rw [hRHS]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [signature_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sp₁ _ ↦ by ring

/-- Quadratic normal-form expansion of the signature-augmented criterion `φ_aug(A, B, C)`
(Appendix D, eqs. (716), (729)–(741)). -/
theorem augCriterion_quadratic_form {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    (s₀ w : Fin R → K) :
    augCriterion A B C s₀ w =
      ((P * Q * S : ℕ) : K) + (∑ r : Fin R, w r * s₀ r ^ 2) -
        2 * (augSystemRhs A B s₀ w ⬝ᵥ vecMat C) +
        (vecMat C ⬝ᵥ (augSystemMat A B w *ᵥ vecMat C)) := by
  have hlin :
      augSystemRhs A B s₀ w ⬝ᵥ vecMat C =
        Matrix.trace ((auxF A B)ᵀ * C) +
          ∑ r : Fin R, w r * s₀ r * signature A B C r := by
    rw [augSystemRhs_eq, dotProduct, Fintype.sum_prod_type]
    simp only [vecMat_apply, Matrix.add_apply, Matrix.mul_diagonal, add_mul,
      Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [signature_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun sp _ ↦ by ring
  have hquad :
      vecMat C ⬝ᵥ (augSystemMat A B w *ᵥ vecMat C) =
        Matrix.trace (C * auxG A B * Cᵀ) +
          ∑ r : Fin R, w r * signature A B C r ^ 2 := by
    rw [augSystemMat_eq, Matrix.add_mulVec, dotProduct_add,
      ← trace_mul_auxG_mul_transpose_eq_kronecker, ← sum_weight_mul_signature_sq_eq]
  rw [augCriterion_eq, cpCriterion_eq, hlin, hquad]
  have hexp :
      ∑ r : Fin R, w r * (s₀ r - signature A B C r) ^ 2 =
        (∑ r : Fin R, w r * s₀ r ^ 2) -
          2 * (∑ r : Fin R, w r * s₀ r * signature A B C r) +
          (∑ r : Fin R, w r * signature A B C r ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hexp]
  ring

/-- Symmetry of the augmented normal-equations matrix `augSystemMat A B w`. -/
theorem augSystemMat_transpose {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (w : Fin R → K) :
    (augSystemMat A B w)ᵀ = augSystemMat A B w := by
  have h1 : (onesMat (Fin S × Fin P) (Fin S × Fin P) K)ᵀ =
      onesMat (Fin S × Fin P) (Fin S × Fin P) K := by
    ext i j; simp [onesMat_apply]
  have hk1 : (auxG A B ⊗ₖ (1 : Matrix (Fin S × Fin P) (Fin S × Fin P) K))ᵀ =
      auxG A B ⊗ₖ (1 : Matrix (Fin S × Fin P) (Fin S × Fin P) K) := by
    rw [← Matrix.kroneckerMap_transpose, auxG_transpose, Matrix.transpose_one]
  have hk2 : (Matrix.diagonal w ⊗ₖ onesMat (Fin S × Fin P) (Fin S × Fin P) K)ᵀ =
      Matrix.diagonal w ⊗ₖ onesMat (Fin S × Fin P) (Fin S × Fin P) K := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.diagonal_transpose, h1]
  rw [augSystemMat_eq, Matrix.transpose_add, hk1, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, hk2, Matrix.mul_assoc]

/-- For nonnegative weights `w ≥ 0`, the quadratic form `vᵀ M v` of `augSystemMat A B w` is
nonnegative for all vectors `v`. -/
theorem dotProduct_augSystemMat_mulVec_nonneg {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) ℝ)
    (B : Matrix (Fin Q × Fin S) (Fin R) ℝ)
    {w : Fin R → ℝ} (hw : ∀ r, 0 ≤ w r)
    (v : Fin R × (Fin S × Fin P) → ℝ) :
    0 ≤ v ⬝ᵥ (augSystemMat A B w *ᵥ v) := by
  let D := unvecMat v
  have hv : v = vecMat D := (vecMat_unvecMat v).symm
  rw [hv, augSystemMat_eq, Matrix.add_mulVec, dotProduct_add,
    ← trace_mul_auxG_mul_transpose_eq_kronecker, ← sum_weight_mul_signature_sq_eq]
  exact add_nonneg (trace_mul_auxG_mul_transpose_nonneg A B D)
    (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r) (sq_nonneg _))

/-- For nonnegative weights `w ≥ 0`, the augmented system matrix `augSystemMat A B w` is positive
semidefinite. -/
theorem augSystemMat_posSemidef {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) ℝ)
    (B : Matrix (Fin Q × Fin S) (Fin R) ℝ)
    {w : Fin R → ℝ} (hw : ∀ r, 0 ≤ w r) :
    (augSystemMat A B w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ by simpa using dotProduct_augSystemMat_mulVec_nonneg A B hw v⟩
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, augSystemMat_transpose]

/-- If `G(A, B)` is positive definite and `w ≥ 0`, then the augmented system matrix
`augSystemMat A B w` is positive definite (and hence invertible). -/
theorem augSystemMat_posDef_of_auxG_posDef {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) ℝ)
    (B : Matrix (Fin Q × Fin S) (Fin R) ℝ)
    {w : Fin R → ℝ} (hw : ∀ r, 0 ≤ w r) (hG : (auxG A B).PosDef) :
    (augSystemMat A B w).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(augSystemMat_posSemidef A B hw).isHermitian, fun v hv ↦ ?_⟩
  let D := unvecMat v
  have hvD : v = vecMat D := (vecMat_unvecMat v).symm
  have hDne : ∃ sp : Fin S × Fin P, D sp ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    funext ⟨r, sp⟩
    have := congrFun (hall sp) r
    simpa [D] using this
  obtain ⟨sp₀, hsp₀⟩ := hDne
  have htrPos : 0 < Matrix.trace (D * auxG A B * Dᵀ) := by
    have hrow : ∀ sp : Fin S × Fin P,
        (D * auxG A B * Dᵀ) sp sp = (D sp) ⬝ᵥ (auxG A B *ᵥ D sp) := by
      intro sp
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ by ring
    simp only [Matrix.trace, Matrix.diag_apply, hrow]
    refine Finset.sum_pos' (fun sp _ ↦ ?_) ⟨sp₀, Finset.mem_univ sp₀, ?_⟩
    · simpa using hG.posSemidef.dotProduct_mulVec_nonneg (D sp)
    · simpa using hG.dotProduct_mulVec_pos hsp₀
  have hpen : 0 ≤ ∑ r : Fin R, w r * signature A B D r ^ 2 :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r) (sq_nonneg _)
  have hval :
      star v ⬝ᵥ (augSystemMat A B w *ᵥ v) =
        Matrix.trace (D * auxG A B * Dᵀ) + ∑ r : Fin R, w r * signature A B D r ^ 2 := by
    simp only [star_trivial]
    rw [hvD, augSystemMat_eq, Matrix.add_mulVec, dotProduct_add,
      ← trace_mul_auxG_mul_transpose_eq_kronecker, ← sum_weight_mul_signature_sq_eq]
  linarith

/-- **Lemma 4 (Normal Equations Characterization)**: for nonnegative weights `w ≥ 0`, a matrix
`C_hat` globally minimizes `C ↦ augCriterion A B C s₀ w` if and only if
`augSystemMat A B w *ᵥ vecMat C_hat = augSystemRhs A B s₀ w`. -/
theorem lemma4_isMin_iff {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) ℝ)
    (B : Matrix (Fin Q × Fin S) (Fin R) ℝ)
    (s₀ : Fin R → ℝ) {w : Fin R → ℝ} (hw : ∀ r, 0 ≤ w r)
    (C_hat : Matrix (Fin S × Fin P) (Fin R) ℝ) :
    (∀ C, augCriterion A B C_hat s₀ w ≤ augCriterion A B C s₀ w) ↔
      augSystemMat A B w *ᵥ vecMat C_hat = augSystemRhs A B s₀ w := by
  set M := augSystemMat A B w
  set b := augSystemRhs A B s₀ w
  have hM_sym : Mᵀ = M := augSystemMat_transpose A B w
  have hstep :
      ∀ (C D : Matrix (Fin S × Fin P) (Fin R) ℝ),
        augCriterion A B (C + D) s₀ w =
          augCriterion A B C s₀ w + 2 * ((M *ᵥ vecMat C - b) ⬝ᵥ vecMat D) +
            (vecMat D ⬝ᵥ (M *ᵥ vecMat D)) := by
    intro C D
    have hvec : vecMat (C + D) = vecMat C + vecMat D := by
      funext ⟨r, sp⟩; simp [vecMat_apply]
    have hcross : vecMat D ⬝ᵥ (M *ᵥ vecMat C) = vecMat C ⬝ᵥ (M *ᵥ vecMat D) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_sym, dotProduct_comm]
    rw [augCriterion_quadratic_form, augCriterion_quadratic_form, hvec,
      dotProduct_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      sub_dotProduct, hcross]
    have hcomm : (M *ᵥ vecMat C) ⬝ᵥ vecMat D = vecMat D ⬝ᵥ (M *ᵥ vecMat C) :=
      dotProduct_comm _ _
    rw [hcomm, hcross]
    ring
  constructor
  · intro hmin
    set g := M *ᵥ vecMat C_hat - b
    have hg0 : g ⬝ᵥ g = 0 := by
      by_contra hne
      have hpos : 0 < g ⬝ᵥ g := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        (Ne.symm hne)
      set q := g ⬝ᵥ (M *ᵥ g)
      have hq : 0 ≤ q := dotProduct_augSystemMat_mulVec_nonneg A B hw g
      let t : ℝ := -(g ⬝ᵥ g) / (q + 1)
      let D := unvecMat (t • g)
      have hD : vecMat D = t • g := vecMat_unvecMat _
      have hineq := hmin (C_hat + D)
      rw [hstep, hD, dotProduct_smul, smul_eq_mul, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, smul_eq_mul] at hineq
      have hneg : 2 * (t * (g ⬝ᵥ g)) + t * (t * q) < 0 := by
        have hden : 0 < q + 1 := by linarith
        have hcalc : 2 * (t * (g ⬝ᵥ g)) + t * (t * q) = -(g ⬝ᵥ g) ^ 2 * (q + 2) / (q + 1) ^ 2 := by
          simp only [t]
          field_simp
          ring
        rw [hcalc]
        exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      linarith
    have hg : g = 0 := by
      funext i
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp hg0 i
        (Finset.mem_univ i)
      exact mul_self_eq_zero.mp h1
    exact sub_eq_zero.mp hg
  · intro heq C
    have hC : C = C_hat + (C - C_hat) := by abel
    rw [hC, hstep, heq, sub_self, zero_dotProduct, mul_zero, add_zero]
    linarith [dotProduct_augSystemMat_mulVec_nonneg A B hw (vecMat (C - C_hat))]

/-- **Lemma 4** (eqs. (420)–(421), Appendix D): for nonnegative weights `w ≥ 0`, whenever the
augmented system matrix `M = augSystemMat A B w` is invertible (in particular whenever `G(A, B)`
is positive definite), `vec(C_hat) = M⁻¹ *ᵥ b` gives the unique global minimizer of the
signature-augmented criterion `C ↦ augCriterion A B C s₀ w`. -/
theorem lemma4_minimizer {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) ℝ)
    (B : Matrix (Fin Q × Fin S) (Fin R) ℝ)
    (s₀ : Fin R → ℝ) {w : Fin R → ℝ} (hw : ∀ r, 0 ≤ w r)
    (hM : IsUnit (augSystemMat A B w).det) :
    let C_hat := unvecMat ((augSystemMat A B w)⁻¹ *ᵥ augSystemRhs A B s₀ w)
    (∀ C, augCriterion A B C_hat s₀ w ≤ augCriterion A B C s₀ w) ∧
      (∀ C, (∀ C', augCriterion A B C s₀ w ≤ augCriterion A B C' s₀ w) → C = C_hat) := by
  intro C_hat
  have hsol : augSystemMat A B w *ᵥ vecMat C_hat = augSystemRhs A B s₀ w := by
    simp only [C_hat, vecMat_unvecMat, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM,
      Matrix.one_mulVec]
  refine ⟨(lemma4_isMin_iff A B s₀ hw C_hat).mpr hsol, ?_⟩
  intro C hC
  have hCsol := (lemma4_isMin_iff A B s₀ hw C).mp hC
  have hvec : vecMat C = vecMat C_hat := by
    calc vecMat C = ((augSystemMat A B w)⁻¹ * augSystemMat A B w) *ᵥ vecMat C := by
          rw [Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]
      _ = (augSystemMat A B w)⁻¹ *ᵥ (augSystemMat A B w *ᵥ vecMat C) := by
          rw [Matrix.mulVec_mulVec]
      _ = (augSystemMat A B w)⁻¹ *ᵥ augSystemRhs A B s₀ w := by rw [hCsol]
      _ = vecMat C_hat := by simp [C_hat]
  rw [← unvecMat_vecMat C, hvec, unvecMat_vecMat]

end Lemma4Augmented

end Papers.arxiv_2104_05323
