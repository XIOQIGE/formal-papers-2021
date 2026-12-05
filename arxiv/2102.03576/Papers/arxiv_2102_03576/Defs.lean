module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cui Chen, Ya Wang, and Yu-Xia Liang, "On
   quasi-similarity of multiplication operator on the weighted Bergman space in the unit ball",
   arXiv:2102.03576, https://arxiv.org/abs/2102.03576. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnitBallSpace.BesovDirichlet
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Weighted Bergman Space Definitions, Orthonormal Basis, and Multiplication Operators

This module defines the multi-index operations, the probability-normalized weighted Bergman
measure, the monomial orthonormal basis of `Complex.WeightedBallBergmanSpace N α`, the bounded
multiplication operators `M_{z^n}` and `M_z`, the finite Hilbert-space direct sum
`⨁_1^{∏ n_i} M_z`, and the notions of quasi-invertibility and quasi-similarity on complex
Hilbert spaces.

## Main declarations

- `Papers.arxiv_2102_03576.multiAbs`, `multiFact`, `multiAddMul`, `RemainderIndex`:
  multi-index operations and the finite remainder index set `{j < n}` of cardinality `∏ i, n i`.
- `Papers.arxiv_2102_03576.probWeightedBallMeasure`, `integral_monomial_mul_conj_prob`:
  probability-normalized weighted volume measure `dv_α` on `𝔹_N` and the monomial inner-product
  formula.
- `Papers.arxiv_2102_03576.monomialElement`, `monomialBasisVec`, `monomialHilbertBasis`:
  monomials and the orthonormal basis `{e_k : k ∈ ℕ^N}` of `Complex.WeightedBallBergmanSpace N α`.
- `Papers.arxiv_2102_03576.monomialBallSupSq`, `monomialBallSup`:
  sharp supremum of `|z^m|` on the Euclidean unit ball `𝔹_N`.
- `Papers.arxiv_2102_03576.mulMonomialOp`, `mulZOp`, `directSumMulZOp`:
  bounded multiplication operators `M_{z^m}`, `M_z = M_{z_1 ⋯ z_N}`, and `⨁_1^{∏ n_i} M_z`.
- `Papers.arxiv_2102_03576.QuasiInvertible`, `QuasiSimilar`:
  quasi-invertible bounded linear operators and quasi-similarity.

## Source correspondence

- `similarity.tex:60-80` (`arXiv:2102.03576`): multi-index notation, weighted Bergman space
  `A_α^2(𝔹_N)`, monomial inner products, and orthonormal basis `{e_k}`.
- `similarity.tex:91` (`arXiv:2102.03576`): definitions of quasi-invertibility and
  quasi-similarity.

## Formalization Notes

None in this module (the disproof of Theorem 1 is in `Disproof.lean`).
-/

public section

namespace Papers.arxiv_2102_03576

open Complex MeasureTheory Filter
open PaperLib
open scoped BigOperators InnerProductSpace ENNReal

/-! ### Multi-Index Operations and Remainder Indices -/

section MultiIndex

/-- The length `|k| = ∑ i, k i` of a multi-index `k : Fin N → ℕ`. -/
def multiAbs {N : ℕ} (k : Fin N → ℕ) : ℕ :=
  ∑ i : Fin N, k i

/-- Definitional unfolding of `multiAbs`. -/
theorem multiAbs_def {N : ℕ} (k : Fin N → ℕ) :
    multiAbs k = ∑ i : Fin N, k i := by
  rw [multiAbs]

@[simp]
theorem multiAbs_zero (N : ℕ) : multiAbs (0 : Fin N → ℕ) = 0 := by
  simp [multiAbs_def]

@[simp]
theorem multiAbs_add {N : ℕ} (k m : Fin N → ℕ) :
    multiAbs (k + m) = multiAbs k + multiAbs m := by
  simp [multiAbs_def, Finset.sum_add_distrib]

/-- The multi-index factorial `k! = ∏ i, (k i)!`. -/
def multiFact {N : ℕ} (k : Fin N → ℕ) : ℕ :=
  ∏ i : Fin N, (k i).factorial

/-- Definitional unfolding of `multiFact`. -/
theorem multiFact_def {N : ℕ} (k : Fin N → ℕ) :
    multiFact k = ∏ i : Fin N, (k i).factorial := by
  rw [multiFact]

@[simp]
theorem multiFact_zero (N : ℕ) : multiFact (0 : Fin N → ℕ) = 1 := by
  simp [multiFact_def]

/-- Multi-index factorial is always strictly positive. -/
theorem multiFact_pos {N : ℕ} (k : Fin N → ℕ) : 0 < multiFact k := by
  rw [multiFact_def]
  exact Finset.prod_pos fun i _ ↦ Nat.factorial_pos (k i)

/-- Componentwise affine shift `nk + j` of multi-indices. -/
def multiAddMul {N : ℕ} (n k j : Fin N → ℕ) (i : Fin N) : ℕ :=
  n i * k i + j i

/-- Definitional unfolding of `multiAddMul`. -/
theorem multiAddMul_def {N : ℕ} (n k j : Fin N → ℕ) :
    multiAddMul n k j = fun i ↦ n i * k i + j i := by
  funext i
  rw [multiAddMul]

@[simp]
theorem multiAddMul_apply {N : ℕ} (n k j : Fin N → ℕ) (i : Fin N) :
    multiAddMul n k j i = n i * k i + j i := by
  rw [multiAddMul]

/-- The all-ones multi-index `(1, 1, ..., 1) : Fin N → ℕ`. -/
def oneMultiIndex (N : ℕ) (_i : Fin N) : ℕ := 1

/-- Definitional unfolding of `oneMultiIndex`. -/
theorem oneMultiIndex_def (N : ℕ) :
    oneMultiIndex N = fun _ ↦ 1 := by
  funext i
  rw [oneMultiIndex]

@[simp]
theorem oneMultiIndex_apply (N : ℕ) (i : Fin N) :
    oneMultiIndex N i = 1 := by
  rw [oneMultiIndex]

@[simp]
theorem multiAbs_oneMultiIndex (N : ℕ) :
    multiAbs (oneMultiIndex N) = N := by
  simp [multiAbs_def, oneMultiIndex_def]

/-- The finite set of remainder multi-indices `j = (j_1, ..., j_N)` with `j_i < n_i`. -/
abbrev RemainderIndex {N : ℕ} (n : Fin N → ℕ) : Type :=
  {j : Fin N → ℕ // ∀ i : Fin N, j i < n i}

/-- Explicit equivalence between `RemainderIndex n` and `∀ i : Fin N, Fin (n i)`. -/
def remainderIndexEquiv {N : ℕ} (n : Fin N → ℕ) :
    RemainderIndex n ≃ ∀ i : Fin N, Fin (n i) where
  toFun j i := ⟨j.1 i, j.2 i⟩
  invFun f := ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem remainderIndexEquiv_apply {N : ℕ} (n : Fin N → ℕ)
    (j : RemainderIndex n) (i : Fin N) :
    (remainderIndexEquiv n j i).1 = j.1 i := by
  rw [remainderIndexEquiv]
  rfl

@[simp]
theorem remainderIndexEquiv_symm_apply {N : ℕ} (n : Fin N → ℕ)
    (f : ∀ i : Fin N, Fin (n i)) (i : Fin N) :
    ((remainderIndexEquiv n).symm f).1 i = (f i).1 := by
  rw [remainderIndexEquiv]
  rfl

/-- `Fintype` structure on `RemainderIndex n` inherited from `∀ i, Fin (n i)`. -/
noncomputable scoped instance instFintypeRemainderIndex {N : ℕ} (n : Fin N → ℕ) :
    Fintype (RemainderIndex n) :=
  Fintype.ofEquiv (∀ i : Fin N, Fin (n i)) (remainderIndexEquiv n).symm

/-- The cardinality of `RemainderIndex n` is `∏ i, n i`. -/
theorem card_remainderIndex {N : ℕ} (n : Fin N → ℕ) :
    Fintype.card (RemainderIndex n) = ∏ i : Fin N, n i := by
  rw [Fintype.card_congr (remainderIndexEquiv n), Fintype.card_pi]
  simp

/-- Equivalence between `RemainderIndex n` and `Fin (∏ i, n i)`. -/
noncomputable def remainderIndexEquivFin {N : ℕ} (n : Fin N → ℕ) :
    RemainderIndex n ≃ Fin (∏ i : Fin N, n i) :=
  (Fintype.equivFin (RemainderIndex n)).trans (finCongr (card_remainderIndex n))

/-- Uniqueness of Euclidean division by `n` componentwise on multi-indices. -/
theorem multiAddMul_inj {N : ℕ} {n : Fin N → ℕ}
    {k₁ k₂ : Fin N → ℕ} {j₁ j₂ : RemainderIndex n}
    (h : multiAddMul n k₁ j₁.1 = multiAddMul n k₂ j₂.1) :
    k₁ = k₂ ∧ j₁ = j₂ := by
  have hcoord : ∀ i, k₁ i = k₂ i ∧ j₁.1 i = j₂.1 i := fun i ↦ by
    have hi : n i * k₁ i + j₁.1 i = n i * k₂ i + j₂.1 i := by
      simpa [multiAddMul_apply] using congr_fun h i
    have hmod : j₁.1 i = j₂.1 i := by
      have h1 := congr_arg (· % n i) hi
      rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (j₁.2 i),
        Nat.mod_eq_of_lt (j₂.2 i)] at h1
      exact h1
    have hdiv : k₁ i = k₂ i := by
      have hni : 0 < n i := Nat.lt_of_le_of_lt (Nat.zero_le _) (j₁.2 i)
      have hmul : n i * k₁ i = n i * k₂ i := by omega
      exact Nat.eq_of_mul_eq_mul_left hni hmul
    exact ⟨hdiv, hmod⟩
  exact ⟨funext fun i ↦ (hcoord i).1, Subtype.ext (funext fun i ↦ (hcoord i).2)⟩

/-- Every multi-index decomposes uniquely as `nk + j` with `j < n` when `1 ≤ n i` for all `i`. -/
theorem exists_multiAddMul {N : ℕ} {n : Fin N → ℕ} (hn : ∀ i, 1 ≤ n i) (m : Fin N → ℕ) :
    ∃ (k : Fin N → ℕ) (j : RemainderIndex n), multiAddMul n k j.1 = m := by
  refine ⟨fun i ↦ m i / n i, ⟨fun i ↦ m i % n i, fun i ↦ Nat.mod_lt (m i) (hn i)⟩, ?_⟩
  ext i
  rw [multiAddMul_apply]
  exact Nat.div_add_mod (m i) (n i)

end MultiIndex

/-! ### Probability-Normalized Measure and Monomial Inner Products -/

section NormalizedMeasure

/-- The probability-normalized weighted volume measure `dv_α` on the unit ball `𝔹_N`, obtained
by dividing `Complex.weightedBallMeasure N α` by its total mass. -/
noncomputable def probWeightedBallMeasure (N : ℕ) (α : ℝ) :
    Measure (EuclideanSpace ℂ (Fin N)) :=
  (Complex.weightedBallMeasure N α Set.univ)⁻¹ • Complex.weightedBallMeasure N α

/-- Definitional unfolding of `probWeightedBallMeasure`. -/
theorem probWeightedBallMeasure_def (N : ℕ) (α : ℝ) :
    probWeightedBallMeasure N α =
      (Complex.weightedBallMeasure N α Set.univ)⁻¹ • Complex.weightedBallMeasure N α := by
  rw [probWeightedBallMeasure]

/-- Exact monomial inner-product formula with respect to `probWeightedBallMeasure N α`
(`similarity.tex:75-79`). -/
theorem integral_monomial_mul_conj_prob {N : ℕ} {α : ℝ} (hα : -1 < α)
    (k m : Fin N → ℕ) :
    ∫ z : EuclideanSpace ℂ (Fin N),
      (∏ i, z i ^ k i) * (starRingEnd ℂ) (∏ i, z i ^ m i) ∂probWeightedBallMeasure N α =
      if k = m then
        (((multiFact k : ℝ) * Real.Gamma ((N : ℝ) + α + 1) /
          Real.Gamma ((N : ℝ) + (multiAbs k : ℕ) + α + 1) : ℝ) : ℂ)
      else 0 := by
  rw [probWeightedBallMeasure_def, integral_smul_measure]
  rw [Complex.weightedBallMeasure_univ hα]
  have hw0 : 0 < Complex.monomialWeight N α 0 := Complex.monomialWeight_pos hα 0
  have hinv : ((ENNReal.ofReal (Complex.monomialWeight N α 0))⁻¹).toReal =
      (Complex.monomialWeight N α 0)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hw0.le]
  rw [hinv]
  split_ifs with hkm
  · subst hkm
    have hint : ∫ z : EuclideanSpace ℂ (Fin N),
        (∏ i, z i ^ k i) * (starRingEnd ℂ) (∏ i, z i ^ k i) ∂Complex.weightedBallMeasure N α =
        ((Complex.monomialWeight N α k : ℝ) : ℂ) := by
      have heq : (fun z : EuclideanSpace ℂ (Fin N) ↦
          (∏ i, z i ^ k i) * (starRingEnd ℂ) (∏ i, z i ^ k i)) =
          fun z ↦ ((‖∏ i, z i ^ k i‖ ^ 2 : ℝ) : ℂ) := by
        ext z
        rw [Complex.mul_conj', Complex.ofReal_pow]
      rw [heq, integral_complex_ofReal,
        Complex.integral_norm_monomial_sq_weightedBallMeasure N hα k]
    rw [hint, Complex.real_smul]
    norm_cast
    rw [Complex.monomialWeight_zero_alpha, Complex.monomialWeight_def, multiFact_def, multiAbs_def]
    have hnf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hk0 : (0 : ℝ) ≤ ((∑ i : Fin N, k i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hG1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma ((N : ℝ) + α + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma ((N : ℝ) + ((∑ i : Fin N, k i : ℕ) : ℝ) + α + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [Nat.cast_add, Nat.cast_prod]
    field_simp [hnf, hG1, hG2, hG3]
  · rw [Complex.integral_monomial_mul_conj_weightedBallMeasure_eq_zero α hkm, smul_zero]

end NormalizedMeasure

/-! ### Monomial Orthonormal Basis of `Complex.WeightedBallBergmanSpace` -/

section MonomialBasis

/-- Every monomial `z ↦ ∏ i, z i ^ k i` is holomorphic on `Complex.unitBall N`. -/
theorem differentiableOn_monomial {N : ℕ} (k : Fin N → ℕ) :
    DifferentiableOn ℂ (fun z : EuclideanSpace ℂ (Fin N) ↦ ∏ i, z i ^ k i)
      (Complex.unitBall N) := by
  have hd : ∀ s : Finset (Fin N),
      Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin N) ↦ ∏ i ∈ s, z i ^ k i) := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp [differentiable_const]
    · intro a t hat ht
      have hprod : (fun z : EuclideanSpace ℂ (Fin N) ↦ ∏ i ∈ insert a t, z i ^ k i) =
          fun z ↦ (z a ^ k a) * ∏ i ∈ t, z i ^ k i := by
        ext z; exact Finset.prod_insert hat
      rw [hprod]
      exact (((EuclideanSpace.proj (𝕜 := ℂ) a).differentiable).pow (k a)).mul ht
  exact (hd Finset.univ).differentiableOn

/-- The monomial `z ↦ z^k` viewed as an element of `Complex.WeightedBallBergmanSpace N α`. -/
noncomputable def monomialElement {N : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin N → ℕ) :
    Complex.WeightedBallBergmanSpace N α :=
  Complex.WeightedBallBergmanSpace.of (fun z ↦ ∏ i, z i ^ k i) (differentiableOn_monomial k)
    (Complex.memLp_monomial_weightedBallMeasure hα k)

/-- Definitional unfolding of `monomialElement`. -/
theorem monomialElement_def {N : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin N → ℕ) :
    monomialElement hα k =
      Complex.WeightedBallBergmanSpace.of (fun z ↦ ∏ i, z i ^ k i)
        (differentiableOn_monomial k) (Complex.memLp_monomial_weightedBallMeasure hα k) := by
  rw [monomialElement]

@[simp]
theorem representative_monomialElement {N : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin N → ℕ)
    {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ Complex.unitBall N) :
    Complex.WeightedBallBergmanSpace.representative (monomialElement hα k) z =
      ∏ i, z i ^ k i := by
  rw [monomialElement_def]
  exact Complex.WeightedBallBergmanSpace.representative_of _ _ _ hz

/-- Taylor coefficient of `monomialElement hα k` at multi-index `m`. -/
theorem ballTaylorCoeff_monomialElement {N : ℕ} {α : ℝ} (hα : -1 < α)
    (k m : Fin N → ℕ) :
    Complex.ballTaylorCoeff (Complex.WeightedBallBergmanSpace.representative
      (monomialElement hα k)) m = if m = k then 1 else 0 := by
  have hcongr : Set.EqOn
      (Complex.WeightedBallBergmanSpace.representative (monomialElement hα k))
      (fun z ↦ ∏ i, z i ^ k i) (Metric.ball 0 1) := fun z hz ↦ by
    exact representative_monomialElement hα k (by rwa [Complex.unitBall_def])
  rw [Complex.ballTaylorCoeff_congr hcongr m, Complex.ballTaylorCoeff_monomial]

/-- Inner product of two monomials in `Complex.WeightedBallBergmanSpace N α`. -/
theorem inner_monomialElement {N : ℕ} {α : ℝ} (hα : -1 < α) (k m : Fin N → ℕ) :
    ⟪monomialElement hα k, monomialElement hα m⟫_ℂ =
      if k = m then ((Complex.monomialWeight N α k : ℝ) : ℂ) else 0 := by
  rw [Complex.WeightedBallBergmanSpace.inner_eq_tsum hα]
  have hterm : ∀ β : Fin N → ℕ,
      (starRingEnd ℂ) (Complex.ballTaylorCoeff
        (Complex.WeightedBallBergmanSpace.representative (monomialElement hα k)) β) *
      Complex.ballTaylorCoeff
        (Complex.WeightedBallBergmanSpace.representative (monomialElement hα m)) β *
      (Complex.monomialWeight N α β : ℂ) =
      if β = k then (if k = m then (Complex.monomialWeight N α k : ℂ) else 0) else 0 := by
    intro β
    rw [ballTaylorCoeff_monomialElement hα k β, ballTaylorCoeff_monomialElement hα m β]
    by_cases hbk : β = k
    · subst hbk
      by_cases hkm : β = m <;> simp [hkm]
    · simp [hbk]
  simp_rw [hterm, tsum_ite_eq]

/-- The `L²`-normalized monomial basis vector `e_k` in `Complex.WeightedBallBergmanSpace N α`. -/
noncomputable def monomialBasisVec {N : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin N → ℕ) :
    Complex.WeightedBallBergmanSpace N α :=
  (((Real.sqrt (Complex.monomialWeight N α k))⁻¹ : ℝ) : ℂ) • monomialElement hα k

/-- Definitional unfolding of `monomialBasisVec`. -/
theorem monomialBasisVec_def {N : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin N → ℕ) :
    monomialBasisVec hα k =
      (((Real.sqrt (Complex.monomialWeight N α k))⁻¹ : ℝ) : ℂ) • monomialElement hα k := by
  rw [monomialBasisVec]

@[simp]
theorem representative_monomialBasisVec {N : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin N → ℕ)
    {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ Complex.unitBall N) :
    Complex.WeightedBallBergmanSpace.representative (monomialBasisVec hα k) z =
      (((Real.sqrt (Complex.monomialWeight N α k))⁻¹ : ℝ) : ℂ) * ∏ i, z i ^ k i := by
  rw [monomialBasisVec_def, Complex.WeightedBallBergmanSpace.representative_smul _ _ hz,
    representative_monomialElement hα k hz]

/-- Inner product of `monomialBasisVec hα k` with any `u` extracts its normalized Taylor
coefficient. -/
theorem inner_monomialBasisVec_left {N : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin N → ℕ)
    (u : Complex.WeightedBallBergmanSpace N α) :
    ⟪monomialBasisVec hα k, u⟫_ℂ =
      Complex.ballTaylorCoeff (Complex.WeightedBallBergmanSpace.representative u) k *
        ((Real.sqrt (Complex.monomialWeight N α k) : ℝ) : ℂ) := by
  rw [monomialBasisVec_def, inner_smul_left, Complex.WeightedBallBergmanSpace.inner_eq_tsum hα]
  have hterm : ∀ β : Fin N → ℕ,
      (starRingEnd ℂ) (Complex.ballTaylorCoeff
        (Complex.WeightedBallBergmanSpace.representative (monomialElement hα k)) β) *
      Complex.ballTaylorCoeff (Complex.WeightedBallBergmanSpace.representative u) β *
      (Complex.monomialWeight N α β : ℂ) =
      if β = k then Complex.ballTaylorCoeff
        (Complex.WeightedBallBergmanSpace.representative u) k *
        (Complex.monomialWeight N α k : ℂ) else 0 := by
    intro β
    rw [ballTaylorCoeff_monomialElement hα k β]
    by_cases hbk : β = k
    · subst hbk; simp
    · simp [hbk]
  simp_rw [hterm, tsum_ite_eq]
  have hw : 0 < Complex.monomialWeight N α k := Complex.monomialWeight_pos hα k
  have hsqrt : Real.sqrt (Complex.monomialWeight N α k) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  rw [Complex.conj_ofReal]
  have hmul : (((Real.sqrt (Complex.monomialWeight N α k))⁻¹ : ℝ) : ℂ) *
      (Complex.monomialWeight N α k : ℂ) =
      ((Real.sqrt (Complex.monomialWeight N α k) : ℝ) : ℂ) := by
    norm_cast
    have hsq : Real.sqrt (Complex.monomialWeight N α k) ^ 2 = Complex.monomialWeight N α k :=
      Real.sq_sqrt hw.le
    field_simp [hsqrt]
    exact hsq.symm
  calc
    (((Real.sqrt (Complex.monomialWeight N α k))⁻¹ : ℝ) : ℂ) *
        (Complex.ballTaylorCoeff (Complex.WeightedBallBergmanSpace.representative u) k *
          (Complex.monomialWeight N α k : ℂ))
      = Complex.ballTaylorCoeff (Complex.WeightedBallBergmanSpace.representative u) k *
          ((((Real.sqrt (Complex.monomialWeight N α k))⁻¹ : ℝ) : ℂ) *
            (Complex.monomialWeight N α k : ℂ)) := by ring
    _ = _ := by rw [hmul]

/-- The family `{e_k : k ∈ ℕ^N}` is orthonormal in `Complex.WeightedBallBergmanSpace N α`. -/
theorem orthonormal_monomialBasisVec {N : ℕ} {α : ℝ} (hα : -1 < α) :
    Orthonormal ℂ (monomialBasisVec (N := N) hα) := by
  rw [orthonormal_iff_ite]
  intro k m
  rw [monomialBasisVec_def, monomialBasisVec_def, inner_smul_left, inner_smul_right,
    inner_monomialElement hα k m]
  split_ifs with hkm
  · subst hkm
    have hw : 0 < Complex.monomialWeight N α k := Complex.monomialWeight_pos hα k
    have hsqrt : Real.sqrt (Complex.monomialWeight N α k) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
    rw [Complex.conj_ofReal]
    norm_cast
    field_simp [hsqrt]
    exact (Real.sq_sqrt hw.le).symm
  · simp

/-- The orthogonal complement of `span {e_k}` in `Complex.WeightedBallBergmanSpace N α` is `⊥`. -/
theorem orthogonal_span_monomialBasisVec_eq_bot {N : ℕ} {α : ℝ} (hα : -1 < α) :
    (Submodule.span ℂ (Set.range (monomialBasisVec (N := N) hα)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  have hcoeff : ∀ k : Fin N → ℕ,
      Complex.ballTaylorCoeff (Complex.WeightedBallBergmanSpace.representative u) k = 0 := by
    intro k
    have h0 : ⟪monomialBasisVec hα k, u⟫_ℂ = 0 :=
      hu (monomialBasisVec hα k) (Submodule.subset_span ⟨k, rfl⟩)
    rw [inner_monomialBasisVec_left hα k u] at h0
    have hsqrt : ((Real.sqrt (Complex.monomialWeight N α k) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Complex.monomialWeight_pos hα k)).ne'
    exact (mul_eq_zero.mp h0).resolve_right hsqrt
  have hnorm : ‖u‖ ^ 2 = 0 := by
    rw [Complex.WeightedBallBergmanSpace.norm_sq_eq_tsum hα u]
    simp [hcoeff]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- The canonical monomial orthonormal basis (`HilbertBasis`) of
`Complex.WeightedBallBergmanSpace N α` (`similarity.tex:80`). -/
noncomputable def monomialHilbertBasis {N : ℕ} {α : ℝ} (hα : -1 < α) :
    HilbertBasis (Fin N → ℕ) ℂ (Complex.WeightedBallBergmanSpace N α) := by
  have : CompleteSpace (Complex.WeightedBallBergmanSpace N α) :=
    (Complex.isClosed_weightedBallBergmanSubmodule (n := N) hα).completeSpace_coe
  exact HilbertBasis.mkOfOrthogonalEqBot (orthonormal_monomialBasisVec hα)
    (orthogonal_span_monomialBasisVec_eq_bot hα)

@[simp]
theorem monomialHilbertBasis_apply {N : ℕ} {α : ℝ} (hα : -1 < α) (k : Fin N → ℕ) :
    monomialHilbertBasis hα k = monomialBasisVec hα k := by
  have : CompleteSpace (Complex.WeightedBallBergmanSpace N α) :=
    (Complex.isClosed_weightedBallBergmanSubmodule (n := N) hα).completeSpace_coe
  rw [monomialHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

end MonomialBasis

/-! ### Sharp Supremum of `|z^m|` on the Unit Ball and Multiplication Operators -/

section MultiplicationOps

/-- The squared sharp supremum `∏ i, (m_i / |m|)^{m_i}` of `|z^m|^2` on the unit ball `𝔹_N`
(equal to `1` when `m = 0`). -/
noncomputable def monomialBallSupSq {N : ℕ} (m : Fin N → ℕ) : ℝ :=
  if multiAbs m = 0 then 1
  else ∏ i : Fin N, ((m i : ℝ) / (multiAbs m : ℝ)) ^ m i

/-- Definitional unfolding of `monomialBallSupSq`. -/
theorem monomialBallSupSq_def {N : ℕ} (m : Fin N → ℕ) :
    monomialBallSupSq m =
      if multiAbs m = 0 then 1
      else ∏ i : Fin N, ((m i : ℝ) / (multiAbs m : ℝ)) ^ m i := by
  rw [monomialBallSupSq]

/-- Nonnegativity of `monomialBallSupSq`. -/
theorem monomialBallSupSq_nonneg {N : ℕ} (m : Fin N → ℕ) : 0 ≤ monomialBallSupSq m := by
  rw [monomialBallSupSq_def]
  split_ifs
  · exact zero_le_one
  · exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (by positivity) _

/-- The sharp supremum `R_m = √(monomialBallSupSq m)` of `|z^m|` on `𝔹_N`. -/
noncomputable def monomialBallSup {N : ℕ} (m : Fin N → ℕ) : ℝ :=
  Real.sqrt (monomialBallSupSq m)

/-- Definitional unfolding of `monomialBallSup`. -/
theorem monomialBallSup_def {N : ℕ} (m : Fin N → ℕ) :
    monomialBallSup m = Real.sqrt (monomialBallSupSq m) := by
  rw [monomialBallSup]

/-- Nonnegativity of `monomialBallSup`. -/
theorem monomialBallSup_nonneg {N : ℕ} (m : Fin N → ℕ) : 0 ≤ monomialBallSup m :=
  Real.sqrt_nonneg _

/-- Pointwise sharp bound `‖∏ i, z_i^{m_i}‖ ^ 2 ≤ monomialBallSupSq m` for `z ∈ 𝔹_N`. -/
theorem norm_monomial_sq_le_monomialBallSupSq {N : ℕ} (m : Fin N → ℕ)
    {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ Complex.unitBall N) :
    ‖∏ i : Fin N, z i ^ m i‖ ^ 2 ≤ monomialBallSupSq m := by
  rw [Complex.unitBall_def, Metric.mem_ball, dist_zero_right] at hz
  rw [monomialBallSupSq_def]
  by_cases hm0 : multiAbs m = 0
  · simp only [hm0, ↓reduceIte]
    have hmi : ∀ i, m i = 0 := fun i ↦ by
      have hsum : ∑ j : Fin N, m j = 0 := by simpa [multiAbs_def] using hm0
      exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    simp [hmi]
  · simp only [hm0, ↓reduceIte]
    have hm_pos : (0 : ℝ) < (multiAbs m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    set s : Finset (Fin N) := Finset.univ.filter (fun i ↦ m i ≠ 0)
    have hsum_s : ∑ i ∈ s, (m i : ℝ) = (multiAbs m : ℝ) := by
      rw [multiAbs_def, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : m i = 0 <;> simp [h]
    have hw_nonneg : ∀ i ∈ s, 0 ≤ (m i : ℝ) / (multiAbs m : ℝ) := fun i _ ↦ by positivity
    have hw_sum : ∑ i ∈ s, (m i : ℝ) / (multiAbs m : ℝ) = 1 := by
      rw [← Finset.sum_div, hsum_s, div_self hm_pos.ne']
    have hval_nonneg : ∀ i ∈ s,
        0 ≤ ‖z i‖ ^ 2 / ((m i : ℝ) / (multiAbs m : ℝ)) := fun i _ ↦ by positivity
    have hamgm := Real.geom_mean_le_arith_mean_weighted s
      (fun i ↦ (m i : ℝ) / (multiAbs m : ℝ))
      (fun i ↦ ‖z i‖ ^ 2 / ((m i : ℝ) / (multiAbs m : ℝ)))
      hw_nonneg hw_sum hval_nonneg
    have harith : ∑ i ∈ s,
        ((m i : ℝ) / (multiAbs m : ℝ)) * (‖z i‖ ^ 2 / ((m i : ℝ) / (multiAbs m : ℝ))) ≤ 1 := by
      have hterm : ∀ i ∈ s,
          ((m i : ℝ) / (multiAbs m : ℝ)) * (‖z i‖ ^ 2 / ((m i : ℝ) / (multiAbs m : ℝ))) =
          ‖z i‖ ^ 2 := fun i hi ↦ by
        have hmi : m i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hwi : (m i : ℝ) / (multiAbs m : ℝ) ≠ 0 :=
          div_ne_zero (Nat.cast_ne_zero.mpr hmi) hm_pos.ne'
        exact mul_div_cancel₀ _ hwi
      rw [Finset.sum_congr rfl hterm]
      have hle_all : ∑ i ∈ s, ‖z i‖ ^ 2 ≤ ∑ i : Fin N, ‖z i‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
      have hball : ∑ i : Fin N, ‖z i‖ ^ 2 = ‖z‖ ^ 2 := by
        simpa [Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (‖z i‖))] using
          (EuclideanSpace.norm_sq_eq z).symm
      rw [hball] at hle_all
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      exact hle_all.trans hz2
    have hgeom_le : ∏ i ∈ s,
        (‖z i‖ ^ 2 / ((m i : ℝ) / (multiAbs m : ℝ))) ^ ((m i : ℝ) / (multiAbs m : ℝ)) ≤ 1 :=
      hamgm.trans harith
    have hpow : (∏ i ∈ s,
        (‖z i‖ ^ 2 / ((m i : ℝ) / (multiAbs m : ℝ))) ^ ((m i : ℝ) / (multiAbs m : ℝ))) ^
        (multiAbs m) ≤ 1 :=
      pow_le_one₀ (Finset.prod_nonneg fun i hi ↦ Real.rpow_nonneg (hval_nonneg i hi) _) hgeom_le
    rw [← Finset.prod_pow] at hpow
    have hprod_eq : ∏ i ∈ s,
        ((‖z i‖ ^ 2 / ((m i : ℝ) / (multiAbs m : ℝ))) ^ ((m i : ℝ) / (multiAbs m : ℝ))) ^
          (multiAbs m) =
        ∏ i ∈ s, (‖z i‖ ^ 2) ^ (m i) / ((m i : ℝ) / (multiAbs m : ℝ)) ^ (m i) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hval_nonneg i hi),
        div_mul_cancel₀ _ hm_pos.ne', Real.rpow_natCast, div_pow]
    rw [hprod_eq, Finset.prod_div_distrib] at hpow
    have hden_pos : 0 < ∏ i ∈ s, ((m i : ℝ) / (multiAbs m : ℝ)) ^ m i :=
      Finset.prod_pos fun i hi ↦ by
        have hmi : 0 < m i := Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
        exact pow_pos (div_pos (Nat.cast_pos.mpr hmi) hm_pos) _
    have hnum_le : ∏ i ∈ s, (‖z i‖ ^ 2) ^ m i ≤
        ∏ i ∈ s, ((m i : ℝ) / (multiAbs m : ℝ)) ^ m i :=
      (div_le_one hden_pos).mp hpow
    have hlhs : ‖∏ i : Fin N, z i ^ m i‖ ^ 2 = ∏ i ∈ s, (‖z i‖ ^ 2) ^ m i := by
      rw [norm_prod, ← Finset.prod_pow]
      have hprod_all : ∏ i : Fin N, ‖z i ^ m i‖ ^ 2 = ∏ i : Fin N, (‖z i‖ ^ 2) ^ m i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [norm_pow, ← pow_mul, ← pow_mul, mul_comm]
      rw [hprod_all]
      symm
      refine Finset.prod_subset (Finset.subset_univ s) fun i _ hi ↦ ?_
      have hmi : m i = 0 := by simpa [s] using hi
      simp [hmi]
    have hrhs : ∏ i : Fin N, ((m i : ℝ) / (multiAbs m : ℝ)) ^ m i =
        ∏ i ∈ s, ((m i : ℝ) / (multiAbs m : ℝ)) ^ m i := by
      symm
      refine Finset.prod_subset (Finset.subset_univ s) fun i _ hi ↦ ?_
      have hmi : m i = 0 := by simpa [s] using hi
      simp [hmi]
    rw [hlhs, hrhs]
    exact hnum_le

/-- Pointwise sharp bound `‖∏ i, z_i^{m_i}‖ ≤ monomialBallSup m` for `z ∈ 𝔹_N`. -/
theorem norm_monomial_le_monomialBallSup {N : ℕ} (m : Fin N → ℕ)
    {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ Complex.unitBall N) :
    ‖∏ i : Fin N, z i ^ m i‖ ≤ monomialBallSup m := by
  rw [monomialBallSup_def]
  exact Real.le_sqrt_of_sq_le (norm_monomial_sq_le_monomialBallSupSq m hz)

private lemma memLp_monomial_mul_representative {N : ℕ} {α : ℝ} (m : Fin N → ℕ)
    (u : Complex.WeightedBallBergmanSpace N α) :
    MemLp (fun z : EuclideanSpace ℂ (Fin N) ↦
      (∏ i, z i ^ m i) * Complex.WeightedBallBergmanSpace.representative u z)
      2 (Complex.weightedBallMeasure N α) := by
  have hmem := Complex.WeightedBallBergmanSpace.memLp_representative u
  have hcont : ContinuousOn (fun z : EuclideanSpace ℂ (Fin N) ↦
      (∏ i, z i ^ m i) * Complex.WeightedBallBergmanSpace.representative u z)
      (Metric.ball 0 1) := by
    rw [← Complex.unitBall_def]
    exact (differentiableOn_monomial m).continuousOn.mul
      (Complex.WeightedBallBergmanSpace.differentiableOn_representative u).continuousOn
  have hmeas : AEStronglyMeasurable (fun z : EuclideanSpace ℂ (Fin N) ↦
      (∏ i, z i ^ m i) * Complex.WeightedBallBergmanSpace.representative u z)
      (Complex.weightedBallMeasure N α) :=
    Complex.aestronglyMeasurable_weightedBallMeasure_of_continuousOn hcont
  refine (hmem.norm.const_mul (monomialBallSup m)).mono' hmeas ?_
  filter_upwards [Complex.ae_mem_ball_weightedBallMeasure N α] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (norm_monomial_le_monomialBallSup m (by rwa [Complex.unitBall_def]))
    (norm_nonneg _)

/-- Bounded multiplication operator `M_{z^m}` on `Complex.WeightedBallBergmanSpace N α`. -/
noncomputable def mulMonomialOp {N : ℕ} {α : ℝ} (m : Fin N → ℕ) :
    Complex.WeightedBallBergmanSpace N α →L[ℂ] Complex.WeightedBallBergmanSpace N α :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        Complex.WeightedBallBergmanSpace.of
          (fun z ↦ (∏ i, z i ^ m i) * Complex.WeightedBallBergmanSpace.representative u z)
          ((differentiableOn_monomial m).mul
            (Complex.WeightedBallBergmanSpace.differentiableOn_representative u))
          (memLp_monomial_mul_representative m u)
      map_add' := fun u v ↦ Complex.WeightedBallBergmanSpace.ext fun z hz ↦ by
        simp [Complex.WeightedBallBergmanSpace.representative_of,
          Complex.WeightedBallBergmanSpace.representative_add, hz, mul_add]
      map_smul' := fun c u ↦ Complex.WeightedBallBergmanSpace.ext fun z hz ↦ by
        simp only [RingHom.id_apply]
        rw [Complex.WeightedBallBergmanSpace.representative_of _ _ _ hz,
          Complex.WeightedBallBergmanSpace.representative_smul _ _ hz,
          Complex.WeightedBallBergmanSpace.representative_smul _ _ hz,
          Complex.WeightedBallBergmanSpace.representative_of _ _ _ hz]
        ring }
    (monomialBallSup m)
    (fun u ↦ by
      dsimp only
      have hsq : ‖Complex.WeightedBallBergmanSpace.of
          (fun z ↦ (∏ i, z i ^ m i) * Complex.WeightedBallBergmanSpace.representative u z)
          ((differentiableOn_monomial m).mul
            (Complex.WeightedBallBergmanSpace.differentiableOn_representative u))
          (memLp_monomial_mul_representative m u)‖ ^ 2 ≤
          (monomialBallSup m * ‖u‖) ^ 2 := by
        rw [Complex.WeightedBallBergmanSpace.norm_sq_eq, mul_pow,
          Complex.WeightedBallBergmanSpace.norm_sq_eq, ← integral_const_mul]
        have hint1 : Integrable (fun z ↦ ‖Complex.WeightedBallBergmanSpace.representative
            (Complex.WeightedBallBergmanSpace.of
              (fun z ↦ (∏ i, z i ^ m i) * Complex.WeightedBallBergmanSpace.representative u z)
              ((differentiableOn_monomial m).mul
                (Complex.WeightedBallBergmanSpace.differentiableOn_representative u))
              (memLp_monomial_mul_representative m u)) z‖ ^ 2)
            (Complex.weightedBallMeasure N α) :=
          (Complex.WeightedBallBergmanSpace.memLp_representative _).norm.integrable_sq
        have hint2 : Integrable (fun z ↦
            monomialBallSup m ^ 2 *
              ‖Complex.WeightedBallBergmanSpace.representative u z‖ ^ 2)
            (Complex.weightedBallMeasure N α) :=
          (Complex.WeightedBallBergmanSpace.memLp_representative u).norm.integrable_sq.const_mul _
        refine integral_mono_ae hint1 hint2 ?_
        filter_upwards [Complex.ae_mem_ball_weightedBallMeasure N α] with z hz
        have hzu : z ∈ Complex.unitBall N := by rwa [Complex.unitBall_def]
        rw [Complex.WeightedBallBergmanSpace.representative_of _ _ _ hzu, norm_mul, mul_pow]
        have hle := norm_monomial_le_monomialBallSup m hzu
        have hsq_le : ‖∏ i, z i ^ m i‖ ^ 2 ≤ monomialBallSup m ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      change ‖Complex.WeightedBallBergmanSpace.of
          (fun z ↦ (∏ i, z i ^ m i) * Complex.WeightedBallBergmanSpace.representative u z)
          ((differentiableOn_monomial m).mul
            (Complex.WeightedBallBergmanSpace.differentiableOn_representative u))
          (memLp_monomial_mul_representative m u)‖ ≤ monomialBallSup m * ‖u‖
      nlinarith [norm_nonneg (Complex.WeightedBallBergmanSpace.of
        (fun z ↦ (∏ i, z i ^ m i) * Complex.WeightedBallBergmanSpace.representative u z)
        ((differentiableOn_monomial m).mul
          (Complex.WeightedBallBergmanSpace.differentiableOn_representative u))
        (memLp_monomial_mul_representative m u)),
        mul_nonneg (monomialBallSup_nonneg m) (norm_nonneg u)])

@[simp]
theorem representative_mulMonomialOp {N : ℕ} {α : ℝ} (m : Fin N → ℕ)
    (u : Complex.WeightedBallBergmanSpace N α)
    {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ Complex.unitBall N) :
    Complex.WeightedBallBergmanSpace.representative (mulMonomialOp m u) z =
      (∏ i, z i ^ m i) * Complex.WeightedBallBergmanSpace.representative u z := by
  rw [mulMonomialOp]
  change Complex.WeightedBallBergmanSpace.representative
    (Complex.WeightedBallBergmanSpace.of _ _ _) z = _
  exact Complex.WeightedBallBergmanSpace.representative_of _ _ _ hz

/-- Operator norm bound `‖M_{z^m}‖ ≤ monomialBallSup m`. -/
theorem norm_mulMonomialOp_le {N : ℕ} {α : ℝ} (m : Fin N → ℕ) :
    ‖mulMonomialOp (N := N) (α := α) m‖ ≤ monomialBallSup m := by
  rw [mulMonomialOp]
  exact LinearMap.mkContinuous_norm_le _ (monomialBallSup_nonneg m) _

/-- Action of `mulMonomialOp m` on a monomial element `z^k`. -/
theorem mulMonomialOp_monomialElement {N : ℕ} {α : ℝ} (hα : -1 < α) (m k : Fin N → ℕ) :
    mulMonomialOp m (monomialElement hα k) = monomialElement hα (k + m) := by
  refine Complex.WeightedBallBergmanSpace.ext fun z hz ↦ ?_
  rw [representative_mulMonomialOp m _ hz, representative_monomialElement hα k hz,
    representative_monomialElement hα (k + m) hz, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Pi.add_apply, pow_add, mul_comm]

/-- The monomial `z ↦ z^m` is an RKHS multiplier on `Complex.WeightedBallBergmanSpace N α`. -/
theorem isMultiplier_monomial {N : ℕ} {α : ℝ} [Fact (-1 < α)] (m : Fin N → ℕ) :
    RKHS.IsMultiplier (Complex.WeightedBallBergmanSpace N α)
      (fun z : Complex.unitBall N ↦ ∏ i, z.1 i ^ m i) := by
  rw [RKHS.isMultiplier_iff]
  intro u
  refine ⟨mulMonomialOp m u, fun z ↦ ?_⟩
  rw [Complex.WeightedBallBergmanSpace.coe_apply, Complex.WeightedBallBergmanSpace.coe_apply,
    representative_mulMonomialOp m u z.2]

/-- `mulMonomialOp m` agrees with `RKHS.multiplierOp` on `Complex.WeightedBallBergmanSpace N α`. -/
theorem mulMonomialOp_eq_multiplierOp {N : ℕ} {α : ℝ} [Fact (-1 < α)] (m : Fin N → ℕ) :
    mulMonomialOp (N := N) (α := α) m =
      RKHS.multiplierOp (Complex.WeightedBallBergmanSpace N α) (isMultiplier_monomial m) := by
  ext u : 1
  refine Complex.WeightedBallBergmanSpace.ext fun z hz ↦ ?_
  have h1 := RKHS.multiplierOp_apply_eval (H := Complex.WeightedBallBergmanSpace N α)
    (isMultiplier_monomial (α := α) m) u ⟨z, hz⟩
  rw [Complex.WeightedBallBergmanSpace.coe_apply, Complex.WeightedBallBergmanSpace.coe_apply] at h1
  rw [representative_mulMonomialOp m u hz, h1]

/-- The multiplication operator `M_z = M_{z_1 ⋯ z_N}` on `Complex.WeightedBallBergmanSpace N α`
(`similarity.tex:135`). -/
noncomputable def mulZOp (N : ℕ) (α : ℝ) :
    Complex.WeightedBallBergmanSpace N α →L[ℂ] Complex.WeightedBallBergmanSpace N α :=
  mulMonomialOp (oneMultiIndex N)

/-- Definitional unfolding of `mulZOp`. -/
theorem mulZOp_def (N : ℕ) (α : ℝ) :
    mulZOp N α = mulMonomialOp (oneMultiIndex N) := by
  rw [mulZOp]

@[simp]
theorem representative_mulZOp {N : ℕ} {α : ℝ}
    (u : Complex.WeightedBallBergmanSpace N α)
    {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ Complex.unitBall N) :
    Complex.WeightedBallBergmanSpace.representative (mulZOp N α u) z =
      (∏ i, z i) * Complex.WeightedBallBergmanSpace.representative u z := by
  rw [mulZOp_def, representative_mulMonomialOp _ u hz]
  simp

/-- The Hilbert-space direct sum of `∏ i, n i` copies of `Complex.WeightedBallBergmanSpace N α`. -/
abbrev DirectSumBergmanSpace {N : ℕ} (α : ℝ) (n : Fin N → ℕ) : Type :=
  PiLp 2 (fun _ : Fin (∏ i : Fin N, n i) ↦ Complex.WeightedBallBergmanSpace N α)

/-- Coordinatewise bounded linear operator `⨁_{r} T_r` on a finite Hilbert-space direct sum
`PiLp 2 H`. -/
noncomputable def piLpDirectSumOp {ι : Type*} [Fintype ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i, H i →L[ℂ] H i) :
    PiLp 2 H →L[ℂ] PiLp 2 H :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 (fun i ↦ T i (WithLp.ofLp f i))
      map_add' := fun f g ↦ by
        ext i
        exact (T i).map_add (WithLp.ofLp f i) (WithLp.ofLp g i)
      map_smul' := fun c f ↦ by
        ext i
        exact (T i).map_smul c (WithLp.ofLp f i) }
    (∑ i : ι, ‖T i‖)
    (fun f ↦ by
      change ‖WithLp.toLp 2 (fun i ↦ T i (WithLp.ofLp f i))‖ ≤ (∑ i : ι, ‖T i‖) * ‖f‖
      have hC_nonneg : 0 ≤ ∑ i : ι, ‖T i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
      have hsq : ‖WithLp.toLp 2 (fun i ↦ T i (WithLp.ofLp f i))‖ ^ 2 ≤
          ((∑ i : ι, ‖T i‖) * ‖f‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hTi : ‖T i‖ ≤ ∑ j : ι, ‖T j‖ :=
          Finset.single_le_sum (fun j _ ↦ norm_nonneg (T j)) (Finset.mem_univ i)
        have h1 : ‖T i (WithLp.ofLp f i)‖ ≤ (∑ j : ι, ‖T j‖) * ‖WithLp.ofLp f i‖ :=
          (T i).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right hTi (norm_nonneg _))
        have h2 : ‖T i (WithLp.ofLp f i)‖ ^ 2 ≤ ((∑ j : ι, ‖T j‖) * ‖WithLp.ofLp f i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        simpa [mul_pow] using h2
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ T i (WithLp.ofLp f i))),
        mul_nonneg hC_nonneg (norm_nonneg f)])

@[simp]
theorem piLpDirectSumOp_apply {ι : Type*} [Fintype ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (T : ∀ i, H i →L[ℂ] H i) (f : PiLp 2 H) (i : ι) :
    WithLp.ofLp (piLpDirectSumOp T f) i = T i (WithLp.ofLp f i) := by
  rw [piLpDirectSumOp]
  rfl

/-- The finite Hilbert-space direct sum operator `⨁_1^{∏ i, n i} M_z` acting on
`DirectSumBergmanSpace α n` (`similarity.tex:93`). -/
noncomputable def directSumMulZOp {N : ℕ} (α : ℝ) (n : Fin N → ℕ) :
    DirectSumBergmanSpace α n →L[ℂ] DirectSumBergmanSpace α n :=
  piLpDirectSumOp (fun _ : Fin (∏ i : Fin N, n i) ↦ mulZOp N α)

/-- Definitional unfolding of `directSumMulZOp`. -/
theorem directSumMulZOp_def {N : ℕ} (α : ℝ) (n : Fin N → ℕ) :
    directSumMulZOp α n = piLpDirectSumOp (fun _ : Fin (∏ i : Fin N, n i) ↦ mulZOp N α) := by
  rw [directSumMulZOp]

@[simp]
theorem directSumMulZOp_apply {N : ℕ} (α : ℝ) (n : Fin N → ℕ)
    (f : DirectSumBergmanSpace α n) (r : Fin (∏ i : Fin N, n i)) :
    WithLp.ofLp (directSumMulZOp α n f) r = mulZOp N α (WithLp.ofLp f r) := by
  rw [directSumMulZOp_def, piLpDirectSumOp_apply]

end MultiplicationOps

/-! ### Quasi-Invertibility and Quasi-Similarity -/

section QuasiSimilarity

/-- A bounded linear operator `X : H →L[ℂ] K` between Hilbert spaces is quasi-invertible if it is
injective (zero kernel) and has dense range (`similarity.tex:91`). -/
def QuasiInvertible {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (X : H →L[ℂ] K) : Prop :=
  Function.Injective X ∧ DenseRange X

/-- Definitional unfolding of `QuasiInvertible`. -/
theorem quasiInvertible_def {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (X : H →L[ℂ] K) :
    QuasiInvertible X = (Function.Injective X ∧ DenseRange X) := by
  rw [QuasiInvertible]

@[simp]
theorem quasiInvertible_iff {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (X : H →L[ℂ] K) :
    QuasiInvertible X ↔ Function.Injective X ∧ DenseRange X := by
  rw [QuasiInvertible]

/-- Equivalence with the paper's zero-kernel and dense-range phrasing (`similarity.tex:91`). -/
theorem quasiInvertible_iff_ker_eq_bot_and_denseRange {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (X : H →L[ℂ] K) :
    QuasiInvertible X ↔ LinearMap.ker X.toLinearMap = ⊥ ∧ DenseRange X := by
  rw [quasiInvertible_iff, LinearMap.ker_eq_bot]
  rfl

/-- Two bounded linear operators `S ∈ ℒ(H)` and `T ∈ ℒ(K)` are quasi-similar if there exist
quasi-invertible operators `X ∈ ℒ(H, K)` and `Y ∈ ℒ(K, H)` such that `XS = TX` and `SY = YT`
(`similarity.tex:91`). -/
def QuasiSimilar {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (S : H →L[ℂ] H) (T : K →L[ℂ] K) : Prop :=
  ∃ (X : H →L[ℂ] K) (Y : K →L[ℂ] H),
    QuasiInvertible X ∧ QuasiInvertible Y ∧ X.comp S = T.comp X ∧ S.comp Y = Y.comp T

/-- Definitional unfolding of `QuasiSimilar`. -/
theorem quasiSimilar_def {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (S : H →L[ℂ] H) (T : K →L[ℂ] K) :
    QuasiSimilar S T =
      (∃ (X : H →L[ℂ] K) (Y : K →L[ℂ] H),
        QuasiInvertible X ∧ QuasiInvertible Y ∧ X.comp S = T.comp X ∧ S.comp Y = Y.comp T) := by
  rw [QuasiSimilar]

@[simp]
theorem quasiSimilar_iff {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (S : H →L[ℂ] H) (T : K →L[ℂ] K) :
    QuasiSimilar S T ↔
      ∃ (X : H →L[ℂ] K) (Y : K →L[ℂ] H),
        QuasiInvertible X ∧ QuasiInvertible Y ∧ X.comp S = T.comp X ∧ S.comp Y = Y.comp T := by
  rw [QuasiSimilar]

/-- Symmetry of quasi-similarity. -/
theorem QuasiSimilar.symm {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {S : H →L[ℂ] H} {T : K →L[ℂ] K} (h : QuasiSimilar S T) :
    QuasiSimilar T S := by
  rw [quasiSimilar_iff] at h ⊢
  rcases h with ⟨X, Y, hX, hY, hXS, hSY⟩
  exact ⟨Y, X, hY, hX, hSY.symm, hXS.symm⟩

end QuasiSimilarity

end Papers.arxiv_2102_03576
