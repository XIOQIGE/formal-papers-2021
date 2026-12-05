module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. A. Issa, B. Mourad, H. Abbass, "New
   applications to combinatorics and invariant matrix norms of an integral representation of
   natural powers of the numerical values", arXiv:2106.03810 (v1),
   https://arxiv.org/abs/2106.03810.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Papers.arxiv_2106_03810.FourthMomentAppendix
public import Papers.arxiv_2106_03810.MatrixNorms
public import Papers.arxiv_2106_03810.OrderedPartitions
public import Papers.arxiv_2106_03810.SphereRayleigh

import PaperLib.Analysis.Matrix.SchattenNorm
import PaperLib.MeasureTheory.Integral.ComplexSphereMoments
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Polarized Fourth Spherical Rayleigh Moment and Closed-Form `Φ'_4`

The unpolarized and polarized fourth spherical Rayleigh moments on `S^{2n-1}`, their
three-matrix and positive-semidefinite weighted corollaries, and the closed-form formula for
`Φ'_4(A)` under standard Lean axioms for `arXiv:2106.03810v1`, building on the Appendix
multinomial matrix-pencil identities imported from `FourthMomentAppendix`.

## Main declarations

- Fourth-moment polynomials and spherical Rayleigh moments: `degreeBoundFinset`,
  `rayleighPolyP`, `integralRayleighPolyPowFour`, `integral_rayleighFn_pow_four`,
  `fourthMomentPoly_eq`, `coeff_xyzMonomial_integralRayleighPolyPowFour`,
  `integral_rayleighFn_mul_four`.
- Three-matrix, weighted second-moment, and `Φ'_4` corollaries: `integral_rayleighFn_mul_three`,
  `rayleighWeightedSphereMeasure`, `integral_norm_rayleighFn_sq_mul_re_of_posSemidef`,
  `integral_norm_rayleighFn_sq_withDensity_of_posSemidef`, `integral_norm_rayleighFn_pow_four`,
  `phiPrime_four_pow_four`, `phiPrime_four_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.03810v1`, and `\label{ccc1}`). Appendix
Lemma A.1 and Propositions A.1–A.3 (`\label{aa001}`–`\label{cvt}`) are
imported from `FourthMomentAppendix`.

## Formalization Notes

None in these results; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder ComplexStarModule ENNReal

namespace Papers.arxiv_2106_03810

/-! ### Unpolarized and Polarized Fourth Spherical Rayleigh Moments -/

private lemma trace_mul_three_cycle {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ) :
    (X * Y * Z).trace = (Y * Z * X).trace := by
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm X (Y * Z)

private lemma trace_mul_four_cycle {n : ℕ} (W X Y Z : Matrix (Fin n) (Fin n) ℂ) :
    (W * X * Y * Z).trace = (X * Y * Z * W).trace := by
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm W (X * Y * Z)

private lemma orderedPartitionFinset_four_one :
    orderedPartitionFinset 4 1 = {![4, 0, 0, 0]} := by
  ext β
  rw [Finset.mem_singleton, mem_orderedPartitionFinset]
  constructor
  · rintro ⟨_, hsum, _, hzero⟩
    have h1 : β 1 = 0 := hzero 1 (by decide)
    have h2 : β 2 = 0 := hzero 2 (by decide)
    have h3 : β 3 = 0 := hzero 3 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 = 4 := by simpa [Fin.sum_univ_four, add_assoc] using hsum
    ext i; fin_cases i <;> simp [h1, h2, h3]; omega
  · rintro rfl
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      by simp [Fin.sum_univ_four], fun i hi ↦ by fin_cases i <;> simp at hi ⊢,
      fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩

private lemma orderedPartitionFinset_four_two :
    orderedPartitionFinset 4 2 = {![3, 1, 0, 0], ![2, 2, 0, 0]} := by
  ext β
  simp only [Finset.mem_insert, Finset.mem_singleton, mem_orderedPartitionFinset]
  constructor
  · rintro ⟨hanti, hsum, hpos, hzero⟩
    have h01 : β 1 ≤ β 0 := hanti (show (0 : Fin 4) ≤ 1 by decide)
    have h1pos : β 1 ≠ 0 := hpos 1 (by decide)
    have h2 : β 2 = 0 := hzero 2 (by decide)
    have h3 : β 3 = 0 := hzero 3 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 = 4 := by simpa [Fin.sum_univ_four, add_assoc] using hsum
    rcases (show (β 0 = 3 ∧ β 1 = 1) ∨ (β 0 = 2 ∧ β 1 = 2) by omega) with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩
    · left; ext i; fin_cases i <;> simp [hb0, hb1, h2, h3]
    · right; ext i; fin_cases i <;> simp [hb0, hb1, h2, h3]
  · rintro (rfl | rfl) <;>
      refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
        by simp [Fin.sum_univ_four], fun i hi ↦ by fin_cases i <;> simp at hi ⊢,
        fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩

private lemma orderedPartitionFinset_four_three :
    orderedPartitionFinset 4 3 = {![2, 1, 1, 0]} := by
  ext β
  rw [Finset.mem_singleton, mem_orderedPartitionFinset]
  constructor
  · rintro ⟨hanti, hsum, hpos, hzero⟩
    have h01 : β 1 ≤ β 0 := hanti (show (0 : Fin 4) ≤ 1 by decide)
    have h12 : β 2 ≤ β 1 := hanti (show (1 : Fin 4) ≤ 2 by decide)
    have h2pos : β 2 ≠ 0 := hpos 2 (by decide)
    have h3 : β 3 = 0 := hzero 3 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 = 4 := by simpa [Fin.sum_univ_four, add_assoc] using hsum
    ext i
    fin_cases i
    · simp; omega
    · simp; omega
    · simp; omega
    · simp [h3]
  · rintro rfl
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      by simp [Fin.sum_univ_four], fun i hi ↦ by fin_cases i <;> simp at hi ⊢,
      fun i hi ↦ by fin_cases i <;> simp at hi ⊢⟩

private lemma orderedPartitionFinset_four_four :
    orderedPartitionFinset 4 4 = {![1, 1, 1, 1]} := by
  ext β
  rw [Finset.mem_singleton, mem_orderedPartitionFinset]
  constructor
  · rintro ⟨hanti, hsum, hpos, _⟩
    have h01 : β 1 ≤ β 0 := hanti (show (0 : Fin 4) ≤ 1 by decide)
    have h12 : β 2 ≤ β 1 := hanti (show (1 : Fin 4) ≤ 2 by decide)
    have h23 : β 3 ≤ β 2 := hanti (show (2 : Fin 4) ≤ 3 by decide)
    have h3pos : β 3 ≠ 0 := hpos 3 (by decide)
    have hsum' : β 0 + β 1 + β 2 + β 3 = 4 := by simpa [Fin.sum_univ_four, add_assoc] using hsum
    ext i; fin_cases i <;> (simp; omega)
  · rintro rfl
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      by simp [Fin.sum_univ_four], fun i hi ↦ by fin_cases i <;> simp at hi ⊢,
      fun i hi ↦ by omega⟩

/-- Closed-form unpolarized fourth spherical Rayleigh moment:
`c_n ∫ ⟨Aξ, ξ⟩^4 dσ(ξ) = 6 tr(A^4) + 8 tr(A^3) tr(A) + 3 tr(A^2)^2 + 6 tr(A^2) tr(A)^2 + tr(A)^4`
for `0 < n`. -/
theorem integral_rayleighFn_pow_four {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (cnConst n : ℂ) * ∫ ξ, rayleighFn n A ξ ^ 4 ∂(complexSphereMeasure n) =
      6 * (A ^ 4).trace + 8 * (A ^ 3).trace * A.trace +
        3 * (A ^ 2).trace ^ 2 + 6 * (A ^ 2).trace * A.trace ^ 2 + A.trace ^ 4 := by
  have hray := integral_complexSphere_rayleigh_pow_eq_sum_orderedPartition hn A 4
  have hdesc : Nat.descFactorial (n + 4 - 1) 4 = cnConst n := by
    have hadd : n + 4 - 1 = n + 3 := by omega
    rw [hadd, cnConst_def]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    have h1 : n + 3 - 1 = n + 2 := by omega
    have h2 : n + 3 - 2 = n + 1 := by omega
    have h3 : n + 3 - 3 = n := by omega
    rw [h1, h2, h3]
    ring
  have hcn_ne : (cnConst n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (cnConst_pos hn).ne'
  have heq_fn :
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ rayleighFn n A ξ ^ 4) =
        fun ξ ↦ ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ ^ 4 := rfl
  rw [heq_fn, hray, hdesc, ← mul_assoc, mul_inv_cancel₀ hcn_ne, one_mul]
  have hicc : Finset.Icc (min 1 4) 4 = {1, 2, 3, 4} := by decide
  rw [hicc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  rw [orderedPartitionFinset_four_one, orderedPartitionFinset_four_two,
    orderedPartitionFinset_four_three, orderedPartitionFinset_four_four]
  rw [Finset.sum_singleton, Finset.sum_insert (by
    rw [Finset.mem_singleton]; intro h; have := congr($h 0); norm_num at this),
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
  have hc4 : Nat.factorial 4 / orderedPartitionCentralizer 4 ![4, 0, 0, 0] = 6 := by decide
  have hc31 : Nat.factorial 4 / orderedPartitionCentralizer 4 ![3, 1, 0, 0] = 8 := by decide
  have hc22 : Nat.factorial 4 / orderedPartitionCentralizer 4 ![2, 2, 0, 0] = 3 := by decide
  have hc211 : Nat.factorial 4 / orderedPartitionCentralizer 4 ![2, 1, 1, 0] = 6 := by decide
  have hc1111 : Nat.factorial 4 / orderedPartitionCentralizer 4 ![1, 1, 1, 1] = 1 := by decide
  rw [hc4, hc31, hc22, hc211, hc1111]
  have hf1 : (Finset.univ.filter fun j : Fin 4 ↦ j.val < 1) = {0} := by decide
  have hf2 : (Finset.univ.filter fun j : Fin 4 ↦ j.val < 2) = {0, 1} := by decide
  have hf3 : (Finset.univ.filter fun j : Fin 4 ↦ j.val < 3) = {0, 1, 2} := by decide
  have hf4 : (Finset.univ.filter fun j : Fin 4 ↦ j.val < 4) = {0, 1, 2, 3} := by decide
  rw [hf1, hf2, hf3, hf4]
  simp
  ring

/-- Finite support box `{d : Fin 3 →₀ ℕ | ∀ i, d i < 5}` containing all degree-`≤ 4` monomials. -/
def degreeBoundFinset : Finset (Fin 3 →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 5).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩

/-- Definitional expansion of `degreeBoundFinset`. -/
theorem degreeBoundFinset_def :
    degreeBoundFinset =
      (Fintype.piFinset fun _ : Fin 3 ↦ Finset.range 5).map
        ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩ := by
  rfl

private lemma mem_degreeBoundFinset_iff {d : Fin 3 →₀ ℕ} :
    d ∈ degreeBoundFinset ↔ ∀ i : Fin 3, d i < 5 := by
  simp only [degreeBoundFinset, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Function.Embedding.coeFn_mk]
  refine ⟨?_, fun h ↦ ⟨d, h, Finsupp.equivFunOnFinite.symm_apply_apply d⟩⟩
  rintro ⟨f, hf, rfl⟩ i
  exact hf i

private def HasCoordBound (k : ℕ) (p : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∀ d ∈ p.support, ∀ i : Fin 3, d i ≤ k

private lemma hasCoordBound_C (c : ℂ) : HasCoordBound 0 (MvPolynomial.C c) := by
  classical
  intro d hd i
  rw [MvPolynomial.support_C] at hd
  split_ifs at hd
  · simp at hd
  · rw [Finset.mem_singleton.mp hd]; simp

private lemma hasCoordBound_X (j : Fin 3) : HasCoordBound 1 (MvPolynomial.X j) := by
  intro d hd i
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hd
  rw [hd, Finsupp.single_apply]; split_ifs <;> omega

private lemma hasCoordBound_add {k : ℕ} {p q : MvPolynomial (Fin 3) ℂ}
    (hp : HasCoordBound k p) (hq : HasCoordBound k q) : HasCoordBound k (p + q) := by
  intro d hd i
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hdp | hdq
  · exact hp d hdp i
  · exact hq d hdq i

private lemma hasCoordBound_mul {k l : ℕ} {p q : MvPolynomial (Fin 3) ℂ}
    (hp : HasCoordBound k p) (hq : HasCoordBound l q) : HasCoordBound (k + l) (p * q) := by
  intro d hd i
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hd)
  exact Nat.add_le_add (hp d₁ hd₁ i) (hq d₂ hd₂ i)

/-- Scalar linear Rayleigh pencil `<P(x, y, z) ξ, ξ> = f_A(ξ) + x f_B(ξ) + y f_C(ξ) + z f_D(ξ)`
in `MvPolynomial (Fin 3) ℂ`. -/
def rayleighPolyP (n : ℕ) (A B C D : Matrix (Fin n) (Fin n) ℂ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.C (rayleighFn n A ξ) +
    MvPolynomial.C (rayleighFn n B ξ) * MvPolynomial.X 0 +
    MvPolynomial.C (rayleighFn n C ξ) * MvPolynomial.X 1 +
    MvPolynomial.C (rayleighFn n D ξ) * MvPolynomial.X 2

/-- Definitional expansion of `rayleighPolyP`. -/
theorem rayleighPolyP_def (n : ℕ) (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    rayleighPolyP n A B C D =
      fun ξ ↦
        MvPolynomial.C (rayleighFn n A ξ) +
          MvPolynomial.C (rayleighFn n B ξ) * MvPolynomial.X 0 +
          MvPolynomial.C (rayleighFn n C ξ) * MvPolynomial.X 1 +
          MvPolynomial.C (rayleighFn n D ξ) * MvPolynomial.X 2 := by
  rfl

/-- Evaluation of `rayleighPolyP` at `ξ`. -/
@[simp, grind =]
theorem rayleighPolyP_apply (n : ℕ) (A B C D : Matrix (Fin n) (Fin n) ℂ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    rayleighPolyP n A B C D ξ =
      MvPolynomial.C (rayleighFn n A ξ) +
        MvPolynomial.C (rayleighFn n B ξ) * MvPolynomial.X 0 +
        MvPolynomial.C (rayleighFn n C ξ) * MvPolynomial.X 1 +
        MvPolynomial.C (rayleighFn n D ξ) * MvPolynomial.X 2 := by
  rfl

private lemma support_rayleighPolyP_pow_four_subset {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (rayleighPolyP n A B C D ξ ^ 4).support ⊆ degreeBoundFinset := by
  have h1 : HasCoordBound 1 (rayleighPolyP n A B C D ξ) := by
    have hcA : HasCoordBound 1 (MvPolynomial.C (rayleighFn n A ξ)) :=
      fun d hd i ↦ (hasCoordBound_C _ d hd i).trans (Nat.zero_le 1)
    have hcB := hasCoordBound_mul (hasCoordBound_C (rayleighFn n B ξ)) (hasCoordBound_X 0)
    have hcC := hasCoordBound_mul (hasCoordBound_C (rayleighFn n C ξ)) (hasCoordBound_X 1)
    have hcD := hasCoordBound_mul (hasCoordBound_C (rayleighFn n D ξ)) (hasCoordBound_X 2)
    rw [zero_add] at hcB hcC hcD
    exact hasCoordBound_add (hasCoordBound_add (hasCoordBound_add hcA hcB) hcC) hcD
  have h4 := hasCoordBound_mul (hasCoordBound_mul h1 h1) (hasCoordBound_mul h1 h1)
  have hp4 : rayleighPolyP n A B C D ξ ^ 4 =
      (rayleighPolyP n A B C D ξ * rayleighPolyP n A B C D ξ) *
        (rayleighPolyP n A B C D ξ * rayleighPolyP n A B C D ξ) := by ring
  intro d hd
  rw [mem_degreeBoundFinset_iff]
  intro i
  rw [hp4] at hd
  exact Nat.lt_succ_of_le (h4 d hd i)

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_sum_finset μ s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hadd, integral_add (hf a (Finset.mem_insert_self a s)) hs,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma continuous_coeff_rayleighPolyP_pow_four {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) (d : Fin 3 →₀ ℕ) :
    Continuous fun ξ ↦ (rayleighPolyP n A B C D ξ ^ 4).coeff d := by
  have hcont1 : ∀ m, Continuous fun ξ ↦ (rayleighPolyP n A B C D ξ).coeff m := by
    intro m
    have heq : (fun ξ ↦ (rayleighPolyP n A B C D ξ).coeff m) =
        fun ξ ↦
          (if (0 : Fin 3 →₀ ℕ) = m then rayleighFn n A ξ else 0) +
            rayleighFn n B ξ * (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℂ).coeff m +
            rayleighFn n C ξ * (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ).coeff m +
            rayleighFn n D ξ * (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ).coeff m := by
      ext ξ
      have hadd (p q : MvPolynomial (Fin 3) ℂ) :
          (p + q).coeff m = p.coeff m + q.coeff m := by simp
      simp only [rayleighPolyP, hadd, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C]
    rw [heq]
    refine (((?_ : Continuous _).add ((rayleighFn n B).continuous.mul continuous_const)).add
      ((rayleighFn n C).continuous.mul continuous_const)).add
      ((rayleighFn n D).continuous.mul continuous_const)
    split_ifs
    · exact (rayleighFn n A).continuous
    · exact continuous_const
  have hcont_mul : ∀ {F G : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
      MvPolynomial (Fin 3) ℂ},
      (∀ m, Continuous fun ξ ↦ (F ξ).coeff m) →
      (∀ m, Continuous fun ξ ↦ (G ξ).coeff m) →
      ∀ m, Continuous fun ξ ↦ (F ξ * G ξ).coeff m := by
    intro F G hF hG m
    simp only [MvPolynomial.coeff_mul]
    exact continuous_sum_finset _ fun x _ ↦ (hF x.1).mul (hG x.2)
  have hcont4 := hcont_mul (hcont_mul hcont1 hcont1) (hcont_mul hcont1 hcont1)
  have heq : (fun ξ ↦ (rayleighPolyP n A B C D ξ ^ 4).coeff d) =
      fun ξ ↦ ((rayleighPolyP n A B C D ξ * rayleighPolyP n A B C D ξ) *
        (rayleighPolyP n A B C D ξ * rayleighPolyP n A B C D ξ)).coeff d := by
    ext ξ
    exact congrArg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff d) (by ring)
  rw [heq]
  exact hcont4 d

/-- Polynomial in `MvPolynomial (Fin 3) ℂ` obtained by integrating
`(f_A + x f_B + y f_C + z f_D)^4` against `complexSphereMeasure n`. -/
def integralRayleighPolyPowFour {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) : MvPolynomial (Fin 3) ℂ :=
  ∑ d ∈ degreeBoundFinset,
    MvPolynomial.monomial d
      (∫ ξ, (rayleighPolyP n A B C D ξ ^ 4).coeff d ∂(complexSphereMeasure n))

/-- Definitional expansion of `integralRayleighPolyPowFour`. -/
theorem integralRayleighPolyPowFour_def {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    integralRayleighPolyPowFour A B C D =
      ∑ d ∈ degreeBoundFinset,
        MvPolynomial.monomial d
          (∫ ξ, (rayleighPolyP n A B C D ξ ^ 4).coeff d ∂(complexSphereMeasure n)) := by
  rfl

private lemma eval_integralRayleighPolyPowFour {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) (x : Fin 3 → ℂ) :
    MvPolynomial.eval x (integralRayleighPolyPowFour A B C D) =
      ∫ ξ, rayleighFn n (A + x 0 • B + x 1 • C + x 2 • D) ξ ^ 4
        ∂(complexSphereMeasure n) := by
  rw [integralRayleighPolyPowFour, map_sum]
  simp only [MvPolynomial.eval_monomial]
  have hint : ∀ d ∈ degreeBoundFinset,
      Integrable (fun ξ ↦ (rayleighPolyP n A B C D ξ ^ 4).coeff d *
          d.prod fun i k ↦ x i ^ k)
        (complexSphereMeasure n) := by
    intro d _
    exact integrable_complexSphereMeasure_of_continuous
      ((continuous_coeff_rayleighPolyP_pow_four A B C D d).mul continuous_const)
  have hpull :
      (∑ d ∈ degreeBoundFinset,
          (∫ ξ, (rayleighPolyP n A B C D ξ ^ 4).coeff d ∂(complexSphereMeasure n)) *
            d.prod fun i k ↦ x i ^ k) =
        ∫ ξ, (∑ d ∈ degreeBoundFinset,
            (rayleighPolyP n A B C D ξ ^ 4).coeff d * d.prod fun i k ↦ x i ^ k)
          ∂(complexSphereMeasure n) := by
    rw [integral_sum_finset _ _ hint]
    refine Finset.sum_congr rfl fun d _ ↦ (integral_mul_const _ _).symm
  rw [hpull]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  have hsum_eq :
      (∑ d ∈ degreeBoundFinset,
          (rayleighPolyP n A B C D ξ ^ 4).coeff d * d.prod fun i k ↦ x i ^ k) =
        MvPolynomial.eval x (rayleighPolyP n A B C D ξ ^ 4) := by
    rw [MvPolynomial.eval_eq]
    refine (Finset.sum_subset (support_rayleighPolyP_pow_four_subset A B C D ξ) ?_).symm
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [hsum_eq, map_pow]
  congr 1
  simp only [rayleighPolyP, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    rayleighFn_add, rayleighFn_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  ring

private lemma map_eval_polyMatrixP {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) (x : Fin 3 → ℂ) :
    (polyMatrixP A B C D).map (MvPolynomial.eval x) =
      A + x 0 • B + x 1 • C + x 2 • D := by
  ext i j; simp [polyMatrixP_apply, mul_comm]

private lemma map_eval_matrix_pow {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin 3) ℂ)) (x : Fin 3 → ℂ) (k : ℕ) :
    (M ^ k).map (MvPolynomial.eval x) = (M.map (MvPolynomial.eval x)) ^ k := by
  induction k with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j; simp [Matrix.mul_apply]

/-- Multinomial fourth-moment identity in `MvPolynomial (Fin 3) ℂ` equating the integrated fourth
power of `<P(x, y, z) ξ, ξ>` with the symmetric-power trace polynomial of `P(x, y, z)`. -/
theorem fourthMomentPoly_eq {n : ℕ} (hn : 0 < n)
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial.C (cnConst n : ℂ) * integralRayleighPolyPowFour A B C D =
      6 * (polyMatrixP A B C D ^ 4).trace +
        8 * (polyMatrixP A B C D ^ 3).trace * (polyMatrixP A B C D).trace +
        3 * (polyMatrixP A B C D ^ 2).trace ^ 2 +
        6 * (polyMatrixP A B C D ^ 2).trace * (polyMatrixP A B C D).trace ^ 2 +
        (polyMatrixP A B C D).trace ^ 4 := by
  refine MvPolynomial.funext fun x ↦ ?_
  simp only [map_mul, map_add, map_pow, map_ofNat, MvPolynomial.eval_C]
  rw [eval_integralRayleighPolyPowFour]
  have htr : ∀ k : ℕ,
      MvPolynomial.eval x ((polyMatrixP A B C D ^ k).trace) =
        ((A + x 0 • B + x 1 • C + x 2 • D) ^ k).trace := by
    intro k
    have h1 : MvPolynomial.eval x ((polyMatrixP A B C D ^ k).trace) =
        ((polyMatrixP A B C D ^ k).map (MvPolynomial.eval x)).trace := by simp [Matrix.trace]
    rw [h1, map_eval_matrix_pow, map_eval_polyMatrixP]
  rw [htr 4, htr 3, htr 2, show MvPolynomial.eval x (polyMatrixP A B C D).trace =
      (A + x 0 • B + x 1 • C + x 2 • D).trace by simpa only [pow_one] using htr 1]
  exact integral_rayleighFn_pow_four hn (A + x 0 • B + x 1 • C + x 2 • D)

/-- Exact `xyz`-coefficient of the integrated fourth-power Rayleigh multinomial:
`(C c_n * integralRayleighPolyPowFour A B C D).coeff xyzMonomial` equals `24 * c_n` times the
four-matrix Rayleigh integral. -/
theorem coeff_xyzMonomial_integralRayleighPolyPowFour {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (MvPolynomial.C (cnConst n : ℂ) * integralRayleighPolyPowFour A B C D).coeff xyzMonomial =
      24 * ((cnConst n : ℂ) *
        ∫ ξ, rayleighFn n A ξ * rayleighFn n B ξ * rayleighFn n C ξ * rayleighFn n D ξ
          ∂(complexSphereMeasure n)) := by
  rw [MvPolynomial.coeff_C_mul, integralRayleighPolyPowFour, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hmem : xyzMonomial ∈ degreeBoundFinset :=
    mem_degreeBoundFinset_iff.mpr fun i ↦ by simp
  rw [Finset.sum_eq_single xyzMonomial
    (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hb)
    (fun h ↦ absurd hmem h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hint_eq :
      (fun ξ ↦ (rayleighPolyP n A B C D ξ ^ 4).coeff xyzMonomial) =
        fun ξ ↦ (24 : ℂ) *
          (rayleighFn n A ξ * rayleighFn n B ξ * rayleighFn n C ξ * rayleighFn n D ξ) := by
    ext ξ; rw [rayleighPolyP, coeff_xyzMonomial_linear_pow_four]; ring
  rw [hint_eq, integral_const_mul]
  ring

/-- **Polarized fourth spherical Rayleigh moment formula.** For `0 < n` and arbitrary
`A, B, C, D : Matrix (Fin n) (Fin n) ℂ`, `c_n ∫ ⟨Aξ, ξ⟩⟨Bξ, ξ⟩⟨Cξ, ξ⟩⟨Dξ, ξ⟩ dσ(ξ)` equals the
24-term symmetric sum over permutations of trace products. -/
theorem integral_rayleighFn_mul_four {n : ℕ} (hn : 0 < n)
    (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (cnConst n : ℂ) *
        ∫ ξ, rayleighFn n A ξ * rayleighFn n B ξ * rayleighFn n C ξ * rayleighFn n D ξ
          ∂(complexSphereMeasure n) =
      (A * B * C * D + A * B * D * C + A * C * B * D +
          A * C * D * B + A * D * B * C + A * D * C * B).trace +
        A.trace * (B * C * D + B * D * C).trace +
        B.trace * (A * C * D + A * D * C).trace +
        C.trace * (A * B * D + A * D * B).trace +
        D.trace * (A * B * C + A * C * B).trace +
        (A * B).trace * ((C * D).trace + C.trace * D.trace) +
        (A * C).trace * ((B * D).trace + B.trace * D.trace) +
        (A * D).trace * ((B * C).trace + B.trace * C.trace) +
        A.trace * (B.trace * (C * D).trace + C.trace * (B * D).trace +
          D.trace * (B * C).trace) +
        A.trace * B.trace * C.trace * D.trace := by
  have hpoly := congrArg (·.coeff xyzMonomial) (fourthMomentPoly_eq hn A B C D)
  rw [coeff_xyzMonomial_integralRayleighPolyPowFour, coeff_xyzMonomial_fourthMomentTracePoly]
    at hpoly
  exact mul_left_cancel₀ (by norm_num : (24 : ℂ) ≠ 0) hpoly

/-! ### Three-Matrix, Weighted Second-Moment, and `Φ'_4` Corollaries -/

/-- **Polarized third spherical Rayleigh moment formula.** For `0 < n` and arbitrary
`A, B, C : Matrix (Fin n) (Fin n) ℂ`,
`d_n ∫ ⟨Aξ, ξ⟩⟨Bξ, ξ⟩⟨Cξ, ξ⟩ dσ(ξ) = tr(ABC + ACB) + tr(A)tr(BC) + tr(B)tr(AC) + tr(C)tr(AB)
+ tr(A)tr(B)tr(C)`. -/
theorem integral_rayleighFn_mul_three {n : ℕ} (hn : 0 < n)
    (A B C : Matrix (Fin n) (Fin n) ℂ) :
    (dnConst n : ℂ) *
        ∫ ξ, rayleighFn n A ξ * rayleighFn n B ξ * rayleighFn n C ξ
          ∂(complexSphereMeasure n) =
      (A * B * C + A * C * B).trace + A.trace * (B * C).trace +
        B.trace * (A * C).trace + C.trace * (A * B).trace + A.trace * B.trace * C.trace := by
  have h4 := integral_rayleighFn_mul_four hn A B C 1
  simp only [rayleighFn_one, ContinuousMap.one_apply, mul_one, Matrix.trace_one,
    Fintype.card_fin] at h4
  have hcn : (cnConst n : ℂ) = ((n : ℂ) + 3) * (dnConst n : ℂ) := by
    rw [cnConst_def, dnConst_def]; push_cast; ring
  rw [hcn, mul_assoc] at h4
  have hrhs :
      (A * B * C + A * B * C + A * C * B + A * C * B + A * B * C + A * C * B).trace +
          A.trace * (B * C + B * C).trace + B.trace * (A * C + A * C).trace +
          C.trace * (A * B + A * B).trace + (n : ℂ) * (A * B * C + A * C * B).trace +
          (A * B).trace * (C.trace + C.trace * (n : ℂ)) +
          (A * C).trace * (B.trace + B.trace * (n : ℂ)) +
          A.trace * ((B * C).trace + B.trace * C.trace) +
          A.trace * (B.trace * C.trace + C.trace * B.trace + (n : ℂ) * (B * C).trace) +
          A.trace * B.trace * C.trace * (n : ℂ) =
        ((n : ℂ) + 3) *
          ((A * B * C + A * C * B).trace + A.trace * (B * C).trace +
            B.trace * (A * C).trace + C.trace * (A * B).trace +
            A.trace * B.trace * C.trace) := by
    simp only [Matrix.trace_add]; ring
  rw [hrhs] at h4
  have hne : ((n : ℂ) + 3) ≠ 0 := by exact_mod_cast (show (n : ℝ) + 3 ≠ 0 by positivity)
  exact mul_left_cancel₀ hne h4

/-- The positive-semidefinite Rayleigh-weighted sphere measure
`dμ_C(ξ) = Re ⟨Cξ, ξ⟩ dσ(ξ)` on `S^{2n-1}`. -/
def rayleighWeightedSphereMeasure (n : ℕ) (C : Matrix (Fin n) (Fin n) ℂ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
  (complexSphereMeasure n).withDensity
    fun ξ ↦ ENNReal.ofReal (RCLike.re (rayleighFn n C ξ))

/-- Definitional expansion of `rayleighWeightedSphereMeasure`. -/
theorem rayleighWeightedSphereMeasure_def (n : ℕ) (C : Matrix (Fin n) (Fin n) ℂ) :
    rayleighWeightedSphereMeasure n C =
      (complexSphereMeasure n).withDensity
        fun ξ ↦ ENNReal.ofReal (RCLike.re (rayleighFn n C ξ)) := by
  rfl

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

private lemma rayleighFn_posSemidef_re_nonneg {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosSemidef) (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    0 ≤ RCLike.re (rayleighFn n C ξ) := by
  have hpos : LinearMap.IsPositive C.toEuclideanLin := Matrix.isPositive_toEuclideanLin_iff.mpr hC
  rw [rayleighFn_apply, ← inner_conj_symm, RCLike.conj_re]
  exact hpos.re_inner_nonneg_left ξ.val

private lemma rayleighFn_posSemidef_eq_ofReal_re {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ}
    (hC : C.PosSemidef) (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    rayleighFn n C ξ = (RCLike.re (rayleighFn n C ξ) : ℂ) := by
  have hpos : LinearMap.IsPositive C.toEuclideanLin := Matrix.isPositive_toEuclideanLin_iff.mpr hC
  have hconj : starRingEnd ℂ (rayleighFn n C ξ) = rayleighFn n C ξ := by
    rw [rayleighFn_apply, inner_conj_symm]
    exact hpos.isSymmetric ξ.val ξ.val
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj)

private lemma isHermitian_trace_eq_ofReal_re {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : H.trace = (RCLike.re H.trace : ℂ) := by
  have hconj : star H.trace = H.trace := by rw [← Matrix.trace_conjTranspose, hH.eq]
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj)

/-- Weighted second-moment identity against `Re ⟨Cξ, ξ⟩ dσ(ξ)` for positive-semidefinite `C`
(explicit integral form). -/
theorem integral_norm_rayleighFn_sq_mul_re_of_posSemidef {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosSemidef) :
    (dnConst n : ℝ) *
        ∫ ξ, ‖rayleighFn n A ξ‖ ^ 2 * RCLike.re (rayleighFn n C ξ)
          ∂(complexSphereMeasure n) =
      RCLike.re (A * Aᴴ * C + A * C * Aᴴ).trace +
        2 * RCLike.re (A.trace * (Aᴴ * C).trace) +
        RCLike.re C.trace * Matrix.schattenNorm 2 A ^ 2 +
        ‖A.trace‖ ^ 2 * RCLike.re C.trace := by
  have h3 := congrArg RCLike.re (integral_rayleighFn_mul_three hn A Aᴴ C)
  have hlhs :
      RCLike.re ((dnConst n : ℂ) *
          ∫ ξ, rayleighFn n A ξ * rayleighFn n Aᴴ ξ * rayleighFn n C ξ
            ∂(complexSphereMeasure n)) =
        (dnConst n : ℝ) *
          ∫ ξ, ‖rayleighFn n A ξ‖ ^ 2 * RCLike.re (rayleighFn n C ξ)
            ∂(complexSphereMeasure n) := by
    have hfun :
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
            rayleighFn n A ξ * rayleighFn n Aᴴ ξ * rayleighFn n C ξ) =
          fun ξ ↦ ((‖rayleighFn n A ξ‖ ^ 2 * RCLike.re (rayleighFn n C ξ) : ℝ) : ℂ) := by
      ext ξ
      conv_lhs =>
        rw [rayleighFn_conjTranspose, mul_star_self_eq_norm_sq,
          rayleighFn_posSemidef_eq_ofReal_re hC ξ]
      rw [Complex.ofReal_mul]
    rw [hfun, integral_complex_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    simp [RCLike.re_to_complex]
  rw [hlhs] at h3
  have hstar_term : Aᴴ.trace * (A * C).trace = star (A.trace * (Aᴴ * C).trace) := by
    rw [star_mul', Matrix.trace_conjTranspose, ← Matrix.trace_conjTranspose (Aᴴ * C),
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC.isHermitian.eq,
      Matrix.trace_mul_comm C A]
  have hCtr : C.trace = (RCLike.re C.trace : ℂ) :=
    isHermitian_trace_eq_ofReal_re hC.isHermitian
  have hAAtr : (A * Aᴴ).trace = ((Matrix.schattenNorm 2 A ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm A Aᴴ, Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
    exact isHermitian_trace_eq_ofReal_re (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have hnorm_tr : A.trace * Aᴴ.trace = ((‖A.trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_conjTranspose, mul_star_self_eq_norm_sq]
  rw [hstar_term, hAAtr, hnorm_tr, hCtr] at h3
  simp only [map_add, RCLike.re_to_complex, Complex.star_def, Complex.conj_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h3 ⊢
  linarith

/-- Weighted second-moment identity against `dμ_C(ξ) = Re ⟨Cξ, ξ⟩ dσ(ξ)` (`withDensity` form)
for positive-semidefinite `C`. -/
theorem integral_norm_rayleighFn_sq_withDensity_of_posSemidef {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosSemidef) :
    (dnConst n : ℝ) *
        ∫ ξ, ‖rayleighFn n A ξ‖ ^ 2 ∂(rayleighWeightedSphereMeasure n C) =
      RCLike.re (A * Aᴴ * C + A * C * Aᴴ).trace +
        2 * RCLike.re (A.trace * (Aᴴ * C).trace) +
        RCLike.re C.trace * Matrix.schattenNorm 2 A ^ 2 +
        ‖A.trace‖ ^ 2 * RCLike.re C.trace := by
  rw [rayleighWeightedSphereMeasure_def]
  have hmeas : Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ENNReal.ofReal (RCLike.re (rayleighFn n C ξ)) :=
    ENNReal.measurable_ofReal.comp
      (RCLike.continuous_re.comp (rayleighFn n C).continuous).measurable
  have hlt_top : ∀ᵐ ξ ∂(complexSphereMeasure n),
      ENNReal.ofReal (RCLike.re (rayleighFn n C ξ)) < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt_top]
  have hcongr :
      (∫ ξ, (ENNReal.ofReal (RCLike.re (rayleighFn n C ξ))).toReal • ‖rayleighFn n A ξ‖ ^ 2
          ∂(complexSphereMeasure n)) =
        ∫ ξ, ‖rayleighFn n A ξ‖ ^ 2 * RCLike.re (rayleighFn n C ξ)
          ∂(complexSphereMeasure n) := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (rayleighFn_posSemidef_re_nonneg hC ξ), smul_eq_mul, mul_comm]
  rw [hcongr]
  exact integral_norm_rayleighFn_sq_mul_re_of_posSemidef hn A hC

/-- Closed-form absolute fourth spherical Rayleigh moment: exact trace expression for
`c_n ∫ |⟨Au, u⟩|^4 dσ(u)` when `0 < n`. -/
theorem integral_norm_rayleighFn_pow_four {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (cnConst n : ℝ) *
        ∫ u, ‖rayleighFn n A u‖ ^ 4 ∂(complexSphereMeasure n) =
      4 * RCLike.re (A ^ 2 * (Aᴴ) ^ 2).trace +
        2 * RCLike.re ((Aᴴ * A) ^ 2).trace +
        2 * (RCLike.re (Aᴴ * A).trace) ^ 2 +
        8 * RCLike.re (A.trace * (A * (Aᴴ) ^ 2).trace) +
        2 * RCLike.re ((A ^ 2).trace * (Aᴴ.trace) ^ 2) +
        ‖(A ^ 2).trace‖ ^ 2 +
        4 * RCLike.re (Aᴴ * A).trace * ‖A.trace‖ ^ 2 +
        ‖A.trace‖ ^ 4 := by
  have h4 := congrArg RCLike.re (integral_rayleighFn_mul_four hn A A Aᴴ Aᴴ)
  have hlhs :
      RCLike.re ((cnConst n : ℂ) *
          ∫ u, rayleighFn n A u * rayleighFn n A u * rayleighFn n Aᴴ u * rayleighFn n Aᴴ u
            ∂(complexSphereMeasure n)) =
        (cnConst n : ℝ) *
          ∫ u, ‖rayleighFn n A u‖ ^ 4 ∂(complexSphereMeasure n) := by
    have hfun :
        (fun u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
            rayleighFn n A u * rayleighFn n A u * rayleighFn n Aᴴ u * rayleighFn n Aᴴ u) =
          fun u ↦ ((‖rayleighFn n A u‖ ^ 4 : ℝ) : ℂ) := by
      ext u
      rw [rayleighFn_conjTranspose]
      have hc : rayleighFn n A u * rayleighFn n A u * star (rayleighFn n A u) *
          star (rayleighFn n A u) =
          (rayleighFn n A u * star (rayleighFn n A u)) ^ 2 := by ring
      rw [hc, mul_star_self_eq_norm_sq]
      push_cast; ring
    rw [hfun, integral_complex_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    simp [RCLike.re_to_complex]
  rw [hlhs] at h4
  have h6 :
      (A * A * Aᴴ * Aᴴ + A * A * Aᴴ * Aᴴ + A * Aᴴ * A * Aᴴ +
          A * Aᴴ * Aᴴ * A + A * Aᴴ * A * Aᴴ + A * Aᴴ * Aᴴ * A).trace =
        4 * (A ^ 2 * (Aᴴ) ^ 2).trace + 2 * ((Aᴴ * A) ^ 2).trace := by
    simp only [Matrix.trace_add]
    have ht1 : (A * A * Aᴴ * Aᴴ).trace = (A ^ 2 * (Aᴴ) ^ 2).trace := by
      simp [sq, Matrix.mul_assoc]
    have ht2 : (A * Aᴴ * A * Aᴴ).trace = ((Aᴴ * A) ^ 2).trace := by
      rw [trace_mul_four_cycle A Aᴴ A Aᴴ]; simp [sq, Matrix.mul_assoc]
    have ht3 : (A * Aᴴ * Aᴴ * A).trace = (A ^ 2 * (Aᴴ) ^ 2).trace := by
      rw [trace_mul_four_cycle A Aᴴ Aᴴ A, trace_mul_four_cycle Aᴴ Aᴴ A A,
        trace_mul_four_cycle Aᴴ A A Aᴴ]
      simp [sq, Matrix.mul_assoc]
    rw [ht1, ht2, ht3]; ring
  have ha1 : (A * Aᴴ * Aᴴ).trace = (A * (Aᴴ) ^ 2).trace := by simp [sq, Matrix.mul_assoc]
  have ha2 : (A * Aᴴ * A).trace = (A * A * Aᴴ).trace :=
    (trace_mul_three_cycle A Aᴴ A).trans (trace_mul_three_cycle Aᴴ A A)
  have hst13 : Aᴴ.trace * (A * A * Aᴴ).trace = star (A.trace * (A * (Aᴴ) ^ 2).trace) := by
    rw [star_mul', Matrix.trace_conjTranspose, ← Matrix.trace_conjTranspose (A * (Aᴴ) ^ 2)]
    simp [sq, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hAAh : (A * Aᴴ).trace = (RCLike.re (Aᴴ * A).trace : ℂ) := by
    rw [Matrix.trace_mul_comm A Aᴴ]
    exact isHermitian_trace_eq_ofReal_re (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
  have hA2st : (Aᴴ * Aᴴ).trace = star (A ^ 2).trace := by
    rw [← Matrix.trace_conjTranspose (A ^ 2)]; simp [sq, Matrix.conjTranspose_mul]
  have hAst : Aᴴ.trace = star A.trace := Matrix.trace_conjTranspose A
  have hnA2 : (A ^ 2).trace * star (A ^ 2).trace = ((‖(A ^ 2).trace‖ ^ 2 : ℝ) : ℂ) :=
    mul_star_self_eq_norm_sq _
  have hnA' : A.trace * Aᴴ.trace = ((‖A.trace‖ ^ 2 : ℝ) : ℂ) := by
    rw [hAst]; exact mul_star_self_eq_norm_sq _
  have hst_sq : A.trace * (A.trace * star (A ^ 2).trace) =
      star ((A ^ 2).trace * (Aᴴ.trace) ^ 2) := by
    rw [star_mul', star_pow, hAst, star_star]; ring
  have hcomb :
      (A * A * Aᴴ * Aᴴ + A * A * Aᴴ * Aᴴ + A * Aᴴ * A * Aᴴ +
          A * Aᴴ * Aᴴ * A + A * Aᴴ * A * Aᴴ + A * Aᴴ * Aᴴ * A).trace +
        A.trace * (A * Aᴴ * Aᴴ + A * Aᴴ * Aᴴ).trace +
        A.trace * (A * Aᴴ * Aᴴ + A * Aᴴ * Aᴴ).trace +
        Aᴴ.trace * (A * A * Aᴴ + A * Aᴴ * A).trace +
        Aᴴ.trace * (A * A * Aᴴ + A * Aᴴ * A).trace +
        (A * A).trace * ((Aᴴ * Aᴴ).trace + Aᴴ.trace * Aᴴ.trace) +
        (A * Aᴴ).trace * ((A * Aᴴ).trace + A.trace * Aᴴ.trace) +
        (A * Aᴴ).trace * ((A * Aᴴ).trace + A.trace * Aᴴ.trace) +
        A.trace * (A.trace * (Aᴴ * Aᴴ).trace + Aᴴ.trace * (A * Aᴴ).trace +
          Aᴴ.trace * (A * Aᴴ).trace) +
        A.trace * A.trace * Aᴴ.trace * Aᴴ.trace =
      4 * (A ^ 2 * (Aᴴ) ^ 2).trace + 2 * ((Aᴴ * A) ^ 2).trace +
        4 * (A.trace * (A * (Aᴴ) ^ 2).trace) +
        4 * star (A.trace * (A * (Aᴴ) ^ 2).trace) +
        (A ^ 2).trace * (Aᴴ.trace) ^ 2 +
        star ((A ^ 2).trace * (Aᴴ.trace) ^ 2) +
        ((2 * (RCLike.re (Aᴴ * A).trace) ^ 2 +
            ‖(A ^ 2).trace‖ ^ 2 +
            4 * RCLike.re (Aᴴ * A).trace * ‖A.trace‖ ^ 2 +
            ‖A.trace‖ ^ 4 : ℝ) : ℂ) := by
    rw [h6]
    simp only [Matrix.trace_add, ha1, ha2, hAAh, hA2st]
    rw [show (A * A).trace = (A ^ 2).trace by rw [sq]]
    calc 4 * (A ^ 2 * (Aᴴ) ^ 2).trace + 2 * ((Aᴴ * A) ^ 2).trace +
            A.trace * ((A * (Aᴴ) ^ 2).trace + (A * (Aᴴ) ^ 2).trace) +
            A.trace * ((A * (Aᴴ) ^ 2).trace + (A * (Aᴴ) ^ 2).trace) +
            Aᴴ.trace * ((A * A * Aᴴ).trace + (A * A * Aᴴ).trace) +
            Aᴴ.trace * ((A * A * Aᴴ).trace + (A * A * Aᴴ).trace) +
            (A ^ 2).trace * (star (A ^ 2).trace + Aᴴ.trace * Aᴴ.trace) +
            (RCLike.re (Aᴴ * A).trace : ℂ) *
              ((RCLike.re (Aᴴ * A).trace : ℂ) + A.trace * Aᴴ.trace) +
            (RCLike.re (Aᴴ * A).trace : ℂ) *
              ((RCLike.re (Aᴴ * A).trace : ℂ) + A.trace * Aᴴ.trace) +
            A.trace * (A.trace * star (A ^ 2).trace +
              Aᴴ.trace * (RCLike.re (Aᴴ * A).trace : ℂ) +
              Aᴴ.trace * (RCLike.re (Aᴴ * A).trace : ℂ)) +
            A.trace * A.trace * Aᴴ.trace * Aᴴ.trace
        = 4 * (A ^ 2 * (Aᴴ) ^ 2).trace + 2 * ((Aᴴ * A) ^ 2).trace +
            4 * (A.trace * (A * (Aᴴ) ^ 2).trace) +
            4 * (Aᴴ.trace * (A * A * Aᴴ).trace) +
            (A ^ 2).trace * (Aᴴ.trace) ^ 2 +
            A.trace * (A.trace * star (A ^ 2).trace) +
            (2 * (RCLike.re (Aᴴ * A).trace : ℂ) ^ 2 +
              (A ^ 2).trace * star (A ^ 2).trace +
              4 * (RCLike.re (Aᴴ * A).trace : ℂ) * (A.trace * Aᴴ.trace) +
              (A.trace * Aᴴ.trace) ^ 2) := by ring
      _ = 4 * (A ^ 2 * (Aᴴ) ^ 2).trace + 2 * ((Aᴴ * A) ^ 2).trace +
            4 * (A.trace * (A * (Aᴴ) ^ 2).trace) +
            4 * star (A.trace * (A * (Aᴴ) ^ 2).trace) +
            (A ^ 2).trace * (Aᴴ.trace) ^ 2 +
            star ((A ^ 2).trace * (Aᴴ.trace) ^ 2) +
            ((2 * (RCLike.re (Aᴴ * A).trace) ^ 2 +
                ‖(A ^ 2).trace‖ ^ 2 +
                4 * RCLike.re (Aᴴ * A).trace * ‖A.trace‖ ^ 2 +
                ‖A.trace‖ ^ 4 : ℝ) : ℂ) := by
          rw [hst13, hst_sq, hnA2, hnA']
          push_cast; ring
  rw [hcomb] at h4
  simp only [map_add, RCLike.re_to_complex, Complex.star_def, Complex.conj_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.ofReal_re] at h4 ⊢
  linarith

private lemma schattenNorm_two_sq_pow_two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.schattenNorm 2 (A ^ 2) ^ 2 = RCLike.re (A ^ 2 * (Aᴴ) ^ 2).trace := by
  rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  have hct : (A ^ 2)ᴴ = (Aᴴ) ^ 2 := by simp [sq, Matrix.conjTranspose_mul]
  rw [hct, Matrix.trace_mul_comm ((Aᴴ) ^ 2) (A ^ 2)]

private lemma schattenNorm_four_pow_four {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.schattenNorm 4 A ^ 4 = RCLike.re ((Aᴴ * A) ^ 2).trace := by
  have h := Matrix.schattenNorm_rpow_eq (p := 4) (by norm_num) A
  have h1 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [h1, Real.rpow_natCast, CFC.rpow_natCast (CFC.abs A) 4 (CFC.abs_nonneg A)] at h
  have habs4 : (CFC.abs A) ^ 4 = (Aᴴ * A) ^ 2 := by
    have hmul : (4 : ℕ) = 2 * 2 := rfl
    rw [hmul, pow_mul, sq (CFC.abs A), Matrix.abs_mul_self]
  rw [habs4] at h
  exact h

/-- Fourth-power Schatten identity for `Φ'_4(A)` when `0 < n`:
`c_n Φ'_4(A)^4` expressed in terms of `‖A^2‖_F^2`, `‖A‖_{(4)}^4`, `‖A‖_F^2`, and traces. -/
theorem phiPrime_four_pow_four {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (cnConst n : ℝ) * phiPrime n 4 A ^ 4 =
      4 * Matrix.schattenNorm 2 (A ^ 2) ^ 2 +
        2 * Matrix.schattenNorm 4 A ^ 4 +
        2 * Matrix.schattenNorm 2 A ^ 4 +
        8 * RCLike.re (A.trace * (A * (Aᴴ) ^ 2).trace) +
        2 * RCLike.re ((A ^ 2).trace * (Aᴴ.trace) ^ 2) +
        4 * Matrix.schattenNorm 2 A ^ 2 * ‖A.trace‖ ^ 2 +
        ‖(A ^ 2).trace‖ ^ 2 +
        ‖A.trace‖ ^ 4 := by
  have hp : phiPrime n 4 A ^ 4 =
      ∫ u, ‖rayleighFn n A u‖ ^ 4 ∂(complexSphereMeasure n) := by
    simpa only [Nat.cast_ofNat] using phiPrime_pow_nat_eq n (k := 4) (by decide) A
  rw [hp, integral_norm_rayleighFn_pow_four hn A, schattenNorm_two_sq_pow_two,
    schattenNorm_four_pow_four]
  have hf : Matrix.schattenNorm 2 A ^ 4 = (RCLike.re (Aᴴ * A).trace) ^ 2 := by
    calc Matrix.schattenNorm 2 A ^ 4
        = (Matrix.schattenNorm 2 A ^ 2) ^ 2 := by ring
      _ = (RCLike.re (Aᴴ * A).trace) ^ 2 := by
          rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  rw [hf, Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
  ring

/-- **Exact closed-form formula for `Φ'_4(A)`.** For `0 < n` and any
`A : Matrix (Fin n) (Fin n) ℂ`, `Φ'_4(A)` is given explicitly in terms of `‖A^2‖_F`, `‖A‖_{(4)}`,
`‖A‖_F`, and trace invariants of `A`. -/
theorem phiPrime_four_eq {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    phiPrime n 4 A =
      ((4 * Matrix.schattenNorm 2 (A ^ 2) ^ 2 +
          2 * Matrix.schattenNorm 4 A ^ 4 +
          2 * Matrix.schattenNorm 2 A ^ 4 +
          8 * RCLike.re (A.trace * (A * (Aᴴ) ^ 2).trace) +
          2 * RCLike.re ((A ^ 2).trace * (Aᴴ.trace) ^ 2) +
          4 * Matrix.schattenNorm 2 A ^ 2 * ‖A.trace‖ ^ 2 +
          ‖(A ^ 2).trace‖ ^ 2 +
          ‖A.trace‖ ^ 4) /
        (cnConst n : ℝ)) ^ (1 / 4 : ℝ) := by
  have hpow := phiPrime_four_pow_four hn A
  have hp : phiPrime n 4 A ^ 4 =
      ∫ ξ, ‖rayleighFn n A ξ‖ ^ 4 ∂(complexSphereMeasure n) := by
    simpa only [Nat.cast_ofNat] using phiPrime_pow_nat_eq n (k := 4) (by decide) A
  rw [hp] at hpow
  have hcn_ne : (cnConst n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (cnConst_pos hn).ne'
  have hint_eq :
      ∫ ξ, ‖rayleighFn n A ξ‖ ^ 4 ∂(complexSphereMeasure n) =
        (4 * Matrix.schattenNorm 2 (A ^ 2) ^ 2 +
            2 * Matrix.schattenNorm 4 A ^ 4 +
            2 * Matrix.schattenNorm 2 A ^ 4 +
            8 * RCLike.re (A.trace * (A * (Aᴴ) ^ 2).trace) +
            2 * RCLike.re ((A ^ 2).trace * (Aᴴ.trace) ^ 2) +
            4 * Matrix.schattenNorm 2 A ^ 2 * ‖A.trace‖ ^ 2 +
            ‖(A ^ 2).trace‖ ^ 2 +
            ‖A.trace‖ ^ 4) /
          (cnConst n : ℝ) := by
    rw [eq_div_iff hcn_ne, mul_comm]
    exact hpow
  rw [phiPrime_def]
  have hrpow :
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          ‖rayleighFn n A ξ‖ ^ (4 : ℝ)) =
        fun ξ ↦ ‖rayleighFn n A ξ‖ ^ 4 := by
    ext ξ; exact Real.rpow_ofNat _ 4
  rw [hrpow, hint_eq]

end Papers.arxiv_2106_03810

end
