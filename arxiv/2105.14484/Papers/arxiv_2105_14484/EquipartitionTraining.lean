module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Chao Xu, Li Wang, Yusha Liu,
   Lu Gan, Lajos Hanzo, "Joint Training of the Superimposed Direct and Reflected Links in
   Reconfigurable Intelligent Surface Assisted Multiuser Communications", arXiv:2105.14484 (v1),
   https://arxiv.org/abs/2105.14484. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2105_14484.ChannelDistributions
public import Papers.arxiv_2105_14484.SystemModel

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Equi-Partition RIS Configuration, Proposition 3, and Constellation Gain Bound

Section 4.2.2, Appendix A3, and comparison footnote of `arXiv:2105.14484v1` under standard Lean
axioms: `rcPairwiseDistSq`/`elemPairwiseDistSq` (`eq4-29`..`eq4-32`), `equiPartitionGainCoeff`
(`eq4-34`), Proposition 3 (`eq4-33`, proved directly without Appendix B's false inequality),
`standingEquiPartitionModel_nonempty`, and constellation optimality (`§4.2.2`).

## Source correspondence
* `bare_jrnl.tex` (`arXiv:2105.14484v1`):
  `eq4-29`..`eq4-32`, `eq4-34`, `eq4-33`, and Section 4.2.2 footnote.
-/

public section
noncomputable section
namespace Papers.arxiv_2105_14484

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-! ### 1. Euclidean-Distance Maximization (`eq4-29`..`eq4-32`) -/

/-- Total pairwise squared Euclidean distance across `Q` candidate length-`N` RCs. -/
def rcPairwiseDistSq {Q N : ℕ} (Φ : Fin Q → Fin N → ℂ) : ℝ :=
  ∑ q : Fin Q, ∑ q' ∈ Finset.univ.erase q, ∑ n : Fin N, ‖Φ q n - Φ q' n‖ ^ 2
/-- Unfolding formula for `rcPairwiseDistSq`. -/
theorem rcPairwiseDistSq_def {Q N : ℕ} (Φ : Fin Q → Fin N → ℂ) : rcPairwiseDistSq Φ =
    ∑ q : Fin Q, ∑ q' ∈ Finset.univ.erase q, ∑ n : Fin N, ‖Φ q n - Φ q' n‖ ^ 2 := by rfl
/-- Pairwise squared Euclidean distance across `Q` phases for one reflecting element. -/
def elemPairwiseDistSq {Q : ℕ} (φ : Fin Q → ℂ) : ℝ :=
  ∑ q : Fin Q, ∑ q' ∈ Finset.univ.erase q, ‖φ q - φ q'‖ ^ 2
/-- Unfolding formula for `elemPairwiseDistSq`. -/
theorem elemPairwiseDistSq_def {Q : ℕ} (φ : Fin Q → ℂ) : elemPairwiseDistSq φ =
    ∑ q : Fin Q, ∑ q' ∈ Finset.univ.erase q, ‖φ q - φ q'‖ ^ 2 := by rfl
/-- Decomposition of `rcPairwiseDistSq` as the elementwise sum of `elemPairwiseDistSq`. -/
theorem rcPairwiseDistSq_eq_sum_elem {Q N : ℕ} (Φ : Fin Q → Fin N → ℂ) :
    rcPairwiseDistSq Φ = ∑ n : Fin N, elemPairwiseDistSq (fun q ↦ Φ q n) := by
  rw [rcPairwiseDistSq_def]; simp_rw [elemPairwiseDistSq_def]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma norm_sum_sq_eq_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (f i * star (f j)).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj,
    ← Complex.star_def, Finset.sum_mul, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [star_sum, Finset.mul_sum, Complex.re_sum]

/-- Closed form of `elemPairwiseDistSq` on unit phases: `2 * Q ^ 2 - 2 * ‖∑ q, φ q‖ ^ 2`. -/
theorem elemPairwiseDistSq_eq {Q : ℕ} {φ : Fin Q → ℂ} (hφ : ∀ q, ‖φ q‖ = 1) :
    elemPairwiseDistSq φ = 2 * (Q : ℝ) ^ 2 - 2 * ‖∑ q : Fin Q, φ q‖ ^ 2 := by
  have hsum : elemPairwiseDistSq φ = ∑ q : Fin Q, ∑ q' : Fin Q, ‖φ q - φ q'‖ ^ 2 := by
    rw [elemPairwiseDistSq_def]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (‖φ q - φ ·‖ ^ 2) (Finset.mem_univ q)]; simp
  have hterm (q q' : Fin Q) : ‖φ q - φ q'‖ ^ 2 = 2 - 2 * (φ q * star (φ q')).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hφ q, hφ q', Complex.star_def, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]; ring
  rw [hsum]; simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, norm_sum_sq_eq_re]; ring

/-- Single-element pairwise squared distance bound: `elemPairwiseDistSq φ ≤ 2 * Q ^ 2`. -/
theorem elemPairwiseDistSq_le {Q : ℕ} {φ : Fin Q → ℂ} (hφ : ∀ q, ‖φ q‖ = 1) :
    elemPairwiseDistSq φ ≤ 2 * (Q : ℝ) ^ 2 := by
  rw [elemPairwiseDistSq_eq hφ]; linarith [sq_nonneg ‖∑ q : Fin Q, φ q‖]
/-- Equality `elemPairwiseDistSq φ = 2 * Q ^ 2` holds iff the phases sum to zero. -/
theorem elemPairwiseDistSq_eq_iff {Q : ℕ} {φ : Fin Q → ℂ} (hφ : ∀ q, ‖φ q‖ = 1) :
    elemPairwiseDistSq φ = 2 * (Q : ℝ) ^ 2 ↔ ∑ q : Fin Q, φ q = 0 := by
  rw [elemPairwiseDistSq_eq hφ, sub_eq_self, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero]; norm_num
/-- Global upper bound on total pairwise squared distance across `N` elements and `Q` periods. -/
theorem rcPairwiseDistSq_le {Q N : ℕ} {Φ : Fin Q → Fin N → ℂ} (hΦ : ∀ q n, ‖Φ q n‖ = 1) :
    rcPairwiseDistSq Φ ≤ 2 * (N : ℝ) * (Q : ℝ) ^ 2 := by
  rw [rcPairwiseDistSq_eq_sum_elem]
  exact (Finset.sum_le_sum fun n _ ↦ elemPairwiseDistSq_le (hΦ · n)).trans_eq (by simp; ring)
/-- Equality `rcPairwiseDistSq Φ = 2 * N * Q ^ 2` holds iff every element's phases sum to zero. -/
theorem rcPairwiseDistSq_eq_iff {Q N : ℕ} {Φ : Fin Q → Fin N → ℂ} (hΦ : ∀ q n, ‖Φ q n‖ = 1) :
    rcPairwiseDistSq Φ = 2 * (N : ℝ) * (Q : ℝ) ^ 2 ↔ ∀ n : Fin N, ∑ q : Fin Q, Φ q n = 0 := by
  rw [rcPairwiseDistSq_eq_sum_elem,
    show 2 * (N : ℝ) * (Q : ℝ) ^ 2 = ∑ _n : Fin N, (2 * (Q : ℝ) ^ 2) by simp; ring,
    Finset.sum_eq_sum_iff_of_le fun n _ ↦ elemPairwiseDistSq_le (hΦ · n)]
  exact ⟨fun h n ↦ (elemPairwiseDistSq_eq_iff (hΦ · n)).mp (h n (Finset.mem_univ n)),
    fun h n _ ↦ (elemPairwiseDistSq_eq_iff (hΦ · n)).mpr (h n)⟩

private lemma exp_I_ofReal_eq (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
private lemma exp_I_ofReal_re (t : ℝ) : (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t := by
  rw [exp_I_ofReal_eq]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
private lemma star_exp_I_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (Complex.I * ((-t : ℝ) : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
private lemma re_exp_mul_star_exp (θ t : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ)) * star (Complex.exp (Complex.I * (t : ℂ)))).re =
      Real.cos (θ - t) := by
  rw [star_exp_I_ofReal, ← Complex.exp_add, show Complex.I * (θ : ℂ) +
    Complex.I * (((-t : ℝ) : ℂ)) = Complex.I * (((θ - t : ℝ) : ℂ)) by push_cast; ring,
    exp_I_ofReal_re]

/-- Partial derivative of `elemPairwiseDistSq` wrt angle `θ q`, matching `(4-31)`. -/
theorem elemPairwiseDistSq_hasDerivAt {Q : ℕ} (θ : Fin Q → ℝ) (q : Fin Q) :
    HasDerivAt (fun t : ℝ ↦ elemPairwiseDistSq (fun r : Fin Q ↦ Complex.exp
        (Complex.I * (Function.update θ q t r : ℂ))))
      (-4 * ∑ q' : Fin Q, (Complex.exp (Complex.I * (θ q' : ℂ)) *
        star (Complex.exp (Complex.I * (θ q : ℂ)))).im) (θ q) := by
  let φ : Fin Q → ℂ := fun r ↦ Complex.exp (Complex.I * (θ r : ℂ))
  let S : ℂ := ∑ r ∈ Finset.univ.erase q, φ r
  have hz (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by simp
  have hfn (t : ℝ) : elemPairwiseDistSq (fun r : Fin Q ↦ Complex.exp (Complex.I *
      (Function.update θ q t r : ℂ))) = (2 * (Q : ℝ) ^ 2 - 2 * (1 + ‖S‖ ^ 2)) +
        (-4) * (S.re * Real.cos t + S.im * Real.sin t) := by
    have hsum : ∑ r : Fin Q, Complex.exp (Complex.I * (Function.update θ q t r : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ)) + S := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q)]
      exact congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun r hr ↦ by
        simp [φ, Function.update_of_ne (Finset.mem_erase.mp hr).1])
    have hnsq : ‖Complex.exp (Complex.I * (t : ℂ)) + S‖ ^ 2 =
        1 + ‖S‖ ^ 2 + 2 * (S.re * Real.cos t + S.im * Real.sin t) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hz t, one_pow, exp_I_ofReal_eq, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring
    rw [elemPairwiseDistSq_eq fun _ ↦ hz _, hsum, hnsq]; ring
  have him : (∑ q' : Fin Q, (φ q' * star (φ q)).im) =
      -(S.re * Real.sin (θ q)) + S.im * Real.cos (θ q) := by
    rw [← Finset.add_sum_erase Finset.univ (fun q' ↦ (φ q' * star (φ q)).im) (Finset.mem_univ q),
      show (φ q * star (φ q)).im = 0 by rw [Complex.star_def, Complex.mul_conj]; simp, zero_add,
      show (∑ q' ∈ Finset.univ.erase q, (φ q' * star (φ q)).im) = (S * star (φ q)).im by
        rw [Finset.sum_mul, Complex.im_sum],
      show φ q = Complex.exp (Complex.I * (θ q : ℂ)) from rfl, exp_I_ofReal_eq, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  convert ((((Real.hasDerivAt_cos (θ q)).const_mul S.re).add ((Real.hasDerivAt_sin
    (θ q)).const_mul S.im)).const_mul (-4)).const_add (2 * (Q : ℝ) ^ 2 - 2 * (1 + ‖S‖ ^ 2))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall hfn) using 1; rw [him]; ring

/-- Equi-partition RIS phase shift at candidate period `q : Fin Q` from base phase `φ₀ : ℂ`. -/
def equiPartitionPhase (Q : ℕ) (φ₀ : ℂ) (q : Fin Q) : ℂ :=
  φ₀ * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (Q : ℂ))
/-- Unfolding formula for `equiPartitionPhase`. -/
theorem equiPartitionPhase_def (Q : ℕ) (φ₀ : ℂ) (q : Fin Q) : equiPartitionPhase Q φ₀ q =
    φ₀ * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (Q : ℂ)) := by rfl
/-- Evaluation lemma for `equiPartitionPhase`. -/
@[simp, grind =] theorem equiPartitionPhase_apply (Q : ℕ) (φ₀ : ℂ) (q : Fin Q) :
    equiPartitionPhase Q φ₀ q =
      φ₀ * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (Q : ℂ)) := by rfl
/-- Every equi-partition phase has unit modulus whenever `‖φ₀‖ = 1`. -/
theorem equiPartitionPhase_unitModulus (Q : ℕ) {φ₀ : ℂ} (hφ₀ : ‖φ₀‖ = 1) (q : Fin Q) :
    ‖equiPartitionPhase Q φ₀ q‖ = 1 := by
  rw [equiPartitionPhase_def, norm_mul, hφ₀, one_mul, show 2 * Real.pi * Complex.I * (q : ℂ) /
    (Q : ℂ) = (((2 * Real.pi * (q : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
/-- For `2 ≤ Q`, the regular `Q`-gon equi-partition phases sum to zero. -/
theorem equiPartitionPhase_sum_eq_zero {Q : ℕ} (hQ : 2 ≤ Q) (φ₀ : ℂ) :
    ∑ q : Fin Q, equiPartitionPhase Q φ₀ q = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (Q : ℂ))
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζQ : ζ ^ Q = 1 := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hQ0, Complex.exp_two_pi_mul_I]
  have hζ1 : ζ ≠ 1 := fun h ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hkInt : k * (Q : ℤ) = 1 := by exact_mod_cast (show (k : ℂ) * (Q : ℂ) = 1 by
      have := congrArg (fun z : ℂ ↦ z * (Q : ℂ) / (2 * Real.pi * Complex.I)) hk
      field_simp [hQ0, h2pi] at this ⊢; linear_combination -this)
    have hQ2 : (2 : ℤ) ≤ Q := by exact_mod_cast hQ
    rcases le_or_gt k 0 with hk0 | hk0 <;> nlinarith
  have hsum0 : ∑ q ∈ Finset.range Q, ζ ^ q = 0 :=
    (mul_eq_zero.mp (by rw [geom_sum_mul, hζQ, sub_self])).resolve_right (sub_ne_zero.mpr hζ1)
  simp_rw [equiPartitionPhase_def, show ∀ q : Fin Q, Complex.exp (2 * Real.pi * Complex.I *
    (q : ℂ) / (Q : ℂ)) = ζ ^ (q : ℕ) from fun q ↦ by rw [← Complex.exp_nat_mul]; congr 1; ring,
    ← Finset.mul_sum, Fin.sum_univ_eq_sum_range, hsum0, mul_zero]
/-- Equi-partition phases satisfy stationarity `(4-31)` for all `Q` and `q : Fin Q`. -/
theorem equiPartitionPhase_stationary (Q : ℕ) (φ₀ : ℂ) (q : Fin Q) :
    ∑ q' : Fin Q, (equiPartitionPhase Q φ₀ q' * star (equiPartitionPhase Q φ₀ q)).im = 0 := by
  by_cases hQ : 2 ≤ Q
  · rw [← Complex.im_sum, ← Finset.sum_mul, equiPartitionPhase_sum_eq_zero hQ φ₀, zero_mul,
      Complex.zero_im]
  · have hQ1 : Q = 1 := by have := q.isLt; omega
    subst hQ1; rw [Fin.sum_univ_one, Fin.eq_zero q, Complex.star_def, Complex.mul_conj]
    exact Complex.ofReal_im _
/-- Single-element optimality: for `2 ≤ Q`, `equiPartitionPhase Q φ₀` maximizes
`elemPairwiseDistSq`. -/
theorem equiPartitionPhase_maximizes {Q : ℕ} (hQ : 2 ≤ Q) {φ₀ : ℂ} (hφ₀ : ‖φ₀‖ = 1) :
    elemPairwiseDistSq (equiPartitionPhase Q φ₀) = 2 * (Q : ℝ) ^ 2 :=
  (elemPairwiseDistSq_eq_iff (equiPartitionPhase_unitModulus Q hφ₀)).mpr
    (equiPartitionPhase_sum_eq_zero hQ φ₀)
/-- Multi-element optimality (`eq4-29`): equi-partition achieves `2 * N * Q ^ 2`. -/
theorem rcEquiPartitionPhase_maximizes {Q N : ℕ} (hQ : 2 ≤ Q) {φ₀ : Fin N → ℂ}
    (hφ₀ : ∀ n, ‖φ₀ n‖ = 1) :
    rcPairwiseDistSq (fun q n ↦ equiPartitionPhase Q (φ₀ n) q) = 2 * (N : ℝ) * (Q : ℝ) ^ 2 :=
  (rcPairwiseDistSq_eq_iff (fun q n ↦ equiPartitionPhase_unitModulus Q (hφ₀ n) q)).mpr
    (fun n ↦ equiPartitionPhase_sum_eq_zero hQ (φ₀ n))

/-! ### 2. Equi-Partition Cosine Gain Coefficient and Expectation (`eq4-34`) -/

/-- Expected maximum cosine gain `sin (π / Q) / (π / Q)` of the equi-partition configuration. -/
def equiPartitionGainCoeff (Q : ℕ) : ℝ :=
  if Q = 0 then 0 else Real.sin (Real.pi / Q) / (Real.pi / Q)
/-- Unfolding formula for `equiPartitionGainCoeff`. -/
theorem equiPartitionGainCoeff_def (Q : ℕ) : equiPartitionGainCoeff Q =
    if Q = 0 then 0 else Real.sin (Real.pi / Q) / (Real.pi / Q) := by rfl
/-- Value of `equiPartitionGainCoeff` at `Q = 0`. -/
@[simp, grind =] theorem equiPartitionGainCoeff_zero : equiPartitionGainCoeff 0 = 0 := by
  simp [equiPartitionGainCoeff_def]
/-- For `1 ≤ Q`, `equiPartitionGainCoeff Q` equals `Real.sinc (π / Q)`. -/
theorem equiPartitionGainCoeff_eq_sinc {Q : ℕ} (hQ : 1 ≤ Q) :
    equiPartitionGainCoeff Q = Real.sinc (Real.pi / Q) := by
  rw [equiPartitionGainCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    Real.sinc_of_ne_zero (div_ne_zero Real.pi_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
/-- Value of `equiPartitionGainCoeff` at `Q = 1`. -/
@[simp, grind =] theorem equiPartitionGainCoeff_one : equiPartitionGainCoeff 1 = 0 := by
  simp [equiPartitionGainCoeff_def, Real.sin_pi]
/-- Strict positivity of `equiPartitionGainCoeff Q` for `2 ≤ Q`. -/
theorem equiPartitionGainCoeff_pos {Q : ℕ} (hQ : 2 ≤ Q) : 0 < equiPartitionGainCoeff Q := by
  rw [equiPartitionGainCoeff_eq_sinc (by omega)]; refine Real.sinc_pos ?_
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
  have hQge2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  rw [abs_of_pos (div_pos Real.pi_pos hQpos), div_lt_iff₀ hQpos]; nlinarith [Real.pi_pos]
/-- Nonnegativity of `equiPartitionGainCoeff Q` for all `Q : ℕ`. -/
theorem equiPartitionGainCoeff_nonneg (Q : ℕ) : 0 ≤ equiPartitionGainCoeff Q := by
  by_cases hQ : Q < 2
  · interval_cases Q <;> simp
  · exact (equiPartitionGainCoeff_pos (not_lt.mp hQ)).le
/-- Strict upper bound `equiPartitionGainCoeff Q < 1` for all `1 ≤ Q`. -/
theorem equiPartitionGainCoeff_lt_one {Q : ℕ} (hQ : 1 ≤ Q) : equiPartitionGainCoeff Q < 1 := by
  have hx : 0 < Real.pi / (Q : ℝ) := div_pos Real.pi_pos (Nat.cast_pos.mpr hQ)
  rw [equiPartitionGainCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), div_lt_one hx]
  exact Real.sin_lt hx

private lemma continuous_sup'_fin {Q : ℕ} (hQ : 1 ≤ Q) {α : Type*} [TopologicalSpace α]
    (f : Fin Q → α → ℝ) (hf : ∀ q, Continuous (f q)) :
    Continuous (fun x ↦ Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q ↦ f q x)) := by
  have haux {s : Finset (Fin Q)} (hs : s.Nonempty) : Continuous (fun x ↦ s.sup' hs (f · x)) := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa only [Finset.sup'_singleton] using hf a
    | cons a s _ hs ih => simpa only [Finset.sup'_cons hs] using (hf a).max ih
  exact haux ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
private lemma abs_sup'_le_one {Q : ℕ} (hQ : 1 ≤ Q) {f : Fin Q → ℝ} (hf : ∀ q, |f q| ≤ 1) :
    ‖Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ f‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]; exact ⟨(abs_le.mp (hf ⟨0, hQ⟩)).1.trans
    (Finset.le_sup' f (Finset.mem_univ _)), Finset.sup'_le _ _ fun q _ ↦ (abs_le.mp (hf q)).2⟩
private lemma sup'_const_add_mul {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    (c : ℝ) {a : ℝ} (ha : 0 ≤ a) : s.sup' hs (fun i ↦ c + a * f i) = c + a * s.sup' hs f := by
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
  exact le_antisymm (Finset.sup'_le _ _ fun i hi ↦ by
      have := mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) ha; linarith)
    (hmax ▸ Finset.le_sup' (fun i ↦ c + a * f i) hi₀)
private lemma cos_le_cos_of_abs_le_min {x y a : ℝ} (hx : |a| ≤ x) (hy : |a| ≤ y)
    (hsum : x + y = 2 * Real.pi) : Real.cos x ≤ Real.cos a := by
  have hm : min x y ≤ Real.pi := by linarith [min_le_left x y, min_le_right x y]
  have hcos : Real.cos x = Real.cos (min x y) := by
    rcases le_total x y with h | h <;> [rw [min_eq_left h];
      rw [min_eq_right h, show x = 2 * Real.pi - y by linarith, Real.cos_two_pi_sub]]
  rw [hcos, ← Real.cos_abs a]; exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg a,
    (le_min hx hy).trans hm⟩ ⟨(abs_nonneg a).trans (le_min hx hy), hm⟩ (le_min hx hy)
private lemma cos_add_two_pi_mul_le {Q m : ℕ} (hQ : 1 ≤ Q) (hm1 : 1 ≤ m) (hmQ : m ≤ Q - 1)
    {s : ℝ} (hs : |s| ≤ Real.pi / Q) :
    Real.cos ((m : ℝ) * (2 * Real.pi / Q) + s) ≤ Real.cos s := by
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ; have h2p : 0 ≤ 2 * Real.pi / Q := by positivity
  have hQmul : (Q : ℝ) * (2 * Real.pi / Q) = 2 * Real.pi := mul_div_cancel₀ _ hQpos.ne'
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmQ' : (m : ℝ) + 1 ≤ Q := by exact_mod_cast (show m + 1 ≤ Q by omega)
  have h2 : 2 * (Real.pi / Q) = 2 * Real.pi / Q := (mul_div_assoc 2 Real.pi Q).symm
  have hs' := abs_le.mp hs
  exact cos_le_cos_of_abs_le_min (y := 2 * Real.pi - ((m : ℝ) * (2 * Real.pi / Q) + s))
    (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (by ring)
private lemma max_cos_equi_on_interval {Q : ℕ} (hQ : 1 ≤ Q) (k : ℕ) (hk : k < Q) {t : ℝ}
    (ht : t ∈ Set.Icc ((2 * (k : ℝ) - 1) * Real.pi / Q) ((2 * (k : ℝ) + 1) * Real.pi / Q)) :
    Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
        (fun q : Fin Q ↦ Real.cos (t - 2 * Real.pi * (q : ℝ) / Q)) =
      Real.cos (t - 2 * Real.pi * (k : ℝ) / Q) := by
  refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) (Finset.le_sup' (fun q : Fin Q ↦
    Real.cos (t - 2 * Real.pi * (q : ℝ) / Q)) (Finset.mem_univ (⟨k, hk⟩ : Fin Q)))
  have ha : |t - 2 * Real.pi * (k : ℝ) / Q| ≤ Real.pi / Q := abs_le.mpr ⟨by linarith [ht.1,
    show (2 * (k : ℝ) - 1) * Real.pi / Q = 2 * Real.pi * (k : ℝ) / Q - Real.pi / Q by ring],
    by linarith [ht.2, show (2 * (k : ℝ) + 1) * Real.pi / Q =
      2 * Real.pi * (k : ℝ) / Q + Real.pi / Q by ring]⟩
  rcases lt_trichotomy q.1 k with hlt | heq | hgt
  · rw [show t - 2 * Real.pi * (q : ℝ) / Q = ((k - q.1 : ℕ) : ℝ) * (2 * Real.pi / Q) +
      (t - 2 * Real.pi * (k : ℝ) / Q) by rw [Nat.cast_sub hlt.le]; ring]
    exact cos_add_two_pi_mul_le hQ (by omega) (by omega) ha
  · simp [heq]
  · rw [← Real.cos_neg (t - 2 * Real.pi * (q : ℝ) / Q), ← Real.cos_neg (t - 2 * Real.pi *
        (k : ℝ) / Q), show -(t - 2 * Real.pi * (q : ℝ) / Q) = ((q.1 - k : ℕ) : ℝ) *
        (2 * Real.pi / Q) + (-(t - 2 * Real.pi * (k : ℝ) / Q)) by rw [Nat.cast_sub hgt.le]; ring]
    exact cos_add_two_pi_mul_le hQ (by omega) (by omega) (by rwa [abs_neg])
private lemma integral_periodic_piecewise_cos {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_per : Function.Periodic F (2 * Real.pi)) (a c : ℕ → ℝ) (Q : ℕ)
    (ha_per : a Q = a 0 + 2 * Real.pi) (ha_le : ∀ k < Q, a k ≤ a (k + 1))
    (hF_piece : ∀ k < Q, ∀ θ ∈ Set.Icc (a k) (a (k + 1)), F θ = Real.cos (θ - c k)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ =
      ∑ k ∈ Finset.range Q, (Real.sin (a (k + 1) - c k) - Real.sin (a k - c k)) := by
  rw [show ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ = ∫ θ in (a 0)..(a Q), F θ by
      rw [ha_per]; simpa [zero_add] using (hF_per.intervalIntegral_add_eq (a 0) 0).symm,
    ← intervalIntegral.sum_integral_adjacent_intervals fun _ _ ↦
      hF_cont.continuousOn.intervalIntegrable]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; have hkQ := Finset.mem_range.mp hk
  rw [intervalIntegral.integral_congr fun θ hθ ↦
    hF_piece k hkQ θ ((Set.uIcc_of_le (ha_le k hkQ)).symm ▸ hθ)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ ((Real.hasDerivAt_sin _).comp
    θ ((hasDerivAt_id' θ).sub_const _)).congr_deriv (mul_one _))
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable

/-- Expected maximum cosine gain under equi-partition phase shifts (`eq4-34`). -/
theorem integral_max_re_equiPartition {Q : ℕ} (hQ : 1 ≤ Q) {u : ℂ} (hu : ‖u‖ = 1) :
    ∫ φ : ℂ, Finset.univ.sup' ⟨(⟨0, hQ⟩ : Fin Q), Finset.mem_univ _⟩
        (fun q : Fin Q ↦ (star (equiPartitionPhase Q φ q) * u).re) ∂unitPhaseMeasure =
      Real.sin (Real.pi / Q) / (Real.pi / Q) := by
  have h0 : (Finset.univ : Finset (Fin Q)).Nonempty := ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
  let ζ : Fin Q → ℂ := fun q ↦ Complex.exp (Complex.I * (((2 * Real.pi * (q : ℝ) / Q : ℝ) : ℂ)))
  let g : ℂ → ℝ := fun ψ ↦ Finset.univ.sup' h0 (fun q : Fin Q ↦ (ψ * star (ζ q)).re)
  have hg : Continuous g :=
    continuous_sup'_fin hQ _ fun _ ↦ Complex.continuous_re.comp (by fun_prop)
  have hrot : (∫ φ : ℂ, Finset.univ.sup' h0 (fun q : Fin Q ↦ (star (equiPartitionPhase Q φ q) *
      u).re) ∂unitPhaseMeasure) = ∫ ψ : ℂ, g ψ ∂unitPhaseMeasure := by
    (conv_rhs => rw [← map_mul_star_unitPhaseMeasure hu])
    rw [integral_map (by fun_prop) hg.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    simp only [g, equiPartitionPhase_def, star_mul]; congr 1; funext q
    rw [show 2 * Real.pi * Complex.I * (q : ℂ) / (Q : ℂ) =
      Complex.I * (((2 * Real.pi * (q : ℝ) / Q : ℝ) : ℂ)) by push_cast; ring]; congr 1; ring
  let F : ℝ → ℝ := fun θ ↦ Finset.univ.sup' h0
    (fun q : Fin Q ↦ Real.cos (θ - 2 * Real.pi * (q : ℝ) / Q))
  have hF_eq (θ : ℝ) : g (Complex.exp (Complex.I * (θ : ℂ))) = F θ := by
    simp only [g, F]; congr 1; funext q; exact re_exp_mul_star_exp θ (2 * Real.pi * (q : ℝ) / Q)
  let a : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) - 1) * Real.pi / Q
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hF_per : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
    simp only [F]; congr 1; funext q; rw [show θ + 2 * Real.pi - 2 * Real.pi * (q : ℝ) / Q =
      (θ - 2 * Real.pi * (q : ℝ) / Q) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have ha_per : a Q = a 0 + 2 * Real.pi := by simp only [a]; field_simp [hQpos.ne']; ring
  have ha_le : ∀ k < Q, a k ≤ a (k + 1) := fun k _ ↦ by
    have hstep : a (k + 1) - a k = 2 * Real.pi / Q := by
      simp only [a, Nat.cast_add, Nat.cast_one]; ring
    linarith [div_pos Real.two_pi_pos hQpos]
  have hF_piece : ∀ k < Q, ∀ θ ∈ Set.Icc (a k) (a (k + 1)),
      F θ = Real.cos (θ - 2 * Real.pi * (k : ℝ) / Q) := fun k hk θ hθ ↦
    max_cos_equi_on_interval hQ k hk
      ⟨hθ.1, le_of_le_of_eq hθ.2 (by simp only [a, Nat.cast_add, Nat.cast_one]; ring)⟩
  have hterm (k : ℕ) : Real.sin (a (k + 1) - 2 * Real.pi * (k : ℝ) / Q) -
      Real.sin (a k - 2 * Real.pi * (k : ℝ) / Q) = 2 * Real.sin (Real.pi / Q) := by
    rw [show a (k + 1) - 2 * Real.pi * (k : ℝ) / Q = Real.pi / Q by
        simp only [a, Nat.cast_add, Nat.cast_one]; ring,
      show a k - 2 * Real.pi * (k : ℝ) / Q = -(Real.pi / Q) by simp only [a]; ring,
      Real.sin_neg]; ring
  rw [hrot, unitPhaseMeasure_def, integral_map (by fun_prop) hg.aestronglyMeasurable,
    TauCeti.Probability.integral_uniformMeasure Real.two_pi_pos.le]; simp_rw [hF_eq]
  rw [integral_periodic_piecewise_cos (continuous_sup'_fin hQ _ fun _ ↦ by fun_prop)
      hF_per a (fun k ↦ 2 * Real.pi * (k : ℝ) / Q) Q ha_per ha_le hF_piece,
    Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, smul_eq_mul, sub_zero]
  field_simp [Real.pi_ne_zero, hQpos.ne']

/-- Random-variable (`HasLaw`) form of `integral_max_re_equiPartition`. -/
theorem integral_max_re_equiPartition_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : ℕ} (hQ : 1 ≤ Q) {φ : Ω → ℂ} (hφ : HasLaw φ unitPhaseMeasure P) {u : ℂ} (hu : ‖u‖ = 1) :
    ∫ ω, Finset.univ.sup' ⟨(⟨0, hQ⟩ : Fin Q), Finset.mem_univ _⟩
        (fun q : Fin Q ↦ (star (equiPartitionPhase Q (φ ω) q) * u).re) ∂P =
      Real.sin (Real.pi / Q) / (Real.pi / Q) := by
  simp_rw [equiPartitionPhase_def]
  have hg : Continuous (fun z : ℂ ↦ Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q : Fin Q ↦
      (star (z * Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (Q : ℂ))) * u).re)) :=
    continuous_sup'_fin hQ _ fun _ ↦ Complex.continuous_re.comp (by fun_prop)
  simpa [Function.comp_def, smul_eq_mul, equiPartitionPhase_def] using
    (hφ.integral_comp hg.aestronglyMeasurable).trans (integral_max_re_equiPartition hQ hu)

/-! ### 3. Proposition 3 (`eq4-33`, Sound Derivation) and Non-Vacuity -/

/-- Average received power at a single-antenna user under equi-partition RIS training. -/
def sisoEquiPartitionPower {Ω : Type*} [MeasurableSpace Ω] (P : ℝ) (N Q : ℕ) (hQ : 1 ≤ Q)
    (μ : Measure Ω) (φ : Fin N → Ω → ℂ) (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ) : ℝ :=
  P * ∫ ω, Finset.univ.sup' ⟨(⟨0, hQ⟩ : Fin Q), Finset.mem_univ _⟩ (fun q : Fin Q ↦
    ‖(∑ n : Fin N, equiPartitionPhase Q (φ n ω) q * star (h_r n ω)) + star (h_d ω)‖ ^ 2) ∂μ
/-- Unfolding formula for `sisoEquiPartitionPower`. -/
theorem sisoEquiPartitionPower_def {Ω : Type*} [MeasurableSpace Ω] (P : ℝ) (N Q : ℕ) (hQ : 1 ≤ Q)
    (μ : Measure Ω) (φ : Fin N → Ω → ℂ) (h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ) :
    sisoEquiPartitionPower P N Q hQ μ φ h_r h_d =
      P * ∫ ω, Finset.univ.sup' ⟨(⟨0, hQ⟩ : Fin Q), Finset.mem_univ _⟩ (fun q : Fin Q ↦
        ‖(∑ n : Fin N, equiPartitionPhase Q (φ n ω) q * star (h_r n ω)) +
          star (h_d ω)‖ ^ 2) ∂μ := by rfl

private lemma integral_add_const_add_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (c a : ℝ) : ∫ ω, (f ω + c + a * g ω) ∂μ = (∫ ω, f ω ∂μ) + c + a * ∫ ω, g ω ∂μ := by
  rw [integral_add (f := fun ω ↦ f ω + c) (g := fun ω ↦ a * g ω) (hf.add (integrable_const c))
    (hg.const_mul a), integral_add hf (integrable_const c), integral_const, smul_eq_mul,
    probReal_univ, one_mul, integral_const_mul]
private lemma ae_unitPhase_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {φ : Fin N → Ω → ℂ} (hφ : ∀ n, HasLaw (φ n) unitPhaseMeasure μ) :
    ∀ᵐ ω ∂μ, ∀ n : Fin N, ‖φ n ω‖ = 1 :=
  ae_all_iff.mpr fun n ↦ ((hφ n).ae_iff (by fun_prop)).mpr ae_norm_eq_one_unitPhaseMeasure
private lemma ae_unitPhase_pi (N : ℕ) :
    ∀ᵐ ψ ∂(Measure.pi fun _ : Fin N ↦ unitPhaseMeasure), ∀ n : Fin N, ‖ψ n‖ = 1 :=
  ae_all_iff.mpr fun n ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N ↦ unitPhaseMeasure)
    (i := n)).eventually ae_norm_eq_one_unitPhaseMeasure
private lemma norm_sum_unit_mul_star_le {N : ℕ} {ψ r : Fin N → ℂ} (hψ : ∀ n, ‖ψ n‖ = 1) :
    ‖∑ n : Fin N, ψ n * star (r n)‖ ≤ ∑ n : Fin N, ‖r n‖ :=
  (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n _ ↦ by simp [hψ n])
private lemma norm_sum_unit_mul_star_sq_le {N : ℕ} {ψ r : Fin N → ℂ} (hψ : ∀ n, ‖ψ n‖ = 1) :
    ‖∑ n : Fin N, ψ n * star (r n)‖ ^ 2 ≤ (N : ℝ) * ∑ n : Fin N, ‖r n‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_unit_mul_star_le hψ) 2).trans (by
    simpa [Finset.card_fin] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := (‖r ·‖)))
private lemma norm_mul_add_star_sq_le {ζ S w : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖ζ * S + star w‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * ‖w‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans_eq (by
    rw [norm_mul, hζ, one_mul, norm_star])) 2).trans (by nlinarith [sq_nonneg (‖S‖ - ‖w‖)])
private lemma integral_norm_sq_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : Ω → ℂ} {ρ : ℝ} (hr : HasLaw r (scaledComplexGaussianMeasure ρ) μ) :
    ∫ ω, ‖r ω‖ ^ 2 ∂μ = ρ ^ 2 :=
  (hr.integral_comp (by fun_prop)).trans (integral_norm_sq_scaledComplexGaussianMeasure ρ)
private lemma integral_norm_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : Ω → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : HasLaw r (scaledComplexGaussianMeasure ρ) μ) :
    ∫ ω, ‖r ω‖ ∂μ = (Real.sqrt Real.pi / 2) * ρ := by
  simpa [Function.comp_def, abs_of_nonneg hρ] using
    (hr.integral_comp (by fun_prop)).trans (integral_norm_scaledComplexGaussianMeasure ρ)
private lemma integrable_sup_re_equi {Q : ℕ} (hQ : 1 ≤ Q) {u : ℂ} (hu : ‖u‖ = 1) :
    Integrable (fun ψ : ℂ ↦ Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
      (fun q : Fin Q ↦ (star (equiPartitionPhase Q ψ q) * u).re)) unitPhaseMeasure := by
  simp_rw [equiPartitionPhase_def]
  exact Integrable.of_bound (continuous_sup'_fin hQ _ fun _ ↦ Complex.continuous_re.comp
    (by fun_prop)).aestronglyMeasurable 1 (by
    filter_upwards [ae_norm_eq_one_unitPhaseMeasure] with ψ hψ
    exact abs_sup'_le_one hQ fun q ↦ (Complex.abs_re_le_norm _).trans_eq (by
      rw [norm_mul, norm_star, ← equiPartitionPhase_def,
        equiPartitionPhase_unitModulus Q hψ q, hu, mul_one]))

private lemma inner_equiPartition_gaussian_expectation {Q : ℕ} (hQ : 1 ≤ Q) (ρ_d : ℝ) (S : ℂ) :
    ∫ d : ℂ, Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q : Fin Q ↦
          ‖Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (Q : ℂ)) * S + star d‖ ^ 2)
        ∂scaledComplexGaussianMeasure ρ_d =
      ‖S‖ ^ 2 + ρ_d ^ 2 + Real.sqrt Real.pi * |ρ_d| * equiPartitionGainCoeff Q * ‖S‖ := by
  have h0 : (Finset.univ : Finset (Fin Q)).Nonempty := ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
  let ζ : Fin Q → ℂ := fun q ↦ Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (Q : ℂ))
  have hζ (q : Fin Q) : ‖ζ q‖ = 1 := by
    simpa [equiPartitionPhase_def] using equiPartitionPhase_unitModulus Q (φ₀ := 1) (by simp) q
  let F : ℂ → ℝ := fun d ↦ Finset.univ.sup' h0 (fun q : Fin Q ↦ ‖ζ q * S + star d‖ ^ 2)
  have hFc : Continuous F := continuous_sup'_fin hQ _ fun _ ↦ (Continuous.norm (by fun_prop)).pow 2
  have hF_int : Integrable (fun z : ℂ × ℂ ↦ F (z.1 * z.2))
      (unitPhaseMeasure.prod (scaledComplexGaussianMeasure ρ_d)) := by
    refine ((integrable_const (2 * ‖S‖ ^ 2)).add (((integrable_norm_sq_scaledComplexGaussianMeasure
      ρ_d).comp_snd unitPhaseMeasure).const_mul 2)).mono' (by fun_prop) ?_
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
      ae_norm_eq_one_unitPhaseMeasure] with z hz
    rw [Real.norm_of_nonneg (Finset.le_sup'_of_le (fun q : Fin Q ↦
      ‖ζ q * S + star (z.1 * z.2)‖ ^ 2) (Finset.mem_univ ⟨0, hQ⟩) (sq_nonneg _))]
    exact Finset.sup'_le _ _ fun q _ ↦ (norm_mul_add_star_sq_le (hζ q)).trans_eq
      (by rw [norm_mul, hz, one_mul]; rfl)
  have hFubini : ∫ d : ℂ, F d ∂scaledComplexGaussianMeasure ρ_d =
      ∫ d : ℂ, (∫ ψ : ℂ, F (ψ * d) ∂unitPhaseMeasure) ∂scaledComplexGaussianMeasure ρ_d := by
    have hrot : (fun _ : ℂ ↦ ∫ d : ℂ, F d ∂scaledComplexGaussianMeasure ρ_d) =ᵐ[unitPhaseMeasure]
        fun ψ : ℂ ↦ ∫ d : ℂ, F (ψ * d) ∂scaledComplexGaussianMeasure ρ_d := by
      filter_upwards [ae_norm_eq_one_unitPhaseMeasure] with ψ hψ
      (conv_lhs => rw [← map_mul_scaledComplexGaussianMeasure ρ_d hψ])
      exact integral_map (by fun_prop) hFc.aestronglyMeasurable
    rw [show ∫ d : ℂ, F d ∂scaledComplexGaussianMeasure ρ_d = ∫ _ : ℂ, (∫ d : ℂ, F d
        ∂scaledComplexGaussianMeasure ρ_d) ∂unitPhaseMeasure by simp, integral_congr_ae hrot,
      ← integral_prod _ hF_int, integral_prod_symm _ hF_int]
  have hinner (d : ℂ) : (∫ ψ : ℂ, F (ψ * d) ∂unitPhaseMeasure) =
      ‖S‖ ^ 2 + ‖d‖ ^ 2 + 2 * ‖S‖ * ‖d‖ * equiPartitionGainCoeff Q := by
    by_cases hSd : S = 0 ∨ d = 0
    · have hae : (fun ψ : ℂ ↦ F (ψ * d)) =ᵐ[unitPhaseMeasure] fun _ ↦ ‖S‖ ^ 2 + ‖d‖ ^ 2 := by
        filter_upwards [ae_norm_eq_one_unitPhaseMeasure] with ψ hψ
        simp only [F, show (fun q : Fin Q ↦ ‖ζ q * S + star (ψ * d)‖ ^ 2) = fun _ ↦
          ‖S‖ ^ 2 + ‖d‖ ^ 2 from funext fun q ↦ by rcases hSd with rfl | rfl <;> simp [hζ q, hψ],
          Finset.sup'_const]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]
      rcases hSd with rfl | rfl <;> simp
    · push Not at hSd
      have hden : 0 < ‖S‖ * ‖d‖ := mul_pos (norm_pos_iff.mpr hSd.1) (norm_pos_iff.mpr hSd.2)
      let u : ℂ := (star S * star d) / ((‖S‖ * ‖d‖ : ℝ) : ℂ)
      have hu : ‖u‖ = 1 := by simp [u, div_self hden.ne']
      have hae : (fun ψ : ℂ ↦ F (ψ * d)) =ᵐ[unitPhaseMeasure] fun ψ ↦ ‖S‖ ^ 2 + ‖d‖ ^ 2 +
          (2 * (‖S‖ * ‖d‖)) * Finset.univ.sup' h0
            (fun q : Fin Q ↦ (star (equiPartitionPhase Q ψ q) * u).re) := by
        filter_upwards [ae_norm_eq_one_unitPhaseMeasure] with ψ hψ
        have hq (q : Fin Q) : ‖ζ q * S + star (ψ * d)‖ ^ 2 = ‖S‖ ^ 2 + ‖d‖ ^ 2 +
            (2 * (‖S‖ * ‖d‖)) * (star (equiPartitionPhase Q ψ q) * u).re := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq, norm_mul, hζ q, one_mul, norm_star, norm_mul, hψ, one_mul,
            ← Complex.star_def, star_star, ← Complex.conj_re (ζ q * S * (ψ * d)),
            ← Complex.star_def, show star (ζ q * S * (ψ * d)) = ((‖S‖ * ‖d‖ : ℝ) : ℂ) *
              (star (equiPartitionPhase Q ψ q) * u) by
            have hdenC : ((‖S‖ * ‖d‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
            simp only [u, equiPartitionPhase_def, ζ, star_mul]
            field_simp [hdenC],
            Complex.re_ofReal_mul]; ring
        simp_rw [F, hq]; exact sup'_const_add_mul h0 _ _ (by positivity)
      rw [integral_congr_ae hae, integral_add (integrable_const _)
          ((integrable_sup_re_equi hQ hu).const_mul _ :
            Integrable (fun ψ ↦ (2 * (‖S‖ * ‖d‖)) * _) unitPhaseMeasure),
        integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul,
        integral_max_re_equiPartition hQ hu, equiPartitionGainCoeff_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; ring
  rw [hFubini]; simp_rw [hinner, show ∀ d : ℂ, ‖S‖ ^ 2 + ‖d‖ ^ 2 + 2 * ‖S‖ * ‖d‖ *
    equiPartitionGainCoeff Q = ‖d‖ ^ 2 + ‖S‖ ^ 2 + (2 * ‖S‖ * equiPartitionGainCoeff Q) * ‖d‖
    from fun _ ↦ by ring]
  rw [integral_add_const_add_mul (integrable_norm_sq_scaledComplexGaussianMeasure ρ_d)
      (integrable_norm_scaledComplexGaussianMeasure ρ_d),
    integral_norm_sq_scaledComplexGaussianMeasure, integral_norm_scaledComplexGaussianMeasure]
  ring

/-- Conditional expectation identity over `h_d` for `(φ, h_r)` independent of `h_d`. -/
theorem integral_sup_equiPartition_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N Q : ℕ} (hQ : 1 ≤ Q) {φ h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ} {ρ_r ρ_d : ℝ}
    (hlaw_φ : ∀ n : Fin N, HasLaw (φ n) unitPhaseMeasure μ)
    (hlaw_hr : ∀ n : Fin N, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ)
    (hlaw_hd : HasLaw h_d (scaledComplexGaussianMeasure ρ_d) μ)
    (hindep_hd : IndepFun (fun ω ↦ (fun n ↦ φ n ω, fun n ↦ h_r n ω)) h_d μ) :
    ∫ ω, Finset.univ.sup' ⟨(⟨0, hQ⟩ : Fin Q), Finset.mem_univ _⟩ (fun q : Fin Q ↦
        ‖(∑ n : Fin N, equiPartitionPhase Q (φ n ω) q * star (h_r n ω)) + star (h_d ω)‖ ^ 2) ∂μ =
      ∫ ω, (‖∑ n : Fin N, φ n ω * star (h_r n ω)‖ ^ 2 + ρ_d ^ 2 +
        Real.sqrt Real.pi * |ρ_d| * equiPartitionGainCoeff Q *
          ‖∑ n : Fin N, φ n ω * star (h_r n ω)‖) ∂μ := by
  have _ : IsProbabilityMeasure μ := hlaw_hd.isProbabilityMeasure
  let X : Ω → (Fin N → ℂ) × (Fin N → ℂ) := fun ω ↦ (fun n ↦ φ n ω, fun n ↦ h_r n ω)
  have hX_meas : AEMeasurable X μ := AEMeasurable.prodMk
    (aemeasurable_pi_iff.mpr fun n ↦ (hlaw_φ n).aemeasurable)
    (aemeasurable_pi_iff.mpr fun n ↦ (hlaw_hr n).aemeasurable)
  let ν_X := μ.map X
  have _ : IsProbabilityMeasure ν_X :=
    (Measure.isProbabilityMeasure_map_iff hX_meas).mpr inferInstance
  have hprod : HasLaw (fun ω ↦ (X ω, h_d ω)) (ν_X.prod (scaledComplexGaussianMeasure ρ_d)) μ :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hX_meas) hlaw_hd).mp hindep_hd
  let ζ : Fin Q → ℂ := fun q ↦ Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) / (Q : ℂ))
  have hζ (q : Fin Q) : ‖ζ q‖ = 1 := by
    simpa [equiPartitionPhase_def] using equiPartitionPhase_unitModulus Q (φ₀ := 1) (by simp) q
  let G : ((Fin N → ℂ) × (Fin N → ℂ)) × ℂ → ℝ := fun z ↦ Finset.univ.sup' ⟨⟨0, hQ⟩,
    Finset.mem_univ _⟩ (fun q : Fin Q ↦ ‖ζ q * (∑ n : Fin N, z.1.1 n * star (z.1.2 n)) +
      star z.2‖ ^ 2)
  have hG_eq (ω : Ω) : Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q : Fin Q ↦
      ‖(∑ n : Fin N, equiPartitionPhase Q (φ n ω) q * star (h_r n ω)) + star (h_d ω)‖ ^ 2) =
      G (X ω, h_d ω) := by
    simp only [G]; congr 1; funext q; congr 2; simp_rw [equiPartitionPhase_def, ζ, Finset.mul_sum]
    exact congrArg (· + star (h_d ω)) (Finset.sum_congr rfl fun n _ ↦ by ring)
  have hG_cont : Continuous G := continuous_sup'_fin hQ _ fun _ ↦ (Continuous.norm
    ((continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ by fun_prop)).add
      (continuous_star.comp continuous_snd))).pow 2
  have hG_int : Integrable G (ν_X.prod (scaledComplexGaussianMeasure ρ_d)) := by
    rw [← hprod.map_eq, integrable_map_measure hG_cont.aestronglyMeasurable hprod.aemeasurable]
    refine (((integrable_finsetSum Finset.univ fun n _ ↦ (hlaw_hr n).integrable_fun_comp
        (integrable_norm_sq_scaledComplexGaussianMeasure ρ_r)).const_mul (2 * (N : ℝ))).add
      ((hlaw_hd.integrable_fun_comp
        (integrable_norm_sq_scaledComplexGaussianMeasure ρ_d)).const_mul 2)).mono'
      (hG_cont.aestronglyMeasurable.comp_aemeasurable hprod.aemeasurable) ?_
    filter_upwards [ae_unitPhase_hasLaw hlaw_φ] with ω hω
    dsimp only [Function.comp_def, G, X]
    rw [Real.norm_of_nonneg (Finset.le_sup'_of_le (fun q : Fin Q ↦ ‖ζ q * (∑ n : Fin N,
      φ n ω * star (h_r n ω)) + star (h_d ω)‖ ^ 2) (Finset.mem_univ ⟨0, hQ⟩) (sq_nonneg _))]
    refine Finset.sup'_le _ _ fun q _ ↦ (norm_mul_add_star_sq_le (hζ q)).trans ?_
    have hS_sq := norm_sum_unit_mul_star_sq_le (r := fun n ↦ h_r n ω) hω
    simpa [smul_eq_mul] using (by linarith :
      2 * ‖∑ n : Fin N, φ n ω * star (h_r n ω)‖ ^ 2 + 2 * ‖h_d ω‖ ^ 2 ≤
        2 * (N : ℝ) * ∑ n : Fin N, ‖h_r n ω‖ ^ 2 + 2 * ‖h_d ω‖ ^ 2)
  simp_rw [hG_eq]
  have h1 := hprod.integral_comp hG_cont.aestronglyMeasurable; simp only [Function.comp_def] at h1
  rw [h1, integral_prod _ hG_int]
  simp_rw [show ∀ x : (Fin N → ℂ) × (Fin N → ℂ),
    (∫ d : ℂ, G (x, d) ∂scaledComplexGaussianMeasure ρ_d) = ‖∑ n : Fin N, x.1 n * star (x.2 n)‖ ^ 2
      + ρ_d ^ 2 + Real.sqrt Real.pi * |ρ_d| * equiPartitionGainCoeff Q *
        ‖∑ n : Fin N, x.1 n * star (x.2 n)‖ from fun x ↦
    inner_equiPartition_gaussian_expectation hQ ρ_d (∑ n : Fin N, x.1 n * star (x.2 n))]
  simpa only [Function.comp_def] using ((hasLaw_map hX_meas).integral_comp
    (Continuous.aestronglyMeasurable (by fun_prop) : AEStronglyMeasurable (fun x :
      (Fin N → ℂ) × (Fin N → ℂ) ↦ ‖∑ n : Fin N, x.1 n * star (x.2 n)‖ ^ 2 + ρ_d ^ 2 +
        Real.sqrt Real.pi * |ρ_d| * equiPartitionGainCoeff Q *
          ‖∑ n : Fin N, x.1 n * star (x.2 n)‖) ν_X)).symm

private lemma integrable_sum_phase_mul_star {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {φ h_r : Fin N → Ω → ℂ} {ρ_r : ℝ}
    (hlaw_φ : ∀ n : Fin N, HasLaw (φ n) unitPhaseMeasure μ)
    (hlaw_hr : ∀ n : Fin N, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ) :
    Integrable (fun ω ↦ ‖∑ n : Fin N, φ n ω * star (h_r n ω)‖ ^ 2) μ ∧
      Integrable (fun ω ↦ ‖∑ n : Fin N, φ n ω * star (h_r n ω)‖) μ := by
  have hm : AEStronglyMeasurable (fun ω ↦ ∑ n : Fin N, φ n ω * star (h_r n ω)) μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun n _ ↦
      (hlaw_φ n).aemeasurable.aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable (hlaw_hr n).aemeasurable.aestronglyMeasurable)
  refine ⟨((integrable_finsetSum Finset.univ fun n _ ↦ (hlaw_hr n).integrable_fun_comp
      (integrable_norm_sq_scaledComplexGaussianMeasure ρ_r)).const_mul (N : ℝ)).mono'
      (hm.norm.pow 2) ((ae_unitPhase_hasLaw hlaw_φ).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_sum_unit_mul_star_sq_le hω),
    (integrable_finsetSum Finset.univ fun n _ ↦ (hlaw_hr n).integrable_fun_comp
      (integrable_norm_scaledComplexGaussianMeasure ρ_r)).mono' hm.norm
      ((ae_unitPhase_hasLaw hlaw_φ).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sum_unit_mul_star_le hω)⟩

private lemma integral_pi_unitPhase_norm_sq {N : ℕ} (r : Fin N → ℂ) :
    ∫ ψ : Fin N → ℂ, ‖∑ n : Fin N, ψ n * star (r n)‖ ^ 2
        ∂(Measure.pi fun _ : Fin N ↦ unitPhaseMeasure) = ∑ n : Fin N, ‖r n‖ ^ 2 := by
  let μπ := Measure.pi fun _ : Fin N ↦ unitPhaseMeasure
  have hexp (ψ : Fin N → ℂ) : ‖∑ n : Fin N, ψ n * star (r n)‖ ^ 2 =
      ∑ n : Fin N, ∑ m : Fin N, ((ψ n * star (ψ m)) * (star (r n) * r m)).re := by
    rw [norm_sum_sq_eq_re]; refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦
      by simp only [star_mul, star_star]; ring_nf
  have hint (n m : Fin N) :
      Integrable (fun ψ : Fin N → ℂ ↦ ((ψ n * star (ψ m)) * (star (r n) * r m)).re) μπ :=
    Integrable.of_bound (by fun_prop) ‖star (r n) * r m‖ (by
      filter_upwards [ae_unitPhase_pi N] with ψ hψ
      exact (Complex.abs_re_le_norm _).trans_eq
        (by rw [norm_mul, norm_mul, norm_star, hψ n, hψ m, mul_one, one_mul]))
  simp_rw [hexp]; rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦ hint n m]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_finsetSum _ fun m _ ↦ hint n m, Finset.sum_eq_single n]
  · have hae : (fun ψ : Fin N → ℂ ↦ ((ψ n * star (ψ n)) * (star (r n) * r n)).re) =ᵐ[μπ]
        fun _ ↦ ‖r n‖ ^ 2 := by
      filter_upwards [ae_unitPhase_pi N] with ψ hψ
      rw [show ψ n * star (ψ n) = 1 by rw [Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hψ n]; simp, one_mul, mul_comm (star (r n)) (r n),
        Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]
  · intro m _ hmn
    have hprod : (∫ ψ : Fin N → ℂ, (ψ n * star (ψ m)) ∂μπ) = 0 := by
      let f : Fin N → ℂ → ℂ := fun i z ↦ if i = n then z else if i = m then star z else 1
      have hfn (ψ : Fin N → ℂ) : ψ n * star (ψ m) = ∏ i : Fin N, f i (ψ i) := by
        rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ n),
          Finset.prod_eq_single m (fun k hk hkm ↦ by simp_all [f])
            (fun hm ↦ absurd (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, by simp [hmn]⟩) hm)]
        simp [f, hmn]
      simp_rw [hfn]; rw [MeasureTheory.integral_fintype_prod_eq_prod f]
      exact Finset.prod_eq_zero (Finset.mem_univ n) (by simp [f, integral_id_unitPhaseMeasure])
    have hintC : Integrable (fun ψ : Fin N → ℂ ↦ (ψ n * star (ψ m)) * (star (r n) * r m)) μπ :=
      Integrable.of_bound (by fun_prop) ‖star (r n) * r m‖ (by
        filter_upwards [ae_unitPhase_pi N] with ψ hψ
        rw [norm_mul, norm_mul, norm_star, hψ n, hψ m, one_mul, one_mul])
    have hre := Complex.reCLM.integral_comp_comm hintC; simp only [Complex.reCLM_apply] at hre
    rw [hre, integral_mul_const, hprod, zero_mul, Complex.zero_re]
  · exact fun hn ↦ absurd (Finset.mem_univ n) hn

private lemma integral_sum_phase_mul_star_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {φ h_r : Fin N → Ω → ℂ} {ρ_r : ℝ}
    (hlaw_φ : ∀ n : Fin N, HasLaw (φ n) unitPhaseMeasure μ)
    (hlaw_hr : ∀ n : Fin N, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ)
    (hindep_φ : iIndepFun φ μ) (hindep_φ_hr : IndepFun (fun ω n ↦ φ n ω) (fun ω n ↦ h_r n ω) μ) :
    ∫ ω, ‖∑ n : Fin N, φ n ω * star (h_r n ω)‖ ^ 2 ∂μ = (N : ℝ) * ρ_r ^ 2 := by
  let hr_vec : Ω → Fin N → ℂ := fun ω n ↦ h_r n ω
  have hhr : AEMeasurable hr_vec μ := aemeasurable_pi_iff.mpr fun n ↦ (hlaw_hr n).aemeasurable
  let ν_r := μ.map hr_vec
  have _ : IsProbabilityMeasure ν_r := (Measure.isProbabilityMeasure_map_iff hhr).mpr inferInstance
  have hprod : HasLaw (fun ω ↦ (fun n ↦ φ n ω, hr_vec ω))
      ((Measure.pi fun _ : Fin N ↦ unitPhaseMeasure).prod ν_r) μ :=
    (indepFun_iff_hasLaw_prodMk_prod (hindep_φ.hasLaw_pi hlaw_φ) (hasLaw_map hhr)).mp hindep_φ_hr
  let H : (Fin N → ℂ) × (Fin N → ℂ) → ℝ := fun z ↦ ‖∑ n : Fin N, z.1 n * star (z.2 n)‖ ^ 2
  have hHi : Integrable H ((Measure.pi fun _ : Fin N ↦ unitPhaseMeasure).prod ν_r) := by
    rw [← hprod.map_eq, integrable_map_measure (by fun_prop) hprod.aemeasurable]
    exact (integrable_sum_phase_mul_star hlaw_φ hlaw_hr).1
  have h1 := hprod.integral_comp (Continuous.aestronglyMeasurable (by fun_prop) :
    AEStronglyMeasurable H _); simp only [Function.comp_def] at h1
  rw [h1, integral_prod_symm _ hHi]; simp_rw [H, integral_pi_unitPhase_norm_sq]
  have h2 := (hasLaw_map hhr).integral_comp (Continuous.aestronglyMeasurable (by fun_prop) :
    AEStronglyMeasurable (fun x : Fin N → ℂ ↦ ∑ n : Fin N, ‖x n‖ ^ 2) ν_r)
  simp only [Function.comp_def] at h2
  rw [← h2, integral_finsetSum _ fun n _ ↦ (hlaw_hr n).integrable_fun_comp
    (integrable_norm_sq_scaledComplexGaussianMeasure ρ_r)]
  simp [fun n ↦ integral_norm_sq_hasLaw (hlaw_hr n)]

/-- Tight Proposition 3 upper bound without the quadratic `(N - 1) ρ_r ^ 2 sinc(π/Q) ^ 2` term:
holds without Appendix B's false inequality `(4-24)`. -/
theorem proposition_3_tight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N Q : ℕ} (hQ : 1 ≤ Q) {P ρ_r ρ_d : ℝ} (hP : 0 ≤ P) (hρr : 0 ≤ ρ_r) (hρd : 0 ≤ ρ_d)
    {φ h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ}
    (hlaw_φ : ∀ n : Fin N, HasLaw (φ n) unitPhaseMeasure μ)
    (hlaw_hr : ∀ n : Fin N, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ)
    (hlaw_hd : HasLaw h_d (scaledComplexGaussianMeasure ρ_d) μ)
    (hindep_φ : iIndepFun φ μ) (hindep_φ_hr : IndepFun (fun ω n ↦ φ n ω) (fun ω n ↦ h_r n ω) μ)
    (hindep_hd : IndepFun (fun ω ↦ (fun n ↦ φ n ω, fun n ↦ h_r n ω)) h_d μ) :
    sisoEquiPartitionPower P N Q hQ μ φ h_r h_d ≤ P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 +
      (Real.pi / 2) * (N : ℝ) * ρ_r * ρ_d * equiPartitionGainCoeff Q) := by
  have _ : IsProbabilityMeasure μ := hlaw_hd.isProbabilityMeasure
  obtain ⟨hint_sq, hint_norm⟩ := integrable_sum_phase_mul_star hlaw_φ hlaw_hr
  have hS_norm_le : ∫ ω, ‖∑ n : Fin N, φ n ω * star (h_r n ω)‖ ∂μ ≤
      (Real.sqrt Real.pi / 2) * (N : ℝ) * ρ_r := by
    have hint_rhs : Integrable (fun ω ↦ ∑ n : Fin N, ‖h_r n ω‖) μ := integrable_finsetSum _
      fun n _ ↦ (hlaw_hr n).integrable_fun_comp (integrable_norm_scaledComplexGaussianMeasure ρ_r)
    refine (integral_mono_ae hint_norm hint_rhs (by
      filter_upwards [ae_unitPhase_hasLaw hlaw_φ] with ω hω
      exact norm_sum_unit_mul_star_le hω)).trans_eq ?_
    rw [integral_finsetSum _ fun n _ ↦ (hlaw_hr n).integrable_fun_comp
      (integrable_norm_scaledComplexGaussianMeasure ρ_r)]
    simp [fun n ↦ integral_norm_hasLaw hρr (hlaw_hr n)]; ring
  rw [sisoEquiPartitionPower_def,
    integral_sup_equiPartition_eq hQ hlaw_φ hlaw_hr hlaw_hd hindep_hd,
    integral_add_const_add_mul hint_sq hint_norm, abs_of_nonneg hρd,
    integral_sum_phase_mul_star_sq hlaw_φ hlaw_hr hindep_φ hindep_φ_hr]
  refine mul_le_mul_of_nonneg_left ?_ hP
  have hmul := mul_le_mul_of_nonneg_left hS_norm_le
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg Real.pi) hρd) (equiPartitionGainCoeff_nonneg Q))
  rw [show Real.sqrt Real.pi * ρ_d * equiPartitionGainCoeff Q * ((Real.sqrt Real.pi / 2) *
      (N : ℝ) * ρ_r) = (Real.sqrt Real.pi * Real.sqrt Real.pi / 2) * (N : ℝ) * ρ_r * ρ_d *
      equiPartitionGainCoeff Q by ring, Real.mul_self_sqrt Real.pi_pos.le] at hmul
  linarith

/-- Proposition 3 (`eq4-33`): upper bound on average received power under equi-partition
training, proved directly without Appendix B's false inequality `(4-24)`. -/
theorem proposition_3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N Q : ℕ} (hQ : 1 ≤ Q) {P ρ_r ρ_d : ℝ} (hP : 0 ≤ P) (hρr : 0 ≤ ρ_r) (hρd : 0 ≤ ρ_d)
    {φ h_r : Fin N → Ω → ℂ} {h_d : Ω → ℂ}
    (hlaw_φ : ∀ n : Fin N, HasLaw (φ n) unitPhaseMeasure μ)
    (hlaw_hr : ∀ n : Fin N, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ)
    (hlaw_hd : HasLaw h_d (scaledComplexGaussianMeasure ρ_d) μ)
    (hindep_φ : iIndepFun φ μ) (hindep_φ_hr : IndepFun (fun ω n ↦ φ n ω) (fun ω n ↦ h_r n ω) μ)
    (hindep_hd : IndepFun (fun ω ↦ (fun n ↦ φ n ω, fun n ↦ h_r n ω)) h_d μ) :
    sisoEquiPartitionPower P N Q hQ μ φ h_r h_d ≤ P * ((N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 +
      (Real.pi / 2) * (N : ℝ) * ρ_r * ρ_d * equiPartitionGainCoeff Q +
      (Real.pi / 4) * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 2 * equiPartitionGainCoeff Q ^ 2) := by
  have hquad : 0 ≤ (Real.pi / 4) * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 2 *
      equiPartitionGainCoeff Q ^ 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hN); positivity
  exact (proposition_3_tight hQ hP hρr hρd hlaw_φ hlaw_hr hlaw_hd hindep_φ hindep_φ_hr
    hindep_hd).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hquad) hP)

/-- Exact received-power equality for `N = 1` reflecting element under equi-partition training. -/
theorem proposition_3_N_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q : ℕ} (hQ : 1 ≤ Q) {P ρ_r ρ_d : ℝ} (hρr : 0 ≤ ρ_r) (hρd : 0 ≤ ρ_d)
    {φ h_r : Fin 1 → Ω → ℂ} {h_d : Ω → ℂ}
    (hlaw_φ : ∀ n : Fin 1, HasLaw (φ n) unitPhaseMeasure μ)
    (hlaw_hr : ∀ n : Fin 1, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ)
    (hlaw_hd : HasLaw h_d (scaledComplexGaussianMeasure ρ_d) μ)
    (hindep_hd : IndepFun (fun ω ↦ (fun n ↦ φ n ω, fun n ↦ h_r n ω)) h_d μ) :
    sisoEquiPartitionPower P 1 Q hQ μ φ h_r h_d =
      P * (ρ_r ^ 2 + ρ_d ^ 2 + (Real.pi / 2) * ρ_r * ρ_d * equiPartitionGainCoeff Q) := by
  have _ : IsProbabilityMeasure μ := hlaw_hd.isProbabilityMeasure
  have hSn : (fun ω ↦ ‖∑ n : Fin 1, φ n ω * star (h_r n ω)‖) =ᵐ[μ] fun ω ↦ ‖h_r 0 ω‖ := by
    filter_upwards [((hlaw_φ 0).ae_iff (by fun_prop)).mpr ae_norm_eq_one_unitPhaseMeasure]
      with ω hω
    rw [Fin.sum_univ_one, norm_mul, hω, one_mul, norm_star]
  have hSq : (fun ω ↦ ‖∑ n : Fin 1, φ n ω * star (h_r n ω)‖ ^ 2) =ᵐ[μ]
      fun ω ↦ ‖h_r 0 ω‖ ^ 2 := hSn.mono fun _ hω ↦ congrArg (· ^ 2) hω
  rw [sisoEquiPartitionPower_def,
    integral_sup_equiPartition_eq hQ hlaw_φ hlaw_hr hlaw_hd hindep_hd,
    integral_add_const_add_mul (((hlaw_hr 0).integrable_fun_comp
      (integrable_norm_sq_scaledComplexGaussianMeasure ρ_r)).congr hSq.symm)
      (((hlaw_hr 0).integrable_fun_comp
      (integrable_norm_scaledComplexGaussianMeasure ρ_r)).congr hSn.symm), abs_of_nonneg hρd,
    integral_congr_ae hSq, integral_congr_ae hSn, integral_norm_sq_hasLaw (hlaw_hr 0),
    integral_norm_hasLaw hρr (hlaw_hr 0), show P * (ρ_r ^ 2 + ρ_d ^ 2 + Real.sqrt Real.pi * ρ_d *
      equiPartitionGainCoeff Q * ((Real.sqrt Real.pi / 2) * ρ_r)) = P * (ρ_r ^ 2 + ρ_d ^ 2 +
      ((Real.sqrt Real.pi * Real.sqrt Real.pi) / 2) * ρ_r * ρ_d * equiPartitionGainCoeff Q)
      by ring, Real.mul_self_sqrt Real.pi_pos.le]

/-- Concrete product probability space witness showing the standing hypotheses of `proposition_3`
are jointly inhabited for all `1 ≤ N`, `1 ≤ Q`, `0 < ρ_r`, and `0 < ρ_d`. -/
theorem standingEquiPartitionModel_nonempty {N Q : ℕ} (hN : 1 ≤ N) (hQ : 1 ≤ Q)
    {ρ_r ρ_d : ℝ} (hρr : 0 < ρ_r) (hρd : 0 < ρ_d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (φ h_r : Fin N → Ω → ℂ) (h_d : Ω → ℂ),
      (∀ n, HasLaw (φ n) unitPhaseMeasure μ) ∧
      (∀ n, HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ) ∧
      HasLaw h_d (scaledComplexGaussianMeasure ρ_d) μ ∧ iIndepFun φ μ ∧
      IndepFun (fun ω n ↦ φ n ω) (fun ω n ↦ h_r n ω) μ ∧
      IndepFun (fun ω ↦ (fun n ↦ φ n ω, fun n ↦ h_r n ω)) h_d μ ∧
      0 < (N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 ∧
      sisoEquiPartitionPower 1 N Q hQ μ φ h_r h_d ≤ (N : ℝ) * ρ_r ^ 2 + ρ_d ^ 2 +
        (Real.pi / 2) * (N : ℝ) * ρ_r * ρ_d * equiPartitionGainCoeff Q +
        (Real.pi / 4) * (N : ℝ) * ((N : ℝ) - 1) * ρ_r ^ 2 * equiPartitionGainCoeff Q ^ 2 := by
  let μφ := Measure.pi fun _ : Fin N ↦ unitPhaseMeasure
  let μr := Measure.pi fun _ : Fin N ↦ scaledComplexGaussianMeasure ρ_r
  let μ := (μφ.prod μr).prod (scaledComplexGaussianMeasure ρ_d)
  have _ : IsProbabilityMeasure (μφ.prod μr) := Measure.prod.instIsProbabilityMeasure _ _
  have hμ : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure _ _
  let φ : Fin N → (((Fin N → ℂ) × (Fin N → ℂ)) × ℂ) → ℂ := fun n ω ↦ ω.1.1 n
  let h_r : Fin N → (((Fin N → ℂ) × (Fin N → ℂ)) × ℂ) → ℂ := fun n ω ↦ ω.1.2 n
  let h_d : (((Fin N → ℂ) × (Fin N → ℂ)) × ℂ) → ℂ := fun ω ↦ ω.2
  have hpair : HasLaw (fun ω ↦ (fun n ↦ φ n ω, fun n ↦ h_r n ω)) (μφ.prod μr) μ :=
    measurePreserving_fst.hasLaw
  have hφv := measurePreserving_fst.hasLaw.comp hpair
  have hrv := measurePreserving_snd.hasLaw.comp hpair
  have hφ (n : Fin N) : HasLaw (φ n) unitPhaseMeasure μ :=
    (measurePreserving_eval (fun _ ↦ unitPhaseMeasure) n).hasLaw.comp hφv
  have hhr (n : Fin N) : HasLaw (h_r n) (scaledComplexGaussianMeasure ρ_r) μ :=
    (measurePreserving_eval (fun _ ↦ scaledComplexGaussianMeasure ρ_r) n).hasLaw.comp hrv
  have hhd : HasLaw h_d (scaledComplexGaussianMeasure ρ_d) μ := measurePreserving_snd.hasLaw
  have hφ_ind : iIndepFun φ μ := (iIndepFun_iff_hasLaw_pi_pi hφ).mpr hφv
  have hφr_ind : IndepFun (fun ω n ↦ φ n ω) (fun ω n ↦ h_r n ω) μ :=
    (indepFun_iff_hasLaw_prodMk_prod hφv hrv).mpr hpair
  have hind : IndepFun (fun ω ↦ (fun n ↦ φ n ω, fun n ↦ h_r n ω)) h_d μ :=
    (indepFun_iff_hasLaw_prodMk_prod hpair hhd).mpr ⟨measurable_id.aemeasurable, Measure.map_id⟩
  refine ⟨_, inferInstance, μ, hμ, φ, h_r, h_d, hφ, hhr, hhd, hφ_ind, hφr_ind, hind,
    add_pos (mul_pos (Nat.cast_pos.mpr hN) (sq_pos_of_pos hρr)) (sq_pos_of_pos hρd),
    (proposition_3 hQ zero_le_one hρr.le hρd.le hφ hhr hhd hφ_ind hφr_ind hind).trans_eq
      (one_mul _)⟩

/-! ### 4. Optimality over Arbitrary Unit-Modulus Constellations (Section 4.2.2 Footnote) -/

private lemma sum_range_shift_eq (f : ℕ → ℝ) (Q : ℕ) (hQ : f Q = f 0) :
    ∑ k ∈ Finset.range Q, f (k + 1) = ∑ k ∈ Finset.range Q, f k := by
  have h1 := Finset.sum_range_succ' f Q; have h2 := Finset.sum_range_succ f Q; linarith

private lemma integral_max_cos_le_sin {Q : ℕ} (hQ : 1 ≤ Q) (β : Fin Q → ℝ)
    (hβ_ge : ∀ q, 0 ≤ β q) (hβ_lt : ∀ q, β q < 2 * Real.pi) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
        (fun q : Fin Q ↦ Real.cos (θ - β q)) ≤ 2 * (Q : ℝ) * Real.sin (Real.pi / Q) := by
  have h0 : (Finset.univ : Finset (Fin Q)).Nonempty := ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
  obtain ⟨α₀, hmono₀, σ, hσ⟩ : ∃ (α₀ : Fin Q → ℝ) (_ : Monotone α₀) (σ : Equiv.Perm (Fin Q)),
      ∀ i, α₀ i = β (σ i) := ⟨β ∘ Tuple.sort β, Tuple.monotone_sort β, Tuple.sort β, fun _ ↦ rfl⟩
  have hα₀_ge (i : Fin Q) : 0 ≤ α₀ i := (hσ i).symm ▸ hβ_ge (σ i)
  have hα₀_lt (i : Fin Q) : α₀ i < 2 * Real.pi := (hσ i).symm ▸ hβ_lt (σ i)
  obtain ⟨α, hα_def⟩ : ∃ α : ℕ → ℝ, ∀ k : ℕ,
      α k = α₀ ⟨k % Q, Nat.mod_lt k hQ⟩ + ((k / Q : ℕ) : ℝ) * (2 * Real.pi) :=
    ⟨fun k ↦ α₀ ⟨k % Q, Nat.mod_lt k hQ⟩ + ((k / Q : ℕ) : ℝ) * (2 * Real.pi), fun _ ↦ rfl⟩
  have hα_fin (k : ℕ) (hk : k < Q) : α k = α₀ ⟨k, hk⟩ := by
    simp [hα_def, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk]
  have hα_fin' (i : Fin Q) : α i.1 = α₀ i := by simpa using hα_fin i.1 i.isLt
  have hα_add_Q (k : ℕ) : α (k + Q) = α k + 2 * Real.pi := by
    simp only [hα_def, show (⟨(k + Q) % Q, Nat.mod_lt (k + Q) hQ⟩ : Fin Q) =
        ⟨k % Q, Nat.mod_lt k hQ⟩ from Fin.ext (Nat.add_mod_right k Q),
      Nat.add_div_right _ hQ, Nat.cast_add, Nat.cast_one]; ring
  have hαQ : α Q = α 0 + 2 * Real.pi := by simpa using hα_add_Q 0
  have hα_step (k : ℕ) : 0 ≤ α (k + 1) - α k ∧ α (k + 1) - α k ≤ 2 * Real.pi := by
    let r := k % Q; have hrQ := Nat.mod_lt k hQ
    have hk_eq : k = (k / Q) * Q + r := by rw [Nat.mul_comm]; exact (Nat.div_add_mod k Q).symm
    by_cases hrc : r + 1 < Q
    · have hk1 : k + 1 = r + 1 + (k / Q) * Q := by omega
      have hidx : (⟨(k + 1) % Q, Nat.mod_lt (k + 1) hQ⟩ : Fin Q) = ⟨r + 1, hrc⟩ :=
        Fin.ext (by dsimp; rw [hk1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrc])
      have hd : (k + 1) / Q = k / Q := by
        rw [hk1, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hrc, zero_add]
      rw [show α (k + 1) - α k = α₀ ⟨r + 1, hrc⟩ - α₀ ⟨r, hrQ⟩ by
        simp only [hα_def, hidx, hd]; ring]
      exact ⟨sub_nonneg.mpr (hmono₀ (Fin.mk_le_mk.mpr (by omega))),
        by linarith [hα₀_ge ⟨r, hrQ⟩, hα₀_lt ⟨r + 1, hrc⟩]⟩
    · have hk1 : k + 1 = (k / Q + 1) * Q := by rw [add_mul, one_mul]; omega
      have hidx : (⟨(k + 1) % Q, Nat.mod_lt (k + 1) hQ⟩ : Fin Q) = ⟨0, hQ⟩ :=
        Fin.ext (by dsimp; rw [hk1, Nat.mul_mod_left])
      have hd : (k + 1) / Q = k / Q + 1 := by rw [hk1, Nat.mul_div_left _ hQ]
      rw [show α (k + 1) - α k = α₀ ⟨0, hQ⟩ + 2 * Real.pi - α₀ ⟨r, hrQ⟩ by
        simp only [hα_def, hidx, hd, Nat.cast_add, Nat.cast_one]; ring]
      exact ⟨by linarith [hα₀_ge ⟨0, hQ⟩, hα₀_lt ⟨r, hrQ⟩],
        by linarith [hmono₀ (Fin.mk_le_mk.mpr (Nat.zero_le r) : (⟨0, hQ⟩ : Fin Q) ≤ ⟨r, hrQ⟩)]⟩
  have hα_mono : Monotone α := monotone_nat_of_le_succ fun k ↦ sub_nonneg.mp (hα_step k).1
  let m : ℕ → ℝ := fun k ↦ (α k + α (k + 1)) / 2; let ℓ : ℕ → ℝ := fun k ↦ α (k + 1) - α k
  let F : ℝ → ℝ := fun θ ↦ Finset.univ.sup' h0 (fun q : Fin Q ↦ Real.cos (θ - β q))
  have hF_sort (θ : ℝ) : F θ = Finset.univ.sup' h0 (fun i : Fin Q ↦ Real.cos (θ - α₀ i)) := by
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_) (Finset.sup'_le _ _ fun i _ ↦ ?_)
    · rw [show β q = α₀ (σ.symm q) by rw [hσ, σ.apply_symm_apply]]
      exact Finset.le_sup' (fun i : Fin Q ↦ Real.cos (θ - α₀ i)) (Finset.mem_univ _)
    · rw [hσ i]; exact Finset.le_sup' (fun q : Fin Q ↦ Real.cos (θ - β q)) (Finset.mem_univ _)
  have hF_piece (k : ℕ) (hk : k < Q) (θ : ℝ) (hθ : θ ∈ Set.Icc (m k) (m (k + 1))) :
      F θ = Real.cos (θ - α (k + 1)) := by
    rw [hF_sort θ]; refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · rw [← hα_fin' j]; dsimp only [m] at hθ; rw [show k + 1 + 1 = k + 2 by omega] at hθ
      rcases hθ with ⟨hθ1, hθ2⟩
      have h23 := hα_mono (by omega : k ≤ k + 1); have h34 := hα_mono (by omega : k + 1 ≤ k + 2)
      by_cases heq : j.1 = k + 1 ∨ (k + 1 = Q ∧ j.1 = 0)
      · rcases heq with h | ⟨hkQ, hj0⟩
        · rw [h]
        · rw [hj0, hkQ, hαQ, show θ - (α 0 + 2 * Real.pi) = (θ - α 0) - 2 * Real.pi by ring,
            Real.cos_sub_two_pi]
      · by_cases hj_le : j.1 ≤ k
        · have h1 := hα_mono hj_le; have h5 := hα_mono (by omega : k + 2 ≤ j.1 + Q)
          have hper := hα_add_Q j.1
          exact cos_le_cos_of_abs_le_min (x := θ - α j.1) (y := α j.1 + 2 * Real.pi - θ)
            (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_le.mpr ⟨by linarith, by linarith⟩) (by ring)
        · have hjQ := j.isLt; have h1 := hα_mono (by omega : k + 2 ≤ j.1)
          have h5 := hα_mono (by omega : j.1 ≤ k + Q); have hper := hα_add_Q k
          rw [← Real.cos_add_two_pi (θ - α j.1),
            show θ - α j.1 + 2 * Real.pi = θ - (α j.1 - 2 * Real.pi) by ring]
          exact cos_le_cos_of_abs_le_min (x := θ - (α j.1 - 2 * Real.pi)) (y := α j.1 - θ)
            (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_le.mpr ⟨by linarith, by linarith⟩) (by ring)
    · by_cases hlt : k + 1 < Q
      · rw [hα_fin (k + 1) hlt]
        exact Finset.le_sup' (fun i : Fin Q ↦ Real.cos (θ - α₀ i)) (Finset.mem_univ ⟨k + 1, hlt⟩)
      · have hkQ : k + 1 = Q := by omega
        rw [hkQ, hαQ, hα_fin 0 hQ, show θ - (α₀ ⟨0, hQ⟩ + 2 * Real.pi) =
            (θ - α₀ ⟨0, hQ⟩) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
        exact Finset.le_sup' (fun i : Fin Q ↦ Real.cos (θ - α₀ i)) (Finset.mem_univ ⟨0, hQ⟩)
  have hm_Q : m Q = m 0 + 2 * Real.pi := by
    simp only [m]; rw [hαQ, Nat.add_comm Q 1, hα_add_Q 1]; ring
  have hℓ_Q : ℓ Q = ℓ 0 := by simp only [ℓ]; rw [hαQ, Nat.add_comm Q 1, hα_add_Q 1]; ring
  have hsin_term (k : ℕ) : Real.sin (m (k + 1) - α (k + 1)) - Real.sin (m k - α (k + 1)) =
      Real.sin (ℓ (k + 1) / 2) + Real.sin (ℓ k / 2) := by
    rw [show m (k + 1) - α (k + 1) = ℓ (k + 1) / 2 by simp only [m, ℓ]; ring,
      show m k - α (k + 1) = -(ℓ k / 2) by simp only [m, ℓ]; ring, Real.sin_neg]; ring
  have hint_F : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ =
      2 * ∑ k ∈ Finset.range Q, Real.sin (ℓ k / 2) := by
    have hF_per : Function.Periodic F (2 * Real.pi) := fun θ ↦ by
      simp only [F]; congr 1; funext q
      rw [show θ + 2 * Real.pi - β q = (θ - β q) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hm_le : ∀ k < Q, m k ≤ m (k + 1) := fun k _ ↦ by
      simp only [m]; linarith [hα_mono (by omega : k ≤ k + 1), hα_mono (by omega : k + 1 ≤ k + 2)]
    rw [integral_periodic_piecewise_cos (continuous_sup'_fin hQ _ fun _ ↦ by fun_prop)
        hF_per m (fun k ↦ α (k + 1)) Q hm_Q hm_le hF_piece,
      Finset.sum_congr rfl (fun k _ ↦ hsin_term k), Finset.sum_add_distrib,
      sum_range_shift_eq (fun k ↦ Real.sin (ℓ k / 2)) Q (by rw [hℓ_Q]), two_mul]
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hjensen := strictConcaveOn_sin_Icc.concaveOn.le_map_sum (t := Finset.range Q)
    (w := fun _ ↦ (Q : ℝ)⁻¹) (p := fun k ↦ ℓ k / 2) (fun _ _ ↦ by positivity)
    (by simp [Finset.card_range, mul_inv_cancel₀ hQpos.ne'])
    (fun k _ ↦ ⟨by linarith [(hα_step k).1], by linarith [(hα_step k).2]⟩)
  have hsum_ℓ : ∑ k ∈ Finset.range Q, (ℓ k / 2) = Real.pi := by
    simp only [ℓ]; rw [← Finset.sum_div, Finset.sum_range_sub α Q, hαQ]; ring
  simp only [smul_eq_mul, ← Finset.mul_sum, hsum_ℓ] at hjensen
  have hsin_le : ∑ k ∈ Finset.range Q, Real.sin (ℓ k / 2) ≤ Q * Real.sin (Real.pi / Q) := by
    have h1 := mul_le_mul_of_nonneg_left hjensen hQpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hQpos.ne', one_mul] at h1; simpa [div_eq_inv_mul] using h1
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ ≤ _; rw [hint_F]; linarith

/-- Any `Q`-point unit-modulus constellation achieves expected maximum cosine gain at most
`sin (π / Q) / (π / Q)` (Section 4.2.2 footnote). -/
theorem constellation_avg_cos_gain_le_equiPartition {Q : ℕ} (hQ : 1 ≤ Q) {ψ : Fin Q → ℂ}
    (hψ : ∀ q, ‖ψ q‖ = 1) :
    ∫ u : ℂ, Finset.univ.sup' ⟨(⟨0, hQ⟩ : Fin Q), Finset.mem_univ _⟩
        (fun q : Fin Q ↦ (star (ψ q) * u).re) ∂unitPhaseMeasure ≤
      Real.sin (Real.pi / Q) / (Real.pi / Q) := by
  have h0 : (Finset.univ : Finset (Fin Q)).Nonempty := ⟨⟨0, hQ⟩, Finset.mem_univ _⟩
  have hangle (q : Fin Q) :
      ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧ Complex.exp (Complex.I * (θ : ℂ)) = ψ q := by
    obtain ⟨θ₀, hθ₀⟩ := (Complex.norm_eq_one_iff (ψ q)).mp (hψ q); let t := θ₀ / (2 * Real.pi)
    refine ⟨Int.fract t * (2 * Real.pi), mul_nonneg (Int.fract_nonneg _) Real.two_pi_pos.le,
      (mul_lt_iff_lt_one_left Real.two_pi_pos).mpr (Int.fract_lt_one _), ?_⟩
    rw [← hθ₀, show (θ₀ : ℂ) = ((Int.fract t * (2 * Real.pi) : ℝ) : ℂ) + (⌊t⌋ : ℤ) *
        (2 * Real.pi) by exact_mod_cast (by rw [← add_mul, Int.fract_add_floor]; simp [t,
        Real.two_pi_pos.ne'] : θ₀ = Int.fract t * (2 * Real.pi) + (⌊t⌋ : ℝ) * (2 * Real.pi)),
      add_mul, Complex.exp_add, mul_comm Complex.I _, mul_assoc, Complex.exp_int_mul,
      Complex.exp_two_pi_mul_I, one_zpow, mul_one, mul_comm]
  choose β hβ_ge hβ_lt hβ_exp using hangle
  let g : ℂ → ℝ := fun u ↦ Finset.univ.sup' h0 (fun q : Fin Q ↦ (star (ψ q) * u).re)
  have hg : Continuous g :=
    continuous_sup'_fin hQ _ fun _ ↦ Complex.continuous_re.comp (by fun_prop)
  change ∫ u, g u ∂unitPhaseMeasure ≤ _
  rw [unitPhaseMeasure_def, integral_map (by fun_prop) hg.aestronglyMeasurable,
    TauCeti.Probability.integral_uniformMeasure Real.two_pi_pos.le]
  have hF_eq (θ : ℝ) : g (Complex.exp (Complex.I * (θ : ℂ))) =
      Finset.univ.sup' h0 (fun q : Fin Q ↦ Real.cos (θ - β q)) := by
    simp only [g]; congr 1; funext q; rw [← hβ_exp q, mul_comm, re_exp_mul_star_exp]
  simp only [hF_eq, smul_eq_mul, sub_zero]
  have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  exact (mul_le_mul_of_nonneg_left (integral_max_cos_le_sin hQ β hβ_ge hβ_lt)
    (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero, hQpos.ne'])

/-- The equi-partition cosine gain `sin (π / Q) / (π / Q)` dominates `randomTrainingGainCoeff Q`
for all `1 ≤ Q` (Section 4.2.2 footnote). -/
theorem randomTrainingGainCoeff_le_equiPartition {Q : ℕ} (hQ : 1 ≤ Q) :
    randomTrainingGainCoeff Q ≤ equiPartitionGainCoeff Q := by
  let μπ := Measure.pi fun _ : Fin Q ↦ unitPhaseMeasure
  have _ : IsProbabilityMeasure μπ := Measure.pi.instIsProbabilityMeasure _
  let F : (Fin Q → ℂ) × ℂ → ℝ := fun z ↦
    Finset.univ.sup' ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q : Fin Q ↦ (star (z.1 q) * z.2).re)
  have hF_int : Integrable F (μπ.prod unitPhaseMeasure) :=
    Integrable.of_bound (continuous_sup'_fin hQ _ fun q ↦ Complex.continuous_re.comp
      ((continuous_star.comp ((continuous_apply q).comp continuous_fst)).mul
        continuous_snd)).aestronglyMeasurable 1 (by
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_unitPhase_pi Q),
        measurePreserving_snd.quasiMeasurePreserving.ae ae_norm_eq_one_unitPhaseMeasure]
        with z hz1 hz2
      exact abs_sup'_le_one hQ fun q ↦ (Complex.abs_re_le_norm _).trans_eq
        (by rw [norm_mul, norm_star, hz1 q, hz2, mul_one]))
  have hleft : (fun _ : ℂ ↦ randomTrainingGainCoeff Q) =ᵐ[unitPhaseMeasure]
      fun u : ℂ ↦ ∫ ψ : Fin Q → ℂ, F (ψ, u) ∂μπ := by
    filter_upwards [ae_norm_eq_one_unitPhaseMeasure] with u hu; symm
    have hmap : μπ.map (fun (ψ : Fin Q → ℂ) q ↦ star (ψ q) * u) = μπ := by
      rw [Measure.pi_map_pi (f := fun _ (z : ℂ) ↦ star z * u) (fun _ ↦ by fun_prop)]
      congr 1; funext q; exact map_mul_star_unitPhaseMeasure hu
    rw [show ∫ ψ : Fin Q → ℂ, F (ψ, u) ∂μπ = ∫ ψ : Fin Q → ℂ, Finset.univ.sup'
        ⟨⟨0, hQ⟩, Finset.mem_univ _⟩ (fun q : Fin Q ↦ (ψ q).re) ∂(μπ.map fun ψ q ↦
          star (ψ q) * u) from (integral_map ((measurable_pi_iff.mpr fun q ↦
            (continuous_star.mul continuous_const).measurable.comp
              (continuous_apply q).measurable).aemeasurable) ((continuous_sup'_fin hQ _
                fun q ↦ Complex.continuous_re.comp
                  (continuous_apply q)).measurable.aestronglyMeasurable)).symm,
      hmap, integral_max_re_pi_unitPhaseMeasure Q hQ]
  have hle : (fun ψ : Fin Q → ℂ ↦ ∫ u : ℂ, F (ψ, u) ∂unitPhaseMeasure) ≤ᵐ[μπ]
      fun _ ↦ equiPartitionGainCoeff Q := by
    filter_upwards [ae_unitPhase_pi Q] with ψ hψ
    rw [equiPartitionGainCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    exact constellation_avg_cos_gain_le_equiPartition hQ hψ
  rw [show randomTrainingGainCoeff Q = ∫ _ : ℂ, randomTrainingGainCoeff Q ∂unitPhaseMeasure by
      simp, integral_congr_ae hleft, (integral_prod_symm _ hF_int).symm, integral_prod _ hF_int]
  simpa [integral_const, probReal_univ] using
    integral_mono_ae hF_int.integral_prod_left (integrable_const _) hle

/-- Equi-partition training suffers at most the asymptotic power loss `1 - g ^ 2` of random
configuration (`bare_jrnl.tex:394-402`). -/
theorem equiPartition_powerLoss_le_random (Q : ℕ) :
    1 - equiPartitionGainCoeff Q ^ 2 ≤ 1 - randomTrainingGainCoeff Q ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  · have := randomTrainingGainCoeff_nonneg Q; have := randomTrainingGainCoeff_le_equiPartition hQ
    nlinarith

end Papers.arxiv_2105_14484
