module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shravas Rao, "The Fourier Transform of Restrictions of Functions on the Slice",
   arXiv:2111.03213 (v1), https://arxiv.org/abs/2111.03213. Original paper copyright (c) 2021
   Shravas Rao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2111_03213.Restrictions
public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Importance-Sampling Estimator for Slice Fourier Prefix Weights

This module formalizes the importance-sampling subroutine of Section 5 for Shravas Rao,
*"The Fourier Transform of Restrictions of Functions on the Slice"* (`arXiv:2111.03213v1`,
unlabelled Section 5 theorem [Theorem 5.1], `slicenew.tex` lines 725–747):

1. **Outer restriction distribution (`outerWeight`, `outerPMF`)**:
   the probability distribution on suffix assignments $z \in \{0, 1\}^{n-i}$ with weights
   $w(z) = \binom{i}{k - |z|} \mathbf{1}_{|z| \le k}$ summing to $\binom{n}{k}$ by Vandermonde's
   identity (`sum_outerWeight`).
2. **Inner $\ell_1$-importance distribution (`coordVec`, `coordL1`, `innerCoordPMF`)**:
   for each valid $z$ with $k' = k - |z|$ and ballot-admissible $U \subseteq [i]$, the
   distribution over $y \in \binom{[i]}{k'}$ proportional to
   $|(P^{\uparrow}_{i, |U|, k'}\chi_{i, U})_y|$.
3. **Unbiasedness and boundedness (`SingleSample`, `samplePMF`, `sampleVal`)**:
   drawing $(z, y_1, y_2)$ with $y_1, y_2$ conditionally independent given $z$ produces a
   single-sample estimator `sampleVal` using at most $2$ queries to $f$, having exact expectation
   $\binom{n}{k}^{-1} \sum_{S \subseteq [n]\setminus [i]} \widehat{f}(U \cup S)^2$
   (`expectation_sampleVal`) and uniform bound $|\text{sampleVal}| \le 1$ by Claim 2.1
   (`abs_sampleVal_le_one`).
4. **Concentration (`empiricalMean`, `sampleCount`, `sampleCount_cast_le`,
   `prob_abs_empiricalMean_sub_weight_ge_le`, `prob_unnormalized_prefixFourier_est_lt_ge`)**:
   averaging $m = \max(1, \lceil 2 \ln(2/\delta)/\varepsilon^2 \rceil)$ independent samples
   concentrates within $\varepsilon$ of the normalized prefix Fourier weight (equivalently within
   $\varepsilon \binom{n}{k}$ of $\sum_{S \subseteq [n]\setminus [i]} \widehat{f}(U \cup S)^2$)
   with failure probability at most $\delta$ via McDiarmid's bounded-differences inequality.

## Main declarations

- `Papers.arxiv_2111_03213.outerWeight`, `Papers.arxiv_2111_03213.sum_outerWeight`,
  `Papers.arxiv_2111_03213.outerPMF`: outer suffix distribution and Vandermonde normalization.
- `Papers.arxiv_2111_03213.coordVec`, `Papers.arxiv_2111_03213.coordL1`,
  `Papers.arxiv_2111_03213.innerCoordPMF`: inner $\ell_1$-importance sampling distribution.
- `Papers.arxiv_2111_03213.SingleSample`, `Papers.arxiv_2111_03213.samplePMF`,
  `Papers.arxiv_2111_03213.sampleVal`, `Papers.arxiv_2111_03213.prefixFourierWeight`,
  `Papers.arxiv_2111_03213.expectation_sampleVal`,
  `Papers.arxiv_2111_03213.abs_sampleVal_le_one`: two-query unbiased bounded estimator.
- `Papers.arxiv_2111_03213.empiricalMean`, `Papers.arxiv_2111_03213.sampleCount`,
  `Papers.arxiv_2111_03213.sampleCount_cast_le`,
  `Papers.arxiv_2111_03213.prob_abs_empiricalMean_sub_weight_ge_le`,
  `Papers.arxiv_2111_03213.prob_unnormalized_prefixFourier_est_lt_ge`: McDiarmid sample
  complexity and unnormalized prefix-sum estimation guarantee (`slicenew.tex` lines 725–747).

## Source correspondence

From Shravas Rao, *"The Fourier Transform of Restrictions of Functions on the Slice"*,
`arXiv:2111.03213v1` (`slicenew.tex`):

- Section 5, Eq. `\eqref{eq:restrict}` and outer distribution (`slicenew.tex`, lines 729–738):
  `outerWeight`, `sum_outerWeight`, `outerPMF`, `prefixFourierWeight`.
- Section 5, inner $\ell_1$-importance sampling (`slicenew.tex`, lines 739–745):
  `coordVec`, `coordL1`, `innerCoordPMF`, `samplePMF`, `sampleVal`, `expectation_sampleVal`,
  `abs_sampleVal_le_one`.
- Section 5, unlabelled theorem [Theorem 5.1] (`slicenew.tex`, lines 725–727, 746–747):
  `empiricalMean`, `sampleCount`, `sampleCount_cast_le`,
  `prob_abs_empiricalMean_sub_weight_ge_le`, `two_mul_exp_sampleCount_le`,
  `prob_unnormalized_prefixFourier_est_lt_ge`.

## Formalization Notes

None in this module (the accuracy parameter convention $\varepsilon = \tau^2/4$ vs $\tau^2/2$ in
Section 5 line 723 is documented in `GoldreichLevin.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2111_03213

open Finset Johnson MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

/-! ### 1. Outer Suffix Distribution and Vandermonde Normalization -/

/-- Unnormalized integer weight $\binom{i}{k - |z|} \mathbf{1}_{|z| \le k}$ of a suffix assignment
`z : Fin (n - i) → Bool` when restricting a function on `BoolSlice n k` to the first `i`
coordinates. -/
def outerWeight (n k i : ℕ) (z : Fin (n - i) → Bool) : ℕ :=
  if hammingWeight z ≤ k then i.choose (k - hammingWeight z) else 0

/-- Definitional unfolding of `outerWeight`. -/
theorem outerWeight_def (n k i : ℕ) (z : Fin (n - i) → Bool) :
    outerWeight n k i z = if hammingWeight z ≤ k then i.choose (k - hammingWeight z) else 0 := by
  rfl

/-- `outerWeight n k i z` vanishes unless both `hammingWeight z ≤ k` and
`k - hammingWeight z ≤ i`. -/
theorem outerWeight_eq_zero_of_not_valid {n k i : ℕ} {z : Fin (n - i) → Bool}
    (hz : ¬ (hammingWeight z ≤ k ∧ k - hammingWeight z ≤ i)) :
    outerWeight n k i z = 0 := by
  rw [outerWeight_def]
  split_ifs with h1
  · have h2 : i < k - hammingWeight z := by omega
    exact Nat.choose_eq_zero_of_lt h2
  · rfl

/-- **Vandermonde normalization**: for `i ≤ n`,
$\sum_{z \in \{0, 1\}^{n-i}} \binom{i}{k - |z|} \mathbf{1}_{|z| \le k} = \binom{n}{k}$. -/
theorem sum_outerWeight {n k i : ℕ} (hi : i ≤ n) :
    ∑ z : Fin (n - i) → Bool, outerWeight n k i z = n.choose k := by
  let validZ : Finset (Fin (n - i) → Bool) := univ.filter fun z ↦ hammingWeight z ≤ k
  have hvanish : ∀ z ∈ (univ : Finset (Fin (n - i) → Bool)), z ∉ validZ →
      outerWeight n k i z = 0 := by
    intro z _ hz
    simp only [validZ, mem_filter, mem_univ, true_and] at hz
    rw [outerWeight_def]
    split_ifs
    rfl
  have hbiUnion : validZ = (range (k + 1)).biUnion
      (fun w ↦ univ.filter fun z : Fin (n - i) → Bool ↦ hammingWeight z = w) := by
    ext z
    simp only [validZ, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
    exact ⟨fun h ↦ ⟨hammingWeight z, by omega, rfl⟩, fun ⟨w, hw, heq⟩ ↦ by omega⟩
  have hdisj : (range (k + 1) : Set ℕ).PairwiseDisjoint
      (fun w ↦ univ.filter fun z : Fin (n - i) → Bool ↦ hammingWeight z = w) := by
    intro w₁ _ w₂ _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro z hz1 hz2
    simp only [mem_filter, mem_univ, true_and] at hz1 hz2
    exact hne (hz1.symm.trans hz2)
  have hfib : ∑ z : Fin (n - i) → Bool, outerWeight n k i z =
      ∑ w ∈ range (k + 1), (n - i).choose w * i.choose (k - w) := by
    rw [← sum_subset (subset_univ validZ) hvanish, hbiUnion, sum_biUnion hdisj]
    refine sum_congr rfl fun w hw ↦ ?_
    have hle : w ≤ k := by simp only [mem_range] at hw; omega
    have hconst : ∀ z ∈ univ.filter (fun z : Fin (n - i) → Bool ↦ hammingWeight z = w),
        outerWeight n k i z = i.choose (k - w) := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      rw [outerWeight_def, hz]
      split_ifs
      rfl
    rw [sum_congr rfl hconst, sum_const, smul_eq_mul]
    have hcard : #(univ.filter fun z : Fin (n - i) → Bool ↦ hammingWeight z = w) =
        (n - i).choose w := by
      rw [← Fintype.card_subtype]
      exact card_boolSlice (n - i) w
    rw [hcard]
  rw [hfib]
  have hadd : n.choose k = (i + (n - i)).choose k := by rw [Nat.add_sub_of_le hi]
  rw [hadd, Nat.add_choose_eq]
  refine sum_bij (fun w _ ↦ (k - w, w)) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [mem_range] at hw
    rw [mem_antidiagonal]
    omega
  · intro w₁ _ w₂ _ h
    exact (Prod.mk.inj h).2
  · intro pq hpq
    rw [mem_antidiagonal] at hpq
    refine ⟨pq.2, mem_range.mpr (by omega), ?_⟩
    ext
    · dsimp; omega
    · rfl
  · intro w _
    exact Nat.mul_comm _ _

/-- The outer suffix probability distribution on `Fin (n - i) → Bool` assigning probability
$\binom{i}{k - |z|} / \binom{n}{k}$ to each $z$ with $|z| \le k$ (and $0$ otherwise),
for `hk : k ≤ n` and `hi : i ≤ n`. -/
noncomputable def outerPMF (n k i : ℕ) (hk : k ≤ n) (hi : i ≤ n) :
    PMF (Fin (n - i) → Bool) :=
  PMF.ofFintype (fun z ↦ ((outerWeight n k i z : ℝ≥0∞) / (n.choose k : ℝ≥0∞))) (by
    have hpos : 0 < n.choose k := Nat.choose_pos hk
    have hne0 : (n.choose k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    have hnetop : (n.choose k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul]
    norm_cast
    rw [sum_outerWeight hi, ENNReal.mul_inv_cancel hne0 hnetop])

/-- Real-valued probability assigned by `outerPMF n k i hk hi` to a suffix string `z`. -/
theorem outerPMF_toReal {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ n) (z : Fin (n - i) → Bool) :
    (outerPMF n k i hk hi z).toReal = (outerWeight n k i z : ℝ) / (n.choose k : ℝ) := by
  rw [outerPMF, PMF.ofFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- `outerPMF` assigns zero probability outside
`hammingWeight z ≤ k ∧ k - hammingWeight z ≤ i`. -/
theorem outerPMF_eq_zero_of_not_valid {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ n)
    {z : Fin (n - i) → Bool} (hz : ¬ (hammingWeight z ≤ k ∧ k - hammingWeight z ≤ i)) :
    outerPMF n k i hk hi z = 0 := by
  rw [outerPMF, PMF.ofFintype_apply, outerWeight_eq_zero_of_not_valid hz]
  simp

/-! ### 2. Inner $\ell_1$-Importance Distribution and Claim 2.1 Bound -/

/-- Coordinate value $(P^{\uparrow}_{i, |U|, k'} \chi_{i, U})_x$ at `x : BoolSlice i k'`. -/
noncomputable def coordVec (i k' : ℕ) (U : Finset (Fin i)) (x : BoolSlice i k') : ℝ :=
  unnormSliceBasisVec i k' U (boolSliceEquivSlice i k' x)

/-- Definitional unfolding of `coordVec`. -/
theorem coordVec_def (i k' : ℕ) (U : Finset (Fin i)) (x : BoolSlice i k') :
    coordVec i k' U x = unnormSliceBasisVec i k' U (boolSliceEquivSlice i k' x) := by rfl

/-- The $\ell_1$ norm $\|P^{\uparrow}_{i, |U|, k'} \chi_{i, U}\|_1$ summed over `BoolSlice i k'`. -/
noncomputable def coordL1 (i k' : ℕ) (U : Finset (Fin i)) : ℝ :=
  ∑ x : BoolSlice i k', |coordVec i k' U x|

/-- Definitional unfolding of `coordL1`. -/
theorem coordL1_def (i k' : ℕ) (U : Finset (Fin i)) :
    coordL1 i k' U = ∑ x : BoolSlice i k', |coordVec i k' U x| := by rfl

/-- `coordL1 i k' U` equals
`l1Norm ((boolSliceSpaceEquiv i k').symm (unnormSliceBasisVec i k' U))`. -/
theorem coordL1_eq_l1Norm (i k' : ℕ) (U : Finset (Fin i)) :
    coordL1 i k' U = l1Norm ((boolSliceSpaceEquiv i k').symm (unnormSliceBasisVec i k' U)) := by
  rw [coordL1_def, l1Norm_def]
  exact sum_congr rfl fun x _ ↦ by rw [boolSliceSpaceEquiv_symm_apply, coordVec_def]

/-- **Cauchy–Schwarz $\ell_1$-vs-$\ell_2$ bound for `unnormSliceBasisVec i k' U`**:
$\|P^{\uparrow}_{i, |U|, k'} \chi_{i, U}\|_1^2 \le
\binom{i}{k'} \|P^{\uparrow}_{i, |U|, k'} \chi_{i, U}\|_2^2$. -/
theorem coordL1_sq_le (i k' : ℕ) (U : Finset (Fin i)) :
    coordL1 i k' U ^ 2 ≤ (i.choose k' : ℝ) * ‖unnormSliceBasisVec i k' U‖ ^ 2 := by
  have hcs := l1Norm_le_sqrt_card_mul_norm
    ((boolSliceSpaceEquiv i k').symm (unnormSliceBasisVec i k' U))
  rw [← coordL1_eq_l1Norm, card_boolSlice, LinearIsometryEquiv.norm_map] at hcs
  have hnonneg : 0 ≤ coordL1 i k' U := sum_nonneg fun _ _ ↦ abs_nonneg _
  calc coordL1 i k' U ^ 2
      ≤ (Real.sqrt (i.choose k' : ℝ) * ‖unnormSliceBasisVec i k' U‖) ^ 2 :=
        pow_le_pow_left₀ hnonneg hcs 2
    _ = Real.sqrt (i.choose k' : ℝ) ^ 2 * ‖unnormSliceBasisVec i k' U‖ ^ 2 := by ring
    _ = (i.choose k' : ℝ) * ‖unnormSliceBasisVec i k' U‖ ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Positivity of `coordL1 i k' U` when `k' ≤ i` and `U ∈ ballotSubsets i (min k' (i - k'))`. -/
theorem coordL1_pos {i k' : ℕ} (hk' : k' ≤ i) {U : Finset (Fin i)}
    (hU : U ∈ ballotSubsets i (min k' (i - k'))) : 0 < coordL1 i k' U := by
  rw [coordL1_eq_l1Norm]
  by_contra hle
  push Not at hle
  have h0 : l1Norm ((boolSliceSpaceEquiv i k').symm (unnormSliceBasisVec i k' U)) = 0 :=
    le_antisymm hle (l1Norm_nonneg _)
  rw [l1Norm_eq_zero_iff] at h0
  have hv : unnormSliceBasisVec i k' U = 0 := (boolSliceSpaceEquiv i k').symm.injective
    (by simpa using h0)
  exact unnormSliceBasisVec_ne_zero hk' hU hv

/-- The inner $\ell_1$-importance sampling PMF on `BoolSlice i k'`:
when `U ∈ ballotSubsets i (min k' (i - k'))`, selects `x` with probability
$|v_x| / \|v\|_1$; otherwise falls back to the uniform distribution on `BoolSlice i k'`. -/
noncomputable def innerCoordPMF (i k' : ℕ) (hk' : k' ≤ i) (U : Finset (Fin i)) :
    PMF (BoolSlice i k') :=
  if hU : U ∈ ballotSubsets i (min k' (i - k')) then
    PMF.ofFintype (fun x ↦ ENNReal.ofReal (|coordVec i k' U x| / coordL1 i k' U)) (by
      have hpos := coordL1_pos hk' hU
      have hnonneg : ∀ x : BoolSlice i k', 0 ≤ |coordVec i k' U x| / coordL1 i k' U :=
        fun x ↦ div_nonneg (abs_nonneg _) hpos.le
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnonneg x)]
      have hsum : ∑ x : BoolSlice i k', |coordVec i k' U x| / coordL1 i k' U = 1 := by
        rw [← sum_div, ← coordL1_def, div_self hpos.ne']
      rw [hsum, ENNReal.ofReal_one])
  else
    PMF.ofFintype (fun _ ↦ ((i.choose k' : ℝ≥0∞))⁻¹) (by
      have hpos : 0 < i.choose k' := Nat.choose_pos hk'
      have hne0 : (i.choose k' : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      have hnetop : (i.choose k' : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      simp [card_boolSlice, ENNReal.mul_inv_cancel hne0 hnetop])

/-- Real-valued probability assigned by `innerCoordPMF` when
`U ∈ ballotSubsets i (min k' (i - k'))`. -/
theorem innerCoordPMF_toReal_of_mem {i k' : ℕ} (hk' : k' ≤ i) {U : Finset (Fin i)}
    (hU : U ∈ ballotSubsets i (min k' (i - k'))) (x : BoolSlice i k') :
    (innerCoordPMF i k' hk' U x).toReal = |coordVec i k' U x| / coordL1 i k' U := by
  have hpos := coordL1_pos hk' hU
  dsimp only [innerCoordPMF]
  split_ifs
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hpos.le)]

/-! ### 3. Joint Two-Query Sample Space, Estimator, Unbiasedness & Boundedness -/

/-- A single importance-sampling draw $(z, y_1, y_2)$, carrying a suffix assignment
`z : Fin (n - i) → Bool` with valid residual weight `k' = k - |z| ≤ i` and two inner slice points
`y₁, y₂ : BoolSlice i k'`. -/
structure SingleSample (n k i : ℕ) where
  /-- Suffix restriction string $z \in \{0, 1\}^{n-i}$. -/
  z : Fin (n - i) → Bool
  /-- Validity bounds $|z| \le k$ and $k - |z| \le i$. -/
  hz : hammingWeight z ≤ k ∧ k - hammingWeight z ≤ i
  /-- First inner slice sample $y_1 \in \binom{[i]}{k - |z|}$. -/
  y₁ : BoolSlice i (k - hammingWeight z)
  /-- Second inner slice sample $y_2 \in \binom{[i]}{k - |z|}$. -/
  y₂ : BoolSlice i (k - hammingWeight z)

/-- Sigma-type equivalence for `SingleSample n k i`. -/
@[expose]
def singleSampleSigmaEquiv (n k i : ℕ) :
    SingleSample n k i ≃
      (p : {z : Fin (n - i) → Bool // hammingWeight z ≤ k ∧ k - hammingWeight z ≤ i}) ×
        BoolSlice i (k - hammingWeight p.1) × BoolSlice i (k - hammingWeight p.1) where
  toFun s := ⟨⟨s.z, s.hz⟩, s.y₁, s.y₂⟩
  invFun q := ⟨q.1.1, q.1.2, q.2.1, q.2.2⟩
  left_inv s := by cases s; rfl
  right_inv q := by rcases q with ⟨⟨z, hz⟩, y₁, y₂⟩; rfl

noncomputable instance instFintypeSingleSample (n k i : ℕ) : Fintype (SingleSample n k i) :=
  Fintype.ofEquiv _ (singleSampleSigmaEquiv n k i).symm

/-- Canonical fallback sample in `SingleSample n k i` whenever `k ≤ n` and `i ≤ n`. -/
noncomputable def defaultSample (n k i : ℕ) (hk : k ≤ n) (hi : i ≤ n) : SingleSample n k i := by
  let w := min k (n - i)
  have hw_le : w ≤ n - i := Nat.min_le_right _ _
  have hne_z : Nonempty (BoolSlice (n - i) w) := by
    rw [← Fintype.card_pos_iff, card_boolSlice]
    exact Nat.choose_pos hw_le
  let z0 := Classical.choice hne_z
  have hz_valid : hammingWeight z0.1 ≤ k ∧ k - hammingWeight z0.1 ≤ i := by
    rw [z0.2]
    exact ⟨Nat.min_le_left _ _, by omega⟩
  have hne_y : Nonempty (BoolSlice i (k - hammingWeight z0.1)) := by
    rw [← Fintype.card_pos_iff, card_boolSlice]
    exact Nat.choose_pos hz_valid.2
  let y0 := Classical.choice hne_y
  exact ⟨z0.1, hz_valid, y0, y0⟩

/-- Joint importance-sampling PMF on `SingleSample n k i`:
samples `z ~ outerPMF n k i hk hi` and, given `z`, draws `y₁, y₂ ~ innerCoordPMF` independently. -/
noncomputable def samplePMF (n k i : ℕ) (hk : k ≤ n) (hi : i ≤ n) (U : Finset (Fin i)) :
    PMF (SingleSample n k i) :=
  (outerPMF n k i hk hi).bind fun z ↦
    if hz : hammingWeight z ≤ k ∧ k - hammingWeight z ≤ i then
      (innerCoordPMF i (k - hammingWeight z) hz.2 U).bind fun y₁ ↦
        (innerCoordPMF i (k - hammingWeight z) hz.2 U).map fun y₂ ↦
          ⟨z, hz, y₁, y₂⟩
    else
      PMF.pure (defaultSample n k i hk hi)

/-- Evaluation of `samplePMF` at a specific `SingleSample n k i`. -/
theorem samplePMF_apply {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ n) (U : Finset (Fin i))
    (s : SingleSample n k i) :
    samplePMF n k i hk hi U s =
      outerPMF n k i hk hi s.z *
        (innerCoordPMF i (k - hammingWeight s.z) s.hz.2 U s.y₁ *
          innerCoordPMF i (k - hammingWeight s.z) s.hz.2 U s.y₂) := by
  classical
  obtain ⟨sz, shz, sy₁, sy₂⟩ := s
  rw [samplePMF, PMF.bind_apply]
  have hsingle : ∀ z : Fin (n - i) → Bool, z ≠ sz →
      outerPMF n k i hk hi z *
        (if hz : hammingWeight z ≤ k ∧ k - hammingWeight z ≤ i then
          (innerCoordPMF i (k - hammingWeight z) hz.2 U).bind fun y₁ ↦
            (innerCoordPMF i (k - hammingWeight z) hz.2 U).map fun y₂ ↦
              (⟨z, hz, y₁, y₂⟩ : SingleSample n k i)
        else PMF.pure (defaultSample n k i hk hi)) ⟨sz, shz, sy₁, sy₂⟩ = 0 := by
    intro z hne
    by_cases hz : hammingWeight z ≤ k ∧ k - hammingWeight z ≤ i
    · split_ifs
      rw [PMF.bind_apply]
      have h0 : ∀ y₁ : BoolSlice i (k - hammingWeight z),
          innerCoordPMF i (k - hammingWeight z) hz.2 U y₁ *
            ((innerCoordPMF i (k - hammingWeight z) hz.2 U).map fun y₂ ↦
              (⟨z, hz, y₁, y₂⟩ : SingleSample n k i)) ⟨sz, shz, sy₁, sy₂⟩ = 0 := by
        intro y₁
        rw [PMF.map_apply]
        have h0' : ∀ y₂ : BoolSlice i (k - hammingWeight z),
            (if (⟨sz, shz, sy₁, sy₂⟩ : SingleSample n k i) = ⟨z, hz, y₁, y₂⟩ then
              innerCoordPMF i (k - hammingWeight z) hz.2 U y₂ else 0) = 0 := by
          intro y₂
          split_ifs with hseq
          · exact absurd (congrArg SingleSample.z hseq).symm hne
          · rfl
        simp only [h0', tsum_zero, mul_zero]
      simp only [h0, tsum_zero, mul_zero]
    · rw [outerPMF_eq_zero_of_not_valid hk hi hz, zero_mul]
  rw [tsum_eq_single sz hsingle]
  split_ifs
  rw [PMF.bind_apply]
  have hy₁ : ∀ y₁ : BoolSlice i (k - hammingWeight sz), y₁ ≠ sy₁ →
      innerCoordPMF i (k - hammingWeight sz) shz.2 U y₁ *
        ((innerCoordPMF i (k - hammingWeight sz) shz.2 U).map fun y₂ ↦
          (⟨sz, shz, y₁, y₂⟩ : SingleSample n k i)) ⟨sz, shz, sy₁, sy₂⟩ = 0 := by
    intro y₁ hne1
    rw [PMF.map_apply]
    have h0' : ∀ y₂ : BoolSlice i (k - hammingWeight sz),
        (if (⟨sz, shz, sy₁, sy₂⟩ : SingleSample n k i) = ⟨sz, shz, y₁, y₂⟩ then
          innerCoordPMF i (k - hammingWeight sz) shz.2 U y₂ else 0) = 0 := by
      intro y₂
      split_ifs with hseq
      · simp only [SingleSample.mk.injEq, heq_eq_eq, true_and] at hseq
        exact absurd hseq.1.symm hne1
      · rfl
    simp only [h0', tsum_zero, mul_zero]
  rw [tsum_eq_single sy₁ hy₁, PMF.map_apply]
  have hy₂ : ∀ y₂ : BoolSlice i (k - hammingWeight sz), y₂ ≠ sy₂ →
      (if (⟨sz, shz, sy₁, sy₂⟩ : SingleSample n k i) = ⟨sz, shz, sy₁, y₂⟩ then
        innerCoordPMF i (k - hammingWeight sz) shz.2 U y₂ else 0) = 0 := by
    intro y₂ hne2
    split_ifs with hseq
    · simp only [SingleSample.mk.injEq, heq_eq_eq, true_and] at hseq
      exact absurd hseq.symm hne2
    · rfl
  rw [tsum_eq_single sy₂ hy₂]
  simp

/-- Restriction `f_z` reindexed onto `BoolSlice i (k - hammingWeight z)` when `hi : i ≤ n`. -/
def boolSliceRestrictLe {n k i : ℕ} (hi : i ≤ n) (f : BoolSlice n k → ℝ)
    (z : Fin (n - i) → Bool) (y : BoolSlice i (k - hammingWeight z)) : ℝ :=
  boolSliceRestrict (Nat.sub_le n i) f z ((by omega : i = n - (n - i)) ▸ y)

private theorem boolSliceFourierCoeff_cast {m₁ m₂ k' : ℕ} (hm : m₁ = m₂)
    (g : BoolSlice m₂ k' → ℝ) (U : Finset (Fin m₁)) :
    boolSliceFourierCoeff (fun y : BoolSlice m₁ k' ↦ g (hm ▸ y)) U =
      boolSliceFourierCoeff g (U.map (Fin.castOrderIso hm).toEmbedding) := by
  subst hm
  simp

/-- Fourier coefficient compatibility between `boolSliceRestrictLe hi f z` and
`boolSliceRestrict (Nat.sub_le n i) f z`. -/
theorem boolSliceFourierCoeff_restrictLe {n k i : ℕ} (hi : i ≤ n) (f : BoolSlice n k → ℝ)
    (z : Fin (n - i) → Bool) (U : Finset (Fin i)) :
    boolSliceFourierCoeff (boolSliceRestrictLe hi f z) U =
      boolSliceFourierCoeff (boolSliceRestrict (Nat.sub_le n i) f z)
        (U.map (Fin.castOrderIso (by omega : i = n - (n - i))).toEmbedding) :=
  boolSliceFourierCoeff_cast (by omega) _ U

/-- The single-sample unbiased estimator:
$$X(z, y_1, y_2) = \frac{\|\psi\|_1^2}{\binom{i}{k'} \|\psi\|_2^2}
f_z(y_1) f_z(y_2) \mathrm{sign}(\psi_{y_1}) \mathrm{sign}(\psi_{y_2})$$
where $k' = k - |z|$ and $\psi = P^{\uparrow}_{i, |U|, k'}\chi_{i, U}$, returning `0` when
$U \notin \mathcal{H}_{i, \min\{k', i - k'\}}$. -/
noncomputable def sampleVal {n k i : ℕ} (hi : i ≤ n) (f : BoolSlice n k → ℝ)
    (U : Finset (Fin i)) (s : SingleSample n k i) : ℝ :=
  let k' := k - hammingWeight s.z
  if U ∈ ballotSubsets i (min k' (i - k')) then
    (coordL1 i k' U ^ 2 / ((i.choose k' : ℝ) * ‖unnormSliceBasisVec i k' U‖ ^ 2)) *
      (boolSliceRestrictLe hi f s.z s.y₁ *
        boolSliceRestrictLe hi f s.z s.y₂ *
        Real.sign (coordVec i k' U s.y₁) *
        Real.sign (coordVec i k' U s.y₂))
  else 0

/-- The normalized prefix Fourier weight
$\binom{n}{k}^{-1} \sum_{S \subseteq [n] \setminus [i]} \widehat{f}(U \cup S)^2$
associated to a prefix subset `U : Finset (Fin i)`. -/
noncomputable def prefixFourierWeight {n k i : ℕ} (hi : i ≤ n)
    (f : BoolSlice n k → ℝ) (U : Finset (Fin i)) : ℝ :=
  (1 / (n.choose k : ℝ)) *
    ∑ T ∈ (univ.filter fun a : Fin n ↦ i ≤ a.val).powerset,
      boolSliceFourierCoeff f (U.map (Fin.castLEEmb hi) ∪ T) ^ 2

/-- Definitional unfolding of `prefixFourierWeight`. -/
theorem prefixFourierWeight_def {n k i : ℕ} (hi : i ≤ n)
    (f : BoolSlice n k → ℝ) (U : Finset (Fin i)) :
    prefixFourierWeight hi f U =
      (1 / (n.choose k : ℝ)) *
        ∑ T ∈ (univ.filter fun a : Fin n ↦ i ≤ a.val).powerset,
          boolSliceFourierCoeff f (U.map (Fin.castLEEmb hi) ∪ T) ^ 2 := by rfl

private theorem abs_mul_sign (r : ℝ) : |r| * Real.sign r = r := by
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, Real.sign_of_neg hlt]; ring
  · simp
  · rw [abs_of_pos hgt, Real.sign_of_pos hgt]; ring

private theorem abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> rw [h] <;> norm_num

/-- **Boundedness of `sampleVal`**: if `|f x| ≤ 1` for all `x : BoolSlice n k` (in particular
when `f : BoolSlice n k → {-1, 1}`), then `|sampleVal hi f U s| ≤ 1` for every sample `s`. -/
theorem abs_sampleVal_le_one {n k i : ℕ} (hi : i ≤ n) {f : BoolSlice n k → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (U : Finset (Fin i)) (s : SingleSample n k i) :
    |sampleVal hi f U s| ≤ 1 := by
  dsimp only [sampleVal]
  split_ifs with hU
  · set k' := k - hammingWeight s.z
    have hpos_ch : 0 < (i.choose k' : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos s.hz.2)
    have hpos_nm : 0 < ‖unnormSliceBasisVec i k' U‖ ^ 2 :=
      sq_pos_of_pos (norm_unnormSliceBasisVec_pos s.hz.2 hU)
    have hden_pos : 0 < (i.choose k' : ℝ) * ‖unnormSliceBasisVec i k' U‖ ^ 2 :=
      mul_pos hpos_ch hpos_nm
    have hfac1_nonneg :
        0 ≤ coordL1 i k' U ^ 2 / ((i.choose k' : ℝ) * ‖unnormSliceBasisVec i k' U‖ ^ 2) :=
      div_nonneg (sq_nonneg _) hden_pos.le
    have hfac1_le :
        coordL1 i k' U ^ 2 / ((i.choose k' : ℝ) * ‖unnormSliceBasisVec i k' U‖ ^ 2) ≤ 1 :=
      (div_le_one hden_pos).mpr (coordL1_sq_le i k' U)
    have hrest_le : ∀ y : BoolSlice i k',
        |boolSliceRestrictLe hi f s.z y| ≤ 1 := by
      intro y
      rw [boolSliceRestrictLe, boolSliceRestrict_def]
      split_ifs with hzw
      · exact hf _
      · exact absurd s.hz.1 hzw
    rw [abs_mul, abs_of_nonneg hfac1_nonneg, abs_mul, abs_mul, abs_mul]
    calc (coordL1 i k' U ^ 2 / ((i.choose k' : ℝ) * ‖unnormSliceBasisVec i k' U‖ ^ 2)) *
          (|boolSliceRestrictLe hi f s.z s.y₁| *
            |boolSliceRestrictLe hi f s.z s.y₂| *
            |Real.sign (coordVec i k' U s.y₁)| *
            |Real.sign (coordVec i k' U s.y₂)|)
        ≤ 1 * (1 * 1 * 1 * 1) := by
          gcongr
          · exact hrest_le s.y₁
          · exact hrest_le s.y₂
          · exact abs_sign_le_one _
          · exact abs_sign_le_one _
      _ = 1 := by ring
  · simp

/-- Two-point oscillation bound `|sampleVal hi f U s - sampleVal hi f U s'| ≤ 2` when
`|f x| ≤ 1`. -/
theorem abs_sampleVal_sub_le_two {n k i : ℕ} (hi : i ≤ n) {f : BoolSlice n k → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (U : Finset (Fin i)) (s s' : SingleSample n k i) :
    |sampleVal hi f U s - sampleVal hi f U s'| ≤ 2 := by
  calc |sampleVal hi f U s - sampleVal hi f U s'|
      ≤ |sampleVal hi f U s| + |sampleVal hi f U s'| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (abs_sampleVal_le_one hi hf U s) (abs_sampleVal_le_one hi hf U s')
    _ = 2 := by norm_num

/-- **Exact unbiasedness of `sampleVal`**:
under `samplePMF n k i hk hi U`, the expected value of `sampleVal hi f U` equals
`prefixFourierWeight hi f U`. -/
theorem expectation_sampleVal {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ n)
    (f : BoolSlice n k → ℝ) (U : Finset (Fin i)) :
    ∑ s : SingleSample n k i, (samplePMF n k i hk hi U s).toReal * sampleVal hi f U s =
      prefixFourierWeight hi f U := by
  have hequiv : ∑ s : SingleSample n k i,
      (samplePMF n k i hk hi U s).toReal * sampleVal hi f U s =
      ∑ p : {z : Fin (n - i) → Bool // hammingWeight z ≤ k ∧ k - hammingWeight z ≤ i},
        (outerPMF n k i hk hi p.1).toReal *
          ∑ y₁ : BoolSlice i (k - hammingWeight p.1),
            ∑ y₂ : BoolSlice i (k - hammingWeight p.1),
              (innerCoordPMF i (k - hammingWeight p.1) p.2.2 U y₁).toReal *
                (innerCoordPMF i (k - hammingWeight p.1) p.2.2 U y₂).toReal *
                sampleVal hi f U ⟨p.1, p.2, y₁, y₂⟩ := by
    rw [← (singleSampleSigmaEquiv n k i).symm.sum_comp, Fintype.sum_sigma]
    refine Fintype.sum_congr _ _ fun p ↦ ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun y₁ ↦ ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun y₂ ↦ ?_
    dsimp [singleSampleSigmaEquiv]
    rw [samplePMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul]
    ring
  rw [hequiv]
  have hinner : ∀ p : {z : Fin (n - i) → Bool // hammingWeight z ≤ k ∧ k - hammingWeight z ≤ i},
      (outerPMF n k i hk hi p.1).toReal *
        (∑ y₁ : BoolSlice i (k - hammingWeight p.1),
          ∑ y₂ : BoolSlice i (k - hammingWeight p.1),
            (innerCoordPMF i (k - hammingWeight p.1) p.2.2 U y₁).toReal *
              (innerCoordPMF i (k - hammingWeight p.1) p.2.2 U y₂).toReal *
              sampleVal hi f U ⟨p.1, p.2, y₁, y₂⟩) =
        (1 / (n.choose k : ℝ)) *
          boolSliceFourierCoeff (boolSliceRestrictLe hi f p.1) U ^ 2 := by
    intro p
    by_cases hU : U ∈ ballotSubsets i (min (k - hammingWeight p.1) (i - (k - hammingWeight p.1)))
    · have hpos_l1 := coordL1_pos p.2.2 hU
      have hpos_ch : 0 < (i.choose (k - hammingWeight p.1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos p.2.2)
      have hpos_nm : 0 < ‖unnormSliceBasisVec i (k - hammingWeight p.1) U‖ ^ 2 :=
        sq_pos_of_pos (norm_unnormSliceBasisVec_pos p.2.2 hU)
      have hsum_y : (∑ y₁ : BoolSlice i (k - hammingWeight p.1),
          ∑ y₂ : BoolSlice i (k - hammingWeight p.1),
            (innerCoordPMF i (k - hammingWeight p.1) p.2.2 U y₁).toReal *
              (innerCoordPMF i (k - hammingWeight p.1) p.2.2 U y₂).toReal *
              sampleVal hi f U ⟨p.1, p.2, y₁, y₂⟩) =
          boolSliceFourierCoeff (boolSliceRestrictLe hi f p.1) U ^ 2 /
            (i.choose (k - hammingWeight p.1) : ℝ) := by
        have hterm : ∀ y₁ y₂ : BoolSlice i (k - hammingWeight p.1),
            (innerCoordPMF i (k - hammingWeight p.1) p.2.2 U y₁).toReal *
              (innerCoordPMF i (k - hammingWeight p.1) p.2.2 U y₂).toReal *
              sampleVal hi f U ⟨p.1, p.2, y₁, y₂⟩ =
              (1 / ((i.choose (k - hammingWeight p.1) : ℝ) *
                ‖unnormSliceBasisVec i (k - hammingWeight p.1) U‖ ^ 2)) *
                ((boolSliceRestrictLe hi f p.1 y₁ *
                    coordVec i (k - hammingWeight p.1) U y₁) *
                  (boolSliceRestrictLe hi f p.1 y₂ *
                    coordVec i (k - hammingWeight p.1) U y₂)) := by
          intro y₁ y₂
          rw [innerCoordPMF_toReal_of_mem p.2.2 hU y₁, innerCoordPMF_toReal_of_mem p.2.2 hU y₂]
          dsimp [sampleVal]
          split_ifs
          have h1 : |coordVec i (k - hammingWeight p.1) U y₁| *
              Real.sign (coordVec i (k - hammingWeight p.1) U y₁) =
              coordVec i (k - hammingWeight p.1) U y₁ := abs_mul_sign _
          have h2 : |coordVec i (k - hammingWeight p.1) U y₂| *
              Real.sign (coordVec i (k - hammingWeight p.1) U y₂) =
              coordVec i (k - hammingWeight p.1) U y₂ := abs_mul_sign _
          have hl1ne : coordL1 i (k - hammingWeight p.1) U ≠ 0 := hpos_l1.ne'
          calc (|coordVec i (k - hammingWeight p.1) U y₁| /
                  coordL1 i (k - hammingWeight p.1) U) *
                (|coordVec i (k - hammingWeight p.1) U y₂| /
                  coordL1 i (k - hammingWeight p.1) U) *
                ((coordL1 i (k - hammingWeight p.1) U ^ 2 /
                    ((i.choose (k - hammingWeight p.1) : ℝ) *
                      ‖unnormSliceBasisVec i (k - hammingWeight p.1) U‖ ^ 2)) *
                  (boolSliceRestrictLe hi f p.1 y₁ *
                    boolSliceRestrictLe hi f p.1 y₂ *
                    Real.sign (coordVec i (k - hammingWeight p.1) U y₁) *
                    Real.sign (coordVec i (k - hammingWeight p.1) U y₂)))
              = (coordL1 i (k - hammingWeight p.1) U ^ 2 /
                    (coordL1 i (k - hammingWeight p.1) U *
                      coordL1 i (k - hammingWeight p.1) U)) *
                  (1 / ((i.choose (k - hammingWeight p.1) : ℝ) *
                    ‖unnormSliceBasisVec i (k - hammingWeight p.1) U‖ ^ 2)) *
                  ((boolSliceRestrictLe hi f p.1 y₁ *
                      (|coordVec i (k - hammingWeight p.1) U y₁| *
                        Real.sign (coordVec i (k - hammingWeight p.1) U y₁))) *
                    (boolSliceRestrictLe hi f p.1 y₂ *
                      (|coordVec i (k - hammingWeight p.1) U y₂| *
                        Real.sign (coordVec i (k - hammingWeight p.1) U y₂)))) := by ring
            _ = (1 / ((i.choose (k - hammingWeight p.1) : ℝ) *
                    ‖unnormSliceBasisVec i (k - hammingWeight p.1) U‖ ^ 2)) *
                  ((boolSliceRestrictLe hi f p.1 y₁ *
                      coordVec i (k - hammingWeight p.1) U y₁) *
                    (boolSliceRestrictLe hi f p.1 y₂ *
                      coordVec i (k - hammingWeight p.1) U y₂)) := by
                  rw [h1, h2]
                  have hdiv1 : coordL1 i (k - hammingWeight p.1) U ^ 2 /
                      (coordL1 i (k - hammingWeight p.1) U *
                        coordL1 i (k - hammingWeight p.1) U) = 1 := by
                    field_simp [hl1ne]
                  rw [hdiv1, one_mul]
        simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
        have hdot : ∑ y : BoolSlice i (k - hammingWeight p.1),
            boolSliceRestrictLe hi f p.1 y * coordVec i (k - hammingWeight p.1) U y =
            ⟪toSliceSpace (boolSliceRestrictLe hi f p.1),
              unnormSliceBasisVec i (k - hammingWeight p.1) U⟫ := by
          rw [toSliceSpace_def, LinearIsometryEquiv.inner_map_eq_flip,
            EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, star_trivial, boolSliceSpaceEquiv_symm_apply, coordVec_def]
          exact sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hdot, boolSliceFourierCoeff_of_mem p.2.2 _ hU]
        have hnmne : ‖unnormSliceBasisVec i (k - hammingWeight p.1) U‖ ≠ 0 :=
          (norm_unnormSliceBasisVec_pos p.2.2 hU).ne'
        have hchne : (i.choose (k - hammingWeight p.1) : ℝ) ≠ 0 := hpos_ch.ne'
        field_simp [hnmne, hchne]
      rw [hsum_y, outerPMF_toReal, outerWeight_def]
      split_ifs with hpw
      · have hchne : (i.choose (k - hammingWeight p.1) : ℝ) ≠ 0 := hpos_ch.ne'
        have hnkne : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne'
        field_simp [hchne, hnkne]
      · exact absurd p.2.1 hpw
    · have h0_rhs : boolSliceFourierCoeff (boolSliceRestrictLe hi f p.1) U = 0 :=
        boolSliceFourierCoeff_of_notMem _ hU
      have h0_lhs : ∀ y₁ y₂ : BoolSlice i (k - hammingWeight p.1),
          (innerCoordPMF i (k - hammingWeight p.1) p.2.2 U y₁).toReal *
            (innerCoordPMF i (k - hammingWeight p.1) p.2.2 U y₂).toReal *
            sampleVal hi f U ⟨p.1, p.2, y₁, y₂⟩ = 0 := by
        intro y₁ y₂
        dsimp [sampleVal]
        split_ifs
        ring
      simp only [h0_lhs, sum_const_zero, mul_zero, h0_rhs, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
  simp_rw [hinner, boolSliceFourierCoeff_restrictLe hi]
  rw [← Finset.mul_sum]
  have hvalid_sum :
      (∑ p : {z : Fin (n - i) → Bool // hammingWeight z ≤ k ∧ k - hammingWeight z ≤ i},
        boolSliceFourierCoeff (boolSliceRestrict (Nat.sub_le n i) f p.1)
          (U.map (Fin.castOrderIso (by omega : i = n - (n - i))).toEmbedding) ^ 2) =
      ∑ z : Fin (n - i) → Bool,
        boolSliceFourierCoeff (boolSliceRestrict (Nat.sub_le n i) f z)
          (U.map (Fin.castOrderIso (by omega : i = n - (n - i))).toEmbedding) ^ 2 := by
    rw [← sum_subtype (univ.filter fun z : Fin (n - i) → Bool ↦
      hammingWeight z ≤ k ∧ k - hammingWeight z ≤ i) (fun _ ↦ by simp)
      (fun z ↦ boolSliceFourierCoeff (boolSliceRestrict (Nat.sub_le n i) f z)
        (U.map (Fin.castOrderIso (by omega : i = n - (n - i))).toEmbedding) ^ 2)]
    refine sum_subset (subset_univ _) fun z _ hz ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hz
    by_cases h1 : hammingWeight z ≤ k
    · have h2 : n - (n - i) < k - hammingWeight z := by omega
      rw [boolSliceFourierCoeff_of_lt h2, sq, zero_mul]
    · rw [boolSliceRestrict_of_lt (Nat.sub_le n i) f (by omega), boolSliceFourierCoeff_zero,
        sq, zero_mul]
  rw [hvalid_sum, sum_boolSliceFourierCoeff_restrict_sq_of_le hi f U, prefixFourierWeight]

/-! ### 4. Empirical Mean and McDiarmid Concentration Bound -/

/-- Sample-average observable `(1 / m) * ∑ j : Fin m, g (ω j)` on `m` independent samples. -/
noncomputable def empiricalMean (m : ℕ) {α : Type*} (g : α → ℝ) (ω : Fin m → α) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, g (ω j)

/-- Definitional unfolding of `empiricalMean`. -/
theorem empiricalMean_def (m : ℕ) {α : Type*} (g : α → ℝ) (ω : Fin m → α) :
    empiricalMean m g ω = (1 / (m : ℝ)) * ∑ j : Fin m, g (ω j) := by rfl

/-- Bounded-differences property of `empiricalMean m g` with constant `2 / m` when `g` has
oscillation at most `2`. -/
theorem hasBoundedDifferences_empiricalMean {m : ℕ} (hm : 1 ≤ m) {α : Type*} {g : α → ℝ}
    (hg : ∀ x y, |g x - g y| ≤ 2) :
    HasBoundedDifferences (empiricalMean m g) (fun _ : Fin m ↦ 2 / (m : ℝ)) := by
  rw [hasBoundedDifferences_iff_update]
  intro j ω a
  rw [empiricalMean_def, empiricalMean_def, ← mul_sub, abs_mul]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [abs_of_pos (one_div_pos.mpr hm_pos)]
  have hsum_sub : (∑ l : Fin m, g (Function.update ω j a l)) - ∑ l : Fin m, g (ω l) =
      g a - g (ω j) := by
    rw [← sum_sub_distrib]
    exact (Finset.sum_eq_single j
      (fun l _ hlj ↦ by simp [hlj])
      (fun hj ↦ absurd (mem_univ j) hj)).trans (by simp)
  rw [hsum_sub]
  calc (1 / (m : ℝ)) * |g a - g (ω j)|
      ≤ (1 / (m : ℝ)) * 2 := by gcongr; exact hg a (ω j)
    _ = 2 / (m : ℝ) := by ring

/-- Expectation of `empiricalMean m g` under the `m`-fold product measure `(PMF.toMeasure p)^m`
for any PMF `p` on a `Fintype`. -/
theorem integral_pi_empiricalMean {m : ℕ} (hm : 1 ≤ m) {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) (g : α → ℝ) :
    (∫ ω, empiricalMean m g ω ∂Measure.pi (fun _ : Fin m ↦ p.toMeasure)) =
      ∑ x : α, (p x).toReal * g x := by
  rw [integral_fintype]
  swap
  · exact Integrable.of_finite
  have hpi : ∀ ω : Fin m → α,
      (Measure.pi (fun _ : Fin m ↦ p.toMeasure)).real {ω} =
        ∏ j : Fin m, (p (ω j)).toReal := by
    intro ω
    have hsingleton : ({ω} : Set (Fin m → α)) = Set.pi Set.univ fun j ↦ {ω j} := by
      ext x; simp [funext_iff]
    rw [Measure.real, hsingleton, Measure.pi_pi, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [PMF.toMeasure_apply,
      tsum_eq_single (ω j) (fun a ha ↦ Set.indicator_of_notMem ha _),
      Set.indicator_of_mem (Set.mem_singleton _)]
    exact measurableSet_singleton _
  simp_rw [hpi, smul_eq_mul, empiricalMean_def]
  have hcoord : ∀ j : Fin m,
      ∑ ω : Fin m → α, (∏ l : Fin m, (p (ω l)).toReal) * g (ω j) =
        ∑ x : α, (p x).toReal * g x := by
    intro j
    classical
    let e : (Fin m → α) ≃ α × (univ.erase j → α) :=
      { toFun := fun ω ↦ (ω j, fun l ↦ ω l.1)
        invFun := fun q l ↦ if h : l = j then q.1 else q.2 ⟨l, mem_erase.mpr ⟨h, mem_univ l⟩⟩
        left_inv := fun ω ↦ by
          ext l
          dsimp
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨x, τ⟩ ↦ by
          ext
          · simp
          · rename_i l
            have hne : l.1 ≠ j := (mem_erase.mp l.2).1
            simp [hne] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hprod_split : ∀ x : α, ∀ τ : univ.erase j → α,
        (∏ l : Fin m, (p (e.symm (x, τ) l)).toReal) * g (e.symm (x, τ) j) =
          ((p x).toReal * g x) * ∏ r : univ.erase j, (p (τ r)).toReal := by
      intro x τ
      have hj_eq : e.symm (x, τ) j = x := by simp [e]
      have hrem_eq : ∀ r : univ.erase j, e.symm (x, τ) r.1 = τ r := by
        intro r
        have hne : r.1 ≠ j := (mem_erase.mp r.2).1
        simp [e, hne]
      rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.prod_coe_sort (univ.erase j)]
      simp only [hj_eq, hrem_eq]
      ring
    have hsum1 : ∑ a : α, p a = 1 := by simpa using p.tsum_coe
    have hsum_pmf :
        ∑ τ : univ.erase j → α, ∏ r : univ.erase j, (p (τ r)).toReal = 1 := by
      rw [← Fintype.prod_sum (fun (_ : univ.erase j) (a : α) ↦ (p a).toReal),
        ← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top p _), hsum1,
        ENNReal.toReal_one, Finset.prod_const_one]
    refine Fintype.sum_congr _ _ fun x ↦ ?_
    simp_rw [hprod_split x, ← Finset.mul_sum, hsum_pmf, mul_one]
  have hswap : (∑ ω : Fin m → α,
      (∏ l : Fin m, (p (ω l)).toReal) * ((1 / (m : ℝ)) * ∑ j : Fin m, g (ω j))) =
      (1 / (m : ℝ)) * ∑ j : Fin m, ∑ ω : Fin m → α,
        (∏ l : Fin m, (p (ω l)).toReal) * g (ω j) := by
    have h1 : ∀ ω : Fin m → α,
        (∏ l : Fin m, (p (ω l)).toReal) * ((1 / (m : ℝ)) * ∑ j : Fin m, g (ω j)) =
          (1 / (m : ℝ)) * ∑ j : Fin m, (∏ l : Fin m, (p (ω l)).toReal) * g (ω j) := by
      intro ω
      rw [← mul_assoc, mul_comm (∏ l : Fin m, (p (ω l)).toReal), mul_assoc, Finset.mul_sum]
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hswap]
  simp_rw [hcoord]
  simp only [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  field_simp [hmne]

/-- **McDiarmid concentration bound for the empirical mean of `sampleVal`**:
for `1 ≤ m`, `0 ≤ ε`, and `f` with `|f x| ≤ 1`, the probability that
`|empiricalMean m (sampleVal hi f U) ω - prefixFourierWeight hi f U| ≥ ε` under `m` i.i.d. draws
from `samplePMF n k i hk hi U` is at most `2 * Real.exp (- (m : ℝ) * ε ^ 2 / 2)`. -/
theorem prob_abs_empiricalMean_sub_weight_ge_le {n k i m : ℕ} (hk : k ≤ n) (hi : i ≤ n)
    (hm : 1 ≤ m) {f : BoolSlice n k → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (U : Finset (Fin i)) {ε : ℝ} (hε : 0 ≤ ε) :
    let : MeasurableSpace (SingleSample n k i) := ⊤
    (Measure.pi (fun _ : Fin m ↦ (samplePMF n k i hk hi U).toMeasure)).real
      {ω | ε ≤ |empiricalMean m (sampleVal hi f U) ω - prefixFourierWeight hi f U|} ≤
      2 * Real.exp (- (m : ℝ) * ε ^ 2 / 2) := by
  let _ : MeasurableSpace (SingleSample n k i) := ⊤
  have _ : MeasurableSingletonClass (SingleSample n k i) := ⟨fun _ ↦ trivial⟩
  have hbd := hasBoundedDifferences_empiricalMean hm (abs_sampleVal_sub_le_two hi hf U)
  have hmeas : Measurable (empiricalMean m (sampleVal hi f U)) := measurable_of_finite _
  have hint := integral_pi_empiricalMean hm (samplePMF n k i hk hi U) (sampleVal hi f U)
  rw [expectation_sampleVal hk hi f U] at hint
  have htail := hbd.measureReal_abs_sub_integral_ge_le
    (fun _ : Fin m ↦ (samplePMF n k i hk hi U).toMeasure) hmeas hε
  rw [hint] at htail
  refine htail.trans_eq ?_
  congr 2
  simp only [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  field_simp [hmne]

/-- Explicit sample count `max 1 ⌈2 * Real.log (2 / δ) / ε ^ 2⌉₊` achieving failure probability
at most `δ` at normalized additive accuracy `ε`. -/
noncomputable def sampleCount (ε δ : ℝ) : ℕ :=
  max 1 ⌈2 * Real.log (2 / δ) / ε ^ 2⌉₊

/-- Definitional unfolding of `sampleCount`. -/
theorem sampleCount_def (ε δ : ℝ) :
    sampleCount ε δ = max 1 ⌈2 * Real.log (2 / δ) / ε ^ 2⌉₊ := by rfl

/-- `1 ≤ sampleCount ε δ` for all `ε, δ : ℝ`. -/
theorem one_le_sampleCount (ε δ : ℝ) : 1 ≤ sampleCount ε δ :=
  Nat.le_max_left _ _

/-- Explicit polynomial upper bound `(sampleCount ε δ : ℝ) ≤ 1 + 2 * Real.log (2 / δ) / ε ^ 2`
for `0 < ε` and `0 < δ ≤ 1`. -/
theorem sampleCount_cast_le {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (sampleCount ε δ : ℝ) ≤ 1 + 2 * Real.log (2 / δ) / ε ^ 2 := by
  rw [sampleCount_def, Nat.cast_max, Nat.cast_one]
  have h2d : 1 < 2 / δ := by rw [one_lt_div hδ0]; linarith
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos h2d
  have hnonneg : 0 ≤ 2 * Real.log (2 / δ) / ε ^ 2 := by positivity
  refine max_le (by linarith) ?_
  have hceil : (⌈2 * Real.log (2 / δ) / ε ^ 2⌉₊ : ℝ) ≤
      2 * Real.log (2 / δ) / ε ^ 2 + 1 :=
    (Nat.ceil_lt_add_one hnonneg).le
  linarith

/-- **Exponential tail bound at `sampleCount ε δ`**: for `0 < ε` and `0 < δ ≤ 1`,
`m = sampleCount ε δ` satisfies `2 * Real.exp (- (m : ℝ) * ε ^ 2 / 2) ≤ δ`. -/
theorem two_mul_exp_sampleCount_le {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * Real.exp (- (sampleCount ε δ : ℝ) * ε ^ 2 / 2) ≤ δ := by
  have h2d : 1 < 2 / δ := by
    rw [one_lt_div hδ0]
    linarith
  have hlog : 0 < Real.log (2 / δ) := Real.log_pos h2d
  have hceil_le : 2 * Real.log (2 / δ) / ε ^ 2 ≤ (sampleCount ε δ : ℝ) := by
    calc 2 * Real.log (2 / δ) / ε ^ 2
        ≤ (⌈2 * Real.log (2 / δ) / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (sampleCount ε δ : ℝ) := Nat.cast_le.mpr (Nat.le_max_right _ _)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hexp_arg : - (sampleCount ε δ : ℝ) * ε ^ 2 / 2 ≤ - Real.log (2 / δ) := by
    have hmul : 2 * Real.log (2 / δ) ≤ (sampleCount ε δ : ℝ) * ε ^ 2 := by
      have := (div_le_iff₀ hε2).mp hceil_le
      linarith
    linarith
  have hexp : Real.exp (- (sampleCount ε δ : ℝ) * ε ^ 2 / 2) ≤ δ / 2 := by
    calc Real.exp (- (sampleCount ε δ : ℝ) * ε ^ 2 / 2)
        ≤ Real.exp (- Real.log (2 / δ)) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp (Real.log (2 / δ)))⁻¹ := Real.exp_neg _
      _ = (2 / δ)⁻¹ := by rw [Real.exp_log (div_pos (by norm_num) hδ0)]
      _ = δ / 2 := by field_simp [hδ0.ne']
  linarith

/-- **Importance-sampling approximation guarantee for unnormalized prefix Fourier sums**:
for `k ≤ n`, `i ≤ n`, `f : BoolSlice n k → ℝ` with `|f x| ≤ 1`, `U : Finset (Fin i)`, `0 < ε`,
and `0 < δ ≤ 1`, drawing `m = sampleCount ε δ` independent samples from `samplePMF n k i hk hi U`
estimates the unnormalized prefix sum $\sum_{T \subseteq [n]\setminus [i]} \widehat{f}(U \cup T)^2$
by `(n.choose k : ℝ) * empiricalMean m (sampleVal hi f U) ω` within strict additive error
`ε * (n.choose k : ℝ)` with probability at least `1 - δ`. -/
theorem prob_unnormalized_prefixFourier_est_lt_ge {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ n)
    {f : BoolSlice n k → ℝ} (hf : ∀ x, |f x| ≤ 1) (U : Finset (Fin i))
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let : MeasurableSpace (SingleSample n k i) := ⊤
    let m := sampleCount ε δ
    let μ := Measure.pi (fun _ : Fin m ↦ (samplePMF n k i hk hi U).toMeasure)
    1 - δ ≤ μ.real {ω |
      |(n.choose k : ℝ) * empiricalMean m (sampleVal hi f U) ω -
        ∑ T ∈ (univ.filter fun a : Fin n ↦ i ≤ a.val).powerset,
          boolSliceFourierCoeff f (U.map (Fin.castLEEmb hi) ∪ T) ^ 2| <
        ε * (n.choose k : ℝ)} := by
  intro _ m μ
  have _ : MeasurableSingletonClass (SingleSample n k i) := ⟨fun _ ↦ trivial⟩
  have hnk_pos : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hbad_le : μ.real {ω | ε ≤
      |empiricalMean m (sampleVal hi f U) ω - prefixFourierWeight hi f U|} ≤ δ :=
    (prob_abs_empiricalMean_sub_weight_ge_le hk hi (one_le_sampleCount ε δ) hf U hε.le).trans
      (two_mul_exp_sampleCount_le hε hδ0 hδ1)
  have hgood_eq : {ω : Fin m → SingleSample n k i |
      |(n.choose k : ℝ) * empiricalMean m (sampleVal hi f U) ω -
        ∑ T ∈ (univ.filter fun a : Fin n ↦ i ≤ a.val).powerset,
          boolSliceFourierCoeff f (U.map (Fin.castLEEmb hi) ∪ T) ^ 2| <
        ε * (n.choose k : ℝ)} =
      {ω : Fin m → SingleSample n k i |
        ε ≤ |empiricalMean m (sampleVal hi f U) ω - prefixFourierWeight hi f U|}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    have hsum_eq : (∑ T ∈ (univ.filter fun a : Fin n ↦ i ≤ a.val).powerset,
        boolSliceFourierCoeff f (U.map (Fin.castLEEmb hi) ∪ T) ^ 2) =
        (n.choose k : ℝ) * prefixFourierWeight hi f U := by
      rw [prefixFourierWeight_def]
      field_simp [hnk_pos.ne']
    rw [hsum_eq, ← mul_sub, abs_mul, abs_of_pos hnk_pos, mul_comm (n.choose k : ℝ)]
    exact mul_lt_mul_iff_left₀ hnk_pos
  rw [hgood_eq]
  have hprob : IsProbabilityMeasure μ := by infer_instance
  have hsum1 := probReal_add_probReal_compl (μ := μ)
    (s := {ω : Fin m → SingleSample n k i |
      ε ≤ |empiricalMean m (sampleVal hi f U) ω - prefixFourierWeight hi f U|})
    MeasurableSet.of_discrete
  linarith

end Papers.arxiv_2111_03213
