module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
public import Papers.arxiv_2110_03842.GeneratingPoly
public import Papers.arxiv_2110_03842.Network
public import Papers.arxiv_2110_03842.WordEnumeration

import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.PoissonBinomial.Moments

/-!
# Central Limit Theorem and Combinatorial Enumeration Bridges for One-Component Tree-Child Networks

This module formalizes the probabilistic and combinatorial infrastructure for Section 3 ("Final
Remarks", lines 196--238) of Michael Fuchs, Hexuan Liu, and Guan-Ru Yu, *"A Short Note on the Exact
Counting of Tree-Child Networks"* (`arXiv:2110.03842v1`):

1. **Generating-polynomial probability law and Harper--Laguerre central limit theorem**:
   - `otcNormalizedPoly`: the nonvanishing normalized generating polynomial agreeing with
     `otcGenPoly n` for all $n \ge 1$ and equal to $1$ at $n = 0$.
   - `splits_otcNormalizedPoly`, `coeff_otcNormalizedPoly_nonneg`, `eval_one_otcNormalizedPoly_pos`,
     `tendsto_polyVariance_otcNormalizedPoly`: real-rootedness, coefficient nonnegativity, strict
     positivity at $X = 1$, and variance divergence $\sigma^2(P_n) \to \infty$.
   - `integral_id_map_cast_polyProbMeasure_eq_polyMean` and
     `variance_id_map_cast_polyProbMeasure_eq_polyVariance`: identification of the expectation and
     variance of `ProbabilityTheory.polyProbMeasure P` with `ProbabilityTheory.polyMean P` and
     `ProbabilityTheory.polyVariance P` via Harper's Poisson--binomial representation.
   - `tendstoInDistribution_otcNormalizedPoly` and `tendstoInDistribution_otcGenPoly_succ`:
     central limit theorems for the reticulation-count generating-polynomial laws towards
     `ProbabilityTheory.gaussianReal 0 1`.
2. **Uniform probability measure on `OneComponentTreeChildNetworkWithLeaves n` and the random
   reticulation count $R_n$ (Theorem 2 setup, lines 228--235)**:
   - `uniformOTCMeasure`: uniform distribution on the finite type
     `OneComponentTreeChildNetworkWithLeaves n` of all one-component tree-child networks with $n$
     leaves across all valid reticulation counts $0 \le k < n$.
   - `randomReticulationCount`: the real-valued random variable $R_n(N)$ counting the reticulation
     nodes of a uniformly chosen one-component tree-child network with $n$ leaves.
   - `reticulationCountFiberEquiv`, `card_subtype_reticulationCount_eq`,
     `ncard_setOf_reticulationCount_eq`, `count_setOf_reticulationCount_eq_toReal`: exact fiber
     decomposition and counting-measure mass of `{N | N.reticulationCount = k}`.
   - `card_oneComponentTreeChildNetworkWithLeaves_cast_eq`,
     `map_reticulationCount_uniformOTCMeasure_eq_polyProbMeasure`,
     `integral_randomReticulationCount_eq_polyMean`,
     `variance_randomReticulationCount_eq_polyVariance`, and
     `map_standardized_randomReticulationCount_eq`: exact identification of the total network count
     with $(2n - 3)!! P_n(1)$, the pushforward distribution of $R_n$ with
     `polyProbMeasure (otcGenPoly n)`, and $\mathbb{E}(R_n)$ and $\mathrm{Var}(R_n)$ with
     `polyMean (otcGenPoly n)` and `polyVariance (otcGenPoly n)`.
3. **Section 3 combinatorial enumeration bridges and boundary specializations (lines 198--223,
   237)**:
   - `descFactorial_mul_card_hWord_pred` and `card_hWord_pred_mul_card_kTuple`: arithmetic bridge
     from Theorem 1 and Lemma 2 to Corollary 1.
   - Closed-form boundary specializations at $k = 0$ (phylogenetic trees, $(2n - 3)!! =
     |\mathcal{C}_{n-1, 0}|$) and $k = n - 1$ (maximal reticulations,
     $n! (2n - 3)!! = n! |\mathcal{C}_{n-1, 0}|$).

## Main declarations

* `otcNormalizedPoly`, `otcNormalizedPoly_def`, `otcNormalizedPoly_zero`,
  `otcNormalizedPoly_of_one_le`, `otcNormalizedPoly_succ`
* `splits_otcNormalizedPoly`, `coeff_otcNormalizedPoly_nonneg`,
  `eval_one_otcNormalizedPoly_pos`, `tendsto_polyVariance_otcNormalizedPoly`
* `isProbabilityMeasure_polyProbMeasure_otcNormalizedPoly`,
  `isProbabilityMeasure_polyProbMeasure_otcGenPoly`,
  `integral_id_map_cast_polyProbMeasure_eq_polyMean`,
  `variance_id_map_cast_polyProbMeasure_eq_polyVariance`
* `tendstoInDistribution_otcNormalizedPoly`, `tendstoInDistribution_otcGenPoly_succ`
* `uniformOTCMeasure`, `uniformOTCMeasure_def`, `uniformOTCMeasure_real_apply`,
  `uniformOTCMeasure_real_singleton`, `isProbabilityMeasure_uniformOTCMeasure`
* `randomReticulationCount`, `randomReticulationCount_def`, `randomReticulationCount_apply`
* `reticulationCountFiberEquiv`, `card_subtype_reticulationCount_eq`,
  `ncard_setOf_reticulationCount_eq`, `count_setOf_reticulationCount_eq_toReal`,
  `card_oneComponentTreeChildNetworkWithLeaves`
* `card_oneComponentTreeChildNetworkWithLeaves_cast_eq`,
  `card_oneComponentTreeChildNetworkWithLeaves_pos`,
  `nonempty_oneComponentTreeChildNetworkWithLeaves_of_card_eq`,
  `isProbabilityMeasure_uniformOTCMeasure_of_card_eq`,
  `map_reticulationCount_uniformOTCMeasure_eq_polyProbMeasure`,
  `integral_randomReticulationCount_eq_polyMean`,
  `variance_randomReticulationCount_eq_polyVariance`,
  `map_standardized_randomReticulationCount_eq`
* `descFactorial_mul_card_hWord_pred`, `card_hWord_pred_mul_card_kTuple`,
  `descFactorial_zero_mul_choose_zero_mul_doubleFactorial`, `card_cWord_pred_zero`,
  `descFactorial_zero_mul_choose_zero_eq_card_cWord_pred_zero`, `descFactorial_pred_self`,
  `descFactorial_pred_mul_choose_self_mul_doubleFactorial`,
  `factorial_mul_card_cWord_pred_zero`,
  `descFactorial_pred_mul_choose_self_eq_factorial_mul_card_cWord_pred_zero`

## Source correspondence

* `bij-OTCs.tex` (Section 3, lines 196--238):
  - Lemma 2 and Corollary 1 bridge (lines 202--223): `descFactorial_mul_card_hWord_pred`,
    `card_hWord_pred_mul_card_kTuple`.
  - Theorem 2 (Central Limit Theorem for the random reticulation count $R_n$, lines 228--235):
    `otcNormalizedPoly`, `tendstoInDistribution_otcNormalizedPoly`,
    `tendstoInDistribution_otcGenPoly_succ`, `uniformOTCMeasure`, `randomReticulationCount`,
    `map_reticulationCount_uniformOTCMeasure_eq_polyProbMeasure`,
    `integral_randomReticulationCount_eq_polyMean`,
    `variance_randomReticulationCount_eq_polyVariance`,
    `map_standardized_randomReticulationCount_eq`.
  - Comparison of the extreme cases $k = 0$ and $k = n - 1$ (lines 198, 208--214, 237):
    `descFactorial_zero_mul_choose_zero_eq_card_cWord_pred_zero`,
    `descFactorial_pred_mul_choose_self_mul_doubleFactorial`,
    `descFactorial_pred_mul_choose_self_eq_factorial_mul_card_cWord_pred_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_03842

open Finset Filter MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal NNReal Nat Topology unitInterval

/-! ### Section 1: Generating-Polynomial Probability Law and Harper--Laguerre CLT -/

/-- The normalized reticulation-count generating polynomial for one-component tree-child networks,
defined to agree with `otcGenPoly n` for all $n \ge 1$ and equal to the constant polynomial $1$ at
$n = 0$ so that it evaluates strictly positively at $X = 1$ for every $n \in \mathbb{N}$. -/
noncomputable def otcNormalizedPoly (n : ℕ) : ℝ[X] :=
  if n = 0 then 1 else otcGenPoly n

/-- Unfolding formula for `otcNormalizedPoly`. -/
theorem otcNormalizedPoly_def (n : ℕ) :
    otcNormalizedPoly n = if n = 0 then 1 else otcGenPoly n :=
  rfl

/-- At $n = 0$, `otcNormalizedPoly 0 = 1`. -/
@[simp, grind =]
theorem otcNormalizedPoly_zero : otcNormalizedPoly 0 = 1 :=
  rfl

/-- For $1 \le n$, `otcNormalizedPoly n` agrees with `otcGenPoly n`. -/
theorem otcNormalizedPoly_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    otcNormalizedPoly n = otcGenPoly n :=
  ite_eq_right (Nat.one_le_iff_ne_zero.mp hn)

/-- At $n + 1$, `otcNormalizedPoly (n + 1)` equals `otcGenPoly (n + 1)`. -/
@[simp, grind =]
theorem otcNormalizedPoly_succ (n : ℕ) :
    otcNormalizedPoly (n + 1) = otcGenPoly (n + 1) :=
  ite_eq_right (Nat.succ_ne_zero n)

/-- For every $n \in \mathbb{N}$, `otcNormalizedPoly n` splits into linear factors over
$\mathbb{R}$. -/
theorem splits_otcNormalizedPoly (n : ℕ) : (otcNormalizedPoly n).Splits := by
  rw [otcNormalizedPoly_def]
  split_ifs
  · exact Splits.one
  · exact splits_otcGenPoly n

/-- Every coefficient of `otcNormalizedPoly n` is nonnegative. -/
theorem coeff_otcNormalizedPoly_nonneg (n k : ℕ) : 0 ≤ (otcNormalizedPoly n).coeff k := by
  rw [otcNormalizedPoly_def]
  split_ifs
  · rw [coeff_one]
    split_ifs <;> norm_num
  · exact coeff_otcGenPoly_nonneg n k

/-- For every $n \in \mathbb{N}$, `otcNormalizedPoly n` evaluates strictly positively at $X = 1$. -/
theorem eval_one_otcNormalizedPoly_pos (n : ℕ) : 0 < (otcNormalizedPoly n).eval 1 := by
  rw [otcNormalizedPoly_def]
  split_ifs with hn
  · simp
  · exact eval_one_otcGenPoly_pos (Nat.one_le_iff_ne_zero.mpr hn)

/-- The polynomial variance `ProbabilityTheory.polyVariance (otcNormalizedPoly n)` diverges to
$+\infty$ as $n \to \infty$. -/
theorem tendsto_polyVariance_otcNormalizedPoly :
    Tendsto (fun n : ℕ ↦ polyVariance (otcNormalizedPoly n)) atTop atTop := by
  refine tendsto_polyVariance_otcGenPoly.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [otcNormalizedPoly_of_one_le hn]

/-- For every $n \in \mathbb{N}$, `polyProbMeasure (otcNormalizedPoly n)` is a probability measure
on $\mathbb{N}$. -/
theorem isProbabilityMeasure_polyProbMeasure_otcNormalizedPoly (n : ℕ) :
    IsProbabilityMeasure (polyProbMeasure (otcNormalizedPoly n)) :=
  isProbabilityMeasure_polyProbMeasure (coeff_otcNormalizedPoly_nonneg n)
    (eval_one_otcNormalizedPoly_pos n)

/-- Probability measure instance for `polyProbMeasure (otcNormalizedPoly n)`. -/
instance instIsProbabilityMeasurePolyProbMeasureOtcNormalizedPoly (n : ℕ) :
    IsProbabilityMeasure (polyProbMeasure (otcNormalizedPoly n)) :=
  isProbabilityMeasure_polyProbMeasure_otcNormalizedPoly n

/-- For every $n \ge 1$, `polyProbMeasure (otcGenPoly n)` is a probability measure on
$\mathbb{N}$. -/
theorem isProbabilityMeasure_polyProbMeasure_otcGenPoly {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (polyProbMeasure (otcGenPoly n)) :=
  isProbabilityMeasure_polyProbMeasure (coeff_otcGenPoly_nonneg n) (eval_one_otcGenPoly_pos hn)

/-- Probability measure instance for `polyProbMeasure (otcGenPoly (n + 1))`. -/
instance instIsProbabilityMeasurePolyProbMeasureOtcGenPolySucc (n : ℕ) :
    IsProbabilityMeasure (polyProbMeasure (otcGenPoly (n + 1))) :=
  isProbabilityMeasure_polyProbMeasure_otcGenPoly (Nat.succ_le_succ n.zero_le)

/-- For any real-splitting polynomial $P \in \mathbb{R}[X]$ with nonnegative coefficients and
$P(1) > 0$, the mean of the real-cast law `(polyProbMeasure P).map (Nat.cast : ℕ → ℝ)` equals
`ProbabilityTheory.polyMean P`. -/
theorem integral_id_map_cast_polyProbMeasure_eq_polyMean {P : ℝ[X]} (hsplit : P.Splits)
    (hcoeff : ∀ k, 0 ≤ P.coeff k) (h1 : 0 < P.eval 1) :
    ∫ x : ℝ, x ∂(polyProbMeasure P).map (Nat.cast : ℕ → ℝ) = polyMean P := by
  rw [polyProbMeasure_eq_poissonBinomialMeasure_harperUnitParams hsplit hcoeff h1,
    TauCeti.Probability.integral_id_map_cast_poissonBinomialMeasure]
  simp only [coe_harperUnitParams]
  rw [← List.sum_ofFn, List.ofFn_get]
  exact (polyMean_eq_sum_bernoulliParams hsplit hcoeff h1).symm

/-- For any real-splitting polynomial $P \in \mathbb{R}[X]$ with nonnegative coefficients and
$P(1) > 0$, the variance of the real-cast law `(polyProbMeasure P).map (Nat.cast : ℕ → ℝ)` equals
`ProbabilityTheory.polyVariance P`. -/
theorem variance_id_map_cast_polyProbMeasure_eq_polyVariance {P : ℝ[X]} (hsplit : P.Splits)
    (hcoeff : ∀ k, 0 ≤ P.coeff k) (h1 : 0 < P.eval 1) :
    variance id ((polyProbMeasure P).map (Nat.cast : ℕ → ℝ)) = polyVariance P := by
  rw [polyProbMeasure_eq_poissonBinomialMeasure_harperUnitParams hsplit hcoeff h1,
    TauCeti.Probability.variance_id_map_cast_poissonBinomialMeasure]
  simp only [coe_harperUnitParams]
  rw [← List.sum_ofFn,
    show (List.ofFn fun i : Fin (bernoulliParams P).length ↦
        (bernoulliParams P).get i * (1 - (bernoulliParams P).get i)) =
      (bernoulliParams P).map fun q ↦ q * (1 - q) from by
      conv_rhs => rw [← List.ofFn_get (bernoulliParams P)]
      rw [List.map_ofFn]
      rfl]
  exact (polyVariance_eq_sum_bernoulliParams hsplit hcoeff h1).symm

/-- **Harper--Laguerre central limit theorem for `otcNormalizedPoly`**: the standardized
generating-polynomial distributions `polyProbMeasure (otcNormalizedPoly n)` converge in
distribution to the standard normal distribution `gaussianReal 0 1` as $n \to \infty$. -/
theorem tendstoInDistribution_otcNormalizedPoly :
    TendstoInDistribution
      (fun n (k : ℕ) ↦
        ((k : ℝ) - polyMean (otcNormalizedPoly n)) / √(polyVariance (otcNormalizedPoly n)))
      atTop id (fun n ↦ polyProbMeasure (otcNormalizedPoly n)) (gaussianReal 0 1) :=
  tendstoInDistribution_of_splits_polynomial splits_otcNormalizedPoly coeff_otcNormalizedPoly_nonneg
    eval_one_otcNormalizedPoly_pos tendsto_polyVariance_otcNormalizedPoly

/-- **Harper--Laguerre central limit theorem for `otcGenPoly (n + 1)`**: the standardized
generating-polynomial distributions `polyProbMeasure (otcGenPoly (n + 1))` converge in distribution
to the standard normal distribution `gaussianReal 0 1` as $n \to \infty$. -/
theorem tendstoInDistribution_otcGenPoly_succ :
    TendstoInDistribution
      (fun n (k : ℕ) ↦
        ((k : ℝ) - polyMean (otcGenPoly (n + 1))) / √(polyVariance (otcGenPoly (n + 1))))
      atTop id (fun n ↦ polyProbMeasure (otcGenPoly (n + 1))) (gaussianReal 0 1) := by
  simpa only [otcNormalizedPoly_succ] using
    tendstoInDistribution_otcNormalizedPoly.comp_tendsto (tendsto_add_atTop_nat 1)

/-! ### Section 2: Uniform Measure on `OneComponentTreeChildNetworkWithLeaves` and Random $R_n$ -/

/-- Discrete measurable space instance on `OneComponentTreeChildNetworkWithLeaves n`. -/
instance instMeasurableSpaceOneComponentTreeChildNetworkWithLeaves (n : ℕ) :
    MeasurableSpace (OneComponentTreeChildNetworkWithLeaves n) :=
  ⊤

/-- Discrete measurable-set instance on `OneComponentTreeChildNetworkWithLeaves n`. -/
instance instDiscreteMeasurableSpaceOneComponentTreeChildNetworkWithLeaves (n : ℕ) :
    DiscreteMeasurableSpace (OneComponentTreeChildNetworkWithLeaves n) :=
  ⟨fun _ ↦ trivial⟩

/-- The uniform probability measure on the finite type `OneComponentTreeChildNetworkWithLeaves n`
of all one-component tree-child networks with $n$ leaves (and the zero measure when $n = 0$, where
the type of networks is empty). -/
noncomputable def uniformOTCMeasure (n : ℕ) :
    Measure (OneComponentTreeChildNetworkWithLeaves n) :=
  if Fintype.card (OneComponentTreeChildNetworkWithLeaves n) = 0 then 0
  else (Fintype.card (OneComponentTreeChildNetworkWithLeaves n) : ℝ≥0∞)⁻¹ • Measure.count

/-- Unfolding formula for `uniformOTCMeasure`. -/
theorem uniformOTCMeasure_def (n : ℕ) :
    uniformOTCMeasure n =
      if Fintype.card (OneComponentTreeChildNetworkWithLeaves n) = 0 then 0
      else (Fintype.card (OneComponentTreeChildNetworkWithLeaves n) : ℝ≥0∞)⁻¹ • Measure.count :=
  rfl

/-- Finite measure instance on `uniformOTCMeasure n`. -/
instance instIsFiniteMeasureUniformOTCMeasure (n : ℕ) :
    IsFiniteMeasure (uniformOTCMeasure n) := by
  refine ⟨?_⟩
  rw [uniformOTCMeasure_def]
  split_ifs with h0
  · simp
  · rw [_root_.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe, smul_eq_mul]
    exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)))
      (ENNReal.natCast_lt_top _)

/-- Real-valued evaluation formula for `uniformOTCMeasure n` on any subset
`s : Set (OneComponentTreeChildNetworkWithLeaves n)`. -/
theorem uniformOTCMeasure_real_apply (n : ℕ)
    (s : Set (OneComponentTreeChildNetworkWithLeaves n)) :
    (uniformOTCMeasure n).real s =
      (Measure.count s).toReal /
        (Fintype.card (OneComponentTreeChildNetworkWithLeaves n) : ℝ) := by
  rw [measureReal_def, uniformOTCMeasure_def]
  split_ifs with h0
  · simp [h0]
  · rw [_root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_inv_mul]

/-- The real singleton mass of `uniformOTCMeasure n` at any network
`N : OneComponentTreeChildNetworkWithLeaves n` equals
`(Fintype.card (OneComponentTreeChildNetworkWithLeaves n) : ℝ)⁻¹`. -/
@[simp, grind =]
theorem uniformOTCMeasure_real_singleton {n : ℕ}
    (N : OneComponentTreeChildNetworkWithLeaves n) :
    (uniformOTCMeasure n).real {N} =
      (Fintype.card (OneComponentTreeChildNetworkWithLeaves n) : ℝ)⁻¹ := by
  rw [uniformOTCMeasure_real_apply, Measure.count_singleton, ENNReal.toReal_one, one_div]

/-- Whenever `OneComponentTreeChildNetworkWithLeaves n` is nonempty, `uniformOTCMeasure n` is a
probability measure. -/
theorem isProbabilityMeasure_uniformOTCMeasure (n : ℕ)
    [Nonempty (OneComponentTreeChildNetworkWithLeaves n)] :
    IsProbabilityMeasure (uniformOTCMeasure n) := by
  refine ⟨?_⟩
  have hne : Fintype.card (OneComponentTreeChildNetworkWithLeaves n) ≠ 0 := Fintype.card_ne_zero
  rw [uniformOTCMeasure_def, ite_eq_right hne, _root_.smul_apply, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, smul_eq_mul,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hne) (ENNReal.natCast_ne_top _)]

/-- Probability measure instance on `uniformOTCMeasure n` when
`OneComponentTreeChildNetworkWithLeaves n` is nonempty. -/
instance instIsProbabilityMeasureUniformOTCMeasure (n : ℕ)
    [Nonempty (OneComponentTreeChildNetworkWithLeaves n)] :
    IsProbabilityMeasure (uniformOTCMeasure n) :=
  isProbabilityMeasure_uniformOTCMeasure n

/-- The real-valued random variable $R_n(N)$ counting the number of reticulation nodes of a
one-component tree-child network $N$ with $n$ leaves (Theorem 2 of `arXiv:2110.03842v1`, lines
230--235). -/
def randomReticulationCount {n : ℕ} (N : OneComponentTreeChildNetworkWithLeaves n) : ℝ :=
  (N.reticulationCount : ℝ)

/-- Unfolding formula for `randomReticulationCount`. -/
theorem randomReticulationCount_def {n : ℕ} (N : OneComponentTreeChildNetworkWithLeaves n) :
    randomReticulationCount N = (N.reticulationCount : ℝ) :=
  rfl

/-- Pointwise evaluation of `randomReticulationCount`. -/
@[simp, grind =]
theorem randomReticulationCount_apply {n : ℕ} (N : OneComponentTreeChildNetworkWithLeaves n) :
    randomReticulationCount N = (N.reticulationCount : ℝ) :=
  rfl

/-- `randomReticulationCount` is the composition of `Nat.cast : ℕ → ℝ` with
`OneComponentTreeChildNetworkWithLeaves.reticulationCount`. -/
theorem randomReticulationCount_eq_comp (n : ℕ) :
    (randomReticulationCount : OneComponentTreeChildNetworkWithLeaves n → ℝ) =
      (Nat.cast : ℕ → ℝ) ∘ OneComponentTreeChildNetworkWithLeaves.reticulationCount :=
  rfl

/-- For $k < n$, the fiber of `OneComponentTreeChildNetworkWithLeaves.reticulationCount` over $k$
is canonically equivalent to `OneComponentTreeChildNetwork n k` ($\mathcal{OTC}_{n, k}$). -/
def reticulationCountFiberEquiv {n k : ℕ} (hk : k < n) :
    {N : OneComponentTreeChildNetworkWithLeaves n // N.reticulationCount = k} ≃
      OneComponentTreeChildNetwork n k where
  toFun N := N.2 ▸ N.1.2
  invFun M := ⟨⟨⟨k, hk⟩, M⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨j, hj⟩, M⟩, rfl⟩
    rfl
  right_inv _ := rfl

/-- Cardinality of the subtype `{N : OneComponentTreeChildNetworkWithLeaves n //
N.reticulationCount = k}`. -/
theorem card_subtype_reticulationCount_eq (n k : ℕ) :
    Fintype.card {N : OneComponentTreeChildNetworkWithLeaves n // N.reticulationCount = k} =
      if k < n then Fintype.card (OneComponentTreeChildNetwork n k) else 0 := by
  by_cases hk : k < n
  · rw [ite_eq_left hk]
    exact Fintype.card_congr (reticulationCountFiberEquiv hk)
  · rw [ite_eq_right hk]
    have : IsEmpty {N : OneComponentTreeChildNetworkWithLeaves n // N.reticulationCount = k} :=
      ⟨fun ⟨N, hN⟩ ↦ hk (hN ▸ N.reticulationCount_lt)⟩
    exact Fintype.card_eq_zero

/-- Set cardinality `Set.ncard` of the fiber
`{N : OneComponentTreeChildNetworkWithLeaves n | N.reticulationCount = k}`. -/
theorem ncard_setOf_reticulationCount_eq (n k : ℕ) :
    {N : OneComponentTreeChildNetworkWithLeaves n | N.reticulationCount = k}.ncard =
      if k < n then Fintype.card (OneComponentTreeChildNetwork n k) else 0 := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact card_subtype_reticulationCount_eq n k

/-- Real counting-measure mass of the fiber
`{N : OneComponentTreeChildNetworkWithLeaves n | N.reticulationCount = k}`. -/
theorem count_setOf_reticulationCount_eq_toReal (n k : ℕ) :
    (Measure.count
        {N : OneComponentTreeChildNetworkWithLeaves n | N.reticulationCount = k}).toReal =
      if k < n then (Fintype.card (OneComponentTreeChildNetwork n k) : ℝ) else 0 := by
  rw [Measure.count_apply_finite _ (Set.toFinite _), ENNReal.toReal_natCast,
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _), ncard_setOf_reticulationCount_eq]
  split_ifs <;> simp

/-- The total number of one-component tree-child networks with $n$ leaves equals the sum of
$|\mathcal{OTC}_{n, k}|$ over $0 \le k < n$. -/
theorem card_oneComponentTreeChildNetworkWithLeaves (n : ℕ) :
    Fintype.card (OneComponentTreeChildNetworkWithLeaves n) =
      ∑ k ∈ range n, Fintype.card (OneComponentTreeChildNetwork n k) := by
  change Fintype.card (Σ k : Fin n, OneComponentTreeChildNetwork n k.1) = _
  rw [Fintype.card_sigma,
    Fin.sum_univ_eq_sum_range (fun k ↦ Fintype.card (OneComponentTreeChildNetwork n k))]

/-- Under the Corollary 1 counting formula for $|\mathcal{OTC}_{n, k}|$ ($0 \le k < n$), the total
number of one-component tree-child networks with $n$ leaves equals $(2n - 3)!! P_n(1)$. -/
theorem card_oneComponentTreeChildNetworkWithLeaves_cast_eq {n : ℕ}
    (hcard : ∀ k < n, Fintype.card (OneComponentTreeChildNetwork n k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼) :
    (Fintype.card (OneComponentTreeChildNetworkWithLeaves n) : ℝ) =
      ((2 * n - 3)‼ : ℝ) * (otcGenPoly n).eval 1 := by
  rw [card_oneComponentTreeChildNetworkWithLeaves, otcGenPoly_def, eval_finsetSum, mul_sum]
  push_cast
  refine sum_congr rfl fun k hk ↦ ?_
  rw [hcard k (mem_range.mp hk)]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
  push_cast
  ring

/-- For $1 \le n$, under the Corollary 1 counting formula, the total number of one-component
tree-child networks with $n$ leaves is strictly positive. -/
theorem card_oneComponentTreeChildNetworkWithLeaves_pos {n : ℕ} (hn : 1 ≤ n)
    (hcard : ∀ k < n, Fintype.card (OneComponentTreeChildNetwork n k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼) :
    0 < Fintype.card (OneComponentTreeChildNetworkWithLeaves n) := by
  have hcast : 0 < (Fintype.card (OneComponentTreeChildNetworkWithLeaves n) : ℝ) := by
    rw [card_oneComponentTreeChildNetworkWithLeaves_cast_eq hcard]
    exact mul_pos (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)) (eval_one_otcGenPoly_pos hn)
  exact Nat.cast_pos.mp hcast

/-- For $1 \le n$, under the Corollary 1 counting formula,
`OneComponentTreeChildNetworkWithLeaves n` is nonempty. -/
theorem nonempty_oneComponentTreeChildNetworkWithLeaves_of_card_eq {n : ℕ} (hn : 1 ≤ n)
    (hcard : ∀ k < n, Fintype.card (OneComponentTreeChildNetwork n k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼) :
    Nonempty (OneComponentTreeChildNetworkWithLeaves n) :=
  Fintype.card_pos_iff.mp (card_oneComponentTreeChildNetworkWithLeaves_pos hn hcard)

/-- For $1 \le n$, under the Corollary 1 counting formula, `uniformOTCMeasure n` is a probability
measure. -/
theorem isProbabilityMeasure_uniformOTCMeasure_of_card_eq {n : ℕ} (hn : 1 ≤ n)
    (hcard : ∀ k < n, Fintype.card (OneComponentTreeChildNetwork n k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼) :
    IsProbabilityMeasure (uniformOTCMeasure n) := by
  have := nonempty_oneComponentTreeChildNetworkWithLeaves_of_card_eq hn hcard
  exact isProbabilityMeasure_uniformOTCMeasure n

/-- For $1 \le n$, under the Corollary 1 counting formula, the pushforward law of
`OneComponentTreeChildNetworkWithLeaves.reticulationCount` under `uniformOTCMeasure n` equals the
generating-polynomial probability measure `polyProbMeasure (otcGenPoly n)`. -/
theorem map_reticulationCount_uniformOTCMeasure_eq_polyProbMeasure {n : ℕ} (hn : 1 ≤ n)
    (hcard : ∀ k < n, Fintype.card (OneComponentTreeChildNetwork n k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼) :
    (uniformOTCMeasure n).map OneComponentTreeChildNetworkWithLeaves.reticulationCount =
      polyProbMeasure (otcGenPoly n) := by
  have : IsProbabilityMeasure (uniformOTCMeasure n) :=
    isProbabilityMeasure_uniformOTCMeasure_of_card_eq hn hcard
  have : IsProbabilityMeasure (polyProbMeasure (otcGenPoly n)) :=
    isProbabilityMeasure_polyProbMeasure_otcGenPoly hn
  have hdf_ne : ((2 * n - 3)‼ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  rw [Measure.ext_iff_singleton]
  intro k
  rw [← MeasureTheory.ofReal_measureReal (μ :=
        (uniformOTCMeasure n).map OneComponentTreeChildNetworkWithLeaves.reticulationCount),
    ← MeasureTheory.ofReal_measureReal (μ := polyProbMeasure (otcGenPoly n))]
  congr 1
  rw [map_measureReal_apply Measurable.of_discrete (MeasurableSet.singleton k),
    polyProbMeasure_real_singleton (coeff_otcGenPoly_nonneg n) (eval_one_otcGenPoly_pos hn),
    show OneComponentTreeChildNetworkWithLeaves.reticulationCount ⁻¹' ({k} : Set ℕ) =
      {N : OneComponentTreeChildNetworkWithLeaves n | N.reticulationCount = k} by ext; simp,
    uniformOTCMeasure_real_apply, count_setOf_reticulationCount_eq_toReal,
    card_oneComponentTreeChildNetworkWithLeaves_cast_eq hcard, coeff_otcGenPoly]
  split_ifs with hk
  · rw [hcard k hk]
    push_cast
    rw [mul_comm _ ((2 * n - 3)‼ : ℝ), mul_div_mul_left _ _ hdf_ne]
  · simp

/-- For $1 \le n$, under the Corollary 1 counting formula, the pushforward law of the real-valued
random reticulation count `randomReticulationCount` under `uniformOTCMeasure n` equals
`(polyProbMeasure (otcGenPoly n)).map (Nat.cast : ℕ → ℝ)`. -/
theorem map_randomReticulationCount_uniformOTCMeasure_eq {n : ℕ} (hn : 1 ≤ n)
    (hcard : ∀ k < n, Fintype.card (OneComponentTreeChildNetwork n k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼) :
    (uniformOTCMeasure n).map randomReticulationCount =
      (polyProbMeasure (otcGenPoly n)).map (Nat.cast : ℕ → ℝ) := by
  rw [randomReticulationCount_eq_comp,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    map_reticulationCount_uniformOTCMeasure_eq_polyProbMeasure hn hcard]

/-- For $1 \le n$, under the Corollary 1 counting formula, the expectation $\mathbb{E}(R_n)$ of
`randomReticulationCount` under `uniformOTCMeasure n` equals `polyMean (otcGenPoly n)`. -/
theorem integral_randomReticulationCount_eq_polyMean {n : ℕ} (hn : 1 ≤ n)
    (hcard : ∀ k < n, Fintype.card (OneComponentTreeChildNetwork n k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼) :
    ∫ N, randomReticulationCount N ∂(uniformOTCMeasure n) = polyMean (otcGenPoly n) := by
  have hlaw : HasLaw randomReticulationCount
      ((polyProbMeasure (otcGenPoly n)).map (Nat.cast : ℕ → ℝ)) (uniformOTCMeasure n) :=
    ⟨Measurable.of_discrete.aemeasurable,
      map_randomReticulationCount_uniformOTCMeasure_eq hn hcard⟩
  rw [hlaw.integral_eq,
    integral_id_map_cast_polyProbMeasure_eq_polyMean (splits_otcGenPoly n)
      (coeff_otcGenPoly_nonneg n) (eval_one_otcGenPoly_pos hn)]

/-- For $1 \le n$, under the Corollary 1 counting formula, the variance $\mathrm{Var}(R_n)$ of
`randomReticulationCount` under `uniformOTCMeasure n` equals `polyVariance (otcGenPoly n)`. -/
theorem variance_randomReticulationCount_eq_polyVariance {n : ℕ} (hn : 1 ≤ n)
    (hcard : ∀ k < n, Fintype.card (OneComponentTreeChildNetwork n k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼) :
    variance randomReticulationCount (uniformOTCMeasure n) = polyVariance (otcGenPoly n) := by
  have hlaw : HasLaw randomReticulationCount
      ((polyProbMeasure (otcGenPoly n)).map (Nat.cast : ℕ → ℝ)) (uniformOTCMeasure n) :=
    ⟨Measurable.of_discrete.aemeasurable,
      map_randomReticulationCount_uniformOTCMeasure_eq hn hcard⟩
  rw [hlaw.variance_eq,
    variance_id_map_cast_polyProbMeasure_eq_polyVariance (splits_otcGenPoly n)
      (coeff_otcGenPoly_nonneg n) (eval_one_otcGenPoly_pos hn)]

/-- For $1 \le n$, under the Corollary 1 counting formula, the law of the standardized random
reticulation count $(R_n - \mathbb{E}(R_n)) / \sqrt{\mathrm{Var}(R_n)}$ under `uniformOTCMeasure n`
coincides with the standardized generating-polynomial law under `polyProbMeasure (otcGenPoly n)`. -/
theorem map_standardized_randomReticulationCount_eq {n : ℕ} (hn : 1 ≤ n)
    (hcard : ∀ k < n, Fintype.card (OneComponentTreeChildNetwork n k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼) :
    (uniformOTCMeasure n).map
        (fun N ↦
          (randomReticulationCount N -
              ∫ M, randomReticulationCount M ∂(uniformOTCMeasure n)) /
            √(variance randomReticulationCount (uniformOTCMeasure n))) =
      (polyProbMeasure (otcGenPoly n)).map
        (fun k : ℕ ↦ ((k : ℝ) - polyMean (otcGenPoly n)) / √(polyVariance (otcGenPoly n))) := by
  rw [integral_randomReticulationCount_eq_polyMean hn hcard,
    variance_randomReticulationCount_eq_polyVariance hn hcard,
    show (fun N : OneComponentTreeChildNetworkWithLeaves n ↦
        (randomReticulationCount N - polyMean (otcGenPoly n)) /
          √(polyVariance (otcGenPoly n))) =
      (fun k : ℕ ↦ ((k : ℝ) - polyMean (otcGenPoly n)) / √(polyVariance (otcGenPoly n))) ∘
        OneComponentTreeChildNetworkWithLeaves.reticulationCount from rfl,
    ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    map_reticulationCount_uniformOTCMeasure_eq_polyProbMeasure hn hcard]

/-! ### Section 3: Combinatorial Enumeration Bridges and Boundary Specializations -/

/-- Exact arithmetic bridge from Theorem 1 and Lemma 2 to Corollary 1 of `arXiv:2110.03842v1`
(Section 3, lines 202--223): for $1 \le n$,
$$\frac{n!}{(n - k)!} |\mathcal{H}_{n - 1, k}| =
  \frac{n!}{(n - k)!} \binom{n - 1}{k} (2n - 3)!!.$$ -/
theorem descFactorial_mul_card_hWord_pred {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    n.descFactorial k * Fintype.card (HWord (n - 1) k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼ := by
  have hsub : 2 * (n - 1) - 1 = 2 * n - 3 := by omega
  rw [card_hWord, hsub, mul_assoc]

/-- Cardinality of the Theorem 1 product type `HWord (n - 1) k × KTuple n k` for $1 \le n$:
$$|\mathcal{H}_{n - 1, k} \times \{1, \dots, n\}^{\underline{k}}| =
  \frac{n!}{(n - k)!} \binom{n - 1}{k} (2n - 3)!!.$$ -/
theorem card_hWord_pred_mul_card_kTuple {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Fintype.card (HWord (n - 1) k × KTuple n k) =
      n.descFactorial k * (n - 1).choose k * (2 * n - 3)‼ := by
  rw [Fintype.card_prod, card_kTuple, mul_comm, descFactorial_mul_card_hWord_pred hn]

/-- Boundary specialization of the Corollary 1 formula at $k = 0$ (phylogenetic trees, Section 3,
lines 198, 208--214, 221): $(n)_0 \binom{n - 1}{0} (2n - 3)!! = (2n - 3)!!$. -/
theorem descFactorial_zero_mul_choose_zero_mul_doubleFactorial (n : ℕ) :
    n.descFactorial 0 * (n - 1).choose 0 * (2 * n - 3)‼ = (2 * n - 3)‼ := by
  simp

/-- For $1 \le n$, the word class $\mathcal{C}_{n - 1, 0}$ has cardinality $(2n - 3)!!$ (Section 3,
line 208). -/
theorem card_cWord_pred_zero {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (CWord (n - 1) 0) = (2 * n - 3)‼ := by
  have hsub : 2 * (n - 1) - 1 = 2 * n - 3 := by omega
  rw [card_cWord_zero, hsub]

/-- At $k = 0$ and $1 \le n$, the Corollary 1 formula $(n)_0 \binom{n - 1}{0} (2n - 3)!!$ equals
$|\mathcal{C}_{n - 1, 0}|$ (Section 1 equation (1) and Section 3 lines 198, 208, 237). -/
theorem descFactorial_zero_mul_choose_zero_eq_card_cWord_pred_zero {n : ℕ} (hn : 1 ≤ n) :
    n.descFactorial 0 * (n - 1).choose 0 * (2 * n - 3)‼ = Fintype.card (CWord (n - 1) 0) := by
  rw [descFactorial_zero_mul_choose_zero_mul_doubleFactorial, card_cWord_pred_zero hn]

/-- For every $n \in \mathbb{N}$, the descending factorial $n^{\underline{n - 1}}$ equals $n!$. -/
theorem descFactorial_pred_self (n : ℕ) : n.descFactorial (n - 1) = n ! := by
  cases n with
  | zero => simp
  | succ m =>
    have h := Nat.factorial_mul_descFactorial (Nat.le_succ m)
    simpa using h

/-- Boundary specialization of the Corollary 1 formula at $k = n - 1$ (maximal reticulations,
Section 3, lines 198, 221, 237): $(n)_{n - 1} \binom{n - 1}{n - 1} (2n - 3)!! = n! (2n - 3)!!$. -/
theorem descFactorial_pred_mul_choose_self_mul_doubleFactorial (n : ℕ) :
    n.descFactorial (n - 1) * (n - 1).choose (n - 1) * (2 * n - 3)‼ = n ! * (2 * n - 3)‼ := by
  simp [descFactorial_pred_self]

/-- For $1 \le n$, $n! |\mathcal{C}_{n - 1, 0}| = n! (2n - 3)!!$ (Section 3, lines 198, 237). -/
theorem factorial_mul_card_cWord_pred_zero {n : ℕ} (hn : 1 ≤ n) :
    n ! * Fintype.card (CWord (n - 1) 0) = n ! * (2 * n - 3)‼ := by
  rw [card_cWord_pred_zero hn]

/-- At $k = n - 1$ and $1 \le n$, the Corollary 1 formula
$(n)_{n - 1} \binom{n - 1}{n - 1} (2n - 3)!!$ equals $n! |\mathcal{C}_{n - 1, 0}|$ (Section 3,
lines 198, 221, 237). -/
theorem descFactorial_pred_mul_choose_self_eq_factorial_mul_card_cWord_pred_zero
    {n : ℕ} (hn : 1 ≤ n) :
    n.descFactorial (n - 1) * (n - 1).choose (n - 1) * (2 * n - 3)‼ =
      n ! * Fintype.card (CWord (n - 1) 0) := by
  rw [descFactorial_pred_mul_choose_self_mul_doubleFactorial, factorial_mul_card_cWord_pred_zero hn]

end Papers.arxiv_2110_03842
