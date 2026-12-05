module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Lee, Samuel McCauley, Shikha
   Singh, Max Stein, "Telescoping Filter: A Practical Adaptive Filter", arXiv:2107.02866,
   https://arxiv.org/abs/2107.02866. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02866.FalsePositiveRate
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4 (`thm:aqfspace`): Expected Hash-Selector Space / Entropy Analysis

This module formalizes the expected space bound of Theorem 4 (`thm:aqfspace`, `main.tex:656-704`)
of Lee, McCauley, Singh, and Stein, *Telescoping Filter: A Practical Adaptive Filter*
(`arXiv:2107.02866`).

## Mathematical content

Under the paper's standing assumptions (`main.tex:344`) that `ε` is an inverse power of `2` with
`ε < 1 / 2` (hence `ε = 1 / m` with `m ≥ 4`, i.e., `ε ≤ 1 / 4`) and `b ≥ 2`, consider any query
pool `Q` of unique non-member queries satisfying `#Q ≤ n / (b * √ε)`.

While the paper's proof of Theorem 4 relies on the refuted Lemma 2 and Corollary 3 (and contains
algebraic slips at `main.tex:674, 676, 696, 700`), the **expected space / Shannon entropy bound**
`H₂(v(y)) ≤ 1 / e + b / (b - 1)²` is **genuinely true** for arbitrary finite operation sequences
(with arbitrary repetitions, interleaved insertions, and even adaptive queries drawn from `Q`).
We give an unconditional, self-contained proof on standard Lean axioms in four steps:

1. **Geometric max-entropy (`entropy_le_geomEntropy`):** Every distribution `p` on `Fin (K + 1)`
   with mean `μ` has Shannon entropy `Cslib.Probability.PMF.entropy p ≤ geomEntropy μ`, where
   `geomEntropy μ = (1 + μ) log₂ (1 + μ) - μ log₂ μ`.
2. **Monotonicity (`geomEntropy_mono`):** `geomEntropy` is monotone nondecreasing on `[0, ∞)`.
3. **Ceiling mean bound (`expect_selectorCeiling_le`):** Pointwise `v(y) ≤ selectorCeiling h Q y`,
   so `μ = E[v(y)] ≤ (1 + 1 / (n * (m - 1))) ^ #Q - 1 ≤ exp (2 / (3 * b)) - 1` whenever `m ≥ 4`
   and `#Q ≤ n / (b * √(1 / m))`.
4. **Analytic comparison (`geomEntropy_exp_two_div_three_le`):** For every real `b ≥ 2`,
   `geomEntropy (exp (2 / (3 * b)) - 1) ≤ 1 / exp 1 + b / (b - 1)²`, proved via the Padé bound
   `exp x ≤ (2 + x) / (2 - x)` and explicit sum-of-squares positivity.

Combined with `FalsePositiveRate.nonAdaptive_falsePositive_prob_le` and `queryBool_eq_true_of_mem`,
this yields the complete non-adaptive Theorem 4 (`thm_aqfspace_nonAdaptive`), while the entropy
bound itself also holds for arbitrary adaptive adversaries querying within `Q`
(`thm_aqfspace_entropy_bound_adaptive`).

## Main definitions

* `Papers.arxiv_2107_02866.pmfNatMean`: expected value of a `PMF (Fin (K + 1))`.
* `Papers.arxiv_2107_02866.geomEntropy`: maximum Shannon entropy (in bits) of a nonnegative
  integer random variable with mean `μ`.
* `Papers.arxiv_2107_02866.hashNatLaw`: pushforward distribution on `Fin (K + 1)` of a
  `ℕ`-valued random variable under `uniformHashLaw`.

## Main results

* `Papers.arxiv_2107_02866.entropy_le_geomEntropy`
* `Papers.arxiv_2107_02866.geomEntropy_mono`
* `Papers.arxiv_2107_02866.geomEntropy_exp_two_div_three_le`
* `Papers.arxiv_2107_02866.thm_aqfspace_entropy_bound`
* `Papers.arxiv_2107_02866.thm_aqfspace_entropy_bound_adaptive`
* `Papers.arxiv_2107_02866.thm_aqfspace_nonAdaptive`
-/

public section

namespace Papers.arxiv_2107_02866

open Finset
open scoped BigOperators

/-! ### Geometric Max-Entropy Theorem -/

/-- Expected value `∑ k, p(k) · k` of a distribution `p : PMF (Fin (K + 1))`. -/
public noncomputable def pmfNatMean {K : ℕ} (p : PMF (Fin (K + 1))) : ℝ :=
  ∑ k : Fin (K + 1), (p k).toReal * (k.val : ℝ)

public theorem pmfNatMean_nonneg {K : ℕ} (p : PMF (Fin (K + 1))) : 0 ≤ pmfNatMean p :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg k.val)

/-- Geometric maximum entropy (in bits): `(1 + μ) log₂ (1 + μ) - μ log₂ μ` for `μ > 0`, and `0`
for `μ ≤ 0`. -/
public noncomputable def geomEntropy (μ : ℝ) : ℝ :=
  if μ ≤ 0 then 0 else (1 + μ) * Real.logb 2 (1 + μ) - μ * Real.logb 2 μ

/-- Maximum-entropy inequality for finite integer-valued distributions: any distribution
`p : PMF (Fin (K + 1))` with mean `μ = pmfNatMean p` satisfies
`Cslib.Probability.PMF.entropy p ≤ geomEntropy μ`. -/
public theorem entropy_le_geomEntropy {K : ℕ} (p : PMF (Fin (K + 1))) :
    Cslib.Probability.PMF.entropy p ≤ geomEntropy (pmfNatMean p) := by
  set μ : ℝ := pmfNatMean p
  have hμ_nn : 0 ≤ μ := pmfNatMean_nonneg p
  rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
  · -- Degenerate case `μ = 0`: `p` is supported on `{0}`, hence `entropy p = 0`.
    have hμ_zero : μ = 0 := hμ0.symm
    have hsupp : p.support.Subsingleton := by
      intro a ha b hb
      have hzero : ∀ k : Fin (K + 1), k ∈ p.support → k = 0 := by
        intro k hk
        by_contra hne
        have hk_pos : (0 : ℝ) < (k.val : ℝ) :=
          Nat.cast_pos.2 (Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv))
        have hpk_pos : 0 < (p k).toReal := ENNReal.toReal_pos hk (PMF.apply_ne_top p k)
        have hterm_pos : 0 < (p k).toReal * (k.val : ℝ) := mul_pos hpk_pos hk_pos
        have hle : (p k).toReal * (k.val : ℝ) ≤ μ :=
          Finset.single_le_sum (f := fun j : Fin (K + 1) ↦ (p j).toReal * (j.val : ℝ))
            (fun j _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg j.val)) (Finset.mem_univ k)
        linarith
      rw [hzero a ha, hzero b hb]
    rw [Cslib.Probability.PMF.entropy_eq_zero_of_subsingleton_support p hsupp]
    simp [geomEntropy, hμ_zero]
  · -- Positive-mean case `μ > 0`: Gibbs inequality against geometric distribution with mean `μ`.
    have h1μ_pos : 0 < 1 + μ := by linarith
    set r : ℝ := μ / (1 + μ)
    have hr_pos : 0 < r := div_pos hμ_pos h1μ_pos
    have hr_lt1 : r < 1 := (div_lt_one h1μ_pos).2 (by linarith)
    let q : Fin (K + 1) → ℝ := fun k ↦ (1 / (1 + μ)) * r ^ k.val
    have hq_pos : ∀ k : Fin (K + 1), 0 < q k := fun k ↦
      mul_pos (div_pos one_pos h1μ_pos) (pow_pos hr_pos k.val)
    have hq_sum_le : ∑ k : Fin (K + 1), q k ≤ 1 := by
      have hfin : ∑ k : Fin (K + 1), r ^ k.val = ∑ k ∈ Finset.range (K + 1), r ^ k :=
        Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k) (K + 1)
      have hgeom : ∑ k ∈ Finset.range (K + 1), r ^ k = (r ^ (K + 1) - 1) / (r - 1) :=
        geom_sum_eq (ne_of_lt hr_lt1) (K + 1)
      have hr1 : r - 1 = -(1 / (1 + μ)) := by
        dsimp only [r]; field_simp [ne_of_gt h1μ_pos]; ring
      have hcalc : ∑ k : Fin (K + 1), q k = 1 - r ^ (K + 1) := by
        dsimp only [q]
        rw [← Finset.mul_sum, hfin, hgeom, hr1]
        field_simp [ne_of_gt h1μ_pos]
        ring
      have hrpow_nn : 0 ≤ r ^ (K + 1) := pow_nonneg (le_of_lt hr_pos) (K + 1)
      linarith
    -- Pointwise Gibbs inequality: `negMulLog (p k) + p k * log (q k) ≤ q k - p k`.
    have hgibbs : ∀ k : Fin (K + 1),
        Real.negMulLog (p k).toReal + (p k).toReal * Real.log (q k) ≤ q k - (p k).toReal := by
      intro k
      set pk : ℝ := (p k).toReal
      have hpk_nn : 0 ≤ pk := ENNReal.toReal_nonneg
      rcases eq_or_lt_of_le hpk_nn with hpk0 | hpk_pos
      · rw [← hpk0]
        simp only [Real.negMulLog_zero, zero_mul, add_zero, sub_zero]
        exact le_of_lt (hq_pos k)
      · have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos k) hpk_pos)
        rw [Real.log_div (ne_of_gt (hq_pos k)) (ne_of_gt hpk_pos)] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpk_pos)
        have hcancel : pk * (q k / pk - 1) = q k - pk := by
          field_simp [ne_of_gt hpk_pos]
        rw [hcancel] at hmul
        unfold Real.negMulLog
        linarith
    have hsum_gibbs :
        (∑ k : Fin (K + 1), Real.negMulLog (p k).toReal) +
        (∑ k : Fin (K + 1), (p k).toReal * Real.log (q k)) ≤
        (∑ k : Fin (K + 1), q k) - (∑ k : Fin (K + 1), (p k).toReal) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hgibbs k
    have hp_sum : ∑ k : Fin (K + 1), (p k).toReal = 1 := Cslib.Probability.PMF.sum_toReal p
    have hlog_q : ∀ k : Fin (K + 1),
        Real.log (q k) = -Real.log (1 + μ) + (k.val : ℝ) * (Real.log μ - Real.log (1 + μ)) := by
      intro k
      dsimp only [q]
      rw [Real.log_mul (ne_of_gt (div_pos one_pos h1μ_pos)) (ne_of_gt (pow_pos hr_pos k.val)),
        Real.log_div one_ne_zero (ne_of_gt h1μ_pos), Real.log_one, zero_sub,
        Real.log_pow, Real.log_div (ne_of_gt hμ_pos) (ne_of_gt h1μ_pos)]
    have hsum_log_q : ∑ k : Fin (K + 1), (p k).toReal * Real.log (q k) =
        -((1 + μ) * Real.log (1 + μ) - μ * Real.log μ) := by
      calc
        ∑ k : Fin (K + 1), (p k).toReal * Real.log (q k)
            = ∑ k : Fin (K + 1), ((p k).toReal * (-Real.log (1 + μ)) +
                ((p k).toReal * (k.val : ℝ)) * (Real.log μ - Real.log (1 + μ))) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [hlog_q k]; ring
        _ = (∑ k : Fin (K + 1), (p k).toReal) * (-Real.log (1 + μ)) +
              (∑ k : Fin (K + 1), (p k).toReal * (k.val : ℝ)) *
                (Real.log μ - Real.log (1 + μ)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = 1 * (-Real.log (1 + μ)) + μ * (Real.log μ - Real.log (1 + μ)) := by
              rw [hp_sum]; rfl
        _ = -((1 + μ) * Real.log (1 + μ) - μ * Real.log μ) := by ring
    have hnat_le : ∑ k : Fin (K + 1), Real.negMulLog (p k).toReal ≤
        (1 + μ) * Real.log (1 + μ) - μ * Real.log μ := by
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Cslib.Probability.PMF.entropy_eq_sum]
    have hnot_le : ¬ μ ≤ 0 := not_le.2 hμ_pos
    simp only [geomEntropy, hnot_le, ↓reduceIte, Real.logb]
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right hnat_le (le_of_lt hlog2_pos)

/-- Monotonicity of `geomEntropy` on `[0, ∞)`: if `0 ≤ μ₁ ≤ μ₂`, then
`geomEntropy μ₁ ≤ geomEntropy μ₂`. -/
public theorem geomEntropy_mono {μ₁ μ₂ : ℝ} (h₁ : 0 ≤ μ₁) (h₁₂ : μ₁ ≤ μ₂) :
    geomEntropy μ₁ ≤ geomEntropy μ₂ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases eq_or_lt_of_le h₁ with rfl | h₁_pos
  · rcases eq_or_lt_of_le h₁₂ with rfl | h₂_pos
    · exact le_rfl
    · have h12_pos : 0 < 1 + μ₂ := by linarith
      have hlog1 : 0 < Real.log (1 + μ₂) := Real.log_pos (by linarith)
      have hlog2 : 0 < Real.log ((1 + μ₂) / μ₂) :=
        Real.log_pos ((one_lt_div h₂_pos).2 (by linarith))
      rw [Real.log_div (ne_of_gt h12_pos) (ne_of_gt h₂_pos)] at hlog2
      have hnum : 0 ≤ (1 + μ₂) * Real.log (1 + μ₂) - μ₂ * Real.log μ₂ := by nlinarith
      simp only [geomEntropy, le_rfl, ↓reduceIte, not_le.2 h₂_pos, Real.logb]
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
      exact div_nonneg hnum (le_of_lt hlog2_pos)
  · have h₂_pos : 0 < μ₂ := lt_of_lt_of_le h₁_pos h₁₂
    have h11_pos : 0 < 1 + μ₁ := by linarith
    have h12_pos : 0 < 1 + μ₂ := by linarith
    -- Decompose `g(μ₂) - g(μ₁) = (μ₂ - μ₁) log((1 + μ₂)/μ₂) + (1 + μ₁) D_KL(Ber(x) ‖ Ber(y))`.
    set x : ℝ := μ₁ / (1 + μ₁)
    set y : ℝ := μ₂ / (1 + μ₂)
    have hx_pos : 0 < x := div_pos h₁_pos h11_pos
    have hy_pos : 0 < y := div_pos h₂_pos h12_pos
    have h1mx : 1 - x = 1 / (1 + μ₁) := by dsimp only [x]; field_simp [ne_of_gt h11_pos]; ring
    have h1my : 1 - y = 1 / (1 + μ₂) := by dsimp only [y]; field_simp [ne_of_gt h12_pos]; ring
    have h1mx_pos : 0 < 1 - x := by rw [h1mx]; positivity
    have h1my_pos : 0 < 1 - y := by rw [h1my]; positivity
    have hkl1 : (1 - x) * Real.log ((1 - y) / (1 - x)) ≤ x - y := by
      have h := Real.log_le_sub_one_of_pos (div_pos h1my_pos h1mx_pos)
      have hm := mul_le_mul_of_nonneg_left h (le_of_lt h1mx_pos)
      have hcancel : (1 - x) * ((1 - y) / (1 - x) - 1) = x - y := by
        field_simp [ne_of_gt h1mx_pos]; ring
      rwa [hcancel] at hm
    have hkl2 : x * Real.log (y / x) ≤ y - x := by
      have h := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
      have hm := mul_le_mul_of_nonneg_left h (le_of_lt hx_pos)
      have hcancel : x * (y / x - 1) = y - x := by field_simp [ne_of_gt hx_pos]
      rwa [hcancel] at hm
    have hkl_sum : (1 - x) * Real.log ((1 - y) / (1 - x)) + x * Real.log (y / x) ≤ 0 := by
      linarith
    have hkl_rewrite : (1 + μ₁) * ((1 - x) * Real.log ((1 - y) / (1 - x)) + x * Real.log (y / x)) =
        (1 + μ₁) * Real.log (1 + μ₁) - (1 + μ₁) * Real.log (1 + μ₂) +
          μ₁ * Real.log μ₂ - μ₁ * Real.log μ₁ := by
      have hdiv1 : (1 - y) / (1 - x) = (1 + μ₁) / (1 + μ₂) := by
        rw [h1mx, h1my]; field_simp [ne_of_gt h11_pos, ne_of_gt h12_pos]
      have hdiv2 : y / x = (μ₂ * (1 + μ₁)) / (μ₁ * (1 + μ₂)) := by
        dsimp only [x, y]; field_simp [ne_of_gt h₁_pos, ne_of_gt h11_pos, ne_of_gt h12_pos]
      have hl1 : Real.log ((1 - y) / (1 - x)) = Real.log (1 + μ₁) - Real.log (1 + μ₂) := by
        rw [hdiv1, Real.log_div (ne_of_gt h11_pos) (ne_of_gt h12_pos)]
      have hl2 : Real.log (y / x) =
          Real.log μ₂ + Real.log (1 + μ₁) - Real.log μ₁ - Real.log (1 + μ₂) := by
        rw [hdiv2, Real.log_div (ne_of_gt (mul_pos h₂_pos h11_pos))
          (ne_of_gt (mul_pos h₁_pos h12_pos)),
          Real.log_mul (ne_of_gt h₂_pos) (ne_of_gt h11_pos),
          Real.log_mul (ne_of_gt h₁_pos) (ne_of_gt h12_pos)]
        ring
      have h1x_mul : (1 + μ₁) * (1 - x) = 1 := by rw [h1mx]; field_simp [ne_of_gt h11_pos]
      have hx_mul : (1 + μ₁) * x = μ₁ := by dsimp only [x]; field_simp [ne_of_gt h11_pos]
      rw [hl1, hl2]
      calc
        (1 + μ₁) * ((1 - x) * (Real.log (1 + μ₁) - Real.log (1 + μ₂)) +
            x * (Real.log μ₂ + Real.log (1 + μ₁) - Real.log μ₁ - Real.log (1 + μ₂)))
            = ((1 + μ₁) * (1 - x)) * (Real.log (1 + μ₁) - Real.log (1 + μ₂)) +
              ((1 + μ₁) * x) *
                (Real.log μ₂ + Real.log (1 + μ₁) - Real.log μ₁ - Real.log (1 + μ₂)) := by
              ring
        _ = 1 * (Real.log (1 + μ₁) - Real.log (1 + μ₂)) +
            μ₁ * (Real.log μ₂ + Real.log (1 + μ₁) - Real.log μ₁ - Real.log (1 + μ₂)) := by
              rw [h1x_mul, hx_mul]
        _ = (1 + μ₁) * Real.log (1 + μ₁) - (1 + μ₁) * Real.log (1 + μ₂) +
              μ₁ * Real.log μ₂ - μ₁ * Real.log μ₁ := by ring
    have hrem_nonpos : (1 + μ₁) * Real.log (1 + μ₁) - (1 + μ₁) * Real.log (1 + μ₂) +
        μ₁ * Real.log μ₂ - μ₁ * Real.log μ₁ ≤ 0 := by
      rw [← hkl_rewrite]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt h11_pos) hkl_sum
    have hslope_nn : 0 ≤ (μ₂ - μ₁) * (Real.log (1 + μ₂) - Real.log μ₂) := by
      have hlog_pos : 0 < Real.log ((1 + μ₂) / μ₂) :=
        Real.log_pos ((one_lt_div h₂_pos).2 (by linarith))
      rw [Real.log_div (ne_of_gt h12_pos) (ne_of_gt h₂_pos)] at hlog_pos
      exact mul_nonneg (by linarith) (le_of_lt hlog_pos)
    have hdiff : (1 + μ₁) * Real.log (1 + μ₁) - μ₁ * Real.log μ₁ ≤
        (1 + μ₂) * Real.log (1 + μ₂) - μ₂ * Real.log μ₂ := by linarith
    simp only [geomEntropy, not_le.2 h₁_pos, not_le.2 h₂_pos, ↓reduceIte, Real.logb]
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div,
      ← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right hdiff (le_of_lt hlog2_pos)

/-! ### Analytic Comparison for `b ≥ 2` -/

/-- Padé upper bound `exp x ≤ (2 + x) / (2 - x)` for `0 ≤ x ≤ 1`. -/
private theorem exp_le_pade {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ (2 + x) / (2 - x) := by
  have h2mx_pos : 0 < 2 - x := by linarith
  have hb := Real.exp_bound' hx0 hx1 (n := 3) (by omega)
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
  rw [hsum] at hb
  norm_num [Nat.factorial] at hb
  have hle_poly : 1 + x + x ^ 2 / 2 + x ^ 3 * 4 / 18 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 4 := by
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
    linarith
  have hpoly_pade : 1 + x + x ^ 2 / 2 + x ^ 3 / 4 ≤ (2 + x) / (2 - x) := by
    rw [le_div_iff₀ h2mx_pos]
    have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx0 4
    nlinarith
  exact hb.trans (hle_poly.trans hpoly_pade)

/-- Core analytic inequality for Theorem 4: for every real `b ≥ 2`,
`geomEntropy (exp (2 / (3 * b)) - 1) ≤ 1 / e + b / (b - 1)²`. -/
public theorem geomEntropy_exp_two_div_three_le {b : ℝ} (hb : 2 ≤ b) :
    geomEntropy (Real.exp (2 / (3 * b)) - 1) ≤ 1 / Real.exp 1 + b / (b - 1) ^ 2 := by
  have hb_pos : 0 < b := by linarith
  have h3b_pos : 0 < 3 * b := by linarith
  have h3bm1_pos : 0 < 3 * b - 1 := by linarith
  have hbm1_pos : 0 < b - 1 := by linarith
  set x : ℝ := 2 / (3 * b)
  have hx_pos : 0 < x := div_pos (by norm_num) h3b_pos
  have hx_le_third : x ≤ 1 / 3 := by
    dsimp only [x]; rw [div_le_div_iff₀ h3b_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have hx_le1 : x ≤ 1 := hx_le_third.trans (by norm_num)
  have h2mx_pos : 0 < 2 - x := by linarith
  set μ : ℝ := Real.exp x - 1
  have hx_le_μ : x ≤ μ := by have := Real.add_one_le_exp x; linarith
  have hμ_pos : 0 < μ := lt_of_lt_of_le hx_pos hx_le_μ
  have hexp_le : Real.exp x ≤ (2 + x) / (2 - x) := exp_le_pade (le_of_lt hx_pos) hx_le1
  have hμ_le : μ ≤ 2 * x / (2 - x) := by
    dsimp only [μ]
    have hsub : (2 + x) / (2 - x) - 1 = 2 * x / (2 - x) := by
      field_simp [ne_of_gt h2mx_pos]; ring
    linarith
  -- Step 1: Bound `(1 + μ) * log (1 + μ) = exp x * x ≤ ((2 + x) / (2 - x)) * x`.
  have hterm1 : (1 + μ) * Real.log (1 + μ) ≤ (2 + x) / (2 - x) * x := by
    have h1μ : 1 + μ = Real.exp x := by dsimp only [μ]; ring
    rw [h1μ, Real.log_exp]
    exact mul_le_mul_of_nonneg_right hexp_le (le_of_lt hx_pos)
  -- Step 2: Bound `- μ * log μ ≤ (2 / (2 - x)) * (x * log (1 / x))`.
  have hinv_gt1 : 1 < 1 / x := (one_lt_div hx_pos).2 (lt_of_le_of_lt hx_le_third (by norm_num))
  have hlog_inv_pos : 0 < Real.log (1 / x) := Real.log_pos hinv_gt1
  have hterm2 : -μ * Real.log μ ≤ (2 / (2 - x)) * (x * Real.log (1 / x)) := by
    have hlog_le : Real.log x ≤ Real.log μ := Real.log_le_log hx_pos hx_le_μ
    have hneg_log : -Real.log μ ≤ Real.log (1 / x) := by
      rw [Real.log_div one_ne_zero (ne_of_gt hx_pos), Real.log_one, zero_sub]
      linarith
    have h1 : -μ * Real.log μ ≤ μ * Real.log (1 / x) := by nlinarith
    have h2 : μ * Real.log (1 / x) ≤ (2 * x / (2 - x)) * Real.log (1 / x) :=
      mul_le_mul_of_nonneg_right hμ_le (le_of_lt hlog_inv_pos)
    calc
      -μ * Real.log μ ≤ (2 * x / (2 - x)) * Real.log (1 / x) := h1.trans h2
      _ = (2 / (2 - x)) * (x * Real.log (1 / x)) := by ring
  -- Step 3: `x * log (1 / x) ≤ 1 / (2 * e) + x * log 2` via `y * log (1 / y) ≤ 1 / e` at `y = 2x`.
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hxlog_le : x * Real.log (1 / x) ≤ 1 / (2 * Real.exp 1) + x * Real.log 2 := by
    set y : ℝ := 2 * x
    have hy_pos : 0 < y := by positivity
    have hlog_u := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos he_pos hy_pos))
    have hlhs : Real.log (1 / (Real.exp 1 * y)) = Real.log (1 / y) - 1 := by
      rw [Real.log_div one_ne_zero (ne_of_gt (mul_pos he_pos hy_pos)), Real.log_one, zero_sub,
        Real.log_mul (ne_of_gt he_pos) (ne_of_gt hy_pos), Real.log_exp,
        Real.log_div one_ne_zero (ne_of_gt hy_pos), Real.log_one, zero_sub]
      ring
    rw [hlhs] at hlog_u
    have hylog : y * Real.log (1 / y) ≤ 1 / Real.exp 1 := by
      have hm := mul_le_mul_of_nonneg_left
        (show Real.log (1 / y) ≤ 1 / (Real.exp 1 * y) by linarith)
        (le_of_lt hy_pos)
      have hcancel : y * (1 / (Real.exp 1 * y)) = 1 / Real.exp 1 := by
        field_simp [ne_of_gt he_pos, ne_of_gt hy_pos]
      rwa [hcancel] at hm
    have hly : Real.log (1 / y) = Real.log (1 / x) - Real.log 2 := by
      dsimp only [y]
      rw [Real.log_div one_ne_zero (ne_of_gt (mul_pos two_pos hx_pos)), Real.log_one, zero_sub,
        Real.log_mul two_ne_zero (ne_of_gt hx_pos),
        Real.log_div one_ne_zero (ne_of_gt hx_pos), Real.log_one, zero_sub]
      ring
    rw [hly] at hylog
    dsimp only [y] at hylog
    have hdiv2 : x * (Real.log (1 / x) - Real.log 2) ≤ 1 / (2 * Real.exp 1) := by
      have : 1 / Real.exp 1 / 2 = 1 / (2 * Real.exp 1) := by field_simp [ne_of_gt he_pos]
      linarith
    linarith
  -- Step 4: Combine into an explicit rational upper bound in `(b, e, log 2)`.
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgeom_le : geomEntropy μ ≤
      (2 * (3 * b + 1) / (3 * b * (3 * b - 1)) + 3 * b / (2 * (3 * b - 1) * Real.exp 1)) /
        Real.log 2 + 2 / (3 * b - 1) := by
    have hnum : (1 + μ) * Real.log (1 + μ) - μ * Real.log μ ≤
        ((2 + x) / (2 - x) * x + 1 / ((2 - x) * Real.exp 1)) +
          (2 * x / (2 - x)) * Real.log 2 := by
      have h2' := mul_le_mul_of_nonneg_left hxlog_le
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt h2mx_pos))
      have hsimp : (2 / (2 - x)) * (1 / (2 * Real.exp 1) + x * Real.log 2) =
          1 / ((2 - x) * Real.exp 1) + (2 * x / (2 - x)) * Real.log 2 := by
        field_simp [ne_of_gt h2mx_pos, ne_of_gt he_pos]
      rw [hsimp] at h2'
      linarith
    have hdiv_le : ((1 + μ) * Real.log (1 + μ) - μ * Real.log μ) / Real.log 2 ≤
        ((2 + x) / (2 - x) * x + 1 / ((2 - x) * Real.exp 1)) / Real.log 2 + 2 * x / (2 - x) := by
      have h := div_le_div_of_nonneg_right hnum (le_of_lt hlog2_pos)
      have hsplit : (((2 + x) / (2 - x) * x + 1 / ((2 - x) * Real.exp 1)) +
          (2 * x / (2 - x)) * Real.log 2) / Real.log 2 =
          ((2 + x) / (2 - x) * x + 1 / ((2 - x) * Real.exp 1)) / Real.log 2 + 2 * x / (2 - x) := by
        field_simp [ne_of_gt hlog2_pos]
      rwa [hsplit] at h
    have hx_alg1 : (2 + x) / (2 - x) * x = 2 * (3 * b + 1) / (3 * b * (3 * b - 1)) := by
      dsimp only [x]; field_simp [ne_of_gt h3b_pos, ne_of_gt h3bm1_pos]
    have hx_alg2 : 1 / ((2 - x) * Real.exp 1) = 3 * b / (2 * (3 * b - 1) * Real.exp 1) := by
      dsimp only [x]; field_simp [ne_of_gt h3b_pos, ne_of_gt h3bm1_pos, ne_of_gt he_pos]
    have hx_alg3 : 2 * x / (2 - x) = 2 / (3 * b - 1) := by
      dsimp only [x]; field_simp [ne_of_gt h3b_pos, ne_of_gt h3bm1_pos]
    rw [hx_alg1, hx_alg2, hx_alg3] at hdiv_le
    simp only [geomEntropy, not_le.2 hμ_pos, ↓reduceIte, Real.logb]
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    exact hdiv_le
  -- Step 5: Substitute rational bounds on `log 2` and `e` and close via SOS in `u = b - 2 ≥ 0`.
  have hln2_lo : (69314 / 100000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have he_lo : (271828 / 100000 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have he_hi : Real.exp 1 < (271829 / 100000 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have hstep_e : 3 * b / (2 * (3 * b - 1) * Real.exp 1) ≤
      3 * b / (2 * (3 * b - 1) * (271828 / 100000 : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hstep_ln2 :
      (2 * (3 * b + 1) / (3 * b * (3 * b - 1)) +
        3 * b / (2 * (3 * b - 1) * Real.exp 1)) / Real.log 2 ≤
      (2 * (3 * b + 1) / (3 * b * (3 * b - 1)) +
        3 * b / (2 * (3 * b - 1) * (271828 / 100000 : ℝ))) / (69314 / 100000 : ℝ) := by
    have hnum_le : 2 * (3 * b + 1) / (3 * b * (3 * b - 1)) +
          3 * b / (2 * (3 * b - 1) * Real.exp 1) ≤
        2 * (3 * b + 1) / (3 * b * (3 * b - 1)) +
          3 * b / (2 * (3 * b - 1) * (271828 / 100000 : ℝ)) := by linarith
    exact (div_le_div_of_nonneg_right hnum_le (le_of_lt hlog2_pos)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_of_lt hln2_lo))
  have hstep_rhs : (1 : ℝ) / (271829 / 100000 : ℝ) ≤ 1 / Real.exp 1 :=
    div_le_div_of_nonneg_left zero_le_one he_pos (le_of_lt he_hi)
  have hrat_poly :
      (2 * (3 * b + 1) / (3 * b * (3 * b - 1)) +
        3 * b / (2 * (3 * b - 1) * (271828 / 100000 : ℝ))) / (69314 / 100000 : ℝ) +
        2 / (3 * b - 1) ≤
      1 / (271829 / 100000 : ℝ) + b / (b - 1) ^ 2 := by
    set u : ℝ := b - 2
    have hu : 0 ≤ u := by linarith
    have hb_eq : b = u + 2 := by dsimp only [u]; ring
    have hden_pos : 0 < 3 * b * (3 * b - 1) * (b - 1) ^ 2 := by positivity
    rw [← sub_nonneg]
    have hcombine :
        (1 / (271829 / 100000 : ℝ) + b / (b - 1) ^ 2) -
          ((2 * (3 * b + 1) / (3 * b * (3 * b - 1)) +
            3 * b / (2 * (3 * b - 1) * (271828 / 100000 : ℝ))) / (69314 / 100000 : ℝ) +
            2 / (3 * b - 1)) =
        (((1 / (271829 / 100000 : ℝ) + b / (b - 1) ^ 2) -
          ((2 * (3 * b + 1) / (3 * b * (3 * b - 1)) +
            3 * b / (2 * (3 * b - 1) * (271828 / 100000 : ℝ))) / (69314 / 100000 : ℝ) +
            2 / (3 * b - 1))) * (3 * b * (3 * b - 1) * (b - 1) ^ 2)) /
          (3 * b * (3 * b - 1) * (b - 1) ^ 2) :=
      (mul_div_cancel_right₀ _ (ne_of_gt hden_pos)).symm
    rw [hcombine]
    refine div_nonneg ?_ (le_of_lt hden_pos)
    have hnum_eq :
        ((1 / (271829 / 100000 : ℝ) + b / (b - 1) ^ 2) -
          ((2 * (3 * b + 1) / (3 * b * (3 * b - 1)) +
            3 * b / (2 * (3 * b - 1) * (271828 / 100000 : ℝ))) / (69314 / 100000 : ℝ) +
            2 / (3 * b - 1))) * (3 * b * (3 * b - 1) * (b - 1) ^ 2) =
        1 / (271829 / 100000 : ℝ) * (3 * b * (3 * b - 1) * (b - 1) ^ 2) +
          b * (3 * b * (3 * b - 1)) -
          (2 * (3 * b + 1) * (b - 1) ^ 2) / (69314 / 100000 : ℝ) -
          (3 * b * (3 * b * (b - 1) ^ 2)) /
            (2 * (271828 / 100000 : ℝ) * (69314 / 100000 : ℝ)) -
          2 * (3 * b * (b - 1) ^ 2) := by
      have ht1 : b / (b - 1) ^ 2 * (3 * b * (3 * b - 1) * (b - 1) ^ 2) =
          b * (3 * b * (3 * b - 1)) := by
        rw [div_mul_eq_mul_div,
          show b * (3 * b * (3 * b - 1) * (b - 1) ^ 2) =
            b * (3 * b * (3 * b - 1)) * (b - 1) ^ 2 by ring,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 (ne_of_gt hbm1_pos))]
      have ht2 : (2 * (3 * b + 1) / (3 * b * (3 * b - 1))) *
          (3 * b * (3 * b - 1) * (b - 1) ^ 2) = 2 * (3 * b + 1) * (b - 1) ^ 2 := by
        have hd : 3 * b * (3 * b - 1) ≠ 0 := mul_ne_zero (ne_of_gt h3b_pos) (ne_of_gt h3bm1_pos)
        rw [← mul_assoc, div_mul_cancel₀ _ hd]
      have ht3 : (3 * b / (2 * (3 * b - 1) * (271828 / 100000 : ℝ))) *
          (3 * b * (3 * b - 1) * (b - 1) ^ 2) =
          (3 * b * (3 * b * (b - 1) ^ 2)) / (2 * (271828 / 100000 : ℝ)) := by
        have h1 : 2 * (3 * b - 1) * (271828 / 100000 : ℝ) =
            (2 * (271828 / 100000 : ℝ)) * (3 * b - 1) := by ring
        rw [h1, div_mul_eq_mul_div,
          show 3 * b * (3 * b * (3 * b - 1) * (b - 1) ^ 2) =
            (3 * b * (3 * b * (b - 1) ^ 2)) * (3 * b - 1) by ring,
          mul_div_mul_right _ _ (ne_of_gt h3bm1_pos)]
      have ht4 : (2 / (3 * b - 1)) * (3 * b * (3 * b - 1) * (b - 1) ^ 2) =
          2 * (3 * b * (b - 1) ^ 2) := by
        have h2 : 3 * b * (3 * b - 1) * (b - 1) ^ 2 =
            (3 * b - 1) * (3 * b * (b - 1) ^ 2) := by ring
        rw [h2, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt h3bm1_pos)]
      calc
        ((1 / (271829 / 100000 : ℝ) + b / (b - 1) ^ 2) -
          ((2 * (3 * b + 1) / (3 * b * (3 * b - 1)) +
            3 * b / (2 * (3 * b - 1) * (271828 / 100000 : ℝ))) / (69314 / 100000 : ℝ) +
            2 / (3 * b - 1))) * (3 * b * (3 * b - 1) * (b - 1) ^ 2)
            = 1 / (271829 / 100000 : ℝ) * (3 * b * (3 * b - 1) * (b - 1) ^ 2) +
              (b / (b - 1) ^ 2) * (3 * b * (3 * b - 1) * (b - 1) ^ 2) -
              ((2 * (3 * b + 1) / (3 * b * (3 * b - 1))) *
                (3 * b * (3 * b - 1) * (b - 1) ^ 2)) / (69314 / 100000 : ℝ) -
              ((3 * b / (2 * (3 * b - 1) * (271828 / 100000 : ℝ))) *
                (3 * b * (3 * b - 1) * (b - 1) ^ 2)) / (69314 / 100000 : ℝ) -
              (2 / (3 * b - 1)) * (3 * b * (3 * b - 1) * (b - 1) ^ 2) := by ring
        _ = 1 / (271829 / 100000 : ℝ) * (3 * b * (3 * b - 1) * (b - 1) ^ 2) +
              b * (3 * b * (3 * b - 1)) -
              (2 * (3 * b + 1) * (b - 1) ^ 2) / (69314 / 100000 : ℝ) -
              ((3 * b * (3 * b * (b - 1) ^ 2)) / (2 * (271828 / 100000 : ℝ))) /
                (69314 / 100000 : ℝ) -
              2 * (3 * b * (b - 1) ^ 2) := by rw [ht1, ht2, ht3, ht4]
        _ = 1 / (271829 / 100000 : ℝ) * (3 * b * (3 * b - 1) * (b - 1) ^ 2) +
              b * (3 * b * (3 * b - 1)) -
              (2 * (3 * b + 1) * (b - 1) ^ 2) / (69314 / 100000 : ℝ) -
              (3 * b * (3 * b * (b - 1) ^ 2)) /
                (2 * (271828 / 100000 : ℝ) * (69314 / 100000 : ℝ)) -
              2 * (3 * b * (b - 1) ^ 2) := by ring
    rw [hnum_eq, hb_eq]
    have hpoly_id :
        1 / (271829 / 100000 : ℝ) * (3 * (u + 2) * (3 * (u + 2) - 1) * (u + 2 - 1) ^ 2) +
          (u + 2) * (3 * (u + 2) * (3 * (u + 2) - 1)) -
          (2 * (3 * (u + 2) + 1) * (u + 2 - 1) ^ 2) / (69314 / 100000 : ℝ) -
          (3 * (u + 2) * (3 * (u + 2) * (u + 2 - 1) ^ 2)) /
            (2 * (271828 / 100000 : ℝ) * (69314 / 100000 : ℝ)) -
          2 * (3 * (u + 2) * (u + 2 - 1) ^ 2) =
        ((19 / 20 : ℝ) * u ^ 2 - (13 / 20 : ℝ) * u - 5 / 2) ^ 2 +
          (5136608545663519 / 256083114785968400 : ℝ) * u ^ 4 +
          (1338708359288087 / 128041557392984200 : ℝ) * u ^ 3 +
          (357430330697425051 / 256083114785968400 : ℝ) * u ^ 2 +
          (7042426798656453 / 365833021122812 : ℝ) * u +
          (58988806022741807 / 2560831147859684 : ℝ) := by
      ring
    rw [hpoly_id]
    positivity
  linarith

/-! ### Pushforward Selector Law and Theorem 4 (`thm:aqfspace`) -/

/-- Pushforward distribution on `Fin (K + 1)` of a `ℕ`-valued random variable on `HashFn U n m K`
(clamped at `K`; exact whenever `∀ h, f h ≤ K`). -/
public noncomputable def hashNatLaw {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (f : HashFn U n m K → ℕ) : PMF (Fin (K + 1)) :=
  (uniformHashLaw U n m K).map fun h ↦ ⟨min (f h) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Exact mean identity: when `∀ h, f h ≤ K`, `pmfNatMean (hashNatLaw f)` equals
`hashExpect (fun h ↦ (f h : ℝ))`. -/
public theorem pmfNatMean_hashNatLaw {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (f : HashFn U n m K → ℕ) (hf : ∀ h, f h ≤ K) :
    pmfNatMean (hashNatLaw f) = hashExpect (fun h ↦ (f h : ℝ)) := by
  classical
  let g : HashFn U n m K → Fin (K + 1) :=
    fun h ↦ ⟨min (f h) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hval : ∀ h, (g h).val = f h := fun h ↦ min_eq_left (hf h)
  have hlaw_apply : ∀ h : HashFn U n m K,
      (uniformHashLaw U n m K h).toReal = (Fintype.card (HashFn U n m K) : ℝ)⁻¹ := by
    intro h
    rw [uniformHashLaw_eq]
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  unfold pmfNatMean hashNatLaw
  calc
    ∑ k : Fin (K + 1), ((uniformHashLaw U n m K).map g k).toReal * (k.val : ℝ)
        = ∑ k : Fin (K + 1),
            (∑ h : HashFn U n m K, if k = g h then (uniformHashLaw U n m K h).toReal else 0) *
              (k.val : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Cslib.Probability.PMF.map_apply_toReal]
    _ = ∑ k : Fin (K + 1), ∑ h : HashFn U n m K,
          if k = g h then (uniformHashLaw U n m K h).toReal * (k.val : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ ↦ by split_ifs <;> simp
    _ = ∑ h : HashFn U n m K, ∑ k : Fin (K + 1),
          if k = g h then (uniformHashLaw U n m K h).toReal * (k.val : ℝ) else 0 :=
          Finset.sum_comm
    _ = ∑ h : HashFn U n m K, (uniformHashLaw U n m K h).toReal * ((g h).val : ℝ) := by
          refine Finset.sum_congr rfl fun h _ ↦ by simp
    _ = ∑ h : HashFn U n m K, (Fintype.card (HashFn U n m K) : ℝ)⁻¹ * (f h : ℝ) := by
          refine Finset.sum_congr rfl fun h _ ↦ by rw [hlaw_apply h, hval h]
    _ = hashExpect (fun h ↦ (f h : ℝ)) := by
          rw [hashExpect_eq, ← Finset.mul_sum, div_eq_inv_mul]

/-- Auxiliary ceiling mean bound: when `m ≥ 4`, `b ≥ 2`, `y ∉ Q`, and
`#Q ≤ n / (b * √(1 / m))`, `E[selectorCeiling h Q y] ≤ exp (2 / (3 * b)) - 1`. -/
private theorem expect_selectorCeiling_le_exp {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (hm : 4 ≤ m) (Q : Finset U) (y : U) (hyQ : y ∉ Q)
    {b : ℝ} (hb : 2 ≤ b) (hQ : (Q.card : ℝ) ≤ (n : ℝ) / (b * Real.sqrt (1 / (m : ℝ)))) :
    hashExpect (fun h : HashFn U n m K ↦ (selectorCeiling h Q y : ℝ)) ≤
      Real.exp (2 / (3 * b)) - 1 := by
  have hm2 : 2 ≤ m := by omega
  have hceil := expect_selectorCeiling_le (U := U) (n := n) (m := m) (K := K) hm2 Q y hyQ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hm_ge4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hmm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hb_pos : 0 < b := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 / (m : ℝ)) := Real.sqrt_pos.2 (by positivity)
  set z : ℝ := 1 / ((n : ℝ) * ((m : ℝ) - 1))
  have hz_nn : 0 ≤ z := by positivity
  have h1pz_le : (1 + z) ^ Q.card ≤ Real.exp ((Q.card : ℝ) * z) := by
    have h1 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    calc
      (1 + z) ^ Q.card ≤ (Real.exp z) ^ Q.card := pow_le_pow_left₀ (by linarith) h1 Q.card
      _ = Real.exp ((Q.card : ℝ) * z) := by rw [← Real.exp_nat_mul]
  -- Show `(3 / 2) ≤ √(1 / m) * (m - 1)` from `(m - 4)(4m - 1) ≥ 0`.
  have h32_le : (3 / 2 : ℝ) ≤ Real.sqrt (1 / (m : ℝ)) * ((m : ℝ) - 1) := by
    have hsq_rhs : (Real.sqrt (1 / (m : ℝ)) * ((m : ℝ) - 1)) ^ 2 =
        ((m : ℝ) - 1) ^ 2 / (m : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsq_le : (3 / 2 : ℝ) ^ 2 ≤ (Real.sqrt (1 / (m : ℝ)) * ((m : ℝ) - 1)) ^ 2 := by
      rw [hsq_rhs, le_div_iff₀ hm_pos]
      nlinarith
    nlinarith [mul_pos hsqrt_pos hmm1_pos]
  have harg_le : (Q.card : ℝ) * z ≤ 2 / (3 * b) := by
    have h1 : (Q.card : ℝ) * z ≤ ((n : ℝ) / (b * Real.sqrt (1 / (m : ℝ)))) * z :=
      mul_le_mul_of_nonneg_right hQ hz_nn
    have h2 : ((n : ℝ) / (b * Real.sqrt (1 / (m : ℝ)))) * z =
        1 / (b * (Real.sqrt (1 / (m : ℝ)) * ((m : ℝ) - 1))) := by
      dsimp only [z]
      field_simp [ne_of_gt hn_pos, ne_of_gt hb_pos, ne_of_gt hsqrt_pos, ne_of_gt hmm1_pos]
    have h3 : 1 / (b * (Real.sqrt (1 / (m : ℝ)) * ((m : ℝ) - 1))) ≤ 2 / (3 * b) := by
      rw [div_le_div_iff₀ (mul_pos hb_pos (mul_pos hsqrt_pos hmm1_pos)) (by positivity)]
      nlinarith
    exact h1.trans (h2 ▸ h3)
  have hexp_mono : Real.exp ((Q.card : ℝ) * z) ≤ Real.exp (2 / (3 * b)) :=
    Real.exp_le_exp.2 harg_le
  linarith

/-- **Theorem 4 (`thm:aqfspace`, expected hash-selector entropy bound — predetermined operations):**
For any `m ≥ 4` (`ε = 1 / m ≤ 1 / 4`, i.e. any inverse power of `2` with `ε < 1 / 2`), any
`b ≥ 2`, any query pool `Q` with `#Q ≤ n / (b * √(1 / m))`, any element `y ∉ Q` initialized at
`st.selector y = 0`, and any predetermined operation sequence `ops` (arbitrary repetitions and
interleaved insertions) whose queries all lie in `Q`, the Shannon entropy (expected optimal
arithmetic code length in bits) of `(runOps h st ops).selector y` is at most
`1 / e + b / (b - 1)²`. -/
public theorem thm_aqfspace_entropy_bound {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (hm : 4 ≤ m)
    (st : FilterState U) (ops : List (TafOp U)) (Q : Finset U) (y : U)
    (hyQ : y ∉ Q) (hsel : st.selector y = 0)
    (hQ_ops : ∀ op ∈ ops, ∀ x, op = .query x → x ∈ Q)
    {b : ℝ} (hb : 2 ≤ b) (hQ_card : (Q.card : ℝ) ≤ (n : ℝ) / (b * Real.sqrt (1 / (m : ℝ)))) :
    Cslib.Probability.PMF.entropy
        (hashNatLaw (U := U) (n := n) (m := m) (K := K) fun h ↦ (runOps h st ops).selector y) ≤
      1 / Real.exp 1 + b / (b - 1) ^ 2 := by
  have hle_ceil : ∀ h : HashFn U n m K, (runOps h st ops).selector y ≤ selectorCeiling h Q y :=
    fun h ↦ selector_runOps_le_selectorCeiling h st ops Q y (by omega) hQ_ops
  have hle_K : ∀ h : HashFn U n m K, (runOps h st ops).selector y ≤ K :=
    fun h ↦ (hle_ceil h).trans (selectorCeiling_le h Q y)
  have hmean_le : pmfNatMean
        (hashNatLaw (U := U) (n := n) (m := m) (K := K) fun h ↦ (runOps h st ops).selector y) ≤
      Real.exp (2 / (3 * b)) - 1 := by
    rw [pmfNatMean_hashNatLaw _ hle_K]
    exact (hashExpect_mono fun h ↦ Nat.cast_le.2 (hle_ceil h)).trans
      (expect_selectorCeiling_le_exp hm Q y hyQ hb hQ_card)
  exact (entropy_le_geomEntropy _).trans
    ((geomEntropy_mono (pmfNatMean_nonneg _) hmean_le).trans
      (geomEntropy_exp_two_div_three_le hb))

/-- **Theorem 4 (`thm:aqfspace`, expected hash-selector entropy bound — adaptive adversaries):**
The expected hash-selector space bound `H₂(v(y)) ≤ 1 / e + b / (b - 1)²` also holds against
**arbitrary adaptive adversaries** `adv` issuing any number of steps `t`, provided all queries
chosen by `adv` belong to a pool `Q` of size `#Q ≤ n / (b * √(1 / m))` disjoint from `y`. -/
public theorem thm_aqfspace_entropy_bound_adaptive {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (hm : 4 ≤ m)
    (st : FilterState U) (adv : AdaptiveAdversary U) (Q : Finset U) (t : ℕ) (y : U)
    (hyQ : y ∉ Q) (hsel : st.selector y = 0)
    (hQ_adv : ∀ hist, adv.choose hist ∈ Q)
    {b : ℝ} (hb : 2 ≤ b) (hQ_card : (Q.card : ℝ) ≤ (n : ℝ) / (b * Real.sqrt (1 / (m : ℝ)))) :
    Cslib.Probability.PMF.entropy
        (hashNatLaw (U := U) (n := n) (m := m) (K := K)
          fun h ↦ (runAdaptive h st adv t).1.selector y) ≤
      1 / Real.exp 1 + b / (b - 1) ^ 2 := by
  have hle_ceil : ∀ h : HashFn U n m K,
      (runAdaptive h st adv t).1.selector y ≤ selectorCeiling h Q y :=
    fun h ↦ selector_runAdaptive_le_selectorCeiling h st adv Q t y (by omega) hQ_adv
  have hle_K : ∀ h : HashFn U n m K, (runAdaptive h st adv t).1.selector y ≤ K :=
    fun h ↦ (hle_ceil h).trans (selectorCeiling_le h Q y)
  have hmean_le : pmfNatMean
        (hashNatLaw (U := U) (n := n) (m := m) (K := K)
          fun h ↦ (runAdaptive h st adv t).1.selector y) ≤
      Real.exp (2 / (3 * b)) - 1 := by
    rw [pmfNatMean_hashNatLaw _ hle_K]
    exact (hashExpect_mono fun h ↦ Nat.cast_le.2 (hle_ceil h)).trans
      (expect_selectorCeiling_le_exp hm Q y hyQ hb hQ_card)
  exact (entropy_le_geomEntropy _).trans
    ((geomEntropy_mono (pmfNatMean_nonneg _) hmean_le).trans
      (geomEntropy_exp_two_div_three_le hb))

/-- **Combined non-adaptive Theorem 4 (`thm:aqfspace`, `main.tex:656-661`):**
For any `m ≥ 4` (`ε = 1 / m ≤ 1 / 4`), `b ≥ 2`, initial stored set `S` of size `#S ≤ n`,
query pool `Q` disjoint from `S` with `#Q ≤ n / (b * √(1 / m))`, and any predetermined pure-query
sequence `qs` over `Q` (with arbitrary repetitions) and sufficient selector range `qs.length < K`:
1. every stored element `y ∈ S` has zero false negatives throughout,
2. every query step `i < qs.length` has false-positive probability at most `1 / m`, and
3. every stored element `y ∈ S` has final hash-selector Shannon entropy at most
   `1 / e + b / (b - 1)²` bits. -/
public theorem thm_aqfspace_nonAdaptive {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (hm : 4 ≤ m)
    (S Q : Finset U) (hSn : S.card ≤ n) (hdisj : Disjoint S Q)
    (qs : List U) (hqs : ∀ x ∈ qs, x ∈ Q) (hK : qs.length < K)
    {b : ℝ} (hb : 2 ≤ b) (hQ_card : (Q.card : ℝ) ≤ (n : ℝ) / (b * Real.sqrt (1 / (m : ℝ)))) :
    let st := FilterState.ofSet S
    let ops := qs.map TafOp.query
    (∀ h : HashFn U n m K, ∀ y ∈ S, queryBool h (runOps h st ops) y = true) ∧
    (∀ i, i < qs.length →
      hashProb {h : HashFn U n m K | answerAt h st ops i = true} ≤ 1 / (m : ℝ)) ∧
    (∀ y ∈ S,
      Cslib.Probability.PMF.entropy
          (hashNatLaw (U := U) (n := n) (m := m) (K := K) fun h ↦ (runOps h st ops).selector y) ≤
        1 / Real.exp 1 + b / (b - 1) ^ 2) := by
  intro st ops
  have hQ_ops : ∀ op ∈ ops, ∀ x, op = .query x → x ∈ Q := by
    intro op hop x hox
    rw [List.mem_map] at hop
    obtain ⟨z, hz, hzx⟩ := hop
    exact TafOp.query.inj (hzx.trans hox) ▸ hqs z hz
  have hactive_take : ∀ i, activeAfter st.active (ops.take i) = S := by
    intro i
    have hact : ∀ (l : List U) (A : Finset U), activeAfter A (l.map TafOp.query) = A := by
      intro l
      induction l with
      | nil => intro A; simp
      | cons a rest ih => intro A; simp [ih]
    have htake : ops.take i = (qs.take i).map TafOp.query := by simp [ops, List.map_take]
    rw [htake, hact, FilterState.active_ofSet]
  refine ⟨?_, ?_, ?_⟩
  · intro h y hy
    have hmem : y ∈ (runOps h st ops).active := by
      rw [active_runOps]
      have h1 := hactive_take ops.length
      rw [List.take_length] at h1
      rwa [h1]
    have hsel_lt : (runOps h st ops).selector y < K := by
      have hle := selector_runOps_le h st ops y
      have h0 : st.selector y = 0 := FilterState.selector_ofSet S y
      have hlen : ops.length = qs.length := List.length_map _
      omega
    exact queryBool_eq_true_of_mem h (runOps h st ops) hmem hsel_lt
  · intro i hi
    have hget : ops[i]? = some (.query (qs[i]'hi)) := by
      simp [ops, hi]
    have hx_not : qs[i] ∉ activeAfter st.active (ops.take i) := by
      rw [hactive_take i]
      exact Finset.disjoint_right.1 hdisj (hqs _ (List.getElem_mem hi))
    have hcard : (activeAfter st.active (ops.take i)).card ≤ n := by
      rw [hactive_take i]; exact hSn
    exact nonAdaptive_falsePositive_prob_le st ops i hget hx_not hcard
  · intro y hy
    exact thm_aqfspace_entropy_bound hm st ops Q y (Finset.disjoint_left.1 hdisj hy)
      (FilterState.selector_ofSet S y) hQ_ops hb hQ_card

end Papers.arxiv_2107_02866
