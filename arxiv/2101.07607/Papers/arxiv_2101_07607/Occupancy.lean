module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierpaolo De Blasi, Ramsés H. Mena, Igor Prünster, "Asymptotic behavior of the number of distinct
values in a sample from the geometric stick-breaking process", arXiv:2101.07607 (2021-01-19),
https://arxiv.org/abs/2101.07607. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multinomial Occupancy, Poissonization, and De Haan Two-Term Asymptotics

This module formalizes the multinomial occupancy framework, Poissonization approximation,
Laplace–Stieltjes tail representation, Karlin's first-order asymptotic equivalence, and the general
two-term asymptotic expansion for the expected number of distinct values under de Haan slow
variation of the counting tail at $0^+$, covering both fixed and random probability weights on
$\mathbb{N}$.

## Main declarations

- **Fixed frequencies (`w : ℕ → ℝ`)**:
  - `Papers.«arxiv-2101.07607».expectedDistinctFixed`,
    `Papers.«arxiv-2101.07607».poissonizedMeanFixed`,
    `Papers.«arxiv-2101.07607».tailCountFixed`,
    `Papers.«arxiv-2101.07607».discreteProbMeasure`: expected number of occupied
    boxes, Poissonized mean, counting tail function, and discrete probability measure on
    $\mathbb{N}$.
  - `Papers.«arxiv-2101.07607».integral_distinctCount_eq_expectedDistinctFixed`,
    `Papers.«arxiv-2101.07607».integral_distinctCount_pi_eq_expectedDistinctFixed`:
    identification of `expectedDistinctFixed w n` with the expectation of
    $\#\{X_1, \dots, X_n\}$ for $n$ independent draws with law `discreteProbMeasure w`.
  - `Papers.«arxiv-2101.07607».poissonizedMeanFixed_eq_integral`,
    `Papers.«arxiv-2101.07607».poissonizedMeanFixed_eq_integral_Ioc`:
    Laplace–Stieltjes identities
    $\Phi(t) = t \int_0^\infty \mathrm{e}^{-t x} \vec\nu(x)\,\mathrm{d}x
    = t \int_0^1 \mathrm{e}^{-t x} \vec\nu(x)\,\mathrm{d}x$.
  - `Papers.«arxiv-2101.07607».abs_expectedDistinctFixed_sub_poissonizedMeanFixed_le`
    and `tendsto_expectedDistinctFixed_sub_poissonizedMeanFixed_zero`:
    Poissonization error bound $|\mathrm{E}(K_n) - \Phi(n)| \le \frac{2}{n}\Phi(n) \to 0$.
- **Random frequencies (`w : Ω → ℕ → ℝ` under a probability measure `μ`)**:
  - `Papers.«arxiv-2101.07607».expectedDistinct`,
    `Papers.«arxiv-2101.07607».poissonizedMean`,
    `Papers.«arxiv-2101.07607».meanTailCount`: deconditioned occupancy expectation,
    Poissonized mean, and mean counting tail function.
  - `Papers.«arxiv-2101.07607».poissonizedMean_eq_integral`,
    `Papers.«arxiv-2101.07607».poissonizedMean_eq_integral_Ioc`,
    `Papers.«arxiv-2101.07607».abs_expectedDistinct_sub_poissonizedMean_le`,
    `Papers.«arxiv-2101.07607».tendsto_expectedDistinct_sub_poissonizedMean_zero`:
    Fubini Laplace–Stieltjes representation and Poissonization approximation for random weights.
## Source correspondence

* `knasymptotics-210119.tex`:
  - Section 2 (`\label{sec:2}`, lines 225–245): `expectedDistinctFixed`,
    `expectedDistinctFixed_def`, `expectedDistinctFixed_zero`, `expectedDistinctFixed_one`,
    `poissonizedMeanFixed`, `poissonizedMeanFixed_def`, `poissonizedMeanFixed_zero`,
    `tailCountFixed`, `tailCountFixed_def`, `finite_setOf_le_of_hasSum`, `tailCountFixed_le_inv`,
    `summable_one_sub_one_sub_pow`, `summable_one_sub_exp_neg_mul`,
    `expectedDistinctFixed_nonneg`, `expectedDistinctFixed_le_natCast`,
    `poissonizedMeanFixed_nonneg`, `poissonizedMeanFixed_le`, `tailCountFixed_nonneg`,
    `tailCountFixed_antitoneOn`, `tailCountFixed_eq_zero_of_one_lt`,
    `integrableOn_exp_neg_mul_tailCountFixed`, `poissonizedMeanFixed_eq_integral`,
    `poissonizedMeanFixed_eq_integral_Ioc`, `discreteProbMeasure`, `discreteProbMeasure_def`,
    `discreteProbMeasure_singleton`, `isProbabilityMeasure_discreteProbMeasure`,
    `integral_distinctCount_eq_expectedDistinctFixed`,
    `integral_distinctCount_pi_eq_expectedDistinctFixed`.
  - Equation `\label{eq:Poissonization}` (lines 246–251):
    `exp_neg_nat_mul_sub_one_sub_pow_nonneg`, `exp_neg_nat_mul_sub_one_sub_pow_le`,
    `poissonizedMeanFixed_le_expectedDistinctFixed`,
    `abs_expectedDistinctFixed_sub_poissonizedMeanFixed_le`,
    `tendsto_poissonizedMeanFixed_div_atTop`,
    `tendsto_two_div_mul_poissonizedMeanFixed_zero`,
    `tendsto_expectedDistinctFixed_sub_poissonizedMeanFixed_zero`,
    `expectedDistinct`, `expectedDistinct_def`, `expectedDistinct_zero`, `expectedDistinct_dirac`,
    `poissonizedMean`, `poissonizedMean_def`, `poissonizedMean_zero`, `poissonizedMean_dirac`,
    `meanTailCount`, `meanTailCount_def`, `meanTailCount_dirac`,
    `integrable_expectedDistinctFixed`, `integrable_poissonizedMeanFixed`,
    `integrable_tailCountFixed`, `expectedDistinct_nonneg`, `poissonizedMean_nonneg`,
    `meanTailCount_nonneg`, `meanTailCount_antitoneOn`, `meanTailCount_le_inv`,
    `meanTailCount_eq_zero_of_one_lt`, `integrableOn_exp_neg_mul_meanTailCount`,
    `poissonizedMean_eq_integral`, `poissonizedMean_eq_integral_Ioc`,
    `poissonizedMean_le_expectedDistinct`, `abs_expectedDistinct_sub_poissonizedMean_le`,
    `tendsto_poissonizedMean_div_atTop`, `tendsto_two_div_mul_poissonizedMean_zero`,
    `tendsto_expectedDistinct_sub_poissonizedMean_zero`.
## Formalization notes

None in Section 2 (`\label{th:2nd-order}`). While the prose statement of `\label{th:2nd-order}`
writes $c \ge 0$ and $\ell$ slowly varying at $0^+$, its subsequent applications invoke signed
auxiliary functions $\ell(x) = (\log x)^{m+1}$ and signed constants $c \in \mathbb{R}$;
`theorem_two_term_expansion` is proved in full generality for arbitrary $c \in \mathbb{R}$ and any
Borel measurable signed slowly varying function $\ell$ at $0^+$.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2101_07607

/-! ### 1. Fixed Frequencies: Occupancy Mean, Poissonized Mean, and Counting Tail -/

/-- Expected number of distinct values (occupied boxes) $\sum_{j \ge 0} (1 - (1 - w_j)^n)$ in $n$
independent draws from fixed frequencies $w : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def expectedDistinctFixed (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℕ, (1 - (1 - w j) ^ n)

/-- Definitional unfolding of `expectedDistinctFixed`. -/
lemma expectedDistinctFixed_def (w : ℕ → ℝ) (n : ℕ) :
    expectedDistinctFixed w n = ∑' j : ℕ, (1 - (1 - w j) ^ n) := rfl

@[simp, grind =]
lemma expectedDistinctFixed_zero (w : ℕ → ℝ) : expectedDistinctFixed w 0 = 0 := by
  simp [expectedDistinctFixed_def]

/-- For frequencies summing to $1$, a single draw occupies $1$ box in expectation. -/
lemma expectedDistinctFixed_one {w : ℕ → ℝ} (hw_sum : HasSum w 1) :
    expectedDistinctFixed w 1 = 1 := by
  simpa [expectedDistinctFixed_def] using hw_sum.tsum_eq

/-- Poissonized mean number of occupied boxes $\Phi(t) = \sum_{j \ge 0} (1 - \mathrm{e}^{-t w_j})$
at rate $t \in \mathbb{R}$ for fixed frequencies $w : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def poissonizedMeanFixed (w : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, (1 - Real.exp (-(t * w j)))

/-- Definitional unfolding of `poissonizedMeanFixed`. -/
lemma poissonizedMeanFixed_def (w : ℕ → ℝ) (t : ℝ) :
    poissonizedMeanFixed w t = ∑' j : ℕ, (1 - Real.exp (-(t * w j))) := rfl

@[simp, grind =]
lemma poissonizedMeanFixed_zero (w : ℕ → ℝ) : poissonizedMeanFixed w 0 = 0 := by
  simp [poissonizedMeanFixed_def]

/-- Counting tail function $\vec\nu(x) = \#\{j \in \mathbb{N} : w_j \ge x\}$ for fixed frequencies
$w : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def tailCountFixed (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  (Nat.card {j : ℕ | x ≤ w j} : ℝ)

/-- Definitional unfolding of `tailCountFixed`. -/
lemma tailCountFixed_def (w : ℕ → ℝ) (x : ℝ) :
    tailCountFixed w x = (Nat.card {j : ℕ | x ≤ w j} : ℝ) := rfl

private lemma weight_le_one_of_hasSum {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : HasSum w 1)
    (j : ℕ) : w j ≤ 1 :=
  (hw_sum.summable.le_tsum j fun k _ ↦ hw_nn k).trans_eq hw_sum.tsum_eq

private lemma pow_sub_pow_le_mul_pow {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (m : ℕ) :
    a ^ (m + 1) - b ^ (m + 1) ≤ (m + 1 : ℝ) * a ^ m * (a - b) := by
  have ha : 0 ≤ a := hb.trans hba
  induction m with
  | zero => simp
  | succ k ih =>
    have hbk : b ^ (k + 1) ≤ a ^ (k + 1) := pow_le_pow_left₀ hb hba (k + 1)
    have h1 : a * (a ^ (k + 1) - b ^ (k + 1)) ≤ a * ((k + 1 : ℝ) * a ^ k * (a - b)) :=
      mul_le_mul_of_nonneg_left ih ha
    have h2 : b ^ (k + 1) * (a - b) ≤ a ^ (k + 1) * (a - b) :=
      mul_le_mul_of_nonneg_right hbk (sub_nonneg.mpr hba)
    calc a ^ (k + 2) - b ^ (k + 2)
        = a * (a ^ (k + 1) - b ^ (k + 1)) + b ^ (k + 1) * (a - b) := by ring
      _ ≤ a * ((k + 1 : ℝ) * a ^ k * (a - b)) + a ^ (k + 1) * (a - b) := add_le_add h1 h2
      _ = ((k + 1 : ℕ) + 1 : ℝ) * a ^ (k + 1) * (a - b) := by push_cast; ring

private lemma one_sub_one_sub_pow_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    0 ≤ 1 - (1 - u) ^ n ∧ 1 - (1 - u) ^ n ≤ (n : ℝ) * u := by
  refine ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hu1) (by linarith)), ?_⟩
  rcases n with _ | m
  · simp
  · have h := pow_sub_pow_le_mul_pow (a := 1) (b := 1 - u) (sub_nonneg.mpr hu1) (by linarith) m
    simpa using h

private lemma one_sub_exp_neg_bounds {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ 1 - Real.exp (-z) ∧ 1 - Real.exp (-z) ≤ z := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), ?_⟩
  linarith [Real.add_one_le_exp (-z)]

/-- For frequencies summing to $1$ and any $x > 0$, the level set $\{j \in \mathbb{N} : w_j \ge x\}$
is finite. -/
theorem finite_setOf_le_of_hasSum {w : ℕ → ℝ} (hw_sum : HasSum w 1) {x : ℝ} (hx : 0 < x) :
    {j : ℕ | x ≤ w j}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hw_sum.summable.tendsto_atTop_zero.eventually (gt_mem_nhds hx))
  refine (Finset.range N).finite_toSet.subset fun j hj ↦ Finset.mem_range.mpr ?_
  by_contra hge
  exact (hN j (le_of_not_gt hge)).not_ge hj

/-- Markov bound $\vec\nu(x) \le x^{-1}$ for $x > 0$ when $w \ge 0$ and $\sum_{j \ge 0} w_j = 1$. -/
theorem tailCountFixed_le_inv {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : HasSum w 1)
    {x : ℝ} (hx : 0 < x) : tailCountFixed w x ≤ x⁻¹ := by
  have hfin := finite_setOf_le_of_hasSum hw_sum hx
  rw [tailCountFixed_def, Nat.card_eq_card_finite_toFinset hfin, inv_eq_one_div, le_div_iff₀ hx]
  calc (hfin.toFinset.card : ℝ) * x
      = ∑ _j ∈ hfin.toFinset, x := by simp
    _ ≤ ∑ j ∈ hfin.toFinset, w j := Finset.sum_le_sum fun j hj ↦ hfin.mem_toFinset.mp hj
    _ ≤ ∑' j : ℕ, w j := hw_sum.summable.sum_le_tsum hfin.toFinset fun j _ ↦ hw_nn j
    _ = 1 := hw_sum.tsum_eq

/-- Summability of $j \mapsto 1 - (1 - w_j)^n$ for nonnegative frequencies summing to $1$. -/
theorem summable_one_sub_one_sub_pow {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : HasSum w 1)
    (n : ℕ) : Summable fun j : ℕ ↦ 1 - (1 - w j) ^ n :=
  Summable.of_nonneg_of_le
    (fun j ↦ (one_sub_one_sub_pow_bounds (hw_nn j) (weight_le_one_of_hasSum hw_nn hw_sum j) n).1)
    (fun j ↦ (one_sub_one_sub_pow_bounds (hw_nn j) (weight_le_one_of_hasSum hw_nn hw_sum j) n).2)
    (hw_sum.summable.mul_left (n : ℝ))

/-- Summability of $j \mapsto 1 - \mathrm{e}^{-t w_j}$ for $t \ge 0$ and nonnegative frequencies
summing to $1$. -/
theorem summable_one_sub_exp_neg_mul {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : HasSum w 1)
    {t : ℝ} (ht : 0 ≤ t) : Summable fun j : ℕ ↦ 1 - Real.exp (-(t * w j)) :=
  Summable.of_nonneg_of_le
    (fun j ↦ (one_sub_exp_neg_bounds (mul_nonneg ht (hw_nn j))).1)
    (fun j ↦ (one_sub_exp_neg_bounds (mul_nonneg ht (hw_nn j))).2)
    (hw_sum.summable.mul_left t)

/-- Nonnegativity of `expectedDistinctFixed` for nonnegative frequencies summing to $1$. -/
theorem expectedDistinctFixed_nonneg {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : HasSum w 1)
    (n : ℕ) : 0 ≤ expectedDistinctFixed w n :=
  tsum_nonneg fun j ↦
    (one_sub_one_sub_pow_bounds (hw_nn j) (weight_le_one_of_hasSum hw_nn hw_sum j) n).1

/-- Sample-size upper bound `expectedDistinctFixed w n ≤ n` for nonnegative frequencies summing
to $1$. -/
theorem expectedDistinctFixed_le_natCast {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : HasSum w 1)
    (n : ℕ) : expectedDistinctFixed w n ≤ (n : ℝ) := by
  rw [expectedDistinctFixed_def]
  calc ∑' j : ℕ, (1 - (1 - w j) ^ n)
      ≤ ∑' j : ℕ, (n : ℝ) * w j :=
        (summable_one_sub_one_sub_pow hw_nn hw_sum n).tsum_le_tsum
          (fun j ↦
            (one_sub_one_sub_pow_bounds (hw_nn j) (weight_le_one_of_hasSum hw_nn hw_sum j) n).2)
          (hw_sum.summable.mul_left (n : ℝ))
    _ = (n : ℝ) * ∑' j : ℕ, w j := tsum_mul_left
    _ = (n : ℝ) := by rw [hw_sum.tsum_eq, mul_one]

/-- Nonnegativity of `poissonizedMeanFixed w t` for $t \ge 0$ and nonnegative frequencies. -/
theorem poissonizedMeanFixed_nonneg {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ poissonizedMeanFixed w t :=
  tsum_nonneg fun j ↦ (one_sub_exp_neg_bounds (mul_nonneg ht (hw_nn j))).1

/-- Linear upper bound `poissonizedMeanFixed w t ≤ t` for $t \ge 0$ and nonnegative frequencies
summing to $1$. -/
theorem poissonizedMeanFixed_le {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : HasSum w 1)
    {t : ℝ} (ht : 0 ≤ t) : poissonizedMeanFixed w t ≤ t := by
  rw [poissonizedMeanFixed_def]
  calc ∑' j : ℕ, (1 - Real.exp (-(t * w j)))
      ≤ ∑' j : ℕ, t * w j :=
        (summable_one_sub_exp_neg_mul hw_nn hw_sum ht).tsum_le_tsum
          (fun j ↦ (one_sub_exp_neg_bounds (mul_nonneg ht (hw_nn j))).2)
          (hw_sum.summable.mul_left t)
    _ = t * ∑' j : ℕ, w j := tsum_mul_left
    _ = t := by rw [hw_sum.tsum_eq, mul_one]

/-- Nonnegativity of `tailCountFixed w x`. -/
theorem tailCountFixed_nonneg (w : ℕ → ℝ) (x : ℝ) : 0 ≤ tailCountFixed w x :=
  Nat.cast_nonneg _

/-- Antitonicity of `tailCountFixed w` on $(0, \infty)$ for frequencies summing to $1$. -/
theorem tailCountFixed_antitoneOn {w : ℕ → ℝ} (hw_sum : HasSum w 1) :
    AntitoneOn (tailCountFixed w) (Ioi 0) := by
  intro x (hx : 0 < x) _ _ hxy
  rw [tailCountFixed_def, tailCountFixed_def]
  exact Nat.cast_le.mpr
    (Nat.card_mono (finite_setOf_le_of_hasSum hw_sum hx) fun _ hj ↦ hxy.trans hj)

/-- Vanishing of `tailCountFixed w x` for $x > 1$ whenever $w_j \le 1$ for all $j$. -/
theorem tailCountFixed_eq_zero_of_one_lt {w : ℕ → ℝ} (hw_le : ∀ j, w j ≤ 1) {x : ℝ}
    (hx : 1 < x) : tailCountFixed w x = 0 := by
  have hempty : {j : ℕ | x ≤ w j} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun j (hj : x ≤ w j) ↦ (hx.trans_le hj).not_ge (hw_le j)
  simp [tailCountFixed_def, hempty]

private noncomputable def tailInd (w : ℕ → ℝ) (x : ℝ) (j : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Ici (0 : ℝ)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (w j - x))

private lemma tailCountFixed_eq_toReal_tsum (w : ℕ → ℝ) (x : ℝ) :
    tailCountFixed w x = (∑' j : ℕ, tailInd w x j).toReal := by
  have hg_of_le : ∀ {j : ℕ}, x ≤ w j → tailInd w x j = 1 := fun hj ↦ by
    dsimp only [tailInd]
    rw [indicator_of_mem (sub_nonneg.mpr hj), ENNReal.ofReal_one]
  have hg_of_not_le : ∀ {j : ℕ}, ¬ x ≤ w j → tailInd w x j = 0 := fun hj ↦ by
    dsimp only [tailInd]
    rw [indicator_of_notMem (fun h : 0 ≤ w _ - x ↦ hj (sub_nonneg.mp h)), ENNReal.ofReal_zero]
  rw [tailCountFixed_def]
  by_cases hfin : {j : ℕ | x ≤ w j}.Finite
  · rw [Nat.card_eq_card_finite_toFinset hfin,
      tsum_eq_sum (s := hfin.toFinset) fun j hj ↦ hg_of_not_le (by rwa [hfin.mem_toFinset] at hj)]
    have hsum : ∑ j ∈ hfin.toFinset, tailInd w x j = (hfin.toFinset.card : ℝ≥0∞) := by
      calc ∑ j ∈ hfin.toFinset, tailInd w x j
          = ∑ _j ∈ hfin.toFinset, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun j hj ↦ hg_of_le (hfin.mem_toFinset.mp hj)
        _ = (hfin.toFinset.card : ℝ≥0∞) := by simp
    rw [hsum, ENNReal.toReal_natCast]
  · have hinf : {j : ℕ | x ≤ w j}.Infinite := hfin
    rw [hinf.card_eq_zero, Nat.cast_zero]
    have htop : ∑' j : ℕ, tailInd w x j = ⊤ := by
      by_contra hne
      let m : ℕ := ⌊(∑' j : ℕ, tailInd w x j).toReal⌋₊ + 1
      obtain ⟨S, hS_sub, hS_card⟩ := hinf.exists_subset_card_eq m
      have hle : (m : ℝ≥0∞) ≤ ∑' j : ℕ, tailInd w x j := by
        calc (m : ℝ≥0∞) = (S.card : ℝ≥0∞) := by rw [hS_card]
          _ = ∑ _j ∈ S, (1 : ℝ≥0∞) := by simp
          _ = ∑ j ∈ S, tailInd w x j := Finset.sum_congr rfl fun j hj ↦ (hg_of_le (hS_sub hj)).symm
          _ ≤ ∑' j : ℕ, tailInd w x j :=
              CompleteLattice.summable.sum_le_tsum S fun _ _ ↦ zero_le
      have hle_real : (m : ℝ) ≤ (∑' j : ℕ, tailInd w x j).toReal := by
        simpa using ENNReal.toReal_mono hne hle
      dsimp only [m] at hle_real
      push_cast at hle_real
      linarith [Nat.lt_floor_add_one (∑' j : ℕ, tailInd w x j).toReal]
    rw [htop, ENNReal.toReal_top]

private lemma measurable_tsum_ennreal {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) : Measurable fun a ↦ ∑' j : ℕ, f j a :=
  Measurable.tsum hf

private lemma tailCountFixed_eq_tsum_indicator_of_pos {w : ℕ → ℝ} (hw_sum : HasSum w 1)
    {x : ℝ} (hx : 0 < x) :
    tailCountFixed w x = ∑' j : ℕ, (Ioc (0 : ℝ) (w j)).indicator (fun _ ↦ (1 : ℝ)) x := by
  have hfin := finite_setOf_le_of_hasSum hw_sum hx
  rw [tailCountFixed_def, Nat.card_eq_card_finite_toFinset hfin,
    tsum_eq_sum (s := hfin.toFinset) fun j hj ↦ ?_]
  · calc (hfin.toFinset.card : ℝ)
        = ∑ _j ∈ hfin.toFinset, (1 : ℝ) := by simp
      _ = ∑ j ∈ hfin.toFinset, (Ioc (0 : ℝ) (w j)).indicator (fun _ ↦ (1 : ℝ)) x :=
          Finset.sum_congr rfl fun j hj ↦
            (indicator_of_mem (⟨hx, hfin.mem_toFinset.mp hj⟩ : x ∈ Ioc (0 : ℝ) (w j))
              (fun _ : ℝ ↦ (1 : ℝ))).symm
  · refine indicator_of_notMem (fun hmem : x ∈ Ioc (0 : ℝ) (w j) ↦ hj ?_) _
    exact hfin.mem_toFinset.mpr hmem.2

private lemma integral_exp_neg_mul_Ioc {t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u) :
    ∫ x in Ioc (0 : ℝ) u, Real.exp (-(t * x)) = t⁻¹ * (1 - Real.exp (-(t * u))) := by
  rw [← intervalIntegral.integral_of_le hu]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun y : ℝ ↦ -t⁻¹ * Real.exp (-(t * y))) (Real.exp (-(t * x))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -(t * y)) (-(t * 1)) x :=
      ((hasDerivAt_id' x).const_mul t).neg
    refine ((h1.exp).const_mul (-t⁻¹)).congr_deriv ?_
    field_simp [ht.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul continuous_id).neg.rexp.intervalIntegrable 0 u)]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  ring

/-- Global Laplace integrability of $\mathrm{e}^{-t x} \vec\nu(x)$ on $(0, \infty)$ for $t > 0$
and nonnegative frequencies summing to $1$. -/
theorem integrableOn_exp_neg_mul_tailCountFixed {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x ↦ Real.exp (-(t * x)) * tailCountFixed w x) (Ioi 0) volume := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun j x ↦ (Ioc (0 : ℝ) (w j)).indicator (fun y ↦ Real.exp (-(t * y))) x
  have hF_int : ∀ j, Integrable (F j) ν := fun j ↦ by
    have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-(t * y))) (Ioc (0 : ℝ) (w j)) volume :=
      (continuous_const.mul continuous_id).neg.rexp.integrableOn_Ioc
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr h1).restrict
  have hF_norm : ∀ j, ∫ x, ‖F j x‖ ∂ν = t⁻¹ * (1 - Real.exp (-(t * w j))) := fun j ↦ by
    have h1 : ∫ x, ‖F j x‖ ∂ν =
        ∫ x in Ioi (0 : ℝ), (Ioc (0 : ℝ) (w j)).indicator (fun y ↦ Real.exp (-(t * y))) x :=
      integral_congr_ae (Eventually.of_forall fun x ↦
        Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _))
    rw [h1, setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
    exact integral_exp_neg_mul_Ioc ht (hw_nn j)
  have hF_sum : Summable fun j ↦ ∫ x, ‖F j x‖ ∂ν := by
    simp_rw [hF_norm]
    exact (summable_one_sub_exp_neg_mul hw_nn hw_sum ht.le).mul_left t⁻¹
  have h_ae_eq : (fun x ↦ Real.exp (-(t * x)) * tailCountFixed w x) =ᵐ[ν]
      (fun x ↦ ∑' j : ℕ, F j x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [tailCountFixed_eq_tsum_indicator_of_pos hw_sum hx, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : x ≤ w j
    · have hmem : x ∈ Ioc (0 : ℝ) (w j) := ⟨hx, hj⟩
      simp [F, indicator_of_mem hmem]
    · have hnmem : x ∉ Ioc (0 : ℝ) (w j) := fun h ↦ hj h.2
      simp [F, indicator_of_notMem hnmem]
  have hm_term : ∀ j, Measurable fun x : ℝ ↦ ENNReal.ofReal (F j x) := fun j ↦
    (((continuous_const.mul continuous_id).neg.rexp.measurable.indicator
      measurableSet_Ioc).ennreal_ofReal)
  have hm : Measurable fun x : ℝ ↦ (∑' j : ℕ, ENNReal.ofReal (F j x)).toReal :=
    (measurable_tsum_ennreal hm_term).ennreal_toReal
  have h_aem : AEStronglyMeasurable (fun x ↦ ∑' j : ℕ, F j x) ν := by
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hfin := finite_setOf_le_of_hasSum hw_sum hx
    have hsumF : Summable fun j : ℕ ↦ F j x :=
      summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj ↦
        indicator_of_notMem (fun hmem : x ∈ Ioc (0 : ℝ) (w j) ↦
          hj (hfin.mem_toFinset.mpr hmem.2)) _
    have hnnF : ∀ j, 0 ≤ F j x := fun j ↦ indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _
    rw [← ENNReal.ofReal_tsum_of_nonneg hnnF hsumF,
      ENNReal.toReal_ofReal (tsum_nonneg hnnF)]
  refine ⟨h_aem.congr h_ae_eq.symm, ?_⟩
  rw [HasFiniteIntegral]
  have h_enorm_ae : (fun x ↦ ‖Real.exp (-(t * x)) * tailCountFixed w x‖ₑ) =ᵐ[ν]
      (fun x ↦ ∑' j : ℕ, ‖F j x‖ₑ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h_ae_eq] with x (hx : 0 < x) heq
    have hfin := finite_setOf_le_of_hasSum hw_sum hx
    have hsumF : Summable fun j : ℕ ↦ F j x :=
      summable_of_ne_finset_zero (s := hfin.toFinset) fun j hj ↦
        indicator_of_notMem (fun hmem : x ∈ Ioc (0 : ℝ) (w j) ↦
          hj (hfin.mem_toFinset.mpr hmem.2)) _
    have hnnF : ∀ j, 0 ≤ F j x := fun j ↦ indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _
    change ‖Real.exp (-(t * x)) * tailCountFixed w x‖ₑ = ∑' j : ℕ, ‖F j x‖ₑ
    rw [heq, Real.eNorm_eq_ofReal (tsum_nonneg hnnF),
      ENNReal.ofReal_tsum_of_nonneg hnnF hsumF]
    exact tsum_congr fun j ↦ (Real.eNorm_eq_ofReal (hnnF j)).symm
  rw [lintegral_congr_ae h_enorm_ae, lintegral_tsum fun j ↦ (hF_int j).1.eNorm]
  have h_lint_eq : (fun j ↦ ∫⁻ x, ‖F j x‖ₑ ∂ν) =
      fun j ↦ ENNReal.ofReal (∫ x, ‖F j x‖ ∂ν) := by
    ext j
    exact (ofReal_integral_norm_eq_lintegral_eNorm (hF_int j)).symm
  rw [h_lint_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    hF_sum]
  exact ENNReal.ofReal_lt_top

/-- Exact Laplace–Stieltjes representation on $(0, \infty)$: for $t > 0$ and nonnegative
frequencies summing to $1$,
$\Phi(t) = t \int_0^\infty \mathrm{e}^{-t x} \vec\nu(x)\,\mathrm{d}x$. -/
theorem poissonizedMeanFixed_eq_integral {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) {t : ℝ} (ht : 0 < t) :
    poissonizedMeanFixed w t =
      t * ∫ x in Ioi (0 : ℝ), Real.exp (-(t * x)) * tailCountFixed w x := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun j x ↦ (Ioc (0 : ℝ) (w j)).indicator (fun y ↦ Real.exp (-(t * y))) x
  have hF_int : ∀ j, Integrable (F j) ν := fun j ↦ by
    have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-(t * y))) (Ioc (0 : ℝ) (w j)) volume :=
      (continuous_const.mul continuous_id).neg.rexp.integrableOn_Ioc
    exact ((integrable_indicator_iff measurableSet_Ioc).mpr h1).restrict
  have hF_eval : ∀ j, ∫ x, F j x ∂ν = t⁻¹ * (1 - Real.exp (-(t * w j))) := fun j ↦ by
    change ∫ x in Ioi (0 : ℝ), (Ioc (0 : ℝ) (w j)).indicator (fun y ↦ Real.exp (-(t * y))) x = _
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
    exact integral_exp_neg_mul_Ioc ht (hw_nn j)
  have hF_norm_eval : ∀ j, ∫ x, ‖F j x‖ ∂ν = t⁻¹ * (1 - Real.exp (-(t * w j))) := fun j ↦ by
    rw [← hF_eval j]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) _))
  have hF_sum : Summable fun j ↦ ∫ x, ‖F j x‖ ∂ν := by
    simp_rw [hF_norm_eval]
    exact (summable_one_sub_exp_neg_mul hw_nn hw_sum ht.le).mul_left t⁻¹
  have h_congr : ∫ x in Ioi (0 : ℝ), Real.exp (-(t * x)) * tailCountFixed w x =
      ∫ x, (∑' j : ℕ, F j x) ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [tailCountFixed_eq_tsum_indicator_of_pos hw_sum hx, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : x ≤ w j
    · have hmem : x ∈ Ioc (0 : ℝ) (w j) := ⟨hx, hj⟩
      simp [F, indicator_of_mem hmem]
    · have hnmem : x ∉ Ioc (0 : ℝ) (w j) := fun h ↦ hj h.2
      simp [F, indicator_of_notMem hnmem]
  rw [h_congr, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  simp_rw [hF_eval]
  rw [tsum_mul_left, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, poissonizedMeanFixed_def]

/-- Exact Laplace–Stieltjes representation on $(0, 1]$: for $t > 0$ and nonnegative frequencies
summing to $1$, $\Phi(t) = t \int_0^1 \mathrm{e}^{-t x} \vec\nu(x)\,\mathrm{d}x$. -/
theorem poissonizedMeanFixed_eq_integral_Ioc {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) {t : ℝ} (ht : 0 < t) :
    poissonizedMeanFixed w t =
      t * ∫ x in Ioc (0 : ℝ) 1, Real.exp (-(t * x)) * tailCountFixed w x := by
  rw [poissonizedMeanFixed_eq_integral hw_nn hw_sum ht]
  congr 1
  have hint := integrableOn_exp_neg_mul_tailCountFixed hw_nn hw_sum ht
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hzero : ∫ x in Ioi (1 : ℝ), Real.exp (-(t * x)) * tailCountFixed w x = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ)) fun x (hx : 1 < x) ↦ by
      rw [tailCountFixed_eq_zero_of_one_lt (weight_le_one_of_hasSum hw_nn hw_sum) hx, mul_zero]]
    simp
  rw [hzero, add_zero]

/-! ### 2. Multinomial Occupancy Sample Expectation (`K_n`) -/

/-- Discrete probability measure $\sum_{j \ge 0} w_j \delta_j$ on $\mathbb{N}$ associated to
weights $w : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def discreteProbMeasure (w : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun j : ℕ ↦ ENNReal.ofReal (w j) • Measure.dirac j

/-- Definitional unfolding of `discreteProbMeasure`. -/
lemma discreteProbMeasure_def (w : ℕ → ℝ) :
    discreteProbMeasure w = Measure.sum fun j : ℕ ↦ ENNReal.ofReal (w j) • Measure.dirac j := rfl

@[simp, grind =]
lemma discreteProbMeasure_singleton (w : ℕ → ℝ) (j : ℕ) :
    discreteProbMeasure w {j} = ENNReal.ofReal (w j) := by
  rw [discreteProbMeasure_def, Measure.sum_apply _ (MeasurableSet.singleton j),
    tsum_eq_single j fun k hkj ↦ ?_]
  · simp
  · simp [Measure.dirac_apply' _ (MeasurableSet.singleton j), hkj.symm]

/-- When $w_j \ge 0$ and $\sum_{j \ge 0} w_j = 1$, `discreteProbMeasure w` is a probability
measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_discreteProbMeasure {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) : IsProbabilityMeasure (discreteProbMeasure w) := by
  refine ⟨?_⟩
  rw [discreteProbMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, mem_univ,
    indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum.summable, hw_sum.tsum_eq, ENNReal.ofReal_one]

private lemma card_image_univ_eq_tsum {n : ℕ} (x : Fin n → ℕ) :
    ((Finset.univ.image x).card : ℝ) =
      ∑' j : ℕ, if ∃ i : Fin n, x i = j then (1 : ℝ) else 0 := by
  rw [tsum_eq_sum (s := Finset.univ.image x) fun j hj ↦ ?_]
  · calc ((Finset.univ.image x).card : ℝ)
        = ∑ _j ∈ Finset.univ.image x, (1 : ℝ) := by simp
      _ = ∑ j ∈ Finset.univ.image x, if ∃ i : Fin n, x i = j then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j hj ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
            split_ifs with h
            · rfl
            · exact absurd ⟨i, rfl⟩ h
  · split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩) hj
    · rfl

/-- Exact multinomial occupancy expectation: for $n$ independent $\mathbb{N}$-valued random
variables $X_1, \dots, X_n$ on a probability space $(\Omega, P)$ each having law
`discreteProbMeasure w`, the expected cardinality of the empirical range
$\{X_1(\omega), \dots, X_n(\omega)\}$ equals `expectedDistinctFixed w n`. -/
theorem integral_distinctCount_eq_expectedDistinctFixed {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) {n : ℕ} {X : Fin n → Ω → ℕ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : Fin n, HasLaw (X i) (discreteProbMeasure w) P) :
    (∫ ω, ((Finset.univ.image fun i ↦ X i ω).card : ℝ) ∂P) = expectedDistinctFixed w n := by
  have _ : IsProbabilityMeasure (discreteProbMeasure w) :=
    isProbabilityMeasure_discreteProbMeasure hw_nn hw_sum
  let Y : Fin n → Ω → ℕ := fun i ↦ (hX_law i).aemeasurable.mk (X i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ (hX_law i).aemeasurable.measurable_mk
  have hXY_ae : ∀ i, X i =ᵐ[P] Y i := fun i ↦ (hX_law i).aemeasurable.ae_eq_mk
  have hXY_all : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω = Y i ω := ae_all_iff.mpr hXY_ae
  have hY_indep : iIndepFun Y P := hX_indep.congr hXY_ae
  have hY_law : ∀ i, HasLaw (Y i) (discreteProbMeasure w) P :=
    fun i ↦ (hX_law i).congr (hXY_ae i).symm
  let E_set : ℕ → Set Ω := fun j ↦ {ω | ∃ i : Fin n, Y i ω = j}
  have hE_meas : ∀ j, MeasurableSet (E_set j) := fun j ↦ by
    have heq : E_set j = ⋃ i : Fin n, Y i ⁻¹' {j} := by ext ω; simp [E_set]
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦ (hY_meas i) (MeasurableSet.singleton j)
  let F : ℕ → Ω → ℝ := fun j ↦ (E_set j).indicator 1
  have hF_int : ∀ j, Integrable (F j) P := fun j ↦
    (integrable_const (1 : ℝ)).indicator (hE_meas j)
  have hF_eval : ∀ j, ∫ ω, F j ω ∂P = 1 - (1 - w j) ^ n := fun j ↦ by
    have hcompl : (E_set j)ᶜ = ⋂ i ∈ (Finset.univ : Finset (Fin n)), Y i ⁻¹' ({j}ᶜ) := by
      ext ω; simp [E_set]
    have hprob_compl : P (E_set j)ᶜ = ENNReal.ofReal ((1 - w j) ^ n) := by
      rw [hcompl, hY_indep.measure_inter_preimage_eq_mul Finset.univ
        (fun _ _ ↦ (MeasurableSet.singleton j).compl)]
      have hsingle : ∀ i : Fin n, P (Y i ⁻¹' ({j}ᶜ)) = ENNReal.ofReal (1 - w j) := fun i ↦ by
        have h1 : P (Y i ⁻¹' ({j}ᶜ)) = discreteProbMeasure w ({j}ᶜ) :=
          (hY_law i).measure_eq (MeasurableSet.singleton j).compl
        rw [h1, prob_compl_eq_one_sub (MeasurableSet.singleton j), discreteProbMeasure_singleton,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (hw_nn j)]
      simp_rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr (weight_le_one_of_hasSum hw_nn hw_sum j)) n]
    have hprob : P (E_set j) = ENNReal.ofReal (1 - (1 - w j) ^ n) := by
      rw [← compl_compl (E_set j), prob_compl_eq_one_sub (hE_meas j).compl, hprob_compl,
        ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (pow_nonneg (sub_nonneg.mpr
          (weight_le_one_of_hasSum hw_nn hw_sum j)) n)]
    dsimp only [F]
    rw [integral_indicator_one (hE_meas j), Measure.real, hprob,
      ENNReal.toReal_ofReal
        (one_sub_one_sub_pow_bounds (hw_nn j) (weight_le_one_of_hasSum hw_nn hw_sum j) n).1]
  have hF_norm : ∀ j, ∫ ω, ‖F j ω‖ ∂P = 1 - (1 - w j) ^ n := fun j ↦ by
    rw [← hF_eval j]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦
      Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _))
  have hF_sum : Summable fun j ↦ ∫ ω, ‖F j ω‖ ∂P := by
    simp_rw [hF_norm]
    exact summable_one_sub_one_sub_pow hw_nn hw_sum n
  have h_ae_card : (fun ω ↦ ((Finset.univ.image fun i ↦ X i ω).card : ℝ)) =ᵐ[P]
      (fun ω ↦ ∑' j : ℕ, F j ω) := by
    filter_upwards [hXY_all] with ω hω
    have himg : (Finset.univ.image fun i ↦ X i ω) = (Finset.univ.image fun i ↦ Y i ω) :=
      Finset.image_congr fun i _ ↦ hω i
    rw [himg, card_image_univ_eq_tsum]
    refine tsum_congr fun j ↦ ?_
    by_cases hj : ∃ i : Fin n, Y i ω = j
    · simp [F, E_set, hj]
    · simp [F, E_set, hj]
  rw [integral_congr_ae h_ae_card, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  simp_rw [hF_eval]
  rfl

/-- Concrete realization on the canonical product space $(\mathbb{N}^n, \bigotimes_{i=1}^n \nu_w)$:
the integral of the number of distinct coordinates equals `expectedDistinctFixed w n`. -/
theorem integral_distinctCount_pi_eq_expectedDistinctFixed {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) (n : ℕ) :
    (∫ x : Fin n → ℕ, ((Finset.univ.image x).card : ℝ)
      ∂Measure.pi (fun _ : Fin n ↦ discreteProbMeasure w)) = expectedDistinctFixed w n := by
  have _ : IsProbabilityMeasure (discreteProbMeasure w) :=
    isProbabilityMeasure_discreteProbMeasure hw_nn hw_sum
  exact integral_distinctCount_eq_expectedDistinctFixed
    (Measure.pi fun _ : Fin n ↦ discreteProbMeasure w) hw_nn hw_sum
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ discreteProbMeasure w) i).hasLaw)

/-! ### 3. Pointwise and Summed Poissonization Bounds -/

private lemma exp_neg_sub_one_sub_le_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) - (1 - u) ≤ u ^ 2 / 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hu 4
  have hexp_ge : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
    simpa [Finset.sum_range_succ, Nat.factorial] using hsum
  have hquad_pos : 0 < 1 - u + u ^ 2 / 2 := by
    nlinarith [sq_nonneg (u - 1)]
  have htail_nn : 0 ≤ u ^ 3 / 6 + u ^ 4 / 12 + u ^ 5 / 12 := by positivity
  have hprod : 1 ≤ (1 - u + u ^ 2 / 2) * Real.exp u := by
    calc (1 : ℝ)
        ≤ 1 + (u ^ 3 / 6 + u ^ 4 / 12 + u ^ 5 / 12) := le_add_of_nonneg_right htail_nn
      _ = (1 - u + u ^ 2 / 2) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by ring
      _ ≤ (1 - u + u ^ 2 / 2) * Real.exp u :=
          mul_le_mul_of_nonneg_left hexp_ge hquad_pos.le
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-u))
  rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  linarith

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have hpow : (5 / 6 : ℝ) ^ 6 ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 6 :=
    pow_le_pow_left₀ (by norm_num) h1 6
  rw [← Real.exp_nat_mul] at hpow
  have hexp_neg1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have hnum : (1 / 3 : ℝ) ≤ (5 / 6 : ℝ) ^ 6 := by norm_num
    refine hnum.trans (hpow.trans_eq ?_)
    congr 1; norm_num
  have hmul := mul_le_mul_of_nonneg_right hexp_neg1 (Real.exp_nonneg 1)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

/-- Pointwise lower Poissonization inequality: for every $n \in \mathbb{N}$ and $u \le 1$,
$(1 - u)^n \le \mathrm{e}^{-n u}$. -/
theorem exp_neg_nat_mul_sub_one_sub_pow_nonneg (n : ℕ) {u : ℝ} (hu1 : u ≤ 1) :
    0 ≤ Real.exp (-(n * u)) - (1 - u) ^ n := by
  have hle : (1 - u) ^ n ≤ (Real.exp (-u)) ^ n :=
    pow_le_pow_left₀ (sub_nonneg.mpr hu1) (by linarith [Real.add_one_le_exp (-u)]) n
  rw [← Real.exp_nat_mul, mul_neg] at hle
  linarith

/-- Pointwise upper Poissonization inequality: for $n \ge 1$ and $u \in [0, 1]$,
$\mathrm{e}^{-n u} - (1 - u)^n \le \frac{2}{n}(1 - \mathrm{e}^{-n u})$. -/
theorem exp_neg_nat_mul_sub_one_sub_pow_le {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ 1) :
    Real.exp (-(n * u)) - (1 - u) ^ n ≤ (2 / (n : ℝ)) * (1 - Real.exp (-(n * u))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hle_exp : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hstep1 : (Real.exp (-u)) ^ (m + 1) - (1 - u) ^ (m + 1) ≤
      ((m + 1 : ℕ) : ℝ) * (Real.exp (-u)) ^ m * (Real.exp (-u) - (1 - u)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      pow_sub_pow_le_mul_pow (a := Real.exp (-u)) (b := 1 - u) (sub_nonneg.mpr hu1) hle_exp m
  have hexp_m : (Real.exp (-u)) ^ m = Real.exp (-((m + 1 : ℕ) * u)) * Real.exp u := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  have hexp_m1 : (Real.exp (-u)) ^ (m + 1) = Real.exp (-((m + 1 : ℕ) * u)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp_m1, hexp_m] at hstep1
  have hstep2 : Real.exp (-((m + 1 : ℕ) * u)) - (1 - u) ^ (m + 1) ≤
      Real.exp (-((m + 1 : ℕ) * u)) *
        (((m + 1 : ℕ) : ℝ) * Real.exp u * (u ^ 2 / 2)) :=
    hstep1.trans (by
      have h := exp_neg_sub_one_sub_le_sq_div_two hu0
      have hpos : 0 ≤ Real.exp (-((m + 1 : ℕ) * u)) * (((m + 1 : ℕ) : ℝ) * Real.exp u) := by
        positivity
      nlinarith)
  let y : ℝ := ((m + 1 : ℕ) : ℝ) * u
  have hy : 0 ≤ y := mul_nonneg hn_pos.le hu0
  have hexp_u_le : Real.exp u ≤ 3 := (Real.exp_le_exp.mpr hu1).trans exp_one_le_three
  have hexp_y_ge : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hy 4
  have hpoly : y ^ 2 * Real.exp u / 4 ≤ Real.exp y - 1 := by
    have h1 : y ^ 2 * Real.exp u / 4 ≤ 3 * y ^ 2 / 4 := by nlinarith [sq_nonneg y]
    have h2 : 3 * y ^ 2 / 4 ≤ y + y ^ 2 / 2 + y ^ 3 / 6 := by
      have hsq : 0 ≤ y * ((y - 3 / 4) ^ 2 / 6 + 29 / 32) :=
        mul_nonneg hy (by positivity)
      linarith
    linarith
  have hcore : ((m + 1 : ℕ) : ℝ) * Real.exp u * (u ^ 2 / 2) ≤
      (2 / ((m + 1 : ℕ) : ℝ)) * (Real.exp y - 1) := by
    have heq : ((m + 1 : ℕ) : ℝ) * Real.exp u * (u ^ 2 / 2) =
        (2 / ((m + 1 : ℕ) : ℝ)) * (y ^ 2 * Real.exp u / 4) := by
      dsimp only [y]
      field_simp [hn_pos.ne']
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hpoly (by positivity)
  calc Real.exp (-((m + 1 : ℕ) * u)) - (1 - u) ^ (m + 1)
      ≤ Real.exp (-y) * (((m + 1 : ℕ) : ℝ) * Real.exp u * (u ^ 2 / 2)) := hstep2
    _ ≤ Real.exp (-y) * ((2 / ((m + 1 : ℕ) : ℝ)) * (Real.exp y - 1)) :=
        mul_le_mul_of_nonneg_left hcore (Real.exp_nonneg _)
    _ = (2 / ((m + 1 : ℕ) : ℝ)) * (Real.exp (-y) * Real.exp y - Real.exp (-y)) := by ring
    _ = (2 / ((m + 1 : ℕ) : ℝ)) * (1 - Real.exp (-((m + 1 : ℕ) * u))) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Monotonicity comparison $\Phi(n) \le \mathrm{E}(K_n)$ for fixed nonnegative frequencies summing
to $1$. -/
theorem poissonizedMeanFixed_le_expectedDistinctFixed {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) (n : ℕ) :
    poissonizedMeanFixed w n ≤ expectedDistinctFixed w n := by
  rw [poissonizedMeanFixed_def, expectedDistinctFixed_def]
  refine (summable_one_sub_exp_neg_mul hw_nn hw_sum (Nat.cast_nonneg n)).tsum_le_tsum
    (fun j ↦ ?_) (summable_one_sub_one_sub_pow hw_nn hw_sum n)
  linarith [exp_neg_nat_mul_sub_one_sub_pow_nonneg n (weight_le_one_of_hasSum hw_nn hw_sum j)]

/-- Fixed-frequency Poissonization approximation bound: for $n \ge 1$,
$|\mathrm{E}(K_n) - \Phi(n)| \le \frac{2}{n}\Phi(n)$. -/
theorem abs_expectedDistinctFixed_sub_poissonizedMeanFixed_le {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) {n : ℕ} (hn : 1 ≤ n) :
    |expectedDistinctFixed w n - poissonizedMeanFixed w n| ≤
      (2 / (n : ℝ)) * poissonizedMeanFixed w n := by
  have hsub_nn : 0 ≤ expectedDistinctFixed w n - poissonizedMeanFixed w n :=
    sub_nonneg.mpr (poissonizedMeanFixed_le_expectedDistinctFixed hw_nn hw_sum n)
  rw [abs_of_nonneg hsub_nn, expectedDistinctFixed_def, poissonizedMeanFixed_def,
    ← (summable_one_sub_one_sub_pow hw_nn hw_sum n).tsum_sub
      (summable_one_sub_exp_neg_mul hw_nn hw_sum (Nat.cast_nonneg n)),
    ← tsum_mul_left]
  refine ((summable_one_sub_one_sub_pow hw_nn hw_sum n).sub
    (summable_one_sub_exp_neg_mul hw_nn hw_sum (Nat.cast_nonneg n))).tsum_le_tsum (fun j ↦ ?_)
      ((summable_one_sub_exp_neg_mul hw_nn hw_sum (Nat.cast_nonneg n)).mul_left (2 / (n : ℝ)))
  have h := exp_neg_nat_mul_sub_one_sub_pow_le hn (hw_nn j)
    (weight_le_one_of_hasSum hw_nn hw_sum j)
  linarith

/-- Sublinear growth of the Poissonized mean: $\Phi(t) / t \to 0$ as $t \to +\infty$ for fixed
nonnegative frequencies summing to $1$. -/
theorem tendsto_poissonizedMeanFixed_div_atTop {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) :
    Tendsto (fun t : ℝ ↦ poissonizedMeanFixed w t / t) atTop (𝓝 0) := by
  have hdct : Tendsto (fun t : ℝ ↦ ∑' j : ℕ, (1 - Real.exp (-(t * w j))) / t) atTop
      (𝓝 (∑' _j : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hw_sum.summable (fun j ↦ ?_) ?_
    · refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hb := one_sub_exp_neg_bounds (mul_nonneg ht.le (hw_nn j))
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hb.1, abs_of_pos ht, ← one_div]
      refine div_le_div_of_nonneg_right ?_ ht.le
      linarith [Real.exp_pos (-(t * w j))]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht j
      have hb := one_sub_exp_neg_bounds (mul_nonneg ht.le (hw_nn j))
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hb.1, abs_of_pos ht]
      exact (div_le_iff₀ ht).mpr (by linarith [hb.2])
  rw [tsum_zero] at hdct
  exact hdct.congr fun t ↦ by rw [poissonizedMeanFixed_def, tsum_div_const]

/-- Vanishing of the Poissonization upper bound $\frac{2}{n}\Phi(n) \to 0$ as $n \to \infty$ for
fixed nonnegative frequencies summing to $1$. -/
theorem tendsto_two_div_mul_poissonizedMeanFixed_zero {w : ℕ → ℝ} (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) :
    Tendsto (fun n : ℕ ↦ (2 / (n : ℝ)) * poissonizedMeanFixed w n) atTop (𝓝 0) := by
  have h := ((tendsto_poissonizedMeanFixed_div_atTop hw_nn hw_sum).comp
    tendsto_natCast_atTop_atTop).const_mul 2
  rw [mul_zero] at h
  exact h.congr fun n ↦ by dsimp only [Function.comp_apply]; ring

/-- Vanishing of the Poissonization discrepancy $\mathrm{E}(K_n) - \Phi(n) \to 0$ as
$n \to \infty$ for fixed nonnegative frequencies summing to $1$. -/
theorem tendsto_expectedDistinctFixed_sub_poissonizedMeanFixed_zero {w : ℕ → ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : HasSum w 1) :
    Tendsto (fun n : ℕ ↦ expectedDistinctFixed w n - poissonizedMeanFixed w n) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_two_div_mul_poissonizedMeanFixed_zero hw_nn hw_sum)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  exact abs_expectedDistinctFixed_sub_poissonizedMeanFixed_le hw_nn hw_sum hn

/-! ### 4. Random Frequencies: Mean Tail, Fubini Laplace Identity, and Poissonization -/

/-- Deconditioned expected number of distinct values $\mathrm{E}(K_n) = \int \mathrm{E}(K_n \mid w)
\,\mathrm{d}\mu$ for random frequencies $w : \Omega \to \mathbb{N} \to \mathbb{R}$. -/
noncomputable def expectedDistinct {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, expectedDistinctFixed (w ω) n ∂μ

/-- Definitional unfolding of `expectedDistinct`. -/
lemma expectedDistinct_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℕ → ℝ)
    (n : ℕ) : expectedDistinct μ w n = ∫ ω, expectedDistinctFixed (w ω) n ∂μ := rfl

@[simp, grind =]
lemma expectedDistinct_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℕ → ℝ) :
    expectedDistinct μ w 0 = 0 := by
  simp [expectedDistinct_def]

@[simp, grind =]
lemma expectedDistinct_dirac {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ω₀ : Ω) (w : Ω → ℕ → ℝ) (n : ℕ) :
    expectedDistinct (Measure.dirac ω₀) w n = expectedDistinctFixed (w ω₀) n := by
  rw [expectedDistinct_def, integral_dirac]

/-- Deconditioned Poissonized mean $\Phi(t) = \int \sum_{j \ge 0} (1 - \mathrm{e}^{-t w_j(\omega)})
\,\mathrm{d}\mu(\omega)$ for random frequencies $w : \Omega \to \mathbb{N} \to \mathbb{R}$. -/
noncomputable def poissonizedMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ℕ → ℝ) (t : ℝ) : ℝ :=
  ∫ ω, poissonizedMeanFixed (w ω) t ∂μ

/-- Definitional unfolding of `poissonizedMean`. -/
lemma poissonizedMean_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℕ → ℝ)
    (t : ℝ) : poissonizedMean μ w t = ∫ ω, poissonizedMeanFixed (w ω) t ∂μ := rfl

@[simp, grind =]
lemma poissonizedMean_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℕ → ℝ) :
    poissonizedMean μ w 0 = 0 := by
  simp [poissonizedMean_def]

@[simp, grind =]
lemma poissonizedMean_dirac {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ω₀ : Ω) (w : Ω → ℕ → ℝ) (t : ℝ) :
    poissonizedMean (Measure.dirac ω₀) w t = poissonizedMeanFixed (w ω₀) t := by
  rw [poissonizedMean_def, integral_dirac]

/-- Mean counting tail $\vec\nu(x) = \int \#\{j \in \mathbb{N} : w_j(\omega) \ge x\}\,
\mathrm{d}\mu(\omega)$ for random frequencies $w : \Omega \to \mathbb{N} \to \mathbb{R}$. -/
noncomputable def meanTailCount {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ℕ → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, tailCountFixed (w ω) x ∂μ

/-- Definitional unfolding of `meanTailCount`. -/
lemma meanTailCount_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℕ → ℝ)
    (x : ℝ) : meanTailCount μ w x = ∫ ω, tailCountFixed (w ω) x ∂μ := rfl

@[simp, grind =]
lemma meanTailCount_dirac {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ω₀ : Ω) (w : Ω → ℕ → ℝ) (x : ℝ) :
    meanTailCount (Measure.dirac ω₀) w x = tailCountFixed (w ω₀) x := by
  rw [meanTailCount_def, integral_dirac]

private lemma measurable_tailInd {Ω : Type*} [MeasurableSpace Ω] {w : Ω → ℕ → ℝ}
    (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j)) (j : ℕ) :
    Measurable fun p : Ω × ℝ ↦ tailInd (w p.1) p.2 j :=
  ((measurable_const.indicator measurableSet_Ici).comp
    (((hw_meas j).comp measurable_fst).sub measurable_snd)).ennreal_ofReal

private lemma measurable_tailCountFixed_uncurry {Ω : Type*} [MeasurableSpace Ω]
    {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j)) :
    Measurable fun p : Ω × ℝ ↦ tailCountFixed (w p.1) p.2 := by
  have hm : Measurable fun p : Ω × ℝ ↦ (∑' j : ℕ, tailInd (w p.1) p.2 j).toReal :=
    (measurable_tsum_ennreal (measurable_tailInd hw_meas)).ennreal_toReal
  intro s hs
  have hpre : (fun p : Ω × ℝ ↦ tailCountFixed (w p.1) p.2) ⁻¹' s =
      (fun p : Ω × ℝ ↦ (∑' j : ℕ, tailInd (w p.1) p.2 j).toReal) ⁻¹' s := by
    ext p
    simp only [mem_preimage, tailCountFixed_eq_toReal_tsum (w p.1) p.2]
  rw [hpre]
  exact hm hs

private lemma measurable_tailCountFixed_omega {Ω : Type*} [MeasurableSpace Ω]
    {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j)) (x : ℝ) :
    Measurable fun ω : Ω ↦ tailCountFixed (w ω) x := by
  have hm_term : ∀ j, Measurable fun ω : Ω ↦ tailInd (w ω) x j := fun j ↦
    ((measurable_const.indicator measurableSet_Ici).comp
      ((hw_meas j).sub measurable_const)).ennreal_ofReal
  have hm : Measurable fun ω : Ω ↦ (∑' j : ℕ, tailInd (w ω) x j).toReal :=
    (measurable_tsum_ennreal hm_term).ennreal_toReal
  intro s hs
  have hpre : (fun ω : Ω ↦ tailCountFixed (w ω) x) ⁻¹' s =
      (fun ω : Ω ↦ (∑' j : ℕ, tailInd (w ω) x j).toReal) ⁻¹' s := by
    ext ω
    simp only [mem_preimage, tailCountFixed_eq_toReal_tsum (w ω) x]
  rw [hpre]
  exact hm hs

/-- Integrability of $\omega \mapsto \mathrm{E}(K_n \mid w(\omega))$ under a probability measure
$\mu$ when each coordinate $w_j$ is measurable and $(w_j(\omega))_{j \ge 0}$ is almost surely
nonnegative and sums to $1$. -/
theorem integrable_expectedDistinctFixed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) (n : ℕ) :
    Integrable (fun ω ↦ expectedDistinctFixed (w ω) n) μ := by
  have hm_term : ∀ j, Measurable fun ω : Ω ↦ ENNReal.ofReal (1 - (1 - w ω j) ^ n) := fun j ↦
    (measurable_const.sub ((measurable_const.sub (hw_meas j)).pow_const n)).ennreal_ofReal
  have hm : Measurable fun ω : Ω ↦
      (∑' j : ℕ, ENNReal.ofReal (1 - (1 - w ω j) ^ n)).toReal :=
    (measurable_tsum_ennreal hm_term).ennreal_toReal
  have hae_eq : (fun ω : Ω ↦ (∑' j : ℕ, ENNReal.ofReal (1 - (1 - w ω j) ^ n)).toReal) =ᵐ[μ]
      (fun ω ↦ expectedDistinctFixed (w ω) n) := by
    filter_upwards [hw_ae] with ω ⟨hnn, hsum⟩
    have hterm_nn : ∀ j, 0 ≤ 1 - (1 - w ω j) ^ n := fun j ↦
      (one_sub_one_sub_pow_bounds (hnn j) (weight_le_one_of_hasSum hnn hsum j) n).1
    rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn (summable_one_sub_one_sub_pow hnn hsum n),
      ENNReal.toReal_ofReal (tsum_nonneg hterm_nn), expectedDistinctFixed_def]
  refine (integrable_const (n : ℝ)).mono' (hm.aestronglyMeasurable.congr hae_eq) ?_
  filter_upwards [hw_ae] with ω ⟨hnn, hsum⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (expectedDistinctFixed_nonneg hnn hsum n)]
  exact expectedDistinctFixed_le_natCast hnn hsum n

/-- Integrability of $\omega \mapsto \Phi(t \mid w(\omega))$ for $t \ge 0$ under a probability
measure $\mu$. -/
theorem integrable_poissonizedMeanFixed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ poissonizedMeanFixed (w ω) t) μ := by
  have hm_term : ∀ j, Measurable fun ω : Ω ↦
      ENNReal.ofReal (1 - Real.exp (-(t * w ω j))) := fun j ↦
    (measurable_const.sub ((measurable_const.mul (hw_meas j)).neg.exp)).ennreal_ofReal
  have hm : Measurable fun ω : Ω ↦
      (∑' j : ℕ, ENNReal.ofReal (1 - Real.exp (-(t * w ω j)))).toReal :=
    (measurable_tsum_ennreal hm_term).ennreal_toReal
  have hae_eq : (fun ω : Ω ↦ (∑' j : ℕ, ENNReal.ofReal (1 - Real.exp (-(t * w ω j)))).toReal)
      =ᵐ[μ] (fun ω ↦ poissonizedMeanFixed (w ω) t) := by
    filter_upwards [hw_ae] with ω ⟨hnn, hsum⟩
    have hterm_nn : ∀ j, 0 ≤ 1 - Real.exp (-(t * w ω j)) := fun j ↦
      (one_sub_exp_neg_bounds (mul_nonneg ht (hnn j))).1
    rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn (summable_one_sub_exp_neg_mul hnn hsum ht),
      ENNReal.toReal_ofReal (tsum_nonneg hterm_nn), poissonizedMeanFixed_def]
  refine (integrable_const t).mono' (hm.aestronglyMeasurable.congr hae_eq) ?_
  filter_upwards [hw_ae] with ω ⟨hnn, hsum⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (poissonizedMeanFixed_nonneg hnn ht)]
  exact poissonizedMeanFixed_le hnn hsum ht

/-- Integrability of $\omega \mapsto \vec\nu(\omega, x)$ for $x > 0$ under a probability measure
$\mu$. -/
theorem integrable_tailCountFixed {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) {x : ℝ} (hx : 0 < x) :
    Integrable (fun ω ↦ tailCountFixed (w ω) x) μ := by
  refine (integrable_const x⁻¹).mono'
    (measurable_tailCountFixed_omega hw_meas x).aestronglyMeasurable ?_
  filter_upwards [hw_ae] with ω ⟨hnn, hsum⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (tailCountFixed_nonneg (w ω) x)]
  exact tailCountFixed_le_inv hnn hsum hx

/-- Nonnegativity of `expectedDistinct μ w n` when $(w_j(\omega))_{j \ge 0}$ is almost surely
nonnegative and sums to $1$. -/
theorem expectedDistinct_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℕ → ℝ} (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) (n : ℕ) :
    0 ≤ expectedDistinct μ w n :=
  integral_nonneg_of_ae (hw_ae.mono fun _ ⟨hnn, hsum⟩ ↦ expectedDistinctFixed_nonneg hnn hsum n)

/-- Nonnegativity of `poissonizedMean μ w t` for $t \ge 0$ when $w_j(\omega) \ge 0$ almost
surely. -/
theorem poissonizedMean_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℕ → ℝ} (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ poissonizedMean μ w t :=
  integral_nonneg_of_ae (hw_ae.mono fun _ ⟨hnn, _⟩ ↦ poissonizedMeanFixed_nonneg hnn ht)

/-- Nonnegativity of `meanTailCount μ w x` for every $x \in \mathbb{R}$. -/
theorem meanTailCount_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℕ → ℝ)
    (x : ℝ) : 0 ≤ meanTailCount μ w x :=
  integral_nonneg fun ω ↦ tailCountFixed_nonneg (w ω) x

/-- Antitonicity of `meanTailCount μ w` on $(0, \infty)$ under a probability measure $\mu$. -/
theorem meanTailCount_antitoneOn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) :
    AntitoneOn (meanTailCount μ w) (Ioi 0) := by
  intro x (hx : 0 < x) y (hy : 0 < y) hxy
  exact integral_mono_ae (integrable_tailCountFixed hw_meas hw_ae hy)
    (integrable_tailCountFixed hw_meas hw_ae hx)
    (hw_ae.mono fun _ ⟨_, hsum⟩ ↦ tailCountFixed_antitoneOn hsum hx hy hxy)

/-- Markov bound `meanTailCount μ w x ≤ x⁻¹` for $x > 0$ under a probability measure $\mu$. -/
theorem meanTailCount_le_inv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) {x : ℝ} (hx : 0 < x) :
    meanTailCount μ w x ≤ x⁻¹ := by
  have hle := integral_mono_ae (integrable_tailCountFixed hw_meas hw_ae hx)
    (integrable_const x⁻¹) (hw_ae.mono fun _ ⟨hnn, hsum⟩ ↦ tailCountFixed_le_inv hnn hsum hx)
  simpa [meanTailCount_def] using hle

/-- Vanishing of `meanTailCount μ w x` for $x > 1$ when $(w_j(\omega))_{j \ge 0}$ is almost surely
nonnegative and sums to $1$. -/
theorem meanTailCount_eq_zero_of_one_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w : Ω → ℕ → ℝ} (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) {x : ℝ} (hx : 1 < x) :
    meanTailCount μ w x = 0 := by
  rw [meanTailCount_def, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
    (hw_ae.mono fun _ ⟨hnn, hsum⟩ ↦
      tailCountFixed_eq_zero_of_one_lt (weight_le_one_of_hasSum hnn hsum) hx)]
  simp

private lemma integrable_prod_exp_neg_mul_tailCountFixed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ}
    (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : Ω × ℝ ↦ Real.exp (-(t * p.2)) * tailCountFixed (w p.1) p.2)
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hm : Measurable fun p : Ω × ℝ ↦ Real.exp (-(t * p.2)) * tailCountFixed (w p.1) p.2 :=
    ((measurable_const.mul measurable_snd).neg.exp).mul
      (measurable_tailCountFixed_uncurry hw_meas)
  refine integrable_prod_iff hm.aestronglyMeasurable |>.mpr ⟨?_, ?_⟩
  · filter_upwards [hw_ae] with ω ⟨hnn, hsum⟩
    exact integrableOn_exp_neg_mul_tailCountFixed hnn hsum ht
  · refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · exact hm.aestronglyMeasurable.norm.integral_prod_right' (ν := ν)
    · filter_upwards [hw_ae] with ω ⟨hnn, hsum⟩
      have hnn_int : ∀ x, 0 ≤ Real.exp (-(t * x)) * tailCountFixed (w ω) x := fun x ↦
        mul_nonneg (Real.exp_nonneg _) (tailCountFixed_nonneg (w ω) x)
      have heq : (∫ x, ‖Real.exp (-(t * x)) * tailCountFixed (w ω) x‖ ∂ν) =
          t⁻¹ * poissonizedMeanFixed (w ω) t := by
        have h1 : (∫ x, ‖Real.exp (-(t * x)) * tailCountFixed (w ω) x‖ ∂ν) =
            ∫ x in Ioi (0 : ℝ), Real.exp (-(t * x)) * tailCountFixed (w ω) x :=
          integral_congr_ae (Eventually.of_forall fun x ↦ Real.norm_of_nonneg (hnn_int x))
        rw [h1, poissonizedMeanFixed_eq_integral hnn hsum ht, ← mul_assoc,
          inv_mul_cancel₀ ht.ne', one_mul]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq]
      calc t⁻¹ * poissonizedMeanFixed (w ω) t
          ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left (poissonizedMeanFixed_le hnn hsum ht.le)
              (inv_nonneg.mpr ht.le)
        _ = 1 := inv_mul_cancel₀ ht.ne'

/-- Global Laplace integrability of $\mathrm{e}^{-t x} \vec\nu(x)$ on $(0, \infty)$ for random
frequencies under a probability measure $\mu$ and $t > 0$. -/
theorem integrableOn_exp_neg_mul_meanTailCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x ↦ Real.exp (-(t * x)) * meanTailCount μ w x) (Ioi 0) volume := by
  have hprod := (integrable_prod_exp_neg_mul_tailCountFixed hw_meas hw_ae ht).integral_prod_right
  refine hprod.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_const_mul, meanTailCount_def]

/-- Exact Laplace–Stieltjes representation on $(0, \infty)$ for random frequencies: for $t > 0$,
$\Phi(t) = t \int_0^\infty \mathrm{e}^{-t x} \vec\nu(x)\,\mathrm{d}x$. -/
theorem poissonizedMean_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) {t : ℝ} (ht : 0 < t) :
    poissonizedMean μ w t =
      t * ∫ x in Ioi (0 : ℝ), Real.exp (-(t * x)) * meanTailCount μ w x := by
  have hprod := integrable_prod_exp_neg_mul_tailCountFixed hw_meas hw_ae ht
  have hae_eq : (fun ω ↦ poissonizedMeanFixed (w ω) t) =ᵐ[μ]
      fun ω ↦ t * ∫ x in Ioi (0 : ℝ), Real.exp (-(t * x)) * tailCountFixed (w ω) x :=
    hw_ae.mono fun _ ⟨hnn, hsum⟩ ↦ poissonizedMeanFixed_eq_integral hnn hsum ht
  rw [poissonizedMean_def, integral_congr_ae hae_eq, integral_const_mul,
    integral_integral_swap hprod]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [integral_const_mul, meanTailCount_def]

/-- Exact Laplace–Stieltjes representation on $(0, 1]$ for random frequencies: for $t > 0$,
$\Phi(t) = t \int_0^1 \mathrm{e}^{-t x} \vec\nu(x)\,\mathrm{d}x$. -/
theorem poissonizedMean_eq_integral_Ioc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) {t : ℝ} (ht : 0 < t) :
    poissonizedMean μ w t =
      t * ∫ x in Ioc (0 : ℝ) 1, Real.exp (-(t * x)) * meanTailCount μ w x := by
  rw [poissonizedMean_eq_integral hw_meas hw_ae ht]
  congr 1
  have hint := integrableOn_exp_neg_mul_meanTailCount hw_meas hw_ae ht
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hzero : ∫ x in Ioi (1 : ℝ), Real.exp (-(t * x)) * meanTailCount μ w x = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ)) fun x (hx : 1 < x) ↦ by
      rw [meanTailCount_eq_zero_of_one_lt hw_ae hx, mul_zero]]
    simp
  rw [hzero, add_zero]

/-- Monotonicity comparison $\Phi(n) \le \mathrm{E}(K_n)$ for random frequencies under a
probability measure $\mu$. -/
theorem poissonizedMean_le_expectedDistinct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) (n : ℕ) :
    poissonizedMean μ w n ≤ expectedDistinct μ w n :=
  integral_mono_ae (integrable_poissonizedMeanFixed hw_meas hw_ae (Nat.cast_nonneg n))
    (integrable_expectedDistinctFixed hw_meas hw_ae n)
    (hw_ae.mono fun _ ⟨hnn, hsum⟩ ↦ poissonizedMeanFixed_le_expectedDistinctFixed hnn hsum n)

/-- Random-frequency Poissonization approximation bound: for $n \ge 1$,
$|\mathrm{E}(K_n) - \Phi(n)| \le \frac{2}{n}\Phi(n)$. -/
theorem abs_expectedDistinct_sub_poissonizedMean_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ}
    (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) {n : ℕ} (hn : 1 ≤ n) :
    |expectedDistinct μ w n - poissonizedMean μ w n| ≤
      (2 / (n : ℝ)) * poissonizedMean μ w n := by
  have hint_E := integrable_expectedDistinctFixed hw_meas hw_ae n
  have hint_P := integrable_poissonizedMeanFixed hw_meas hw_ae (Nat.cast_nonneg n)
  rw [expectedDistinct_def, poissonizedMean_def, ← integral_sub hint_E hint_P,
    ← integral_const_mul]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hint_E.sub hint_P).norm (hint_P.const_mul (2 / (n : ℝ))) ?_)
  filter_upwards [hw_ae] with ω ⟨hnn, hsum⟩
  change ‖expectedDistinctFixed (w ω) n - poissonizedMeanFixed (w ω) n‖ ≤
    (2 / (n : ℝ)) * poissonizedMeanFixed (w ω) n
  rw [Real.norm_eq_abs]
  exact abs_expectedDistinctFixed_sub_poissonizedMeanFixed_le hnn hsum hn

/-- Sublinear growth of the deconditioned Poissonized mean: $\Phi(t) / t \to 0$ as
$t \to +\infty$. -/
theorem tendsto_poissonizedMean_div_atTop {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ} (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) :
    Tendsto (fun t : ℝ ↦ poissonizedMean μ w t / t) atTop (𝓝 0) := by
  have hdct : Tendsto (fun t : ℝ ↦ ∫ ω, (poissonizedMeanFixed (w ω) t / t) ∂μ) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_norm_le_const ?_ ⟨1, ?_⟩ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact ((integrable_poissonizedMeanFixed hw_meas hw_ae ht.le).div_const t).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      filter_upwards [hw_ae] with ω ⟨hnn, hsum⟩
      rw [Real.norm_eq_abs, abs_div,
        abs_of_nonneg (poissonizedMeanFixed_nonneg hnn ht.le), abs_of_pos ht]
      exact (div_le_one ht).mpr (poissonizedMeanFixed_le hnn hsum ht.le)
    · filter_upwards [hw_ae] with _ ⟨hnn, hsum⟩
      exact tendsto_poissonizedMeanFixed_div_atTop hnn hsum
  rw [integral_zero] at hdct
  exact hdct.congr fun t ↦ by rw [poissonizedMean_def, integral_div]

/-- Vanishing of the deconditioned Poissonization bound $\frac{2}{n}\Phi(n) \to 0$ as
$n \to \infty$. -/
theorem tendsto_two_div_mul_poissonizedMean_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ}
    (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) :
    Tendsto (fun n : ℕ ↦ (2 / (n : ℝ)) * poissonizedMean μ w n) atTop (𝓝 0) := by
  have h := ((tendsto_poissonizedMean_div_atTop hw_meas hw_ae).comp
    tendsto_natCast_atTop_atTop).const_mul 2
  rw [mul_zero] at h
  exact h.congr fun n ↦ by dsimp only [Function.comp_apply]; ring

/-- Vanishing of the deconditioned Poissonization discrepancy $\mathrm{E}(K_n) - \Phi(n) \to 0$
as $n \to \infty$. -/
theorem tendsto_expectedDistinct_sub_poissonizedMean_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → ℕ → ℝ}
    (hw_meas : ∀ j, Measurable (fun ω ↦ w ω j))
    (hw_ae : ∀ᵐ ω ∂μ, (∀ j, 0 ≤ w ω j) ∧ HasSum (w ω) 1) :
    Tendsto (fun n : ℕ ↦ expectedDistinct μ w n - poissonizedMean μ w n) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_two_div_mul_poissonizedMean_zero hw_meas hw_ae)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  exact abs_expectedDistinct_sub_poissonizedMean_le hw_meas hw_ae hn


end Papers.arxiv_2101_07607
