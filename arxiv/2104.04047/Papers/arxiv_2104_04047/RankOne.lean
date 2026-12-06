module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04047.Model

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Rank-1 Heterogeneous Hypergraph Model, Power-Sum Ratio Bounds, and Cross-Cut Estimators

This module formalizes the rank-1 heterogeneous hypergraph probability model, the $L^k / L^1$
power-sum ratio optimization bound on $[a, b]^n$, the algebraic ordered-tuple weight-sum
decompositions, the cross-cut hyperedge counts $A_{D, D^c}$, and the adaptive plug-in edge
estimators $\widehat{p}_{D, m}$ and $\widehat{p}^*_{D, m}$ from Section 3 and Section 4 of Mingao
Yuan and Zuofeng Shang, *Heterogeneous Dense Subhypergraph Detection* (`arXiv:2104.04047v1`).

## Main declarations

- `Papers.arxiv_2104_04047.powerSumRatio`, `Papers.arxiv_2104_04047.powerSumEnvelope`,
  `Papers.arxiv_2104_04047.powerSumCritPoint`,
  `Papers.arxiv_2104_04047.lem_function_powerSumRatio_bound`: $L^k / L^1$ power-sum ratio bound.
- `Papers.arxiv_2104_04047.rankOneProb`, `Papers.arxiv_2104_04047.wMax`,
  `Papers.arxiv_2104_04047.wMin`, `Papers.arxiv_2104_04047.RankOneHeterogeneityCond`,
  `Papers.arxiv_2104_04047.polyWeightExample`: rank-1 probability profile, weight extrema,
  heterogeneity condition, and polynomial-weight example.
- `Papers.arxiv_2104_04047.weightSum`, `Papers.arxiv_2104_04047.nonInjectiveWeightSum`,
  `Papers.arxiv_2104_04047.weightSum_pow_eq_factorial_mul_nullExpectedEdges_add`,
  `Papers.arxiv_2104_04047.nonInjectiveWeightSum_le_div_card_mul_weightSum_pow`: rank-1
  weight-sum decompositions and diagonal remainder bounds.
- `Papers.arxiv_2104_04047.halfIndex`, `Papers.arxiv_2104_04047.oddCutHyperedges`,
  `Papers.arxiv_2104_04047.oddCutEdgeCount`, `Papers.arxiv_2104_04047.oddDcCutHyperedges`,
  `Papers.arxiv_2104_04047.oddDcCutEdgeCount`,
  `Papers.arxiv_2104_04047.sub_pow_eq_add_pow_sub_two_mul_odd_sum`,
  `Papers.arxiv_2104_04047.odd_m3_literal_cut_counterexample`,
  `Papers.arxiv_2104_04047.adaptiveEdgeEstimator`,
  `Papers.arxiv_2104_04047.regAdaptiveEdgeEstimator`,
  `Papers.arxiv_2104_04047.adaptiveRootDiff_sandwich`: cross-cut edge counts, odd-index binomial
  identities, and adaptive plug-in estimators.

## Source correspondence

- `main.tex`:
  - Section 4 (Lemma 4.5, `main.tex:602–634`):
    `powerSumRatio`, `powerSumEnvelope`, `powerSumCritPoint`, `powerSumCritPoint_numerator_eq`,
    `powerSumCritPoint_denominator_ge`, `lem_function_critPoint_le_geomSum`,
    `lem_function_powerSumRatio_le_critPoint`, `lem_function_powerSumRatio_bound`.
  - Section 3 (Eq. (14), `main.tex:361–368`):
    `rankOneProb`, `coe_rankOneProb`, `wMax`, `wMin`, `wMin_le`, `le_wMax`,
    `wMin_pos_of_forall_pos`, `nullExpectedEdges_rankOneProb_ge_choose_mul_wMin_pow`,
    `nullExpectedEdges_rankOneProb_le_choose_mul_wMax_pow`, `edgeRate_rankOneProb_ge_wMin_pow`,
    `edgeRate_rankOneProb_le_wMax_pow`, `RankOneHeterogeneityCond`, `polyWeightExample`.
  - Section 3 & Section 4 (`main.tex:404–446, 663–673`, Eqs. (18), (23)):
    `weightSum`, `nonInjectiveWeightSum`, `card_image_univ_le_sub_one_iff_not_injective`,
    `two_mul_weightSum_eq`, `weightSum_pow_eq_factorial_mul_nullExpectedEdges_add`,
    `factorial_mul_nullExpectedEdges_le_weightSum_pow`, `nonInjectiveWeightSum_le_choose_two_mul`,
    `nonInjectiveWeightSum_le_div_card_mul_weightSum_pow`.
  - Section 3 (lines 371–380, 415–420):
    `halfIndex`, `oddCutHyperedges`, `oddCutEdgeCount`, `oddDcCutHyperedges`, `oddDcCutEdgeCount`,
    `oddDcCutHyperedges_eq_oddCutHyperedges_of_even`,
    `oddDcCutEdgeCount_eq_oddCutEdgeCount_of_even`, `sub_pow_eq_add_pow_sub_two_mul_odd_sum`,
    `add_pow_sub_two_mul_oddDc_sum_of_odd`, `odd_m3_literal_cut_counterexample`,
    `adaptiveEdgeEstimator`, `regAdaptiveEdgeEstimator`, `adaptiveRootDiff_sandwich`.

## Formalization Notes

- In Section 3 (`arXiv:2104.04047v1`, p. 6, line 376 and p. 7, line 416), the cross-cut edge sum
  $A_{D, D^c}$ and the binomial expansion of $(\sum_{i \in D^c} W_i - \sum_{i \in D} W_i)^m$ place
  the odd exponent $2k - 1$ on $D^c$ instead of $D$. For even $m$, $|e \cap D^c| = m - |e \cap D|$
  is odd if and only if $|e \cap D|$ is odd, so the two definitions coincide
  (`oddDcCutEdgeCount_eq_oddCutEdgeCount_of_even`). For odd $m$, placing the odd exponent $2k - 1$
  on $a = \sum_{i \in D^c} W_i$ yields $(a + b)^m - 2 \sum_{k=1}^{t_m} \binom{m}{2k - 1}
  a^{2k - 1} b^{m - (2k - 1)} = -(a - b)^m$ (`add_pow_sub_two_mul_oddDc_sum_of_odd`), which is
  negative when $a > b$ (`odd_m3_literal_cut_counterexample`). Placing the odd intersection count
  $2k - 1$ on $D$ (`oddCutEdgeCount`) gives $(a - b)^m = (a + b)^m - 2 \sum_{k=1}^{t_m}
  \binom{m}{2k - 1} a^{m - (2k - 1)} b^{2k - 1}$ for all $m \ge 1$
  (`sub_pow_eq_add_pow_sub_two_mul_odd_sum`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ProbabilityTheory unitInterval ENNReal NNReal

namespace Papers.arxiv_2104_04047

/-! ### 1. $L^k / L^1$ power-sum ratio bound on $[a, b]^n$ -/

section PowerSumRatio

/-- The $L^k / L^1$ power-sum ratio $f(x_1, \dots, x_n) = (\sum_{i=1}^n x_i^k) /
(\sum_{i=1}^n x_i)^k$ for $x : \mathrm{Fin}\ n \to \mathbb{R}$. -/
@[nolint defsWithUnderscore] noncomputable def powerSumRatio {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i) ^ k) / (∑ i : Fin n, x i) ^ k

/-- Definitional unfolding of `powerSumRatio`. -/
theorem powerSumRatio_def {n : ℕ} (k : ℕ) (x : Fin n → ℝ) :
    powerSumRatio k x = (∑ i : Fin n, (x i) ^ k) / (∑ i : Fin n, x i) ^ k := by rfl

/-- One-dimensional upper envelope $g(x) = (x (a^k - b^k) + n b^k) / (x (a - b) + n b)^k$ for the
$L^k / L^1$ power-sum ratio on $[a, b]^n$. -/
@[nolint defsWithUnderscore] noncomputable def powerSumEnvelope (n k : ℕ) (a b x : ℝ) : ℝ :=
  (x * (a ^ k - b ^ k) + (n : ℝ) * b ^ k) / (x * (a - b) + (n : ℝ) * b) ^ k

/-- Definitional unfolding of `powerSumEnvelope`. -/
theorem powerSumEnvelope_def (n k : ℕ) (a b x : ℝ) :
    powerSumEnvelope n k a b x =
      (x * (a ^ k - b ^ k) + (n : ℝ) * b ^ k) / (x * (a - b) + (n : ℝ) * b) ^ k := by rfl

/-- Critical point $x_0 = \frac{(a^k - b^k) n b - k n (a - b) b^k}{(k - 1)(a - b)(a^k - b^k)}$
maximizing `powerSumEnvelope n k a b` on $[0, n]$. -/
@[nolint defsWithUnderscore] noncomputable def powerSumCritPoint (n k : ℕ) (a b : ℝ) : ℝ :=
  ((a ^ k - b ^ k) * (n : ℝ) * b - (k : ℝ) * (n : ℝ) * (a - b) * b ^ k) /
    (((k - 1 : ℕ) : ℝ) * (a - b) * (a ^ k - b ^ k))

/-- Definitional unfolding of `powerSumCritPoint`. -/
theorem powerSumCritPoint_def (n k : ℕ) (a b : ℝ) :
    powerSumCritPoint n k a b =
      ((a ^ k - b ^ k) * (n : ℝ) * b - (k : ℝ) * (n : ℝ) * (a - b) * b ^ k) /
        (((k - 1 : ℕ) : ℝ) * (a - b) * (a ^ k - b ^ k)) := by rfl

private lemma geom_sum_Icc_sub_one {k : ℕ} (hk : 1 ≤ k) (a b : ℝ) (ha : a ≠ 0) :
    (a - b) * a ^ k * (∑ t ∈ Finset.Icc 1 (k - 1), (b / a) ^ t) =
      (a ^ k - b ^ k) * b - (a - b) * b ^ k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hm; subst hm; clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, mul_add]
    have h1 : (a - b) * a ^ (m + 1 + 1) * (b / a) ^ (m + 1) = (a - b) * a * b ^ (m + 1) := by
      rw [div_pow, pow_succ a (m + 1)]
      have hne : a ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) ha
      field_simp [hne]
    have h2 : (a - b) * a ^ (m + 1 + 1) * (∑ t ∈ Finset.Icc 1 m, (b / a) ^ t) =
        a * ((a ^ (m + 1) - b ^ (m + 1)) * b - (a - b) * b ^ (m + 1)) := by
      rw [pow_succ' a (m + 1), ← ih]; ring
    rw [h1, h2, pow_succ' a (m + 1), pow_succ' b (m + 1)]; ring

/-- Algebraic numerator identity for `powerSumEnvelope` at `powerSumCritPoint`:
$$x_0 (a^k - b^k) + n b^k = \frac{n a^k}{k - 1} \sum_{t=1}^{k-1} \left(\frac{b}{a}\right)^t.$$ -/
theorem powerSumCritPoint_numerator_eq (n : ℕ) {k : ℕ} {a b : ℝ}
    (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b) :
    powerSumCritPoint n k a b * (a ^ k - b ^ k) + (n : ℝ) * b ^ k =
      ((n : ℝ) * a ^ k / ((k - 1 : ℕ) : ℝ)) *
        ∑ t ∈ Finset.Icc 1 (k - 1), (b / a) ^ t := by
  have hk1 : 1 ≤ k := by omega
  have hk_sub_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k - 1 ≠ 0)
  have hab_sub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab.ne
  have habk : a ^ k - b ^ k ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_pow_left₀ hab ha.le (by omega)).ne
  have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hk1).symm
  have hgeom := congrArg ((n : ℝ) * ·) (geom_sum_Icc_sub_one hk1 a b ha.ne')
  rw [powerSumCritPoint_def, ← div_div, div_mul_cancel₀ _ habk]
  field_simp [hk_sub_ne, hab_sub_ne]
  rw [hk_cast]
  linarith

private lemma sub_pow_bounds_of_lt {k : ℕ} (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    (k : ℝ) * (b - a) * a ^ (k - 1) < b ^ k - a ^ k ∧
      b ^ k - a ^ k < (k : ℝ) * (b - a) * b ^ (k - 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hm; subst hm; clear hk
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  induction m with
  | zero =>
    change (2 : ℝ) * (b - a) * a ^ 1 < b ^ 2 - a ^ 2 ∧
      b ^ 2 - a ^ 2 < (2 : ℝ) * (b - a) * b ^ 1
    constructor <;> nlinarith
  | succ m ih =>
    change ((m + 2 : ℕ) : ℝ) * (b - a) * a ^ (m + 1) < b ^ (m + 2) - a ^ (m + 2) ∧
      b ^ (m + 2) - a ^ (m + 2) < ((m + 2 : ℕ) : ℝ) * (b - a) * b ^ (m + 1) at ih
    change ((m + 1 + 2 : ℕ) : ℝ) * (b - a) * a ^ (m + 2) < b ^ (m + 1 + 2) - a ^ (m + 1 + 2) ∧
      b ^ (m + 1 + 2) - a ^ (m + 1 + 2) < ((m + 1 + 2 : ℕ) : ℝ) * (b - a) * b ^ (m + 2)
    have hpow_lt : a ^ (m + 2) < b ^ (m + 2) :=
      pow_lt_pow_left₀ hab ha.le (Nat.succ_ne_zero (m + 1))
    have hid_diff : b ^ (m + 1 + 2) - a ^ (m + 1 + 2) =
        b * (b ^ (m + 2) - a ^ (m + 2)) + (b - a) * a ^ (m + 2) := by
      rw [pow_succ' b (m + 2), pow_succ' a (m + 2)]; ring
    constructor
    · have h1 := mul_lt_mul_of_pos_left ih.1 ha
      have h2 := mul_lt_mul_of_pos_right hab (sub_pos.mpr hpow_lt)
      have hid_lhs : ((m + 1 + 2 : ℕ) : ℝ) * (b - a) * a ^ (m + 2) =
          a * (((m + 2 : ℕ) : ℝ) * (b - a) * a ^ (m + 1)) + (b - a) * a ^ (m + 2) := by
        rw [pow_succ' a (m + 1)]; push_cast; ring
      linarith
    · have h1 := mul_lt_mul_of_pos_left ih.2 hb
      have h2 := mul_lt_mul_of_pos_left hpow_lt hba
      have hid_rhs : ((m + 1 + 2 : ℕ) : ℝ) * (b - a) * b ^ (m + 2) =
          b * (((m + 2 : ℕ) : ℝ) * (b - a) * b ^ (m + 1)) + (b - a) * b ^ (m + 2) := by
        rw [pow_succ' b (m + 1)]; push_cast; ring
      linarith

private lemma mul_sub_pow_gt_of_lt {k : ℕ} (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ((k - 1 : ℕ) : ℝ) * (b - a) * a ^ (k - 1) < b * (b ^ (k - 1) - a ^ (k - 1)) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · simp; nlinarith
  · have hlow := (sub_pow_bounds_of_lt (by omega : 2 ≤ k - 1) ha hab).1
    have hpow : a * a ^ (k - 1 - 1) = a ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    have h1 := mul_lt_mul_of_pos_left hlow ha
    have h2 := mul_lt_mul_of_pos_right hab
      (sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by omega : k - 1 ≠ 0)))
    have hrew : a * (((k - 1 : ℕ) : ℝ) * (b - a) * a ^ (k - 1 - 1)) =
        ((k - 1 : ℕ) : ℝ) * (b - a) * a ^ (k - 1) := by rw [← hpow]; ring
    linarith

private lemma powerSumCritPoint_den_pos {k : ℕ} {a b : ℝ}
    (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b) :
    0 < ((k - 1 : ℕ) : ℝ) * (a - b) * (a ^ k - b ^ k) := by
  have hk_pos : 0 < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have : 0 < ((k - 1 : ℕ) : ℝ) * (b - a) * (b ^ k - a ^ k) :=
    mul_pos (mul_pos hk_pos (sub_pos.mpr hab))
      (sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by omega)))
  linarith

/-- For $n \ge 1$, $k \ge 2$, and $0 < a < b$, the critical point `powerSumCritPoint n k a b`
is strictly positive. -/
theorem powerSumCritPoint_pos {n k : ℕ} {a b : ℝ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b) :
    0 < powerSumCritPoint n k a b := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hupp := (sub_pow_bounds_of_lt hk ha hab).2
  have hpow_b : b ^ k = b * b ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hnum : 0 < (a ^ k - b ^ k) * (n : ℝ) * b - (k : ℝ) * (n : ℝ) * (a - b) * b ^ k := by
    have hprod := mul_pos (mul_pos hn_pos (ha.trans hab)) (sub_pos.mpr hupp)
    have heq : (n : ℝ) * b * ((k : ℝ) * (b - a) * b ^ (k - 1) - (b ^ k - a ^ k)) =
        (a ^ k - b ^ k) * (n : ℝ) * b - (k : ℝ) * (n : ℝ) * (a - b) * b ^ k := by
      rw [hpow_b]; ring
    linarith
  rw [powerSumCritPoint_def]
  exact div_pos hnum (powerSumCritPoint_den_pos hk ha hab)

/-- For $n \ge 1$, $k \ge 2$, and $0 < a < b$, the critical point `powerSumCritPoint n k a b`
is strictly less than $n$. -/
theorem powerSumCritPoint_lt {n k : ℕ} {a b : ℝ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b) :
    powerSumCritPoint n k a b < (n : ℝ) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
  have hpow_a : a ^ k = a * a ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hpow_b : b ^ k = b * b ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  rw [powerSumCritPoint_def, div_lt_iff₀ (powerSumCritPoint_den_pos hk ha hab)]
  have hdiff : (n : ℝ) * (((k - 1 : ℕ) : ℝ) * (a - b) * (a ^ k - b ^ k)) -
      ((a ^ k - b ^ k) * (n : ℝ) * b - (k : ℝ) * (n : ℝ) * (a - b) * b ^ k) =
      (n : ℝ) * a *
        (b * (b ^ (k - 1) - a ^ (k - 1)) - ((k - 1 : ℕ) : ℝ) * (b - a) * a ^ (k - 1)) := by
    rw [hk_cast, hpow_a, hpow_b]; ring
  have hpos := mul_pos (mul_pos hn_pos ha) (sub_pos.mpr (mul_sub_pow_gt_of_lt hk ha hab))
  linarith

/-- For $k \ge 2$ and $0 < a < b$, the denominator base $x_0 (a - b) + n b$ of
`powerSumEnvelope` at `powerSumCritPoint` is at least $n a$. -/
theorem powerSumCritPoint_denominator_ge (n : ℕ) {k : ℕ} {a b : ℝ}
    (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b) :
    (n : ℝ) * a ≤ powerSumCritPoint n k a b * (a - b) + (n : ℝ) * b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [powerSumCritPoint_def]
  · have := mul_pos (sub_pos.mpr (powerSumCritPoint_lt hn hk ha hab)) (sub_pos.mpr hab)
    linarith

/-- Second inequality of the power-sum ratio lemma: for $n \ge 1$, $k \ge 2$, and $0 < a < b$,
$$g(x_0) \le \frac{1}{(k - 1) n^{k - 1}} \sum_{t=1}^{k-1} \left(\frac{b}{a}\right)^t.$$ -/
theorem lem_function_critPoint_le_geomSum {n k : ℕ} {a b : ℝ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b) :
    powerSumEnvelope n k a b (powerSumCritPoint n k a b) ≤
      (1 / (((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ (k - 1))) *
        ∑ t ∈ Finset.Icc 1 (k - 1), (b / a) ^ t := by
  have hb : 0 < b := ha.trans hab
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hk_pos : 0 < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hna_pos : 0 < (n : ℝ) * a := mul_pos hn_pos ha
  have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.Icc 1 (k - 1), (b / a) ^ t :=
    Finset.sum_nonneg fun t _ ↦ pow_nonneg (div_nonneg hb.le ha.le) t
  have hnum_nonneg :
      0 ≤ ((n : ℝ) * a ^ k / ((k - 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.Icc 1 (k - 1), (b / a) ^ t :=
    mul_nonneg (div_nonneg (mul_nonneg hn_pos.le (pow_nonneg ha.le k)) hk_pos.le) hsum_nonneg
  have hpow_le : ((n : ℝ) * a) ^ k ≤ (powerSumCritPoint n k a b * (a - b) + (n : ℝ) * b) ^ k :=
    pow_le_pow_left₀ hna_pos.le (powerSumCritPoint_denominator_ge n hk ha hab) k
  rw [powerSumEnvelope_def, powerSumCritPoint_numerator_eq n hk ha hab]
  refine (div_le_div_of_nonneg_left hnum_nonneg (pow_pos hna_pos k) hpow_le).trans_eq ?_
  have hnpow : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  rw [mul_pow, hnpow]
  have hak_ne : a ^ k ≠ 0 := pow_ne_zero k ha.ne'
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hk_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := hk_pos.ne'
  have hnk1_ne : (n : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hn_ne
  field_simp [hak_ne, hn_ne, hk_ne, hnk1_ne]

private lemma pow_convex_comb_le {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    (t * a + (1 - t) * b) ^ k ≤ t * a ^ k + (1 - t) * b ^ k := by
  have hcomb_nonneg : 0 ≤ t * a + (1 - t) * b :=
    add_nonneg (mul_nonneg ht0 ha) (mul_nonneg (sub_nonneg.mpr ht1) (ha.trans hab))
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (t * a + (1 - t) * b) ^ (k + 1) ≤
        (t * a + (1 - t) * b) * (t * a ^ k + (1 - t) * b ^ k) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left ih hcomb_nonneg
    have hdiff : 0 ≤ t * (1 - t) * (b - a) * (b ^ k - a ^ k) :=
      mul_nonneg (mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sub_nonneg.mpr hab))
        (sub_nonneg.mpr (pow_le_pow_left₀ ha hab k))
    have hid : (t * a ^ (k + 1) + (1 - t) * b ^ (k + 1)) -
        (t * a + (1 - t) * b) * (t * a ^ k + (1 - t) * b ^ k) =
        t * (1 - t) * (b - a) * (b ^ k - a ^ k) := by simp only [pow_succ']; ring
    linarith

private lemma hasDerivAt_powerSumEnvelope {n k : ℕ} {a b x : ℝ}
    (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b)
    (hden_pos : 0 < x * (a - b) + (n : ℝ) * b) :
    HasDerivAt (powerSumEnvelope n k a b)
      ((((k - 1 : ℕ) : ℝ) * (a - b) * (a ^ k - b ^ k) *
        (powerSumCritPoint n k a b - x)) /
        (x * (a - b) + (n : ℝ) * b) ^ (k + 1)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * (a ^ k - b ^ k) + (n : ℝ) * b ^ k) (a ^ k - b ^ k) x := by
    simpa using ((hasDerivAt_id x).mul_const (a ^ k - b ^ k)).add_const ((n : ℝ) * b ^ k)
  have hbase : HasDerivAt (fun t : ℝ ↦ t * (a - b) + (n : ℝ) * b) (a - b) x := by
    simpa using ((hasDerivAt_id x).mul_const (a - b)).add_const ((n : ℝ) * b)
  have hdiv : HasDerivAt (powerSumEnvelope n k a b) _ x :=
    h1.div (hbase.pow k) (pow_ne_zero k hden_pos.ne')
  refine hdiv.congr_deriv ?_
  have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
  have hcrit : ((k - 1 : ℕ) : ℝ) * (a - b) * (a ^ k - b ^ k) * powerSumCritPoint n k a b =
      (a ^ k - b ^ k) * (n : ℝ) * b - (k : ℝ) * (n : ℝ) * (a - b) * b ^ k := by
    rw [powerSumCritPoint_def, mul_div_cancel₀ _ (powerSumCritPoint_den_pos hk ha hab).ne']
  let D := x * (a - b) + (n : ℝ) * b
  have hD_pow : D ^ k = D * D ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  have hD_pow2 : (D ^ k) ^ 2 = D ^ (k + 1) * D ^ (k - 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hnum_id : (a ^ k - b ^ k) * D ^ k -
      (x * (a ^ k - b ^ k) + (n : ℝ) * b ^ k) * ((k : ℝ) * D ^ (k - 1) * (a - b)) =
      (((k - 1 : ℕ) : ℝ) * (a - b) * (a ^ k - b ^ k) *
        (powerSumCritPoint n k a b - x)) * D ^ (k - 1) := by
    calc
      (a ^ k - b ^ k) * D ^ k -
          (x * (a ^ k - b ^ k) + (n : ℝ) * b ^ k) * ((k : ℝ) * D ^ (k - 1) * (a - b))
        = (((k - 1 : ℕ) : ℝ) * (a - b) * (a ^ k - b ^ k) * powerSumCritPoint n k a b -
            ((k - 1 : ℕ) : ℝ) * (a - b) * (a ^ k - b ^ k) * x) * D ^ (k - 1) := by
          rw [hcrit, hD_pow, hk_cast]; dsimp only [D]; ring
      _ = (((k - 1 : ℕ) : ℝ) * (a - b) * (a ^ k - b ^ k) *
            (powerSumCritPoint n k a b - x)) * D ^ (k - 1) := by ring
  change ((a ^ k - b ^ k) * D ^ k -
      (x * (a ^ k - b ^ k) + (n : ℝ) * b ^ k) * ((k : ℝ) * D ^ (k - 1) * (a - b))) /
      (D ^ k) ^ 2 =
    (((k - 1 : ℕ) : ℝ) * (a - b) * (a ^ k - b ^ k) *
      (powerSumCritPoint n k a b - x)) / D ^ (k + 1)
  rw [hnum_id, hD_pow2, mul_div_mul_right _ _ (pow_ne_zero (k - 1) hden_pos.ne')]

private lemma powerSumEnvelope_le_critPoint {n k : ℕ} {a b x : ℝ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b)
    (hx : x ∈ Set.Icc (0 : ℝ) (n : ℝ)) :
    powerSumEnvelope n k a b x ≤ powerSumEnvelope n k a b (powerSumCritPoint n k a b) := by
  let x₀ := powerSumCritPoint n k a b
  have hx₀_pos : 0 < x₀ := powerSumCritPoint_pos hn hk ha hab
  have hx₀_lt : x₀ < (n : ℝ) := powerSumCritPoint_lt hn hk ha hab
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) (n : ℝ), 0 < t * (a - b) + (n : ℝ) * b := fun t ht ↦ by
    have : 0 ≤ ((n : ℝ) - t) * (b - a) := mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hab).le
    exact (mul_pos hn_pos ha).trans_le (by linarith)
  have hcont : ContinuousOn (powerSumEnvelope n k a b) (Set.Icc (0 : ℝ) (n : ℝ)) := fun t ht ↦
    (hasDerivAt_powerSumEnvelope hk ha hab (hden_pos t ht)).continuousAt.continuousWithinAt
  have hcoeff_pos := powerSumCritPoint_den_pos hk ha hab
  rcases le_total x x₀ with hle | hge
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
      (hcont.mono (Set.Icc_subset_Icc_right hx₀_lt.le)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      ⟨hx.1, hle⟩ ⟨hx₀_pos.le, le_rfl⟩ hle
    · rw [interior_Icc] at ht
      exact (hasDerivAt_powerSumEnvelope hk ha hab
        (hden_pos t ⟨ht.1.le, ht.2.le.trans hx₀_lt.le⟩)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hasDerivAt_powerSumEnvelope hk ha hab
        (hden_pos t ⟨ht.1.le, ht.2.le.trans hx₀_lt.le⟩)).deriv]
      exact div_nonneg (mul_nonneg hcoeff_pos.le (sub_nonneg.mpr ht.2.le))
        (pow_nonneg (hden_pos t ⟨ht.1.le, ht.2.le.trans hx₀_lt.le⟩).le (k + 1))
  · refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ (n : ℝ))
      (hcont.mono (Set.Icc_subset_Icc_left hx₀_pos.le)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      ⟨le_rfl, hx₀_lt.le⟩ ⟨hge, hx.2⟩ hge
    · rw [interior_Icc] at ht
      exact (hasDerivAt_powerSumEnvelope hk ha hab
        (hden_pos t ⟨hx₀_pos.le.trans ht.1.le, ht.2.le⟩)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hasDerivAt_powerSumEnvelope hk ha hab
        (hden_pos t ⟨hx₀_pos.le.trans ht.1.le, ht.2.le⟩)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le (sub_nonpos.mpr ht.1.le))
        (pow_nonneg (hden_pos t ⟨hx₀_pos.le.trans ht.1.le, ht.2.le⟩).le (k + 1))

/-- First inequality of the power-sum ratio lemma: for $n \ge 2$, $k \ge 2$, $0 < a < b$, and
$x_i \in [a, b]$ for all $i \in \mathrm{Fin}\ n$,
$$\frac{\sum_{i=1}^n x_i^k}{\left(\sum_{i=1}^n x_i\right)^k} \le
  \frac{x_0 (a^k - b^k) + n b^k}{\left[x_0 (a - b) + n b\right]^k}.$$ -/
theorem lem_function_powerSumRatio_le_critPoint {n k : ℕ} {a b : ℝ} {x : Fin n → ℝ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b)
    (hx : ∀ i : Fin n, x i ∈ Set.Icc a b) :
    powerSumRatio k x ≤ powerSumEnvelope n k a b (powerSumCritPoint n k a b) := by
  have hn1 : 1 ≤ n := by omega
  have hba : 0 < b - a := sub_pos.mpr hab
  let lam : Fin n → ℝ := fun i ↦ (b - x i) / (b - a)
  let Lam : ℝ := ∑ i : Fin n, lam i
  have hlam0 : ∀ i : Fin n, 0 ≤ lam i := fun i ↦ div_nonneg (sub_nonneg.mpr (hx i).2) hba.le
  have hlam1 : ∀ i : Fin n, lam i ≤ 1 := fun i ↦ (div_le_one hba).mpr (by linarith [(hx i).1])
  have hxi_eq : ∀ i : Fin n, x i = lam i * a + (1 - lam i) * b := fun i ↦ by
    dsimp only [lam]; field_simp [hba.ne']; ring
  have hxi_pow : ∀ i : Fin n, (x i) ^ k ≤ lam i * (a ^ k - b ^ k) + b ^ k := fun i ↦ by
    have hconv := pow_convex_comb_le ha.le hab.le (hlam0 i) (hlam1 i) k
    rw [← hxi_eq i] at hconv; linarith
  have hsum_x : (∑ i : Fin n, x i) = Lam * (a - b) + (n : ℝ) * b := by
    calc
      (∑ i : Fin n, x i) = ∑ i : Fin n, (lam i * (a - b) + b) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hxi_eq i]; ring
      _ = Lam * (a - b) + (n : ℝ) * b := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  have hsum_pow : (∑ i : Fin n, (x i) ^ k) ≤ Lam * (a ^ k - b ^ k) + (n : ℝ) * b ^ k := by
    refine (Finset.sum_le_sum fun i _ ↦ hxi_pow i).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hLam_mem : Lam ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
    ⟨Finset.sum_nonneg fun i _ ↦ hlam0 i,
      (Finset.sum_le_sum fun i _ ↦ hlam1 i).trans_eq (by simp)⟩
  have hden_pos : 0 < Lam * (a - b) + (n : ℝ) * b := by
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast hn1
    have : 0 ≤ ((n : ℝ) - Lam) * (b - a) := mul_nonneg (sub_nonneg.mpr hLam_mem.2) hba.le
    exact (mul_pos hn_pos ha).trans_le (by linarith)
  have hle_env : powerSumRatio k x ≤ powerSumEnvelope n k a b Lam := by
    rw [powerSumRatio_def, powerSumEnvelope_def, hsum_x]
    exact div_le_div_of_nonneg_right hsum_pow (pow_pos hden_pos k).le
  exact hle_env.trans (powerSumEnvelope_le_critPoint hn1 hk ha hab hLam_mem)

/-- **$L^k / L^1$ power-sum ratio bound on $[a, b]^n \subset (0, 1)^n$**: for $n, k \ge 2$,
$0 < a < b < 1$, and $x_i \in [a, b]$ for all $i \in \mathrm{Fin}\ n$,
$$\frac{\sum_{i=1}^n x_i^k}{\left(\sum_{i=1}^n x_i\right)^k} \le
  \frac{x_0 (a^k - b^k) + n b^k}{\left[x_0 (a - b) + n b\right]^k} \le
  \frac{1}{(k - 1) n^{k - 1}} \sum_{t=1}^{k-1} \left(\frac{b}{a}\right)^t.$$ -/
theorem lem_function_powerSumRatio_bound {n k : ℕ} {a b : ℝ} {x : Fin n → ℝ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hx : ∀ i : Fin n, x i ∈ Set.Icc a b) :
    powerSumRatio k x ≤ powerSumEnvelope n k a b (powerSumCritPoint n k a b) ∧
      powerSumEnvelope n k a b (powerSumCritPoint n k a b) ≤
        (1 / (((k - 1 : ℕ) : ℝ) * (n : ℝ) ^ (k - 1))) *
          ∑ t ∈ Finset.Icc 1 (k - 1), (b / a) ^ t := by
  let w : Fin n → unitInterval := fun i ↦
    ⟨x i, ⟨ha.le.trans (hx i).1, (hx i).2.trans hb.le⟩⟩
  exact ⟨lem_function_powerSumRatio_le_critPoint hn hk ha hab
    (fun i ↦ (hx i : (w i : ℝ) ∈ Set.Icc a b)),
    lem_function_critPoint_le_geomSum (by omega) hk ha hab⟩

end PowerSumRatio

/-! ### 2. Rank-1 edge probability model and heterogeneity condition -/

section RankOneModel

/-- Rank-1 hyperedge probability profile $p_e = \prod_{i \in e} W_i$ associated to a vertex weight
vector `W : Fin N → unitInterval`. -/
@[nolint defsWithUnderscore] noncomputable def rankOneProb {m N : ℕ} (W : Fin N → unitInterval)
    (e : Hyperedge m N) : unitInterval :=
  ∏ i ∈ (e : Finset (Fin N)), W i

/-- Definitional unfolding of `rankOneProb`. -/
theorem rankOneProb_def {m N : ℕ} (W : Fin N → unitInterval) (e : Hyperedge m N) :
    rankOneProb W e = ∏ i ∈ (e : Finset (Fin N)), W i := by rfl

/-- Real coercion of `rankOneProb W e` as the product $\prod_{i \in e} W_i$. -/
@[simp, grind =]
theorem coe_rankOneProb {m N : ℕ} (W : Fin N → unitInterval) (e : Hyperedge m N) :
    (rankOneProb W e : ℝ) = ∏ i ∈ (e : Finset (Fin N)), (W i : ℝ) := by
  rw [rankOneProb_def]
  induction (e : Finset (Fin N)) using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.prod_insert ha, ih]

/-- Maximum vertex weight $W_{\max} = \max_{1 \le i \le N} W_i$ (and `0` when `N = 0`). -/
@[nolint defsWithUnderscore] noncomputable def wMax {N : ℕ} (W : Fin N → unitInterval) : ℝ :=
  sSup (Set.range fun i : Fin N ↦ (W i : ℝ))

/-- Definitional unfolding of `wMax`. -/
theorem wMax_def {N : ℕ} (W : Fin N → unitInterval) :
    wMax W = sSup (Set.range fun i : Fin N ↦ (W i : ℝ)) := by rfl

/-- Minimum vertex weight $W_{\min} = \min_{1 \le i \le N} W_i$ (and `0` when `N = 0`). -/
@[nolint defsWithUnderscore] noncomputable def wMin {N : ℕ} (W : Fin N → unitInterval) : ℝ :=
  sInf (Set.range fun i : Fin N ↦ (W i : ℝ))

/-- Definitional unfolding of `wMin`. -/
theorem wMin_def {N : ℕ} (W : Fin N → unitInterval) :
    wMin W = sInf (Set.range fun i : Fin N ↦ (W i : ℝ)) := by rfl

/-- `wMin W` is nonnegative. -/
theorem wMin_nonneg {N : ℕ} (W : Fin N → unitInterval) : 0 ≤ wMin W := by
  rw [wMin_def]; refine Real.sInf_nonneg ?_; rintro _ ⟨i, rfl⟩; exact unitInterval.nonneg (W i)

/-- `wMax W` is nonnegative. -/
theorem wMax_nonneg {N : ℕ} (W : Fin N → unitInterval) : 0 ≤ wMax W := by
  rw [wMax_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨i, rfl⟩; exact unitInterval.nonneg (W i)

/-- `wMax W` is at most `1`. -/
theorem wMax_le_one {N : ℕ} (W : Fin N → unitInterval) : wMax W ≤ 1 := by
  rw [wMax_def]; refine Real.sSup_le ?_ zero_le_one; rintro _ ⟨i, rfl⟩
  exact unitInterval.le_one (W i)

/-- Every vertex weight `W i` is at least `wMin W`. -/
theorem wMin_le {N : ℕ} (W : Fin N → unitInterval) (i : Fin N) :
    wMin W ≤ (W i : ℝ) := by
  rw [wMin_def]; exact csInf_le (Set.toFinite _).bddBelow (Set.mem_range_self i)

/-- Every vertex weight `W i` is at most `wMax W`. -/
theorem le_wMax {N : ℕ} (W : Fin N → unitInterval) (i : Fin N) :
    (W i : ℝ) ≤ wMax W := by
  rw [wMax_def]; exact le_csSup (Set.toFinite _).bddAbove (Set.mem_range_self i)

private lemma le_wMin_of_forall_le {N : ℕ} (hN : 0 < N) {W : Fin N → unitInterval} {c : ℝ}
    (hc : ∀ i : Fin N, c ≤ (W i : ℝ)) : c ≤ wMin W := by
  let i₀ : Fin N := ⟨0, hN⟩
  rw [wMin_def]; refine le_csInf ⟨(W i₀ : ℝ), Set.mem_range_self i₀⟩ ?_
  rintro _ ⟨i, rfl⟩; exact hc i

private lemma wMax_le_of_forall_le {N : ℕ} (hN : 0 < N) {W : Fin N → unitInterval} {c : ℝ}
    (hc : ∀ i : Fin N, (W i : ℝ) ≤ c) : wMax W ≤ c := by
  let i₀ : Fin N := ⟨0, hN⟩
  rw [wMax_def]; refine csSup_le ⟨(W i₀ : ℝ), Set.mem_range_self i₀⟩ ?_
  rintro _ ⟨i, rfl⟩; exact hc i

/-- When `0 < N` and every vertex weight is strictly positive, `wMin W > 0`. -/
theorem wMin_pos_of_forall_pos {N : ℕ} (hN : 0 < N) {W : Fin N → unitInterval}
    (hW : ∀ i : Fin N, 0 < (W i : ℝ)) : 0 < wMin W := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rcases (Set.toFinite _).isCompact.sInf_mem (Set.range_nonempty fun i : Fin N ↦ (W i : ℝ)) with
    ⟨i, hi⟩
  rw [wMin_def, ← hi]; exact hW i

private lemma wMin_pow_le_coe_rankOneProb {m N : ℕ} (W : Fin N → unitInterval)
    (e : Hyperedge m N) : (wMin W) ^ m ≤ (rankOneProb W e : ℝ) := by
  rw [coe_rankOneProb]
  calc
    (wMin W) ^ m = ∏ _i ∈ (e : Finset (Fin N)), wMin W := by
      rw [Finset.prod_const, card_coe_hyperedge]
    _ ≤ ∏ i ∈ (e : Finset (Fin N)), (W i : ℝ) := by
      gcongr with i
      · exact fun _ _ ↦ wMin_nonneg W
      · exact wMin_le W i

private lemma coe_rankOneProb_le_wMax_pow {m N : ℕ} (W : Fin N → unitInterval)
    (e : Hyperedge m N) : (rankOneProb W e : ℝ) ≤ (wMax W) ^ m := by
  rw [coe_rankOneProb]
  calc
    ∏ i ∈ (e : Finset (Fin N)), (W i : ℝ) ≤ ∏ _i ∈ (e : Finset (Fin N)), wMax W := by
      gcongr with i
      · exact fun j _ ↦ unitInterval.nonneg (W j)
      · exact le_wMax W i
    _ = (wMax W) ^ m := by rw [Finset.prod_const, card_coe_hyperedge]

/-- Lower bound $\binom{|D|}{m} W_{\min}^m \le \mathbb{E}_0[A_D]$ under `rankOneProb W`. -/
theorem nullExpectedEdges_rankOneProb_ge_choose_mul_wMin_pow {m N : ℕ}
    (W : Fin N → unitInterval) (D : Finset (Fin N)) :
    (D.card.choose m : ℝ) * (wMin W) ^ m ≤ nullExpectedEdges (m := m) (rankOneProb W) D := by
  rw [nullExpectedEdges_def, show (D.card.choose m : ℝ) * (wMin W) ^ m =
    ∑ _e ∈ subHyperedges m D, (wMin W) ^ m by
      rw [Finset.sum_const, nsmul_eq_mul, card_subHyperedges]]
  exact Finset.sum_le_sum fun e _ ↦ wMin_pow_le_coe_rankOneProb W e

/-- Upper bound $\mathbb{E}_0[A_D] \le \binom{|D|}{m} W_{\max}^m$ under `rankOneProb W`. -/
theorem nullExpectedEdges_rankOneProb_le_choose_mul_wMax_pow {m N : ℕ}
    (W : Fin N → unitInterval) (D : Finset (Fin N)) :
    nullExpectedEdges (m := m) (rankOneProb W) D ≤ (D.card.choose m : ℝ) * (wMax W) ^ m := by
  rw [nullExpectedEdges_def]
  refine (Finset.sum_le_sum fun e _ ↦ coe_rankOneProb_le_wMax_pow W e).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_subHyperedges]

/-- When `m ≤ D.card`, the edge rate $\mu_{D, m}$ under `rankOneProb W` is at least $W_{\min}^m$. -/
theorem edgeRate_rankOneProb_ge_wMin_pow {m N : ℕ} (W : Fin N → unitInterval)
    {D : Finset (Fin N)} (hD : m ≤ D.card) :
    (wMin W) ^ m ≤ edgeRate (m := m) (rankOneProb W) D := by
  have hchoose_pos : 0 < (D.card.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hD
  rw [edgeRate_def, le_div_iff₀ hchoose_pos, mul_comm]
  exact nullExpectedEdges_rankOneProb_ge_choose_mul_wMin_pow W D

/-- The edge rate $\mu_{D, m}$ under `rankOneProb W` is at most $W_{\max}^m$. -/
theorem edgeRate_rankOneProb_le_wMax_pow {m N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : edgeRate (m := m) (rankOneProb W) D ≤ (wMax W) ^ m := by
  by_cases hD : m ≤ D.card
  · have hchoose_pos : 0 < (D.card.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hD
    rw [edgeRate_def, div_le_iff₀ hchoose_pos, mul_comm]
    exact nullExpectedEdges_rankOneProb_le_choose_mul_wMax_pow W D
  · rw [edgeRate_eq_zero_of_card_lt (rankOneProb W) (lt_of_not_ge hD)]
    exact pow_nonneg (wMax_nonneg W) m

/-- Rank-1 heterogeneity condition:
$$\left(\frac{W_{\max}}{W_{\min}}\right)^m =
  o\!\left(n^{\frac{m}{m + 1}} \wedge
    \left[W_{\min}^m \left(\frac{N}{n}\right)^{m - 1 - \delta_m}\right]\right)$$
with $\delta_m = 0$ for even $m$ and $\delta_m \in (0, 1)$ for odd $m$. -/
@[nolint defsWithUnderscore] def RankOneHeterogeneityCond {m : ℕ} {N : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) (n : ℕ → ℕ) (δm : ℝ) : Prop :=
  (if Even m then δm = 0 else δm ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ᶠ k in Filter.atTop, 0 < wMin (W k)) ∧
    Filter.Tendsto
      (fun k ↦ (wMax (W k) / wMin (W k)) ^ m /
        min ((n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)))
          ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm)))
      Filter.atTop (nhds 0)

/-- Definitional unfolding of `RankOneHeterogeneityCond`. -/
theorem rankOneHeterogeneityCond_def {m : ℕ} {N : ℕ → ℕ}
    (W : ∀ k, Fin (N k) → unitInterval) (n : ℕ → ℕ) (δm : ℝ) :
    RankOneHeterogeneityCond (m := m) W n δm =
      ((if Even m then δm = 0 else δm ∈ Set.Ioo (0 : ℝ) 1) ∧
        (∀ᶠ k in Filter.atTop, 0 < wMin (W k)) ∧
        Filter.Tendsto
          (fun k ↦ (wMax (W k) / wMin (W k)) ^ m /
            min ((n k : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)))
              ((wMin (W k)) ^ m * ((N k : ℝ) / (n k : ℝ)) ^ ((m : ℝ) - 1 - δm)))
          Filter.atTop (nhds 0)) := by rfl

/-- Polynomial vertex weight profile $W_i = ((i + 1) / N)^{1 / (k (m + 1))}$ on 1-indexed vertices
$i + 1 \in \{1, \dots, N\}$. -/
@[nolint defsWithUnderscore]
noncomputable def polyWeightExample (m k N : ℕ) (i : Fin N) : unitInterval :=
  ⟨(((i : ℕ) + 1 : ℝ) / (N : ℝ)) ^ (1 / ((k : ℝ) * ((m : ℝ) + 1))),
    ⟨Real.rpow_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg N)) _,
      Real.rpow_le_one (div_nonneg (by positivity) (Nat.cast_nonneg N))
        (div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_of_lt i.2) (Nat.cast_nonneg N))
        (by positivity)⟩⟩

/-- Real coercion of `polyWeightExample m k N i`. -/
@[simp, grind =]
theorem coe_polyWeightExample (m k N : ℕ) (i : Fin N) :
    (polyWeightExample m k N i : ℝ) =
      (((i : ℕ) + 1 : ℝ) / (N : ℝ)) ^ (1 / ((k : ℝ) * ((m : ℝ) + 1))) := by rfl

/-- For $N \ge 1$, the maximum weight of `polyWeightExample m k N` is $1$ (attained at vertex
$N - 1$). -/
theorem wMax_polyWeightExample (m k : ℕ) {N : ℕ} (hN : 0 < N) :
    wMax (polyWeightExample m k N) = 1 := by
  apply le_antisymm (wMax_le_one _)
  let i_max : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hcast : ((i_max : ℕ) + 1 : ℝ) = (N : ℝ) := by
    dsimp only [i_max]; exact_mod_cast Nat.sub_add_cancel hN
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  refine (le_wMax _ i_max).trans' ?_
  rw [coe_polyWeightExample, hcast, div_self hN_ne, Real.one_rpow]

/-- For $N \ge 1$, the minimum weight of `polyWeightExample m k N` is
$(1 / N)^{1 / (k (m + 1))}$ (attained at vertex $0$). -/
theorem wMin_polyWeightExample (m k : ℕ) {N : ℕ} (hN : 0 < N) :
    wMin (polyWeightExample m k N) =
      (1 / (N : ℝ)) ^ (1 / ((k : ℝ) * ((m : ℝ) + 1))) := by
  let i_min : Fin N := ⟨0, hN⟩
  apply le_antisymm ((wMin_le _ i_min).trans_eq (by simp [i_min]))
  refine le_wMin_of_forall_le hN fun i ↦ ?_
  rw [coe_polyWeightExample]
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos (i : ℕ)) (Nat.cast_nonneg N))
    (by positivity)

/-- For $N \ge 1$, the $m$-th power of the maximum-to-minimum weight ratio for
`polyWeightExample m k N` equals $N^{m / (k (m + 1))}$. -/
theorem wMax_div_wMin_pow_polyWeightExample (m k : ℕ) {N : ℕ} (hN : 0 < N) :
    (wMax (polyWeightExample m k N) / wMin (polyWeightExample m k N)) ^ m =
      (N : ℝ) ^ ((m : ℝ) / ((k : ℝ) * ((m : ℝ) + 1))) := by
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  let α : ℝ := 1 / ((k : ℝ) * ((m : ℝ) + 1))
  rw [wMax_polyWeightExample m k hN, wMin_polyWeightExample m k hN]
  change (1 / (1 / (N : ℝ)) ^ α) ^ m = (N : ℝ) ^ ((m : ℝ) / ((k : ℝ) * ((m : ℝ) + 1)))
  rw [one_div ((N : ℝ)), Real.inv_rpow hN_pos.le, one_div, inv_inv,
    ← Real.rpow_natCast ((N : ℝ) ^ α) m, ← Real.rpow_mul hN_pos.le]
  congr 1; dsimp only [α]; ring

/-- For the polynomial weight example $W_i = ((i + 1) / N)^{1 / (k (m + 1))}$ with $m \ge 1$,
$k \ge 4$, and $n(N) = \lfloor \sqrt{N} \rfloor$,
$$\frac{(W_{\max} / W_{\min})^m}{n(N)^{m / (m + 1)}} \to 0 \quad \text{as } N \to \infty.$$ -/
theorem tendsto_polyWeightExample_ratio_div_sqrt_rpow {m k : ℕ}
    (hm : 1 ≤ m) (hk : 4 ≤ k) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (wMax (polyWeightExample m k N) / wMin (polyWeightExample m k N)) ^ m /
          (Nat.sqrt N : ℝ) ^ ((m : ℝ) / ((m : ℝ) + 1)))
      Filter.atTop (nhds 0) := by
  let β : ℝ := (m : ℝ) / ((m : ℝ) + 1)
  let γ : ℝ := β * (1 / 2 - 1 / (k : ℝ))
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hβ_pos : 0 < β := div_pos hm_pos (by positivity)
  have hγ_pos : 0 < γ := by
    have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hdiv : 1 / (k : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hk4
    exact mul_pos hβ_pos (by linarith)
  have hbound_tendsto :
      Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ β * ((N : ℝ) ^ (-γ))) Filter.atTop (nhds 0) := by
    simpa using
      ((tendsto_rpow_neg_atTop hγ_pos).comp tendsto_natCast_atTop_atTop).const_mul ((2 : ℝ) ^ β)
  refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦
    div_nonneg (pow_nonneg (div_nonneg (wMax_nonneg _) (wMin_nonneg _)) m)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hbound_tendsto
  filter_upwards [Filter.eventually_ge_atTop 4] with N hN
  have hN_pos : 0 < N := by omega
  have hN_rpos : 0 < (N : ℝ) := by exact_mod_cast hN_pos
  rw [wMax_div_wMin_pow_polyWeightExample m k hN_pos]
  have hsqrt_ge : (N : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (Nat.sqrt N : ℝ) := by
    have hlt : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' N
    have hsqrt_lt : Real.sqrt (N : ℝ) < (Nat.sqrt N : ℝ) + 1 := by
      have hpos : 0 ≤ (Nat.sqrt N : ℝ) + 1 := by positivity
      simpa [Real.sqrt_sq hpos] using Real.sqrt_lt_sqrt hN_rpos.le hlt
    have hsqrt_ge2 : (2 : ℝ) ≤ (Nat.sqrt N : ℝ) := by
      have : 2 ≤ Nat.sqrt N := by rw [Nat.le_sqrt]; omega
      exact_mod_cast this
    rw [← Real.sqrt_eq_rpow]; linarith
  have hhalf_pos : 0 < (N : ℝ) ^ (1 / 2 : ℝ) / 2 :=
    div_pos (Real.rpow_pos_of_pos hN_rpos _) (by norm_num)
  refine (div_le_div_of_nonneg_left (Real.rpow_nonneg hN_rpos.le _)
    (Real.rpow_pos_of_pos hhalf_pos β)
    (Real.rpow_le_rpow hhalf_pos.le hsqrt_ge hβ_pos.le)).trans_eq ?_
  rw [Real.div_rpow (Real.rpow_nonneg hN_rpos.le _) (by norm_num) β,
    div_div_eq_mul_div, mul_comm _ ((2 : ℝ) ^ β), mul_div_assoc,
    ← Real.rpow_mul hN_rpos.le, ← Real.rpow_sub hN_rpos]
  congr 2; dsimp only [γ, β]
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  field_simp [hm1_ne, hk_ne]; ring

end RankOneModel

/-! ### 3. Algebraic rank-1 decompositions -/

section WeightSumDecompositions

/-- Vertex weight sum $W_D = \sum_{i \in D} W_i$ on a vertex subset `D : Finset (Fin N)`. -/
@[nolint defsWithUnderscore]
def weightSum {N : ℕ} (W : Fin N → unitInterval) (D : Finset (Fin N)) : ℝ :=
  ∑ i ∈ D, (W i : ℝ)

/-- Definitional unfolding of `weightSum`. -/
theorem weightSum_def {N : ℕ} (W : Fin N → unitInterval) (D : Finset (Fin N)) :
    weightSum W D = ∑ i ∈ D, (W i : ℝ) := by rfl

/-- `weightSum W D` is nonnegative. -/
theorem weightSum_nonneg {N : ℕ} (W : Fin N → unitInterval) (D : Finset (Fin N)) :
    0 ≤ weightSum W D :=
  Finset.sum_nonneg fun i _ ↦ unitInterval.nonneg (W i)

private lemma card_mul_wMin_le_weightSum {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : (D.card : ℝ) * wMin W ≤ weightSum W D := by
  rw [weightSum_def]
  calc
    (D.card : ℝ) * wMin W = ∑ _i ∈ D, wMin W := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ D, (W i : ℝ) := Finset.sum_le_sum fun i _ ↦ wMin_le W i

/-- Identity $2 \sum_{i \in D} W_i = \sum_{i \in \mathcal{V}} W_i -
(\sum_{i \in D^c} W_i - \sum_{i \in D} W_i)$. -/
theorem two_mul_weightSum_eq {N : ℕ} (W : Fin N → unitInterval) (D : Finset (Fin N)) :
    2 * weightSum W D =
      weightSum W Finset.univ - (weightSum W Dᶜ - weightSum W D) := by
  have h : weightSum W D + weightSum W Dᶜ = weightSum W Finset.univ := by
    simp only [weightSum_def]; exact Finset.sum_add_sum_compl D (fun i : Fin N ↦ (W i : ℝ))
  linarith

/-- Non-injective (diagonal) ordered-tuple weight sum
$$\sum_{\substack{i_1, \dots, i_m \in D \\ |\{i_1, \dots, i_m\}| \le m - 1}}
  W_{i_1} \cdots W_{i_m}$$
over all $m$-tuples in $D^m$ with at least one repeated coordinate. -/
@[nolint defsWithUnderscore] def nonInjectiveWeightSum (m : ℕ) {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) : ℝ :=
  ∑ idx ∈ (Fintype.piFinset fun _ : Fin m ↦ D).filter (fun idx ↦ ¬Function.Injective idx),
    ∏ j : Fin m, (W (idx j) : ℝ)

/-- Definitional unfolding of `nonInjectiveWeightSum`. -/
theorem nonInjectiveWeightSum_def (m : ℕ) {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) :
    nonInjectiveWeightSum m W D =
      ∑ idx ∈ (Fintype.piFinset fun _ : Fin m ↦ D).filter
        (fun idx ↦ ¬Function.Injective idx),
        ∏ j : Fin m, (W (idx j) : ℝ) := by rfl

/-- `nonInjectiveWeightSum m W D` is nonnegative. -/
theorem nonInjectiveWeightSum_nonneg (m : ℕ) {N : ℕ} (W : Fin N → unitInterval)
    (D : Finset (Fin N)) :
    0 ≤ nonInjectiveWeightSum m W D :=
  Finset.sum_nonneg fun idx _ ↦ Finset.prod_nonneg fun j _ ↦ unitInterval.nonneg (W (idx j))

private lemma card_image_univ_eq_iff_injective' {m N : ℕ} (idx : Fin m → Fin N) :
    (Finset.univ.image idx).card = m ↔ Function.Injective idx := by
  simpa [Set.injOn_univ] using
    (Finset.card_image_iff (s := (Finset.univ : Finset (Fin m))) (f := idx))

/-- For $m \ge 1$, an index tuple `idx : Fin m → Fin N` has image cardinality at most $m - 1$
if and only if `idx` is not injective. -/
theorem card_image_univ_le_sub_one_iff_not_injective {m N : ℕ} (hm : 1 ≤ m)
    (idx : Fin m → Fin N) :
    (Finset.univ.image idx).card ≤ m - 1 ↔ ¬Function.Injective idx := by
  rw [← card_image_univ_eq_iff_injective']
  have hle : (Finset.univ.image idx).card ≤ m := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := idx)
  omega

private lemma card_piFinset_filter_image_eq_factorial' {m N : ℕ} (D e : Finset (Fin N))
    (heD : e ⊆ D) (he : e.card = m) :
    ((Fintype.piFinset fun _ : Fin m ↦ D).filter
      fun idx : Fin m → Fin N ↦ Finset.univ.image idx = e).card = m.factorial := by
  let F := (Fintype.piFinset fun _ : Fin m ↦ D).filter
    fun idx : Fin m → Fin N ↦ Finset.univ.image idx = e
  change F.card = m.factorial; rw [← Fintype.card_coe]
  have hbij : ∀ idx : F, Function.Bijective (fun i : Fin m ↦ (⟨idx.1 i, by
      rw [← (Finset.mem_filter.mp idx.2).2]
      exact Finset.mem_image_of_mem idx.1 (Finset.mem_univ i)⟩ : e)) := fun idx ↦ by
    have hinj : Function.Injective idx.1 :=
      (card_image_univ_eq_iff_injective' idx.1).mp (Eq.symm (Finset.mem_filter.mp idx.2).2 ▸ he)
    rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, Fintype.card_coe, he]
    exact ⟨fun i j hij ↦ hinj (Subtype.ext_iff.mp hij), rfl⟩
  let toEquiv : F → (Fin m ≃ e) := fun idx ↦ Equiv.ofBijective _ (hbij idx)
  let ofEquiv : (Fin m ≃ e) → F := fun τ ↦ ⟨fun i ↦ (τ i : Fin N), by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i ↦ heD (τ i).2, ?_⟩
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (τ i).2, fun hv ↦ ⟨Equiv.symm τ ⟨v, hv⟩, by simp⟩⟩⟩
  have hEquiv : F ≃ (Fin m ≃ e) :=
    { toFun := toEquiv, invFun := ofEquiv,
      left_inv := fun idx ↦ by ext i; simp [toEquiv, ofEquiv],
      right_inv := fun τ ↦ by ext i; simp [toEquiv, ofEquiv] }
  have hev : e ≃ Fin m := Fintype.equivOfCardEq (by rw [Fintype.card_coe, he, Fintype.card_fin])
  calc
    Fintype.card F = Fintype.card (Fin m ≃ e) := Fintype.card_congr hEquiv
    _ = Fintype.card (Equiv.Perm (Fin m)) :=
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) hev)
    _ = m.factorial := by rw [Fintype.card_perm, Fintype.card_fin]

/-- **Exact ordered-tuple expansion of $(\sum_{i \in D} W_i)^m$**:
$$\left(\sum_{i \in D} W_i\right)^m =
  m! \, \mathbb{E}_0[A_D] +
  \sum_{\substack{i_1, \dots, i_m \in D \\ |\{i_1, \dots, i_m\}| \le m - 1}}
    W_{i_1} \cdots W_{i_m}.$$ -/
theorem weightSum_pow_eq_factorial_mul_nullExpectedEdges_add (m : ℕ) {N : ℕ}
    (W : Fin N → unitInterval) (D : Finset (Fin N)) :
    (weightSum W D) ^ m =
      (m.factorial : ℝ) * nullExpectedEdges (m := m) (rankOneProb W) D +
        nonInjectiveWeightSum m W D := by
  let P := Fintype.piFinset (fun _ : Fin m ↦ D)
  have hpow : (weightSum W D) ^ m = ∑ idx ∈ P, ∏ j : Fin m, (W (idx j) : ℝ) := by
    calc
      (weightSum W D) ^ m = ∏ _j : Fin m, ∑ i ∈ D, (W i : ℝ) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, weightSum_def]
      _ = ∑ idx ∈ P, ∏ j : Fin m, (W (idx j) : ℝ) :=
        Finset.prod_univ_sum (fun _ : Fin m ↦ D) (fun (_ : Fin m) (i : Fin N) ↦ (W i : ℝ))
  rw [hpow, ← Finset.sum_filter_add_sum_filter_not P (fun idx ↦ Function.Injective idx)]
  congr 1
  let Pinj := P.filter (fun idx ↦ Function.Injective idx)
  change (∑ idx ∈ Pinj, ∏ j : Fin m, (W (idx j) : ℝ)) =
    (m.factorial : ℝ) * nullExpectedEdges (m := m) (rankOneProb W) D
  let E : Finset (Finset (Fin N)) := D.powersetCard m
  have hmaps : ∀ idx ∈ Pinj, Finset.univ.image idx ∈ E := fun idx hidx ↦ by
    rcases Finset.mem_filter.mp hidx with ⟨hP, hinj⟩
    rw [Finset.mem_powersetCard]
    refine ⟨fun v hv ↦ ?_, (card_image_univ_eq_iff_injective' idx).mpr hinj⟩
    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    exact (Fintype.mem_piFinset.mp hP) j
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ e ∈ E,
      (∑ idx ∈ Pinj.filter (fun idx ↦ Finset.univ.image idx = e),
        ∏ j : Fin m, (W (idx j) : ℝ)) = (m.factorial : ℝ) * ∏ i ∈ e, (W i : ℝ) := by
    intro e he; rcases Finset.mem_powersetCard.mp he with ⟨heD, he_card⟩
    have hfilter_eq : Pinj.filter (fun idx ↦ Finset.univ.image idx = e) =
        P.filter (fun idx ↦ Finset.univ.image idx = e) := by
      ext idx; simp only [Pinj, Finset.mem_filter]
      exact ⟨fun ⟨⟨hP, _⟩, heq⟩ ↦ ⟨hP, heq⟩, fun ⟨hP, heq⟩ ↦
        ⟨⟨hP, (card_image_univ_eq_iff_injective' idx).mp (heq ▸ he_card)⟩, heq⟩⟩
    have hterm : ∀ idx ∈ Pinj.filter (fun idx ↦ Finset.univ.image idx = e),
        (∏ j : Fin m, (W (idx j) : ℝ)) = ∏ i ∈ e, (W i : ℝ) := fun idx hidx ↦ by
      rcases Finset.mem_filter.mp hidx with ⟨hPinj, heq⟩
      have hinj : Function.Injective idx := (Finset.mem_filter.mp hPinj).2
      rw [← heq, Finset.prod_image (fun x _ y _ hxy ↦ hinj hxy)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hfilter_eq,
      card_piFinset_filter_image_eq_factorial' D e heD he_card]
  rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum]
  congr 1; dsimp only [E]
  rw [nullExpectedEdges_def, ← map_val_subHyperedges m D, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ ↦ by simp

/-- Upper bound $m! \, \mathbb{E}_0[A_D] \le (\sum_{i \in D} W_i)^m$. -/
theorem factorial_mul_nullExpectedEdges_le_weightSum_pow (m : ℕ) {N : ℕ}
    (W : Fin N → unitInterval) (D : Finset (Fin N)) :
    (m.factorial : ℝ) * nullExpectedEdges (m := m) (rankOneProb W) D ≤ (weightSum W D) ^ m := by
  rw [weightSum_pow_eq_factorial_mul_nullExpectedEdges_add]
  linarith [nonInjectiveWeightSum_nonneg m W D]

private lemma sum_piFinset_eq_last_coord (m : ℕ) {N : ℕ}
    (W : Fin N → unitInterval) (D : Finset (Fin N)) (r : Fin (m + 1)) :
    (∑ idx ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ D),
      (W (idx r) : ℝ) * ∏ j : Fin (m + 1), (W (idx j) : ℝ)) =
    (∑ i ∈ D, (W i : ℝ) ^ 2) * (weightSum W D) ^ m := by
  let P := Fintype.piFinset (fun _ : Fin (m + 1) ↦ D)
  have hterm : ∀ idx ∈ P,
      (W (idx r) : ℝ) * (∏ j : Fin (m + 1), (W (idx j) : ℝ)) =
        ∏ j : Fin (m + 1), (if j = r then (W (idx j) : ℝ) ^ 2 else (W (idx j) : ℝ)) := by
    intro idx _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ
        (fun j : Fin (m + 1) ↦ if j = r then (W (idx j) : ℝ) ^ 2 else (W (idx j) : ℝ))
        (Finset.mem_univ r)]
    simp only [↓reduceIte, sq, mul_assoc]
    congr 2; refine Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.prod_univ_sum (fun _ : Fin (m + 1) ↦ D)
      (fun (j : Fin (m + 1)) (i : Fin N) ↦ if j = r then (W i : ℝ) ^ 2 else (W i : ℝ)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
  simp only [↓reduceIte]; congr 1
  have hother : ∀ j ∈ Finset.univ.erase r,
      (∑ i ∈ D, if j = r then (W i : ℝ) ^ 2 else (W i : ℝ)) = weightSum W D :=
    fun j hj ↦ by simp [Finset.ne_of_mem_erase hj, weightSum_def]
  rw [Finset.prod_congr rfl hother, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]

/-- **Upper bound on the non-injective weight sum**: for $m \ge 2$,
$$\sum_{\substack{i_1, \dots, i_m \in D \\ |\{i_1, \dots, i_m\}| \le m - 1}}
  W_{i_1} \cdots W_{i_m} \le
  \binom{m}{2} \left(\sum_{i \in D} W_i^2\right) \left(\sum_{i \in D} W_i\right)^{m - 2}.$$ -/
theorem nonInjectiveWeightSum_le_choose_two_mul {m N : ℕ} (hm : 2 ≤ m)
    (W : Fin N → unitInterval) (D : Finset (Fin N)) :
    nonInjectiveWeightSum m W D ≤
      (m.choose 2 : ℝ) * (∑ i ∈ D, (W i : ℝ) ^ 2) * (weightSum W D) ^ (m - 2) := by
  obtain ⟨k, hm_eq⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm] at hm_eq; subst hm_eq; clear hm
  induction k with
  | zero =>
    change nonInjectiveWeightSum 2 W D ≤
      (Nat.choose 2 2 : ℝ) * (∑ i ∈ D, (W i : ℝ) ^ 2) * (weightSum W D) ^ 0
    simp only [Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one]
    let P2 := Fintype.piFinset (fun _ : Fin 2 ↦ D)
    have hfilter : P2.filter (fun idx : Fin 2 → Fin N ↦ ¬Function.Injective idx) =
        P2.filter (fun idx : Fin 2 → Fin N ↦ idx 0 = idx 1) := by
      ext idx; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
      refine ⟨fun hnot ↦ ?_, fun heq hinj ↦ Fin.zero_ne_one (hinj heq)⟩
      by_contra hne; apply hnot; intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rfl
      · rw [Fin.eq_zero j'] at hij; exact absurd hij hne
      · rw [Fin.eq_zero i'] at hij; exact absurd hij.symm hne
      · rw [Fin.eq_zero i', Fin.eq_zero j']
    rw [nonInjectiveWeightSum_def]
    change (∑ idx ∈ P2.filter (fun idx ↦ ¬Function.Injective idx),
        ∏ j : Fin 2, (W (idx j) : ℝ)) ≤ ∑ i ∈ D, (W i : ℝ) ^ 2
    rw [hfilter]
    refine (Finset.sum_bij (fun idx _ ↦ idx 0)
      (fun idx hidx ↦ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hidx).1) 0) ?_ ?_ ?_).le
    · intro idx₁ h₁ idx₂ h₂ h0
      have heq₁ : idx₁ 0 = idx₁ 1 := (Finset.mem_filter.mp h₁).2
      have heq₂ : idx₂ 0 = idx₂ 1 := (Finset.mem_filter.mp h₂).2
      funext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact h0
      · rw [Fin.eq_zero j']; change idx₁ 1 = idx₂ 1; rw [← heq₁, ← heq₂, h0]
    · intro i hi; refine ⟨fun _ ↦ i, ?_, rfl⟩
      rw [Finset.mem_filter, Fintype.mem_piFinset]; exact ⟨fun _ ↦ hi, rfl⟩
    · intro idx hidx; rw [Fin.prod_univ_two, ← (Finset.mem_filter.mp hidx).2, sq]
  | succ k ih =>
    simp only [Nat.add_sub_cancel_right] at ih ⊢
    let m' := k + 2
    change nonInjectiveWeightSum (m' + 1) W D ≤
      ((m' + 1).choose 2 : ℝ) * (∑ i ∈ D, (W i : ℝ) ^ 2) * (weightSum W D) ^ (k + 1)
    let P_succ := Fintype.piFinset (fun _ : Fin (m' + 1) ↦ D)
    let P := Fintype.piFinset (fun _ : Fin m' ↦ D)
    let snoc (idx' : Fin m' → Fin N) (a : Fin N) : Fin (m' + 1) → Fin N :=
      Fin.snoc (α := fun _ ↦ Fin N) idx' a
    have hsplit_sum : ∀ f : (Fin (m' + 1) → Fin N) → ℝ,
        (∑ idx ∈ P_succ, f idx) = ∑ idx' ∈ P, ∑ a ∈ D, f (snoc idx' a) := fun f ↦ by
      let ev : (Fin m' → Fin N) × Fin N ≃ (Fin (m' + 1) → Fin N) :=
        { toFun := fun p ↦ snoc p.1 p.2, invFun := fun idx ↦ (Fin.init idx, idx (Fin.last m')),
          left_inv := fun p ↦ Prod.ext (Fin.init_snoc (α := fun _ ↦ Fin N) p.2 p.1)
            (Fin.snoc_last (α := fun _ ↦ Fin N) p.2 p.1),
          right_inv := fun idx ↦ Fin.snoc_init_self idx }
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun idx _ ↦ ev.symm idx) ?_ (fun _ _ _ _ h ↦ ev.symm.injective h) ?_
        (fun idx _ ↦ by change f idx = f (ev (ev.symm idx)); rw [ev.apply_symm_apply])
      · intro idx hidx; rw [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨fun j ↦ (Fintype.mem_piFinset.mp hidx) j.castSucc,
          (Fintype.mem_piFinset.mp hidx) (Fin.last m')⟩
      · intro p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        refine ⟨ev p, ?_, ev.symm_apply_apply p⟩
        rw [Fintype.mem_piFinset]; intro j; refine Fin.lastCases ?_ ?_ j
        · simpa [ev, snoc] using hp2
        · intro i; simpa [ev, snoc] using (Fintype.mem_piFinset.mp hp1) i
    have hnot_inj : ∀ (idx' : Fin m' → Fin N) (a : Fin N),
        ¬Function.Injective (snoc idx' a) →
          ¬Function.Injective idx' ∨ ∃ r : Fin m', a = idx' r := fun idx' a hnot ↦ by
      by_cases hinj' : Function.Injective idx'
      · right; by_contra hno; push Not at hno; apply hnot; intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro _; rfl
        · intro hij; simp only [snoc, Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd hij (hno j')
        · intro hij; simp only [snoc, Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact absurd hij.symm (hno i')
        · intro hij; simp only [snoc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hinj' hij)
      · exact Or.inl hinj'
    let diagTerm (idx' : Fin m' → Fin N) (a : Fin N) (r : Fin m') : ℝ :=
      if a = idx' r then (W (idx' r) : ℝ) * ∏ j : Fin m', (W (idx' j) : ℝ) else 0
    have hdiag_nonneg : ∀ idx' a r, 0 ≤ diagTerm idx' a r := fun idx' a r ↦ by
      dsimp only [diagTerm]; split_ifs
      · exact mul_nonneg (unitInterval.nonneg (W (idx' r)))
          (Finset.prod_nonneg fun j _ ↦ unitInterval.nonneg (W (idx' j)))
      · exact le_rfl
    have hterm_le : ∀ idx' ∈ P, ∀ a ∈ D,
        (if ¬Function.Injective (snoc idx' a) then
          ∏ j : Fin (m' + 1), (W (snoc idx' a j) : ℝ) else 0) ≤
        (if ¬Function.Injective idx' then
          (W a : ℝ) * ∏ j : Fin m', (W (idx' j) : ℝ) else 0) +
        ∑ r : Fin m', diagTerm idx' a r := fun idx' _ a _ ↦ by
      have hprod_snoc : (∏ j : Fin (m' + 1), (W (snoc idx' a j) : ℝ)) =
          (W a : ℝ) * ∏ j : Fin m', (W (idx' j) : ℝ) := by
        rw [Fin.prod_univ_castSucc]; simp [snoc, mul_comm]
      have hprod_nonneg : 0 ≤ (W a : ℝ) * ∏ j : Fin m', (W (idx' j) : ℝ) :=
        mul_nonneg (unitInterval.nonneg (W a))
          (Finset.prod_nonneg fun j _ ↦ unitInterval.nonneg (W (idx' j)))
      have hsum_r_nonneg : 0 ≤ ∑ r : Fin m', diagTerm idx' a r :=
        Finset.sum_nonneg fun r _ ↦ hdiag_nonneg idx' a r
      by_cases h1 : Function.Injective (snoc idx' a) <;> by_cases h2 : Function.Injective idx'
      · simp [h1, h2, hsum_r_nonneg]
      · simp only [h1, h2, not_true_eq_false, ↓reduceIte, not_false_eq_true]
        exact add_nonneg hprod_nonneg hsum_r_nonneg
      · simp only [h1, h2, not_false_eq_true, ↓reduceIte, not_true_eq_false, zero_add]
        rcases hnot_inj idx' a h1 with hnot' | ⟨r₀, hr₀⟩
        · exact absurd h2 hnot'
        · rw [hprod_snoc]
          have h0 : (W a : ℝ) * ∏ j : Fin m', (W (idx' j) : ℝ) = diagTerm idx' a r₀ := by
            simp [diagTerm, hr₀]
          rw [h0]
          exact Finset.single_le_sum (f := diagTerm idx' a)
            (fun r _ ↦ hdiag_nonneg idx' a r) (Finset.mem_univ r₀)
      · simp [h1, h2, hprod_snoc, hsum_r_nonneg]
    have hstep1 : nonInjectiveWeightSum (m' + 1) W D ≤
        nonInjectiveWeightSum m' W D * weightSum W D +
          (m' : ℝ) * ((∑ i ∈ D, (W i : ℝ) ^ 2) * (weightSum W D) ^ (k + 1)) := by
      rw [nonInjectiveWeightSum_def, Finset.sum_filter]
      change (∑ idx ∈ P_succ,
          if ¬Function.Injective idx then ∏ j : Fin (m' + 1), (W (idx j) : ℝ) else 0) ≤ _
      rw [hsplit_sum]
      refine (Finset.sum_le_sum fun idx' hidx' ↦
        Finset.sum_le_sum fun a ha ↦ hterm_le idx' hidx' a ha).trans_eq ?_
      simp only [Finset.sum_add_distrib]; congr 1
      · rw [nonInjectiveWeightSum_def, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun idx' _ ↦ ?_
        by_cases h2 : Function.Injective idx'
        · simp [h2]
        · simp only [h2, not_false_eq_true, ↓reduceIte]
          rw [← Finset.sum_mul, weightSum_def, mul_comm]
      · have hinner_a : ∀ idx' ∈ P, (∑ a ∈ D, ∑ r : Fin m', diagTerm idx' a r) =
            ∑ r : Fin m', (W (idx' r) : ℝ) * ∏ j : Fin m', (W (idx' j) : ℝ) := fun idx' hidx' ↦ by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [diagTerm, (Fintype.mem_piFinset.mp hidx') r]
        rw [Finset.sum_congr rfl hinner_a, Finset.sum_comm,
          Finset.sum_congr rfl (fun r _ ↦ sum_piFinset_eq_last_coord (k + 1) W D r),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul_ih : nonInjectiveWeightSum m' W D * weightSum W D ≤
        (m'.choose 2 : ℝ) * (∑ i ∈ D, (W i : ℝ) ^ 2) * (weightSum W D) ^ (k + 1) := by
      refine (mul_le_mul_of_nonneg_right ih (weightSum_nonneg W D)).trans_eq ?_
      rw [pow_succ]; ring
    have hchoose : ((m' + 1).choose 2 : ℝ) = (m'.choose 2 : ℝ) + (m' : ℝ) := by
      have : (m' + 1).choose 2 = m'.choose 1 + m'.choose 2 := Nat.choose_succ_succ m' 1
      rw [this, Nat.choose_one_right]; push_cast; ring
    rw [hchoose]; linarith

/-- **Normalized diagonal remainder bound**: for $m \ge 2$, $|D| \ge 1$, and $W_{\min} > 0$,
$$\sum_{\substack{i_1, \dots, i_m \in D \\ |\{i_1, \dots, i_m\}| \le m - 1}}
  W_{i_1} \cdots W_{i_m} \le
  \binom{m}{2} \frac{W_{\max}}{|D| W_{\min}} \left(\sum_{i \in D} W_i\right)^m.$$ -/
theorem nonInjectiveWeightSum_le_div_card_mul_weightSum_pow {m N : ℕ}
    (hm : 2 ≤ m) (W : Fin N → unitInterval) {D : Finset (Fin N)}
    (hD : 1 ≤ D.card) (hw : 0 < wMin W) :
    nonInjectiveWeightSum m W D ≤
      (m.choose 2 : ℝ) * (wMax W / ((D.card : ℝ) * wMin W)) * (weightSum W D) ^ m := by
  have hD_pos : 0 < (D.card : ℝ) := by exact_mod_cast hD
  have hden_pos : 0 < (D.card : ℝ) * wMin W := mul_pos hD_pos hw
  have hsq_le : (∑ i ∈ D, (W i : ℝ) ^ 2) ≤ wMax W * weightSum W D := by
    rw [weightSum_def, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (le_wMax W i) (unitInterval.nonneg (W i))
  have hone_le : 1 ≤ weightSum W D / ((D.card : ℝ) * wMin W) :=
    (one_le_div hden_pos).mpr (card_mul_wMin_le_weightSum W D)
  have hsq_le2 : (∑ i ∈ D, (W i : ℝ) ^ 2) ≤
      (wMax W / ((D.card : ℝ) * wMin W)) * (weightSum W D) ^ 2 := by
    have hmul := mul_le_mul hsq_le hone_le zero_le_one
      (mul_nonneg (wMax_nonneg W) (weightSum_nonneg W D))
    linarith [show (wMax W * weightSum W D) * (weightSum W D / ((D.card : ℝ) * wMin W)) =
      (wMax W / ((D.card : ℝ) * wMin W)) * (weightSum W D) ^ 2 by ring]
  have hpow : (weightSum W D) ^ 2 * (weightSum W D) ^ (m - 2) = (weightSum W D) ^ m := by
    rw [← pow_add]; congr 1; omega
  refine (nonInjectiveWeightSum_le_choose_two_mul hm W D).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le2 (Nat.cast_nonneg _))
    (pow_nonneg (weightSum_nonneg W D) (m - 2))).trans_eq ?_
  rw [← hpow]; ring

end WeightSumDecompositions

/-! ### 4. Cross-cut edge counts, odd-index binomial identity, and plug-in estimators -/

section CrossCutAndEstimators

/-- Half-index upper summation limit $t_m = m / 2$ for even $m$ and $t_m = (m + 1) / 2$ for odd
$m$. -/
@[nolint defsWithUnderscore] def halfIndex (m : ℕ) : ℕ := if Even m then m / 2 else (m + 1) / 2

/-- Definitional unfolding of `halfIndex`. -/
theorem halfIndex_def (m : ℕ) : halfIndex m = if Even m then m / 2 else (m + 1) / 2 := by rfl

/-- For every $m \in \mathbb{N}$, `halfIndex m = (m + 1) / 2`. -/
theorem halfIndex_eq_add_one_div_two (m : ℕ) : halfIndex m = (m + 1) / 2 := by
  rw [halfIndex_def]; split_ifs with hm
  · rcases hm with ⟨k, rfl⟩; omega
  · rfl

/-- The finset of `m`-uniform hyperedges having an odd number of vertices in `D`. -/
@[nolint defsWithUnderscore]
def oddCutHyperedges (m : ℕ) {N : ℕ} (D : Finset (Fin N)) : Finset (Hyperedge m N) :=
  Finset.univ.filter (fun e ↦ Odd ((e : Finset (Fin N)) ∩ D).card)

/-- Membership in `oddCutHyperedges m D`. -/
@[simp, grind =]
theorem mem_oddCutHyperedges_iff {m N : ℕ} {D : Finset (Fin N)} {e : Hyperedge m N} :
    e ∈ oddCutHyperedges m D ↔ Odd ((e : Finset (Fin N)) ∩ D).card := by simp [oddCutHyperedges]

/-- Cross-cut hyperedge count $A_{D, D^c}(\omega) = \sum_{|e \cap D|\text{ odd}} \omega(e)$. -/
@[nolint defsWithUnderscore]
def oddCutEdgeCount {m N : ℕ} (D : Finset (Fin N)) (ω : HypergraphSample m N) : ℝ :=
  ∑ e ∈ oddCutHyperedges m D, (ω e : ℝ)

/-- Definitional unfolding of `oddCutEdgeCount`. -/
theorem oddCutEdgeCount_def {m N : ℕ} (D : Finset (Fin N)) (ω : HypergraphSample m N) :
    oddCutEdgeCount D ω = ∑ e ∈ oddCutHyperedges m D, (ω e : ℝ) := by rfl

/-- `oddCutEdgeCount D ω` is nonnegative. -/
theorem oddCutEdgeCount_nonneg {m N : ℕ} (D : Finset (Fin N)) (ω : HypergraphSample m N) :
    0 ≤ oddCutEdgeCount D ω := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- The finset of `m`-uniform hyperedges having an odd number of vertices in $D^c$ (literal
indexing in Section 3). -/
@[nolint defsWithUnderscore]
def oddDcCutHyperedges (m : ℕ) {N : ℕ} (D : Finset (Fin N)) : Finset (Hyperedge m N) :=
  Finset.univ.filter (fun e ↦ Odd ((e : Finset (Fin N)) ∩ Dᶜ).card)

/-- Membership in `oddDcCutHyperedges m D`. -/
@[simp, grind =]
theorem mem_oddDcCutHyperedges_iff {m N : ℕ} {D : Finset (Fin N)} {e : Hyperedge m N} :
    e ∈ oddDcCutHyperedges m D ↔ Odd ((e : Finset (Fin N)) ∩ Dᶜ).card := by
  simp [oddDcCutHyperedges]

/-- Literal $D^c$-indexed cross-cut hyperedge count $\sum_{|e \cap D^c|\text{ odd}} \omega(e)$. -/
@[nolint defsWithUnderscore]
def oddDcCutEdgeCount {m N : ℕ} (D : Finset (Fin N)) (ω : HypergraphSample m N) : ℝ :=
  ∑ e ∈ oddDcCutHyperedges m D, (ω e : ℝ)

/-- Definitional unfolding of `oddDcCutEdgeCount`. -/
theorem oddDcCutEdgeCount_def {m N : ℕ} (D : Finset (Fin N)) (ω : HypergraphSample m N) :
    oddDcCutEdgeCount D ω = ∑ e ∈ oddDcCutHyperedges m D, (ω e : ℝ) := by rfl

/-- `oddDcCutEdgeCount D ω` is nonnegative. -/
theorem oddDcCutEdgeCount_nonneg {m N : ℕ} (D : Finset (Fin N)) (ω : HypergraphSample m N) :
    0 ≤ oddDcCutEdgeCount D ω := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

private lemma card_inter_add_card_inter_compl {α : Type*} [Fintype α] [DecidableEq α]
    (s t : Finset α) : (s ∩ t).card + (s ∩ tᶜ).card = s.card := by
  have h : s ∩ tᶜ = s \ t := by ext x; simp
  rw [h, Finset.card_inter_add_card_sdiff]

private lemma integral_and_integrable_sum_cast_eval' {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (s : Finset (Hyperedge m N)) :
    (∫ ω, (∑ e ∈ s, (ω e : ℝ)) ∂(nullMeasure p) = ∑ e ∈ s, (p e : ℝ)) ∧
      Integrable (fun ω : HypergraphSample m N ↦ ∑ e ∈ s, (ω e : ℝ)) (nullMeasure p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hint_a := integrable_cast_eval_nullMeasure p a
    refine ⟨?_, hint_a.add ih.2⟩
    rw [integral_add hint_a ih.2, integral_cast_eval_nullMeasure p a, ih.1]

/-- Bochner integral of `oddCutEdgeCount D` under `nullMeasure p`. -/
@[simp, grind =]
theorem integral_oddCutEdgeCount_nullMeasure {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (D : Finset (Fin N)) :
    ∫ ω, oddCutEdgeCount D ω ∂(nullMeasure p) = ∑ e ∈ oddCutHyperedges m D, (p e : ℝ) :=
  (integral_and_integrable_sum_cast_eval' p (oddCutHyperedges m D)).1

/-- Bochner integral of `oddDcCutEdgeCount D` under `nullMeasure p`. -/
@[simp, grind =]
theorem integral_oddDcCutEdgeCount_nullMeasure {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (D : Finset (Fin N)) :
    ∫ ω, oddDcCutEdgeCount D ω ∂(nullMeasure p) = ∑ e ∈ oddDcCutHyperedges m D, (p e : ℝ) :=
  (integral_and_integrable_sum_cast_eval' p (oddDcCutHyperedges m D)).1

/-- When `m` is even, `oddDcCutHyperedges m D` and `oddCutHyperedges m D` are identical because
$|e \cap D| + |e \cap D^c| = m$ is even. -/
theorem oddDcCutHyperedges_eq_oddCutHyperedges_of_even {m N : ℕ} (hm : Even m)
    (D : Finset (Fin N)) : oddDcCutHyperedges m D = oddCutHyperedges m D := by
  ext e; simp only [mem_oddDcCutHyperedges_iff, mem_oddCutHyperedges_iff]
  have hsum : ((e : Finset (Fin N)) ∩ D).card + ((e : Finset (Fin N)) ∩ Dᶜ).card = m := by
    rw [card_inter_add_card_inter_compl, card_coe_hyperedge]
  rcases hm with ⟨k, hk⟩; rw [Nat.odd_iff, Nat.odd_iff]; omega

/-- When `m` is even, `oddDcCutEdgeCount D ω = oddCutEdgeCount D ω` for every hypergraph sample
`ω`. -/
theorem oddDcCutEdgeCount_eq_oddCutEdgeCount_of_even {m N : ℕ} (hm : Even m)
    (D : Finset (Fin N)) (ω : HypergraphSample m N) :
    oddDcCutEdgeCount D ω = oddCutEdgeCount D ω := by
  rw [oddDcCutEdgeCount_def, oddCutEdgeCount_def,
    oddDcCutHyperedges_eq_oddCutHyperedges_of_even hm D]

/-- **Odd-index binomial identity for all $m \ge 1$**: for all $a, b \in \mathbb{R}$ and $m \ge 1$,
$$(a - b)^m = (a + b)^m -
  2 \sum_{k=1}^{t_m} \binom{m}{2k - 1} a^{m - (2k - 1)} b^{2k - 1}.$$ -/
theorem sub_pow_eq_add_pow_sub_two_mul_odd_sum {m : ℕ} (_hm : 1 ≤ m) (a b : ℝ) :
    (a - b) ^ m =
      (a + b) ^ m -
        2 * ∑ k ∈ Finset.Icc 1 (halfIndex m),
          (m.choose (2 * k - 1) : ℝ) * a ^ (m - (2 * k - 1)) * b ^ (2 * k - 1) := by
  have hadd : (a + b) ^ m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * a ^ (m - j) * b ^ j := by
    rw [add_comm a b, add_pow]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsub : (a - b) ^ m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * a ^ (m - j) * (-b) ^ j := by
    rw [sub_eq_add_neg, add_comm a (-b), add_pow]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hdiff : (a + b) ^ m - (a - b) ^ m =
      2 * ∑ j ∈ (Finset.range (m + 1)).filter Odd, (m.choose j : ℝ) * a ^ (m - j) * b ^ j := by
    rw [hadd, hsub, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) Odd]
    have hnot : (∑ j ∈ (Finset.range (m + 1)).filter (fun j ↦ ¬Odd j),
        ((m.choose j : ℝ) * a ^ (m - j) * b ^ j -
          (m.choose j : ℝ) * a ^ (m - j) * (-b) ^ j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [(Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hj).2).neg_pow, sub_self]
    rw [hnot, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ by rw [((Finset.mem_filter.mp hj).2).neg_pow]; ring
  have hbij : (∑ k ∈ Finset.Icc 1 (halfIndex m),
      (m.choose (2 * k - 1) : ℝ) * a ^ (m - (2 * k - 1)) * b ^ (2 * k - 1)) =
      ∑ j ∈ (Finset.range (m + 1)).filter Odd, (m.choose j : ℝ) * a ^ (m - j) * b ^ j := by
    rw [halfIndex_eq_add_one_div_two]
    refine Finset.sum_bij (fun k _ ↦ 2 * k - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
      rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, ⟨k - 1, by omega⟩⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 := (Finset.mem_Icc.mp hk₁).1; have h2 := (Finset.mem_Icc.mp hk₂).1; omega
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hj_range, ⟨r, rfl⟩⟩
      rw [Finset.mem_range] at hj_range
      refine ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hbij]; linarith

/-- **Literal $D^c$-indexed binomial identity for odd $m$**: when $m \ge 1$ is odd, placing the odd
exponent $2k - 1$ on $a$ and $m - (2k - 1)$ on $b$ reverses the sign of $(a - b)^m$:
$$(a + b)^m - 2 \sum_{k=1}^{t_m} \binom{m}{2k - 1} a^{2k - 1} b^{m - (2k - 1)} = -(a - b)^m.$$ -/
theorem add_pow_sub_two_mul_oddDc_sum_of_odd {m : ℕ} (hm_odd : Odd m) (hm : 1 ≤ m)
    (a b : ℝ) :
    (a + b) ^ m -
      2 * ∑ k ∈ Finset.Icc 1 (halfIndex m),
        (m.choose (2 * k - 1) : ℝ) * a ^ (2 * k - 1) * b ^ (m - (2 * k - 1)) =
      -(a - b) ^ m := by
  have hswap := sub_pow_eq_add_pow_sub_two_mul_odd_sum hm b a
  have hneg : (b - a) ^ m = -(a - b) ^ m := by
    rw [show b - a = -(a - b) by ring, hm_odd.neg_pow]
  have hsum_eq : (∑ k ∈ Finset.Icc 1 (halfIndex m),
      (m.choose (2 * k - 1) : ℝ) * a ^ (2 * k - 1) * b ^ (m - (2 * k - 1))) =
      ∑ k ∈ Finset.Icc 1 (halfIndex m),
        (m.choose (2 * k - 1) : ℝ) * b ^ (m - (2 * k - 1)) * a ^ (2 * k - 1) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq, add_comm a b]; linarith

/-- **Concrete $m = 3$ rank-1 hypergraph counterexample to literal $D^c$-odd indexing**: on the
$3$-uniform hypergraph model over $N = 7$ vertices with constant vertex weights $W_i = 1 / 2 \in
(0, 1)$ (so $W_{\max} = W_{\min} = 1 / 2 > 0$) and nonempty vertex subset $D = \{0\}$, the literal
$D^c$-odd cut count `oddDcCutEdgeCount D` has null expectation $20 / 8 = 5 / 2$, whereas total edge
count `subEdgeCount Finset.univ` has null expectation $35 / 8$, making
$$\mathbb{E}_0[A_{\mathcal{V}}] - 2 \mathbb{E}_0[A^{\text{lit}}_{D, D^c}] = -\frac{5}{8} < 0,$$
while the $D$-odd cut count `oddCutEdgeCount D` has null expectation $15 / 8$ and satisfies
$$\mathbb{E}_0[A_{\mathcal{V}}] - 2 \mathbb{E}_0[A_{D, D^c}] = \frac{5}{8} > 0.$$ -/
theorem odd_m3_literal_cut_counterexample :
    ∃ (W : Fin 7 → unitInterval) (D : Finset (Fin 7)),
      D.Nonempty ∧ 0 < wMin W ∧ wMax W = wMin W ∧
      (∫ ω, subEdgeCount (m := 3) Finset.univ ω ∂(nullMeasure (rankOneProb W))) -
        2 * (∫ ω, oddDcCutEdgeCount (m := 3) D ω ∂(nullMeasure (rankOneProb W))) = -5 / 8 ∧
      (∫ ω, subEdgeCount (m := 3) Finset.univ ω ∂(nullMeasure (rankOneProb W))) -
        2 * (∫ ω, oddCutEdgeCount (m := 3) D ω ∂(nullMeasure (rankOneProb W))) = 5 / 8 := by
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let W : Fin 7 → unitInterval := fun _ ↦ half
  let v₀ : Fin 7 := ⟨0, by decide⟩
  let D : Finset (Fin 7) := {v₀}
  have hprob : ∀ e : Hyperedge 3 7, (rankOneProb W e : ℝ) = 1 / 8 := fun e ↦ by
    rw [coe_rankOneProb]
    change (∏ _i ∈ (e : Finset (Fin 7)), (1 / 2 : ℝ)) = 1 / 8
    rw [Finset.prod_const, card_coe_hyperedge]; norm_num
  have hDc_eq : oddDcCutHyperedges 3 D = subHyperedges 3 Dᶜ := by
    ext e; rw [mem_oddDcCutHyperedges_iff, mem_subHyperedges_iff]
    have hsum : ((e : Finset (Fin 7)) ∩ D).card + ((e : Finset (Fin 7)) ∩ Dᶜ).card = 3 := by
      rw [card_inter_add_card_inter_compl, card_coe_hyperedge]
    by_cases hv : v₀ ∈ (e : Finset (Fin 7))
    · have hinter : (e : Finset (Fin 7)) ∩ D = {v₀} := by
        ext x; simp only [D, Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hv, h⟩⟩
      have hcard_D : ((e : Finset (Fin 7)) ∩ D).card = 1 := by rw [hinter, Finset.card_singleton]
      have hcard_Dc : ((e : Finset (Fin 7)) ∩ Dᶜ).card = 2 := by omega
      have hnot_sub : ¬((e : Finset (Fin 7)) ⊆ Dᶜ) := fun hsub ↦ by
        have := hsub hv; simp [D] at this
      rw [hcard_Dc]
      exact ⟨fun hodd ↦ absurd (Nat.odd_iff.mp hodd) (by decide), fun h ↦ absurd h hnot_sub⟩
    · have hinter : (e : Finset (Fin 7)) ∩ D = ∅ := by
        ext x; simp only [D, Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
          iff_false, not_and]; rintro hx rfl; exact hv hx
      have hcard_D : ((e : Finset (Fin 7)) ∩ D).card = 0 := by rw [hinter, Finset.card_empty]
      have hcard_Dc : ((e : Finset (Fin 7)) ∩ Dᶜ).card = 3 := by omega
      have hsub : (e : Finset (Fin 7)) ⊆ Dᶜ := fun x hx ↦ by
        simp only [D, Finset.mem_compl, Finset.mem_singleton]; rintro rfl; exact hv hx
      rw [hcard_Dc]; exact ⟨fun _ ↦ hsub, fun _ ↦ ⟨1, rfl⟩⟩
  have hCut_filter : oddCutHyperedges 3 D =
      (Finset.univ : Finset (Hyperedge 3 7)).filter
        (fun e : Hyperedge 3 7 ↦ ¬Odd ((e : Finset (Fin 7)) ∩ Dᶜ).card) := by
    ext e; simp only [mem_oddCutHyperedges_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum : ((e : Finset (Fin 7)) ∩ D).card + ((e : Finset (Fin 7)) ∩ Dᶜ).card = 3 := by
      rw [card_inter_add_card_inter_compl, card_coe_hyperedge]
    rw [Nat.odd_iff, Nat.odd_iff]; omega
  have hcard_Dc : (oddDcCutHyperedges 3 D).card = 20 := by
    rw [hDc_eq, card_subHyperedges]
    have hcard_compl : Dᶜ.card = 6 := by
      have hsum_c := Finset.card_add_card_compl D; rw [Fintype.card_fin] at hsum_c
      have hD1 : D.card = 1 := Finset.card_singleton v₀; omega
    rw [hcard_compl]; decide
  have hcard_univ : (Finset.univ : Finset (Hyperedge 3 7)).card = 35 := by
    rw [← subHyperedges_univ 3 7, card_subHyperedges, Finset.card_univ, Fintype.card_fin]; decide
  have hcard_Cut : (oddCutHyperedges 3 D).card = 15 := by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Hyperedge 3 7))
      (fun e : Hyperedge 3 7 ↦ Odd ((e : Finset (Fin 7)) ∩ Dᶜ).card) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hpart
    change (oddDcCutHyperedges 3 D).card + _ = _ at hpart
    rw [← hCut_filter, hcard_Dc, hcard_univ] at hpart; omega
  have hint_univ :
      ∫ ω, subEdgeCount (m := 3) Finset.univ ω ∂(nullMeasure (rankOneProb W)) = 35 / 8 := by
    rw [integral_subEdgeCount_nullMeasure, nullExpectedEdges_def, subHyperedges_univ,
      Finset.sum_congr rfl (fun e _ ↦ hprob e), Finset.sum_const, nsmul_eq_mul, hcard_univ]
    norm_num
  have hint_Dc :
      ∫ ω, oddDcCutEdgeCount (m := 3) D ω ∂(nullMeasure (rankOneProb W)) = 20 / 8 := by
    rw [integral_oddDcCutEdgeCount_nullMeasure,
      Finset.sum_congr rfl (fun e _ ↦ hprob e), Finset.sum_const, nsmul_eq_mul, hcard_Dc]; norm_num
  have hint_Cut :
      ∫ ω, oddCutEdgeCount (m := 3) D ω ∂(nullMeasure (rankOneProb W)) = 15 / 8 := by
    rw [integral_oddCutEdgeCount_nullMeasure,
      Finset.sum_congr rfl (fun e _ ↦ hprob e), Finset.sum_const, nsmul_eq_mul, hcard_Cut]; norm_num
  have hwMin : wMin W = 1 / 2 :=
    le_antisymm (wMin_le W v₀) (le_wMin_of_forall_le (by decide) fun _ ↦ le_rfl)
  have hwMax : wMax W = 1 / 2 :=
    le_antisymm (wMax_le_of_forall_le (by decide) fun _ ↦ le_rfl) (le_wMax W v₀)
  refine ⟨W, D, Finset.singleton_nonempty v₀, by rw [hwMin]; norm_num, by rw [hwMax, hwMin],
    by rw [hint_univ, hint_Dc]; norm_num, by rw [hint_univ, hint_Cut]; norm_num⟩

/-- Adaptive plug-in estimator
$$\widehat{p}_{D, m}(\omega) =
  \frac{1}{2^m} \left(A_{\mathcal{V}}^{1/m} - (A_{\mathcal{V}} - 2 A_{D, D^c})^{1/m}\right)^m$$
for the null expected subhypergraph edge count $\mathbb{E}_0[A_D]$. -/
@[nolint defsWithUnderscore] noncomputable def adaptiveEdgeEstimator {m N : ℕ} (D : Finset (Fin N))
    (ω : HypergraphSample m N) : ℝ :=
  (1 / (2 : ℝ) ^ m) *
    ((subEdgeCount Finset.univ ω) ^ (1 / (m : ℝ)) -
      (subEdgeCount Finset.univ ω - 2 * oddCutEdgeCount D ω) ^ (1 / (m : ℝ))) ^ m

/-- Definitional unfolding of `adaptiveEdgeEstimator`. -/
theorem adaptiveEdgeEstimator_def {m N : ℕ} (D : Finset (Fin N)) (ω : HypergraphSample m N) :
    adaptiveEdgeEstimator D ω =
      (1 / (2 : ℝ) ^ m) *
        ((subEdgeCount Finset.univ ω) ^ (1 / (m : ℝ)) -
          (subEdgeCount Finset.univ ω - 2 * oddCutEdgeCount D ω) ^ (1 / (m : ℝ))) ^ m := by rfl

/-- Regularized adaptive plug-in estimator
$$\widehat{p}^*_{D, m}(\omega) =
  \widehat{p}_{D, m}(\omega) \vee
  \left(\frac{|D|^m}{N^{m - 1}} \log^{2m}\frac{N}{|D|}\right).$$ -/
@[nolint defsWithUnderscore]
noncomputable def regAdaptiveEdgeEstimator {m N : ℕ} (D : Finset (Fin N))
    (ω : HypergraphSample m N) : ℝ :=
  max (adaptiveEdgeEstimator D ω)
    (((D.card : ℝ) ^ m / (N : ℝ) ^ (m - 1)) * (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m))

/-- Definitional unfolding of `regAdaptiveEdgeEstimator`. -/
theorem regAdaptiveEdgeEstimator_def {m N : ℕ} (D : Finset (Fin N)) (ω : HypergraphSample m N) :
    regAdaptiveEdgeEstimator D ω =
      max (adaptiveEdgeEstimator D ω)
        (((D.card : ℝ) ^ m / (N : ℝ) ^ (m - 1)) *
          (Real.log ((N : ℝ) / (D.card : ℝ))) ^ (2 * m)) := by rfl

private lemma sub_pow_eq_sub_mul_geom_sum (m : ℕ) (u v : ℝ) :
    u ^ m - v ^ m = (u - v) * ∑ j ∈ Finset.range m, u ^ j * v ^ (m - 1 - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]; simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsum : (∑ x ∈ Finset.range m, u ^ x * v ^ (m - x)) =
        v * ∑ x ∈ Finset.range m, u ^ x * v ^ (m - 1 - x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hpow : v ^ (m - j) = v * v ^ (m - 1 - j) := by rw [← pow_succ']; congr 1; omega
      rw [hpow]; ring
    rw [hsum]; simp only [pow_succ']
    linear_combination v * ih

/-- **Algebraic sandwich inequality for $\frac{1}{2^m}(x^{1/m} - (x - 2y)^{1/m})^m$**: for
$m \ge 1$, $0 \le y$, and $2 y < x$,
$$\frac{y^m}{m^m x^{m - 1}} \le
  \frac{1}{2^m} \left(x^{1/m} - (x - 2y)^{1/m}\right)^m \le
  \frac{y^m}{m^m (x - 2y)^{m - 1}}.$$ -/
theorem adaptiveRootDiff_sandwich {m : ℕ} (hm : 1 ≤ m) {x y : ℝ}
    (hy : 0 ≤ y) (hxy : 2 * y < x) :
    y ^ m / ((m : ℝ) ^ m * x ^ (m - 1)) ≤
        (1 / (2 : ℝ) ^ m) * (x ^ (1 / (m : ℝ)) - (x - 2 * y) ^ (1 / (m : ℝ))) ^ m ∧
      (1 / (2 : ℝ) ^ m) * (x ^ (1 / (m : ℝ)) - (x - 2 * y) ^ (1 / (m : ℝ))) ^ m ≤
        y ^ m / ((m : ℝ) ^ m * (x - 2 * y) ^ (m - 1)) := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hx2y_pos : 0 < x - 2 * y := sub_pos.mpr hxy
  have hx_pos : 0 < x := by linarith
  let u : ℝ := x ^ (1 / (m : ℝ))
  let v : ℝ := (x - 2 * y) ^ (1 / (m : ℝ))
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hx2y_pos _
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos _
  have hvu : v ≤ u := Real.rpow_le_rpow hx2y_pos.le (by linarith) (by positivity)
  have huv_nonneg : 0 ≤ u - v := sub_nonneg.mpr hvu
  have hum : u ^ m = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, one_div_mul_cancel hm_ne, Real.rpow_one]
  have hvm : v ^ m = x - 2 * y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx2y_pos.le, one_div_mul_cancel hm_ne, Real.rpow_one]
  have hdiff_pow : u ^ m - v ^ m = 2 * y := by rw [hum, hvm]; ring
  have hterm_bounds : ∀ j ∈ Finset.range m,
      v ^ (m - 1) ≤ u ^ j * v ^ (m - 1 - j) ∧ u ^ j * v ^ (m - 1 - j) ≤ u ^ (m - 1) := by
    intro j hj
    have hj_le : j ≤ m - 1 := by have := Finset.mem_range.mp hj; omega
    have hpow_eq : ∀ z : ℝ, z ^ j * z ^ (m - 1 - j) = z ^ (m - 1) := fun z ↦ by
      rw [← pow_add]; congr 1; omega
    refine ⟨?_, ?_⟩
    · rw [← hpow_eq v]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv_pos.le hvu j) (pow_nonneg hv_pos.le _)
    · rw [← hpow_eq u]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_pos.le hvu (m - 1 - j))
        (pow_nonneg hu_pos.le _)
  have hsum_low : (m : ℝ) * v ^ (m - 1) ≤ ∑ j ∈ Finset.range m, u ^ j * v ^ (m - 1 - j) := by
    rw [show (m : ℝ) * v ^ (m - 1) = ∑ _j ∈ Finset.range m, v ^ (m - 1) by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun j hj ↦ (hterm_bounds j hj).1
  have hsum_upp : (∑ j ∈ Finset.range m, u ^ j * v ^ (m - 1 - j)) ≤ (m : ℝ) * u ^ (m - 1) := by
    refine (Finset.sum_le_sum fun j hj ↦ (hterm_bounds j hj).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2y_low : (u - v) * ((m : ℝ) * v ^ (m - 1)) ≤ 2 * y := by
    rw [← hdiff_pow, sub_pow_eq_sub_mul_geom_sum]
    exact mul_le_mul_of_nonneg_left hsum_low huv_nonneg
  have h2y_upp : 2 * y ≤ (u - v) * ((m : ℝ) * u ^ (m - 1)) := by
    rw [← hdiff_pow, sub_pow_eq_sub_mul_geom_sum]
    exact mul_le_mul_of_nonneg_left hsum_upp huv_nonneg
  have hu_pow_swap : (u ^ (m - 1)) ^ m = x ^ (m - 1) := by rw [pow_right_comm, hum]
  have hv_pow_swap : (v ^ (m - 1)) ^ m = (x - 2 * y) ^ (m - 1) := by rw [pow_right_comm, hvm]
  have h2_pos : 0 < (2 : ℝ) ^ m := by positivity
  have h2_cancel : (1 / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m * y ^ m) = y ^ m := by field_simp [h2_pos.ne']
  constructor
  · have hpow_le : (2 * y) ^ m ≤ ((u - v) * ((m : ℝ) * u ^ (m - 1))) ^ m :=
      pow_le_pow_left₀ (by positivity) h2y_upp m
    rw [mul_pow, mul_pow, mul_pow, hu_pow_swap] at hpow_le
    rw [div_le_iff₀ (mul_pos (pow_pos hm_pos m) (pow_pos hx_pos (m - 1)))]
    have hmul := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 1 / (2 : ℝ) ^ m)
    linarith
  · have hpow_le : ((u - v) * ((m : ℝ) * v ^ (m - 1))) ^ m ≤ (2 * y) ^ m :=
      pow_le_pow_left₀
        (mul_nonneg huv_nonneg (mul_nonneg hm_pos.le (pow_nonneg hv_pos.le _))) h2y_low m
    rw [mul_pow, mul_pow, mul_pow, hv_pow_swap] at hpow_le
    rw [le_div_iff₀ (mul_pos (pow_pos hm_pos m) (pow_pos hx2y_pos (m - 1)))]
    have hmul := mul_le_mul_of_nonneg_left hpow_le (by positivity : 0 ≤ 1 / (2 : ℝ) ^ m)
    linarith

end CrossCutAndEstimators

end Papers.arxiv_2104_04047
