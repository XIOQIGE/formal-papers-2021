module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
"Approximate MDS Property of Linear Codes", arXiv:2108.07651 (v1),
https://arxiv.org/abs/2108.07651. Original paper copyright (c) 2021
Ghurumuruhan Ganesan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2108_07651.MDSWeightSpectrum

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weight Concentration Bounds and Super-Linear Field Size Asymptotics

This module formalizes the approximate-MDS weight spectrum properties `(a1)` and `(a2)`,
the low-weight expectation and union-bound estimates, the high-weight expectation lower bound,
the Chebyshev variance-ratio and MDS comparison steps, the combined error-bound inequality, and
the super-linear field-size asymptotic regime from Ghurumuruhan Ganesan,
*"Approximate MDS Property of Linear Codes"*, `arXiv:2108.07651v1`.

## Main declarations

* `Papers.arxiv_2108_07651.lowWeightThreshold`,
  `Papers.arxiv_2108_07651.highWeightThreshold`: the low-weight cutoff
  $w_{\mathrm{low}} = n - k - \frac{2n}{\log q}$ and high-weight cutoff
  $w_{\mathrm{up}} = n - k + 5$.
* `Papers.arxiv_2108_07651.HasNoLowWeightWords`,
  `Papers.arxiv_2108_07651.HasApproxMDSHighWeights`,
  `Papers.arxiv_2108_07651.IsApproxMDSCode`: properties `(a1)`, `(a2)`, and the combined
  approximate-MDS property for a linear $[n, k]_q$-code.
* `Papers.arxiv_2108_07651.SatisfiesLowWeightBound`,
  `Papers.arxiv_2108_07651.SatisfiesHighWeightApprox`: real-valued weight-count predicates for
  properties `(a1)` and `(a2)`.
* `Papers.arxiv_2108_07651.expectedWeightMu_le_choose_mul_pow_div`,
  `Papers.arxiv_2108_07651.expectedWeightMu_le_four_mul_exp_mul_rpow_mul_div`,
  `Papers.arxiv_2108_07651.expectedWeightMu_le_of_le_lowWeightThreshold`,
  `Papers.arxiv_2108_07651.sum_expectedWeightMu_lowWeight_le`: low-weight expectation and union
  bound estimates (``, ``).
* `Papers.arxiv_2108_07651.mul_one_sub_div_mul_one_sub_le_expectedWeightMu`,
  `Papers.arxiv_2108_07651.pow_five_div_four_le_mul_one_sub_div`,
  `Papers.arxiv_2108_07651.pow_five_div_four_le_expectedWeightMu`: high-weight expectation lower
  bounds (``).
* `Papers.arxiv_2108_07651.chebyshev_ratio_le_of_variance_bound`,
  `Papers.arxiv_2108_07651.chebyshev_mid_le_four_mul_div_pow_three`,
  `Papers.arxiv_2108_07651.sum_highWeight_chebyshev_bound_le`: Chebyshev variance-ratio and
  high-weight union-bound steps (``).
* `Papers.arxiv_2108_07651.mdsWeightLambda_intermediate_bounds_of_expectedWeightMu_approx`,
  `Papers.arxiv_2108_07651.mdsWeightLambda_approx_of_expectedWeightMu_approx`: comparison steps
  converting concentration around $\mu_w$ into concentration around $\lambda_w$.
* `Papers.arxiv_2108_07651.low_and_high_weight_error_sum_le`: combined error bound
  $4 e n^2 e^{-n} + \frac{4(2q + 1)}{n^2} \le \frac{9q}{n^2}$ (``).
* `Papers.arxiv_2108_07651.SatisfiesSuperLinearRegime`,
  `Papers.arxiv_2108_07651.SatisfiesSuperLinearRegime.tendsto_div_log_div_k_zero`,
  `Papers.arxiv_2108_07651.SatisfiesSuperLinearRegime.tendsto_nat_div_q_zero`,
  `Papers.arxiv_2108_07651.SatisfiesSuperLinearRegime.eventually_thresholds`: the super-linear
  field-size regime (``) and its asymptotic consequences.

## Source correspondence

* `paper_21.tex`:
  Section 2, lines 90–104 (``, ``, ``),
  Proof of Theorem 1, lines 162–196 (``, ``,
  ``, ``, ``).

## Formalization Notes

None.
-/

public section

noncomputable section

open TauCeti TauCeti.LinearCode

namespace Papers.arxiv_2108_07651

variable {F : Type*} {n : ℕ}

/-! ### Section 1: Approximate-MDS properties `(a1)` and `(a2)` -/

/-- The low-weight cutoff
$$w_{\mathrm{low}}(n, k, q) := n - k - \frac{2n}{\log q}$$
for the vanishing-weight region of an approximate-MDS code. -/
def lowWeightThreshold (n k q : ℕ) : ℝ :=
  (n : ℝ) - (k : ℝ) - 2 * (n : ℝ) / Real.log (q : ℝ)

/-- Defining equation for `lowWeightThreshold`. -/
@[simp, grind =]
theorem lowWeightThreshold_def (n k q : ℕ) :
    lowWeightThreshold n k q = (n : ℝ) - (k : ℝ) - 2 * (n : ℝ) / Real.log (q : ℝ) := (rfl)

/-- For $1 \le q$, the low-weight threshold satisfies $w_{\mathrm{low}}(n, k, q) \le n - k$. -/
theorem lowWeightThreshold_le_sub {n k q : ℕ} (hq1 : 1 ≤ q) :
    lowWeightThreshold n k q ≤ (n : ℝ) - (k : ℝ) := by
  rw [lowWeightThreshold_def]
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
  have hdiv : 0 ≤ 2 * (n : ℝ) / Real.log (q : ℝ) := by positivity
  linarith

/-- For $1 \le q$, the low-weight threshold satisfies $w_{\mathrm{low}}(n, k, q) \le n$. -/
theorem lowWeightThreshold_le_nat {n k q : ℕ} (hq1 : 1 ≤ q) :
    lowWeightThreshold n k q ≤ (n : ℝ) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith [lowWeightThreshold_le_sub (n := n) (k := k) hq1]

/-- The high-weight cutoff $w_{\mathrm{up}}(n, k) := n - k + 5$ above which codeword counts
concentrate around the MDS weight spectrum $\lambda_w$. -/
def highWeightThreshold (n k : ℕ) : ℕ := n - k + 5

/-- Defining equation for `highWeightThreshold`. -/
@[simp, grind =]
theorem highWeightThreshold_def (n k : ℕ) :
    highWeightThreshold n k = n - k + 5 := (rfl)

/-- Property `(a1)` on a code `C ⊆ F^n` over an alphabet `F` of size `q = Fintype.card F`:
`C` contains no codeword of Hamming weight `w` for any
$1 \le w \le n - k - \frac{2n}{\log q}$. -/
def HasNoLowWeightWords [Zero F] [Fintype F] [DecidableEq F]
    (C : Set (Fin n → F)) (k : ℕ) : Prop :=
  ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ lowWeightThreshold n k (Fintype.card F) →
    C.weightDistribution w = 0

/-- Defining equation for `HasNoLowWeightWords`. -/
theorem hasNoLowWeightWords_def [Zero F] [Fintype F] [DecidableEq F]
    (C : Set (Fin n → F)) (k : ℕ) :
    HasNoLowWeightWords C k =
      (∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ lowWeightThreshold n k (Fintype.card F) →
        C.weightDistribution w = 0) := (rfl)

/-- Characterization of `HasNoLowWeightWords`. -/
@[simp, grind =]
theorem hasNoLowWeightWords_iff [Zero F] [Fintype F] [DecidableEq F]
    {C : Set (Fin n → F)} {k : ℕ} :
    HasNoLowWeightWords C k ↔
      ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ lowWeightThreshold n k (Fintype.card F) →
        C.weightDistribution w = 0 := Iff.rfl

/-- Property `(a2)` on a code `C ⊆ F^n` over an alphabet `F` of size `q = Fintype.card F`:
for every weight $n - k + 5 \le w \le n$, the number of codewords of weight `w` lies between
$\lambda_w(1 - 3n / q)$ and $\lambda_w(1 + 3n / q)$. -/
def HasApproxMDSHighWeights [Zero F] [Fintype F] [DecidableEq F]
    (C : Set (Fin n → F)) (k : ℕ) : Prop :=
  ∀ w : ℕ, n - k + 5 ≤ w → w ≤ n →
    mdsWeightLambda n k (Fintype.card F) w *
        (1 - 3 * (n : ℝ) / (Fintype.card F : ℝ)) ≤ (C.weightDistribution w : ℝ) ∧
      (C.weightDistribution w : ℝ) ≤
        mdsWeightLambda n k (Fintype.card F) w *
          (1 + 3 * (n : ℝ) / (Fintype.card F : ℝ))

/-- Defining equation for `HasApproxMDSHighWeights`. -/
theorem hasApproxMDSHighWeights_def [Zero F] [Fintype F] [DecidableEq F]
    (C : Set (Fin n → F)) (k : ℕ) :
    HasApproxMDSHighWeights C k =
      (∀ w : ℕ, n - k + 5 ≤ w → w ≤ n →
        mdsWeightLambda n k (Fintype.card F) w *
            (1 - 3 * (n : ℝ) / (Fintype.card F : ℝ)) ≤ (C.weightDistribution w : ℝ) ∧
          (C.weightDistribution w : ℝ) ≤
            mdsWeightLambda n k (Fintype.card F) w *
              (1 + 3 * (n : ℝ) / (Fintype.card F : ℝ))) := (rfl)

/-- Characterization of `HasApproxMDSHighWeights`. -/
@[simp, grind =]
theorem hasApproxMDSHighWeights_iff [Zero F] [Fintype F] [DecidableEq F]
    {C : Set (Fin n → F)} {k : ℕ} :
    HasApproxMDSHighWeights C k ↔
      ∀ w : ℕ, n - k + 5 ≤ w → w ≤ n →
        mdsWeightLambda n k (Fintype.card F) w *
            (1 - 3 * (n : ℝ) / (Fintype.card F : ℝ)) ≤ (C.weightDistribution w : ℝ) ∧
          (C.weightDistribution w : ℝ) ≤
            mdsWeightLambda n k (Fintype.card F) w *
              (1 + 3 * (n : ℝ) / (Fintype.card F : ℝ)) := Iff.rfl

/-- A linear code `C : LinearCode F (Fin n)` is an approximate-MDS `[n, k]_q`-code (belonging to
the family $\mathcal{Q} \subseteq \mathcal{P}$) if it is a linear `[n, k]_q`-code satisfying both
`HasNoLowWeightWords` and `HasApproxMDSHighWeights`. -/
def IsApproxMDSCode [Field F] [Fintype F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (k : ℕ) : Prop :=
  IsLinearNKCode C k ∧ HasNoLowWeightWords (C : Set (Fin n → F)) k ∧
    HasApproxMDSHighWeights (C : Set (Fin n → F)) k

/-- Defining equation for `IsApproxMDSCode`. -/
theorem isApproxMDSCode_def [Field F] [Fintype F] [DecidableEq F]
    (C : LinearCode F (Fin n)) (k : ℕ) :
    IsApproxMDSCode C k =
      (IsLinearNKCode C k ∧ HasNoLowWeightWords (C : Set (Fin n → F)) k ∧
        HasApproxMDSHighWeights (C : Set (Fin n → F)) k) := (rfl)

/-- Characterization of `IsApproxMDSCode`. -/
@[simp, grind =]
theorem isApproxMDSCode_iff [Field F] [Fintype F] [DecidableEq F]
    {C : LinearCode F (Fin n)} {k : ℕ} :
    IsApproxMDSCode C k ↔
      IsLinearNKCode C k ∧ HasNoLowWeightWords (C : Set (Fin n → F)) k ∧
        HasApproxMDSHighWeights (C : Set (Fin n → F)) k := Iff.rfl

/-- Every `[n, k]_q`-MDS linear code ($1 \le k \le n \le q$) satisfies the approximate-MDS
code property `IsApproxMDSCode C k`. -/
theorem isApproxMDSCode_of_isMDS [Field F] [Fintype F] [DecidableEq F]
    {C : LinearCode F (Fin n)} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnq : n ≤ Fintype.card F)
    (hC : IsLinearNKCode C k) (hMDS : IsMDS C) :
    IsApproxMDSCode C k := by
  have hdim : Module.finrank F C = k := isLinearNKCode_iff.mp hC
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F := by omega
  refine ⟨hC, ?_, ?_⟩
  · intro w hw1 hw_low
    have hw_le_sub : (w : ℝ) ≤ (n : ℝ) - (k : ℝ) :=
      hw_low.trans (lowWeightThreshold_le_sub hq1)
    have hw_le_nk : w ≤ n - k := by
      rw [← Nat.cast_sub hkn] at hw_le_sub
      exact_mod_cast hw_le_sub
    exact weightDistribution_eq_zero_of_isMDS_of_le hMDS hdim hw1 hw_le_nk
  · intro w hw_up hwn
    have hw1 : 1 ≤ w := by omega
    have hw_ge : n - k + 1 ≤ w := by omega
    rw [weightDistribution_eq_mdsWeightLambda_of_isMDS hk1 hkn hMDS hdim hw1 hwn]
    have hlam_nonneg : 0 ≤ mdsWeightLambda n k (Fintype.card F) w :=
      le_of_lt (mdsWeightLambda_pos hw_ge hwn hnq hq2)
    have hdelta_nonneg : 0 ≤ 3 * (n : ℝ) / (Fintype.card F : ℝ) := by positivity
    constructor
    · nlinarith
    · nlinarith

/-- Numeric property `(a1)` on a weight-count function `N : ℕ → ℝ`:
for every weight $1 \le w \le w_{\mathrm{low}}(n, k, q)$, $N(w) < 1$. -/
def SatisfiesLowWeightBound (n k q : ℕ) (N : ℕ → ℝ) : Prop :=
  ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ lowWeightThreshold n k q → N w < 1

/-- Defining equation for `SatisfiesLowWeightBound`. -/
theorem satisfiesLowWeightBound_def (n k q : ℕ) (N : ℕ → ℝ) :
    SatisfiesLowWeightBound n k q N =
      (∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ lowWeightThreshold n k q → N w < 1) := (rfl)

/-- Characterization of `SatisfiesLowWeightBound`. -/
@[simp, grind =]
theorem satisfiesLowWeightBound_iff {n k q : ℕ} {N : ℕ → ℝ} :
    SatisfiesLowWeightBound n k q N ↔
      ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ lowWeightThreshold n k q → N w < 1 := Iff.rfl

/-- Numeric property `(a2)` on a weight-count function `N : ℕ → ℝ`:
for every weight $n - k + 5 \le w \le n$, $N(w)$ lies between
$\lambda_w(1 - 3n / q)$ and $\lambda_w(1 + 3n / q)$. -/
def SatisfiesHighWeightApprox (n k q : ℕ) (N : ℕ → ℝ) : Prop :=
  ∀ w : ℕ, n - k + 5 ≤ w → w ≤ n →
    mdsWeightLambda n k q w * (1 - 3 * (n : ℝ) / (q : ℝ)) ≤ N w ∧
      N w ≤ mdsWeightLambda n k q w * (1 + 3 * (n : ℝ) / (q : ℝ))

/-- Defining equation for `SatisfiesHighWeightApprox`. -/
theorem satisfiesHighWeightApprox_def (n k q : ℕ) (N : ℕ → ℝ) :
    SatisfiesHighWeightApprox n k q N =
      (∀ w : ℕ, n - k + 5 ≤ w → w ≤ n →
        mdsWeightLambda n k q w * (1 - 3 * (n : ℝ) / (q : ℝ)) ≤ N w ∧
          N w ≤ mdsWeightLambda n k q w * (1 + 3 * (n : ℝ) / (q : ℝ))) := (rfl)

/-- Characterization of `SatisfiesHighWeightApprox`. -/
@[simp, grind =]
theorem satisfiesHighWeightApprox_iff {n k q : ℕ} {N : ℕ → ℝ} :
    SatisfiesHighWeightApprox n k q N ↔
      ∀ w : ℕ, n - k + 5 ≤ w → w ≤ n →
        mdsWeightLambda n k q w * (1 - 3 * (n : ℝ) / (q : ℝ)) ≤ N w ∧
          N w ≤ mdsWeightLambda n k q w * (1 + 3 * (n : ℝ) / (q : ℝ)) := Iff.rfl

/-- For an integer-valued weight distribution, `SatisfiesLowWeightBound` on the real cast is
equivalent to `HasNoLowWeightWords`. -/
theorem satisfiesLowWeightBound_weightDistribution_iff
    [Zero F] [Fintype F] [DecidableEq F]
    {C : Set (Fin n → F)} {k : ℕ} :
    SatisfiesLowWeightBound n k (Fintype.card F)
        (fun w ↦ (C.weightDistribution w : ℝ)) ↔
      HasNoLowWeightWords C k := by
  simp only [satisfiesLowWeightBound_iff, hasNoLowWeightWords_iff]
  refine forall_congr' fun w ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← Nat.cast_one, Nat.cast_lt, Nat.lt_one_iff]

/-- For an integer-valued weight distribution, `SatisfiesHighWeightApprox` on the real cast is
definitionally equivalent to `HasApproxMDSHighWeights`. -/
theorem satisfiesHighWeightApprox_weightDistribution_iff
    [Zero F] [Fintype F] [DecidableEq F]
    {C : Set (Fin n → F)} {k : ℕ} :
    SatisfiesHighWeightApprox n k (Fintype.card F)
        (fun w ↦ (C.weightDistribution w : ℝ)) ↔
      HasApproxMDSHighWeights C k := Iff.rfl

/-! ### Section 2: Low-weight expectation and union-bound estimates -/

/-- Upper bound $\mu_w \le \binom{n}{w} q^w / q^{n - k}$ for $k \le n$, $w \le n$, and $1 \le q$. -/
theorem expectedWeightMu_le_choose_mul_pow_div {n k q w : ℕ}
    (hkn : k ≤ n) (hwn : w ≤ n) (hq1 : 1 ≤ q) :
    expectedWeightMu n k q w ≤ (n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k) := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hchoose_pos : 0 < (n.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hwn)
  have hB_nonneg : 0 ≤ (n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k) :=
    le_of_lt (div_pos (mul_pos hchoose_pos (pow_pos hq_pos w)) (pow_pos hq_pos (n - k)))
  have hinv_le1 : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hq_ge1 (le_of_lt hq_pos)
  have h1q_nonneg : 0 ≤ 1 - 1 / (q : ℝ) := sub_nonneg.mpr hinv_le1
  have h1q_le1 : 1 - 1 / (q : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  have hpow_le1 : (1 - 1 / (q : ℝ)) ^ w ≤ 1 := pow_le_one₀ h1q_nonneg h1q_le1
  have hqk_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ k := one_le_pow₀ hq_ge1
  have h1qk_nonneg : 0 ≤ 1 - 1 / (q : ℝ) ^ k :=
    sub_nonneg.mpr (div_le_one_of_le₀ hqk_ge1 (by positivity))
  have h1qk_le1 : 1 - 1 / (q : ℝ) ^ k ≤ 1 := sub_le_self 1 (by positivity)
  have hprod_le1 : (1 - 1 / (q : ℝ)) ^ w * (1 - 1 / (q : ℝ) ^ k) ≤ 1 := by
    calc (1 - 1 / (q : ℝ)) ^ w * (1 - 1 / (q : ℝ) ^ k)
        ≤ 1 * 1 := mul_le_mul hpow_le1 h1qk_le1 h1qk_nonneg zero_le_one
      _ = 1 := mul_one 1
  rw [expectedWeightMu_eq_mul_one_sub hkn hq1, mul_assoc]
  exact mul_le_of_le_one_right hB_nonneg hprod_le1

/-- For any $n, w \in \mathbb{N}$, $\binom{n}{w} \le e^n$. -/
theorem natCast_choose_le_exp (n w : ℕ) :
    (n.choose w : ℝ) ≤ Real.exp (n : ℝ) := by
  have hchoose : (n.choose w : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast @Nat.choose_le_two_pow n w
  have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n :=
    pow_le_pow_left₀ (by norm_num) h2_le_exp n
  have hexp : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  exact hchoose.trans (hpow.trans_eq hexp)

/-- For $2 \le q$, $q^{n / \log q} = e^n$. -/
theorem rpow_div_log_eq_exp (n : ℕ) {q : ℕ} (hq2 : 2 ≤ q) :
    (q : ℝ) ^ ((n : ℝ) / Real.log (q : ℝ)) = Real.exp (n : ℝ) := by
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  rw [Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ (ne_of_gt hlog_pos)]

/-- For $1 \le n$ and $2 \le q$, $\binom{n}{w} \le 4 e n \cdot q^{n / \log q}$. -/
theorem natCast_choose_le_four_mul_exp_mul_rpow {n q : ℕ} (w : ℕ)
    (hn1 : 1 ≤ n) (hq2 : 2 ≤ q) :
    (n.choose w : ℝ) ≤
      4 * Real.exp 1 * (n : ℝ) * (q : ℝ) ^ ((n : ℝ) / Real.log (q : ℝ)) := by
  rw [rpow_div_log_eq_exp n hq2]
  have hexp_pos : 0 < Real.exp (n : ℝ) := Real.exp_pos (n : ℝ)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have he1_ge1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hcoeff : (1 : ℝ) ≤ 4 * Real.exp 1 * (n : ℝ) := by nlinarith
  calc (n.choose w : ℝ)
      ≤ Real.exp (n : ℝ) := natCast_choose_le_exp n w
    _ = 1 * Real.exp (n : ℝ) := (one_mul _).symm
    _ ≤ 4 * Real.exp 1 * (n : ℝ) * Real.exp (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff (le_of_lt hexp_pos)

/-- Upper bound on the expected weight count $\mu_w$:
for $1 \le n$, $k \le n$, $w \le n$, and $2 \le q$,
$$\mu_w \le 4 e n \cdot q^{n / \log q} \cdot \frac{q^w}{q^{n - k}}.$$ -/
theorem expectedWeightMu_le_four_mul_exp_mul_rpow_mul_div {n k q w : ℕ}
    (hn1 : 1 ≤ n) (hkn : k ≤ n) (hwn : w ≤ n) (hq2 : 2 ≤ q) :
    expectedWeightMu n k q w ≤
      4 * Real.exp 1 * (n : ℝ) * (q : ℝ) ^ ((n : ℝ) / Real.log (q : ℝ)) *
        ((q : ℝ) ^ w / (q : ℝ) ^ (n - k)) := by
  have hq1 : 1 ≤ q := by omega
  have hmu := expectedWeightMu_le_choose_mul_pow_div hkn hwn hq1
  have hchoose := natCast_choose_le_four_mul_exp_mul_rpow w hn1 hq2
  have hpow_nonneg : 0 ≤ (q : ℝ) ^ w / (q : ℝ) ^ (n - k) := by positivity
  rw [mul_div_assoc] at hmu
  exact hmu.trans (mul_le_mul_of_nonneg_right hchoose hpow_nonneg)

/-- Pointwise low-weight expectation bound:
for $1 \le n$, $k \le n$, $2 \le q$, and any weight $w$ satisfying
$w \le w_{\mathrm{low}}(n, k, q)$,
$$\mu_w \le 4 e n \cdot e^{-n}.$$ -/
theorem expectedWeightMu_le_of_le_lowWeightThreshold {n k q w : ℕ}
    (hn1 : 1 ≤ n) (hkn : k ≤ n) (hq2 : 2 ≤ q)
    (hw : (w : ℝ) ≤ lowWeightThreshold n k q) :
    expectedWeightMu n k q w ≤ 4 * Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ)) := by
  have hq1 : 1 ≤ q := by omega
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt1
  have hwn_real : (w : ℝ) ≤ (n : ℝ) := hw.trans (lowWeightThreshold_le_nat hq1)
  have hwn : w ≤ n := by exact_mod_cast hwn_real
  have hstep1 := expectedWeightMu_le_four_mul_exp_mul_rpow_mul_div hn1 hkn hwn hq2
  rw [rpow_div_log_eq_exp n hq2] at hstep1
  have hq_pow_div :
      (q : ℝ) ^ w / (q : ℝ) ^ (n - k) =
        Real.exp (Real.log (q : ℝ) * ((w : ℝ) - ((n : ℝ) - (k : ℝ)))) := by
    have hqw : (q : ℝ) ^ w = Real.exp (Real.log (q : ℝ) * (w : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]
    have hqnk : (q : ℝ) ^ (n - k) = Real.exp (Real.log (q : ℝ) * ((n : ℝ) - (k : ℝ))) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, Nat.cast_sub hkn]
    rw [hqw, hqnk, ← Real.exp_sub, ← mul_sub]
  have hw_sub : (w : ℝ) - ((n : ℝ) - (k : ℝ)) ≤ -2 * (n : ℝ) / Real.log (q : ℝ) := by
    rw [lowWeightThreshold_def] at hw
    have : -2 * (n : ℝ) / Real.log (q : ℝ) = -(2 * (n : ℝ) / Real.log (q : ℝ)) := by ring
    linarith
  have hlog_mul :
      Real.log (q : ℝ) * ((w : ℝ) - ((n : ℝ) - (k : ℝ))) ≤ -2 * (n : ℝ) := by
    calc Real.log (q : ℝ) * ((w : ℝ) - ((n : ℝ) - (k : ℝ)))
        ≤ Real.log (q : ℝ) * (-2 * (n : ℝ) / Real.log (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hw_sub (le_of_lt hlog_pos)
      _ = -2 * (n : ℝ) := mul_div_cancel₀ _ (ne_of_gt hlog_pos)
  have hexp_le : (q : ℝ) ^ w / (q : ℝ) ^ (n - k) ≤ Real.exp (-2 * (n : ℝ)) := by
    rw [hq_pow_div]
    exact Real.exp_le_exp.mpr hlog_mul
  have hprod_exp :
      Real.exp (n : ℝ) * ((q : ℝ) ^ w / (q : ℝ) ^ (n - k)) ≤ Real.exp (-(n : ℝ)) := by
    calc Real.exp (n : ℝ) * ((q : ℝ) ^ w / (q : ℝ) ^ (n - k))
        ≤ Real.exp (n : ℝ) * Real.exp (-2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((n : ℝ) + -2 * (n : ℝ)) := (Real.exp_add _ _).symm
      _ = Real.exp (-(n : ℝ)) := by ring_nf
  have hcoeff_nonneg : 0 ≤ 4 * Real.exp 1 * (n : ℝ) := by positivity
  calc expectedWeightMu n k q w
      ≤ 4 * Real.exp 1 * (n : ℝ) * (Real.exp (n : ℝ) * ((q : ℝ) ^ w / (q : ℝ) ^ (n - k))) := by
        linarith [hstep1]
    _ ≤ 4 * Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_exp hcoeff_nonneg

/-- Sum of low-weight expectations over all weights $1 \le w \le w_{\mathrm{low}}(n, k, q)$:
for $1 \le n$, $k \le n$, and $2 \le q$,
$$\sum_{1 \le w \le w_{\mathrm{low}}} \mu_w \le 4 e n^2 \cdot e^{-n}.$$ -/
theorem sum_expectedWeightMu_lowWeight_le {n k q : ℕ}
    (hn1 : 1 ≤ n) (hkn : k ≤ n) (hq2 : 2 ≤ q) :
    (∑ w ∈ (Finset.Icc 1 n).filter (fun w : ℕ ↦ (w : ℝ) ≤ lowWeightThreshold n k q),
      expectedWeightMu n k q w) ≤
      4 * Real.exp 1 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ)) := by
  let S : Finset ℕ := (Finset.Icc 1 n).filter (fun w : ℕ ↦ (w : ℝ) ≤ lowWeightThreshold n k q)
  have hcard : (S.card : ℝ) ≤ (n : ℝ) := by
    have hnat : S.card ≤ n := by
      calc S.card ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
        _ = n := by simp
    exact_mod_cast hnat
  have hterm_nonneg : 0 ≤ 4 * Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ)) := by positivity
  calc (∑ w ∈ S, expectedWeightMu n k q w)
      ≤ ∑ _w ∈ S, (4 * Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ))) := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        exact expectedWeightMu_le_of_le_lowWeightThreshold hn1 hkn hq2 (Finset.mem_filter.mp hw).2
    _ = (S.card : ℝ) * (4 * Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (4 * Real.exp 1 * (n : ℝ) * Real.exp (-(n : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard hterm_nonneg
    _ = 4 * Real.exp 1 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ)) := by ring

/-! ### Section 3: High-weight expectation lower bound, Chebyshev ratio, and comparison -/

private lemma one_sub_div_le_one_sub_inv_pow {q : ℝ} (hq1 : 1 ≤ q) (w : ℕ) :
    1 - (w : ℝ) / q ≤ (1 - 1 / q) ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have h1q : 0 ≤ 1 - 1 / q := sub_nonneg.mpr (div_le_one_of_le₀ hq1 (le_of_lt hq_pos))
    have hmul : (1 - (w : ℝ) / q) * (1 - 1 / q) ≤ (1 - 1 / q) ^ w * (1 - 1 / q) :=
      mul_le_mul_of_nonneg_right ih h1q
    have hnonneg : 0 ≤ (w : ℝ) / q ^ 2 := by positivity
    have hident : (1 - (w : ℝ) / q) * (1 - 1 / q) =
        1 - ((w : ℝ) + 1) / q + (w : ℝ) / q ^ 2 := by
      field_simp
      ring
    linarith

/-- Lower bound on the expected weight count $\mu_w$:
for $k \le n$ and $1 \le q$,
$$\frac{\binom{n}{w} q^w}{q^{n - k}} \left(1 - \frac{w}{q}\right)
  \left(1 - \frac{1}{q^k}\right) \le \mu_w.$$ -/
theorem mul_one_sub_div_mul_one_sub_le_expectedWeightMu {n k q w : ℕ}
    (hkn : k ≤ n) (hq1 : 1 ≤ q) :
    ((n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)) *
      (1 - (w : ℝ) / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ k) ≤
      expectedWeightMu n k q w := by
  rw [expectedWeightMu_eq_mul_one_sub hkn hq1]
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hB_nonneg : 0 ≤ (n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k) := by
    have : 0 ≤ (n.choose w : ℝ) := Nat.cast_nonneg (n.choose w)
    positivity
  have hqk_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ k := one_le_pow₀ hq_ge1
  have h1qk_nonneg : 0 ≤ 1 - 1 / (q : ℝ) ^ k :=
    sub_nonneg.mpr (div_le_one_of_le₀ hqk_ge1 (by positivity))
  have hbern : 1 - (w : ℝ) / (q : ℝ) ≤ (1 - 1 / (q : ℝ)) ^ w :=
    one_sub_div_le_one_sub_inv_pow hq_ge1 w
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbern hB_nonneg) h1qk_nonneg

/-- High-weight lower bound on the factored product:
for $1 \le k$, $n - k + 5 \le w \le n$, and $2n \le q$,
$$\frac{n^5}{4} \le \frac{\binom{n}{w} q^w}{q^{n - k}} \left(1 - \frac{w}{q}\right)
  \left(1 - \frac{1}{q^k}\right).$$ -/
theorem pow_five_div_four_le_mul_one_sub_div {n k q w : ℕ}
    (hk1 : 1 ≤ k) (hw : n - k + 5 ≤ w) (hwn : w ≤ n) (hnq : 2 * n ≤ q) :
    (n : ℝ) ^ 5 / 4 ≤
      ((n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)) *
        (1 - (w : ℝ) / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ k) := by
  have hn5 : 5 ≤ n := by omega
  have hq2 : 2 ≤ q := by omega
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_ge1 : (1 : ℝ) ≤ (n.choose w : ℝ) := by
    exact_mod_cast Nat.choose_pos hwn
  have hpow_ge : (n : ℝ) ^ 5 ≤ (q : ℝ) ^ w / (q : ℝ) ^ (n - k) := by
    have hw_split : w = (n - k) + (5 + (w - (n - k + 5))) := by omega
    have hq_ne0 : (q : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (ne_of_gt hq_pos)
    have hdiv_eq :
        (q : ℝ) ^ w / (q : ℝ) ^ (n - k) =
          (q : ℝ) ^ 5 * (q : ℝ) ^ (w - (n - k + 5)) := by
      conv_lhs => rw [hw_split, pow_add, mul_div_cancel_left₀ _ hq_ne0, pow_add]
    rw [hdiv_eq]
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hextra_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (w - (n - k + 5)) := one_le_pow₀ hq_ge1
    have hnq_real : (n : ℝ) ≤ (q : ℝ) := by
      have : n ≤ q := by omega
      exact_mod_cast this
    have hn5_le_q5 : (n : ℝ) ^ 5 ≤ (q : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg n) hnq_real 5
    calc (n : ℝ) ^ 5 ≤ (q : ℝ) ^ 5 * 1 := by linarith
      _ ≤ (q : ℝ) ^ 5 * (q : ℝ) ^ (w - (n - k + 5)) :=
        mul_le_mul_of_nonneg_left hextra_ge1 (by positivity)
  have hB_ge : (n : ℝ) ^ 5 ≤ (n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k) := by
    rw [mul_div_assoc]
    calc (n : ℝ) ^ 5 = 1 * (n : ℝ) ^ 5 := (one_mul _).symm
      _ ≤ (n.choose w : ℝ) * ((q : ℝ) ^ w / (q : ℝ) ^ (n - k)) :=
        mul_le_mul hchoose_ge1 hpow_ge (by positivity) (by positivity)
  have hwq_ge_half : (1 : ℝ) / 2 ≤ 1 - (w : ℝ) / (q : ℝ) := by
    have h2w_le_q : 2 * (w : ℝ) ≤ (q : ℝ) := by
      have : 2 * w ≤ q := by omega
      exact_mod_cast this
    have hdiv : (w : ℝ) / (q : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hq_pos]
      linarith
    linarith
  have hqk_ge_half : (1 : ℝ) / 2 ≤ 1 - 1 / (q : ℝ) ^ k := by
    have h2_le_qk_nat : 2 ≤ q ^ k :=
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
        _ ≤ q ^ k := Nat.pow_le_pow_left hq2 k
    have h2_le_qk : (2 : ℝ) ≤ (q : ℝ) ^ k := by exact_mod_cast h2_le_qk_nat
    have hqk_pos : 0 < (q : ℝ) ^ k := pow_pos hq_pos k
    have hdiv : 1 / (q : ℝ) ^ k ≤ 1 / 2 := by
      rw [div_le_iff₀ hqk_pos]
      linarith
    linarith
  calc (n : ℝ) ^ 5 / 4 = (n : ℝ) ^ 5 * (1 / 2) * (1 / 2) := by ring
    _ ≤ ((n.choose w : ℝ) * (q : ℝ) ^ w / (q : ℝ) ^ (n - k)) *
          (1 - (w : ℝ) / (q : ℝ)) * (1 - 1 / (q : ℝ) ^ k) :=
        mul_le_mul (mul_le_mul hB_ge hwq_ge_half (by norm_num) (by positivity))
          hqk_ge_half (by norm_num) (by positivity)

/-- High-weight lower bound on the expected weight count $\mu_w$:
for $1 \le k \le n$, $n - k + 5 \le w \le n$, and $2n \le q$,
$$\frac{n^5}{4} \le \mu_w.$$ -/
theorem pow_five_div_four_le_expectedWeightMu {n k q w : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hw : n - k + 5 ≤ w) (hwn : w ≤ n) (hnq : 2 * n ≤ q) :
    (n : ℝ) ^ 5 / 4 ≤ expectedWeightMu n k q w := by
  have hq1 : 1 ≤ q := by omega
  exact (pow_five_div_four_le_mul_one_sub_div hk1 hw hwn hnq).trans
    (mul_one_sub_div_mul_one_sub_le_expectedWeightMu hkn hq1)

/-- First Chebyshev ratio step:
for $1 \le k$, $w \le n$, $2 \le q$, and any variance proxy $v \le (2q + 1)\mu_w$,
$$\frac{n^2 v}{\mu_w^2} \le \frac{n^2 (2q + 1)}{\mu_w}.$$ -/
theorem chebyshev_ratio_le_of_variance_bound {n k q w : ℕ} {v : ℝ}
    (hk1 : 1 ≤ k) (hwn : w ≤ n) (hq2 : 2 ≤ q)
    (hv : v ≤ (2 * (q : ℝ) + 1) * expectedWeightMu n k q w) :
    (n : ℝ) ^ 2 * v / (expectedWeightMu n k q w) ^ 2 ≤
      (n : ℝ) ^ 2 * (2 * (q : ℝ) + 1) / expectedWeightMu n k q w := by
  have hmu_pos : 0 < expectedWeightMu n k q w := expectedWeightMu_pos hk1 hwn hq2
  have hmu2_pos : 0 < (expectedWeightMu n k q w) ^ 2 := sq_pos_of_pos hmu_pos
  have hn2_nonneg : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
  calc (n : ℝ) ^ 2 * v / (expectedWeightMu n k q w) ^ 2
      ≤ (n : ℝ) ^ 2 * ((2 * (q : ℝ) + 1) * expectedWeightMu n k q w) /
          (expectedWeightMu n k q w) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hn2_nonneg) (le_of_lt hmu2_pos)
    _ = (n : ℝ) ^ 2 * (2 * (q : ℝ) + 1) / expectedWeightMu n k q w := by
        have hmu_ne : expectedWeightMu n k q w ≠ 0 := ne_of_gt hmu_pos
        field_simp

/-- Second Chebyshev ratio step:
for $1 \le k \le n$, $n - k + 5 \le w \le n$, and $2n \le q$,
$$\frac{n^2 (2q + 1)}{\mu_w} \le \frac{4(2q + 1)}{n^3}.$$ -/
theorem chebyshev_mid_le_four_mul_div_pow_three {n k q w : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hw : n - k + 5 ≤ w) (hwn : w ≤ n) (hnq : 2 * n ≤ q) :
    (n : ℝ) ^ 2 * (2 * (q : ℝ) + 1) / expectedWeightMu n k q w ≤
      4 * (2 * (q : ℝ) + 1) / (n : ℝ) ^ 3 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn5_pos : 0 < (n : ℝ) ^ 5 / 4 := by positivity
  have hmu_ge : (n : ℝ) ^ 5 / 4 ≤ expectedWeightMu n k q w :=
    pow_five_div_four_le_expectedWeightMu hk1 hkn hw hwn hnq
  have hnum_nonneg : 0 ≤ (n : ℝ) ^ 2 * (2 * (q : ℝ) + 1) := by positivity
  calc (n : ℝ) ^ 2 * (2 * (q : ℝ) + 1) / expectedWeightMu n k q w
      ≤ (n : ℝ) ^ 2 * (2 * (q : ℝ) + 1) / ((n : ℝ) ^ 5 / 4) :=
        div_le_div_of_nonneg_left hnum_nonneg hn5_pos hmu_ge
    _ = 4 * (2 * (q : ℝ) + 1) / (n : ℝ) ^ 3 := by
        have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp

/-- Combined Chebyshev ratio bound:
for $1 \le k \le n$, $n - k + 5 \le w \le n$, $2n \le q$, and $v \le (2q + 1)\mu_w$,
$$\frac{n^2 v}{\mu_w^2} \le \frac{4(2q + 1)}{n^3}.$$ -/
theorem chebyshev_ratio_le_four_mul_div_pow_three {n k q w : ℕ} {v : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hw : n - k + 5 ≤ w) (hwn : w ≤ n) (hnq : 2 * n ≤ q)
    (hv : v ≤ (2 * (q : ℝ) + 1) * expectedWeightMu n k q w) :
    (n : ℝ) ^ 2 * v / (expectedWeightMu n k q w) ^ 2 ≤
      4 * (2 * (q : ℝ) + 1) / (n : ℝ) ^ 3 := by
  have hq2 : 2 ≤ q := by omega
  exact (chebyshev_ratio_le_of_variance_bound hk1 hwn hq2 hv).trans
    (chebyshev_mid_le_four_mul_div_pow_three hk1 hkn hw hwn hnq)

/-- Union bound over the high-weight range $n - k + 5 \le w \le n$:
if $p(w) \le \frac{4(2q + 1)}{n^3}$ for all $w \in [n - k + 5, n]$, then
$$\sum_{w = n - k + 5}^{n} p(w) \le \frac{4(2q + 1)}{n^2}.$$ -/
theorem sum_highWeight_chebyshev_bound_le {n k q : ℕ} {p : ℕ → ℝ}
    (hp : ∀ w ∈ Finset.Icc (n - k + 5) n, p w ≤ 4 * (2 * (q : ℝ) + 1) / (n : ℝ) ^ 3) :
    (∑ w ∈ Finset.Icc (n - k + 5) n, p w) ≤
      4 * (2 * (q : ℝ) + 1) / (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hsub : Finset.Icc (n - k + 5) n ⊆ Finset.Icc 1 n := by
      intro w hw
      rw [Finset.mem_Icc] at hw ⊢
      exact ⟨by omega, hw.2⟩
    have hcard : ((Finset.Icc (n - k + 5) n).card : ℝ) ≤ (n : ℝ) := by
      have hnat : (Finset.Icc (n - k + 5) n).card ≤ n := by
        calc (Finset.Icc (n - k + 5) n).card
            ≤ (Finset.Icc 1 n).card := Finset.card_le_card hsub
          _ = n := by simp
      exact_mod_cast hnat
    have hterm_nonneg : 0 ≤ 4 * (2 * (q : ℝ) + 1) / (n : ℝ) ^ 3 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn_pos)
    calc (∑ w ∈ Finset.Icc (n - k + 5) n, p w)
        ≤ ∑ _w ∈ Finset.Icc (n - k + 5) n, (4 * (2 * (q : ℝ) + 1) / (n : ℝ) ^ 3) :=
          Finset.sum_le_sum hp
      _ = ((Finset.Icc (n - k + 5) n).card : ℝ) * (4 * (2 * (q : ℝ) + 1) / (n : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (4 * (2 * (q : ℝ) + 1) / (n : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hcard hterm_nonneg
      _ = 4 * (2 * (q : ℝ) + 1) / (n : ℝ) ^ 2 := by
          field_simp

/-- Intermediate comparison between $N$ and $\lambda_w$ given concentration of $N$ around $\mu_w$:
if $1 \le k \le n$, $n - k + 1 \le w \le n$, $2n \le q$, and
$\mu_w(1 - 1 / n) \le N \le \mu_w(1 + 1 / n)$, then
$$\lambda_w \left(1 - \frac{w}{q}\right)\left(1 - \frac{1}{n}\right) \le N \le
  \lambda_w \frac{1 + 1 / n}{(1 - 1 / q)(1 - (w - 1) / q)}.$$ -/
theorem mdsWeightLambda_intermediate_bounds_of_expectedWeightMu_approx
    {n k q w : ℕ} {N : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hw1 : n - k + 1 ≤ w) (hwn : w ≤ n)
    (hnq : 2 * n ≤ q)
    (hN_lo : expectedWeightMu n k q w * (1 - 1 / (n : ℝ)) ≤ N)
    (hN_hi : N ≤ expectedWeightMu n k q w * (1 + 1 / (n : ℝ))) :
    mdsWeightLambda n k q w * (1 - (w : ℝ) / (q : ℝ)) * (1 - 1 / (n : ℝ)) ≤ N ∧
      N ≤ mdsWeightLambda n k q w *
        ((1 + 1 / (n : ℝ)) /
          ((1 - 1 / (q : ℝ)) * (1 - ((w : ℝ) - 1) / (q : ℝ)))) := by
  have hn1 : 1 ≤ n := by omega
  have hq2 : 2 ≤ q := by omega
  have hnq' : n ≤ q := by omega
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmu_pos : 0 < expectedWeightMu n k q w := expectedWeightMu_pos hk1 hwn hq2
  have h1n_nonneg : 0 ≤ 1 - 1 / (n : ℝ) := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact sub_nonneg.mpr (div_le_one_of_le₀ hn_ge1 (by positivity))
  have hlam_le_mu : mdsWeightLambda n k q w * (1 - (w : ℝ) / (q : ℝ)) ≤
      expectedWeightMu n k q w := by
    have hub := mul_mdsWeightLambda_div_expectedWeightMu_le_one hk1 hkn hw1 hwn hnq' hq2
    rw [mul_comm, div_mul_eq_mul_div, div_le_one hmu_pos] at hub
    exact hub
  have h1q_pos : 0 < 1 - 1 / (q : ℝ) := by
    rw [sub_pos, div_lt_iff₀ hq_pos, one_mul]
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hw1q_pos : 0 < 1 - ((w : ℝ) - 1) / (q : ℝ) := by
    rw [sub_pos, div_lt_iff₀ hq_pos, one_mul]
    have : (w : ℝ) ≤ (q : ℝ) := by exact_mod_cast hwn.trans hnq'
    linarith
  have hD_pos : 0 < (1 - 1 / (q : ℝ)) * (1 - ((w : ℝ) - 1) / (q : ℝ)) :=
    mul_pos h1q_pos hw1q_pos
  have hmu_le_lam :
      expectedWeightMu n k q w ≤
        mdsWeightLambda n k q w /
          ((1 - 1 / (q : ℝ)) * (1 - ((w : ℝ) - 1) / (q : ℝ))) := by
    have hlb := le_mdsWeightLambda_div_expectedWeightMu hk1 hkn hw1 hwn hnq' hq2
    rw [le_div_iff₀ hmu_pos] at hlb
    rw [le_div_iff₀ hD_pos, mul_comm]
    exact hlb
  have h1n_add_nonneg : 0 ≤ 1 + 1 / (n : ℝ) := by positivity
  constructor
  · exact (mul_le_mul_of_nonneg_right hlam_le_mu h1n_nonneg).trans hN_lo
  · calc N ≤ expectedWeightMu n k q w * (1 + 1 / (n : ℝ)) := hN_hi
      _ ≤ (mdsWeightLambda n k q w /
            ((1 - 1 / (q : ℝ)) * (1 - ((w : ℝ) - 1) / (q : ℝ)))) *
            (1 + 1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hmu_le_lam h1n_add_nonneg
      _ = mdsWeightLambda n k q w *
            ((1 + 1 / (n : ℝ)) /
              ((1 - 1 / (q : ℝ)) * (1 - ((w : ℝ) - 1) / (q : ℝ)))) := by
          ring

/-- Lower-factor simplification in the high-weight comparison step:
for $1 \le n$, $w \le n$, $1 \le q$, and $q \le n^2$,
$$1 - \frac{3n}{q} \le \left(1 - \frac{w}{q}\right)\left(1 - \frac{1}{n}\right).$$ -/
theorem one_sub_three_mul_div_le_mul_one_sub {n q w : ℕ}
    (hn1 : 1 ≤ n) (hwn : w ≤ n) (hq1 : 1 ≤ q) (hqn2 : q ≤ n ^ 2) :
    1 - 3 * (n : ℝ) / (q : ℝ) ≤ (1 - (w : ℝ) / (q : ℝ)) * (1 - 1 / (n : ℝ)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h1n_nonneg : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ hn_ge1 (le_of_lt hn_pos))
  have hwn_real : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hwn
  have hwq_le : (w : ℝ) / (q : ℝ) ≤ (n : ℝ) / (q : ℝ) :=
    div_le_div_of_nonneg_right hwn_real (le_of_lt hq_pos)
  have hstep1 :
      (1 - (n : ℝ) / (q : ℝ)) * (1 - 1 / (n : ℝ)) ≤
        (1 - (w : ℝ) / (q : ℝ)) * (1 - 1 / (n : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) h1n_nonneg
  have hqn2_real : (q : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hqn2
  have h1n_le_nq : 1 / (n : ℝ) ≤ (n : ℝ) / (q : ℝ) := by
    rw [div_le_div_iff₀ hn_pos hq_pos]
    nlinarith
  have hident :
      (1 - (n : ℝ) / (q : ℝ)) * (1 - 1 / (n : ℝ)) =
        1 - (n : ℝ) / (q : ℝ) - 1 / (n : ℝ) + 1 / (q : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp
    ring
  have h1q_nonneg : 0 ≤ 1 / (q : ℝ) := by positivity
  have hnq_nonneg : 0 ≤ (n : ℝ) / (q : ℝ) := by positivity
  have h3nq : 3 * (n : ℝ) / (q : ℝ) = 3 * ((n : ℝ) / (q : ℝ)) := by ring
  linarith

/-- First upper-factor inequality in the high-weight comparison step:
for $1 \le n$, $w \le n$, and $2n \le q$,
$$\frac{1 + 1 / n}{(1 - 1 / q)(1 - (w - 1) / q)} \le
  \left(1 + \frac{1}{n}\right)\left(1 + \frac{2}{q}\right)\left(1 + \frac{2n}{q}\right).$$ -/
theorem div_one_sub_mul_le_three_factors {n q w : ℕ}
    (hn1 : 1 ≤ n) (hwn : w ≤ n) (hnq : 2 * n ≤ q) :
    (1 + 1 / (n : ℝ)) /
        ((1 - 1 / (q : ℝ)) * (1 - ((w : ℝ) - 1) / (q : ℝ))) ≤
      (1 + 1 / (n : ℝ)) * (1 + 2 / (q : ℝ)) * (1 + 2 * (n : ℝ) / (q : ℝ)) := by
  have hq2 : 2 ≤ q := by omega
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have h2n_le_q : 2 * (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast hnq
  have hwn_real : (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hwn
  have h1q_pos : 0 < 1 - 1 / (q : ℝ) := by
    rw [sub_pos, div_lt_iff₀ hq_pos, one_mul]
    linarith
  have hw1q_pos : 0 < 1 - ((w : ℝ) - 1) / (q : ℝ) := by
    rw [sub_pos, div_lt_iff₀ hq_pos, one_mul]
    linarith
  have hfactor1 : 1 / (1 - 1 / (q : ℝ)) ≤ 1 + 2 / (q : ℝ) := by
    rw [div_le_iff₀ h1q_pos]
    have hprod : (1 + 2 / (q : ℝ)) * (1 - 1 / (q : ℝ)) =
        1 + ((q : ℝ) - 2) / (q : ℝ) ^ 2 := by
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
      field_simp
      ring
    have hrem_nonneg : 0 ≤ ((q : ℝ) - 2) / (q : ℝ) ^ 2 :=
      div_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hfactor2 : 1 / (1 - ((w : ℝ) - 1) / (q : ℝ)) ≤ 1 + 2 * (n : ℝ) / (q : ℝ) := by
    rw [div_le_iff₀ hw1q_pos]
    have hmono : 1 - (n : ℝ) / (q : ℝ) ≤ 1 - ((w : ℝ) - 1) / (q : ℝ) := by
      have : ((w : ℝ) - 1) / (q : ℝ) ≤ (n : ℝ) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hq_pos)
      linarith
    have hprod : (1 + 2 * (n : ℝ) / (q : ℝ)) * (1 - (n : ℝ) / (q : ℝ)) =
        1 + (n : ℝ) * ((q : ℝ) - 2 * (n : ℝ)) / (q : ℝ) ^ 2 := by
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
      field_simp
      ring
    have hrem_nonneg : 0 ≤ (n : ℝ) * ((q : ℝ) - 2 * (n : ℝ)) / (q : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith)) (sq_nonneg _)
    have h1 : (1 : ℝ) ≤ (1 + 2 * (n : ℝ) / (q : ℝ)) * (1 - (n : ℝ) / (q : ℝ)) := by
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  calc (1 + 1 / (n : ℝ)) /
          ((1 - 1 / (q : ℝ)) * (1 - ((w : ℝ) - 1) / (q : ℝ)))
      = (1 + 1 / (n : ℝ)) * (1 / (1 - 1 / (q : ℝ))) *
          (1 / (1 - ((w : ℝ) - 1) / (q : ℝ))) := by
        rw [div_eq_mul_one_div, ← one_div_mul_one_div, ← mul_assoc]
    _ ≤ (1 + 1 / (n : ℝ)) * (1 + 2 / (q : ℝ)) * (1 + 2 * (n : ℝ) / (q : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hfactor1 (by positivity))
          hfactor2 (by positivity) (by positivity)

/-- Second upper-factor inequality in the high-weight comparison step:
for $1 \le n$, $2n \le q$, and $18q \le n^2$,
$$\left(1 + \frac{1}{n}\right)\left(1 + \frac{2}{q}\right)\left(1 + \frac{2n}{q}\right) \le
  1 + \frac{3n}{q}.$$ -/
theorem three_factors_le_one_add_three_mul_div {n q : ℕ}
    (hn1 : 1 ≤ n) (hnq : 2 * n ≤ q) (hqn2 : 18 * q ≤ n ^ 2) :
    (1 + 1 / (n : ℝ)) * (1 + 2 / (q : ℝ)) * (1 + 2 * (n : ℝ) / (q : ℝ)) ≤
      1 + 3 * (n : ℝ) / (q : ℝ) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hq2 : 2 ≤ q := by omega
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_le_q : 2 * (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast hnq
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have h18q_le : 18 * (q : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hqn2
  have hden_pos : 0 < (n : ℝ) * (q : ℝ) ^ 2 := by positivity
  rw [← mul_le_mul_iff_left₀ hden_pos]
  have hlhs :
      (1 + 1 / (n : ℝ)) * (1 + 2 / (q : ℝ)) * (1 + 2 * (n : ℝ) / (q : ℝ)) *
          ((n : ℝ) * (q : ℝ) ^ 2) =
        (n : ℝ) * (q : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2 * (q : ℝ) +
          ((q : ℝ) ^ 2 + 4 * (n : ℝ) * (q : ℝ) + 4 * (n : ℝ) ^ 2 +
            2 * (q : ℝ) + 4 * (n : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    field_simp
    ring
  have hrhs :
      (1 + 3 * (n : ℝ) / (q : ℝ)) * ((n : ℝ) * (q : ℝ) ^ 2) =
        (n : ℝ) * (q : ℝ) ^ 2 + 3 * (n : ℝ) ^ 2 * (q : ℝ) := by
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    field_simp
  rw [hlhs, hrhs]
  have hb1 : 4 * (n : ℝ) * (q : ℝ) ≤ 2 * (q : ℝ) ^ 2 := by nlinarith
  have hb2 : 4 * (n : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
  have hb3 : 2 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hb4 : 4 * (n : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hb5 : 6 * (q : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * (q : ℝ) := by nlinarith
  linarith

/-- Combined upper-factor inequality in the high-weight comparison step:
for $1 \le n$, $w \le n$, $2n \le q$, and $18q \le n^2$,
$$\frac{1 + 1 / n}{(1 - 1 / q)(1 - (w - 1) / q)} \le 1 + \frac{3n}{q}.$$ -/
theorem div_one_sub_mul_le_one_add_three_mul_div {n q w : ℕ}
    (hn1 : 1 ≤ n) (hwn : w ≤ n) (hnq : 2 * n ≤ q) (hqn2 : 18 * q ≤ n ^ 2) :
    (1 + 1 / (n : ℝ)) /
        ((1 - 1 / (q : ℝ)) * (1 - ((w : ℝ) - 1) / (q : ℝ))) ≤
      1 + 3 * (n : ℝ) / (q : ℝ) :=
  (div_one_sub_mul_le_three_factors hn1 hwn hnq).trans
    (three_factors_le_one_add_three_mul_div hn1 hnq hqn2)

/-- High-weight comparison theorem:
if $1 \le k \le n$, $n - k + 1 \le w \le n$, $2n \le q$, $18q \le n^2$, and
$\mu_w(1 - 1 / n) \le N \le \mu_w(1 + 1 / n)$, then
$$\lambda_w \left(1 - \frac{3n}{q}\right) \le N \le \lambda_w \left(1 + \frac{3n}{q}\right).$$ -/
theorem mdsWeightLambda_approx_of_expectedWeightMu_approx
    {n k q w : ℕ} {N : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hw1 : n - k + 1 ≤ w) (hwn : w ≤ n)
    (hnq : 2 * n ≤ q) (hqn2 : 18 * q ≤ n ^ 2)
    (hN_lo : expectedWeightMu n k q w * (1 - 1 / (n : ℝ)) ≤ N)
    (hN_hi : N ≤ expectedWeightMu n k q w * (1 + 1 / (n : ℝ))) :
    mdsWeightLambda n k q w * (1 - 3 * (n : ℝ) / (q : ℝ)) ≤ N ∧
      N ≤ mdsWeightLambda n k q w * (1 + 3 * (n : ℝ) / (q : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hq2 : 2 ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hnq' : n ≤ q := by omega
  have hqn2' : q ≤ n ^ 2 := by omega
  have hlam_nonneg : 0 ≤ mdsWeightLambda n k q w :=
    le_of_lt (mdsWeightLambda_pos hw1 hwn hnq' hq2)
  obtain ⟨hmid_lo, hmid_hi⟩ :=
    mdsWeightLambda_intermediate_bounds_of_expectedWeightMu_approx
      hk1 hkn hw1 hwn hnq hN_lo hN_hi
  constructor
  · calc mdsWeightLambda n k q w * (1 - 3 * (n : ℝ) / (q : ℝ))
        ≤ mdsWeightLambda n k q w * ((1 - (w : ℝ) / (q : ℝ)) * (1 - 1 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (one_sub_three_mul_div_le_mul_one_sub hn1 hwn hq1 hqn2') hlam_nonneg
      _ = mdsWeightLambda n k q w * (1 - (w : ℝ) / (q : ℝ)) * (1 - 1 / (n : ℝ)) := by
          ring
      _ ≤ N := hmid_lo
  · exact hmid_hi.trans (mul_le_mul_of_nonneg_left
      (div_one_sub_mul_le_one_add_three_mul_div hn1 hwn hnq hqn2) hlam_nonneg)

/-! ### Section 4: Combined error-bound inequality -/

private lemma four_mul_exp_one_mul_pow_four_mul_exp_neg_le {n : ℕ} (hn : 13 ≤ n) :
    4 * Real.exp 1 * (n : ℝ) ^ 4 * Real.exp (-(n : ℝ)) + 4 ≤ (n : ℝ) := by
  have hn_real : (13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let y : ℝ := ((n : ℝ) - 1) / 5
  have hy_ge : (12 : ℝ) / 5 ≤ y := by
    dsimp [y]
    linarith
  have hy_nonneg : 0 ≤ y := by linarith
  have hsum_exp := Real.sum_le_exp_of_nonneg hy_nonneg 4
  have hsum_eq :
      (∑ i ∈ Finset.range 4, y ^ i / (i.factorial : ℝ)) =
        1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum_eq] at hsum_exp
  have hy_linear : (2 : ℝ) / 3 * ((n : ℝ) - 1) ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
    have hpoly :
        1 + y + y ^ 2 / 2 + y ^ 3 / 6 - (10 : ℝ) / 3 * y =
          (y - 12 / 5) ^ 3 / 6 + 17 / 10 * (y - 12 / 5) ^ 2 +
            221 / 75 * (y - 12 / 5) + 73 / 125 := by
      ring
    have hdiff_nonneg : 0 ≤ y - 12 / 5 := by linarith
    have hpos : 0 ≤ (y - 12 / 5) ^ 3 / 6 + 17 / 10 * (y - 12 / 5) ^ 2 +
        221 / 75 * (y - 12 / 5) + 73 / 125 := by positivity
    have h10 : (2 : ℝ) / 3 * ((n : ℝ) - 1) = (10 : ℝ) / 3 * y := by
      dsimp [y]
      ring
    linarith
  have hexp_y : (2 : ℝ) / 3 * ((n : ℝ) - 1) ≤ Real.exp y :=
    hy_linear.trans hsum_exp
  have hexp_nm1_eq : (Real.exp y) ^ 5 = Real.exp ((n : ℝ) - 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [y]
    ring
  have hexp_nm1_ge :
      ((2 : ℝ) / 3 * ((n : ℝ) - 1)) ^ 5 ≤ Real.exp ((n : ℝ) - 1) := by
    rw [← hexp_nm1_eq]
    exact pow_le_pow_left₀ (by linarith) hexp_y 5
  have hnm1_ge : (12 : ℝ) / 13 * (n : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hpow5_ge :
      ((12 : ℝ) / 13 * (n : ℝ)) ^ 5 ≤ ((n : ℝ) - 1) ^ 5 :=
    pow_le_pow_left₀ (by positivity) hnm1_ge 5
  have hpow4_ge :
      12 * ((12 : ℝ) / 13) ^ 4 * (n : ℝ) ^ 4 ≤ ((n : ℝ) - 1) ^ 5 := by
    have hn_ge13 : (13 : ℝ) * (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 5 := by
      calc (13 : ℝ) * (n : ℝ) ^ 4 ≤ (n : ℝ) * (n : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_right hn_real (by positivity)
        _ = (n : ℝ) ^ 5 := by ring
    have h1 : 12 * ((12 : ℝ) / 13) ^ 4 * (n : ℝ) ^ 4 ≤ ((12 : ℝ) / 13 * (n : ℝ)) ^ 5 := by
      nlinarith
    exact h1.trans hpow5_ge
  have hprod_ge :
      4 * (n : ℝ) ^ 4 ≤ ((n : ℝ) - 4) * Real.exp ((n : ℝ) - 1) := by
    have hn4_ge9 : (9 : ℝ) ≤ (n : ℝ) - 4 := by linarith
    have hcoeff :
        4 * (n : ℝ) ^ 4 ≤ 9 * ((2 : ℝ) / 3) ^ 5 * (12 * ((12 : ℝ) / 13) ^ 4 * (n : ℝ) ^ 4) := by
      have hn4_nonneg : 0 ≤ (n : ℝ) ^ 4 := by positivity
      nlinarith
    have hstep :
        9 * ((2 : ℝ) / 3) ^ 5 * (12 * ((12 : ℝ) / 13) ^ 4 * (n : ℝ) ^ 4) ≤
          ((n : ℝ) - 4) * (((2 : ℝ) / 3 * ((n : ℝ) - 1)) ^ 5) := by
      have hrew : ((2 : ℝ) / 3 * ((n : ℝ) - 1)) ^ 5 =
          ((2 : ℝ) / 3) ^ 5 * ((n : ℝ) - 1) ^ 5 := by ring
      rw [hrew]
      have hmul1 :
          ((2 : ℝ) / 3) ^ 5 * (12 * ((12 : ℝ) / 13) ^ 4 * (n : ℝ) ^ 4) ≤
            ((2 : ℝ) / 3) ^ 5 * ((n : ℝ) - 1) ^ 5 :=
        mul_le_mul_of_nonneg_left hpow4_ge (by positivity)
      calc 9 * ((2 : ℝ) / 3) ^ 5 * (12 * ((12 : ℝ) / 13) ^ 4 * (n : ℝ) ^ 4)
          = 9 * (((2 : ℝ) / 3) ^ 5 * (12 * ((12 : ℝ) / 13) ^ 4 * (n : ℝ) ^ 4)) := by ring
        _ ≤ ((n : ℝ) - 4) * (((2 : ℝ) / 3) ^ 5 * ((n : ℝ) - 1) ^ 5) :=
            mul_le_mul hn4_ge9 hmul1 (by positivity) (by positivity)
    exact hcoeff.trans (hstep.trans (mul_le_mul_of_nonneg_left hexp_nm1_ge (by linarith)))
  have hexp_ident :
      Real.exp 1 * Real.exp (-(n : ℝ)) * Real.exp ((n : ℝ) - 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have : (1 : ℝ) + -(n : ℝ) + ((n : ℝ) - 1) = 0 := by ring
    rw [this, Real.exp_zero]
  have hexp_pos : 0 < Real.exp ((n : ℝ) - 1) := Real.exp_pos _
  have hmain :
      (4 * Real.exp 1 * (n : ℝ) ^ 4 * Real.exp (-(n : ℝ)) + 4) * Real.exp ((n : ℝ) - 1) ≤
        (n : ℝ) * Real.exp ((n : ℝ) - 1) := by
    calc (4 * Real.exp 1 * (n : ℝ) ^ 4 * Real.exp (-(n : ℝ)) + 4) * Real.exp ((n : ℝ) - 1)
        = 4 * (n : ℝ) ^ 4 * (Real.exp 1 * Real.exp (-(n : ℝ)) * Real.exp ((n : ℝ) - 1)) +
            4 * Real.exp ((n : ℝ) - 1) := by ring
      _ = 4 * (n : ℝ) ^ 4 + 4 * Real.exp ((n : ℝ) - 1) := by rw [hexp_ident, mul_one]
      _ ≤ ((n : ℝ) - 4) * Real.exp ((n : ℝ) - 1) + 4 * Real.exp ((n : ℝ) - 1) := by
          linarith [hprod_ge]
      _ = (n : ℝ) * Real.exp ((n : ℝ) - 1) := by ring
  exact le_of_mul_le_mul_right hmain hexp_pos

/-- Combined low-weight and high-weight error bound:
for $13 \le n \le q$,
$$4 e n^2 e^{-n} + \frac{4(2q + 1)}{n^2} \le \frac{9q}{n^2}.$$ -/
theorem low_and_high_weight_error_sum_le {n q : ℕ}
    (hn : 13 ≤ n) (hnq : n ≤ q) :
    4 * Real.exp 1 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ)) +
      4 * (2 * (q : ℝ) + 1) / (n : ℝ) ^ 2 ≤
      9 * (q : ℝ) / (n : ℝ) ^ 2 := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hnq_real : (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast hnq
  have hexp_bound := four_mul_exp_one_mul_pow_four_mul_exp_neg_le hn
  rw [← mul_le_mul_iff_left₀ hn2_pos]
  have hlhs :
      (4 * Real.exp 1 * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ)) +
        4 * (2 * (q : ℝ) + 1) / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 =
        4 * Real.exp 1 * (n : ℝ) ^ 4 * Real.exp (-(n : ℝ)) + 8 * (q : ℝ) + 4 := by
    have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := ne_of_gt hn2_pos
    field_simp
    ring
  have hrhs : 9 * (q : ℝ) / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 = 9 * (q : ℝ) :=
    div_mul_cancel₀ _ (ne_of_gt hn2_pos)
  rw [hlhs, hrhs]
  linarith

/-! ### Section 5: Super-linear field size asymptotic regime -/

/-- The super-linear field-size asymptotic regime for dimension and field-size sequences
$k, q : \mathbb{N} \to \mathbb{N}$:
for all sufficiently large $n$,
$$\frac{1}{\sqrt{\log n}} \le \frac{k(n)}{n} \le 1 - \frac{1}{\sqrt{\log n}},$$
and $q(n) / n \to \infty$ as $n \to \infty$. -/
def SatisfiesSuperLinearRegime (k q : ℕ → ℕ) : Prop :=
  (∀ᶠ n : ℕ in Filter.atTop,
    1 / Real.sqrt (Real.log (n : ℝ)) ≤ (k n : ℝ) / (n : ℝ) ∧
      (k n : ℝ) / (n : ℝ) ≤ 1 - 1 / Real.sqrt (Real.log (n : ℝ))) ∧
    Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop

/-- Defining equation for `SatisfiesSuperLinearRegime`. -/
theorem satisfiesSuperLinearRegime_def (k q : ℕ → ℕ) :
    SatisfiesSuperLinearRegime k q =
      ((∀ᶠ n : ℕ in Filter.atTop,
        1 / Real.sqrt (Real.log (n : ℝ)) ≤ (k n : ℝ) / (n : ℝ) ∧
          (k n : ℝ) / (n : ℝ) ≤ 1 - 1 / Real.sqrt (Real.log (n : ℝ))) ∧
        Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop) := (rfl)

/-- Characterization of `SatisfiesSuperLinearRegime`. -/
@[simp, grind =]
theorem satisfiesSuperLinearRegime_iff {k q : ℕ → ℕ} :
    SatisfiesSuperLinearRegime k q ↔
      (∀ᶠ n : ℕ in Filter.atTop,
        1 / Real.sqrt (Real.log (n : ℝ)) ≤ (k n : ℝ) / (n : ℝ) ∧
          (k n : ℝ) / (n : ℝ) ≤ 1 - 1 / Real.sqrt (Real.log (n : ℝ))) ∧
        Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ) / (n : ℝ)) Filter.atTop Filter.atTop := Iff.rfl

/-- Under `SatisfiesSuperLinearRegime k q`, $\frac{n}{q(n)} \to 0$ as $n \to \infty$
($n / q = o(1)$). -/
theorem SatisfiesSuperLinearRegime.tendsto_nat_div_q_zero {k q : ℕ → ℕ}
    (h : SatisfiesSuperLinearRegime k q) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (q n : ℝ)) Filter.atTop (nhds 0) := by
  have hinv := tendsto_inv_atTop_zero.comp h.2
  simpa only [Function.comp_def, inv_div] using hinv

/-- Under `SatisfiesSuperLinearRegime k q`, $\frac{n / \log q(n)}{k(n)} \to 0$ as $n \to \infty$
($n / \log q = o(k)$). -/
theorem SatisfiesSuperLinearRegime.tendsto_div_log_div_k_zero {k q : ℕ → ℕ}
    (h : SatisfiesSuperLinearRegime k q) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) / Real.log (q n : ℝ)) / (k n : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog_atTop :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_tendsto : Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun x hx ↦ by
      have hb : b ≤ max 0 b := le_max_right 0 b
      have h0 : 0 ≤ max 0 b := le_max_left 0 b
      exact hb.trans (by rw [← Real.sqrt_sq h0]; exact Real.sqrt_le_sqrt hx)⟩
  have hsqrt_atTop :
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    hsqrt_tendsto.comp hlog_atTop
  have hupper_zero :
      Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (Real.log (n : ℝ)))⁻¹)
        Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt_atTop
  have hev_qn : ∀ᶠ n in Filter.atTop, (1 : ℝ) ≤ (q n : ℝ) / (n : ℝ) :=
    h.2.eventually_ge_atTop 1
  have hev_n4 : ∀ᶠ n in Filter.atTop, 4 ≤ n :=
    Filter.eventually_ge_atTop 4
  refine squeeze_zero' ?_ ?_ hupper_zero
  · filter_upwards [hev_qn, hev_n4] with n hqn hn4
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_le_q : (n : ℝ) ≤ (q n : ℝ) := (one_le_div hn_pos).mp hqn
    have hq_gt1 : (1 : ℝ) < (q n : ℝ) := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    have hlogq_pos : 0 < Real.log (q n : ℝ) := Real.log_pos hq_gt1
    positivity
  · filter_upwards [hev_qn, hev_n4, h.1] with n hqn hn4 hkn_bds
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hsqrtn_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlogn_pos
    have hn_le_q : (n : ℝ) ≤ (q n : ℝ) := (one_le_div hn_pos).mp hqn
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (q n : ℝ) :=
      Real.log_le_log hn_pos hn_le_q
    have hlogq_pos : 0 < Real.log (q n : ℝ) := lt_of_lt_of_le hlogn_pos hlog_le
    have hkn_lb := hkn_bds.1
    have hkn_pos : 0 < (k n : ℝ) := by
      have hdiv_pos : 0 < (k n : ℝ) / (n : ℝ) :=
        lt_of_lt_of_le (div_pos one_pos hsqrtn_pos) hkn_lb
      exact (div_pos_iff_of_pos_right hn_pos).mp hdiv_pos
    have hnk_le : (n : ℝ) / (k n : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) := by
      rw [div_le_iff₀ hkn_pos]
      have := (div_le_div_iff₀ hsqrtn_pos hn_pos).mp hkn_lb
      linarith
    calc ((n : ℝ) / Real.log (q n : ℝ)) / (k n : ℝ)
        = ((n : ℝ) / (k n : ℝ)) / Real.log (q n : ℝ) := by ring
      _ ≤ Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ) :=
          div_le_div₀ (le_of_lt hsqrtn_pos) hnk_le hlogn_pos hlog_le
      _ = (Real.sqrt (Real.log (n : ℝ)))⁻¹ := by
          rw [inv_eq_one_div, div_eq_div_iff (ne_of_gt hlogn_pos) (ne_of_gt hsqrtn_pos),
            one_mul, Real.mul_self_sqrt (le_of_lt hlogn_pos)]

/-- Under `SatisfiesSuperLinearRegime k q`, eventually for all sufficiently large $n$:
$13 \le n$, $1 \le k(n)$, $k(n) + 2 \le n$, and $2n \le q(n)$. -/
theorem SatisfiesSuperLinearRegime.eventually_thresholds {k q : ℕ → ℕ}
    (h : SatisfiesSuperLinearRegime k q) :
    ∀ᶠ n in Filter.atTop, 13 ≤ n ∧ 1 ≤ k n ∧ k n + 2 ≤ n ∧ 2 * n ≤ q n := by
  have hev_qn : ∀ᶠ n in Filter.atTop, (2 : ℝ) ≤ (q n : ℝ) / (n : ℝ) :=
    h.2.eventually_ge_atTop 2
  have hev_n25 : ∀ᶠ n in Filter.atTop, 25 ≤ n :=
    Filter.eventually_ge_atTop 25
  filter_upwards [hev_qn, hev_n25, h.1] with n hqn hn25 hkn_bds
  have hn13 : 13 ≤ n := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_real : (25 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn25
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hsqrtn_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlogn_pos
  have hlog_le_sq : Real.log (n : ℝ) ≤ ((n : ℝ) / 5) ^ 2 := by
    have h1 : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
    nlinarith
  have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ (n : ℝ) / 5 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) / 5)]
    exact Real.sqrt_le_sqrt hlog_le_sq
  have hfive_le_div : (5 : ℝ) ≤ (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
    rw [le_div_iff₀ hsqrtn_pos]
    linarith
  obtain ⟨hkn_lo, hkn_hi⟩ := hkn_bds
  have h5_le_kn : (5 : ℝ) ≤ (k n : ℝ) := by
    have h1 : (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤ (k n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hkn_lo (le_of_lt hn_pos)
      rwa [div_mul_cancel₀ _ (ne_of_gt hn_pos), one_div_mul_eq_div] at this
    exact hfive_le_div.trans h1
  have hkn_add5_le : (k n : ℝ) + 5 ≤ (n : ℝ) := by
    have h1 : (k n : ℝ) ≤ (n : ℝ) - (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hkn_hi (le_of_lt hn_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hn_pos), sub_mul, one_mul, one_div_mul_eq_div] at this
      exact this
    linarith
  have hk1 : 1 ≤ k n := by
    have : 5 ≤ k n := by exact_mod_cast h5_le_kn
    omega
  have hkn2 : k n + 2 ≤ n := by
    have : k n + 5 ≤ n := by exact_mod_cast hkn_add5_le
    omega
  have h2n_le_q : 2 * n ≤ q n := by
    have hreal : 2 * (n : ℝ) ≤ (q n : ℝ) := (le_div_iff₀ hn_pos).mp hqn
    exact_mod_cast hreal
  exact ⟨hn13, hk1, hkn2, h2n_le_q⟩

end Papers.arxiv_2108_07651
