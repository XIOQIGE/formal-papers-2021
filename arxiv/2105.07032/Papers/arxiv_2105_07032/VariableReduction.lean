module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, "Variable Reduction
   For Quadratic Unconstrained Binary Optimization", arXiv:2105.07032,
   https://arxiv.org/abs/2105.07032. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07032.QuboBridges
public import Papers.arxiv_2105_07032.SlackEncoding
public import Papers.arxiv_2105_07032.PenaltyEquivalence
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Slack Variable Reduction, Lemma 1, and Prime Enumeration for QUBO

This module formalizes the slack variable count reductions, Lemma 1 (single- and
multi-constraint), prime enumeration coverage, and worked Section 2 examples of Verma and Lewis
(`arXiv:2105.07032v1`, Section 2, lines 147–180, and Section 1, line 142) on canonical
`PaperLib` QUBO carriers (see `Papers.arxiv_2105_07032.PenaltyEquivalence` for the penalty
weight scaling $M' = \rho^2 M$ and penalized QUBO optimality transfer):

1. **Slack variable count reduction (`minSlackVars_mono`, `minSlackVars_div_le`,
   `minSlackVars_two_pow_sub_one_div`, `minSlackVars_div_two_pow_le`, `minSlackVars_div_le_sub_log`,
   `minSlackVars_self_div`)**: Dividing the inequality $a^\top x \le b$ by a positive integer
   $\rho \ge 1$ reduces the required binary slack variables from $\lceil \log_2(b + 1) \rceil$ to
   $\lceil \log_2(\lfloor b / \rho \rfloor + 1) \rceil$. In general, scaling by $2^r$ saves at
   least $r$ slack variables (`minSlackVars_div_two_pow_le`), and scaling by any $\rho > 0$ saves at
   least $\lfloor \log_2 \rho \rfloor$ (`minSlackVars_div_le_sub_log`); when $b = 2^k - 1$ and
   $\rho = 2^r$ ($r \le k$), the slack count drops by exactly $r$; when $\rho = b > 0$, a single
   slack variable suffices (`minSlackVars (b / b) = 1`).
2. **Feasible set invariance and Lemma 1 (`baseFeasibleSet_eq_transformedFeasibleSet`,
   `transformedFeasibleSet_one`, `transformedPenaltyWeight_one`,
   `paddedPenalizedTransformedQubo_one`, `lemma1_paper`, `lemma1_exact_iff`,
   `multiBaseFeasibleSet_eq_multiTransformedFeasibleSet`, `multiLemma1_paper`,
   `multiLemma1_exact_iff`)**: For every positive integer $\rho > 0$, the base problem
   (`\ref{base}`) and scaled problem (`\ref{transform}`) share the exact same feasible set and
   optimal solution vectors—both under the paper's integrality assumptions
   $a^\top x^* / \rho \in \mathbb{Z}$ and $b / \rho \in \mathbb{Z}$ (`lemma1_paper`,
   `multiLemma1_paper`) and unconditionally (`lemma1_exact_iff`, `multiLemma1_exact_iff`), with
   $\rho = 1$ recovering the base feasible set, penalty weight, and penalized QUBO objective.
3. **Prime enumeration coverage and worked Section 2 instances (`exists_prime_dvd_linFormInt`,
   `exists_prime_penalizedTransformedQubo_opt`, `exists_prime_or_one_penalizedTransformedQubo_opt`,
   `not_exists_prime_dvd_one_witness`, `example_section2_exact_reduction`,
   `example_section2_fractional_penalty_witness`,
   `example_section2_penalized_opt_mismatch_witness`)**: Every non-negative integer value
   $a^\top x \neq 1$ is divisible by at least one prime $p$ (while $a^\top x = 1$ is covered by
   $\rho = 1$), transferring penalized QUBO optimality for some $\rho \in \{1\} \cup \mathbb{P}$;
   concrete 3-variable instances verify the exact reduction at $\rho = 7$, the positive residual
   penalty when $a^\top x / \rho$ is fractional, and a penalized optimal-solution mismatch.

## Main declarations

- `Papers.arxiv_2105_07032.minSlackVars_mono`, `Papers.arxiv_2105_07032.minSlackVars_div_le`,
  `Papers.arxiv_2105_07032.minSlackVars_two_pow_sub_one_div`,
  `Papers.arxiv_2105_07032.minSlackVars_div_two_pow_le`,
  `Papers.arxiv_2105_07032.minSlackVars_div_le_sub_log`,
  `Papers.arxiv_2105_07032.minSlackVars_self_div`: slack variable reduction counts.
- `Papers.arxiv_2105_07032.baseFeasibleSet_eq_transformedFeasibleSet`,
  `Papers.arxiv_2105_07032.transformedFeasibleSet_one`,
  `Papers.arxiv_2105_07032.transformedPenaltyWeight_one`,
  `Papers.arxiv_2105_07032.paddedPenalizedTransformedQubo_one`,
  `Papers.arxiv_2105_07032.lemma1_paper`, `Papers.arxiv_2105_07032.lemma1_exact_iff`,
  `Papers.arxiv_2105_07032.multiBaseFeasibleSet_eq_multiTransformedFeasibleSet`,
  `Papers.arxiv_2105_07032.multiLemma1_paper`,
  `Papers.arxiv_2105_07032.multiLemma1_exact_iff`: feasible set equivalence and Lemma 1.
- `Papers.arxiv_2105_07032.exists_prime_dvd_linFormInt`,
  `Papers.arxiv_2105_07032.exists_prime_penalizedTransformedQubo_opt`,
  `Papers.arxiv_2105_07032.exists_prime_or_one_penalizedTransformedQubo_opt`,
  `Papers.arxiv_2105_07032.not_exists_prime_dvd_one_witness`,
  `Papers.arxiv_2105_07032.example_section2_exact_reduction`,
  `Papers.arxiv_2105_07032.example_section2_fractional_penalty_witness`,
  `Papers.arxiv_2105_07032.example_section2_penalized_opt_mismatch_witness`: prime coverage and
  concrete Section 2 instances.
-/

public section

open Set Finset PaperLib
open scoped Matrix

namespace Papers.arxiv_2105_07032

/-! ### Slack Variable Count Reduction -/

section SlackCountReduction

/-- Monotonicity of `minSlackVars`: smaller right-hand sides require no more slack variables. -/
lemma minSlackVars_mono {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    minSlackVars b₁ ≤ minSlackVars b₂ :=
  Nat.clog_mono_right 2 (Nat.add_le_add_right h 1)

/-- Dividing the right-hand side `b` by `ρ` never increases `minSlackVars`. -/
theorem minSlackVars_div_le (b ρ : ℕ) :
    minSlackVars (b / ρ) ≤ minSlackVars b :=
  minSlackVars_mono (Nat.div_le_self b ρ)

/-- Exact logarithmic reduction (`ReducedSlacksv8.tex`, line 160): when $b = 2^k - 1$ and
$\rho = 2^r$ with $r \le k$, scaling reduces the slack variable count from $k$ to $k - r$. -/
theorem minSlackVars_two_pow_sub_one_div (k r : ℕ) (hr : r ≤ k) :
    minSlackVars ((2 ^ k - 1) / 2 ^ r) = k - r := by
  have hdiv : (2 ^ k - 1) / 2 ^ r = 2 ^ (k - r) - 1 := by
    have hpow : 2 ^ k = 2 ^ (k - r) * 2 ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hr]
    have hpos_r : 0 < 2 ^ r := Nat.two_pow_pos r
    have hpos_kr : 1 ≤ 2 ^ (k - r) := Nat.one_le_two_pow
    rw [hpow]
    have h1 : 2 ^ (k - r) * 2 ^ r - 1 = 2 ^ r * (2 ^ (k - r) - 1) + (2 ^ r - 1) := by
      calc
        2 ^ (k - r) * 2 ^ r - 1 = ((2 ^ (k - r) - 1) + 1) * 2 ^ r - 1 := by
          rw [Nat.sub_add_cancel hpos_kr]
        _ = (2 ^ (k - r) - 1) * 2 ^ r + 2 ^ r - 1 := by ring_nf
        _ = 2 ^ r * (2 ^ (k - r) - 1) + (2 ^ r - 1) := by ring_nf; omega
    rw [h1, Nat.mul_add_div hpos_r,
      Nat.div_eq_of_lt (by omega : 2 ^ r - 1 < 2 ^ r), add_zero]
  rw [hdiv, minSlackVars_two_pow_sub_one]

/-- Best-case scaling $\rho = b$ (`ReducedSlacksv8.tex`, line 160): for any $b > 0$, setting
$\rho = b$ reduces the right-hand side to $b / b = 1$ and requires a single slack variable. -/
theorem minSlackVars_self_div (b : ℕ) (hb : 0 < b) :
    minSlackVars (b / b) = 1 := by
  rw [Nat.div_self hb, minSlackVars_def]
  decide

/-- General power-of-two logarithmic reduction (`ReducedSlacksv8.tex`, line 160): scaling the
right-hand side `b` by `2 ^ r` reduces `minSlackVars` by at least `r` (clamped at `0` when
`minSlackVars b < r`). -/
theorem minSlackVars_div_two_pow_le (b r : ℕ) :
    minSlackVars (b / 2 ^ r) ≤ minSlackVars b - r := by
  set m := minSlackVars b
  have hb : b ≤ 2 ^ m - 1 := b_le_two_pow_minSlackVars_sub_one b
  by_cases hr : r ≤ m
  · have hdiv : b / 2 ^ r ≤ (2 ^ m - 1) / 2 ^ r := Nat.div_le_div_right hb
    calc
      minSlackVars (b / 2 ^ r) ≤ minSlackVars ((2 ^ m - 1) / 2 ^ r) := minSlackVars_mono hdiv
      _ = m - r := minSlackVars_two_pow_sub_one_div m r hr
  · have hm_lt : m < r := Nat.lt_of_not_ge hr
    have hpow_lt : 2 ^ m < 2 ^ r := Nat.pow_lt_pow_right (by decide : 1 < 2) hm_lt
    have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hb_lt : b < 2 ^ r := by omega
    rw [Nat.div_eq_of_lt hb_lt, minSlackVars_zero]
    exact Nat.zero_le _

/-- General logarithmic slack reduction (`ReducedSlacksv8.tex`, line 160): for any positive
scaling factor `ρ > 0`, `minSlackVars (b / ρ) ≤ minSlackVars b - Nat.log 2 ρ`. -/
theorem minSlackVars_div_le_sub_log (b : ℕ) {ρ : ℕ} (hρ : 0 < ρ) :
    minSlackVars (b / ρ) ≤ minSlackVars b - Nat.log 2 ρ := by
  have hlog : 2 ^ Nat.log 2 ρ ≤ ρ := Nat.pow_log_le_self 2 (Nat.ne_of_gt hρ)
  have hdiv : b / ρ ≤ b / 2 ^ Nat.log 2 ρ :=
    Nat.div_le_div_left hlog (Nat.two_pow_pos (Nat.log 2 ρ))
  exact (minSlackVars_mono hdiv).trans (minSlackVars_div_two_pow_le b (Nat.log 2 ρ))

end SlackCountReduction

/-! ### Feasible Set Equivalence and Lemma 1 -/

section LemmaOne

variable {m n : Type*} [Fintype n]

/-- For every positive integer `ρ > 0`, the base feasible set $a^\top x \le b$ and the scaled
feasible set $a^\top x / \rho \le b / \rho$ are identical. -/
theorem baseFeasibleSet_eq_transformedFeasibleSet (a : n → ℤ) (b : ℤ) {ρ : ℕ} (hρ : 0 < ρ) :
    baseFeasibleSet a b = transformedFeasibleSet a b ρ := by
  ext x
  have hρ_real : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  simp only [mem_baseFeasibleSet_iff, mem_transformedFeasibleSet_iff]
  exact and_congr_right fun _ ↦ (div_le_div_iff_of_pos_right hρ_real).symm

/-- For $\rho = 1$, the scaled feasible set coincides with `baseFeasibleSet`
(`ReducedSlacksv8.tex`, line 160). -/
theorem transformedFeasibleSet_one (a : n → ℤ) (b : ℤ) :
    transformedFeasibleSet a b 1 = baseFeasibleSet a b :=
  (baseFeasibleSet_eq_transformedFeasibleSet a b Nat.one_pos).symm

/-- For $\rho = 1$, the scaled penalty weight `transformedPenaltyWeight 1 M` equals `M`
(`ReducedSlacksv8.tex`, lines 160 and 179). -/
theorem transformedPenaltyWeight_one (M : ℝ) : transformedPenaltyWeight 1 M = M := by
  simp [transformedPenaltyWeight_apply]

/-- For $\rho = 1$, the padded scaled penalized QUBO objective agrees with `paddedPenalizedQubo`
under index-cast identification `b / 1 = b` (`ReducedSlacksv8.tex`, line 160). -/
theorem paddedPenalizedTransformedQubo_one (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℕ) (M : ℝ)
    (x : n → ℝ) (s : Fin (minSlackVars b) → ℝ) :
    paddedPenalizedTransformedQubo Q a b 1 M x
        (s ∘ Fin.cast (congrArg minSlackVars (Nat.div_one b))) =
      paddedPenalizedQubo Q a b M x s := by
  have hanc :
      ∀ (m₁ : ℕ) (h : m₁ = minSlackVars b),
        Optimization.Qubo.binaryAncillaVal (s ∘ Fin.cast h) =
          Optimization.Qubo.binaryAncillaVal s := by
    rintro _ rfl
    rfl
  rw [paddedPenalizedTransformedQubo_apply, paddedPenalizedQubo_apply,
    transformedPenaltyWeight_one, Nat.cast_one, div_one,
    hanc (minSlackVars (b / 1)) (congrArg minSlackVars (Nat.div_one b)), Nat.div_one]

/-- Lemma 1 (`ReducedSlacksv8.tex`, lines 166–171): under the paper's integrality hypotheses
$a^\top x^* / \rho \in \mathbb{Z}$ and $b / \rho \in \mathbb{Z}$ for $\rho > 0$, $x^*$ is an
optimal solution of the base problem (`\ref{base}`) if and only if it is an optimal solution of
the transformed problem (`\ref{transform}`). -/
theorem lemma1_paper (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℤ) {ρ : ℕ} (hρ : 0 < ρ)
    (xStar : n → ℝ) (hAx_int : ∃ k : ℤ, intLinForm a xStar / (ρ : ℝ) = (k : ℝ))
    (hb_int : ∃ q : ℤ, (b : ℝ) / (ρ : ℝ) = (q : ℝ)) :
    IsConstrainedOptimal Q (baseFeasibleSet a b) xStar ↔
      IsConstrainedOptimal Q (transformedFeasibleSet a b ρ) xStar := by
  have hρ_real : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  have hρ_ne : (ρ : ℝ) ≠ 0 := ne_of_gt hρ_real
  obtain ⟨k, hk⟩ := hAx_int
  obtain ⟨q, hq⟩ := hb_int
  have hset := baseFeasibleSet_eq_transformedFeasibleSet a b hρ
  constructor
  · intro hxStar
    rw [isConstrainedOptimal_iff] at hxStar ⊢
    rcases hxStar with ⟨hxStar_mem, hmin⟩
    rw [mem_baseFeasibleSet_iff] at hxStar_mem
    have hk_le_q : k ≤ q := by
      have hdiv : intLinForm a xStar / (ρ : ℝ) ≤ (b : ℝ) / (ρ : ℝ) :=
        (div_le_div_iff_of_pos_right hρ_real).mpr hxStar_mem.2
      rw [hk, hq] at hdiv
      exact Int.cast_le.mp hdiv
    refine ⟨mem_transformedFeasibleSet_iff.mpr ⟨hxStar_mem.1, ?_⟩, fun x hx ↦ ?_⟩
    · rw [hk, hq]
      exact Int.cast_le.mpr hk_le_q
    · exact hmin x (hset ▸ hx)
  · intro hxStar
    rw [isConstrainedOptimal_iff] at hxStar ⊢
    rcases hxStar with ⟨hxStar_mem, hmin⟩
    rw [mem_transformedFeasibleSet_iff] at hxStar_mem
    have hk_le_q : k ≤ q := by
      have hdiv := hxStar_mem.2
      rw [hk, hq] at hdiv
      exact Int.cast_le.mp hdiv
    have hAx_eq : intLinForm a xStar = (ρ : ℝ) * (k : ℝ) :=
      ((div_eq_iff hρ_ne).mp hk).trans (mul_comm _ _)
    have hb_eq : (b : ℝ) = (ρ : ℝ) * (q : ℝ) :=
      ((div_eq_iff hρ_ne).mp hq).trans (mul_comm _ _)
    refine ⟨mem_baseFeasibleSet_iff.mpr ⟨hxStar_mem.1, ?_⟩, fun x hx ↦ ?_⟩
    · rw [hAx_eq, hb_eq]
      exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr hk_le_q) (le_of_lt hρ_real)
    · exact hmin x (hset.symm ▸ hx)

/-- Unconditional form of Lemma 1: for every positive integer `ρ > 0`, constrained optimality of
`xStar` on `baseFeasibleSet a b` is equivalent to constrained optimality on
`transformedFeasibleSet a b ρ`, without requiring $a^\top x^* / \rho$ or $b / \rho$ to be
integers. -/
theorem lemma1_exact_iff (Q : Matrix n n ℝ) (a : n → ℤ) (b : ℤ) {ρ : ℕ} (hρ : 0 < ρ)
    (xStar : n → ℝ) :
    IsConstrainedOptimal Q (baseFeasibleSet a b) xStar ↔
      IsConstrainedOptimal Q (transformedFeasibleSet a b ρ) xStar := by
  rw [baseFeasibleSet_eq_transformedFeasibleSet a b hρ]

/-- Multi-constraint feasible set invariance (`ReducedSlacksv8.tex`, line 142): for any `ρ > 0`,
`multiBaseFeasibleSet A b = multiTransformedFeasibleSet A b ρ`. -/
theorem multiBaseFeasibleSet_eq_multiTransformedFeasibleSet (A : Matrix m n ℤ) (b : m → ℤ)
    {ρ : ℕ} (hρ : 0 < ρ) :
    multiBaseFeasibleSet A b = multiTransformedFeasibleSet A b ρ := by
  ext x
  have hρ_real : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  simp only [mem_multiBaseFeasibleSet_iff, mem_multiTransformedFeasibleSet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  exact (div_le_div_iff_of_pos_right hρ_real).symm

/-- Multi-constraint Lemma 1 (`ReducedSlacksv8.tex`, lines 142 and 166–171): under the
integrality hypotheses $(A x^*)_i / \rho \in \mathbb{Z}$ and $b_i / \rho \in \mathbb{Z}$ for
each constraint $i$ and $\rho > 0$, $x^*$ is constrained-optimal for `multiBaseFeasibleSet A b`
if and only if it is constrained-optimal for `multiTransformedFeasibleSet A b ρ`. -/
theorem multiLemma1_paper (Q : Matrix n n ℝ) (A : Matrix m n ℤ) (b : m → ℤ) {ρ : ℕ}
    (hρ : 0 < ρ) (xStar : n → ℝ)
    (hAx_int : ∀ i : m, ∃ k : ℤ, multiIntLinForm A xStar i / (ρ : ℝ) = (k : ℝ))
    (hb_int : ∀ i : m, ∃ q : ℤ, (b i : ℝ) / (ρ : ℝ) = (q : ℝ)) :
    IsConstrainedOptimal Q (multiBaseFeasibleSet A b) xStar ↔
      IsConstrainedOptimal Q (multiTransformedFeasibleSet A b ρ) xStar := by
  have hρ_real : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr hρ
  have hρ_ne : (ρ : ℝ) ≠ 0 := ne_of_gt hρ_real
  have hset := multiBaseFeasibleSet_eq_multiTransformedFeasibleSet A b hρ
  constructor
  · intro hxStar
    rw [isConstrainedOptimal_iff] at hxStar ⊢
    rcases hxStar with ⟨hxStar_mem, hmin⟩
    rw [mem_multiBaseFeasibleSet_iff] at hxStar_mem
    refine ⟨mem_multiTransformedFeasibleSet_iff.mpr ⟨hxStar_mem.1, fun i ↦ ?_⟩, fun x hx ↦ ?_⟩
    · obtain ⟨k, hk⟩ := hAx_int i
      obtain ⟨q, hq⟩ := hb_int i
      have hk_le_q : k ≤ q := by
        have hdiv : multiIntLinForm A xStar i / (ρ : ℝ) ≤ (b i : ℝ) / (ρ : ℝ) :=
          (div_le_div_iff_of_pos_right hρ_real).mpr (hxStar_mem.2 i)
        rw [hk, hq] at hdiv
        exact Int.cast_le.mp hdiv
      rw [hk, hq]
      exact Int.cast_le.mpr hk_le_q
    · exact hmin x (hset ▸ hx)
  · intro hxStar
    rw [isConstrainedOptimal_iff] at hxStar ⊢
    rcases hxStar with ⟨hxStar_mem, hmin⟩
    rw [mem_multiTransformedFeasibleSet_iff] at hxStar_mem
    refine ⟨mem_multiBaseFeasibleSet_iff.mpr ⟨hxStar_mem.1, fun i ↦ ?_⟩, fun x hx ↦ ?_⟩
    · obtain ⟨k, hk⟩ := hAx_int i
      obtain ⟨q, hq⟩ := hb_int i
      have hk_le_q : k ≤ q := by
        have hdiv := hxStar_mem.2 i
        rw [hk, hq] at hdiv
        exact Int.cast_le.mp hdiv
      have hAx_eq : multiIntLinForm A xStar i = (ρ : ℝ) * (k : ℝ) :=
        ((div_eq_iff hρ_ne).mp hk).trans (mul_comm _ _)
      have hb_eq : (b i : ℝ) = (ρ : ℝ) * (q : ℝ) :=
        ((div_eq_iff hρ_ne).mp hq).trans (mul_comm _ _)
      rw [hAx_eq, hb_eq]
      exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr hk_le_q) (le_of_lt hρ_real)
    · exact hmin x (hset.symm ▸ hx)

/-- Multi-constraint extension of Lemma 1 (`ReducedSlacksv8.tex`, line 142): constrained
optimality on `multiBaseFeasibleSet A b` and `multiTransformedFeasibleSet A b ρ` coincide for
every positive integer `ρ > 0`. -/
theorem multiLemma1_exact_iff (Q : Matrix n n ℝ) (A : Matrix m n ℤ) (b : m → ℤ)
    {ρ : ℕ} (hρ : 0 < ρ) (xStar : n → ℝ) :
    IsConstrainedOptimal Q (multiBaseFeasibleSet A b) xStar ↔
      IsConstrainedOptimal Q (multiTransformedFeasibleSet A b ρ) xStar := by
  rw [multiBaseFeasibleSet_eq_multiTransformedFeasibleSet A b hρ]

end LemmaOne

/-! ### Prime Enumeration Coverage and Worked Section 2 Instances -/

section PrimeEnumerationAndExamples

/-- Prime divisibility for linear forms (`ReducedSlacksv8.tex`, line 176): for any non-negative
integer weights `a` and vector `x`, if `linFormInt a x ≠ 1` (i.e. `linFormInt a x = 0` or
`2 ≤ linFormInt a x`), then `linFormInt a x` is a multiple of at least one prime `p`. -/
theorem exists_prime_dvd_linFormInt {n : Type*} [Fintype n] {a : n → ℤ} (ha : ∀ i, 0 ≤ a i)
    (x : n → ℝ) (hne : linFormInt a x ≠ 1) :
    ∃ p : ℕ, Nat.Prime p ∧ ((p : ℤ) ∣ linFormInt a x) := by
  have hnonneg : 0 ≤ linFormInt a x := linFormInt_nonneg ha x
  have hnat_ne : (linFormInt a x).toNat ≠ 1 := by omega
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hnat_ne
  refine ⟨p, hp, ?_⟩
  rw [← Int.toNat_of_nonneg hnonneg]
  exact Int.ofNat_dvd.mpr hdvd

/-- Prime enumeration penalized QUBO optimality transfer (`ReducedSlacksv8.tex`, line 176):
whenever `0 ≤ a`, `quboSpread Q < M`, and a constrained-optimal base solution `xStar` satisfies
`linFormInt a xStar ≠ 1`, there exists a prime `p` achieving the exact penalized transformed QUBO
optimality transfer of `penalizedTransformedQubo_opt_of_dvd`. -/
theorem exists_prime_penalizedTransformedQubo_opt {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    {a : n → ℤ} (ha : ∀ i, 0 ≤ a i) (b : ℕ) {M : ℝ} (hM : quboSpread Q < M)
    {xStar : n → ℝ} (hxStar : IsConstrainedOptimal Q (baseFeasibleSet a (b : ℤ)) xStar)
    (hne : linFormInt a xStar ≠ 1) :
    ∃ p : ℕ, Nat.Prime p ∧
      ((∃ sStar' : Fin (minSlackVars (b / p)) → ℝ,
        UnitCommitment.IsBinaryVec sStar' ∧
          paddedPenalizedTransformedQubo Q a b p M xStar sStar' =
            Optimization.Qubo.quboObj Q 0 0 xStar ∧
          ∀ x : n → ℝ, ∀ s' : Fin (minSlackVars (b / p)) → ℝ,
            UnitCommitment.IsBinaryVec x → UnitCommitment.IsBinaryVec s' →
            paddedPenalizedTransformedQubo Q a b p M xStar sStar' ≤
              paddedPenalizedTransformedQubo Q a b p M x s') ∧
      (∀ xHat : n → ℝ, ∀ sHat' : Fin (minSlackVars (b / p)) → ℝ,
        UnitCommitment.IsBinaryVec xHat → UnitCommitment.IsBinaryVec sHat' →
        (∀ x : n → ℝ, ∀ s' : Fin (minSlackVars (b / p)) → ℝ,
          UnitCommitment.IsBinaryVec x → UnitCommitment.IsBinaryVec s' →
          paddedPenalizedTransformedQubo Q a b p M xHat sHat' ≤
            paddedPenalizedTransformedQubo Q a b p M x s') →
        xHat ∈ baseFeasibleSet a (b : ℤ) ∧
          ((p : ℤ) ∣ linFormInt a xHat) ∧
          Optimization.Qubo.quboObj Q 0 0 xHat = Optimization.Qubo.quboObj Q 0 0 xStar)) := by
  obtain ⟨p, hp, hdvd⟩ := exists_prime_dvd_linFormInt ha xStar hne
  exact ⟨p, hp, penalizedTransformedQubo_opt_of_dvd Q ha b hp.pos hM hxStar hdvd⟩

/-- Complete `{1} ∪ Primes` coverage for penalized QUBO optimality transfer
(`ReducedSlacksv8.tex`, lines 160 and 176): without requiring `linFormInt a xStar ≠ 1`, there
always exists `ρ` with `ρ = 1 ∨ Nat.Prime ρ` transferring constrained optimality via
`penalizedTransformedQubo_opt_of_dvd` (using `ρ = 1` when `linFormInt a xStar = 1`). -/
theorem exists_prime_or_one_penalizedTransformedQubo_opt {n : Type*} [Fintype n]
    (Q : Matrix n n ℝ) {a : n → ℤ} (ha : ∀ i, 0 ≤ a i) (b : ℕ) {M : ℝ} (hM : quboSpread Q < M)
    {xStar : n → ℝ} (hxStar : IsConstrainedOptimal Q (baseFeasibleSet a (b : ℤ)) xStar) :
    ∃ ρ : ℕ, (ρ = 1 ∨ Nat.Prime ρ) ∧
      ((∃ sStar' : Fin (minSlackVars (b / ρ)) → ℝ,
        UnitCommitment.IsBinaryVec sStar' ∧
          paddedPenalizedTransformedQubo Q a b ρ M xStar sStar' =
            Optimization.Qubo.quboObj Q 0 0 xStar ∧
          ∀ x : n → ℝ, ∀ s' : Fin (minSlackVars (b / ρ)) → ℝ,
            UnitCommitment.IsBinaryVec x → UnitCommitment.IsBinaryVec s' →
            paddedPenalizedTransformedQubo Q a b ρ M xStar sStar' ≤
              paddedPenalizedTransformedQubo Q a b ρ M x s') ∧
      (∀ xHat : n → ℝ, ∀ sHat' : Fin (minSlackVars (b / ρ)) → ℝ,
        UnitCommitment.IsBinaryVec xHat → UnitCommitment.IsBinaryVec sHat' →
        (∀ x : n → ℝ, ∀ s' : Fin (minSlackVars (b / ρ)) → ℝ,
          UnitCommitment.IsBinaryVec x → UnitCommitment.IsBinaryVec s' →
          paddedPenalizedTransformedQubo Q a b ρ M xHat sHat' ≤
            paddedPenalizedTransformedQubo Q a b ρ M x s') →
        xHat ∈ baseFeasibleSet a (b : ℤ) ∧
          ((ρ : ℤ) ∣ linFormInt a xHat) ∧
          Optimization.Qubo.quboObj Q 0 0 xHat = Optimization.Qubo.quboObj Q 0 0 xStar)) := by
  by_cases hne : linFormInt a xStar = 1
  · refine ⟨1, Or.inl rfl, penalizedTransformedQubo_opt_of_dvd Q ha b Nat.one_pos hM hxStar ?_⟩
    exact one_dvd _
  · obtain ⟨p, hp, hopt⟩ := exists_prime_penalizedTransformedQubo_opt Q ha b hM hxStar hne
    exact ⟨p, Or.inr hp, hopt⟩

/-- Boundary counterexample for `linFormInt a x = 1` (`ReducedSlacksv8.tex`, line 176): in the
3-variable constraint $x_1 + 5 x_2 + 4 x_3 \le 7$ with strictly positive integer weights and
objective $Q = \mathrm{diag}(-10, 0, 0)$, the binary vector $x^* = (1, 0, 0)$ is constrained-optimal
on `baseFeasibleSet a 7` and satisfies $a^\top x^* = 1$, which is not divisible by any prime $p$
(while $\rho = 1$ covers $1$). -/
theorem not_exists_prime_dvd_one_witness :
    let a : Fin 3 → ℤ := ![1, 5, 4]
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then (-10 : ℝ) else 0
    let xStar : Fin 3 → ℝ := ![1, 0, 0]
    (∀ i, 0 < a i) ∧
      IsConstrainedOptimal Q (baseFeasibleSet a 7) xStar ∧
      UnitCommitment.IsBinaryVec xStar ∧
      linFormInt a xStar = 1 ∧
      ∀ p : ℕ, Nat.Prime p → ¬ ((p : ℤ) ∣ linFormInt a xStar) := by
  dsimp only
  have ha_pos : ∀ i : Fin 3, 0 < (![1, 5, 4] : Fin 3 → ℤ) i := by
    intro i
    fin_cases i <;> decide
  have hbin : UnitCommitment.IsBinaryVec (![1, 0, 0] : Fin 3 → ℝ) := by
    rw [UnitCommitment.isBinaryVec_iff]
    intro i
    fin_cases i <;> simp
  have hval : linFormInt (![1, 5, 4] : Fin 3 → ℤ) (![1, 0, 0] : Fin 3 → ℝ) = 1 := by
    simp [linFormInt_apply, Fin.sum_univ_three]
  have hopt :
      IsConstrainedOptimal
        (Matrix.of fun (i j : Fin 3) ↦ if i.val = 0 ∧ j.val = 0 then (-10 : ℝ) else 0)
        (baseFeasibleSet (![1, 5, 4] : Fin 3 → ℤ) 7) (![1, 0, 0] : Fin 3 → ℝ) := by
    refine isConstrainedOptimal_iff.mpr ⟨?_, fun x hx ↦ ?_⟩
    · refine mem_baseFeasibleSet_iff_linFormInt.mpr ⟨hbin, ?_⟩
      omega
    · rw [mem_baseFeasibleSet_iff] at hx
      rcases hx with ⟨hx_bin, _⟩
      simp only [Optimization.Qubo.quboObj_eq_sum, Fin.sum_univ_three, Pi.zero_apply, zero_mul,
        add_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
      rcases (UnitCommitment.isBinaryVec_iff x).mp hx_bin 0 with h0 | h0 <;>
        · rw [h0]; norm_num
  refine ⟨ha_pos, hopt, hbin, hval, fun p hp hdvd ↦ ?_⟩
  rw [hval] at hdvd
  exact hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd))

/-- Non-vacuous worked example for the 3-variable constraint $3 x_1 + 5 x_2 + 4 x_3 \le 7$ with
$b = 7$ and scaling $\rho = 7$ (`ReducedSlacksv8.tex`, lines 152 and 160):
1. The slack variable count drops from `minSlackVars 7 = 3` to `minSlackVars (7 / 7) = 1`.
2. For the indefinite objective $Q = \mathrm{diag}(-4, -6, -5)$ with off-diagonal coupling
   $Q_{0,1} = Q_{1,0} = 10$, $x^* = (1, 0, 1)$ is constrained-optimal with $a^\top x^* = 7$
   divisible by $\rho = 7$ and objective value `Optimization.Qubo.quboObj Q 0 0 xStar = -9`. -/
theorem example_section2_exact_reduction :
    let a : Fin 3 → ℤ := ![3, 5, 4]
    let b : ℕ := 7
    let ρ : ℕ := 7
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => -4
        | 1, 1 => -6
        | 2, 2 => -5
        | 0, 1 => 10
        | 1, 0 => 10
        | _, _ => 0
    let xStar : Fin 3 → ℝ := ![1, 0, 1]
    minSlackVars b = 3 ∧
      minSlackVars (b / ρ) = 1 ∧
      IsConstrainedOptimal Q (baseFeasibleSet a (b : ℤ)) xStar ∧
      ((ρ : ℤ) ∣ linFormInt a xStar) ∧
      Optimization.Qubo.quboObj Q 0 0 xStar = -9 := by
  dsimp only
  have hdvd : ((7 : ℕ) : ℤ) ∣ linFormInt (![3, 5, 4] : Fin 3 → ℤ) (![1, 0, 1] : Fin 3 → ℝ) := by
    have heq : linFormInt (![3, 5, 4] : Fin 3 → ℤ) (![1, 0, 1] : Fin 3 → ℝ) = 7 := by
      simp [linFormInt_apply, Fin.sum_univ_three]
    rw [heq]
    decide
  have hobj :
      Optimization.Qubo.quboObj
        (Matrix.of fun (i j : Fin 3) ↦
          match i.val, j.val with
          | 0, 0 => (-4 : ℝ)
          | 1, 1 => -6
          | 2, 2 => -5
          | 0, 1 => 10
          | 1, 0 => 10
          | _, _ => 0) 0 0 (![1, 0, 1] : Fin 3 → ℝ) = -9 := by
    simp only [Optimization.Qubo.quboObj_eq_sum, Fin.sum_univ_three, Pi.zero_apply, zero_mul,
      add_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  refine ⟨by decide, by decide, ?_, hdvd, hobj⟩
  refine isConstrainedOptimal_iff.mpr ⟨?_, fun x hx ↦ ?_⟩
  · refine mem_baseFeasibleSet_iff.mpr ⟨?_, ?_⟩
    · rw [UnitCommitment.isBinaryVec_iff]
      intro i
      fin_cases i <;> simp
    · simp only [intLinForm_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.isValue, Int.cast_ofNat]
      norm_num
  · rw [mem_baseFeasibleSet_iff] at hx
    rcases hx with ⟨hx_bin, hle⟩
    simp only [intLinForm_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Int.cast_ofNat] at hle
    simp only [Optimization.Qubo.quboObj_eq_sum, Fin.sum_univ_three, Pi.zero_apply, zero_mul,
      add_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    rcases (UnitCommitment.isBinaryVec_iff x).mp hx_bin 0 with h0 | h0 <;>
      rcases (UnitCommitment.isBinaryVec_iff x).mp hx_bin 1 with h1 | h1 <;>
      rcases (UnitCommitment.isBinaryVec_iff x).mp hx_bin 2 with h2 | h2 <;>
      · rw [h0, h1, h2] at hle ⊢
        first | done | (norm_num; done) | norm_num at hle

/-- Joint non-vacuity witness on the worked Section 2 instance ($3 x_1 + 5 x_2 + 4 x_3 \le 7$,
$\rho = 7$, $M = \mathrm{quboSpread}(Q) + 1$): simultaneously satisfies all hypotheses of
`lemma1_paper`, `paddedPenalizedQubo_exact_equivalence`, `isQUBOMinSol_augmentedQuboMatrix_iff`,
and `penalizedTransformedQubo_opt_of_dvd`, yielding optimality on `transformedFeasibleSet` and an
explicit binary slack minimizer `sStar'` achieving objective value `-9`. -/
theorem example_section2_penalized_opt_witness :
    let a : Fin 3 → ℤ := ![3, 5, 4]
    let b : ℕ := 7
    let ρ : ℕ := 7
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => -4
        | 1, 1 => -6
        | 2, 2 => -5
        | 0, 1 => 10
        | 1, 0 => 10
        | _, _ => 0
    let M : ℝ := quboSpread Q + 1
    let xStar : Fin 3 → ℝ := ![1, 0, 1]
    IsConstrainedOptimal Q (transformedFeasibleSet a (b : ℤ) ρ) xStar ∧
      ∃ sStar' : Fin (minSlackVars (b / ρ)) → ℝ,
        UnitCommitment.IsBinaryVec sStar' ∧
          paddedPenalizedTransformedQubo Q a b ρ M xStar sStar' = -9 ∧
          ∀ x : Fin 3 → ℝ, ∀ s' : Fin (minSlackVars (b / ρ)) → ℝ,
            UnitCommitment.IsBinaryVec x → UnitCommitment.IsBinaryVec s' →
            paddedPenalizedTransformedQubo Q a b ρ M xStar sStar' ≤
              paddedPenalizedTransformedQubo Q a b ρ M x s' := by
  dsimp only
  obtain ⟨_, _, hopt, hdvd, hobj⟩ := example_section2_exact_reduction
  have ha : ∀ i : Fin 3, 0 ≤ (![3, 5, 4] : Fin 3 → ℤ) i := by
    intro i
    fin_cases i <;> decide
  have hAx_int : ∃ k : ℤ,
      intLinForm (![3, 5, 4] : Fin 3 → ℤ) (![1, 0, 1] : Fin 3 → ℝ) / (7 : ℝ) = (k : ℝ) := by
    refine ⟨1, ?_⟩
    simp only [intLinForm_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Int.cast_ofNat, Int.cast_one]
    norm_num
  have hb_int : ∃ q : ℤ, ((7 : ℤ) : ℝ) / (7 : ℝ) = (q : ℝ) := ⟨1, by norm_num⟩
  have htrans := (lemma1_paper _ (![3, 5, 4] : Fin 3 → ℤ) 7 (by decide) (![1, 0, 1] : Fin 3 → ℝ)
    hAx_int hb_int).mp hopt
  obtain ⟨⟨sStar', hsStar', hval, hmin⟩, _⟩ :=
    penalizedTransformedQubo_opt_of_dvd _ ha 7 (by decide) (lt_add_one _) hopt hdvd
  exact ⟨htrans, sStar', hsStar', hval.trans hobj, hmin⟩

/-- Positive residual penalty witness (`ReducedSlacksv8.tex`, line 163): on the worked Section 2
constraint $3 x_1 + 5 x_2 + 4 x_3 \le 7$ scaled by $\rho = 7$, the feasible binary vector
$x = (1, 0, 0)$ yields $a^\top x / 7 = 3 / 7 \notin \{0, 1\}$, so for every $M > 0$ and every
binary slack assignment $s' \in \{0, 1\}$, the transformed penalized QUBO incurs a strictly
positive penalty of at least $9 M > 0$. -/
theorem example_section2_fractional_penalty_witness
    (Q : Matrix (Fin 3) (Fin 3) ℝ) {M : ℝ} (hM : 0 < M)
    (s' : Fin (minSlackVars (7 / 7)) → ℝ) (hs' : UnitCommitment.IsBinaryVec s') :
    let a : Fin 3 → ℤ := ![3, 5, 4]
    let x : Fin 3 → ℝ := ![1, 0, 0]
    x ∈ baseFeasibleSet a 7 ∧
      Optimization.Qubo.quboObj Q 0 0 x + 9 * M ≤
        paddedPenalizedTransformedQubo Q a 7 7 M x s' := by
  dsimp only
  have hx_bin : UnitCommitment.IsBinaryVec (![1, 0, 0] : Fin 3 → ℝ) := by
    rw [UnitCommitment.isBinaryVec_iff]
    intro i
    fin_cases i <;> simp
  have hlin : intLinForm (![3, 5, 4] : Fin 3 → ℤ) (![1, 0, 0] : Fin 3 → ℝ) = 3 := by
    simp only [intLinForm_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Int.cast_ofNat]
    norm_num
  have hfeas : (![1, 0, 0] : Fin 3 → ℝ) ∈ baseFeasibleSet (![3, 5, 4] : Fin 3 → ℤ) 7 := by
    rw [mem_baseFeasibleSet_iff, hlin]
    exact ⟨hx_bin, by norm_num⟩
  refine ⟨hfeas, ?_⟩
  have hm : minSlackVars (7 / 7) = 1 := by decide
  have hpad : (slackPadding (7 / 7) : ℝ) = 0 := by
    simp only [slackPadding_def, hm]
    norm_num
  have hanc :
      Optimization.Qubo.binaryAncillaVal s' = 0 ∨ Optimization.Qubo.binaryAncillaVal s' = 1 := by
    rcases (UnitCommitment.isBinaryVec_iff s').mp hs' ⟨0, hm.symm ▸ Nat.zero_lt_one⟩ with h0 | h1
    · left
      rw [Optimization.Qubo.binaryAncillaVal_apply, Finset.sum_eq_single ⟨0,
        hm.symm ▸ Nat.zero_lt_one⟩]
      · simp [h0]
      · intro j _ hj
        exfalso
        apply hj
        ext
        have hjlt := j.isLt
        omega
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · right
      rw [Optimization.Qubo.binaryAncillaVal_apply, Finset.sum_eq_single ⟨0,
        hm.symm ▸ Nat.zero_lt_one⟩]
      · simp [h1]
      · intro j _ hj
        exfalso
        apply hj
        ext
        have hjlt := j.isLt
        omega
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  rw [paddedPenalizedTransformedQubo_apply, transformedPenaltyWeight_apply, hlin, hpad]
  rcases hanc with h0 | h1
  · rw [h0]
    nlinarith
  · rw [h1]
    nlinarith

/-- Penalized optimal-solution mismatch witness (`ReducedSlacksv8.tex`, line 173): on
$3 x_1 + 5 x_2 + 4 x_3 \le 7$ with $\rho = 7$, $Q = \mathrm{diag}(-1, 0, 0)$, and
$M = \mathrm{quboSpread}(Q) + 1$, the constrained optimum $x^* = (1, 0, 0)$ satisfies
$7 \nmid a^\top x^* = 3$ and incurs strictly higher transformed penalized objective than `(0, 0)`
for every binary slack choice `s'`. -/
theorem example_section2_penalized_opt_mismatch_witness :
    let a : Fin 3 → ℤ := ![3, 5, 4]
    let Q : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then (-1 : ℝ) else 0
    let M : ℝ := quboSpread Q + 1
    let xStar : Fin 3 → ℝ := ![1, 0, 0]
    IsConstrainedOptimal Q (baseFeasibleSet a 7) xStar ∧
      ¬ ((7 : ℤ) ∣ linFormInt a xStar) ∧
      ∀ s' : Fin (minSlackVars (7 / 7)) → ℝ, UnitCommitment.IsBinaryVec s' →
        paddedPenalizedTransformedQubo Q a 7 7 M 0 0 <
          paddedPenalizedTransformedQubo Q a 7 7 M xStar s' := by
  dsimp only
  let a : Fin 3 → ℤ := ![3, 5, 4]
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 0 then (-1 : ℝ) else 0
  let M : ℝ := quboSpread Q + 1
  let xStar : Fin 3 → ℝ := ![1, 0, 0]
  have hM : 0 < M := lt_of_le_of_lt (quboSpread_nonneg Q) (lt_add_one _)
  have hfeas : xStar ∈ baseFeasibleSet a 7 :=
    (example_section2_fractional_penalty_witness Q hM 0 UnitCommitment.isBinaryVec_zero).1
  have hobjStar : Optimization.Qubo.quboObj Q 0 0 xStar = -1 := by
    simp only [Q, xStar, Optimization.Qubo.quboObj_eq_sum, Fin.sum_univ_three, Pi.zero_apply,
      zero_mul, add_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
  have hopt : IsConstrainedOptimal Q (baseFeasibleSet a 7) xStar := by
    refine isConstrainedOptimal_iff.mpr ⟨hfeas, fun x hx ↦ ?_⟩
    rw [mem_baseFeasibleSet_iff] at hx
    rcases hx with ⟨hx_bin, _⟩
    simp only [Q, xStar, Optimization.Qubo.quboObj_eq_sum, Fin.sum_univ_three, Pi.zero_apply,
      zero_mul, add_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    rcases (UnitCommitment.isBinaryVec_iff x).mp hx_bin 0 with h0 | h0 <;>
      · rw [h0]; norm_num
  have hndvd : ¬ ((7 : ℤ) ∣ linFormInt a xStar) := by
    have hval : linFormInt a xStar = 3 := by
      simp [a, xStar, linFormInt_apply, Fin.sum_univ_three]
    rw [hval]
    decide
  have hzero : paddedPenalizedTransformedQubo Q a 7 7 M 0 0 = 0 := by
    have hm : minSlackVars (7 / 7) = 1 := by decide
    have hpad : (slackPadding (7 / 7) : ℝ) = 0 := by
      simp only [slackPadding_def, hm]
      norm_num
    rw [paddedPenalizedTransformedQubo_apply, Optimization.Qubo.quboObj_zero,
      Optimization.Qubo.binaryAncillaVal_zero, hpad]
    simp [intLinForm_apply]
  have hM_ge : 1 ≤ M := by
    have hspread : 0 ≤ quboSpread Q := quboSpread_nonneg Q
    change 1 ≤ quboSpread Q + 1
    linarith
  refine ⟨hopt, hndvd, fun s' hs' ↦ ?_⟩
  have hpen := (example_section2_fractional_penalty_witness Q hM s' hs').2
  change Optimization.Qubo.quboObj Q 0 0 xStar + 9 * M ≤
      paddedPenalizedTransformedQubo Q a 7 7 M xStar s' at hpen
  rw [hobjStar] at hpen
  rw [hzero]
  linarith

end PrimeEnumerationAndExamples

end Papers.arxiv_2105_07032
