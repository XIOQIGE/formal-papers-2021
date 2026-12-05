module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bethany Austhof, Patrick Bennett, and Nick
   Christo, "The Set of Ratios of Derangements to Permutations in Digraphs is Dense in $[0,1/2]$",
   arXiv:2101.02995 (arXiv:2101.02995v1), https://arxiv.org/abs/2101.02995, published in The
   Electronic Journal of Combinatorics (2022), DOI: https://doi.org/10.37236/10293.
   Original paper copyright (c) 2021-2022 Bethany Austhof, Patrick Bennett, Nick Christo, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied.
   See README.md.
-/

public import Papers.arxiv_2101_02995.FirstMoments
public import Papers.arxiv_2101_02995.SecondMomentDecomp

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Moment Asymptotics for Derangements in $G_{k,\ell}(m)$

Shared analytic helper lemmas and asymptotic concentration estimates
$\mathbb{E}[X^2] \sim \mathbb{E}[X]^2$ for the uniform $m$-arc random subgraph
$G_{k,\ell}(m)$ of the directed cycle blow-up $D_{k,\ell}$ with $m = \lfloor p k^2 \ell \rfloor$,
$0 < p < 1$, and fixed $\ell \ge 2$.

## Main declarations

- `unifExpect_derangementRV_sq_div_sq_tendsto`: convergence
  $\mathbb{E}[X^2] / \mathbb{E}[X]^2 \to 1$ as $k \to \infty$.
- `eventually_unifExpect_derangementRV_sq_lt`: eventual bound
  $\mathbb{E}[X^2] / \mathbb{E}[X]^2 < 1 + \delta^2 / 2$ for every $\delta > 0$.
- Shared second-moment asymptotic helpers: `tendsto_floor_tenth_div_four_atTop`,
  `tendsto_sum_exp_of_tendsto`, `pow_sub_div_two_k_ell_le`, `pow_sub_div_eq_mul_inv`,
  `rpow_tenth_div_rpow_self_tendsto`, `rpow_tenth_le_half_self`, `half_rpow_tenth_le`,
  `tenth_sub_sq_exponent_bound`, `sum_compSet_const_div_factorial`, `asymp_eps_e_tendsto`,
  `asymp_eps_h_tendsto`, `tendsto_exp_neg_mul_one_sub_pow`, `tendsto_exp_pos_mul_one_add_pow`,
  and `avoidMatchingCount_rel_bounds`.

## Source correspondence

- `01_05_21.tex` (`arXiv:2101.02995v1`, Section 2.2.3,
  lines 420–450):
  - Second moment of derangements $\mathbb{E}[X^2] \sim \mathbb{E}[X]^2$:
    `unifExpect_derangementRV_sq_div_sq_tendsto`,
    `eventually_unifExpect_derangementRV_sq_lt`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02995

section AnalyticHelpers

/-- The truncation threshold `⌊k^(1/10) / 4⌋` diverges to `∞` as `k → ∞`. -/
lemma tendsto_floor_tenth_div_four_atTop :
    Filter.Tendsto (fun k : ℕ ↦ Nat.floor (((k : ℝ) ^ ((1 : ℝ) / 10)) / 4))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun N ↦ ?_
  have hrpow : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ ((1 : ℝ) / 10)) / 4)
      Filter.atTop Filter.atTop := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using h1.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp hrpow) (N : ℝ)
  exact ⟨K, fun k hk ↦ Nat.le_floor (hK k hk)⟩

/-- Truncated exponential series `∑_{b=0}^{B k} x^b / b!` converge to `exp x` whenever `B k → ∞`. -/
lemma tendsto_sum_exp_of_tendsto {x : ℝ} {B : ℕ → ℕ}
    (hB : Filter.Tendsto B Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ ∑ b ∈ Finset.range (B k + 1), x ^ b / (b.factorial : ℝ))
      Filter.atTop (nhds (Real.exp x)) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hB1 : Filter.Tendsto (fun k ↦ B k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_succ (B k)) hB
  exact (Real.summable_pow_div_factorial x).tendsto_sum_tsum_nat.comp hB1

private lemma inv_pow_add_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {a b : ℕ} (hab : a ≤ b) :
    (1 / p) ^ a ≤ (1 / p) ^ b :=
  pow_le_pow_right₀ (by have : 1 < 1 / p := (one_lt_div hp₀).mpr hp₁; linarith) hab

/-- For `0 < p < 1`, the ratio `p^(2 k ℓ - x) / p^(2 k ℓ)` is at most `(1 / p)^x` for all `x`. -/
lemma pow_sub_div_two_k_ell_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {k ℓ x : ℕ} :
    p ^ (2 * k * ℓ - x) / p ^ (2 * k * ℓ) ≤ (1 / p) ^ x := by
  by_cases hle : x ≤ 2 * k * ℓ
  · have hpow : p ^ (2 * k * ℓ) = p ^ (2 * k * ℓ - x) * p ^ x := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have hpx_ne : p ^ x ≠ 0 := pow_ne_zero _ hp₀.ne'
    rw [hpow, one_div_pow]
    field_simp [hpx_ne]
    exact le_rfl
  · have hsub0 : 2 * k * ℓ - x = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
    calc
      p ^ (2 * k * ℓ - x) / p ^ (2 * k * ℓ) = 1 / p ^ (2 * k * ℓ) := by rw [hsub0, pow_zero]
      _ = (1 / p) ^ (2 * k * ℓ) := by rw [one_div_pow]
      _ ≤ (1 / p) ^ x := inv_pow_add_le hp₀ hp₁ (le_of_not_ge hle)

/-- For `p > 0` and `x ≤ N`, `p^(N - x) = p^N * (1 / p)^x`. -/
lemma pow_sub_div_eq_mul_inv {p : ℝ} (hp₀ : 0 < p) {N x : ℕ} (hx : x ≤ N) :
    p ^ (N - x) = p ^ N * (1 / p) ^ x := by
  have h1 : p ^ N = p ^ (N - x) * p ^ x := by rw [← pow_add, Nat.sub_add_cancel hx]
  have hp_ne : p ^ x ≠ 0 := pow_ne_zero _ hp₀.ne'
  rw [h1, one_div_pow]
  field_simp [hp_ne]

/-- The ratio `k^(1/10) / k` converges to `0` as `k → ∞`. -/
lemma rpow_tenth_div_rpow_self_tendsto :
    Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ ((1 : ℝ) / 10)) / (k : ℝ))
      Filter.atTop (nhds 0) := by
  have hneg : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(9 / 10 : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  refine (hneg.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  calc
    (k : ℝ) ^ (-(9 / 10 : ℝ)) = (k : ℝ) ^ ((1 : ℝ) / 10 - 1) := by norm_num
    _ = (k : ℝ) ^ ((1 : ℝ) / 10) / (k : ℝ) ^ (1 : ℝ) := Real.rpow_sub hk_pos _ _
    _ = ((k : ℝ) ^ ((1 : ℝ) / 10)) / (k : ℝ) := by rw [Real.rpow_one]

/-- Eventually `k^(1/10) ≤ k / 2` as `k → ∞`. -/
lemma rpow_tenth_le_half_self :
    ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) / 2 := by
  have ht :=
    rpow_tenth_div_rpow_self_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [ht, Filter.eventually_ge_atTop 1] with k hk h1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast h1
  exact (div_le_iff₀ hk_pos).mp hk |>.trans_eq (by ring)

/-- Eventually `k^(1/10) / 2 ≤ (k / 2)^(1/10)` as `k → ∞`. -/
lemma half_rpow_tenth_le :
    ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ ((k : ℝ) / 2) ^ ((1 : ℝ) / 10) := by
  filter_upwards [Filter.eventually_ge_atTop 1] with k _
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ 2 := by
    calc
      (2 : ℝ) ^ ((1 : ℝ) / 10) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  rw [Real.div_rpow (Nat.cast_nonneg k) (by norm_num)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2

/-- Perturbation bound for the hypergeometric exponent `(2 k ℓ - x)^2 / (2 k^2 ℓ) * (1 - 1/p)`
when `x ≤ (2 ℓ + 1) k^(1/10)`. -/
lemma tenth_sub_sq_exponent_bound {k ℓ x : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hx : (x : ℝ) ≤ (2 * (ℓ : ℝ) + 1) * (k : ℝ) ^ ((1 : ℝ) / 10))
    (hx_le : x ≤ 2 * k * ℓ) :
    |((2 * k * ℓ - x : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) -
        2 * (ℓ : ℝ) * (1 - 1 / p)| ≤
      2 * (2 * (ℓ : ℝ) + 1) * (1 / p - 1) * ((k : ℝ) ^ ((1 : ℝ) / 10) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have h1mp : 0 ≤ 1 / p - 1 := by
    have : 1 < 1 / p := (one_lt_div hp₀).mpr hp₁
    linarith
  have hdiff :
      ((2 * k * ℓ - x : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) -
          2 * (ℓ : ℝ) * (1 - 1 / p) =
        ((1 / p - 1) / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ))) *
          (4 * (k : ℝ) * (ℓ : ℝ) * (x : ℝ) - (x : ℝ) ^ 2) := by
    rw [Nat.cast_sub hx_le]; push_cast
    field_simp [hk_pos.ne', hℓ_pos.ne', hp₀.ne']; ring
  have hx_real : (x : ℝ) ≤ 2 * (k : ℝ) * (ℓ : ℝ) := by exact_mod_cast hx_le
  have hx_nn : 0 ≤ (x : ℝ) := Nat.cast_nonneg x
  have hquad_nn : 0 ≤ 4 * (k : ℝ) * (ℓ : ℝ) * (x : ℝ) - (x : ℝ) ^ 2 := by nlinarith
  have hquad_le : 4 * (k : ℝ) * (ℓ : ℝ) * (x : ℝ) - (x : ℝ) ^ 2 ≤
      4 * (k : ℝ) * (ℓ : ℝ) * (x : ℝ) := by nlinarith [sq_nonneg (x : ℝ)]
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hquad_nn]
  calc
    ((1 / p - 1) / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ))) * (4 * (k : ℝ) * (ℓ : ℝ) * (x : ℝ) - (x : ℝ) ^ 2)
        ≤ ((1 / p - 1) / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ))) * (4 * (k : ℝ) * (ℓ : ℝ) * (x : ℝ)) := by
          gcongr
    _ = 2 * (1 / p - 1) * ((x : ℝ) / (k : ℝ)) := by
        field_simp [hk_pos.ne', hℓ_pos.ne']; ring
    _ ≤ 2 * (1 / p - 1) * (((2 * (ℓ : ℝ) + 1) * (k : ℝ) ^ ((1 : ℝ) / 10)) / (k : ℝ)) := by
        gcongr
    _ = 2 * (2 * (ℓ : ℝ) + 1) * (1 / p - 1) * ((k : ℝ) ^ ((1 : ℝ) / 10) / (k : ℝ)) := by ring

/-- Multinomial evaluation of `∑_{v ∈ compSet ℓ b} ∏_c (C / (v c)!)`. -/
lemma sum_compSet_const_div_factorial (ℓ b : ℕ) (C : ℝ) :
    ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ, (C / ((v c).factorial : ℝ)) =
      C ^ ℓ * ((ℓ : ℝ) ^ b / (b.factorial : ℝ)) := by
  have hprod : ∀ v ∈ compSet ℓ b,
      ∏ c : Fin ℓ, (C / ((v c).factorial : ℝ)) =
        C ^ ℓ * ∏ c : Fin ℓ, (1 / ((v c).factorial : ℝ)) := fun v _ ↦ by
    simp_rw [div_eq_mul_one_div C, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hprod, ← Finset.mul_sum, sum_compSet_inv_prod_factorial]

/-- The exponential error term in the hypergeometric approximation converges to `0` as `k → ∞`. -/
lemma asymp_eps_e_tendsto (ℓ : ℕ) {p : ℝ} (Ce : ℝ) :
    Filter.Tendsto
      (fun k : ℕ ↦
        2 * (2 * (ℓ : ℝ) + 1) * (1 / p - 1) * ((k : ℝ) ^ ((1 : ℝ) / 10) / (k : ℝ)) + Ce / (k : ℝ))
      Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto
      (fun k : ℕ ↦ 2 * (2 * (ℓ : ℝ) + 1) * (1 / p - 1) * ((k : ℝ) ^ ((1 : ℝ) / 10) / (k : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul rpow_tenth_div_rpow_self_tendsto
  have h2 : Filter.Tendsto (fun k : ℕ ↦ Ce / (k : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using h1.add h2

/-- The matching-avoidance error term `Ch * (k / 2)^(-4/5)` converges to `0` as `k → ∞`. -/
lemma asymp_eps_h_tendsto (Ch : ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ Ch * ((k : ℝ) / 2) ^ (-(4 : ℝ) / 5)) Filter.atTop (nhds 0) := by
  have hhalf : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / 2) Filter.atTop Filter.atTop := by
    simpa [div_eq_mul_inv] using
      tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hrpow : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) / 2) ^ (-(4 : ℝ) / 5))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(4 / 5 : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    simpa [neg_div, Function.comp_def] using h0.comp hhalf
  simpa using tendsto_const_nhds.mul hrpow

/-- The lower multiplicative factor `exp(-eps_e k) * (1 - eps_h k)^ℓ` tends to `1`. -/
lemma tendsto_exp_neg_mul_one_sub_pow (ℓ : ℕ) {eps_e eps_h : ℕ → ℝ}
    (he : Filter.Tendsto eps_e Filter.atTop (nhds 0))
    (hh : Filter.Tendsto eps_h Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ Real.exp (-eps_e k) * (1 - eps_h k) ^ ℓ) Filter.atTop (nhds 1) := by
  have hneg : Filter.Tendsto (fun k ↦ -eps_e k) Filter.atTop (nhds 0) := by simpa using he.neg
  have hexp : Filter.Tendsto (fun k ↦ Real.exp (-eps_e k)) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hneg
  have hpow : Filter.Tendsto (fun k ↦ (1 - eps_h k) ^ ℓ) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hh).pow ℓ
  simpa using hexp.mul hpow

/-- The upper multiplicative factor `exp(eps_e k) * (1 + eps_h k)^ℓ` tends to `1`. -/
lemma tendsto_exp_pos_mul_one_add_pow (ℓ : ℕ) {eps_e eps_h : ℕ → ℝ}
    (he : Filter.Tendsto eps_e Filter.atTop (nhds 0))
    (hh : Filter.Tendsto eps_h Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ Real.exp (eps_e k) * (1 + eps_h k) ^ ℓ) Filter.atTop (nhds 1) := by
  have hexp : Filter.Tendsto (fun k ↦ Real.exp (eps_e k)) Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp he
  have hpow : Filter.Tendsto (fun k ↦ (1 + eps_h k) ^ ℓ) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hh).pow ℓ
  simpa using hexp.mul hpow

/-- Two-sided multiplicative bounds for `avoidMatchingCount a b` from a relative error bound. -/
lemma avoidMatchingCount_rel_bounds {a b : ℕ} {ε : ℝ}
    (hrel : |avoidMatchingCount a b / ((a.factorial : ℝ) / Real.exp 1) - 1| ≤ ε) :
    (1 - ε) * ((a.factorial : ℝ) * Real.exp (-1)) ≤ avoidMatchingCount a b ∧
      avoidMatchingCount a b ≤ (1 + ε) * ((a.factorial : ℝ) * Real.exp (-1)) := by
  have hden_pos : 0 < (a.factorial : ℝ) / Real.exp 1 := by positivity
  have hden_eq : (a.factorial : ℝ) / Real.exp 1 = (a.factorial : ℝ) * Real.exp (-1) := by
    rw [Real.exp_neg, div_eq_mul_inv]
  have hbounds := abs_sub_le_iff.mp hrel
  refine ⟨?_, ?_⟩
  · rw [← hden_eq, ← le_div_iff₀ hden_pos]; linarith [hbounds.2]
  · rw [← hden_eq, ← div_le_iff₀ hden_pos]; linarith [hbounds.1]

end AnalyticHelpers

section DerangementSecondMomentAsymp

private lemma derang_factor_eq_div_factorial {k vc : ℕ} (hvc : vc ≤ k) :
    (k.choose vc : ℝ) * ((k - vc).factorial : ℝ) = (k.factorial : ℝ) / (vc.factorial : ℝ) := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero vc))]
  exact_mod_cast (by rw [mul_right_comm]; exact Nat.choose_mul_factorial_mul_factorial hvc)

private lemma derang_inner_sum_le {k ℓ b : ℕ} :
    ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) ≤
      (k.factorial : ℝ) ^ ℓ * ((ℓ : ℝ) ^ b / (b.factorial : ℝ)) := by
  calc
    ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c)
        ≤ ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * ((k - v c).factorial : ℝ) := by
          refine Finset.sum_le_sum fun v _ ↦ Finset.prod_le_prod₀ (fun c _ ↦
            mul_nonneg (Nat.cast_nonneg _) (avoidMatchingCount_nonneg le_rfl)) fun c _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (avoidMatchingCount_le_factorial le_rfl)
            (Nat.cast_nonneg _)
    _ ≤ ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ, ((k.factorial : ℝ) / ((v c).factorial : ℝ)) := by
          refine Finset.sum_le_sum fun v _ ↦ Finset.prod_le_prod₀ (fun c _ ↦ by positivity)
            fun c _ ↦ ?_
          by_cases hvc : v c ≤ k
          · rw [derang_factor_eq_div_factorial hvc]
          · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hvc), Nat.cast_zero, zero_mul]
            positivity
    _ = (k.factorial : ℝ) ^ ℓ * ((ℓ : ℝ) ^ b / (b.factorial : ℝ)) :=
          sum_compSet_const_div_factorial ℓ b (k.factorial : ℝ)

private lemma derang_asymp_factor_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∃ (δ_lo δ_hi : ℕ → ℝ),
      Filter.Tendsto δ_lo Filter.atTop (nhds 1) ∧
      Filter.Tendsto δ_hi Filter.atTop (nhds 1) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        let B : ℕ := Nat.floor (((k : ℝ) ^ ((1 : ℝ) / 10)) / 4)
        B ≤ k * ℓ ∧
        ∀ b ≤ B,
          let term : ℝ :=
            (((k ^ 2 * ℓ - (2 * k * ℓ - b)).choose (edgeCount p k ℓ - (2 * k * ℓ - b)) : ℝ) /
                ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) *
              ∑ v ∈ compSet ℓ b,
                ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c)
          let main : ℝ :=
            (k.factorial : ℝ) ^ ℓ * p ^ (2 * k * ℓ) *
              Real.exp ((ℓ : ℝ) * (1 - 2 / p)) * (((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ))
          δ_lo k * main ≤ term ∧ term ≤ δ_hi k * main := by
  obtain ⟨Ch, a₀, hCh_pos, hCh⟩ := avoidMatchingCount_asymp
  obtain ⟨Ce, k₀, _, hk₀, happrox⟩ :=
    choose_edgeCount_sub_div_choose_approx hp₀ hp₁.le (by omega : 1 ≤ ℓ) 2
  let eps_e : ℕ → ℝ := fun k ↦
    2 * (2 * (ℓ : ℝ) + 1) * (1 / p - 1) * ((k : ℝ) ^ ((1 : ℝ) / 10) / (k : ℝ)) + Ce / (k : ℝ)
  let eps_h : ℕ → ℝ := fun k ↦ Ch * ((k : ℝ) / 2) ^ (-(4 : ℝ) / 5)
  have heps_e_tend : Filter.Tendsto eps_e Filter.atTop (nhds 0) := asymp_eps_e_tendsto ℓ Ce
  have heps_h_tend : Filter.Tendsto eps_h Filter.atTop (nhds 0) := asymp_eps_h_tendsto Ch
  let δ_lo : ℕ → ℝ := fun k ↦ Real.exp (-eps_e k) * (1 - eps_h k) ^ ℓ
  let δ_hi : ℕ → ℝ := fun k ↦ Real.exp (eps_e k) * (1 + eps_h k) ^ ℓ
  refine ⟨δ_lo, δ_hi, tendsto_exp_neg_mul_one_sub_pow ℓ heps_e_tend heps_h_tend,
    tendsto_exp_pos_mul_one_add_pow ℓ heps_e_tend heps_h_tend, ?_⟩
  have heps_h_lt1 : ∀ᶠ k : ℕ in Filter.atTop, eps_h k ≤ 1 :=
    heps_h_tend.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [Filter.eventually_ge_atTop k₀, Filter.eventually_ge_atTop 2,
    rpow_tenth_le_half_self, Filter.eventually_ge_atTop (2 * a₀), heps_h_lt1]
    with k hk_k0 hk2 hk_half hk_2a0 heps_h_le1
  have hk1 : 1 ≤ k := le_trans hk₀ hk_k0
  let B : ℕ := Nat.floor (((k : ℝ) ^ ((1 : ℝ) / 10)) / 4)
  have hB_le_rpow : (B : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 10) / 4 := Nat.floor_le (by positivity)
  have hB_le_k_half : B ≤ k / 2 := by
    have : 2 * B ≤ k := by exact_mod_cast (by linarith : (2 : ℝ) * (B : ℝ) ≤ (k : ℝ))
    omega
  have hB_le_k : B ≤ k := le_trans hB_le_k_half (Nat.div_le_self k 2)
  have hB_le_kℓ : B ≤ k * ℓ := le_trans hB_le_k (Nat.le_mul_of_pos_right k (by omega))
  refine ⟨hB_le_kℓ, fun b hb ↦ ?_⟩
  have hb_le_2kℓ : b ≤ 2 * k * ℓ := le_trans hb (le_trans hB_le_kℓ (by nlinarith))
  obtain ⟨Δ, hΔ_abs, hΔ_eq⟩ := happrox k hk_k0 (2 * k * ℓ - b) (Nat.sub_le _ _)
  have hb_rpow : (b : ℝ) ≤ (2 * (ℓ : ℝ) + 1) * (k : ℝ) ^ ((1 : ℝ) / 10) := by
    have hb_real : (b : ℝ) ≤ (B : ℝ) := by exact_mod_cast hb
    have hℓ_nn : (0 : ℝ) ≤ (ℓ : ℝ) := by positivity
    nlinarith [show 0 ≤ (k : ℝ) ^ ((1 : ℝ) / 10) by positivity]
  have hexp_diff := tenth_sub_sq_exponent_bound (by omega : 1 ≤ ℓ) hk1 hp₀ hp₁ hb_rpow hb_le_2kℓ
  have hδ_abs :
      |((2 * k * ℓ - b : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ -
          2 * (ℓ : ℝ) * (1 - 1 / p)| ≤ eps_e k := by
    have hrearr :
        ((2 * k * ℓ - b : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ -
            2 * (ℓ : ℝ) * (1 - 1 / p) =
          (((2 * k * ℓ - b : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) -
            2 * (ℓ : ℝ) * (1 - 1 / p)) + Δ := by ring
    rw [hrearr]
    exact (abs_add_le _ _).trans (add_le_add hexp_diff hΔ_abs)
  have hp_prob_lo :
      Real.exp (-eps_e k) * (p ^ (2 * k * ℓ - b) * Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p))) ≤
        (((k ^ 2 * ℓ - (2 * k * ℓ - b)).choose (edgeCount p k ℓ - (2 * k * ℓ - b)) : ℝ) /
          ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) := by
    rw [hΔ_eq]
    have hdiff_le := (abs_le.mp hδ_abs).1
    have hexp_le : Real.exp (-eps_e k) * Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p)) ≤
        Real.exp (((2 * k * ℓ - b : ℕ) : ℝ) ^ 2 /
          (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith
    calc
      Real.exp (-eps_e k) * (p ^ (2 * k * ℓ - b) * Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p)))
          = p ^ (2 * k * ℓ - b) * (Real.exp (-eps_e k) * Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p))) := by
            ring
      _ ≤ p ^ (2 * k * ℓ - b) *
            Real.exp (((2 * k * ℓ - b : ℕ) : ℝ) ^ 2 /
              (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ) := by gcongr
  have hp_prob_hi :
      (((k ^ 2 * ℓ - (2 * k * ℓ - b)).choose (edgeCount p k ℓ - (2 * k * ℓ - b)) : ℝ) /
          ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) ≤
        Real.exp (eps_e k) * (p ^ (2 * k * ℓ - b) * Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p))) := by
    rw [hΔ_eq]
    have hdiff_le := (abs_le.mp hδ_abs).2
    have hexp_le : Real.exp (((2 * k * ℓ - b : ℕ) : ℝ) ^ 2 /
          (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ) ≤
        Real.exp (eps_e k) * Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p)) := by
      rw [← Real.exp_add, Real.exp_le_exp]; linarith
    calc
      p ^ (2 * k * ℓ - b) *
          Real.exp (((2 * k * ℓ - b : ℕ) : ℝ) ^ 2 /
            (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ)
          ≤ p ^ (2 * k * ℓ - b) * (Real.exp (eps_e k) * Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p))) := by
            gcongr
      _ = Real.exp (eps_e k) * (p ^ (2 * k * ℓ - b) * Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p))) := by
            ring
  have hfactor : ∀ v ∈ compSet ℓ b, ∀ c : Fin ℓ,
      (1 - eps_h k) * (((k.factorial : ℝ) * Real.exp (-1)) / ((v c).factorial : ℝ)) ≤
        (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) ∧
      (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) ≤
        (1 + eps_h k) * (((k.factorial : ℝ) * Real.exp (-1)) / ((v c).factorial : ℝ)) := by
    intro v hv c
    have hvc_le_b : v c ≤ b := by
      rw [mem_compSet_iff] at hv; rw [← hv]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
    have hvc_le_B : v c ≤ B := le_trans hvc_le_b hb
    have hvc_le_k_half : v c ≤ k / 2 := le_trans hvc_le_B hB_le_k_half
    have hvc_le_k : v c ≤ k := le_trans hvc_le_B hB_le_k
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hkvc_ge_half : (k : ℝ) / 2 ≤ ((k - v c : ℕ) : ℝ) := by
      rw [Nat.cast_sub hvc_le_k]
      have h2vc : (v c : ℝ) ≤ (k : ℝ) / 2 := by
        have hnat : 2 * v c ≤ k := by omega
        linarith [show (2 : ℝ) * (v c : ℝ) ≤ (k : ℝ) by exact_mod_cast hnat]
      linarith
    have hkvc_rpow : ((k - v c : ℕ) : ℝ) ^ (-(4 : ℝ) / 5) ≤ ((k : ℝ) / 2) ^ (-(4 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hkvc_ge_half (by norm_num)
    have hrel := (hCh (k - v c) (k - v c) (by omega)
      (by linarith [show (0 : ℝ) ≤ ((k - v c : ℕ) : ℝ) ^ ((1 : ℝ) / 10) by positivity])
      le_rfl).trans (mul_le_mul_of_nonneg_left hkvc_rpow hCh_pos.le)
    obtain ⟨hlo_h, hhi_h⟩ := avoidMatchingCount_rel_bounds hrel
    have hfac_eq := derang_factor_eq_div_factorial hvc_le_k
    have hch_nn : 0 ≤ (k.choose (v c) : ℝ) := Nat.cast_nonneg _
    refine ⟨?_, ?_⟩
    · calc
        (1 - eps_h k) * (((k.factorial : ℝ) * Real.exp (-1)) / ((v c).factorial : ℝ))
            = (k.choose (v c) : ℝ) *
                ((1 - eps_h k) * (((k - v c).factorial : ℝ) * Real.exp (-1))) := by
              have hv_ne : ((v c).factorial : ℝ) ≠ 0 := by positivity
              have hkvc_ne : ((k - v c).factorial : ℝ) ≠ 0 := by positivity
              have hch_eq : (k.choose (v c) : ℝ) =
                  (k.factorial : ℝ) / ((v c).factorial : ℝ) / ((k - v c).factorial : ℝ) := by
                rw [← hfac_eq, mul_div_cancel_right₀ _ hkvc_ne]
              rw [hch_eq]; field_simp [hv_ne, hkvc_ne]
        _ ≤ (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) := by gcongr
    · calc
        (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c)
            ≤ (k.choose (v c) : ℝ) *
                ((1 + eps_h k) * (((k - v c).factorial : ℝ) * Real.exp (-1))) := by gcongr
        _ = (1 + eps_h k) * (((k.factorial : ℝ) * Real.exp (-1)) / ((v c).factorial : ℝ)) := by
              have hv_ne : ((v c).factorial : ℝ) ≠ 0 := by positivity
              have hkvc_ne : ((k - v c).factorial : ℝ) ≠ 0 := by positivity
              have hch_eq : (k.choose (v c) : ℝ) =
                  (k.factorial : ℝ) / ((v c).factorial : ℝ) / ((k - v c).factorial : ℝ) := by
                rw [← hfac_eq, mul_div_cancel_right₀ _ hkvc_ne]
              rw [hch_eq]; field_simp [hv_ne, hkvc_ne]
  have h1m_nn : 0 ≤ 1 - eps_h k := sub_nonneg.mpr heps_h_le1
  have hexp_l : (Real.exp (-1)) ^ ℓ = Real.exp (-(ℓ : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsum_id :
      ∑ v ∈ compSet ℓ b,
          ∏ c : Fin ℓ, (((k.factorial : ℝ) * Real.exp (-1)) / ((v c).factorial : ℝ)) =
        (k.factorial : ℝ) ^ ℓ * Real.exp (-(ℓ : ℝ)) * ((ℓ : ℝ) ^ b / (b.factorial : ℝ)) := by
    rw [sum_compSet_const_div_factorial, mul_pow, hexp_l]
  have hsum_lo :
      (1 - eps_h k) ^ ℓ * ((k.factorial : ℝ) ^ ℓ * Real.exp (-(ℓ : ℝ)) *
          ((ℓ : ℝ) ^ b / (b.factorial : ℝ))) ≤
        ∑ v ∈ compSet ℓ b,
          ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) := by
    rw [← hsum_id, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hm := Finset.prod_mul_distrib (s := Finset.univ)
      (f := fun _ : Fin ℓ ↦ 1 - eps_h k)
      (g := fun c : Fin ℓ ↦ ((k.factorial : ℝ) * Real.exp (-1)) / ((v c).factorial : ℝ))
    have hm_le : ∏ c : Fin ℓ, (1 - eps_h k) * (((k.factorial : ℝ) * Real.exp (-1)) /
          ((v c).factorial : ℝ)) ≤
        ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) :=
      Finset.prod_le_prod₀ (fun c _ ↦ mul_nonneg h1m_nn (by positivity))
        fun c _ ↦ (hfactor v hv c).1
    simpa [hm, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hm_le
  have hsum_hi :
      ∑ v ∈ compSet ℓ b,
          ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) ≤
        (1 + eps_h k) ^ ℓ * ((k.factorial : ℝ) ^ ℓ * Real.exp (-(ℓ : ℝ)) *
          ((ℓ : ℝ) ^ b / (b.factorial : ℝ))) := by
    rw [← hsum_id, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hm := Finset.prod_mul_distrib (s := Finset.univ)
      (f := fun _ : Fin ℓ ↦ 1 + eps_h k)
      (g := fun c : Fin ℓ ↦ ((k.factorial : ℝ) * Real.exp (-1)) / ((v c).factorial : ℝ))
    have hm_le : ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) ≤
        ∏ c : Fin ℓ, (1 + eps_h k) *
          (((k.factorial : ℝ) * Real.exp (-1)) / ((v c).factorial : ℝ)) :=
      Finset.prod_le_prod₀ (fun c _ ↦
        mul_nonneg (Nat.cast_nonneg _) (avoidMatchingCount_nonneg le_rfl))
        fun c _ ↦ (hfactor v hv c).2
    simpa [hm, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hm_le
  have hpow_b : p ^ (2 * k * ℓ - b) = p ^ (2 * k * ℓ) * (1 / p) ^ b :=
    pow_sub_div_eq_mul_inv hp₀ hb_le_2kℓ
  have hexp_comb : Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p)) * Real.exp (-(ℓ : ℝ)) =
      Real.exp ((ℓ : ℝ) * (1 - 2 / p)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsum_nn : 0 ≤ ∑ v ∈ compSet ℓ b,
      ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) :=
    Finset.sum_nonneg fun v _ ↦ Finset.prod_nonneg fun c _ ↦
      mul_nonneg (Nat.cast_nonneg _) (avoidMatchingCount_nonneg le_rfl)
  refine ⟨?_, ?_⟩
  · have hm := mul_le_mul hp_prob_lo hsum_lo (by positivity) (by positivity)
    refine le_trans ?_ hm
    rw [hpow_b]; dsimp only [δ_lo]; rw [div_pow, div_pow, one_pow, ← hexp_comb]; ring_nf; rfl
  · have hm := mul_le_mul hp_prob_hi hsum_hi hsum_nn (by positivity)
    refine hm.trans_eq ?_
    rw [hpow_b]; dsimp only [δ_hi]; rw [div_pow, div_pow, one_pow]
    rw [← hexp_comb]; ring

/-- Convergence `E[X^2] / E[X]^2 → 1` as `k → ∞` for the random subgraph `G_{k, ℓ}(edgeCount p k ℓ)`
when `2 ≤ ℓ` and `0 < p < 1`. -/
theorem unifExpect_derangementRV_sq_div_sq_tendsto {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    Filter.Tendsto
      (fun k ↦ unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (derangementRV k ℓ E) ^ 2) /
        (unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ)) ^ 2)
      Filter.atTop (nhds 1) := by
  obtain ⟨δ_lo, δ_hi, hδ_lo, hδ_hi, hfactors⟩ := derang_asymp_factor_bounds hℓ hp₀ hp₁
  let B : ℕ → ℕ := fun k ↦ Nat.floor (((k : ℝ) ^ ((1 : ℝ) / 10)) / 4)
  let Q : ℕ → ℝ := fun k ↦ ∑ b ∈ Finset.range (B k + 1), ((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ)
  let E_lp : ℝ := Real.exp ((ℓ : ℝ) / p)
  have hQ_tend : Filter.Tendsto Q Filter.atTop (nhds E_lp) :=
    tendsto_sum_exp_of_tendsto tendsto_floor_tenth_div_four_atTop
  have hE_pos : 0 < E_lp := Real.exp_pos _
  let lo : ℕ → ℝ := fun k ↦ δ_lo k * (Q k / E_lp)
  let hi : ℕ → ℝ := fun k ↦
    δ_hi k * (Q k / E_lp) + Real.exp (-((ℓ : ℝ) * (1 - 1 / p))) * (E_lp - Q k)
  have hlo_tend : Filter.Tendsto lo Filter.atTop (nhds 1) := by
    have hq : Filter.Tendsto (fun k ↦ Q k / E_lp) Filter.atTop (nhds 1) := by
      simpa [div_self hE_pos.ne'] using hQ_tend.div_const E_lp
    simpa [lo] using hδ_lo.mul hq
  have hhi_tend : Filter.Tendsto hi Filter.atTop (nhds 1) := by
    have hq : Filter.Tendsto (fun k ↦ Q k / E_lp) Filter.atTop (nhds 1) := by
      simpa [div_self hE_pos.ne'] using hQ_tend.div_const E_lp
    have ht : Filter.Tendsto (fun k ↦ Real.exp (-((ℓ : ℝ) * (1 - 1 / p))) * (E_lp - Q k))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_const_nhds (x := E_lp)).sub hQ_tend)
    simpa [hi] using (hδ_hi.mul hq).add ht
  have hbounds :
      ∀ᶠ k : ℕ in Filter.atTop,
        lo k ≤ unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (derangementRV k ℓ E) ^ 2) /
          (firstMomentScale p k ℓ) ^ 2 ∧
        unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (derangementRV k ℓ E) ^ 2) /
          (firstMomentScale p k ℓ) ^ 2 ≤ hi k := by
    filter_upwards [eventually_le_edgeCount hp₀ ℓ 2, Filter.eventually_ge_atTop 1, hfactors]
      with k hm hk1 ⟨hBkℓ, hsmall⟩
    have hm' : 2 * k * ℓ ≤ edgeCount p k ℓ := by simpa [mul_assoc] using hm
    rw [unifExpect_derangementRV_sq_eq_decomp hℓ hm']
    let S := Real.exp ((ℓ : ℝ) * (1 - 2 / p))
    let term : ℕ → ℝ := fun b ↦
      (((k ^ 2 * ℓ - (2 * k * ℓ - b)).choose (edgeCount p k ℓ - (2 * k * ℓ - b)) : ℝ) /
          ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) *
        ∑ v ∈ compSet ℓ b,
          ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c)
    have hsplit : ∑ b ∈ Finset.range (k * ℓ + 1), term b =
        (∑ b ∈ Finset.range (B k + 1), term b) +
          ∑ b ∈ Finset.Ico (B k + 1) (k * ℓ + 1), term b :=
      (Finset.sum_range_add_sum_Ico term (Nat.succ_le_succ hBkℓ)).symm
    have hscale_sq : (firstMomentScale p k ℓ) ^ 2 =
        (k.factorial : ℝ) ^ (2 * ℓ) * p ^ (2 * k * ℓ) * Real.exp ((ℓ : ℝ) * (1 - 1 / p)) := by
      rw [firstMomentScale_def]
      have hexp2 : (Real.exp ((ℓ : ℝ) / 2 * (1 - 1 / p))) ^ 2 =
          Real.exp ((ℓ : ℝ) * (1 - 1 / p)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      calc
        ((k.factorial : ℝ) ^ ℓ * p ^ (k * ℓ) * Real.exp ((ℓ : ℝ) / 2 * (1 - 1 / p))) ^ 2
            = ((k.factorial : ℝ) ^ ℓ) ^ 2 * (p ^ (k * ℓ)) ^ 2 *
                (Real.exp ((ℓ : ℝ) / 2 * (1 - 1 / p))) ^ 2 := by ring
        _ = (k.factorial : ℝ) ^ (2 * ℓ) * p ^ (2 * k * ℓ) * Real.exp ((ℓ : ℝ) * (1 - 1 / p)) := by
              rw [← pow_mul, ← pow_mul, hexp2, mul_comm ℓ 2, mul_comm (k * ℓ) 2, mul_assoc 2 k ℓ]
    have hscale_pos : 0 < (firstMomentScale p k ℓ) ^ 2 :=
      sq_pos_of_pos (firstMomentScale_pos hp₀ k ℓ)
    have hS_mul_E : S * E_lp = Real.exp ((ℓ : ℝ) * (1 - 1 / p)) := by
      dsimp [S, E_lp]; rw [← Real.exp_add]; congr 1; ring
    have hfac2 : (k.factorial : ℝ) ^ (2 * ℓ) = (k.factorial : ℝ) ^ ℓ * (k.factorial : ℝ) ^ ℓ := by
      rw [← pow_add, two_mul]
    have hhead_lo : δ_lo k * (Q k / E_lp) * (firstMomentScale p k ℓ) ^ 2 ≤
        (k.factorial : ℝ) ^ ℓ * ∑ b ∈ Finset.range (B k + 1), term b := by
      have hsum_lo := Finset.sum_le_sum fun b hb ↦
        (hsmall b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))).1
      rw [← Finset.mul_sum] at hsum_lo
      have hmul := mul_le_mul_of_nonneg_left hsum_lo (by positivity : 0 ≤ (k.factorial : ℝ) ^ ℓ)
      refine le_trans ?_ hmul
      have hsum_Q : ∑ b ∈ Finset.range (B k + 1),
          (k.factorial : ℝ) ^ ℓ * p ^ (2 * k * ℓ) * S * (((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ)) =
          (k.factorial : ℝ) ^ ℓ * p ^ (2 * k * ℓ) * S * Q k := by
        rw [← Finset.mul_sum]
      rw [hsum_Q, hscale_sq, ← hS_mul_E, hfac2]
      field_simp [hE_pos.ne']
      ring_nf; rfl
    have hhead_hi : (k.factorial : ℝ) ^ ℓ * ∑ b ∈ Finset.range (B k + 1), term b ≤
        δ_hi k * (Q k / E_lp) * (firstMomentScale p k ℓ) ^ 2 := by
      have hsum_hi := Finset.sum_le_sum fun b hb ↦
        (hsmall b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))).2
      rw [← Finset.mul_sum] at hsum_hi
      have hmul := mul_le_mul_of_nonneg_left hsum_hi (by positivity : 0 ≤ (k.factorial : ℝ) ^ ℓ)
      refine hmul.trans_eq ?_
      have hsum_Q : ∑ b ∈ Finset.range (B k + 1),
          (k.factorial : ℝ) ^ ℓ * p ^ (2 * k * ℓ) * S * (((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ)) =
          (k.factorial : ℝ) ^ ℓ * p ^ (2 * k * ℓ) * S * Q k := by
        rw [← Finset.mul_sum]
      rw [hsum_Q, hscale_sq, ← hS_mul_E, hfac2]
      field_simp [hE_pos.ne']
    have htail_nn : 0 ≤ (k.factorial : ℝ) ^ ℓ * ∑ b ∈ Finset.Ico (B k + 1) (k * ℓ + 1), term b :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ ↦ Finset.prod_nonneg fun c _ ↦
          mul_nonneg (Nat.cast_nonneg _) (avoidMatchingCount_nonneg le_rfl)))
    have htail_hi : (k.factorial : ℝ) ^ ℓ * ∑ b ∈ Finset.Ico (B k + 1) (k * ℓ + 1), term b ≤
        Real.exp (-((ℓ : ℝ) * (1 - 1 / p))) * (E_lp - Q k) * (firstMomentScale p k ℓ) ^ 2 := by
      have hterm_tail : ∀ b ∈ Finset.Ico (B k + 1) (k * ℓ + 1),
          term b ≤ (k.factorial : ℝ) ^ ℓ * p ^ (2 * k * ℓ) *
            (((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ)) := by
        intro b _
        have hx_le : 2 * k * ℓ - b ≤ edgeCount p k ℓ := (Nat.sub_le _ _).trans hm'
        have hprob := choose_edgeCount_sub_div_choose_le_pow hp₀.le hp₁.le hk1
          (by omega : 0 < ℓ) hx_le
        have hpow_le := pow_sub_div_two_k_ell_le hp₀ hp₁ (k := k) (ℓ := ℓ) (x := b)
        have hpow' : p ^ (2 * k * ℓ - b) ≤ p ^ (2 * k * ℓ) * (1 / p) ^ b :=
          (div_le_iff₀ (pow_pos hp₀ _)).mp hpow_le |>.trans_eq (mul_comm _ _)
        have hsum_nn' : 0 ≤ ∑ v ∈ compSet ℓ b,
            ∏ c : Fin ℓ, (k.choose (v c) : ℝ) * avoidMatchingCount (k - v c) (k - v c) :=
          Finset.sum_nonneg fun v _ ↦ Finset.prod_nonneg fun c _ ↦
            mul_nonneg (Nat.cast_nonneg _) (avoidMatchingCount_nonneg le_rfl)
        calc
          term b ≤ (p ^ (2 * k * ℓ) * (1 / p) ^ b) *
              ((k.factorial : ℝ) ^ ℓ * ((ℓ : ℝ) ^ b / (b.factorial : ℝ))) :=
            mul_le_mul (hprob.trans hpow') derang_inner_sum_le hsum_nn' (by positivity)
          _ = (k.factorial : ℝ) ^ ℓ * p ^ (2 * k * ℓ) *
                (((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ)) := by
            rw [div_pow, one_pow]; ring
      have hsum_tail_le : ∑ b ∈ Finset.Ico (B k + 1) (k * ℓ + 1), term b ≤
          (k.factorial : ℝ) ^ ℓ * p ^ (2 * k * ℓ) *
            ∑ b ∈ Finset.Ico (B k + 1) (k * ℓ + 1), ((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_tail
      have htail_exp_le :
          ∑ b ∈ Finset.Ico (B k + 1) (k * ℓ + 1), ((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ) ≤
            E_lp - Q k := by
        have hadd : Q k + ∑ b ∈ Finset.Ico (B k + 1) (k * ℓ + 1),
            ((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ) =
            ∑ b ∈ Finset.range (k * ℓ + 1), ((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ) :=
          Finset.sum_range_add_sum_Ico (fun b ↦ ((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ))
            (Nat.succ_le_succ hBkℓ)
        linarith [Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (ℓ : ℝ) / p) (k * ℓ + 1)]
      have h1 : (k.factorial : ℝ) ^ ℓ * ∑ b ∈ Finset.Ico (B k + 1) (k * ℓ + 1), term b ≤
          (k.factorial : ℝ) ^ ℓ * ((k.factorial : ℝ) ^ ℓ * p ^ (2 * k * ℓ) * (E_lp - Q k)) :=
        mul_le_mul_of_nonneg_left
          (hsum_tail_le.trans (mul_le_mul_of_nonneg_left htail_exp_le (by positivity)))
          (by positivity)
      refine h1.trans_eq ?_
      rw [hscale_sq, hfac2]
      have hexp_inv :
          Real.exp (-((ℓ : ℝ) * (1 - 1 / p))) * Real.exp ((ℓ : ℝ) * (1 - 1 / p)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        (k.factorial : ℝ) ^ ℓ * ((k.factorial : ℝ) ^ ℓ * p ^ (2 * k * ℓ) * (E_lp - Q k))
            = (E_lp - Q k) * ((k.factorial : ℝ) ^ ℓ * (k.factorial : ℝ) ^ ℓ * p ^ (2 * k * ℓ)) *
                (Real.exp (-((ℓ : ℝ) * (1 - 1 / p))) * Real.exp ((ℓ : ℝ) * (1 - 1 / p))) := by
              rw [hexp_inv]; ring
        _ = Real.exp (-((ℓ : ℝ) * (1 - 1 / p))) * (E_lp - Q k) *
              ((k.factorial : ℝ) ^ ℓ * (k.factorial : ℝ) ^ ℓ * p ^ (2 * k * ℓ) *
                Real.exp ((ℓ : ℝ) * (1 - 1 / p))) := by ring
    rw [hsplit, mul_add]
    exact ⟨(le_div_iff₀ hscale_pos).mpr (by linarith),
      (div_le_iff₀ hscale_pos).mpr (by dsimp only [hi]; linarith)⟩
  have hsq_scale :
      Filter.Tendsto
        (fun k ↦ unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (derangementRV k ℓ E) ^ 2) /
          (firstMomentScale p k ℓ) ^ 2)
        Filter.atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend
      (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)
  have hX_sq :
      Filter.Tendsto
        (fun k ↦
          (unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) / firstMomentScale p k ℓ) ^ 2)
        Filter.atTop (nhds 1) := by
    simpa using (unifExpect_derangementRV_tendsto hℓ hp₀ hp₁).pow 2
  have hdiv : Filter.Tendsto
      (fun k ↦ (unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (derangementRV k ℓ E) ^ 2) /
          (firstMomentScale p k ℓ) ^ 2) /
        (unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ) / firstMomentScale p k ℓ) ^ 2)
      Filter.atTop (nhds 1) := by
    have hq := hsq_scale.div hX_sq one_ne_zero
    rw [div_one] at hq
    exact hq
  refine hdiv.congr fun k ↦ ?_
  rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 (firstMomentScale_pos hp₀ k ℓ).ne')]

/-- For `2 ≤ ℓ`, `0 < p < 1`, and any `δ > 0`, eventually
`E[X^2] / E[X]^2 < 1 + δ^2 / 2` in `G_{k, ℓ}(edgeCount p k ℓ)`. -/
theorem eventually_unifExpect_derangementRV_sq_lt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in Filter.atTop,
      unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (derangementRV k ℓ E) ^ 2) /
          (unifExpect k ℓ (edgeCount p k ℓ) (derangementRV k ℓ)) ^ 2 <
        1 + δ ^ 2 / 2 :=
  (unifExpect_derangementRV_sq_div_sq_tendsto hℓ hp₀ hp₁).eventually
    (Iio_mem_nhds (by linarith [sq_pos_of_pos hδ]))

end DerangementSecondMomentAsymp

end Papers.arxiv_2101_02995
