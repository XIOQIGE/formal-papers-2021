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
public import Papers.arxiv_2101_02995.SecondMomentDerang

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Moment Asymptotics for Permutations in $G_{k,\ell}(m)$

Asymptotic concentration estimate $\mathbb{E}[Y^2] \sim \mathbb{E}[Y]^2$ and the product
asymptotic bound for matching-avoidance counts in the uniform $m$-arc random subgraph
$G_{k,\ell}(m)$ of the directed cycle blow-up $D_{k,\ell}$ with $m = \lfloor p k^2 \ell \rfloor$,
$0 < p < 1$, and fixed $\ell \ge 2$. Re-exports the derangement second-moment asymptotics from
`Papers.«arxiv-2101.02995».SecondMomentDerang`.

## Main declarations

- `perm_prod_avoidMatchingCount_le`: asymptotic upper bound (`\label{eqn:prodest1}`) on the
  $\ell$-fold product of binomial and matching-avoidance counts for small $i, j, v_c$.
- `eventually_unifExpect_permRV_sq_div_scale_sq_le`: eventual upper bound
  $\mathbb{E}[Y^2] \le (1 + \varepsilon) (\mathrm{firstMomentScale}\ p\ k\ \ell \cdot
  f_\ell(1/p))^2$.
- `eventually_unifExpect_permRV_sq_lt`: eventual bound
  $\mathbb{E}[Y^2] / \mathbb{E}[Y]^2 < 1 + \delta^2 / 2$ for every $\delta > 0$.
- `unifExpect_permRV_sq_div_sq_tendsto`: convergence
  $\mathbb{E}[Y^2] / \mathbb{E}[Y]^2 \to 1$ as $k \to \infty$.

## Source correspondence

- `01_05_21.tex` (`arXiv:2101.02995v1`, Section 2.2.3,
  lines 464–504):
  - `\label{eqn:prodest1}` (lines 475–476): `perm_prod_avoidMatchingCount_le`.
  - Second moment of permutations $\mathbb{E}[Y^2] \sim \mathbb{E}[Y]^2$ (lines 464–504):
    `eventually_unifExpect_permRV_sq_div_scale_sq_le`, `eventually_unifExpect_permRV_sq_lt`,
    `unifExpect_permRV_sq_div_sq_tendsto`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_02995

section PermSecondMomentAsymp

private lemma perm_factor_le_div_factorial (k i j vc : ℕ) :
    ((k - i).choose vc : ℝ) * ((k - vc).choose j : ℝ) * ((k - j - vc).factorial : ℝ) ≤
      (k.factorial : ℝ) / ((j.factorial : ℝ) * (vc.factorial : ℝ)) := by
  by_cases hvc : k < vc
  · have hch : (k - i).choose vc = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hch, Nat.cast_zero, zero_mul, zero_mul]
    positivity
  · by_cases hjvc : j + vc ≤ k
    · have h1 : (k - i).choose vc * vc.factorial = (k - i).descFactorial vc := by
        rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose (k - i) vc).symm
      have hdesc_le : (k - i).descFactorial vc ≤ k.descFactorial vc := by
        rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
        exact Finset.prod_le_prod fun t _ ↦ Nat.sub_le_sub_right (Nat.sub_le k i) t
      have h2 : (k - vc).choose j * j.factorial * (k - j - vc).factorial = (k - vc).factorial := by
        rw [show k - j - vc = k - vc - j by omega]
        exact Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ k - vc)
      have hnat : ((k - i).choose vc * (k - vc).choose j * (k - j - vc).factorial) *
          (j.factorial * vc.factorial) ≤ k.factorial := by
        calc
          ((k - i).choose vc * (k - vc).choose j * (k - j - vc).factorial) *
              (j.factorial * vc.factorial)
              = ((k - i).choose vc * vc.factorial) *
                  ((k - vc).choose j * j.factorial * (k - j - vc).factorial) := by ring
          _ = (k - i).descFactorial vc * (k - vc).factorial := by rw [h1, h2]
          _ ≤ k.descFactorial vc * (k - vc).factorial := Nat.mul_le_mul_right _ hdesc_le
          _ = k.factorial := by rw [mul_comm]; exact Nat.factorial_mul_descFactorial (by omega)
      exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hnat)
    · have hch : (k - vc).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch, Nat.cast_zero, mul_zero, zero_mul]
      positivity

private lemma one_add_pow_le_one_add_two_pow_sub_one_mul {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    ∀ n : ℕ, (1 + x) ^ n ≤ 1 + ((2 : ℝ) ^ n - 1) * x
  | 0 => by norm_num
  | n + 1 => by
    have ih := one_add_pow_le_one_add_two_pow_sub_one_mul hx₀ hx₁ n
    have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hx_sq : x ^ 2 ≤ x := by nlinarith
    calc
      (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := pow_succ _ _
      _ ≤ (1 + ((2 : ℝ) ^ n - 1) * x) * (1 + x) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + (2 : ℝ) ^ n * x + ((2 : ℝ) ^ n - 1) * x ^ 2 := by ring
      _ ≤ 1 + (2 : ℝ) ^ n * x + ((2 : ℝ) ^ n - 1) * x := by gcongr
      _ = 1 + ((2 : ℝ) ^ (n + 1) - 1) * x := by rw [pow_succ]; ring

/-- Asymptotic upper bound on the `ℓ`-fold product of binomial and matching-avoidance counts
appearing in the second moment of permutations when `i`, `j`, and every `v c` are at most
`k^(1/10) / 4`. -/
theorem perm_prod_avoidMatchingCount_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ (C : ℝ) (k₀ : ℕ), 0 < C ∧ 1 ≤ k₀ ∧
      ∀ (k i j : ℕ) (v : Fin ℓ → ℕ), k₀ ≤ k →
        (i : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 10) / 4 →
        (j : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 10) / 4 →
        (∀ c : Fin ℓ, (v c : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 10) / 4) →
        ∏ c : Fin ℓ,
            ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
              avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) ≤
          (1 + C * (k : ℝ) ^ (-(4 : ℝ) / 5)) *
            ((k.factorial : ℝ) / (Real.exp 1 * (j.factorial : ℝ))) ^ ℓ *
            ∏ c : Fin ℓ, (1 / ((v c).factorial : ℝ)) := by
  obtain ⟨Ch, a₀, hCh_pos, hCh⟩ := avoidMatchingCount_asymp
  let D : ℝ := Ch * (2 : ℝ) ^ ((4 : ℝ) / 5)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have h2l_gt : (1 : ℝ) < (2 : ℝ) ^ ℓ := one_lt_pow₀ (by norm_num) (by omega)
  let C : ℝ := ((2 : ℝ) ^ ℓ - 1) * D
  have hC_pos : 0 < C := mul_pos (sub_pos.mpr h2l_gt) hD_pos
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      1 ≤ k ∧ 2 * a₀ ≤ k ∧
      (k : ℝ) ^ ((1 : ℝ) / 10) ≤ (k : ℝ) / 2 ∧
      (k : ℝ) ^ ((1 : ℝ) / 10) / 2 ≤ ((k : ℝ) / 2) ^ ((1 : ℝ) / 10) ∧
      Ch * ((k : ℝ) / 2) ^ (-(4 : ℝ) / 5) ≤ 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_ge_atTop (2 * a₀),
      rpow_tenth_le_half_self, half_rpow_tenth_le,
      (asymp_eps_h_tendsto Ch).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))] with
      k hk1 hk2a hhalf htenth hle1
    exact ⟨hk1, hk2a, hhalf, htenth, hle1⟩
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨C, max k₀ 1, hC_pos, le_max_right _ _, fun k i j v hk hi hj hv ↦ ?_⟩
  obtain ⟨hk1, hk2a, hk_half, hk_tenth_half, heps_le1⟩ := hk₀ k (le_trans (le_max_left _ _) hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have h2_neg : (2 : ℝ) ^ (-(4 : ℝ) / 5) = ((2 : ℝ) ^ ((4 : ℝ) / 5))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hdiv_rpow : ((k : ℝ) / 2) ^ (-(4 : ℝ) / 5) =
      (2 : ℝ) ^ ((4 : ℝ) / 5) * (k : ℝ) ^ (-(4 : ℝ) / 5) := by
    rw [Real.div_rpow hk_pos.le (by norm_num : (0 : ℝ) ≤ 2), h2_neg, div_inv_eq_mul, mul_comm]
  have heps_eq : Ch * ((k : ℝ) / 2) ^ (-(4 : ℝ) / 5) = D * (k : ℝ) ^ (-(4 : ℝ) / 5) := by
    dsimp [D]; rw [hdiv_rpow]; ring
  have h8i : 8 * i ≤ k := by exact_mod_cast (by linarith : (8 : ℝ) * (i : ℝ) ≤ (k : ℝ))
  have h8j : 8 * j ≤ k := by exact_mod_cast (by linarith : (8 : ℝ) * (j : ℝ) ≤ (k : ℝ))
  have hfactor : ∀ c : Fin ℓ,
      ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
          avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) ≤
        (1 + D * (k : ℝ) ^ (-(4 : ℝ) / 5)) *
          (((k.factorial : ℝ) / (Real.exp 1 * (j.factorial : ℝ))) *
            (1 / ((v c).factorial : ℝ))) := by
    intro c
    have hvc := hv c
    have h8vc : 8 * v c ≤ k := by exact_mod_cast (by linarith : (8 : ℝ) * (v c : ℝ) ≤ (k : ℝ))
    let a := k - j - v c
    let b' := k - i - v c - 2 * j
    have ha_real_ge : (k : ℝ) / 2 ≤ (a : ℝ) := by
      have : k ≤ 2 * a := by dsimp [a]; omega
      linarith [show (k : ℝ) ≤ 2 * (a : ℝ) by exact_mod_cast this]
    have hdiff_le : (a : ℝ) - (b' : ℝ) ≤ (a : ℝ) ^ ((1 : ℝ) / 10) := by
      have ha_sub_b' : a - b' ≤ i + j := by dsimp [a, b']; omega
      have ha_rpow : ((k : ℝ) / 2) ^ ((1 : ℝ) / 10) ≤ (a : ℝ) ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow (by positivity) ha_real_ge (by norm_num)
      have hb'a : b' ≤ a := by dsimp [a, b']; omega
      have hsub_real : (a : ℝ) - (b' : ℝ) = ((a - b' : ℕ) : ℝ) := (Nat.cast_sub hb'a).symm
      have hle_ij : ((a - b' : ℕ) : ℝ) ≤ (i : ℝ) + (j : ℝ) := by exact_mod_cast ha_sub_b'
      linarith
    have hpow_le : (a : ℝ) ^ (-(4 : ℝ) / 5) ≤ ((k : ℝ) / 2) ^ (-(4 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) ha_real_ge (by norm_num)
    have hrel := (hCh a b' (by dsimp [a]; omega) (by linarith) (by dsimp [a, b']; omega)).trans
      (mul_le_mul_of_nonneg_left hpow_le hCh_pos.le)
    rw [heps_eq] at hrel
    have hhi_h := (avoidMatchingCount_rel_bounds hrel).2
    have hfac_le := perm_factor_le_div_factorial k i j (v c)
    have h1p_nn : 0 ≤ 1 + D * (k : ℝ) ^ (-(4 : ℝ) / 5) := by positivity
    calc
      ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) * avoidMatchingCount a b'
          ≤ ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
              ((1 + D * (k : ℝ) ^ (-(4 : ℝ) / 5)) * ((a.factorial : ℝ) * Real.exp (-1))) := by
            gcongr
      _ = (1 + D * (k : ℝ) ^ (-(4 : ℝ) / 5)) *
            ((((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) * (a.factorial : ℝ)) *
              Real.exp (-1)) := by ring
      _ ≤ (1 + D * (k : ℝ) ^ (-(4 : ℝ) / 5)) *
            (((k.factorial : ℝ) / ((j.factorial : ℝ) * ((v c).factorial : ℝ))) *
              Real.exp (-1)) := by gcongr
      _ = (1 + D * (k : ℝ) ^ (-(4 : ℝ) / 5)) *
            (((k.factorial : ℝ) / (Real.exp 1 * (j.factorial : ℝ))) *
              (1 / ((v c).factorial : ℝ))) := by
            rw [Real.exp_neg]; ring
  have hprod_le :
      ∏ c : Fin ℓ,
          ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
            avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) ≤
        ∏ c : Fin ℓ,
          (1 + D * (k : ℝ) ^ (-(4 : ℝ) / 5)) *
            (((k.factorial : ℝ) / (Real.exp 1 * (j.factorial : ℝ))) *
              (1 / ((v c).factorial : ℝ))) :=
    Finset.prod_le_prod₀
      (fun c _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (avoidMatchingCount_nonneg (by omega)))
      fun c _ ↦ hfactor c
  have hprod_eq :
      ∏ c : Fin ℓ,
          (1 + D * (k : ℝ) ^ (-(4 : ℝ) / 5)) *
            (((k.factorial : ℝ) / (Real.exp 1 * (j.factorial : ℝ))) *
              (1 / ((v c).factorial : ℝ))) =
        (1 + D * (k : ℝ) ^ (-(4 : ℝ) / 5)) ^ ℓ *
          ((k.factorial : ℝ) / (Real.exp 1 * (j.factorial : ℝ))) ^ ℓ *
          ∏ c : Fin ℓ, (1 / ((v c).factorial : ℝ)) := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hpow_bd :
      (1 + D * (k : ℝ) ^ (-(4 : ℝ) / 5)) ^ ℓ ≤ 1 + C * (k : ℝ) ^ (-(4 : ℝ) / 5) := by
    simpa [C, mul_assoc] using
      one_add_pow_le_one_add_two_pow_sub_one_mul (by positivity) (heps_eq ▸ heps_le1) ℓ
  calc
    ∏ c : Fin ℓ,
        ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
          avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j)
        ≤ (1 + D * (k : ℝ) ^ (-(4 : ℝ) / 5)) ^ ℓ *
            ((k.factorial : ℝ) / (Real.exp 1 * (j.factorial : ℝ))) ^ ℓ *
            ∏ c : Fin ℓ, (1 / ((v c).factorial : ℝ)) := hprod_le.trans_eq hprod_eq
    _ ≤ (1 + C * (k : ℝ) ^ (-(4 : ℝ) / 5)) *
          ((k.factorial : ℝ) / (Real.exp 1 * (j.factorial : ℝ))) ^ ℓ *
          ∏ c : Fin ℓ, (1 / ((v c).factorial : ℝ)) := by gcongr

private lemma perm_inner_sum_le (k i j b ℓ : ℕ) :
    ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ,
        ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
          avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) ≤
      ((k.factorial : ℝ) / (j.factorial : ℝ)) ^ ℓ * ((ℓ : ℝ) ^ b / (b.factorial : ℝ)) := by
  calc
    ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ,
        ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
          avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j)
        ≤ ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ,
            ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
              ((k - j - v c).factorial : ℝ) := by
          refine Finset.sum_le_sum fun v _ ↦ Finset.prod_le_prod₀ (fun c _ ↦
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              (avoidMatchingCount_nonneg (by omega))) fun c _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (avoidMatchingCount_le_factorial (by omega))
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ,
            (((k.factorial : ℝ) / (j.factorial : ℝ)) / ((v c).factorial : ℝ)) := by
          refine Finset.sum_le_sum fun v _ ↦ Finset.prod_le_prod₀ (fun c _ ↦ by positivity)
            fun c _ ↦ ?_
          exact (perm_factor_le_div_factorial k i j (v c)).trans_eq (by rw [div_div, mul_comm])
    _ = ((k.factorial : ℝ) / (j.factorial : ℝ)) ^ ℓ * ((ℓ : ℝ) ^ b / (b.factorial : ℝ)) :=
          sum_compSet_const_div_factorial ℓ b ((k.factorial : ℝ) / (j.factorial : ℝ))

private lemma perm_small_term_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∃ δ_hi : ℕ → ℝ,
      Filter.Tendsto δ_hi Filter.atTop (nhds 1) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        let B : ℕ := Nat.floor (((k : ℝ) ^ ((1 : ℝ) / 10)) / 4)
        B ≤ k ∧ B ≤ k * ℓ ∧
        ∀ i ≤ B, ∀ j ≤ B, ∀ b ≤ B,
          (((k ^ 2 * ℓ - (2 * k * ℓ - (i + j) * ℓ - b)).choose
              (edgeCount p k ℓ - (2 * k * ℓ - (i + j) * ℓ - b)) : ℝ) /
            ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) *
            (((k.factorial : ℝ) / (i.factorial : ℝ)) ^ ℓ) *
            ∑ v ∈ compSet ℓ b,
              ∏ c : Fin ℓ,
                ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
                  avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) ≤
            δ_hi k *
              ((k.factorial : ℝ) ^ (2 * ℓ) * p ^ (2 * k * ℓ) * Real.exp ((ℓ : ℝ) * (1 - 2 / p)) *
                ((1 / p) ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ) *
                ((1 / p) ^ (j * ℓ) / (j.factorial : ℝ) ^ ℓ) *
                (((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ))) := by
  obtain ⟨C_prod, k₀_prod, _, _, hprod_le⟩ := perm_prod_avoidMatchingCount_le hℓ
  obtain ⟨Ce, k₀, _, hk₀, happrox⟩ :=
    choose_edgeCount_sub_div_choose_approx hp₀ hp₁.le (by omega : 1 ≤ ℓ) 2
  let eps_e : ℕ → ℝ := fun k ↦
    2 * (2 * (ℓ : ℝ) + 1) * (1 / p - 1) * ((k : ℝ) ^ ((1 : ℝ) / 10) / (k : ℝ)) + Ce / (k : ℝ)
  let eps_p : ℕ → ℝ := fun k ↦ C_prod * (k : ℝ) ^ (-(4 : ℝ) / 5)
  have heps_e_tend : Filter.Tendsto eps_e Filter.atTop (nhds 0) := asymp_eps_e_tendsto ℓ Ce
  have heps_p_tend : Filter.Tendsto eps_p Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(4 / 5 : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-(4 : ℝ) / 5)) Filter.atTop (nhds 0) := by
      simpa [neg_div, Function.comp_def] using h0.comp tendsto_natCast_atTop_atTop
    simpa [eps_p] using tendsto_const_nhds.mul h1
  let δ_hi : ℕ → ℝ := fun k ↦ Real.exp (eps_e k) * (1 + eps_p k)
  have hδ_hi_tend : Filter.Tendsto δ_hi Filter.atTop (nhds 1) := by
    have h1 := tendsto_exp_pos_mul_one_add_pow 1 heps_e_tend heps_p_tend
    simpa only [δ_hi, pow_one] using h1
  refine ⟨δ_hi, hδ_hi_tend, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, Filter.eventually_ge_atTop k₀_prod,
    rpow_tenth_le_half_self] with k hk_k0 hk_prod hk_half
  have hk1 : 1 ≤ k := le_trans hk₀ hk_k0
  let B : ℕ := Nat.floor (((k : ℝ) ^ ((1 : ℝ) / 10)) / 4)
  have hB_le_rpow : (B : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 10) / 4 := Nat.floor_le (by positivity)
  have h8B_le_k : 8 * B ≤ k := by
    exact_mod_cast (by linarith : (8 : ℝ) * (B : ℝ) ≤ (k : ℝ))
  have hB_le_k : B ≤ k := by omega
  have hB_le_kℓ : B ≤ k * ℓ := le_trans hB_le_k (Nat.le_mul_of_pos_right k (by omega))
  refine ⟨hB_le_k, hB_le_kℓ, fun i hi j hj b hb ↦ ?_⟩
  have hsub_le_2kℓ : (i + j) * ℓ + b ≤ 2 * k * ℓ := by
    have hijb : i + j + b ≤ k := by omega
    calc
      (i + j) * ℓ + b ≤ (i + j) * ℓ + b * ℓ :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right b (by omega)) _
      _ ≤ (i + j + b) * ℓ := by nlinarith
      _ ≤ k * ℓ := Nat.mul_le_mul_right ℓ hijb
      _ ≤ 2 * k * ℓ := by nlinarith
  have hx_eq : 2 * k * ℓ - (i + j) * ℓ - b = 2 * k * ℓ - ((i + j) * ℓ + b) := by omega
  have hx_le_2kℓ : 2 * k * ℓ - (i + j) * ℓ - b ≤ 2 * k * ℓ :=
    (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  obtain ⟨Δ, hΔ_abs, hΔ_eq⟩ := happrox k hk_k0 (2 * k * ℓ - (i + j) * ℓ - b) hx_le_2kℓ
  have hx_rpow : (((i + j) * ℓ + b : ℕ) : ℝ) ≤ (2 * (ℓ : ℝ) + 1) * (k : ℝ) ^ ((1 : ℝ) / 10) := by
    have hi_r : (i : ℝ) ≤ (B : ℝ) := by exact_mod_cast hi
    have hj_r : (j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hj
    have hb_r : (b : ℝ) ≤ (B : ℝ) := by exact_mod_cast hb
    push_cast
    nlinarith [show 0 ≤ (k : ℝ) ^ ((1 : ℝ) / 10) by positivity,
      show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
  have hexp_diff := tenth_sub_sq_exponent_bound (by omega : 1 ≤ ℓ) hk1 hp₀ hp₁ hx_rpow hsub_le_2kℓ
  rw [← hx_eq] at hexp_diff
  have hδ_le :
      ((2 * k * ℓ - (i + j) * ℓ - b : ℕ) : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ ≤
        2 * (ℓ : ℝ) * (1 - 1 / p) + eps_e k := by
    dsimp only [eps_e]; linarith [(abs_le.mp hexp_diff).2, (abs_le.mp hΔ_abs).2]
  have hprob_hi :
      (((k ^ 2 * ℓ - (2 * k * ℓ - (i + j) * ℓ - b)).choose
          (edgeCount p k ℓ - (2 * k * ℓ - (i + j) * ℓ - b)) : ℝ) /
          ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) ≤
        Real.exp (eps_e k) *
          (p ^ (2 * k * ℓ - (i + j) * ℓ - b) * Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p))) := by
    rw [hΔ_eq]
    have hexp_le :
        Real.exp (((2 * k * ℓ - (i + j) * ℓ - b : ℕ) : ℝ) ^ 2 /
            (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ) ≤
          Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p)) * Real.exp (eps_e k) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hδ_le
    calc
      p ^ (2 * k * ℓ - (i + j) * ℓ - b) *
          Real.exp (((2 * k * ℓ - (i + j) * ℓ - b : ℕ) : ℝ) ^ 2 /
            (2 * (k : ℝ) ^ 2 * (ℓ : ℝ)) * (1 - 1 / p) + Δ)
          ≤ p ^ (2 * k * ℓ - (i + j) * ℓ - b) *
              (Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p)) * Real.exp (eps_e k)) := by gcongr
      _ = Real.exp (eps_e k) *
            (p ^ (2 * k * ℓ - (i + j) * ℓ - b) * Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p))) := by ring
  have hi_rpow : (i : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 10) / 4 :=
    (show (i : ℝ) ≤ (B : ℝ) by exact_mod_cast hi).trans hB_le_rpow
  have hj_rpow : (j : ℝ) ≤ (k : ℝ) ^ ((1 : ℝ) / 10) / 4 :=
    (show (j : ℝ) ≤ (B : ℝ) by exact_mod_cast hj).trans hB_le_rpow
  have hexp_l : (Real.exp 1) ^ ℓ = Real.exp (ℓ : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsum_hi :
      ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ,
          ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
            avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) ≤
        (1 + eps_p k) * (((k.factorial : ℝ) / (j.factorial : ℝ)) ^ ℓ * Real.exp (-(ℓ : ℝ)) *
          ((ℓ : ℝ) ^ b / (b.factorial : ℝ))) := by
    have hterm_le : ∀ v ∈ compSet ℓ b,
        ∏ c : Fin ℓ,
            ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
              avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) ≤
          (1 + eps_p k) * ((k.factorial : ℝ) / (Real.exp 1 * (j.factorial : ℝ))) ^ ℓ *
            ∏ c : Fin ℓ, (1 / ((v c).factorial : ℝ)) := by
      intro v hv
      refine hprod_le k i j v hk_prod hi_rpow hj_rpow fun c ↦ ?_
      have hvc_le_b : v c ≤ b := by
        rw [mem_compSet_iff] at hv; rw [← hv]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
      exact (show (v c : ℝ) ≤ (B : ℝ) by exact_mod_cast le_trans hvc_le_b hb).trans hB_le_rpow
    calc
      ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ,
          ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
            avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j)
          ≤ ∑ v ∈ compSet ℓ b,
              (1 + eps_p k) * ((k.factorial : ℝ) / (Real.exp 1 * (j.factorial : ℝ))) ^ ℓ *
                ∏ c : Fin ℓ, (1 / ((v c).factorial : ℝ)) := Finset.sum_le_sum hterm_le
      _ = (1 + eps_p k) * ((k.factorial : ℝ) / (Real.exp 1 * (j.factorial : ℝ))) ^ ℓ *
            ((ℓ : ℝ) ^ b / (b.factorial : ℝ)) := by
          rw [← Finset.mul_sum, sum_compSet_inv_prod_factorial]
      _ = (1 + eps_p k) * (((k.factorial : ℝ) / (j.factorial : ℝ)) ^ ℓ * Real.exp (-(ℓ : ℝ)) *
            ((ℓ : ℝ) ^ b / (b.factorial : ℝ))) := by
          rw [div_pow, mul_pow, hexp_l, Real.exp_neg, div_pow]; ring
  have hpow_split : p ^ (2 * k * ℓ - (i + j) * ℓ - b) =
      p ^ (2 * k * ℓ) * (1 / p) ^ (i * ℓ) * (1 / p) ^ (j * ℓ) * (1 / p) ^ b := by
    rw [hx_eq, pow_sub_div_eq_mul_inv hp₀ hsub_le_2kℓ, pow_add, add_mul, pow_add]
    ring
  have hsum_nn : 0 ≤ ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ,
      ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
        avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) :=
    Finset.sum_nonneg fun v _ ↦ Finset.prod_nonneg fun c _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (avoidMatchingCount_nonneg (by omega))
  have hmain :
      (((k ^ 2 * ℓ - (2 * k * ℓ - (i + j) * ℓ - b)).choose
          (edgeCount p k ℓ - (2 * k * ℓ - (i + j) * ℓ - b)) : ℝ) /
        ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) *
        (((k.factorial : ℝ) / (i.factorial : ℝ)) ^ ℓ) *
        ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ,
          ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
            avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) ≤
        (Real.exp (eps_e k) * (p ^ (2 * k * ℓ - (i + j) * ℓ - b) *
          Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p)))) *
        (((k.factorial : ℝ) / (i.factorial : ℝ)) ^ ℓ) *
        ((1 + eps_p k) * (((k.factorial : ℝ) / (j.factorial : ℝ)) ^ ℓ * Real.exp (-(ℓ : ℝ)) *
          ((ℓ : ℝ) ^ b / (b.factorial : ℝ)))) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hprob_hi (by positivity)) hsum_hi hsum_nn (by positivity)
  refine hmain.trans_eq ?_
  have hexp_comb : Real.exp (2 * (ℓ : ℝ) * (1 - 1 / p)) * Real.exp (-(ℓ : ℝ)) =
      Real.exp ((ℓ : ℝ) * (1 - 2 / p)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfac2 : (k.factorial : ℝ) ^ (2 * ℓ) = (k.factorial : ℝ) ^ ℓ * (k.factorial : ℝ) ^ ℓ := by
    rw [← pow_add, two_mul]
  rw [hpow_split, hfac2, ← hexp_comb]
  dsimp only [δ_hi]
  rw [div_pow, div_pow, div_pow, one_pow, one_pow, one_pow]
  ring

private lemma sum_mul_sum_mul_sum {α β γ : Type*} (s1 : Finset α) (s2 : Finset β)
    (s3 : Finset γ) (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ) :
    ∑ i ∈ s1, ∑ j ∈ s2, ∑ b ∈ s3, f i * g j * h b =
      (∑ i ∈ s1, f i) * (∑ j ∈ s2, g j) * (∑ b ∈ s3, h b) := by
  have h1 : ∀ i, ∑ j ∈ s2, ∑ b ∈ s3, f i * g j * h b =
      f i * ((∑ j ∈ s2, g j) * (∑ b ∈ s3, h b)) := fun i ↦ by
    have h2 : ∀ j, ∑ b ∈ s3, f i * g j * h b = (f i * g j) * ∑ b ∈ s3, h b := fun j ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j _ ↦ h2 j, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, ← Finset.sum_mul, mul_assoc]

private lemma triple_sum_head_tail_le {α β γ : Type*}
    (s1 : Finset α) (s2 : Finset β) (s3 : Finset γ)
    (t1 : Finset α) (t2 : Finset β) (t3 : Finset γ)
    (ht1 : t1 ⊆ s1) (ht2 : t2 ⊆ s2) (ht3 : t3 ⊆ s3)
    (f g head : α → β → γ → ℝ)
    (hfg : ∀ i ∈ s1, ∀ j ∈ s2, ∀ b ∈ s3, f i j b ≤ g i j b)
    (hhead : ∀ i ∈ t1, ∀ j ∈ t2, ∀ b ∈ t3, f i j b ≤ head i j b) :
    ∑ i ∈ s1, ∑ j ∈ s2, ∑ b ∈ s3, f i j b ≤
      (∑ i ∈ t1, ∑ j ∈ t2, ∑ b ∈ t3, head i j b) +
        ((∑ i ∈ s1, ∑ j ∈ s2, ∑ b ∈ s3, g i j b) -
          (∑ i ∈ t1, ∑ j ∈ t2, ∑ b ∈ t3, g i j b)) := by
  have hd3 : ∀ i ∈ s1, ∀ j ∈ s2,
      ∑ b ∈ t3, (g i j b - f i j b) ≤ ∑ b ∈ s3, (g i j b - f i j b) := fun i hi j hj ↦
    Finset.sum_le_sum_of_subset_of_nonneg ht3 fun b hb _ ↦ sub_nonneg.mpr (hfg i hi j hj b hb)
  have hd2 : ∀ i ∈ s1,
      ∑ j ∈ t2, ∑ b ∈ t3, (g i j b - f i j b) ≤ ∑ j ∈ s2, ∑ b ∈ s3, (g i j b - f i j b) :=
    fun i hi ↦ (Finset.sum_le_sum fun j hj ↦ hd3 i hi j (ht2 hj)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ht2 fun j hj _ ↦
        Finset.sum_nonneg fun b hb ↦ sub_nonneg.mpr (hfg i hi j hj b hb))
  have hd1 :
      ∑ i ∈ t1, ∑ j ∈ t2, ∑ b ∈ t3, (g i j b - f i j b) ≤
        ∑ i ∈ s1, ∑ j ∈ s2, ∑ b ∈ s3, (g i j b - f i j b) :=
    (Finset.sum_le_sum fun i hi ↦ hd2 i (ht1 hi)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ht1 fun i hi _ ↦
        Finset.sum_nonneg fun j hj ↦
          Finset.sum_nonneg fun b hb ↦ sub_nonneg.mpr (hfg i hi j hj b hb))
  simp only [Finset.sum_sub_distrib] at hd1
  have hhead_le :
      ∑ i ∈ t1, ∑ j ∈ t2, ∑ b ∈ t3, f i j b ≤ ∑ i ∈ t1, ∑ j ∈ t2, ∑ b ∈ t3, head i j b :=
    Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
      Finset.sum_le_sum fun b hb ↦ hhead i hi j hj b hb
  linarith

private lemma triple_sum_complement_le {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (s1 : Finset α) (s2 : Finset β) (s3 : Finset γ)
    (t1 : Finset α) (t2 : Finset β) (t3 : Finset γ)
    (ht1 : t1 ⊆ s1) (ht2 : t2 ⊆ s2) (ht3 : t3 ⊆ s3)
    (f : α → ℝ) (g : β → ℝ) (h : γ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) (hh : ∀ b, 0 ≤ h b) :
    (∑ i ∈ s1, ∑ j ∈ s2, ∑ b ∈ s3, f i * g j * h b) -
      (∑ i ∈ t1, ∑ j ∈ t2, ∑ b ∈ t3, f i * g j * h b) ≤
      (∑ i ∈ s1 \ t1, f i) * (∑ j ∈ s2, g j) * (∑ b ∈ s3, h b) +
      (∑ i ∈ s1, f i) * (∑ j ∈ s2 \ t2, g j) * (∑ b ∈ s3, h b) +
      (∑ i ∈ s1, f i) * (∑ j ∈ s2, g j) * (∑ b ∈ s3 \ t3, h b) := by
  rw [sum_mul_sum_mul_sum, sum_mul_sum_mul_sum]
  let A := ∑ i ∈ t1, f i
  let B := ∑ j ∈ t2, g j
  let C := ∑ b ∈ t3, h b
  let dA := ∑ i ∈ s1 \ t1, f i
  let dB := ∑ j ∈ s2 \ t2, g j
  let dC := ∑ b ∈ s3 \ t3, h b
  have hA_eq : ∑ i ∈ s1, f i = A + dA := by
    rw [add_comm]; exact (Finset.sum_sdiff ht1).symm
  have hB_eq : ∑ j ∈ s2, g j = B + dB := by
    rw [add_comm]; exact (Finset.sum_sdiff ht2).symm
  have hC_eq : ∑ b ∈ s3, h b = C + dC := by
    rw [add_comm]; exact (Finset.sum_sdiff ht3).symm
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ hf i
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hg j
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun b _ ↦ hh b
  have hdA_nn : 0 ≤ dA := Finset.sum_nonneg fun i _ ↦ hf i
  have hdB_nn : 0 ≤ dB := Finset.sum_nonneg fun j _ ↦ hg j
  have hdC_nn : 0 ≤ dC := Finset.sum_nonneg fun b _ ↦ hh b
  rw [hA_eq, hB_eq, hC_eq]
  change (A + dA) * (B + dB) * (C + dC) - A * B * C ≤
    dA * (B + dB) * (C + dC) + (A + dA) * dB * (C + dC) + (A + dA) * (B + dB) * dC
  nlinarith [mul_nonneg hdA_nn hdB_nn, mul_nonneg hdA_nn hdC_nn, mul_nonneg hdB_nn hdC_nn,
    mul_nonneg (mul_nonneg hdA_nn hdB_nn) hdC_nn, mul_nonneg hA_nn (mul_nonneg hdB_nn hdC_nn),
    mul_nonneg (mul_nonneg hdA_nn hB_nn) hdC_nn, mul_nonneg (mul_nonneg hdA_nn hdB_nn) hC_nn]

/-- Eventual upper bound
`E[Y^2] ≤ (1 + ε) * (firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p))^2`
for `2 ≤ ℓ`, `0 < p < 1`, and any `ε > 0`. -/
theorem eventually_unifExpect_permRV_sq_div_scale_sq_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in Filter.atTop,
      unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (permRV k ℓ E) ^ 2) ≤
        (1 + ε) * (firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p)) ^ 2 := by
  obtain ⟨δ_hi, hδ_hi, hsmall⟩ := perm_small_term_le hℓ hp₀ hp₁
  let B : ℕ → ℕ := fun k ↦ Nat.floor (((k : ℝ) ^ ((1 : ℝ) / 10)) / 4)
  let a : ℕ → ℝ := fun i ↦ (1 / p) ^ (i * ℓ) / (i.factorial : ℝ) ^ ℓ
  let c : ℕ → ℝ := fun b ↦ ((ℓ : ℝ) / p) ^ b / (b.factorial : ℝ)
  let F : ℝ := cycleRatioSeries ℓ (1 / p)
  let E_lp : ℝ := Real.exp ((ℓ : ℝ) / p)
  let P : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (B k + 1), a i
  let Q : ℕ → ℝ := fun k ↦ ∑ b ∈ Finset.range (B k + 1), c b
  have hB1_tend : Filter.Tendsto (fun k ↦ B k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_succ (B k)) tendsto_floor_tenth_div_four_atTop
  have hP_tend : Filter.Tendsto P Filter.atTop (nhds F) := by
    rw [show F = ∑' i : ℕ, a i from cycleRatioSeries_def ℓ (1 / p)]
    exact (summable_cycleRatioSeries_term (by omega) (1 / p)).tendsto_sum_tsum_nat.comp hB1_tend
  have hQ_tend : Filter.Tendsto Q Filter.atTop (nhds E_lp) :=
    tendsto_sum_exp_of_tendsto tendsto_floor_tenth_div_four_atTop
  have hF_pos : 0 < F := cycleRatioSeries_pos (by omega) (by positivity)
  have hE_pos : 0 < E_lp := Real.exp_pos _
  let tailRatio : ℕ → ℝ := fun k ↦
    Real.exp (-((ℓ : ℝ) * (1 - 1 / p))) *
      (((F - P k) * F * E_lp + F * (F - P k) * E_lp + F * F * (E_lp - Q k)) / F ^ 2)
  have htailRatio_tend : Filter.Tendsto tailRatio Filter.atTop (nhds 0) := by
    have hFP : Filter.Tendsto (fun k ↦ F - P k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := F)).sub hP_tend
    have hEQ : Filter.Tendsto (fun k ↦ E_lp - Q k) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := E_lp)).sub hQ_tend
    have hnum : Filter.Tendsto
        (fun k ↦ (F - P k) * F * E_lp + F * (F - P k) * E_lp + F * F * (E_lp - Q k))
        Filter.atTop (nhds 0) := by
      simpa using (((hFP.mul_const F).mul_const E_lp).add
        ((tendsto_const_nhds.mul hFP).mul_const E_lp)).add (tendsto_const_nhds.mul hEQ)
    simpa [tailRatio] using tendsto_const_nhds.mul (hnum.div_const (F ^ 2))
  let hi : ℕ → ℝ := fun k ↦ δ_hi k * ((P k / F) ^ 2 * (Q k / E_lp)) + tailRatio k
  have hhi_tend : Filter.Tendsto hi Filter.atTop (nhds 1) := by
    have hp_r : Filter.Tendsto (fun k ↦ P k / F) Filter.atTop (nhds 1) := by
      simpa [div_self hF_pos.ne'] using hP_tend.div_const F
    have hq_r : Filter.Tendsto (fun k ↦ Q k / E_lp) Filter.atTop (nhds 1) := by
      simpa [div_self hE_pos.ne'] using hQ_tend.div_const E_lp
    simpa [hi] using (hδ_hi.mul ((hp_r.pow 2).mul hq_r)).add htailRatio_tend
  have hhi_ev := hhi_tend.eventually (Iic_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))
  filter_upwards [eventually_le_edgeCount hp₀ ℓ 2, Filter.eventually_ge_atTop 1, hsmall, hhi_ev]
    with k hm hk1 ⟨hBk, hBkℓ, hsmall_k⟩ hhi_le
  have hm' : 2 * k * ℓ ≤ edgeCount p k ℓ := by simpa [mul_assoc] using hm
  have hdecomp := unifExpect_permRV_sq_le_decomp hℓ hm'
  let fTerm : ℕ → ℕ → ℕ → ℝ := fun i j b ↦
    (((k ^ 2 * ℓ - (2 * k * ℓ - (i + j) * ℓ - b)).choose
        (edgeCount p k ℓ - (2 * k * ℓ - (i + j) * ℓ - b)) : ℝ) /
      ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) *
      (((k.factorial : ℝ) / (i.factorial : ℝ)) ^ ℓ) *
      ∑ v ∈ compSet ℓ b,
        ∏ c : Fin ℓ,
          ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
            avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j)
  let M_scale : ℝ := (k.factorial : ℝ) ^ (2 * ℓ) * p ^ (2 * k * ℓ)
  let S : ℝ := Real.exp ((ℓ : ℝ) * (1 - 2 / p))
  let gTerm : ℕ → ℕ → ℕ → ℝ := fun i j b ↦ M_scale * (a i * a j * c b)
  let headTerm : ℕ → ℕ → ℕ → ℝ := fun i j b ↦ δ_hi k * M_scale * S * (a i * a j * c b)
  have hfull_bound : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1),
      ∀ b ∈ Finset.range (k * ℓ + 1), fTerm i j b ≤ gTerm i j b := by
    intro i _ j _ b _
    let t := 2 * k * ℓ - (i + j) * ℓ - b
    have ht_le : t ≤ edgeCount p k ℓ := (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hm')
    have hprob := choose_edgeCount_sub_div_choose_le_pow hp₀.le hp₁.le hk1 (by omega : 0 < ℓ) ht_le
    have hpow_le : p ^ t / p ^ (2 * k * ℓ) ≤ (1 / p) ^ ((i + j) * ℓ + b) := by
      rw [show t = 2 * k * ℓ - ((i + j) * ℓ + b) by dsimp [t]; omega]
      exact pow_sub_div_two_k_ell_le hp₀ hp₁
    have hprob_hi :
        (((k ^ 2 * ℓ - t).choose (edgeCount p k ℓ - t) : ℝ) /
          ((k ^ 2 * ℓ).choose (edgeCount p k ℓ) : ℝ)) ≤
          p ^ (2 * k * ℓ) * (1 / p) ^ ((i + j) * ℓ + b) :=
      hprob.trans ((div_le_iff₀ (pow_pos hp₀ _)).mp hpow_le |>.trans_eq (mul_comm _ _))
    have hsum_nn : 0 ≤ ∑ v ∈ compSet ℓ b, ∏ c : Fin ℓ,
        ((k - i).choose (v c) : ℝ) * ((k - v c).choose j : ℝ) *
          avoidMatchingCount (k - j - v c) (k - i - v c - 2 * j) :=
      Finset.sum_nonneg fun v _ ↦ Finset.prod_nonneg fun c _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (avoidMatchingCount_nonneg (by omega))
    have hmul1 : fTerm i j b ≤
        (p ^ (2 * k * ℓ) * (1 / p) ^ ((i + j) * ℓ + b)) *
          (((k.factorial : ℝ) / (i.factorial : ℝ)) ^ ℓ) *
          (((k.factorial : ℝ) / (j.factorial : ℝ)) ^ ℓ * ((ℓ : ℝ) ^ b / (b.factorial : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hprob_hi (by positivity))
        (perm_inner_sum_le k i j b ℓ) hsum_nn (by positivity)
    refine hmul1.trans_eq ?_
    have hfac2 : (k.factorial : ℝ) ^ (2 * ℓ) = (k.factorial : ℝ) ^ ℓ * (k.factorial : ℝ) ^ ℓ := by
      rw [← pow_add, two_mul]
    rw [pow_add, add_mul, pow_add, div_pow, div_pow, div_pow]
    dsimp only [gTerm, M_scale, a, c]
    rw [hfac2, div_pow]; ring
  have hsmall_term : ∀ i ∈ Finset.range (B k + 1), ∀ j ∈ Finset.range (B k + 1),
      ∀ b ∈ Finset.range (B k + 1), fTerm i j b ≤ headTerm i j b := by
    intro i hi j hj b hb
    refine (hsmall_k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))).trans_eq ?_
    dsimp [headTerm, M_scale, S, a, c]; ring
  let s1 := Finset.range (k + 1)
  let s3 := Finset.range (k * ℓ + 1)
  let t1 := Finset.range (B k + 1)
  have ht1 : t1 ⊆ s1 := Finset.range_mono (Nat.succ_le_succ hBk)
  have ht3 : t1 ⊆ s3 := Finset.range_mono (Nat.succ_le_succ hBkℓ)
  have hsum_split_le := triple_sum_head_tail_le s1 s1 s3 t1 t1 t1 ht1 ht1 ht3 fTerm gTerm headTerm
    hfull_bound hsmall_term
  have hcomp_bound :
      (∑ i ∈ s1, ∑ j ∈ s1, ∑ b ∈ s3, gTerm i j b) -
          (∑ i ∈ t1, ∑ j ∈ t1, ∑ b ∈ t1, gTerm i j b) ≤
        M_scale * ((F - P k) * F * E_lp + F * (F - P k) * E_lp + F * F * (E_lp - Q k)) := by
    have hcomp := triple_sum_complement_le s1 s1 s3 t1 t1 t1 ht1 ht1 ht3 a a c
      (fun _ ↦ by dsimp [a]; positivity) (fun _ ↦ by dsimp [a]; positivity)
      (fun _ ↦ by dsimp [c]; positivity)
    have hs1_le_F : ∑ i ∈ s1, a i ≤ F := sum_range_le_cycleRatioSeries (by omega) (by positivity) _
    have hs3_le_E : ∑ b ∈ s3, c b ≤ E_lp := Real.sum_le_exp_of_nonneg (by positivity) _
    have hs1_diff : ∑ i ∈ s1 \ t1, a i ≤ F - P k := by linarith [Finset.sum_sdiff (f := a) ht1]
    have hs3_diff : ∑ b ∈ s3 \ t1, c b ≤ E_lp - Q k := by linarith [Finset.sum_sdiff (f := c) ht3]
    have hnn_s1 : 0 ≤ ∑ i ∈ s1, a i := Finset.sum_nonneg fun _ _ ↦ by dsimp [a]; positivity
    have hnn_s3 : 0 ≤ ∑ b ∈ s3, c b := Finset.sum_nonneg fun _ _ ↦ by dsimp [c]; positivity
    have hnn_d1 : 0 ≤ ∑ i ∈ s1 \ t1, a i := Finset.sum_nonneg fun _ _ ↦ by dsimp [a]; positivity
    have hnn_d3 : 0 ≤ ∑ b ∈ s3 \ t1, c b := Finset.sum_nonneg fun _ _ ↦ by dsimp [c]; positivity
    have hFP_nn : 0 ≤ F - P k := le_trans hnn_d1 hs1_diff
    have htri :
        (∑ i ∈ s1 \ t1, a i) * (∑ j ∈ s1, a j) * (∑ b ∈ s3, c b) +
          (∑ i ∈ s1, a i) * (∑ j ∈ s1 \ t1, a j) * (∑ b ∈ s3, c b) +
          (∑ i ∈ s1, a i) * (∑ j ∈ s1, a j) * (∑ b ∈ s3 \ t1, c b) ≤
        (F - P k) * F * E_lp + F * (F - P k) * E_lp + F * F * (E_lp - Q k) := by gcongr
    have hm_eq : ∀ s t u, ∑ i ∈ s, ∑ j ∈ t, ∑ b ∈ u, gTerm i j b =
        M_scale * ∑ i ∈ s, ∑ j ∈ t, ∑ b ∈ u, a i * a j * c b := fun s t u ↦ by
      simp_rw [gTerm, ← Finset.mul_sum]
    rw [hm_eq, hm_eq, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hcomp.trans htri) (by dsimp [M_scale]; positivity)
  have hhead_fac :
      ∑ i ∈ t1, ∑ j ∈ t1, ∑ b ∈ t1, headTerm i j b = δ_hi k * M_scale * S * (P k ^ 2 * Q k) := by
    have hmul : ∑ i ∈ t1, ∑ j ∈ t1, ∑ b ∈ t1, headTerm i j b =
        (δ_hi k * M_scale * S) * ∑ i ∈ t1, ∑ j ∈ t1, ∑ b ∈ t1, a i * a j * c b := by
      simp_rw [headTerm, ← Finset.mul_sum]
    rw [hmul, sum_mul_sum_mul_sum]
    change (δ_hi k * M_scale * S) * (P k * P k * Q k) = _; ring
  have hscale_sq :
      (firstMomentScale p k ℓ * F) ^ 2 = M_scale * Real.exp ((ℓ : ℝ) * (1 - 1 / p)) * F ^ 2 := by
    rw [mul_pow, firstMomentScale_def, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
    dsimp [M_scale]
    rw [mul_comm ℓ 2, mul_comm (k * ℓ) 2, mul_assoc 2 k ℓ]
    congr 3; ring
  have hS_mul_E : S * E_lp = Real.exp ((ℓ : ℝ) * (1 - 1 / p)) := by
    dsimp [S, E_lp]; rw [← Real.exp_add]; congr 1; ring
  have hrhs_eq :
      δ_hi k * M_scale * S * (P k ^ 2 * Q k) +
          M_scale * ((F - P k) * F * E_lp + F * (F - P k) * E_lp + F * F * (E_lp - Q k)) =
        hi k * (firstMomentScale p k ℓ * F) ^ 2 := by
    rw [hscale_sq, ← hS_mul_E]
    dsimp only [hi, tailRatio]
    have hinv_exp : Real.exp (-((ℓ : ℝ) * (1 - 1 / p))) * (S * E_lp) = 1 := by
      rw [hS_mul_E, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [add_mul]
    congr 1
    · field_simp [hF_pos.ne', hE_pos.ne']
    · have hF2 : F ^ 2 ≠ 0 := pow_ne_zero 2 hF_pos.ne'
      calc
        M_scale * ((F - P k) * F * E_lp + F * (F - P k) * E_lp + F * F * (E_lp - Q k))
            = (Real.exp (-((ℓ : ℝ) * (1 - 1 / p))) * (S * E_lp)) * (F ^ 2 / F ^ 2) *
                (M_scale *
                  ((F - P k) * F * E_lp + F * (F - P k) * E_lp + F * F * (E_lp - Q k))) := by
              rw [hinv_exp, div_self hF2, one_mul, one_mul]
        _ = Real.exp (-((ℓ : ℝ) * (1 - 1 / p))) *
              (((F - P k) * F * E_lp + F * (F - P k) * E_lp + F * F * (E_lp - Q k)) / F ^ 2) *
              (M_scale * (S * E_lp) * F ^ 2) := by ring
  have hle_hi :
      unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (permRV k ℓ E) ^ 2) ≤
        hi k * (firstMomentScale p k ℓ * F) ^ 2 := by
    calc
      unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (permRV k ℓ E) ^ 2)
          ≤ ∑ i ∈ s1, ∑ j ∈ s1, ∑ b ∈ s3, fTerm i j b := hdecomp
      _ ≤ (∑ i ∈ t1, ∑ j ∈ t1, ∑ b ∈ t1, headTerm i j b) +
            ((∑ i ∈ s1, ∑ j ∈ s1, ∑ b ∈ s3, gTerm i j b) -
              (∑ i ∈ t1, ∑ j ∈ t1, ∑ b ∈ t1, gTerm i j b)) := hsum_split_le
      _ ≤ δ_hi k * M_scale * S * (P k ^ 2 * Q k) +
            M_scale * ((F - P k) * F * E_lp + F * (F - P k) * E_lp + F * F * (E_lp - Q k)) := by
            rw [hhead_fac]; gcongr
      _ = hi k * (firstMomentScale p k ℓ * F) ^ 2 := hrhs_eq
  exact hle_hi.trans (mul_le_mul_of_nonneg_right hhi_le (sq_nonneg _))

private lemma eventually_unifExpect_permRV_sq_div_sq_lt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in Filter.atTop,
      unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (permRV k ℓ E) ^ 2) /
          (unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ)) ^ 2 <
        1 + η := by
  let ε : ℝ := η / 2
  have hε : 0 < ε := by positivity
  have hc_lt : 1 + ε < 1 + η := by dsimp [ε]; linarith
  have hratio_sq_pos : 0 < (1 + ε) / (1 + η) := by positivity
  have hratio_sq_lt : (1 + ε) / (1 + η) < 1 := (div_lt_one (by positivity)).mpr hc_lt
  let c : ℝ := Real.sqrt ((1 + ε) / (1 + η))
  have hc_lt1 : c < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hratio_sq_lt)
  have hc_sq : c ^ 2 = (1 + ε) / (1 + η) := Real.sq_sqrt hratio_sq_pos.le
  have hc_ev := (unifExpect_permRV_tendsto hℓ hp₀ hp₁).eventually (Ioi_mem_nhds hc_lt1)
  filter_upwards [eventually_unifExpect_permRV_sq_div_scale_sq_le hℓ hp₀ hp₁ hε,
    eventually_unifExpect_permRV_ge hℓ hp₀ hp₁, hc_ev] with k hY2_le hY_ge hc_lt_k
  have hF_pos : 0 < cycleRatioSeries ℓ (1 / p) := cycleRatioSeries_pos (by omega) (by positivity)
  have hS_pos : 0 < firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p) :=
    mul_pos (firstMomentScale_pos hp₀ k ℓ) hF_pos
  have hY_pos : 0 < unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) :=
    lt_of_lt_of_le (mul_pos (by norm_num) hS_pos) hY_ge
  have hY_gt : c * (firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p)) <
      unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) := (lt_div_iff₀ hS_pos).mp hc_lt_k
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hratio_sq_pos
  have hY_sq_gt : c ^ 2 * (firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p)) ^ 2 <
      (unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ)) ^ 2 := by
    simpa [mul_pow] using sq_lt_sq' (by linarith [mul_pos hc_pos hS_pos]) hY_gt
  rw [div_lt_iff₀ (sq_pos_of_pos hY_pos)]
  calc
    unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (permRV k ℓ E) ^ 2)
        ≤ (1 + ε) * (firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p)) ^ 2 := hY2_le
    _ = (1 + η) * (c ^ 2 * (firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p)) ^ 2) := by
          rw [hc_sq]; field_simp [(by positivity : 1 + η ≠ 0)]
    _ < (1 + η) * (unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ)) ^ 2 := by gcongr

/-- For `2 ≤ ℓ`, `0 < p < 1`, and any `δ > 0`, eventually
`E[Y^2] / E[Y]^2 < 1 + δ^2 / 2` in `G_{k, ℓ}(edgeCount p k ℓ)`. -/
theorem eventually_unifExpect_permRV_sq_lt {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in Filter.atTop,
      unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (permRV k ℓ E) ^ 2) /
          (unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ)) ^ 2 <
        1 + δ ^ 2 / 2 :=
  eventually_unifExpect_permRV_sq_div_sq_lt hℓ hp₀ hp₁ (by positivity)

/-- Convergence `E[Y^2] / E[Y]^2 → 1` as `k → ∞` for the random subgraph
`G_{k, ℓ}(edgeCount p k ℓ)` when `2 ≤ ℓ` and `0 < p < 1`. -/
theorem unifExpect_permRV_sq_div_sq_tendsto {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    Filter.Tendsto
      (fun k ↦ unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (permRV k ℓ E) ^ 2) /
        (unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ)) ^ 2)
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  have hlt := eventually_unifExpect_permRV_sq_div_sq_lt hℓ hp₀ hp₁ hη
  have hge := eventually_unifExpect_permRV_ge hℓ hp₀ hp₁
  rw [Filter.eventually_atTop] at hlt hge
  obtain ⟨K₁, hK₁⟩ := hlt
  obtain ⟨K₂, hK₂⟩ := hge
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have hlt_k := hK₁ k (le_trans (le_max_left _ _) hk)
  have hge_k := hK₂ k (le_trans (le_max_right _ _) hk)
  have hm_hi : edgeCount p k ℓ ≤ k ^ 2 * ℓ := edgeCount_le hp₁.le k ℓ
  have hΩ : (subgraphsWithEdges k ℓ (edgeCount p k ℓ)).Nonempty :=
    subgraphsWithEdges_nonempty hm_hi
  have hS_pos : 0 < firstMomentScale p k ℓ * cycleRatioSeries ℓ (1 / p) :=
    mul_pos (firstMomentScale_pos hp₀ k ℓ) (cycleRatioSeries_pos (by omega) (by positivity))
  have hY_pos : 0 < unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ) :=
    lt_of_lt_of_le (mul_pos (by norm_num) hS_pos) hge_k
  have hcs := sq_sum_le_card_mul_sum_sq (s := subgraphsWithEdges k ℓ (edgeCount p k ℓ))
    (f := permRV k ℓ)
  have hcard_pos : (0 : ℝ) < ((subgraphsWithEdges k ℓ (edgeCount p k ℓ)).card : ℝ) :=
    Nat.cast_pos.mpr hΩ.card_pos
  have hsq_le : (unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ)) ^ 2 ≤
      unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (permRV k ℓ E) ^ 2) := by
    rw [unifExpect_def, unifExpect_def, div_pow,
      div_le_div_iff₀ (sq_pos_of_pos hcard_pos) hcard_pos]
    calc
      (∑ E ∈ subgraphsWithEdges k ℓ (edgeCount p k ℓ), permRV k ℓ E) ^ 2 *
          ((subgraphsWithEdges k ℓ (edgeCount p k ℓ)).card : ℝ)
          ≤ (((subgraphsWithEdges k ℓ (edgeCount p k ℓ)).card : ℝ) *
              ∑ E ∈ subgraphsWithEdges k ℓ (edgeCount p k ℓ), (permRV k ℓ E) ^ 2) *
            ((subgraphsWithEdges k ℓ (edgeCount p k ℓ)).card : ℝ) := by gcongr
      _ = (∑ E ∈ subgraphsWithEdges k ℓ (edgeCount p k ℓ), (permRV k ℓ E) ^ 2) *
            ((subgraphsWithEdges k ℓ (edgeCount p k ℓ)).card : ℝ) ^ 2 := by ring
  have h1_le : 1 ≤ unifExpect k ℓ (edgeCount p k ℓ) (fun E ↦ (permRV k ℓ E) ^ 2) /
      (unifExpect k ℓ (edgeCount p k ℓ) (permRV k ℓ)) ^ 2 :=
    (one_le_div (sq_pos_of_pos hY_pos)).mpr hsq_le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h1_le)]
  linarith

end PermSecondMomentAsymp

end Papers.arxiv_2101_02995
