module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "Factorials and powers, a
   minimality result, revisited", arXiv:2106.02109, https://arxiv.org/abs/2106.02109. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02109.BasicSeq
public import Papers.arxiv_2106_02109.GrowthFunctions
public import Papers.arxiv_2106_02109.LogEnvelopes

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Lattice.Nat
import Papers.arxiv_2106_02109.ExplicitValues

/-!
# Jump Positions $n_i$, Ratio Lower Bounds, and Resolution of the Quotient Conjecture

This module formalizes the sequence of jump positions $n_1 < n_2 < n_3 < \dots$ marking the last
indices before each unit increase of $\sigma_n$, the difference and ratio sequences $n(i)$ and
$n_{i+1} / n_i$, the asymptotic increment of $a_{\mathcal{L}}(n_i)$, the explicit values
$n_1, \dots, n_6$ and their ratios, the growth bound $3 n_i \le n_{i+1}$ (both via the logarithmic
envelope method and via the forward-difference bound $S_n < 1 + 1 / (2n)$), and an unconditional
proof of Radford's quotient conjecture (that $n_{i+1} / n_i$ is strictly decreasing for $i \ge 1$
and converges to $e^2$) from Section 1 of David E. Radford's *Factorials and powers, a minimality
result, revisited* (`arXiv:2106.02109`), proved under standard Lean axioms.

## Main declarations

* `jumpPos`, `jumpDiff`, `jumpD`, `jumpRatio`: the jump-position sequence $n_i$, the jump lengths
  $n(i) = n_{i+1} - n_i$, the Robbins gap $d(i) = \max\{\delta(n_{i+1}), \delta(n_i)\}$, and the
  consecutive quotient sequence $n_{i+1} / n_i$.
* `isGreatest_jumpPos`, `sigma_jumpPos`, `sigma_jumpPos_add_one`, `strictMonoOn_jumpPos`,
  `sigma_eq_of_le_jumpPos_one`, `sigma_eq_of_jumpPos_lt_le`, `jumpPos_unique`: defining
  characterization and uniqueness of $(n_i)_{i \ge 1}$ and the identity
  $\sigma_{n_\ell} = \ell + 1$.
* `jumpPos_one`, `jumpPos_two`, `jumpPos_three`, `jumpPos_four`, `jumpPos_five`, `jumpPos_six`,
  `jumpRatio_one`, `jumpRatio_two_bounds`, `jumpRatio_three_bounds`, `jumpRatio_four_bounds`,
  `jumpRatio_five_bounds`: exact evaluations $n_1 = 3$, $n_2 = 54$, $n_3 = 458$, $n_4 = 3480$,
  $n_5 = 25867$, $n_6 = 191351$ and two-decimal brackets on their consecutive ratios.
* `jumpD_pos`, `tendsto_jumpD_atTop`, `aOf_calL_jumpPos_add_one_lt_sigma_succ`,
  `sigma_succ_lt_aOf_calR_jumpPos_add_two`, `aOf_calL_jumpPos_succ_lt_sigma_succ`,
  `sigma_succ_lt_aOf_calR_jumpPos_succ_add_one`, `not_abs_aOf_calL_jumpPos_sub_lt_jumpD_one`,
  `abs_aOf_calL_jumpPos_sub_lt_jumpD_add_one`, `aOf_calL_jumpPos_sub_bounds`,
  `abs_aOf_calL_jumpPos_sub_lt`, `strictMonoOn_aOf_calL_jumpPos`,
  `tendsto_aOf_calL_jumpPos_sub_atTop`, `tendsto_aOf_calL_jumpPos_div_atTop`: counterexample and
  repaired bounds for the $a_{\mathcal{L}}(n_{i+1}) - a_{\mathcal{L}}(n_i)$ estimate, together with
  strict monotonicity and limits $1$.
* `log_mul_radfordQL_add_one_lt_log_mul_radfordQR`, `log_mul_radfordQL_lt_radfordF_succ`,
  `radfordF_three_mul_lt_radfordF_succ`, `three_mul_jumpPos_le`, `three_le_jumpRatio`,
  `exp_two_sub_inv_jumpPos_lt_jumpRatio`: growth inequalities yielding $3 n_i \le n_{i+1}$ and
  $n_{i+1} / n_i \ge 3$ for all $i \ge 1$, together with the sharper forward-difference bound
  $e^{2 - 1 / n_i} < n_{i+1} / n_i$.
* `jumpPos_pred_lt_of_four_le`: implication $n > n_{\ell - 1}$ when $n \ge 4$ and
  $\sigma_n = \ell + 1$.
* `exp_div_two_pi_sub_sq_sub_two_lt_jumpPos`, `jumpPos_lt_exp_div_two_pi_sub_sq`,
  `jumpPos_mul_lt_sq_succ`, `jumpRatio_succ_lt`, `strictAntiOn_jumpRatio`,
  `tendsto_jumpRatio_atTop`, `jumpRatio_strictAnti_and_tendsto`: sharp Robbins inversion bracket
  for $n_i$ ($i \ge 3$) and unconditional proof that $(n_{i+1} / n_i)_{i \ge 1}$ is strictly
  decreasing with limit $e^2$.

## Source correspondence

* `main.tex`, Section 1 (lines 124–142, ``,
  ``, ``): definition of $n_i$, $d(i)$, and asymptotics of
  $a_{\mathcal{L}}(n_i)$.
* `main.tex`, Section 1 (lines 211–227, ``,
  ``): $n(i) = n_{i+1} - n_i$ and envelope inequalities linking $QL(n_i)$ and
  $F(n_{i+1} + 1)$.
* `main.tex`, Section 1 (lines 300–314, ``,
  Corollary 2 ``): explicit $n_1, \dots, n_6$, $3 n_i \le n_{i+1}$, and the
  forward-difference connection via $S_n < 1 + 1 / (2n)$.
* `main.tex`, Section 1 (lines 316–330, ``,
  Conjecture 1): $\sigma_{n_\ell} = \ell + 1$, ratio brackets for $1 \le i \le 5$, and the
  strict-decrease and $e^2$-limit conjecture for $n_{i+1} / n_i$.

## Formalization Notes

* In `arXiv:2106.02109`, Section 1, lines 130–133 (``) deduce from
  $a_{\mathcal{L}}(n_i) + 1 < c < a_{\mathcal{R}}(n_i) + 2$ and
  $a_{\mathcal{L}}(n_{i+1}) < c < a_{\mathcal{R}}(n_{i+1}) + 1$ that
  $\lvert a_{\mathcal{L}}(n_{i+1}) - (a_{\mathcal{L}}(n_i) + 1) \rvert < d(i)$, where
  $d(i) = \max\{\delta(n_{i+1}), \delta(n_i)\}$. Those two inequalities have interval widths
  $\delta(n_i) + 1$ and $\delta(n_{i+1}) + 1$, giving only
  $\lvert a_{\mathcal{L}}(n_{i+1}) - (a_{\mathcal{L}}(n_i) + 1) \rvert < d(i) + 1$
  (`abs_aOf_calL_jumpPos_sub_lt_jumpD_add_one`), and the stronger bound with $d(i)$ fails at
  $i = 1$ ($n_1 = 3$, $n_2 = 54$), where $a_{\mathcal{L}}(54) - a_{\mathcal{L}}(3) > 1.03 >
  1.01 > 1 + d(1)$ (`not_abs_aOf_calL_jumpPos_sub_lt_jumpD_one`). Incorporating the unit-step
  increment $S_{n_i} - 1 < 1 / (2 n_i)$ gives the valid vanishing bound
  $\lvert a_{\mathcal{L}}(n_{i+1}) - (a_{\mathcal{L}}(n_i) + 1) \rvert < d(i) + 1 / (2 n_i)$
  (`abs_aOf_calL_jumpPos_sub_lt`), from which the claimed limits
  $\lim_{i \to \infty} (a_{\mathcal{L}}(n_{i+1}) - a_{\mathcal{L}}(n_i)) = 1$ and
  $\lim_{i \to \infty} a_{\mathcal{L}}(n_{i+1}) / a_{\mathcal{L}}(n_i) = 1$ follow.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2106_02109

/-! ### Jump positions $n_i$, jump lengths $n(i)$, gaps $d(i)$, and ratios $n_{i+1} / n_i$ -/

/-- The $i$-th jump position $n_i$ ($i \ge 1$), defined as the largest positive integer $k$
satisfying $\sigma_k = i + 1$. -/
noncomputable def jumpPos (i : ℕ) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ sigma k = (i : ℤ) + 1}

/-- Definitional unfolding of `jumpPos`. -/
theorem jumpPos_def (i : ℕ) :
    jumpPos i = sSup {k : ℕ | 1 ≤ k ∧ sigma k = (i : ℤ) + 1} := by rfl

/-- The jump length $n(i) = n_{i+1} - n_i$. -/
noncomputable def jumpDiff (i : ℕ) : ℕ := jumpPos (i + 1) - jumpPos i

/-- Definitional unfolding of `jumpDiff`. -/
theorem jumpDiff_def (i : ℕ) : jumpDiff i = jumpPos (i + 1) - jumpPos i := by rfl

/-- The Robbins gap sequence $d(i) = \max\{\delta(n_{i+1}), \delta(n_i)\}$. -/
noncomputable def jumpD (i : ℕ) : ℝ :=
  max (radfordDelta (jumpPos (i + 1))) (radfordDelta (jumpPos i))

/-- Definitional unfolding of `jumpD`. -/
theorem jumpD_def (i : ℕ) :
    jumpD i = max (radfordDelta (jumpPos (i + 1))) (radfordDelta (jumpPos i)) := by rfl

/-- The consecutive jump-position quotient $n_{i+1} / n_i$. -/
noncomputable def jumpRatio (i : ℕ) : ℝ := (jumpPos (i + 1) : ℝ) / (jumpPos i : ℝ)

/-- Definitional unfolding of `jumpRatio`. -/
theorem jumpRatio_def (i : ℕ) : jumpRatio i = (jumpPos (i + 1) : ℝ) / (jumpPos i : ℝ) := by rfl

/-- Every integer $m \ge 2$ is attained as $\sigma_k = m$ for some positive integer $k \ge 1$. -/
theorem exists_sigma_eq {m : ℤ} (hm : 2 ≤ m) : ∃ k : ℕ, 1 ≤ k ∧ sigma k = m := by
  have hev : ∀ᶠ n : ℕ in atTop, m ≤ sigma n := tendsto_atTop.mp tendsto_sigma_atTop m
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let M : ℕ := max 1 N
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMm : m ≤ sigma M := hN M (le_max_right _ _)
  let S : Set ℕ := {k : ℕ | 1 ≤ k ∧ m ≤ sigma k}
  have hS_ne : S.Nonempty := ⟨M, hM1, hMm⟩
  let k : ℕ := sInf S
  have hk_mem : k ∈ S := Nat.sInf_mem hS_ne
  have hk_ge1 : 1 ≤ k := hk_mem.1
  refine ⟨k, hk_ge1, ?_⟩
  rcases eq_or_lt_of_le hk_mem.2 with hEq | hGt
  · exact hEq.symm
  · exfalso
    have hk_ne_one : k ≠ 1 := by
      intro hk1
      rw [hk1, sigma_one] at hGt
      omega
    have hk_pred_ge : 1 ≤ k - 1 := by omega
    have hk_pred_lt : k - 1 < k := by omega
    have hk_pred_not : k - 1 ∉ S := fun h ↦ (Nat.sInf_le h).not_gt hk_pred_lt
    have hk_pred_sig : sigma (k - 1) < m := by
      by_contra hge
      push Not at hge
      exact hk_pred_not ⟨hk_pred_ge, hge⟩
    have hstep := sigma_succ_eq_or hk_pred_ge
    rw [show k - 1 + 1 = k by omega] at hstep
    omega

private theorem bddAbove_sigma_eq (m : ℤ) : BddAbove {k : ℕ | 1 ≤ k ∧ sigma k = m} := by
  have hev : ∀ᶠ n : ℕ in atTop, m + 1 ≤ sigma n := tendsto_atTop.mp tendsto_sigma_atTop (m + 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun k hk ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hge := hN k hlt.le
  have hkeq : sigma k = m := hk.2
  omega

/-- For every $i \ge 1$, `jumpPos i` is the greatest positive integer $k$ satisfying
$\sigma_k = i + 1$. -/
theorem isGreatest_jumpPos {i : ℕ} (hi : 1 ≤ i) :
    IsGreatest {k : ℕ | 1 ≤ k ∧ sigma k = (i : ℤ) + 1} (jumpPos i) := by
  have hne : {k : ℕ | 1 ≤ k ∧ sigma k = (i : ℤ) + 1}.Nonempty :=
    exists_sigma_eq (by omega)
  have hbdd : BddAbove {k : ℕ | 1 ≤ k ∧ sigma k = (i : ℤ) + 1} :=
    bddAbove_sigma_eq ((i : ℤ) + 1)
  rw [jumpPos_def]
  exact ⟨Nat.sSup_mem hne hbdd, fun _ hk ↦ le_csSup hbdd hk⟩

/-- For every $i \ge 1$, $1 \le n_i$. -/
theorem one_le_jumpPos {i : ℕ} (hi : 1 ≤ i) : 1 ≤ jumpPos i :=
  (isGreatest_jumpPos hi).1.1

/-- Identity $\sigma_{n_\ell} = \ell + 1$ for every $\ell \ge 1$. -/
theorem sigma_jumpPos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : sigma (jumpPos ℓ) = (ℓ : ℤ) + 1 :=
  (isGreatest_jumpPos hℓ).1.2

/-- For every $i \ge 1$, $\sigma_{n_i + 1} = i + 2$. -/
theorem sigma_jumpPos_add_one {i : ℕ} (hi : 1 ≤ i) : sigma (jumpPos i + 1) = (i : ℤ) + 2 := by
  have hstep := sigma_succ_eq_or (one_le_jumpPos hi)
  have hcur := sigma_jumpPos hi
  rcases hstep with heq | hinc
  · exfalso
    have hmem : jumpPos i + 1 ∈ {k : ℕ | 1 ≤ k ∧ sigma k = (i : ℤ) + 1} :=
      ⟨by omega, by omega⟩
    have hle := (isGreatest_jumpPos hi).2 hmem
    omega
  · omega

/-- For every $i \ge 1$, $\sigma_{n_i + 1} = \sigma_{n_i} + 1$. -/
theorem sigma_jumpPos_add_one_eq_succ {i : ℕ} (hi : 1 ≤ i) :
    sigma (jumpPos i + 1) = sigma (jumpPos i) + 1 := by
  rw [sigma_jumpPos_add_one hi, sigma_jumpPos hi]
  ring

/-- For every $i \ge 1$, $\sigma_{n_{i+1}} = \sigma_{n_i} + 1$. -/
theorem sigma_jumpPos_succ {i : ℕ} (hi : 1 ≤ i) :
    sigma (jumpPos (i + 1)) = sigma (jumpPos i) + 1 := by
  rw [sigma_jumpPos (by omega), sigma_jumpPos hi]
  push_cast
  ring

/-- For every $i \ge 1$, $\sigma_{n_{i+1} + 1} = \sigma_{n_{i+1}} + 1 = \sigma_{n_i} + 2$. -/
theorem sigma_jumpPos_succ_add_one {i : ℕ} (hi : 1 ≤ i) :
    sigma (jumpPos (i + 1) + 1) = sigma (jumpPos (i + 1)) + 1 ∧
      sigma (jumpPos (i + 1) + 1) = sigma (jumpPos i) + 2 := by
  have h1 := sigma_jumpPos_add_one_eq_succ (i := i + 1) (by omega)
  have h2 := sigma_jumpPos_succ hi
  exact ⟨h1, by omega⟩

/-- Characterization of `jumpPos i`: $n_i = n$ if and only if $1 \le n$, $\sigma_n = i + 1$, and
$\sigma_{n + 1} = i + 2$. -/
theorem jumpPos_eq_iff {i n : ℕ} (hi : 1 ≤ i) :
    jumpPos i = n ↔ 1 ≤ n ∧ sigma n = (i : ℤ) + 1 ∧ sigma (n + 1) = (i : ℤ) + 2 := by
  constructor
  · rintro rfl
    exact ⟨one_le_jumpPos hi, sigma_jumpPos hi, sigma_jumpPos_add_one hi⟩
  · rintro ⟨hn1, hsig, hsig1⟩
    have hle : n ≤ jumpPos i := (isGreatest_jumpPos hi).2 ⟨hn1, hsig⟩
    have hge : jumpPos i ≤ n := by
      by_contra hlt
      push Not at hlt
      have hmono := sigma_mono (by omega : 1 ≤ n + 1) (by omega : n + 1 ≤ jumpPos i)
      rw [hsig1, sigma_jumpPos hi] at hmono
      omega
    omega

/-- For every $i \ge 1$, $n_i < n_{i+1}$. -/
theorem jumpPos_lt_jumpPos_succ {i : ℕ} (hi : 1 ≤ i) : jumpPos i < jumpPos (i + 1) := by
  have hmem : jumpPos i + 1 ∈ {k : ℕ | 1 ≤ k ∧ sigma k = ((i + 1 : ℕ) : ℤ) + 1} := by
    refine ⟨by omega, ?_⟩
    rw [sigma_jumpPos_add_one hi]
    push_cast
    ring
  have hle := (isGreatest_jumpPos (i := i + 1) (by omega)).2 hmem
  omega

/-- Strict monotonicity of the jump-position sequence $(n_i)_{i \ge 1}$. -/
theorem strictMonoOn_jumpPos : StrictMonoOn jumpPos (Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  clear hb hab
  induction d with
  | zero => exact jumpPos_lt_jumpPos_succ ha1
  | succ k ih =>
      exact ih.trans (jumpPos_lt_jumpPos_succ (i := a + (k + 1)) (by omega))

/-- For every $i \ge 1$, $0 < n(i) = n_{i+1} - n_i$. -/
theorem jumpDiff_pos {i : ℕ} (hi : 1 ≤ i) : 0 < jumpDiff i := by
  rw [jumpDiff_def]
  have hlt := jumpPos_lt_jumpPos_succ hi
  omega

/-- First defining plateau property: $\sigma_k = \sigma_1$ for all $1 \le k \le n_1$. -/
theorem sigma_eq_of_le_jumpPos_one {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ jumpPos 1) :
    sigma k = sigma 1 := by
  have hlo := sigma_mono (by decide : 1 ≤ 1) hk1
  have hhi := sigma_mono hk1 hk
  rw [sigma_one] at hlo
  rw [sigma_jumpPos (by decide)] at hhi
  rw [sigma_one]
  omega

/-- Second defining plateau property: for every $i \ge 1$ and every $k$ with
$n_i + 1 \le k \le n_{i+1}$, $\sigma_k = \sigma_{n_i} + 1$. -/
theorem sigma_eq_of_jumpPos_lt_le {i k : ℕ} (hi : 1 ≤ i) (hk1 : jumpPos i + 1 ≤ k)
    (hk2 : k ≤ jumpPos (i + 1)) : sigma k = sigma (jumpPos i) + 1 := by
  have hlo := sigma_mono (by omega : 1 ≤ jumpPos i + 1) hk1
  have hhi := sigma_mono (by omega : 1 ≤ k) hk2
  rw [sigma_jumpPos_add_one_eq_succ hi] at hlo
  rw [sigma_jumpPos_succ hi] at hhi
  omega

/-- Uniqueness of the jump-position sequence $(n_i)_{i \ge 1}$: any strictly increasing sequence
$(m_i)_{i \ge 1}$ partitioning $\mathbb{N}_{\ge 1}$ into constant plateaus of $\sigma$ with unit
jumps agrees with `jumpPos` on all $i \ge 1$. -/
theorem jumpPos_unique {m : ℕ → ℕ} (hm1 : 1 ≤ m 1)
    (hinit : ∀ k : ℕ, 1 ≤ k → k ≤ m 1 → sigma k = sigma 1)
    (hinc : ∀ i : ℕ, 1 ≤ i → m i < m (i + 1))
    (hstep : ∀ i : ℕ, 1 ≤ i → ∀ k : ℕ, m i + 1 ≤ k → k ≤ m (i + 1) →
      sigma k = sigma (m i) + 1) :
    ∀ i : ℕ, 1 ≤ i → m i = jumpPos i := by
  have hm_ge1 : ∀ i : ℕ, 1 ≤ i → 1 ≤ m i := by
    intro i hi
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = d + 1 := ⟨i - 1, by omega⟩
    induction d with
    | zero => exact hm1
    | succ k ih =>
        have hlt := hinc (k + 1) (by omega)
        have hprev := ih (by omega)
        omega
  have hsig : ∀ i : ℕ, 1 ≤ i → sigma (m i) = (i : ℤ) + 1 := by
    intro i hi
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = d + 1 := ⟨i - 1, by omega⟩
    induction d with
    | zero =>
        rw [hinit (m 1) hm1 le_rfl, sigma_one]
        norm_num
    | succ k ih =>
        have hprev := ih (by omega)
        have hlt := hinc (k + 1) (by omega)
        have hcur := hstep (k + 1) (by omega) (m (k + 1 + 1)) (by omega) le_rfl
        push_cast at hprev ⊢
        omega
  intro i hi
  symm
  rw [jumpPos_eq_iff hi]
  refine ⟨hm_ge1 i hi, hsig i hi, ?_⟩
  have hlt := hinc i hi
  have hnext := hstep i hi (m i + 1) le_rfl (by omega)
  rw [hsig i hi] at hnext
  omega

/-- Lower bound $i \le n_i$ for all $i \ge 1$. -/
theorem le_jumpPos {i : ℕ} (hi : 1 ≤ i) : i ≤ jumpPos i := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = d + 1 := ⟨i - 1, by omega⟩
  induction d with
  | zero => exact one_le_jumpPos (by decide)
  | succ k ih =>
      have hprev := ih (by omega)
      have hlt := jumpPos_lt_jumpPos_succ (i := k + 1) (by omega)
      omega

/-- Divergence $\lim_{i \to \infty} n_i = \infty$. -/
theorem tendsto_jumpPos_atTop : Tendsto jumpPos atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨max 1 b, fun i hi ↦
    ((le_max_right 1 b).trans hi).trans (le_jumpPos ((le_max_left 1 b).trans hi))⟩

/-! ### Explicit jump positions $n_1, \dots, n_6$ and initial consecutive ratios -/

/-- Exact value $n_1 = 3$. -/
theorem jumpPos_one : jumpPos 1 = 3 := by
  rw [jumpPos_eq_iff (by decide)]
  exact ⟨by decide, by rw [sigma_three]; norm_num, by rw [sigma_four]; norm_num⟩

/-- Exact value $n_2 = 54$. -/
theorem jumpPos_two : jumpPos 2 = 54 := by
  rw [jumpPos_eq_iff (by decide)]
  exact ⟨by decide, by rw [sigma_54]; norm_num, by rw [sigma_55]; norm_num⟩

/-- Exact value $n_3 = 458$. -/
theorem jumpPos_three : jumpPos 3 = 458 := by
  rw [jumpPos_eq_iff (by decide)]
  exact ⟨by decide, by rw [sigma_458]; norm_num, by rw [sigma_459]; norm_num⟩

/-- Exact value $n_4 = 3480$. -/
theorem jumpPos_four : jumpPos 4 = 3480 := by
  rw [jumpPos_eq_iff (by decide)]
  exact ⟨by decide, by rw [sigma_3480]; norm_num, by rw [sigma_3481]; norm_num⟩

/-- Exact value $n_5 = 25867$. -/
theorem jumpPos_five : jumpPos 5 = 25867 := by
  rw [jumpPos_eq_iff (by decide)]
  exact ⟨by decide, by rw [sigma_25867]; norm_num, by rw [sigma_25868]; norm_num⟩

/-- Exact value $n_6 = 191351$. -/
theorem jumpPos_six : jumpPos 6 = 191351 := by
  rw [jumpPos_eq_iff (by decide)]
  exact ⟨by decide, by rw [sigma_191351]; norm_num, by rw [sigma_191352]; norm_num⟩

/-- For every $i \ge 1$, $3 \le n_i$. -/
theorem three_le_jumpPos {i : ℕ} (hi : 1 ≤ i) : 3 ≤ jumpPos i := by
  rw [← jumpPos_one]
  exact strictMonoOn_jumpPos.monotoneOn (by decide : (1 : ℕ) ∈ Ici 1) hi hi

/-- For every $i \ge 1$, the consecutive jump-position quotient $n_{i+1} / n_i$ is positive. -/
theorem jumpRatio_pos {i : ℕ} (hi : 1 ≤ i) : 0 < jumpRatio i := by
  rw [jumpRatio_def]
  have h1 : (0 : ℝ) < jumpPos i := by exact_mod_cast one_le_jumpPos hi
  have h2 : (0 : ℝ) < jumpPos (i + 1) := by exact_mod_cast one_le_jumpPos (i := i + 1) (by omega)
  exact div_pos h2 h1

/-- Exact ratio $n_2 / n_1 = 18$. -/
theorem jumpRatio_one : jumpRatio 1 = 18 := by
  rw [jumpRatio_def, jumpPos_two, jumpPos_one]
  norm_num

/-- Explicit bracket $8.48 < n_3 / n_2 < 8.49$. -/
theorem jumpRatio_two_bounds : (8.48 : ℝ) < jumpRatio 2 ∧ jumpRatio 2 < 8.49 := by
  rw [jumpRatio_def, jumpPos_three, jumpPos_two]
  norm_num

/-- Explicit bracket $7.59 < n_4 / n_3 < 7.6$. -/
theorem jumpRatio_three_bounds : (7.59 : ℝ) < jumpRatio 3 ∧ jumpRatio 3 < 7.6 := by
  rw [jumpRatio_def, jumpPos_four, jumpPos_three]
  norm_num

/-- Explicit bracket $7.43 < n_5 / n_4 < 7.44$. -/
theorem jumpRatio_four_bounds : (7.43 : ℝ) < jumpRatio 4 ∧ jumpRatio 4 < 7.44 := by
  rw [jumpRatio_def, jumpPos_five, jumpPos_four]
  norm_num

/-- Explicit bracket $7.39 < n_6 / n_5 < 7.40$. -/
theorem jumpRatio_five_bounds : (7.39 : ℝ) < jumpRatio 5 ∧ jumpRatio 5 < 7.40 := by
  rw [jumpRatio_def, jumpPos_six, jumpPos_five]
  norm_num

/-! ### Asymptotic analysis of $d(i)$ and $a_{\mathcal{L}}(n_i)$ -/

/-- For every $i \ge 1$, $d(i) > 0$. -/
theorem jumpD_pos {i : ℕ} (hi : 1 ≤ i) : 0 < jumpD i := by
  rw [jumpD_def]
  have hpos : (0 : ℝ) < jumpPos i := by exact_mod_cast one_le_jumpPos hi
  exact lt_max_of_lt_right (radfordDelta_pos hpos)

/-- For every $i \ge 1$, $d(i) = \delta(n_i)$ because $\delta$ is strictly decreasing on
$[e / 2, \infty)$ and $e / 2 < 3 \le n_i < n_{i+1}$. -/
theorem jumpD_eq_radfordDelta {i : ℕ} (hi : 1 ≤ i) : jumpD i = radfordDelta (jumpPos i) := by
  rw [jumpD_def]
  have he_lt3 : Real.exp 1 / 2 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hni_ge : Real.exp 1 / 2 ≤ (jumpPos i : ℝ) :=
    he_lt3.trans (by exact_mod_cast three_le_jumpPos hi)
  have hlt : (jumpPos i : ℝ) < (jumpPos (i + 1) : ℝ) := by
    exact_mod_cast jumpPos_lt_jumpPos_succ hi
  have hanti : radfordDelta (jumpPos (i + 1)) < radfordDelta (jumpPos i) :=
    strictAntiOn_radfordDelta hni_ge (hni_ge.trans hlt.le) hlt
  exact max_eq_right hanti.le

/-- Limit $\lim_{i \to \infty} d(i) = 0$. -/
theorem tendsto_jumpD_atTop : Tendsto jumpD atTop (𝓝 0) := by
  have h1 : Tendsto (fun i : ℕ ↦ radfordDelta (jumpPos i)) atTop (𝓝 0) :=
    tendsto_radfordDelta_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_jumpPos_atTop)
  exact h1.congr' (eventually_atTop.mpr ⟨1, fun i hi ↦ (jumpD_eq_radfordDelta hi).symm⟩)

/-- Lower Robbins sandwich $a_{\mathcal{L}}(n_i) + 1 < \sigma_{n_{i+1}}$ for all $i \ge 1$. -/
theorem aOf_calL_jumpPos_add_one_lt_sigma_succ {i : ℕ} (hi : 1 ≤ i) :
    aOf calL (jumpPos i) + 1 < (sigma (jumpPos (i + 1)) : ℝ) := by
  rw [sigma_jumpPos_succ hi]
  push_cast
  linarith [aOf_calL_lt_sigma (one_le_jumpPos hi)]

/-- Upper Robbins sandwich $\sigma_{n_{i+1}} < a_{\mathcal{R}}(n_i) + 2$ for all $i \ge 1$. -/
theorem sigma_succ_lt_aOf_calR_jumpPos_add_two {i : ℕ} (hi : 1 ≤ i) :
    (sigma (jumpPos (i + 1)) : ℝ) < aOf calR (jumpPos i) + 2 := by
  rw [sigma_jumpPos_succ hi]
  push_cast
  linarith [sigma_lt_aOf_calR_add_one (one_le_jumpPos hi)]

/-- Lower Robbins sandwich $a_{\mathcal{L}}(n_{i+1}) < \sigma_{n_{i+1}}$ for all $i \ge 1$. -/
theorem aOf_calL_jumpPos_succ_lt_sigma_succ {i : ℕ} (hi : 1 ≤ i) :
    aOf calL (jumpPos (i + 1)) < (sigma (jumpPos (i + 1)) : ℝ) :=
  aOf_calL_lt_sigma (one_le_jumpPos (i := i + 1) (by omega))

/-- Upper Robbins sandwich $\sigma_{n_{i+1}} < a_{\mathcal{R}}(n_{i+1}) + 1$ for all $i \ge 1$. -/
theorem sigma_succ_lt_aOf_calR_jumpPos_succ_add_one {i : ℕ} (hi : 1 ≤ i) :
    (sigma (jumpPos (i + 1)) : ℝ) < aOf calR (jumpPos (i + 1)) + 1 :=
  sigma_lt_aOf_calR_add_one (one_le_jumpPos (i := i + 1) (by omega))

/-- Consequence of the Robbins sandwich on $c = \sigma_{n_{i+1}}$: for every $i \ge 1$,
$\lvert a_{\mathcal{L}}(n_{i+1}) - (a_{\mathcal{L}}(n_i) + 1) \rvert < d(i) + 1$. -/
theorem abs_aOf_calL_jumpPos_sub_lt_jumpD_add_one {i : ℕ} (hi : 1 ≤ i) :
    |aOf calL (jumpPos (i + 1)) - (aOf calL (jumpPos i) + 1)| < jumpD i + 1 := by
  have h1 := aOf_calL_jumpPos_add_one_lt_sigma_succ hi
  have h2 := sigma_succ_lt_aOf_calR_jumpPos_add_two hi
  have h3 := aOf_calL_jumpPos_succ_lt_sigma_succ hi
  have h4 := sigma_succ_lt_aOf_calR_jumpPos_succ_add_one hi
  have hd_i : aOf calR (jumpPos i) - aOf calL (jumpPos i) ≤ jumpD i := by
    rw [← radfordDelta_def, jumpD_def]
    exact le_max_right _ _
  have hd_ip1 : aOf calR (jumpPos (i + 1)) - aOf calL (jumpPos (i + 1)) ≤ jumpD i := by
    rw [← radfordDelta_def, jumpD_def]
    exact le_max_left _ _
  rw [abs_lt]
  constructor <;> linarith

private theorem log_pi_bounds_from_alpha :
    (1.14472 : ℝ) < Real.log Real.pi ∧ Real.log Real.pi < 1.14474 := by
  have h := radfordAlpha_bounds
  rw [radfordAlpha_def] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem aOf_calL_three_lt : aOf calL 3 < 1.96 := by
  have hlog : Real.log (2 * Real.pi * 3) = Real.log 2 + Real.log 3 + Real.log Real.pi := by
    rw [show (2 : ℝ) * Real.pi * 3 = 2 * 3 * Real.pi by ring,
      Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_mul (by norm_num) (by norm_num)]
  have hlog_hi : Real.log (2 * Real.pi * 3) < 2.9365 := by
    rw [hlog]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, log_pi_bounds_from_alpha.2]
  have harg : (Real.log (2 * Real.pi * 3) / 2 + 1 / (12 * (3 : ℝ) + 1)) / 3 < 1 / 2 := by
    linarith
  have hexp_half : Real.exp (1 / 2) < 1.65 := by
    have hb := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 4) (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, abs_le] at hb
    norm_num at hb
    linarith [hb.2]
  have hcal : calL 3 < 1.65 := by
    rw [calL_eq_exp (by norm_num)]
    exact (Real.exp_lt_exp.mpr harg).trans hexp_half
  rw [aOf_def]
  linarith

private theorem radfordDelta_three_lt : radfordDelta 3 < 0.01 := by
  have hcalL_lt : calL 3 < 1.66 := by
    have h := aOf_calL_three_lt
    rw [aOf_def] at h
    linarith
  have hcalL_pos : 0 < calL 3 := calL_pos (by norm_num)
  have hcalR_eq : calR 3 = calL 3 * Real.exp (1 / 3996) := by
    rw [calR_eq_exp (by norm_num), calL_eq_exp (by norm_num), ← Real.exp_add]
    congr 1
    ring
  have hexp_le : Real.exp (1 / 3996) ≤ 3996 / 3995 := by
    have hneg : (3995 / 3996 : ℝ) ≤ Real.exp (-(1 / 3996)) := by
      have h := Real.add_one_le_exp (-(1 / 3996 : ℝ))
      linarith
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3995 / 3996) hneg
    rw [Real.exp_neg, inv_inv] at hinv
    linarith [show (3995 / 3996 : ℝ)⁻¹ = 3996 / 3995 by norm_num]
  rw [radfordDelta_def, aOf_def, aOf_def, hcalR_eq]
  nlinarith

private theorem aOf_calL_54_gt : (2.99 : ℝ) < aOf calL 54 := by
  have hlog : Real.log (2 * Real.pi * 54) = 2 * Real.log 2 + 3 * Real.log 3 + Real.log Real.pi := by
    rw [show (2 : ℝ) * Real.pi * 54 = (2 : ℝ) ^ 2 * (3 : ℝ) ^ 3 * Real.pi by ring,
      Real.log_mul (by norm_num) Real.pi_pos.ne',
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog_lo : (5.82684 : ℝ) < Real.log (2 * Real.pi * 54) := by
    rw [hlog]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, log_pi_bounds_from_alpha.1]
  have harg : (0.05398 : ℝ) < (Real.log (2 * Real.pi * 54) / 2 + 1 / (12 * (54 : ℝ) + 1)) / 54 := by
    linarith
  have hpoly : 1 + (0.05398 : ℝ) + (0.05398 : ℝ) ^ 2 / 2 ≤ Real.exp 0.05398 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (0.05398 : ℝ)) (by norm_num) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at hs
    norm_num at hs ⊢
    linarith
  have hcal : 1 + (0.05398 : ℝ) + (0.05398 : ℝ) ^ 2 / 2 < calL 54 := by
    rw [calL_eq_exp (by norm_num)]
    exact hpoly.trans_lt (Real.exp_lt_exp.mpr harg)
  rw [aOf_def]
  linarith

/-- Explicit counterexample at $i = 1$ ($n_1 = 3$, $n_2 = 54$) showing that
$a_{\mathcal{L}}(n_2) - a_{\mathcal{L}}(n_1) > 1 + d(1)$. -/
theorem one_add_jumpD_one_lt_aOf_calL_sub :
    1 + jumpD 1 < aOf calL (jumpPos 2) - aOf calL (jumpPos 1) := by
  rw [jumpD_eq_radfordDelta (by decide), jumpPos_one, jumpPos_two]
  norm_num
  linarith [aOf_calL_three_lt, aOf_calL_54_gt, radfordDelta_three_lt]

/-- Disproof of the unadjusted bound
$\lvert a_{\mathcal{L}}(n_{i+1}) - (a_{\mathcal{L}}(n_i) + 1) \rvert < d(i)$ at $i = 1$. -/
theorem not_abs_aOf_calL_jumpPos_sub_lt_jumpD_one :
    ¬ |aOf calL (jumpPos 2) - (aOf calL (jumpPos 1) + 1)| < jumpD 1 := by
  intro hlt
  have h := (abs_lt.mp hlt).2
  linarith [one_add_jumpD_one_lt_aOf_calL_sub]

/-- Sharp upper bound on the gap $(i + 1) - a_{\mathcal{L}}(n_i)$: for every $i \ge 1$,
$0 < (i + 1) - a_{\mathcal{L}}(n_i) < \delta(n_i) + \frac{1}{2 n_i}$. -/
theorem sigma_sub_aOf_calL_jumpPos_bounds {i : ℕ} (hi : 1 ≤ i) :
    0 < ((i : ℝ) + 1) - aOf calL (jumpPos i) ∧
      ((i : ℝ) + 1) - aOf calL (jumpPos i) <
        radfordDelta (jumpPos i) + 1 / (2 * (jumpPos i : ℝ)) := by
  have hn1 : 1 ≤ jumpPos i := one_le_jumpPos hi
  have hlo : aOf calL (jumpPos i) < (i : ℝ) + 1 := by
    have h := aOf_calL_lt_sigma hn1
    rw [sigma_jumpPos hi] at h
    push_cast at h
    exact h
  have hT_succ : ((jumpPos i + 1 : ℕ) : ℝ) + ((i : ℝ) + 1) ≤ radfordT (jumpPos i + 1) := by
    have h := (radfordT_bounds_sigma (jumpPos i + 1)).1
    rw [sigma_jumpPos_add_one hi] at h
    push_cast at h ⊢
    linarith
  have hS := radfordS_lt_one_add_half_div hn1
  rw [radfordS_def] at hS
  have hT_ub := radfordT_lt_add_aOf_calR hn1
  have hdiv : (1 / 2 : ℝ) / (jumpPos i : ℝ) = 1 / (2 * (jumpPos i : ℝ)) := by ring
  refine ⟨by linarith, ?_⟩
  rw [radfordDelta_def]
  push_cast at hT_succ
  linarith

/-- Sharp repaired two-sided increment bounds for $a_{\mathcal{L}}(n_{i+1}) - a_{\mathcal{L}}(n_i)$:
for every $i \ge 1$,
$1 - \left(\delta(n_{i+1}) + \frac{1}{2 n_{i+1}}\right) <
  a_{\mathcal{L}}(n_{i+1}) - a_{\mathcal{L}}(n_i) <
  1 + \left(\delta(n_i) + \frac{1}{2 n_i}\right)$. -/
theorem aOf_calL_jumpPos_sub_bounds {i : ℕ} (hi : 1 ≤ i) :
    1 - (radfordDelta (jumpPos (i + 1)) + 1 / (2 * (jumpPos (i + 1) : ℝ))) <
        aOf calL (jumpPos (i + 1)) - aOf calL (jumpPos i) ∧
      aOf calL (jumpPos (i + 1)) - aOf calL (jumpPos i) <
        1 + (radfordDelta (jumpPos i) + 1 / (2 * (jumpPos i : ℝ))) := by
  have hi_bd := sigma_sub_aOf_calL_jumpPos_bounds hi
  have hip1_bd := sigma_sub_aOf_calL_jumpPos_bounds (i := i + 1) (by omega)
  push_cast at hip1_bd
  exact ⟨by linarith [hi_bd.1, hip1_bd.2], by linarith [hi_bd.2, hip1_bd.1]⟩

/-- Repaired absolute increment bound: for every $i \ge 1$,
$\lvert a_{\mathcal{L}}(n_{i+1}) - (a_{\mathcal{L}}(n_i) + 1) \rvert <
  d(i) + \frac{1}{2 n_i}$. -/
theorem abs_aOf_calL_jumpPos_sub_lt {i : ℕ} (hi : 1 ≤ i) :
    |aOf calL (jumpPos (i + 1)) - (aOf calL (jumpPos i) + 1)| <
      jumpD i + 1 / (2 * (jumpPos i : ℝ)) := by
  have hbd := aOf_calL_jumpPos_sub_bounds hi
  have hni_pos : (0 : ℝ) < jumpPos i := by exact_mod_cast one_le_jumpPos hi
  have hlt : (jumpPos i : ℝ) < (jumpPos (i + 1) : ℝ) := by
    exact_mod_cast jumpPos_lt_jumpPos_succ hi
  have hinv_le : 1 / (2 * (jumpPos (i + 1) : ℝ)) ≤ 1 / (2 * (jumpPos i : ℝ)) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hd_i : radfordDelta (jumpPos i) ≤ jumpD i := by
    rw [jumpD_def]
    exact le_max_right _ _
  have hd_ip1 : radfordDelta (jumpPos (i + 1)) ≤ jumpD i := by
    rw [jumpD_def]
    exact le_max_left _ _
  rw [abs_lt]
  constructor <;> linarith

/-- The sequence $(a_{\mathcal{L}}(n_i))_{i \ge 1}$ is positive and strictly increasing on all of
$\mathbb{N}_{\ge 1}$. -/
theorem strictMonoOn_aOf_calL_jumpPos :
    StrictMonoOn (fun i : ℕ ↦ aOf calL (jumpPos i)) (Ici 1) := by
  intro a ha b hb hab
  have ha1 : (1 : ℝ) ≤ jumpPos a := by exact_mod_cast one_le_jumpPos ha
  have hb1 : (1 : ℝ) ≤ jumpPos b := by exact_mod_cast one_le_jumpPos hb
  have hlt : (jumpPos a : ℝ) < (jumpPos b : ℝ) := by
    exact_mod_cast strictMonoOn_jumpPos ha hb hab
  exact strictMonoOn_aOf_calL_Ici_one ha1 hb1 hlt

/-- Limit $\lim_{i \to \infty} (a_{\mathcal{L}}(n_{i+1}) - a_{\mathcal{L}}(n_i)) = 1$. -/
theorem tendsto_aOf_calL_jumpPos_sub_atTop :
    Tendsto (fun i : ℕ ↦ aOf calL (jumpPos (i + 1)) - aOf calL (jumpPos i)) atTop (𝓝 1) := by
  have herr : Tendsto (fun i : ℕ ↦ jumpD i + 1 / (2 * (jumpPos i : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun i : ℕ ↦ 1 / (2 * (jumpPos i : ℝ))) atTop (𝓝 0) := by
      have h2n : Tendsto (fun i : ℕ ↦ 2 * (jumpPos i : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp tendsto_jumpPos_atTop).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2)
      refine (tendsto_inv_atTop_zero.comp h2n).congr fun i ↦ ?_
      simp [one_div]
    simpa using tendsto_jumpD_atTop.add hinv
  have hlo : Tendsto (fun i : ℕ ↦ 1 - (jumpD i + 1 / (2 * (jumpPos i : ℝ)))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub herr
  have hhi : Tendsto (fun i : ℕ ↦ 1 + (jumpD i + 1 / (2 * (jumpPos i : ℝ)))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with i hi
    linarith [(abs_lt.mp (abs_aOf_calL_jumpPos_sub_lt hi)).1]
  · filter_upwards [eventually_ge_atTop 1] with i hi
    linarith [(abs_lt.mp (abs_aOf_calL_jumpPos_sub_lt hi)).2]

/-- Divergence $\lim_{i \to \infty} a_{\mathcal{L}}(n_i) = \infty$. -/
theorem tendsto_aOf_calL_jumpPos_atTop :
    Tendsto (fun i : ℕ ↦ aOf calL (jumpPos i)) atTop atTop := by
  have hni_top : Tendsto (fun i : ℕ ↦ (jumpPos i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_jumpPos_atTop
  have h2ni_top : Tendsto (fun i : ℕ ↦ 2 * (jumpPos i : ℝ)) atTop atTop :=
    hni_top.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hlog_top : Tendsto (fun i : ℕ ↦ Real.log (2 * (jumpPos i : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp h2ni_top
  have hql : Tendsto (fun i : ℕ ↦ radfordQL (jumpPos i)) atTop (𝓝 (1 / 2)) :=
    tendsto_radfordQL_atTop.comp hni_top
  have hprod : Tendsto (fun i : ℕ ↦ Real.log (2 * (jumpPos i : ℝ)) * radfordQL (jumpPos i))
      atTop atTop :=
    hlog_top.atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hql
  refine tendsto_atTop_mono' atTop ?_ hprod
  filter_upwards [eventually_ge_atTop 1] with i hi
  have he_le : Real.exp 1 / 2 ≤ (jumpPos i : ℝ) := by
    have h3 : (3 : ℝ) ≤ jumpPos i := by exact_mod_cast three_le_jumpPos hi
    linarith [Real.exp_one_lt_d9]
  exact (log_mul_radfordQL_lt_aOf_calL he_le).le

/-- Limit $\lim_{i \to \infty} \frac{a_{\mathcal{L}}(n_{i+1})}{a_{\mathcal{L}}(n_i)} = 1$. -/
theorem tendsto_aOf_calL_jumpPos_div_atTop :
    Tendsto (fun i : ℕ ↦ aOf calL (jumpPos (i + 1)) / aOf calL (jumpPos i)) atTop (𝓝 1) := by
  have hdiv_zero :
      Tendsto (fun i : ℕ ↦
        (aOf calL (jumpPos (i + 1)) - aOf calL (jumpPos i)) / aOf calL (jumpPos i))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_aOf_calL_jumpPos_sub_atTop.mul
        (tendsto_inv_atTop_zero.comp tendsto_aOf_calL_jumpPos_atTop)
  have h1 : Tendsto (fun i : ℕ ↦
      1 + (aOf calL (jumpPos (i + 1)) - aOf calL (jumpPos i)) / aOf calL (jumpPos i))
      atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiv_zero
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hpos : 0 < aOf calL (jumpPos i) := by
    have hge : (1 / 2 : ℝ) ≤ jumpPos i := by
      have h3 : (3 : ℝ) ≤ jumpPos i := by exact_mod_cast three_le_jumpPos hi
      linarith
    exact aOf_calL_pos hge
  field_simp [hpos.ne']
  ring

/-! ### Logarithmic envelope inequalities, $3 n_i \le n_{i+1}$, and the forward-difference bound -/

/-- Logarithmic envelope jump inequality: for every $i \ge 1$,
$\log(2 n_i) QL(n_i) + 1 < \log(2 (n_{i+1} + 1)) QR(n_{i+1} + 1)$. -/
theorem log_mul_radfordQL_add_one_lt_log_mul_radfordQR {i : ℕ} (hi : 1 ≤ i) :
    Real.log (2 * (jumpPos i : ℝ)) * radfordQL (jumpPos i) + 1 <
      Real.log (2 * ((jumpPos (i + 1) + 1 : ℕ) : ℝ)) * radfordQR (jumpPos (i + 1) + 1 : ℕ) := by
  have hni2 : 2 ≤ jumpPos i := by have := three_le_jumpPos hi; omega
  have hnip1_2 : 2 ≤ jumpPos (i + 1) + 1 := by
    have := three_le_jumpPos (i := i + 1) (by omega)
    omega
  have hlo := log_mul_radfordQL_lt_sigma hni2
  have hhi := sigma_lt_log_mul_radfordQR_add_one hnip1_2
  have hsig : (sigma (jumpPos (i + 1) + 1) : ℝ) = (sigma (jumpPos i) : ℝ) + 2 := by
    exact_mod_cast (sigma_jumpPos_succ_add_one hi).2
  linarith

/-- Growth-function jump inequality: for every $i \ge 1$,
$\log(2 n_i) QL(n_i) < F(n_{i+1} + 1)$. -/
theorem log_mul_radfordQL_lt_radfordF_succ {i : ℕ} (hi : 1 ≤ i) :
    Real.log (2 * (jumpPos i : ℝ)) * radfordQL (jumpPos i) <
      radfordF ((jumpPos (i + 1) + 1 : ℕ) : ℝ) := by
  have h := log_mul_radfordQL_add_one_lt_log_mul_radfordQR hi
  have hx : (1 / 2 : ℝ) < ((jumpPos (i + 1) + 1 : ℕ) : ℝ) := by
    have := three_le_jumpPos (i := i + 1) (by omega)
    have : (3 : ℝ) ≤ ((jumpPos (i + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ _)
    linarith
  rw [log_mul_radfordQR_eq_one_add hx] at h
  rw [radfordF_def, ← mul_div_assoc]
  linarith

/-- Threshold jump inequality: for every $i \ge 1$ with $216 \le n_i$,
$F(3 n_i) < \log(2 n_i) QL(n_i) < F(n_{i+1} + 1)$. -/
theorem radfordF_three_mul_lt_radfordF_succ {i : ℕ} (hi : 1 ≤ i) (h216 : 216 ≤ jumpPos i) :
    radfordF (3 * (jumpPos i : ℝ)) < Real.log (2 * (jumpPos i : ℝ)) * radfordQL (jumpPos i) ∧
      Real.log (2 * (jumpPos i : ℝ)) * radfordQL (jumpPos i) <
        radfordF ((jumpPos (i + 1) + 1 : ℕ) : ℝ) := by
  have hx : (215.30655 : ℝ) ≤ jumpPos i := by
    have : (216 : ℝ) ≤ jumpPos i := by exact_mod_cast h216
    linarith
  have hpos : (0 : ℝ) < jumpPos i := by linarith
  have h1 := radfordF_three_mul_lt_radfordH_log hx
  rw [radfordH_log_two_mul hpos] at h1
  have hq_eq : Real.log Real.pi / 2 +
      Real.log (2 * (jumpPos i : ℝ)) * (((jumpPos i : ℝ) + Real.log Real.pi / 2) /
        (2 * (jumpPos i : ℝ))) =
      Real.log (2 * (jumpPos i : ℝ)) * radfordQL (jumpPos i) := by
    rw [log_mul_radfordQL_eq (by linarith), radfordAlpha_def]
  rw [hq_eq] at h1
  exact ⟨h1, log_mul_radfordQL_lt_radfordF_succ hi⟩

/-- Growth inequality $3 n_i \le n_{i+1}$ for every $i \ge 1$ with $n_i \ge 216$. -/
theorem three_mul_jumpPos_le_of_ge_216 {i : ℕ} (hi : 1 ≤ i) (h216 : 216 ≤ jumpPos i) :
    3 * jumpPos i ≤ jumpPos (i + 1) := by
  have hchain := radfordF_three_mul_lt_radfordF_succ hi h216
  have hlt_F : radfordF (3 * (jumpPos i : ℝ)) < radfordF ((jumpPos (i + 1) + 1 : ℕ) : ℝ) :=
    hchain.1.trans hchain.2
  have hmem1 : (3 * (jumpPos i : ℝ)) ∈ Ici (2.7684 : ℝ) := by
    have : (216 : ℝ) ≤ jumpPos i := by exact_mod_cast h216
    change (2.7684 : ℝ) ≤ 3 * (jumpPos i : ℝ)
    linarith
  have hmem2 : (((jumpPos (i + 1) + 1 : ℕ) : ℝ)) ∈ Ici (2.7684 : ℝ) := by
    have hlt := jumpPos_lt_jumpPos_succ hi
    have : (216 : ℝ) ≤ ((jumpPos (i + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 216 ≤ jumpPos (i + 1) + 1)
    change (2.7684 : ℝ) ≤ ((jumpPos (i + 1) + 1 : ℕ) : ℝ)
    linarith
  have hlt_real : (3 * (jumpPos i : ℝ)) < ((jumpPos (i + 1) + 1 : ℕ) : ℝ) := by
    by_contra hle
    push Not at hle
    exact (strictMonoOn_radfordF_Ici_27684.monotoneOn hmem2 hmem1 hle).not_gt hlt_F
  have hlt_nat : 3 * jumpPos i < jumpPos (i + 1) + 1 := by
    have : ((3 * jumpPos i : ℕ) : ℝ) < ((jumpPos (i + 1) + 1 : ℕ) : ℝ) := by
      push_cast at hlt_real ⊢
      exact hlt_real
    exact_mod_cast this
  omega

/-- For every $i \ge 1$, $3 n_i \le n_{i+1}$. -/
theorem three_mul_jumpPos_le {i : ℕ} (hi : 1 ≤ i) : 3 * jumpPos i ≤ jumpPos (i + 1) := by
  by_cases hi1 : i = 1
  · subst hi1
    rw [jumpPos_one, jumpPos_two]
    decide
  · by_cases hi2 : i = 2
    · subst hi2
      rw [jumpPos_two, jumpPos_three]
      decide
    · have hi3 : 3 ≤ i := by omega
      have hge3 : jumpPos 3 ≤ jumpPos i :=
        strictMonoOn_jumpPos.monotoneOn (by decide : (3 : ℕ) ∈ Ici 1) hi hi3
      rw [jumpPos_three] at hge3
      exact three_mul_jumpPos_le_of_ge_216 hi (by omega)

/-- For every $i \ge 1$, $\frac{n_{i+1}}{n_i} \ge 3$. -/
theorem three_le_jumpRatio {i : ℕ} (hi : 1 ≤ i) : (3 : ℝ) ≤ jumpRatio i := by
  rw [jumpRatio_def, le_div_iff₀ (by exact_mod_cast one_le_jumpPos hi)]
  exact_mod_cast three_mul_jumpPos_le hi

/-- Sharper forward-difference ratio bound derived from $S_n < 1 + \frac{1}{2n}$: for every
$i \ge 1$, $e^{2 - 1 / n_i} < \frac{n_{i+1}}{n_i}$. -/
theorem exp_two_sub_inv_jumpPos_lt_jumpRatio {i : ℕ} (hi : 1 ≤ i) :
    Real.exp (2 - 1 / (jumpPos i : ℝ)) < jumpRatio i := by
  let a : ℕ := jumpPos i
  let b : ℕ := jumpPos (i + 1)
  have ha3 : 3 ≤ a := three_le_jumpPos hi
  have hab : a < b := jumpPos_lt_jumpPos_succ hi
  have hTa : radfordT a - (a : ℝ) < (i : ℝ) + 1 := by
    have h := (radfordT_bounds_sigma a).2
    rw [show a = jumpPos i from rfl, sigma_jumpPos hi] at h
    push_cast at h
    linarith
  have hTb : (i : ℝ) + 2 ≤ radfordT (b + 1) - ((b + 1 : ℕ) : ℝ) := by
    have h := (radfordT_bounds_sigma (b + 1)).1
    rw [show b = jumpPos (i + 1) from rfl, sigma_jumpPos_add_one (i := i + 1) (by omega)] at h
    push_cast at h ⊢
    linarith
  have htele :
      (radfordT (b + 1) - ((b + 1 : ℕ) : ℝ)) - (radfordT a - (a : ℝ)) =
        ∑ k ∈ Finset.Ico a (b + 1), (radfordS k - 1) := by
    have hsum := Finset.sum_Ico_eq_sub (fun k : ℕ ↦ radfordT k - (k : ℝ))
      (by omega : a ≤ b + 1)
    have hrec : ∀ n : ℕ, ∑ k ∈ Finset.range n, (radfordS k - 1) =
        (radfordT n - (n : ℝ)) - (radfordT 0 - 0) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
          rw [Finset.sum_range_succ, ih, radfordS_def]
          push_cast
          ring
    have hsub := Finset.sum_Ico_eq_sub (fun k : ℕ ↦ radfordS k - 1) (by omega : a ≤ b + 1)
    rw [hsub, hrec (b + 1), hrec a]
    ring
  have hsum_lt :
      ∑ k ∈ Finset.Ico a (b + 1), (radfordS k - 1) <
        ∑ k ∈ Finset.Ico a (b + 1), (1 / (2 * (k : ℝ))) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ ?_
    intro k hk
    have hk1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
    have hS := radfordS_lt_one_add_half_div hk1
    rw [show (1 / 2 : ℝ) / (k : ℝ) = 1 / (2 * (k : ℝ)) by ring] at hS
    linarith
  have hsplit_sum :
      ∑ k ∈ Finset.Ico a (b + 1), (1 / (2 * (k : ℝ))) =
        1 / (2 * (a : ℝ)) + (1 / 2) * ∑ k ∈ Finset.Ico (a + 1) (b + 1), (1 / (k : ℝ)) := by
    have hcons : Finset.Ico a (b + 1) = insert a (Finset.Ico (a + 1) (b + 1)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hcons, Finset.sum_insert (by simp), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hlog_step : ∀ k ∈ Finset.Ico (a + 1) (b + 1),
      (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hkm_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hdiv_pos : 0 < ((k - 1 : ℕ) : ℝ) / (k : ℝ) := div_pos hkm_pos hk_pos
    have hle := Real.log_le_sub_one_of_pos hdiv_pos
    have hsub : ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      field_simp [hk_pos.ne']
      ring
    rw [Real.log_div hkm_pos.ne' hk_pos.ne', hsub] at hle
    linarith
  have hlog_sum :
      ∑ k ∈ Finset.Ico (a + 1) (b + 1), (1 / (k : ℝ)) ≤
        Real.log (b : ℝ) - Real.log (a : ℝ) := by
    have h1 := Finset.sum_le_sum hlog_step
    have htele_log :
        ∑ k ∈ Finset.Ico (a + 1) (b + 1), (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
          Real.log (b : ℝ) - Real.log (a : ℝ) := by
      have hrec : ∀ n : ℕ, 1 ≤ n →
          ∑ k ∈ Finset.Ico 1 (n + 1), (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
            Real.log (n : ℝ) - Real.log 0 := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
            by_cases hm : m = 0
            · subst hm
              simp
            · have hm1 : 1 ≤ m := by omega
              have hsplit_ico : Finset.Ico 1 (m + 1 + 1) =
                  insert (m + 1) (Finset.Ico 1 (m + 1)) := by
                ext x
                simp only [Finset.mem_Ico, Finset.mem_insert]
                omega
              rw [hsplit_ico, Finset.sum_insert (by simp), ih hm1]
              have hsub1 : m + 1 - 1 = m := by omega
              rw [hsub1]
              ring
      have hunion : Finset.Ico 1 (b + 1) =
          Finset.Ico 1 (a + 1) ∪ Finset.Ico (a + 1) (b + 1) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Ico 1 (a + 1)) (Finset.Ico (a + 1) (b + 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_Ico] at hx1 hx2
        omega
      have hsum_union := Finset.sum_union hdisj (f := fun k : ℕ ↦
        Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ))
      rw [← hunion, hrec b (by omega), hrec a (by omega)] at hsum_union
      linarith
    linarith
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hlog_gt : 2 - 1 / (a : ℝ) < Real.log ((b : ℝ) / (a : ℝ)) := by
    rw [Real.log_div hb_pos.ne' ha_pos.ne']
    have h1_lt : (1 : ℝ) < 1 / (2 * (a : ℝ)) + (1 / 2) * (Real.log (b : ℝ) - Real.log (a : ℝ)) := by
      linarith
    have hhalf : 1 / (2 * (a : ℝ)) = (1 / 2) * (1 / (a : ℝ)) := by ring
    linarith
  have hexp_lt := Real.exp_lt_exp.mpr hlog_gt
  rw [Real.exp_log (div_pos hb_pos ha_pos)] at hexp_lt
  simpa [jumpRatio_def, a, b] using hexp_lt

/-- Implication from $n \ge 4$ and $\sigma_n = \ell + 1$: one has $\sigma_n = \sigma_{n_\ell}$,
$2 \le \ell$, and $n_{\ell - 1} < n$. -/
theorem jumpPos_pred_lt_of_four_le {n ℓ : ℕ} (hn : 4 ≤ n) (hℓ : sigma n = (ℓ : ℤ) + 1) :
    sigma n = sigma (jumpPos ℓ) ∧ 2 ≤ ℓ ∧ jumpPos (ℓ - 1) < n := by
  have hsig_ge3 : 3 ≤ sigma n := by
    have h := sigma_mono (by decide : 1 ≤ 4) hn
    rw [sigma_four] at h
    exact h
  have hℓ2 : 2 ≤ ℓ := by omega
  have hsig_eq : sigma n = sigma (jumpPos ℓ) := by
    rw [hℓ, sigma_jumpPos (by omega)]
  have hgt : jumpPos (ℓ - 1) < n := by
    by_contra hle
    push Not at hle
    have hmono := sigma_mono (by omega : 1 ≤ n) hle
    rw [hℓ, sigma_jumpPos (by omega)] at hmono
    omega
  exact ⟨hsig_eq, hℓ2, hgt⟩

/-! ### Sharp Robbins inversion bracket for $n_i$ and proof of Radford's quotient conjecture -/

/-- Sharp lower Robbins inversion bound for jump positions: for every $i \ge 3$,
$e^{2(i + 1)} / (2\pi) - (i + 1)^2 - 2 < n_i$. -/
theorem exp_div_two_pi_sub_sq_sub_two_lt_jumpPos {i : ℕ} (hi : 3 ≤ i) :
    Real.exp (2 * ((i + 1 : ℕ) : ℝ)) / (2 * Real.pi) - ((i + 1 : ℕ) : ℝ) ^ 2 - 2 <
      (jumpPos i : ℝ) := by
  have hm : 4 ≤ i + 1 := by omega
  by_contra hle
  push Not at hle
  have hnp1 : ((jumpPos i + 1 : ℕ) : ℝ) ≤
      Real.exp (2 * ((i + 1 : ℕ) : ℝ)) / (2 * Real.pi) - ((i + 1 : ℕ) : ℝ) ^ 2 - 1 := by
    push_cast at hle ⊢
    linarith
  have hsig_le := sigma_le_of_le_exp_sub_sq_sub_one hm (by omega : 1 ≤ jumpPos i + 1) hnp1
  rw [sigma_jumpPos_add_one (by omega)] at hsig_le
  push_cast at hsig_le
  omega

/-- Sharp upper Robbins inversion bound for jump positions: for every $i \ge 3$,
$n_i < e^{2(i + 1)} / (2\pi) - (i + 1)^2$. -/
theorem jumpPos_lt_exp_div_two_pi_sub_sq {i : ℕ} (hi : 3 ≤ i) :
    (jumpPos i : ℝ) < Real.exp (2 * ((i + 1 : ℕ) : ℝ)) / (2 * Real.pi) - ((i + 1 : ℕ) : ℝ) ^ 2 := by
  have hm : 4 ≤ i + 1 := by omega
  by_contra hle
  push Not at hle
  have hsig_gt := lt_sigma_of_exp_sub_sq_le hm hle
  rw [sigma_jumpPos (by omega)] at hsig_gt
  push_cast at hsig_gt
  omega

/-- Strict log-concavity $n_i n_{i+2} < n_{i+1}^2$ of the jump-position sequence for all
$i \ge 1$. -/
theorem jumpPos_mul_lt_sq_succ {i : ℕ} (hi : 1 ≤ i) :
    jumpPos i * jumpPos (i + 2) < jumpPos (i + 1) ^ 2 := by
  by_cases hi1 : i = 1
  · subst hi1
    rw [jumpPos_one, jumpPos_two, jumpPos_three]
    decide
  · by_cases hi2 : i = 2
    · subst hi2
      rw [jumpPos_two, jumpPos_three, jumpPos_four]
      decide
    · have hi3 : 3 ≤ i := by omega
      let m : ℕ := i + 1
      have hm4 : 4 ≤ m := by omega
      let A : ℝ := Real.exp (2 * (m : ℝ)) / (2 * Real.pi)
      let E : ℝ := Real.exp 2
      have hA_pos : 0 < A := by positivity
      have hE_gt7 : 7 < E := by
        dsimp [E]
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have he := Real.exp_one_gt_d9
        nlinarith
      have hhi0 : (jumpPos i : ℝ) < A - (m : ℝ) ^ 2 := by
        simpa [m, A] using jumpPos_lt_exp_div_two_pi_sub_sq hi3
      have hlo1 : E * A - ((m : ℝ) + 1) ^ 2 - 2 < (jumpPos (i + 1) : ℝ) := by
        have h := exp_div_two_pi_sub_sq_sub_two_lt_jumpPos (i := i + 1) (by omega)
        have hEA : Real.exp (2 * (((i + 1 + 1 : ℕ) : ℝ))) / (2 * Real.pi) = E * A := by
          dsimp [E, A, m]
          rw [show (2 * ((i + 1 + 1 : ℕ) : ℝ)) = 2 + 2 * ((i + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.exp_add]
          ring
        rw [hEA] at h
        have hm1 : (((i + 1 + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by dsimp [m]; push_cast; ring
        rwa [hm1] at h
      have hhi2 : (jumpPos (i + 2) : ℝ) < E ^ 2 * A - ((m : ℝ) + 2) ^ 2 := by
        have h := jumpPos_lt_exp_div_two_pi_sub_sq (i := i + 2) (by omega)
        have hE2A : Real.exp (2 * (((i + 2 + 1 : ℕ) : ℝ))) / (2 * Real.pi) = E ^ 2 * A := by
          dsimp [E, A, m]
          rw [show (2 * ((i + 2 + 1 : ℕ) : ℝ)) = 2 + (2 + 2 * ((i + 1 : ℕ) : ℝ)) by
            push_cast; ring, Real.exp_add, Real.exp_add]
          ring
        rw [hE2A] at h
        have hm2 : (((i + 2 + 1 : ℕ) : ℝ)) = (m : ℝ) + 2 := by dsimp [m]; push_cast; ring
        rwa [hm2] at h
      have hlo1_pos : 0 < E * A - ((m : ℝ) + 1) ^ 2 - 2 := by
        have h1 := one_le_exp_div_two_pi_sub_sq_sub_one (m := m + 1) (by omega)
        have hEA : Real.exp (2 * ((m + 1 : ℕ) : ℝ)) / (2 * Real.pi) = E * A := by
          dsimp [E, A]
          rw [show (2 * ((m + 1 : ℕ) : ℝ)) = 2 + 2 * (m : ℝ) by push_cast; ring, Real.exp_add]
          ring
        rw [hEA] at h1
        push_cast at h1
        have : 0 < (jumpPos (i + 1) : ℝ) := by
          exact_mod_cast one_le_jumpPos (i := i + 1) (by omega)
        have h1' : 1 ≤ E * A - ((m : ℝ) + 1) ^ 2 - 1 := h1
        have h1'' := one_le_exp_div_two_pi_sub_sq_sub_one hm4
        -- Check `E * A - (m + 1)^2 - 2 > 0` using `E * A > 7 * A > 7 * (m^2 + 2)`:
        have hA_gt : (m : ℝ) ^ 2 + 2 ≤ A := by dsimp [A]; linarith
        have hm4_real : (4 : ℝ) ≤ m := by exact_mod_cast hm4
        nlinarith
      let d : ℝ := (m : ℝ) - 4
      let s : ℝ := E - 7
      have hd : 0 ≤ d := by
        have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
        dsimp [d]
        linarith
      have hs : 0 < s := by dsimp [s]; linarith
      have hquad :
          (A - (m : ℝ) ^ 2) * (E ^ 2 * A - ((m : ℝ) + 2) ^ 2) <
            (E * A - ((m : ℝ) + 1) ^ 2 - 2) ^ 2 := by
        have hident :
            (E * A - ((m : ℝ) + 1) ^ 2 - 2) ^ 2 -
              (A - (m : ℝ) ^ 2) * (E ^ 2 * A - ((m : ℝ) + 2) ^ 2) =
              A * (d ^ 2 * s ^ 2 + 12 * d ^ 2 * s + 36 * d ^ 2 + 8 * d * s ^ 2 + 92 * d * s +
                264 * d + 16 * s ^ 2 + 170 * s + 442) + (6 * (m : ℝ) ^ 2 + 12 * (m : ℝ) + 9) := by
          dsimp [d, s]
          ring
        have hpos :
            0 < A * (d ^ 2 * s ^ 2 + 12 * d ^ 2 * s + 36 * d ^ 2 + 8 * d * s ^ 2 + 92 * d * s +
                264 * d + 16 * s ^ 2 + 170 * s + 442) + (6 * (m : ℝ) ^ 2 + 12 * (m : ℝ) + 9) := by
          positivity
        linarith
      have hprod_lt : (jumpPos i : ℝ) * (jumpPos (i + 2) : ℝ) < (jumpPos (i + 1) : ℝ) ^ 2 := by
        have hn0_pos : (0 : ℝ) < jumpPos i := by exact_mod_cast one_le_jumpPos hi
        have hn2_pos : (0 : ℝ) < jumpPos (i + 2) := by
          exact_mod_cast one_le_jumpPos (i := i + 2) (by omega)
        have hmul1 : (jumpPos i : ℝ) * (jumpPos (i + 2) : ℝ) <
            (A - (m : ℝ) ^ 2) * (E ^ 2 * A - ((m : ℝ) + 2) ^ 2) :=
          mul_lt_mul'' hhi0 hhi2 hn0_pos.le hn2_pos.le
        have hsq : (E * A - ((m : ℝ) + 1) ^ 2 - 2) ^ 2 < (jumpPos (i + 1) : ℝ) ^ 2 := by
          nlinarith
        exact hmul1.trans (hquad.trans hsq)
      have hcast : ((jumpPos i * jumpPos (i + 2) : ℕ) : ℝ) < ((jumpPos (i + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast
        exact hprod_lt
      exact_mod_cast hcast

/-- One-step strict decrease $\frac{n_{i+2}}{n_{i+1}} < \frac{n_{i+1}}{n_i}$ for all $i \ge 1$. -/
theorem jumpRatio_succ_lt {i : ℕ} (hi : 1 ≤ i) : jumpRatio (i + 1) < jumpRatio i := by
  rw [jumpRatio_def, jumpRatio_def]
  have h1 : (0 : ℝ) < jumpPos i := by exact_mod_cast one_le_jumpPos hi
  have h2 : (0 : ℝ) < jumpPos (i + 1) := by exact_mod_cast one_le_jumpPos (i := i + 1) (by omega)
  rw [div_lt_div_iff₀ h2 h1]
  have hnat : ((jumpPos i * jumpPos (i + 2) : ℕ) : ℝ) < ((jumpPos (i + 1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast jumpPos_mul_lt_sq_succ hi
  push_cast at hnat
  nlinarith

/-- Strict decrease of the quotient sequence $\left(\frac{n_{i+1}}{n_i}\right)_{i \ge 1}$. -/
theorem strictAntiOn_jumpRatio : StrictAntiOn jumpRatio (Ici 1) := by
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  clear hb hab
  induction d with
  | zero => exact jumpRatio_succ_lt ha1
  | succ k ih =>
      exact (jumpRatio_succ_lt (i := a + (k + 1)) (by omega)).trans ih

private theorem tendsto_sq_div_exp_div_two_pi :
    Tendsto (fun i : ℕ ↦
      ((i + 1 : ℕ) : ℝ) ^ 2 / (Real.exp (2 * ((i + 1 : ℕ) : ℝ)) / (2 * Real.pi)))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun i : ℕ ↦ 3 * Real.pi / (2 * ((i + 1 : ℕ) : ℝ))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with i _
    have hm_pos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
    have hpow := Real.pow_div_factorial_le_exp (2 * ((i + 1 : ℕ) : ℝ)) (by positivity) 3
    have hpow' : 4 * ((i + 1 : ℕ) : ℝ) ^ 3 / 3 ≤ Real.exp (2 * ((i + 1 : ℕ) : ℝ)) := by
      have : (2 * ((i + 1 : ℕ) : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) =
          4 * ((i + 1 : ℕ) : ℝ) ^ 3 / 3 := by
        norm_num [Nat.factorial]
        ring
      linarith
    rw [Real.norm_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul : 3 * Real.pi * (4 * ((i + 1 : ℕ) : ℝ) ^ 3 / 3) ≤
        3 * Real.pi * Real.exp (2 * ((i + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow' (by positivity)
    have hsimp : ((i + 1 : ℕ) : ℝ) ^ 2 * (2 * ((i + 1 : ℕ) : ℝ)) =
        2 * ((i + 1 : ℕ) : ℝ) ^ 3 := by ring
    have hdiv : 3 * Real.pi * (Real.exp (2 * ((i + 1 : ℕ) : ℝ)) / (2 * Real.pi)) =
        (3 / 2 : ℝ) * Real.exp (2 * ((i + 1 : ℕ) : ℝ)) := by
      field_simp [hpi.ne']
    rw [hdiv, hsimp]
    linarith
  · have hnat : Tendsto (fun i : ℕ ↦ 2 * ((i + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2)
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnat)

private theorem tendsto_inv_exp_div_two_pi :
    Tendsto (fun i : ℕ ↦
      (1 : ℝ) / (Real.exp (2 * ((i + 1 : ℕ) : ℝ)) / (2 * Real.pi)))
      atTop (𝓝 0) := by
  have hexp : Tendsto (fun i : ℕ ↦ Real.exp (2 * ((i + 1 : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 2))
  have hA : Tendsto (fun i : ℕ ↦ Real.exp (2 * ((i + 1 : ℕ) : ℝ)) / (2 * Real.pi))
      atTop atTop :=
    hexp.atTop_div_const (by positivity)
  refine (tendsto_inv_atTop_zero.comp hA).congr fun i ↦ ?_
  simp [one_div]

/-- Limit $\lim_{i \to \infty} \frac{n_{i+1}}{n_i} = e^2$. -/
theorem tendsto_jumpRatio_atTop : Tendsto jumpRatio atTop (𝓝 (Real.exp 2)) := by
  let A : ℕ → ℝ := fun i ↦ Real.exp (2 * ((i + 1 : ℕ) : ℝ)) / (2 * Real.pi)
  let r0 : ℕ → ℝ := fun i ↦ ((i + 1 : ℕ) : ℝ) ^ 2 / A i
  let r1 : ℕ → ℝ := fun i ↦ (((i + 2 : ℕ) : ℝ) ^ 2 + 2) / A i
  let r2 : ℕ → ℝ := fun i ↦ (((i + 2 : ℕ) : ℝ) ^ 2) / A i
  let r3 : ℕ → ℝ := fun i ↦ (((i + 1 : ℕ) : ℝ) ^ 2 + 2) / A i
  have hr0 : Tendsto r0 atTop (𝓝 0) := tendsto_sq_div_exp_div_two_pi
  have hinv : Tendsto (fun i : ℕ ↦ 1 / A i) atTop (𝓝 0) := tendsto_inv_exp_div_two_pi
  have hr3 : Tendsto r3 atTop (𝓝 0) := by
    have h : Tendsto (fun i : ℕ ↦ r0 i + 2 * (1 / A i)) atTop (𝓝 0) := by
      simpa using hr0.add (tendsto_const_nhds.mul hinv)
    refine h.congr fun i ↦ ?_
    dsimp [r0, r3]
    ring
  have hr2 : Tendsto r2 atTop (𝓝 0) := by
    have h : Tendsto (fun i : ℕ ↦ Real.exp 2 * r0 (i + 1)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hr0.comp (tendsto_add_atTop_nat 1))
    refine h.congr fun i ↦ ?_
    dsimp [r0, r2, A]
    rw [show (i + 1 + 1 : ℕ) = i + 2 by omega]
    rw [show (2 * ((i + 2 : ℕ) : ℝ)) = 2 + 2 * ((i + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.exp_add]
    field_simp [(Real.exp_pos 2).ne', (Real.exp_pos _).ne', Real.pi_pos.ne']
  have hr1 : Tendsto r1 atTop (𝓝 0) := by
    have h : Tendsto (fun i : ℕ ↦ r2 i + 2 * (1 / A i)) atTop (𝓝 0) := by
      simpa using hr2.add (tendsto_const_nhds.mul hinv)
    refine h.congr fun i ↦ ?_
    dsimp [r1, r2]
    ring
  have hlo : Tendsto (fun i : ℕ ↦ (Real.exp 2 - r1 i) / (1 - r0 i)) atTop (𝓝 (Real.exp 2)) := by
    have hnum : Tendsto (fun i : ℕ ↦ Real.exp 2 - r1 i) atTop (𝓝 (Real.exp 2 - 0)) :=
      tendsto_const_nhds.sub hr1
    have hden : Tendsto (fun i : ℕ ↦ 1 - r0 i) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hr0
    have hdiv : Tendsto (fun i : ℕ ↦ (Real.exp 2 - r1 i) / (1 - r0 i)) atTop
        (𝓝 ((Real.exp 2 - 0) / (1 - 0))) :=
      (hnum.div hden (by norm_num)).congr (fun _ ↦ Pi.div_apply _ _ _)
    simpa only [sub_zero, div_one] using hdiv
  have hhi : Tendsto (fun i : ℕ ↦ (Real.exp 2 - r2 i) / (1 - r3 i)) atTop (𝓝 (Real.exp 2)) := by
    have hnum : Tendsto (fun i : ℕ ↦ Real.exp 2 - r2 i) atTop (𝓝 (Real.exp 2 - 0)) :=
      tendsto_const_nhds.sub hr2
    have hden : Tendsto (fun i : ℕ ↦ 1 - r3 i) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hr3
    have hdiv : Tendsto (fun i : ℕ ↦ (Real.exp 2 - r2 i) / (1 - r3 i)) atTop
        (𝓝 ((Real.exp 2 - 0) / (1 - 0))) :=
      (hnum.div hden (by norm_num)).congr (fun _ ↦ Pi.div_apply _ _ _)
    simpa only [sub_zero, div_one] using hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with i hi
    have hA_pos : 0 < A i := by dsimp [A]; positivity
    have hEA : Real.exp (2 * ((i + 1 + 1 : ℕ) : ℝ)) / (2 * Real.pi) = Real.exp 2 * A i := by
      dsimp [A]
      rw [show (2 * ((i + 1 + 1 : ℕ) : ℝ)) = 2 + 2 * ((i + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.exp_add]
      ring
    have hlo_ip1 : Real.exp 2 * A i - ((i + 2 : ℕ) : ℝ) ^ 2 - 2 < (jumpPos (i + 1) : ℝ) := by
      have h := exp_div_two_pi_sub_sq_sub_two_lt_jumpPos (i := i + 1) (by omega)
      rw [hEA, show (i + 1 + 1 : ℕ) = i + 2 by omega] at h
      exact h
    have hhi_i : (jumpPos i : ℝ) < A i - ((i + 1 : ℕ) : ℝ) ^ 2 :=
      jumpPos_lt_exp_div_two_pi_sub_sq hi
    have hni_pos : (0 : ℝ) < jumpPos i := by exact_mod_cast one_le_jumpPos (by omega)
    have hden_pos : 0 < A i - ((i + 1 : ℕ) : ℝ) ^ 2 := hni_pos.trans hhi_i
    have hrew : (Real.exp 2 - r1 i) / (1 - r0 i) =
        (Real.exp 2 * A i - ((i + 2 : ℕ) : ℝ) ^ 2 - 2) / (A i - ((i + 1 : ℕ) : ℝ) ^ 2) := by
      have h1r0 : 1 - r0 i = (A i - ((i + 1 : ℕ) : ℝ) ^ 2) / A i := by
        dsimp [r0]
        field_simp [hA_pos.ne']
      have hnum : Real.exp 2 - r1 i = (Real.exp 2 * A i - ((i + 2 : ℕ) : ℝ) ^ 2 - 2) / A i := by
        dsimp [r1]
        field_simp [hA_pos.ne']
        ring
      rw [hnum, h1r0, div_div_div_cancel_right₀ hA_pos.ne']
    rw [hrew, jumpRatio_def]
    have h1 := div_le_div_of_nonneg_right hlo_ip1.le hden_pos.le
    have h2 := div_le_div_of_nonneg_left
      (by positivity : (0 : ℝ) ≤ jumpPos (i + 1)) hni_pos hhi_i.le
    exact h1.trans h2
  · filter_upwards [eventually_ge_atTop 3] with i hi
    have hA_pos : 0 < A i := by dsimp [A]; positivity
    have hEA : Real.exp (2 * ((i + 1 + 1 : ℕ) : ℝ)) / (2 * Real.pi) = Real.exp 2 * A i := by
      dsimp [A]
      rw [show (2 * ((i + 1 + 1 : ℕ) : ℝ)) = 2 + 2 * ((i + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.exp_add]
      ring
    have hhi_ip1 : (jumpPos (i + 1) : ℝ) < Real.exp 2 * A i - ((i + 2 : ℕ) : ℝ) ^ 2 := by
      have h := jumpPos_lt_exp_div_two_pi_sub_sq (i := i + 1) (by omega)
      rw [hEA, show (i + 1 + 1 : ℕ) = i + 2 by omega] at h
      exact h
    have hlo_i : A i - ((i + 1 : ℕ) : ℝ) ^ 2 - 2 < (jumpPos i : ℝ) :=
      exp_div_two_pi_sub_sq_sub_two_lt_jumpPos hi
    have hden_pos : 0 < A i - ((i + 1 : ℕ) : ℝ) ^ 2 - 2 := by
      have hm4 : (4 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ i + 1)
      have hpow := Real.pow_div_factorial_le_exp (2 * ((i + 1 : ℕ) : ℝ)) (by positivity) 4
      have h4 : (2 * ((i + 1 : ℕ) : ℝ)) ^ 4 / (Nat.factorial 4 : ℝ) =
          2 * ((i + 1 : ℕ) : ℝ) ^ 4 / 3 := by
        norm_num [Nat.factorial]
        ring
      have hpi4 : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
      have hA_lb : ((i + 1 : ℕ) : ℝ) ^ 4 / 12 < A i := by
        dsimp [A]
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        have h1 : 2 * ((i + 1 : ℕ) : ℝ) ^ 4 / 3 ≤ Real.exp (2 * ((i + 1 : ℕ) : ℝ)) := by
          linarith
        have hm4_pos : 0 < ((i + 1 : ℕ) : ℝ) ^ 4 := by positivity
        nlinarith [Real.pi_pos, hpi4]
      have hm2_ge : (16 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hm2_le : ((i + 1 : ℕ) : ℝ) ^ 2 * 16 ≤ ((i + 1 : ℕ) : ℝ) ^ 4 := by
        have hsq : ((i + 1 : ℕ) : ℝ) ^ 4 = ((i + 1 : ℕ) : ℝ) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ 2 := by ring
        rw [hsq]
        nlinarith
      nlinarith
    have hrew : (Real.exp 2 - r2 i) / (1 - r3 i) =
        (Real.exp 2 * A i - ((i + 2 : ℕ) : ℝ) ^ 2) / (A i - ((i + 1 : ℕ) : ℝ) ^ 2 - 2) := by
      have h1r3 : 1 - r3 i = (A i - ((i + 1 : ℕ) : ℝ) ^ 2 - 2) / A i := by
        dsimp [r3]
        field_simp [hA_pos.ne']
        ring
      have hnum : Real.exp 2 - r2 i = (Real.exp 2 * A i - ((i + 2 : ℕ) : ℝ) ^ 2) / A i := by
        dsimp [r2]
        field_simp [hA_pos.ne']
      rw [hnum, h1r3, div_div_div_cancel_right₀ hA_pos.ne']
    rw [hrew, jumpRatio_def]
    have h1 := div_le_div_of_nonneg_right hhi_ip1.le (by positivity : (0 : ℝ) ≤ jumpPos i)
    have hnum_nonneg : 0 ≤ Real.exp 2 * A i - ((i + 2 : ℕ) : ℝ) ^ 2 :=
      le_trans (by positivity : (0 : ℝ) ≤ jumpPos (i + 1)) hhi_ip1.le
    have h2 := div_le_div_of_nonneg_left hnum_nonneg hden_pos hlo_i.le
    exact h1.trans h2

/-- Unconditional resolution of Radford's quotient conjecture: the sequence
$\left(\frac{n_{i+1}}{n_i}\right)_{i \ge 1}$ is strictly decreasing and converges to $e^2$. -/
theorem jumpRatio_strictAnti_and_tendsto :
    StrictAntiOn jumpRatio (Ici 1) ∧ Tendsto jumpRatio atTop (𝓝 (Real.exp 2)) :=
  ⟨strictAntiOn_jumpRatio, tendsto_jumpRatio_atTop⟩

end Papers.arxiv_2106_02109
